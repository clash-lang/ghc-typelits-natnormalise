#!/usr/bin/env python3
"""Check external state before a release. Only 'upload' can write to Hackage."""

import gzip
import hashlib
import json
import os
import subprocess
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path

from release import MARKER, manifest, release_notes

RETRY_DELAYS = (5, 15)


def get(path, *, missing=False):
    request = urllib.request.Request(
        "https://hackage.haskell.org/package/" + path,
        headers={"User-Agent": "clash-lang/typelits-release", "Cache-Control": "no-cache"},
    )
    try:
        with urllib.request.urlopen(request, timeout=60) as response:
            if response.status != 200:
                raise ValueError(f"Unexpected Hackage response for {path}: {response.status}")
            return response.read()
    except urllib.error.HTTPError as error:
        if missing and error.code == 404:
            return None
        raise


def check_tag(package, version, *, resume):
    ref = f"refs/tags/v{version}"
    refs = subprocess.check_output(
        ["git", "ls-remote", "--tags", f"https://github.com/clash-lang/{package}.git",
         ref, ref + "^{}"], text=True,
    )
    tags = {name: sha for sha, name in (line.split() for line in refs.splitlines())}
    target = tags.get(ref + "^{}", tags.get(ref))
    if target and (not resume or target != os.environ["GITHUB_SHA"]):
        raise ValueError(f"Conflicting tag v{version} points at {target}")


def published(package, version):
    versions = json.loads(get(f"{package}.json"))
    if not isinstance(versions, dict) or not versions:
        raise ValueError("Unexpected Hackage version list")
    return version in versions


def already_uploaded(path, *, docs=False, missing=True):
    """Only an explicit 404 can authorize a retry after an ambiguous failure."""
    name = path.name.removesuffix("-docs.tar.gz" if docs else ".tar.gz")
    remote = get(f"{name}/{'docs.tar' if docs else path.name}", missing=missing)
    if remote is None:
        return False
    expected = path.read_bytes()
    if docs:
        # Hackage can serve the documentation tar with or without gzip.
        if remote.startswith(b"\x1f\x8b"):
            remote = gzip.decompress(remote)
        expected = gzip.decompress(expected)
    if remote != expected:
        raise ValueError(f"Hackage content differs for {path.name}. Inspect before continuing.")
    print(f"{path.name} already published and identical.")
    return True


def cabal_upload(path, token, *, docs=False):
    args = ["cabal", "upload", "--publish", f"--token={token}"]
    if docs:
        args.append("--documentation")
    attempts = len(RETRY_DELAYS) + 1
    for attempt in range(1, attempts + 1):
        print(f"Uploading {path.name} (attempt {attempt}/{attempts})", flush=True)
        try:
            result = subprocess.run([*args, str(path)], timeout=90)
        except subprocess.TimeoutExpired:
            # The exception includes the command-line token. Never print it.
            reason = "timed out"
        else:
            if result.returncode == 0:
                return
            reason = f"exited with status {result.returncode}"

        # Cabal can lose the response after Hackage has accepted the upload.
        delay = RETRY_DELAYS[attempt - 1] if attempt < attempts else 0
        when = f"in {delay}s" if delay else "now"
        print(f"Cabal {reason}. Checking Hackage {when}.", flush=True)
        if delay:
            time.sleep(delay)
        if already_uploaded(path, docs=docs):
            return
    raise ValueError(
        f"Upload failed for {path.name} after {attempts} attempts. Re-run failed jobs with this bundle."
    )


def upload(package, version, folder, token):
    if not token:
        raise ValueError("Missing environment secret HACKAGE_TOKEN")
    name = f"{package}-{version}"
    source = folder / f"{name}.tar.gz"
    docs = folder / f"{name}-docs.tar.gz"
    checksums = "".join(
        f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.name}\n"
        for path in (source, docs)
    )
    if checksums != (folder / "SHA256SUMS").read_text():
        raise ValueError("Release bundle damaged")
    if published(package, version):
        already_uploaded(source, missing=False)
        if already_uploaded(docs, docs=True):
            return
    else:
        cabal_upload(source, token)
    cabal_upload(docs, token, docs=True)


def main():
    action, *args = sys.argv[1:]
    token = os.environ.pop("HACKAGE_TOKEN", "")
    path, _, version = manifest()
    package = path.stem
    if os.environ["GITHUB_REPOSITORY"] != f"clash-lang/{package}":
        raise ValueError("Not the upstream package repository")
    if os.environ["GITHUB_REF"] != "refs/heads/master":
        raise ValueError("Expected master")
    if MARKER.is_symlink() or MARKER.read_text() != version + "\n":
        raise ValueError("Expected a release marker matching the Cabal version")
    release_notes(version)
    if action == "preflight":
        check_tag(package, version, resume=False)
        if published(package, version):
            raise ValueError(f"{package}-{version} already exists on Hackage")
    elif action in ("upload", "check-tag"):
        if os.environ["GITHUB_EVENT_NAME"] != "push":
            raise ValueError("Only a push can publish")
        check_tag(package, version, resume=True)
        if action == "upload":
            folder, = args
            upload(package, version, Path(folder), token)
    else:
        raise ValueError("Expected preflight, upload DIR or check-tag")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"Release failed: {error}")
