#!/usr/bin/env python3
"""Upload a candidate during preparation or publish after approval on master."""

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


def already_uploaded(path, *, candidate, docs=False, missing=True):
    """Only an explicit 404 can authorize a retry after an ambiguous failure."""
    name = path.name.removesuffix("-docs.tar.gz" if docs else ".tar.gz")
    if candidate:
        name += "/candidate"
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
    print(f"{path.name} already uploaded and identical.")
    return True


def cabal_upload(path, token, *, candidate, docs=False):
    args = ["cabal", "upload", f"--token={token}"]
    if not candidate:
        args.append("--publish")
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
        if already_uploaded(path, candidate=candidate, docs=docs):
            return
    raise ValueError(
        f"Upload failed for {path.name} after {attempts} attempts. Re-run failed jobs with this bundle."
    )


def upload(package, version, folder, token, *, candidate):
    if not token:
        secret = "HACKAGE_CANDIDATE_TOKEN" if candidate else "HACKAGE_TOKEN"
        raise ValueError(f"Missing environment secret {secret}")
    name = f"{package}-{version}"
    source = folder / f"{name}.tar.gz"
    docs = folder / f"{name}-docs.tar.gz"
    checksums = "".join(
        f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.name}\n"
        for path in (source, docs)
    )
    if (checksums != (folder / "SHA256SUMS").read_text()
            or hashlib.sha256(checksums.encode()).hexdigest() != os.environ["BUNDLE_CHECKSUM"]):
        raise ValueError("Release bundle damaged")
    if candidate:
        if not already_uploaded(source, candidate=True):
            cabal_upload(source, token, candidate=True)
    elif published(package, version):
        # Publishing the source removes its candidate, even if docs still need a retry.
        already_uploaded(source, candidate=False, missing=False)
    else:
        # Never publish a different source archive from the one reviewers inspected.
        if not already_uploaded(source, candidate=True):
            raise ValueError(f"Missing candidate for {name}. Run Prepare release before publishing.")
        cabal_upload(source, token, candidate=False)
    if not already_uploaded(docs, candidate=candidate, docs=True):
        cabal_upload(docs, token, candidate=candidate, docs=True)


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
    if action in ("preflight", "candidate"):
        if os.environ["GITHUB_EVENT_NAME"] != "workflow_dispatch":
            raise ValueError("Only Prepare release can upload a candidate")
        check_tag(package, version, resume=False)
        if published(package, version):
            raise ValueError(f"{package}-{version} already exists on Hackage")
    elif action in ("upload", "check-tag"):
        if os.environ["GITHUB_EVENT_NAME"] != "push":
            raise ValueError("Only a push can publish")
        check_tag(package, version, resume=True)
    else:
        raise ValueError("Expected preflight, candidate DIR, upload DIR or check-tag")
    if action in ("candidate", "upload"):
        folder, = args
        upload(package, version, Path(folder), token, candidate=action == "candidate")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"Release failed: {error}")
