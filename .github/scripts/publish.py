#!/usr/bin/env python3
"""Check external state before a release. Only 'upload' can write to Hackage."""

import gzip
import hashlib
import json
import os
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path

from release import MARKER, manifest, release_notes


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


def cabal_upload(path, token, *, docs=False):
    # Avoid a CalledProcessError traceback containing the command-line token.
    args = ["cabal", "upload", "--publish", f"--token={token}"]
    if docs:
        args.append("--documentation")
    result = subprocess.run([*args, str(path)])
    if result.returncode:
        raise ValueError(f"Upload failed for {path.name}. Re-run failed jobs with this bundle.")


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
        if get(f"{name}/{source.name}") != source.read_bytes():
            raise ValueError("Hackage source differs. Never retry with a rebuilt archive.")
        print("Source already published and identical.")
        existing = get(f"{name}/docs.tar", missing=True)
        if existing is not None:
            if existing.startswith(b"\x1f\x8b"):
                existing = gzip.decompress(existing)
            if existing != gzip.decompress(docs.read_bytes()):
                raise ValueError("Hackage documentation differs. Inspect before continuing.")
            print("Documentation already published and identical.")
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
