#!/usr/bin/env python3
"""Upload a candidate or publish the reviewed package after approval."""

import gzip
import io
import os
import subprocess
import sys
import tarfile
import tempfile
import time
import zlib
from pathlib import Path, PurePosixPath

from release import manifest, release_notes


def get(path):
    """Retry transient Hackage errors. Only a 404 means an upload is missing."""
    with tempfile.NamedTemporaryFile() as output:
        status = subprocess.check_output([
            "curl", "-sSL", "--retry", "2", "--max-time", "60", "-H", "Cache-Control: no-cache",
            "-o", output.name, "-w", "%{http_code}", f"https://hackage.haskell.org/package/{path}",
        ], text=True)
        if status == "404":
            return None
        if status != "200":
            raise ValueError(f"Hackage returned {status} for {path}")
        return output.read()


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


def doc_files(data):
    """Compare the files Hackage serves, independent of tar metadata and layout."""
    if data.startswith(b"\x1f\x8b"):
        data = gzip.decompress(data)
    files = {}
    directories = set()
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as archive:
        for member in archive:
            path = PurePosixPath(member.name)
            if (path.is_absolute() or ".." in path.parts or "\\" in member.name
                    or path in files or member.size < 0):
                raise ValueError(f"Unsafe or duplicate documentation path: {member.name!r}")
            directories.update(path.parents)
            if member.isdir() and not member.size:
                directories.add(path)
            elif member.isfile() and not member.issparse() and path.parts:
                files[path] = archive.extractfile(member).read()
            else:
                raise ValueError(f"Invalid documentation entry: {member.name!r}")
        # tarfile can silently stop at a malformed header after a valid file.
        end = data[archive.offset:]
        if not files or files.keys() & directories or len(end) < 1024 or len(end) % 512 or any(end):
            raise ValueError("Invalid documentation archive")
    return files


def matches(remote, expected, *, docs=False, replaceable=False):
    data = get(remote)
    if data is None:
        return False
    if (doc_files(data) if docs else data) != expected:
        if replaceable:
            return False
        raise ValueError(f"Hackage content differs for {remote}. Inspect before continuing.")
    print(f"{remote} matches the tested archive.")
    return True


def upload(folder, name, token, *, candidate, docs=False):
    path = folder / (name + ("-docs.tar.gz" if docs else ".tar.gz"))
    base = f"{name}/candidate" if candidate else name
    remote = f"{base}/{'docs.tar' if docs else path.name}"
    expected = doc_files(path.read_bytes()) if docs else path.read_bytes()
    # Only candidate runs can replace existing files.
    if not candidate and matches(remote, expected, docs=docs):
        return

    args = ["cabal", "upload", f"--token={token}"]
    if not candidate:
        args.append("--publish")
    if docs:
        args.append("--documentation")
    for attempt, delay in enumerate((5, 15, 0), 1):
        # A published source can outlive its candidate when only docs need a retry.
        if not candidate and not docs and not matches(f"{name}/candidate/{path.name}", expected):
            raise ValueError(f"Missing candidate for {name}")
        print(f"Uploading {path.name} (attempt {attempt}/3)", flush=True)
        try:
            if subprocess.run([*args, str(path)], timeout=90).returncode == 0:
                return
        except subprocess.TimeoutExpired:
            # The exception includes the command-line token. Never print it.
            print("Cabal timed out.", flush=True)
        time.sleep(delay)
        if matches(remote, expected, docs=docs, replaceable=candidate):
            return
    raise ValueError(f"Upload failed for {path.name}. Re-run failed jobs to retry.")


def main():
    action, *args = sys.argv[1:]
    token = os.environ.pop("HACKAGE_TOKEN", "")
    path, _, version = manifest()
    name = f"{path.stem}-{version}"
    if (os.environ["GITHUB_REPOSITORY"] != f"clash-lang/{path.stem}"
            or os.environ["GITHUB_REF"] != "refs/heads/master"):
        raise ValueError("Expected the upstream master branch")
    candidate = action in ("preflight", "candidate")
    if not candidate and action not in ("upload", "check-tag"):
        raise ValueError("Expected preflight, candidate DIR, upload DIR or check-tag")
    recovery = os.getenv("RECOVER_VERSION") == version
    event = "workflow_dispatch" if candidate or recovery else "push"
    if os.environ["GITHUB_EVENT_NAME"] != event:
        raise ValueError(f"{action} requires {event}")
    release_notes(version)
    check_tag(path.stem, version, resume=not candidate)
    if candidate and get(f"{name}/{name}.tar.gz") is not None:
        raise ValueError(f"{name} already exists on Hackage")
    if action in ("preflight", "check-tag"):
        return
    if not token:
        raise ValueError("Missing Hackage environment secret")
    folder, = map(Path, args)
    subprocess.check_output(["sha256sum", "--check", "SHA256SUMS"], cwd=folder)
    upload(folder, name, token, candidate=candidate)
    upload(folder, name, token, candidate=candidate, docs=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, EOFError, zlib.error, tarfile.TarError,
            subprocess.CalledProcessError) as error:
        sys.exit(f"Release failed: {error}")
