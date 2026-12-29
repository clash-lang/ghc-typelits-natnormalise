#!/usr/bin/env python3
"""Upload a candidate or publish the reviewed package after approval."""

import gzip
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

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


def matches(path, remote, *, docs=False):
    data = get(remote)
    if data is None:
        return False
    expected = path.read_bytes()
    if docs:
        # Hackage can serve the documentation tar with or without gzip.
        if data.startswith(b"\x1f\x8b"):
            data = gzip.decompress(data)
        expected = gzip.decompress(expected)
    if data != expected:
        raise ValueError(f"Hackage content differs for {path.name}. Inspect before continuing.")
    print(f"{remote} matches the tested archive.")
    return True


def upload(folder, name, token, *, candidate, docs=False):
    path = folder / (name + ("-docs.tar.gz" if docs else ".tar.gz"))
    base = f"{name}/candidate" if candidate else name
    remote = f"{base}/{'docs.tar' if docs else path.name}"
    if matches(path, remote, docs=docs):
        return
    # Published sources can outlive their candidate when only docs need a retry.
    if not candidate and not docs and not matches(path, f"{name}/candidate/{path.name}"):
        raise ValueError(f"Missing candidate for {name}")

    args = ["cabal", "upload", f"--token={token}"]
    if not candidate:
        args.append("--publish")
    if docs:
        args.append("--documentation")
    for attempt, delay in enumerate((5, 15, 0), 1):
        print(f"Uploading {path.name} (attempt {attempt}/3)", flush=True)
        try:
            if subprocess.run([*args, str(path)], timeout=90).returncode == 0:
                return
        except subprocess.TimeoutExpired:
            # The exception includes the command-line token. Never print it.
            print("Cabal timed out.", flush=True)
        time.sleep(delay)
        if matches(path, remote, docs=docs):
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
    event = "workflow_dispatch" if candidate else "push"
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
    subprocess.run(["sha256sum", "--check", "SHA256SUMS"], cwd=folder, check=True)
    upload(folder, name, token, candidate=candidate)
    upload(folder, name, token, candidate=candidate, docs=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"Release failed: {error}")
