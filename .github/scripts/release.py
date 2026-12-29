#!/usr/bin/env python3
"""Bump a plugin, check CI metadata, or extract its release notes."""

import os
import re
import subprocess
import sys
from pathlib import Path

CABAL = re.compile(r"^version:[ \t]+(\S+)[ \t]*$", re.I | re.M)
HEADING = re.compile(r"^#{1,2} +(Unreleased|[0-9.]+)(?:[ \t]+.*)?$", re.M | re.I)
LOG = Path("CHANGELOG.md")
ENTRIES = Path("changelog/entries")


def git(*args):
    return subprocess.check_output(["git", *args], text=True)


def version_key(version):
    if not re.fullmatch(r"(?:0|[1-9][0-9]*)(?:\.(?:0|[1-9][0-9]*))+", version):
        raise ValueError(f"Expected a dotted numeric version without v, got {version!r}")
    return tuple(map(int, version.split(".")))


def manifest():
    path, = Path(".").glob("*.cabal")
    text = path.read_text()
    name, = re.findall(r"^name:[ \t]+(\S+)[ \t]*$", text, re.I | re.M)
    if name != path.stem or not re.fullmatch(r"ghc-typelits-(extra|knownnat|natnormalise)", name):
        raise ValueError(f"Unexpected package name or manifest: {name}, {path}")
    version, = CABAL.findall(text)
    version_key(version)
    return path, text, version


def release_notes(version):
    log = LOG.read_text()
    headings = list(HEADING.finditer(log))
    if any(h[1].lower() == "unreleased" for h in headings):
        raise ValueError("Move Unreleased notes to changelog/entries/ with qlog entry")
    if not headings or headings[0][1] != version or sum(h[1] == version for h in headings) != 1:
        raise ValueError(f"Expected one release for {version} at the top of CHANGELOG.md")
    end = headings[1].start() if len(headings) > 1 else len(log)
    notes = log[headings[0].end():end].strip()
    if not notes:
        raise ValueError("Add a changelog entry with qlog entry before releasing")
    return notes


def check_next(old, version):
    # Under the PVP, A.B is the major version and C the minor version.
    a, b, c = version_key(old)
    minor, major = f"{a}.{b}.{c + 1}", f"{a}.{b + 1}.0"
    if version not in (minor, major):
        raise ValueError(f"Expected {minor} (minor) or {major} (major) after {old}")


def bump(version):
    path, text, old = manifest()
    if version == old:
        # Rebuild an unpublished candidate from master without redating its notes.
        subprocess.check_output(["qlog", "clean"])
        print(release_notes(old))
        return
    check_next(old, version)
    if any(p.is_symlink() for p in (path, LOG, ENTRIES.parent, ENTRIES)):
        raise ValueError("Refusing to edit a release through a symlink")
    if git("status", "--porcelain", "--ignored", "--", path, LOG, ENTRIES):
        raise ValueError("Commit release files and entries before collecting them")
    if not any(p for p in ENTRIES.iterdir() if not p.name.startswith(".")):
        raise ValueError("Add a changelog entry with qlog entry before releasing")
    release_notes(old)
    subprocess.check_output(["qlog", "check", "--all"])
    subprocess.check_output(["qlog", "collect", "--version", version, "--insert", LOG, "--delete"])
    notes = release_notes(version)
    # qlog indents blank lines inside multi-paragraph items.
    clean = re.sub(r"(?m)^[ \t]+$", "", notes)
    LOG.write_text(LOG.read_text().replace(notes, clean, 1))
    path.write_text(CABAL.sub(lambda m: m[0].replace(old, version), text))
    print(clean)


def check():
    path, _, version = manifest()
    release_notes(version)
    event = os.getenv("GITHUB_EVENT_NAME")
    recovery = os.getenv("RECOVER_VERSION")
    if recovery:
        if (event != "workflow_dispatch" or recovery != version
                or os.environ["GITHUB_REF"] != "refs/heads/master"):
            raise ValueError("Recovery must match the version on master")
    else:
        # PRs use the base of the merge ref. A push can contain multiple commits.
        base = os.environ["PUSH_BEFORE"] if event == "push" else "HEAD^1"
        if event == "push" and (not re.fullmatch("[0-9a-f]{40}", base)
                                or git("merge-base", base, "HEAD").strip() != base):
            raise ValueError("Expected the push to advance the previous master commit")
        old, = CABAL.findall(git("show", f"{base}:{path}"))
        if old == version or event == "workflow_dispatch":
            subprocess.check_output(["qlog", "check", "--all"])
            return
        check_next(old, version)
        if not git("diff", "--name-only", base, "HEAD", "--", LOG):
            raise ValueError("Update CHANGELOG.md with the Cabal version")

    subprocess.check_output(["qlog", "clean"])
    if git("tag", "--list", f"v{version}"):
        if event == "push" and git("rev-list", "-1", f"v{version}") == git("rev-parse", "HEAD"):
            return
        raise ValueError(f"Tag v{version} already exists")
    print(f"version={version}")


if __name__ == "__main__":
    try:
        match sys.argv[1:]:
            case ["check"]:
                check()
            case ["bump", version]:
                bump(version)
            case ["notes"]:
                print(release_notes(manifest()[2]))
            case _:
                sys.exit("Usage: release.py check | bump VERSION | notes")
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"Release check failed: {error}")
