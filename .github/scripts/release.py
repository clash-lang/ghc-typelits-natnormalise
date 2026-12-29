#!/usr/bin/env python3
"""Bump a plugin, check CI metadata, or extract its release notes."""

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


def bump(version):
    path, text, old = manifest()
    if version_key(version) <= version_key(old):
        raise ValueError(f"Choose a version greater than {old}")
    if any(p.is_symlink() for p in (path, LOG, ENTRIES.parent, ENTRIES)):
        raise ValueError("Refusing to edit a release through a symlink")
    if git("status", "--porcelain", "--ignored", "--", path, LOG, ENTRIES):
        raise ValueError("Commit release files and entries before collecting them")
    if not any(p for p in ENTRIES.iterdir() if not p.name.startswith(".")):
        raise ValueError("Add a changelog entry with qlog entry before releasing")
    release_notes(old)
    subprocess.run(["qlog", "check", "--all"], check=True, stdout=sys.stderr)
    subprocess.run(["qlog", "collect", "--version", version, "--insert", LOG, "--delete"], check=True)
    notes = release_notes(version)
    # qlog indents blank lines inside multi-paragraph items.
    clean = re.sub(r"(?m)^[ \t]+$", "", notes)
    LOG.write_text(LOG.read_text().replace(notes, clean, 1))
    path.write_text(CABAL.sub(lambda m: m[0].replace(old, version), text))
    print(clean)


def check():
    path, text, version = manifest()
    workflow = Path(".github/workflows/haskell-ci.yml").read_text()
    tested = re.findall(r"GHC\s*==\s*([\d.]+)", text)
    matrix = re.findall(r"^\s*- compiler: ghc-([\d.]+)$", workflow, re.M)
    if not tested or sorted(tested) != sorted(matrix):
        raise ValueError("CI matrix differs from tested-with. Regenerate Haskell-CI.")

    # HEAD^1 is the base of a PR merge ref, squash commit or merge commit.
    old, = CABAL.findall(git("show", f"HEAD^1:{path}"))
    release_notes(version)
    if old == version:
        subprocess.run(["qlog", "check", "--all"], check=True, stdout=sys.stderr)
        return
    if version_key(version) <= version_key(old):
        raise ValueError("A release must increase the Cabal version")
    if not git("diff", "--name-only", "HEAD^1", "HEAD", "--", LOG):
        raise ValueError("Update CHANGELOG.md with the Cabal version")
    subprocess.run(["qlog", "clean"], check=True, stdout=sys.stderr)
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
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"Release check failed: {error}")
