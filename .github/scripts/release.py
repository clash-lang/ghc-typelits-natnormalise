#!/usr/bin/env python3
"""Prepare a plugin release or check the exact files selected by CI."""

import argparse
import re
import subprocess
import sys
from pathlib import Path

CABAL = re.compile(r"^version:[ \t]+(\S+)[ \t]*$", re.I | re.M)
HEADING = re.compile(r"^#{1,2} +(Unreleased|[0-9.]+)(?:[ \t]+.*)?$", re.M | re.I)
LOG = Path("CHANGELOG.md")
ENTRIES = Path("changelog/entries")
MARKER = Path(".github/release-version")


def version_key(version):
    if not re.fullmatch(r"(?:0|[1-9][0-9]*)(?:\.(?:0|[1-9][0-9]*))+", version):
        raise ValueError(f"Expected a dotted numeric version without v, got {version!r}")
    return tuple(map(int, version.split(".")))


def cabal_version(text):
    version, = CABAL.findall(text)
    version_key(version)
    return version


def manifest():
    path, = Path(".").glob("*.cabal")
    text = path.read_text()
    name, = re.findall(r"^name:[ \t]+(\S+)[ \t]*$", text, re.I | re.M)
    if name != path.stem or not re.fullmatch(r"ghc-typelits-(extra|knownnat|natnormalise)", name):
        raise ValueError(f"Unexpected package name or manifest: {name}, {path}")
    return path, text, cabal_version(text)


def release_notes(version, log=None):
    if log is None:
        log = LOG.read_text()
    headings = list(HEADING.finditer(log))
    if (not headings or headings[0][1] != version
            or sum(h[1] == version for h in headings) != 1
            or any(h[1].lower() == "unreleased" for h in headings)):
        raise ValueError("Expected one matching release at the top of CHANGELOG.md")
    end = headings[1].start() if len(headings) > 1 else len(log)
    notes = log[headings[0].end():end].strip()
    if not notes:
        raise ValueError("No release notes. Add a changelog entry with qlog entry.")
    return notes


def prepare(version, *, write=False):
    path, text, old = manifest()
    if version_key(version) <= version_key(old):
        raise ValueError(f"Choose a version greater than {old}")
    log = LOG.read_text()
    first = HEADING.search(log)
    if not first or first[1] != old:
        raise ValueError("Expected the current Cabal version at the top of CHANGELOG.md")
    if any(p.is_symlink() for p in (path, LOG, MARKER, ENTRIES.parent, ENTRIES)):
        raise ValueError("Refusing to edit a release through a symlink")
    if write and git("status", "--porcelain", "--ignored", "--", str(ENTRIES)):
        raise ValueError("Commit changelog entries before collecting them with --write")

    subprocess.run(["qlog", "check", "--all"], check=True, stdout=sys.stderr)
    entry = subprocess.check_output(["qlog", "collect", "--version", version], text=True).strip()
    # qlog indents blank lines inside multi-paragraph list items.
    entry = re.sub(r"(?m)^[ \t]+$", "", entry)
    updated = log[:first.start()] + entry + "\n\n" + log[first.start():]
    if release_notes(version, updated) != entry.partition("\n")[2].strip():
        raise ValueError("Changelog entries must not introduce another version heading")
    if write:
        LOG.write_text(updated)
        path.write_text(CABAL.sub(lambda m: m[0].replace(old, version), text))
        MARKER.write_text(version + "\n")
        subprocess.run(["qlog", "clean", "--delete"], check=True)
    return entry


def git(*args):
    return subprocess.check_output(["git", *args], text=True)


def check():
    path, text, version = manifest()
    workflow = Path(".github/workflows/haskell-ci.yml").read_text()
    tested = re.findall(r"GHC\s*==\s*([\d.]+)", text)
    matrix = re.findall(r"^\s*- compiler: ghc-([\d.]+)$", workflow, re.M)
    if not tested or sorted(tested) != sorted(matrix):
        raise ValueError("CI matrix differs from tested-with. Regenerate Haskell-CI.")

    # HEAD^1 is the base of a PR merge ref, squash commit or merge commit.
    changed = git("diff", "--name-only", "HEAD^1", "HEAD", "--", str(MARKER))
    if changed:
        if MARKER.is_symlink() or MARKER.read_text() != version + "\n":
            raise ValueError("Release marker must contain the Cabal version and a newline")
        old = cabal_version(git("show", f"HEAD^1:{path}"))
        if version_key(version) <= version_key(old):
            raise ValueError("Change the marker and increase the Cabal version together")
        release_notes(version)
        subprocess.run(["qlog", "clean"], check=True, stdout=sys.stderr)
    else:
        subprocess.run(["qlog", "check", "--all"], check=True, stdout=sys.stderr)
    print(f"package={path.stem}")
    print(f"version={version}")
    print(f"requested={'true' if changed else 'false'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    draft = commands.add_parser("prepare", help="preview qlog notes, or apply with --write")
    draft.add_argument("version")
    draft.add_argument("--write", action="store_true")
    commands.add_parser("check", help="emit validated metadata for GitHub Actions")
    commands.add_parser("notes", help="print the release body for the current version")
    args = parser.parse_args()
    if args.command == "check":
        check()
    elif args.command == "notes":
        print(release_notes(manifest()[2]))
    else:
        print(prepare(args.version, write=args.write))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"Release check failed: {error}")
