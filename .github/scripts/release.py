#!/usr/bin/env python3
"""Prepare a plugin release or check the exact files selected by CI."""

import argparse
import difflib
import os
import re
import subprocess
import sys
from datetime import date
from pathlib import Path

CABAL = re.compile(r"^version:[ \t]+(\S+)[ \t]*$", re.I | re.M)
HEADING = re.compile(r"^(#{1,2}) +(Unreleased|[0-9.]+)(?:[ \t]+.*)?$", re.M | re.I)
LOG = Path("CHANGELOG.md")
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


def sections(text):
    headings = list(HEADING.finditer(text))
    if not headings:
        raise ValueError("Missing version headings in CHANGELOG.md")
    first = headings[0]
    pending = ""
    if first[2].lower() == "unreleased":
        if len(headings) < 2:
            raise ValueError("Missing previous release")
        pending = text[first.end():headings[1].start()].strip()
        headings.pop(0)
    if any(h[2].lower() == "unreleased" for h in headings):
        raise ValueError("Only one Unreleased section is supported, at the top")
    return first.start(), pending, headings


def prepare(version, notes, today):
    path, text, old = manifest()
    if version_key(version) <= version_key(old):
        raise ValueError(f"Choose a version greater than {old}")
    log = LOG.read_text()
    start, pending, headings = sections(log)
    if headings[0][2] != old or any(h[2] == version for h in headings):
        raise ValueError("Check the current and proposed versions in CHANGELOG.md")
    if pending and notes:
        raise ValueError("Unreleased already has notes. Leave the notes input blank.")
    notes = pending or notes
    if not notes or re.search(r"^#{1,2} ", notes, re.M):
        raise ValueError("Supply the release notes as a Markdown body or fill Unreleased")
    level = headings[0][1]
    # Keep an empty section for the next round of changes.
    entry = f"{level} Unreleased\n\n{level} {version} *{today.isoformat()}*\n{notes}\n\n"
    return {
        path: CABAL.sub(lambda m: m[0].replace(old, version), text),
        LOG: log[:start] + entry + log[headings[0].start():],
        MARKER: version + "\n",
    }


def release_notes(version):
    log = LOG.read_text()
    _, pending, headings = sections(log)
    if pending or headings[0][2] != version or sum(h[2] == version for h in headings) != 1:
        raise ValueError("Collect pending notes under one matching release heading")
    end = headings[1].start() if len(headings) > 1 else len(log)
    notes = log[headings[0].end():end].strip()
    if not notes:
        raise ValueError("Empty release notes")
    return notes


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
    print(f"package={path.stem}")
    print(f"version={version}")
    print(f"requested={'true' if changed else 'false'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    draft = commands.add_parser("prepare", help="print a diff, or apply with --write")
    draft.add_argument("version")
    draft.add_argument("--notes", default=os.environ.get("RELEASE_NOTES", ""))
    draft.add_argument("--write", action="store_true")
    commands.add_parser("check", help="emit validated metadata for GitHub Actions")
    commands.add_parser("notes", help="print the release body for the current version")
    args = parser.parse_args()
    if args.command == "check":
        check()
    elif args.command == "notes":
        print(release_notes(manifest()[2]))
    else:
        changes = prepare(args.version, args.notes.strip(), date.today())
        for path, new in changes.items():
            if path.is_symlink():
                raise ValueError(f"Refusing to edit symlink {path}")
            old = path.read_text() if path.exists() else ""
            sys.stdout.writelines(difflib.unified_diff(
                old.splitlines(True), new.splitlines(True),
                f"a/{path}" if path.exists() else "/dev/null", f"b/{path}",
            ))
        if args.write:
            for path, new in changes.items():
                path.write_text(new)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"Release check failed: {error}")
