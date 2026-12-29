"""Exercise the release gate against disposable, local Git histories."""

import io
import os
import tempfile
import unittest
from contextlib import chdir, redirect_stdout
from datetime import date
from pathlib import Path
from unittest.mock import patch

import release


DAY = date(2026, 9, 19)
WORKFLOW = Path(".github/workflows/haskell-ci.yml")


class ReleaseTests(unittest.TestCase):
    def setUp(self):
        root = self.enterContext(tempfile.TemporaryDirectory())
        self.enterContext(chdir(root))
        # Never inherit a caller's Git index, signing settings or commit hooks.
        self.enterContext(patch.dict(os.environ, {
            "PATH": os.environ["PATH"], "HOME": root, "GIT_CONFIG_NOSYSTEM": "1",
        }, clear=True))
        release.git("init", "-q")
        WORKFLOW.parent.mkdir(parents=True)
        WORKFLOW.write_text("  - compiler: ghc-9.8.4\n")
        self.cabal = Path("ghc-typelits-extra.cabal")
        self.cabal.write_text("name: ghc-typelits-extra\nversion: 0.9\ntested-with: GHC == 9.8.4\n")
        release.LOG.write_text("# Changelog\n\n# 0.9 *May 13th 2026*\n* Old notes\n")
        self.commit()

    def commit(self):
        release.git("add", "-A")
        release.git("-c", "user.name=Test", "-c", "user.email=test@example.com",
                    "commit", "-qm", "Fixture")

    def check_request(self, version, requested):
        with redirect_stdout(io.StringIO()) as output:
            release.check()
        self.assertEqual(output.getvalue(),
                         f"package={self.cabal.stem}\nversion={version}\nrequested={requested}\n")

    def test_ordinary_push_and_version_only_bump(self):
        Path("README.md").write_text("Update")
        self.commit()
        self.check_request("0.9", "false")
        self.cabal.write_text(self.cabal.read_text().replace("0.9", "0.10"))
        self.commit()
        self.check_request("0.10", "false")

    def test_only_the_release_commit_requests_publication(self):
        previous = release.LOG.read_text()
        notes = "* New feature\n* Fix #42"
        changes = release.prepare("0.10", notes, DAY)
        self.assertEqual(release.LOG.read_text(), previous)
        self.assertEqual(changes[release.LOG], previous.replace(
            "# 0.9", f"# Unreleased\n\n# 0.10 *2026-09-19*\n{notes}\n\n# 0.9"))
        for path, content in changes.items():
            path.write_text(content)
        self.commit()
        self.check_request("0.10", "true")
        self.assertEqual(release.release_notes("0.10"), notes)
        Path("README.md").write_text("Later change")
        self.commit()
        self.check_request("0.10", "false")

    def test_promote_pending_notes(self):
        release.LOG.write_text("## Unreleased\n* Fixed\n\n## 0.9\n* Old notes\n")
        change = release.prepare("0.10", "", DAY)
        self.assertEqual(change[release.LOG],
                         "## Unreleased\n\n## 0.10 *2026-09-19*\n* Fixed\n\n## 0.9\n* Old notes\n")
        with self.assertRaises(ValueError):
            release.prepare("0.10", "Conflicting notes", DAY)

    def test_refuse_invalid_drafts(self):
        for version, notes in [("0.9", "Old"), ("0.8", "Older"), ("v1.0", "Tag"),
                               ("0.010", "Invalid"), ("0.10", ""), ("0.10", "## 0.11")]:
            with self.subTest(version=version, notes=notes), self.assertRaises(ValueError):
                release.prepare(version, notes, DAY)

    def test_refuse_marker_without_matching_bump(self):
        for version in ("0.10", "0.9"):
            release.MARKER.write_text(version + "\n")
            self.commit()
            with self.subTest(version=version), self.assertRaises(ValueError):
                release.check()

    def test_refuse_inconsistent_release_notes(self):
        for log in ["## Unreleased\n* Pending\n## 0.9\n* Fix", "## 0.9\n* A\n## 0.9\n* B",
                    "## 0.8\n* Wrong", "## 0.9\n"]:
            release.LOG.write_text(log)
            with self.subTest(log=log), self.assertRaises(ValueError):
                release.release_notes("0.9")

    def test_matrix_drift(self):
        WORKFLOW.write_text("  - compiler: ghc-9.6.7\n")
        self.commit()
        with self.assertRaisesRegex(ValueError, "matrix"):
            release.check()


if __name__ == "__main__":
    unittest.main()
