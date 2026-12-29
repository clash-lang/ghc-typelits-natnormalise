"""Exercise the release gate against disposable, local Git histories."""

import io
import os
import subprocess
import tempfile
import unittest
from contextlib import chdir, redirect_stdout
from pathlib import Path
from unittest.mock import patch

import release


QLOG_CONFIG = (Path(__file__).resolve().parents[2] / "changelog/config.yaml").read_text()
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
        release.ENTRIES.mkdir(parents=True)
        Path("changelog/config.yaml").write_text(QLOG_CONFIG)
        (release.ENTRIES / ".gitkeep").touch()
        self.entry = release.ENTRIES / "fix.md"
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

    def test_preview_and_collect_entries(self):
        previous = release.LOG.read_text()
        self.entry.write_text("---\nissues: [42]\n---\n# FIXED\nFix a regression.\n\nDetails.\n")
        other = release.ENTRIES / "feature.md"
        other.write_text("---\nprs: [23]\n---\n# ADDED\nNew feature.\n")
        self.commit()
        preview = release.prepare("0.10")
        self.assertIn("## 0.10 ", preview)
        self.assertLess(preview.index("### Added"), preview.index("### Fixed"))
        self.assertIn("[#42]", preview)
        self.assertIn("/issues/42)", preview)
        self.assertIn("[#23]", preview)
        self.assertIn("/pull/23)", preview)
        self.assertIn("regression.\n\n  Details.", preview)
        self.assertEqual(release.git("status", "--porcelain"), "")

        release.prepare("0.10", write=True)
        self.assertEqual(list(release.ENTRIES.iterdir()), [release.ENTRIES / ".gitkeep"])
        self.assertTrue(release.LOG.read_text().endswith(previous[previous.index("# 0.9"):]))
        self.assertEqual(release.release_notes("0.10"), preview.partition("\n")[2].strip())
        self.commit()
        self.check_request("0.10", "true")
        Path("README.md").write_text("Later change")
        self.commit()
        self.check_request("0.10", "false")

    def test_new_entry_during_release_blocks_publication(self):
        self.entry.write_text("---\nno-links: true\n---\n# FIXED\nFix.\n")
        self.commit()
        release.prepare("0.10", write=True)
        self.entry.write_text("---\nno-links: true\n---\n# ADDED\nLater change.\n")
        self.commit()
        with self.assertRaises(subprocess.CalledProcessError):
            release.check()

    def test_refuse_uncommitted_entries(self):
        self.entry.write_text("---\nno-links: true\n---\n# ADDED\nNew feature.\n")
        with self.assertRaisesRegex(ValueError, "Commit changelog entries"):
            release.prepare("0.10", write=True)
        self.assertTrue(self.entry.exists())

    def test_refuse_empty_or_invalid_entries_before_writing(self):
        with self.assertRaisesRegex(ValueError, "No release notes"):
            release.prepare("0.10", write=True)
        self.entry.write_text("---\nissues: []\n---\n# FIXED\nFix.\n")
        self.commit()
        with self.assertRaises(subprocess.CalledProcessError):
            release.prepare("0.10", write=True)
        self.assertEqual(release.git("status", "--porcelain"), "")

    def test_refuse_invalid_drafts(self):
        for version in ("0.9", "0.8", "v1.0", "0.010"):
            with self.subTest(version=version), self.assertRaises(ValueError):
                release.prepare(version)
        release.LOG.write_text("## Unreleased\n* Pending\n\n## 0.9\n* Old notes\n")
        with self.assertRaises(ValueError):
            release.prepare("0.10")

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
