"""Exercise upload decisions with no network, token or Cabal installation."""

import gzip
import hashlib
import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import call, patch

import publish


class PublishTests(unittest.TestCase):
    def setUp(self):
        self.folder = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.source = self.folder / "ghc-typelits-knownnat-0.8.4.tar.gz"
        self.source.write_bytes(b"source")
        self.docs = self.folder / "ghc-typelits-knownnat-0.8.4-docs.tar.gz"
        self.docs.write_bytes(gzip.compress(b"docs"))
        (self.folder / "SHA256SUMS").write_text("".join(
            f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n"
            for p in (self.source, self.docs)
        ))
        self.get = self.enterContext(patch.object(publish, "get"))
        self.send = self.enterContext(patch.object(publish, "cabal_upload"))

    def attempt(self, *responses):
        self.get.side_effect = responses
        publish.upload("ghc-typelits-knownnat", "0.8.4", self.folder, "dummy")

    def test_new_release(self):
        self.attempt(b'{"0.8.3":"normal"}')
        self.assertEqual(self.send.call_args_list, [
            call(self.source, "dummy"), call(self.docs, "dummy", docs=True),
        ])

    def test_resume_after_source_upload(self):
        self.attempt(b'{"0.8.4":"normal"}', b"source", None)
        self.send.assert_called_once_with(self.docs, "dummy", docs=True)

    def test_completed_release(self):
        for docs in (b"docs", self.docs.read_bytes()):
            self.attempt(b'{"0.8.4":"normal"}', b"source", docs)
        self.send.assert_not_called()

    def test_refuse_conflicts_and_unavailable_server(self):
        published = b'{"0.8.4":"normal"}'
        for replies in [(published, b"different"), (published, b"source", b"other"),
                        (published, b"source", TimeoutError()), (b"{}",), (b"bad json",)]:
            with self.subTest(replies=replies), self.assertRaises((ValueError, TimeoutError)):
                self.attempt(*replies)
        self.send.assert_not_called()

    def test_detect_corruption_before_first_upload(self):
        self.docs.write_bytes(b"broken")
        with self.assertRaisesRegex(ValueError, "damaged"):
            self.attempt()
        self.get.assert_not_called()
        self.send.assert_not_called()

    @patch.dict(os.environ, GITHUB_SHA="commit")
    @patch("publish.subprocess.check_output")
    def test_remote_tag_must_match_tested_commit_on_retry(self, refs):
        refs.return_value = "tag\trefs/tags/v1.0\ncommit\trefs/tags/v1.0^{}\n"
        publish.check_tag("pkg", "1.0", resume=True)
        with self.assertRaises(ValueError):
            publish.check_tag("pkg", "1.0", resume=False)
        refs.return_value = "other\trefs/tags/v1.0\n"
        with self.assertRaises(ValueError):
            publish.check_tag("pkg", "1.0", resume=True)
