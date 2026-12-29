"""Exercise upload decisions with no network, token or Cabal installation."""

import gzip
import hashlib
import io
import os
import subprocess
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import call, patch

import publish

OK = subprocess.CompletedProcess([], 0)
FAILED = subprocess.CompletedProcess([], 1)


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
        self.send = self.enterContext(patch("publish.subprocess.run", return_value=OK))
        self.sleep = self.enterContext(patch("publish.time.sleep"))
        args = ["cabal", "upload", "--publish", "--token=dummy"]
        self.source_call = call([*args, str(self.source)], timeout=90)
        self.docs_call = call([*args, "--documentation", str(self.docs)], timeout=90)

    def attempt(self, *responses):
        self.get.side_effect = responses
        publish.upload("ghc-typelits-knownnat", "0.8.4", self.folder, "dummy")

    def test_new_release(self):
        self.attempt(b'{"0.8.3":"normal"}')
        self.assertEqual(self.send.call_args_list, [self.source_call, self.docs_call])
        self.sleep.assert_not_called()

    def test_resume_after_source_upload(self):
        self.attempt(b'{"0.8.4":"normal"}', b"source", None)
        self.assertEqual(self.send.call_args_list, [self.docs_call])

    def test_independent_retries_for_both_archives(self):
        self.send.side_effect = [FAILED, FAILED, OK, FAILED, FAILED, OK]
        self.attempt(b'{"0.8.3":"normal"}', None, None, None, None)
        self.assertEqual(self.send.call_args_list, [self.source_call] * 3 + [self.docs_call] * 3)
        self.assertEqual(self.sleep.call_args_list, [call(5), call(15)] * 2)
        self.assertEqual(self.get.call_args_list[1:], [
            call(f"ghc-typelits-knownnat-0.8.4/{self.source.name}", missing=True),
        ] * 2 + [call("ghc-typelits-knownnat-0.8.4/docs.tar", missing=True)] * 2)

    def test_lost_responses_do_not_duplicate_uploads_or_log_token(self):
        self.send.side_effect = [subprocess.TimeoutExpired(["cabal", "--token=dummy"], 90), FAILED]
        with redirect_stdout(io.StringIO()) as output:
            self.attempt(b'{"0.8.3":"normal"}', b"source", b"docs")
        self.assertNotIn("dummy", output.getvalue())
        self.assertEqual(self.send.call_args_list, [self.source_call, self.docs_call])

    def test_reconcile_after_last_documentation_attempt(self):
        self.send.side_effect = [OK, FAILED, FAILED, FAILED]
        self.attempt(b'{"0.8.3":"normal"}', None, None, self.docs.read_bytes())
        self.assertEqual(self.send.call_args_list, [self.source_call] + [self.docs_call] * 3)
        self.assertEqual(self.sleep.call_args_list, [call(5), call(15)])

    def test_stop_after_three_failed_source_uploads(self):
        self.send.return_value = FAILED
        with self.assertRaisesRegex(ValueError, "after 3 attempts"):
            self.attempt(b'{"0.8.3":"normal"}', None, None, None)
        self.assertEqual(self.send.call_args_list, [self.source_call] * 3)
        self.assertEqual(self.sleep.call_args_list, [call(5), call(15)])

    def test_do_not_retry_on_conflict_or_inconclusive_check(self):
        self.send.return_value = FAILED
        for reply in (b"different", TimeoutError()):
            with self.subTest(reply=reply), self.assertRaises((ValueError, TimeoutError)):
                self.attempt(b'{"0.8.3":"normal"}', reply)
            self.assertEqual(self.send.call_args_list, [self.source_call])
            self.send.reset_mock()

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
