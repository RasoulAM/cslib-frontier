# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Pure-Python unit tests for scripts/check_elaborated_semantics.py."""

from __future__ import annotations

import contextlib
import io
import json
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_elaborated_semantics as sem  # noqa: E402
import check_security_premises as csp  # noqa: E402


def _row(rule: str, name: str, module: str, line: int, detail: str) -> str:
    return json.dumps({"r": rule, "n": name, "m": module, "l": line, "d": detail})


SAMPLE_OUTPUT = "\n".join([
    _row(
        "frozen-domain-ppt",
        "Cslib.Crypto.Foo.isPPT_sample",
        "CslibFrontier.Crypto.Foo",
        42,
        "`IsPPTOn` with frozen input (encoding `encUnit`)",
    ),
    _row(
        "fixed-digest-asymptotic-crhf",
        "Cslib.Crypto.Foo.secure_hash",
        "CslibFrontier.Crypto.Foo",
        88,
        "`CollisionResistantForOn` with constant Digest `fun _ => BitVec`",
    ),
    _row(
        "unread-structure-field",
        "Cslib.Bar.Record.unused",
        "CslibFrontier.Algorithms.Bar",
        15,
        "field `unused` (index 1) of `Cslib.Bar.Record` is never read across loaded modules",
    ),
    json.dumps({"theorems": 120, "modules": 4, "missing": []}),
])

FOO_PATH = "CslibFrontier/Crypto/Foo.lean"
BAR_PATH = "CslibFrontier/Algorithms/Bar.lean"


class ParseTests(unittest.TestCase):
    def test_parses_rows_and_summary_sorted(self) -> None:
        hits, summary = sem.parse(SAMPLE_OUTPUT)
        self.assertEqual(summary, {"theorems": 120, "modules": 4, "missing": []})
        self.assertEqual(len(hits), 3)
        # Sorted by path, line, name.
        self.assertEqual(hits[0].path, BAR_PATH)
        self.assertEqual(hits[0].rule, "unread-structure-field")
        self.assertEqual(hits[1].path, FOO_PATH)
        self.assertEqual(hits[1].line, 42)
        self.assertEqual(hits[2].line, 88)

    def test_rejects_unknown_rule_and_malformed_rows(self) -> None:
        bad_rule = _row("not-a-rule", "A.b", "CslibFrontier.A", 1, "x")
        with self.assertRaisesRegex(ValueError, "unknown semantic rule"):
            sem.parse(bad_rule)

        wrong_mode = json.dumps({"n": "A.b", "m": "CslibFrontier.A", "l": 1, "h": []})
        with self.assertRaisesRegex(ValueError, "unexpected semantic scan row keys"):
            sem.parse(wrong_mode)

        bad_line = json.dumps({"r": "frozen-domain-ppt", "n": "A", "m": "M", "l": True, "d": "x"})
        with self.assertRaisesRegex(TypeError, "malformed semantic scan row types"):
            sem.parse(bad_line)


class FilterAndFormatTests(unittest.TestCase):
    def test_filter_by_paths_rules_and_prefix(self) -> None:
        hits, _ = sem.parse(SAMPLE_OUTPUT)
        self.assertEqual(len(sem.filter_hits(hits, paths={FOO_PATH})), 2)
        self.assertEqual(len(sem.filter_hits(hits, rules={"unread-structure-field"})), 1)
        self.assertEqual(len(sem.filter_hits(hits, prefix="CslibFrontier/Crypto/")), 2)
        self.assertEqual(
            len(sem.filter_hits(hits, paths={FOO_PATH}, rules={"frozen-domain-ppt"})), 1
        )

    def test_github_notice_escaping_and_cap(self) -> None:
        special = [
            sem.SemanticHit(
                "unguarded-junk-op-in-prop",
                "Foo.bar",
                "CslibFrontier/A,B:C.lean",
                12,
                "100% unguarded\nline2",
            )
        ]
        notices = sem.format_github_notices(special)
        self.assertEqual(len(notices), 1)
        self.assertIn("file=CslibFrontier/A%2CB%3AC.lean,line=12,", notices[0])
        self.assertIn("100%25 unguarded%0Aline2", notices[0])

        many = [
            sem.SemanticHit("frozen-domain-ppt", f"T{i}", FOO_PATH, i + 1, "detail")
            for i in range(25)
        ]
        capped = sem.format_github_notices(many, limit=5)
        self.assertEqual(len(capped), 6)
        self.assertIn("25 total elaborated semantic notice(s)", capped[-1])


class MainTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = pathlib.Path(tmp.name)
        self.scan_file = self.tmp / "semantic.jsonl"
        self.scan_file.write_text(SAMPLE_OUTPUT + "\n", encoding="utf-8")
        for patcher in (
            mock.patch.object(csp.cer, "touched_modules", return_value={FOO_PATH}),
            mock.patch.object(sem, "_checker_changed", return_value=False),
        ):
            patcher.start()
            self.addCleanup(patcher.stop)

    def run_main(self, *args: str, scan_file: pathlib.Path | None = None) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        target = self.scan_file if scan_file is None else scan_file
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = sem.main(["--no-build-check", "--scan-output", str(target), *args])
        return code, out.getvalue(), err.getvalue()

    def test_advisory_mode_exits_zero_and_scopes_to_changed_modules(self) -> None:
        with mock.patch.dict(sem.os.environ, {"GITHUB_ACTIONS": "false"}):
            code, out, err = self.run_main("--advisory")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("Cslib.Crypto.Foo.isPPT_sample", out)
        self.assertIn("Cslib.Crypto.Foo.secure_hash", out)
        self.assertNotIn("Cslib.Bar.Record.unused", out)
        self.assertIn("2 semantic notice(s) in 1 changed module(s); advisory", out)
        self.assertIn("1 more notice(s) in untouched modules", out)
        self.assertNotIn("::notice", out)

    def test_github_flag_and_actions_env_emit_notices(self) -> None:
        code, out, err = self.run_main("--advisory", "--github")
        self.assertEqual((code, err), (0, ""))
        self.assertEqual(out.count("::notice "), 2)
        self.assertIn(f"file={FOO_PATH},line=42,", out)

        with mock.patch.dict(sem.os.environ, {"GITHUB_ACTIONS": "true"}):
            code2, out2, _ = self.run_main("--advisory")
        self.assertEqual(code2, 0)
        self.assertEqual(out2.count("::notice "), 2)

    def test_report_list_rule_and_enforce_modes(self) -> None:
        code, out, err = self.run_main("--report")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("Cslib.Bar.Record.unused", out)
        self.assertIn("3 semantic notice(s) across every module; report only", out)

        code_list, out_list, _ = self.run_main("--list", "CslibFrontier/Algorithms/")
        self.assertEqual(code_list, 0)
        self.assertIn("Cslib.Bar.Record.unused", out_list)
        self.assertNotIn("Cslib.Crypto.Foo", out_list)
        self.assertIn("1 semantic notice(s)", out_list)

        code_rule, out_rule, _ = self.run_main("--report", "--rule", "frozen-domain-ppt")
        self.assertEqual(code_rule, 0)
        self.assertIn("Cslib.Crypto.Foo.isPPT_sample", out_rule)
        self.assertNotIn("secure_hash", out_rule)

        # Enforce mode (without --advisory/--report) fails on findings in touched modules.
        code_enf, _, err_enf = self.run_main("--base", "origin/main")
        self.assertEqual(code_enf, 1)
        self.assertIn("Cslib.Crypto.Foo.isPPT_sample", err_enf)

        # Clean scoped rule passes in enforce mode.
        code_ok, out_ok, err_ok = self.run_main(
            "--base", "origin/main", "--rule", "ideal-headline-standin"
        )
        self.assertEqual((code_ok, err_ok), (0, ""))
        self.assertIn("0 semantic notice(s)", out_ok)

    def test_json_and_summary_json_outputs(self) -> None:
        json_path = self.tmp / "out.json"
        code, out, err = self.run_main(
            "--report", "--json", str(json_path), "--summary-json"
        )
        self.assertEqual((code, err), (0, ""))
        summary = json.loads(out)
        self.assertEqual(summary["findings"], 3)
        self.assertEqual(summary["modules_scanned"], 4)
        self.assertEqual(summary["declarations_scanned"], 120)
        self.assertEqual(
            summary["findings_by_rule"],
            {
                "fixed-digest-asymptotic-crhf": 1,
                "frozen-domain-ppt": 1,
                "unread-structure-field": 1,
            },
        )
        full = json.loads(json_path.read_text(encoding="utf-8"))
        self.assertEqual(full["schema_version"], 1)
        self.assertEqual(full["tool"], "check_elaborated_semantics")
        self.assertEqual(len(full["hits"]), 3)

        with self.assertRaises(SystemExit) as raised:
            self.run_main("--json", "-", "--summary-json")
        self.assertEqual(raised.exception.code, 2)

    def test_advisory_mode_fails_closed_on_missing_or_corrupt_scan(self) -> None:
        missing = self.tmp / "missing.jsonl"
        missing.write_text(
            json.dumps({"theorems": 0, "modules": 0, "missing": ["CslibFrontier.X"]}) + "\n",
            encoding="utf-8",
        )
        with self.assertRaises(SystemExit) as raised:
            self.run_main("--advisory", scan_file=missing)
        self.assertIn("build outputs are missing", str(raised.exception.code))

        truncated = self.tmp / "empty.jsonl"
        truncated.write_text("", encoding="utf-8")
        with self.assertRaises(SystemExit) as raised:
            self.run_main("--advisory", scan_file=truncated)
        self.assertIn("missing summary row", str(raised.exception.code))

        bad_json = self.tmp / "bad.jsonl"
        bad_json.write_text("{not-json\n", encoding="utf-8")
        with self.assertRaises(SystemExit) as raised:
            self.run_main("--advisory", scan_file=bad_json)
        self.assertIn("invalid SecurityPremises --semantic scan output", str(raised.exception.code))

        with self.assertRaises(SystemExit) as raised:
            self.run_main("--advisory", scan_file=self.tmp / "nonexistent.jsonl")
        self.assertIn("cannot read scan output", str(raised.exception.code))

    def test_checker_changed_scopes_to_every_module(self) -> None:
        with mock.patch.object(sem, "_checker_changed", return_value=True):
            code, out, _ = self.run_main("--advisory")
        self.assertEqual(code, 0)
        self.assertIn("every module is reported", out)
        self.assertIn("Cslib.Bar.Record.unused", out)


if __name__ == "__main__":
    unittest.main()
