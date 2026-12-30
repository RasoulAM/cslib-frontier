# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for `scripts/check_semantic_advisory.py`."""

from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_semantic_advisory as csa  # noqa: E402


class SemanticAdvisoryRuleTests(unittest.TestCase):
    """Positive and negative unit tests for the 4 source-native semantic advisory rules."""

    def _scan_one(
        self,
        rel: str,
        text: str,
        *,
        rule: str | None = None,
        added_lines: set[int] | None = None,
    ) -> list[csa.Finding]:
        rules = frozenset({rule}) if rule else frozenset(csa.ALL_RULES)
        return csa.scan_texts(
            {rel: text},
            added_lines_by_file={rel: added_lines},
            rules=rules,
        )

    # --- Rule 1: unguarded-counter-wrap ---------------------------------------------------------

    def test_unguarded_counter_wrap_positives(self):
        cases = [
            (
                "mod_2_pow_32_no_space",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "def nextCtr (c : Nat) : Nat := (c + 1) % 2^32\n",
            ),
            (
                "mod_2_pow_32_spaced",
                "CslibFrontier/Crypto/Primitives/Demo.lean",
                "def nextCtr (c : Nat) : Nat := (c + 1) % 2 ^ 32\n",
            ),
            (
                "mod_4294967296",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "def nextCtr (c : Nat) : Nat := (c + 1) % 4294967296\n",
            ),
            (
                "uint32_counter_inc",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "def step (ctr : UInt32) : UInt32 := ctr + 1\n",
            ),
            (
                "bare_dkLen_without_bound_still_flagged",
                "CslibFrontier/Crypto/Primitives/Demo.lean",
                "def derive (dkLen : Nat) (ctr : UInt32) : UInt32 := ctr + 1\n",
            ),
            (
                "nested_parens_uint32_ofNat",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "def step (x ctr : Nat) : UInt32 := UInt32.ofNat (f (x) + ctr)\n",
            ),
            (
                "uint32_type_annot_inc",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "def step (x ctr : UInt32) : UInt32 := (x + ctr : UInt32)\n",
            ),
            (
                "rfc_listXor",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "/-- Follows RFC 9420 Section 7. -/\ndef mask (n : Nat) (a b : List Bool) := BitString.listXor n [a, b]\n",
            ),
            (
                "rfc_zipWith_xor",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "/-- Implements [RFC8439] stream encryption. -/\ndef xorBytes (a b : List UInt8) := List.zipWith (· ^^^ ·) a b\n",
            ),
            (
                "rfc_dot_zipWith_bool_xor",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "/-- Implements RFC 9180 xor. -/\ndef xorBits (a b : List Bool) := a.zipWith (· ^^ ·) b\n",
            ),
        ]
        for label, rel, src in cases:
            with self.subTest(case=label):
                hits = self._scan_one(rel, src, rule="unguarded-counter-wrap")
                self.assertEqual(len(hits), 1, hits)
                self.assertEqual(hits[0].rule, "unguarded-counter-wrap")

    def test_unguarded_counter_wrap_negatives(self):
        cases = [
            (
                "guarded_lt_2_32",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "def nextCtr (c : Nat) (h : c + 1 < 2 ^ 32) : Nat := (c + 1) % 2 ^ 32\n",
            ),
            (
                "guarded_P_MAX",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "def encrypt (P_MAX : Nat) (c : Nat) : Nat := (c + 1) % 2 ^ 32\n",
            ),
            (
                "guarded_A_MAX",
                "CslibFrontier/Crypto/Primitives/Demo.lean",
                "def derive (A_MAX : Nat) (ctr : UInt32) : UInt32 := ctr + 1\n",
            ),
            (
                "guarded_bounded_dkLen",
                "CslibFrontier/Crypto/Primitives/Demo.lean",
                "def derive (dkLen hLen : Nat) (h : dkLen ≤ (2 ^ 32 - 1) * hLen) (ctr : UInt32) : UInt32 := ctr + 1\n",
            ),
            (
                "non_rfc_listXor",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "/-- Abstract toy protocol. -/\ndef mask (n : Nat) (a b : List Bool) := BitString.listXor n [a, b]\n",
            ),
            (
                "theorem_statement_not_def",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "/-- RFC 8439 property. -/\ntheorem mod_eq (c : Nat) : f (c % 2 ^ 32) = f c := rfl\n",
            ),
            (
                "outside_protocols_and_primitives",
                "CslibFrontier/Algorithms/Demo.lean",
                "def nextCtr (c : Nat) : Nat := (c + 1) % 2 ^ 32\n",
            ),
            (
                "commented_wrap",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "-- (c + 1) % 2 ^ 32\ndef ok (c : Nat) : Nat := c\n",
            ),
        ]
        for label, rel, src in cases:
            with self.subTest(case=label):
                hits = self._scan_one(rel, src, rule="unguarded-counter-wrap")
                self.assertEqual(hits, [], hits)

    # --- Rule 2: unused-valid-predicate ---------------------------------------------------------

    def test_unused_valid_predicate(self):
        src_pos = (
            "def ValidParams (n : Nat) : Prop := 0 < n\n"
            "abbrev IsValidKey (k : Nat) : Prop := k < 10\n"
            "structure StateWellFormed : Prop where\n  ok : True\n"
            "def WellFormedState (n : Nat) : Prop := n = 0\n"
            "inductive NodeWF : Prop where\n  | mk : NodeWF\n"
            "def BlockValid (n : Nat) : Prop := n = 0\n"
            "def ValidRec (n : Nat) : Prop := match n with | 0 => True | k + 1 => ValidRec k\n"
            "def IsAIOWF (f : Nat → Nat) : Prop := f 0 = 0\n"
            "def IsIoOWF (f : Nat → Nat) : Prop := f 0 = 0\n"
        )
        hits = self._scan_one("CslibFrontier/Crypto/Demo.lean", src_pos, rule="unused-valid-predicate")
        symbols = {h.symbol for h in hits}
        self.assertEqual(
            symbols,
            {
                "ValidParams",
                "IsValidKey",
                "StateWellFormed",
                "WellFormedState",
                "NodeWF",
                "BlockValid",
                "ValidRec",
            },
        )

        files = {
            "CslibFrontier/Crypto/A.lean": (
                "def ValidLocal (n : Nat) : Prop := 0 < n\n"
                "def ValidCross (n : Nat) : Prop := 0 < n\n"
                "def decidableS2SValid : Bool := true\n"
                "theorem useLocal (h : ValidLocal 1) : True := trivial\n"
            ),
            "CslibFrontier/Crypto/B.lean": (
                "theorem useCross (h : ValidCross 1) : True := trivial\n"
            ),
            "CslibFrontierTests/TestA.lean": (
                "def ValidInTests (n : Nat) : Prop := 0 < n\n"
            ),
        }
        hits_neg = csa.scan_texts(files, rules=frozenset({"unused-valid-predicate"}))
        self.assertEqual(hits_neg, [], hits_neg)

    # --- Rule 3: unexposed-security-game --------------------------------------------------------

    def test_unexposed_security_game(self):
        pos_src = (
            "module\n"
            "public def myIndCpaGame : Nat := 0\n"
            "public noncomputable def myExperiment : Nat := 0\n"
            "public section\n"
            "def myAdvantage : Nat := 0\n"
            "def myScheme : Nat := 0\n"
            "def myProtocol : Nat := 0\n"
            "end\n"
        )
        hits = self._scan_one("CslibFrontier/Crypto/Demo.lean", pos_src, rule="unexposed-security-game")
        self.assertEqual(
            [h.symbol for h in hits],
            ["myIndCpaGame", "myExperiment", "myAdvantage", "myScheme", "myProtocol"],
        )

        neg_src = (
            "module\n"
            "@[expose] public def exposedGame : Nat := 0\n"
            "@[simp,\n  expose]\n"
            "public noncomputable def multilineExposedExperiment : Nat := 0\n"
            "public abbrev abbrevAdvantage : Nat := 0\n"
            "private def privateScheme : Nat := 0\n"
            "def defaultPrivateProtocol : Nat := 0\n"
            "public def regularHelper : Nat := 0\n"
            "public def attrExposedGame : Nat := 0\n"
            "attribute [expose] attrExposedGame\n"
            "@[expose] public section\n"
            "def sectionExposedGame : Nat := 0\n"
            "end\n"
        )
        self.assertEqual(
            self._scan_one("CslibFrontier/Crypto/Demo.lean", neg_src, rule="unexposed-security-game"),
            [],
        )
        attr_edge_src = (
            "module\n"
            "public def removedExposeGame : Nat := 0\n"
            "attribute [-expose] removedExposeGame\n"
            "public def localExposeGame : Nat := 0\n"
            "local attribute [expose] localExposeGame\n"
            "public def localInsideExposeGame : Nat := 0\n"
            "attribute [local expose] localInsideExposeGame\n"
            "public def scopedInsideExposeGame : Nat := 0\n"
            "attribute [scoped expose] scopedInsideExposeGame\n"
            "public def cmdScopedExposeGame : Nat := 0\n"
            "attribute [expose] cmdScopedExposeGame in theorem helper : True := trivial\n"
            "namespace Foo\n"
            "attribute [expose] myGame\n"
            "end Foo\n"
            "namespace Bar\n"
            "public def myGame : Nat := 0\n"
            "end Bar\n"
            "attribute [expose] Baz.myGame\n"
        )
        self.assertEqual(
            [h.symbol for h in self._scan_one("CslibFrontier/Crypto/Demo.lean", attr_edge_src, rule="unexposed-security-game")],
            [
                "removedExposeGame",
                "localExposeGame",
                "localInsideExposeGame",
                "scopedInsideExposeGame",
                "cmdScopedExposeGame",
                "Bar.myGame",
            ],
        )
        classic_src = "def classicGame : Nat := 0\n"
        self.assertEqual(
            self._scan_one("CslibFrontier/Crypto/Classic.lean", classic_src, rule="unexposed-security-game"),
            [],
        )
        self.assertEqual(
            self._scan_one("CslibFrontier/Algorithms/Demo.lean", pos_src, rule="unexposed-security-game"),
            [],
        )

    # --- Rule 4: register-result-overclaim ------------------------------------------------------

    def test_register_result_overclaim(self):
        pos_cases = [
            (
                "agentReviewed_todo",
                'register_result "demo-a" where\n'
                '  title := "Demo"\n'
                '  review := .agentReviewed\n'
                '  scope := "TODO: finish reduction"\n',
            ),
            (
                "externalAgentReviewed_sorry",
                'register_result "demo-b" where\n'
                '  title := "Demo"\n'
                '  review := .externalAgentReviewed\n'
                '  scope := "uses sorry in helper"\n',
            ),
            (
                "humanReviewed_partial",
                'register_result "demo-c" where\n'
                '  title := "Demo"\n'
                '  review := .humanReviewed\n'
                '  scope := "partial formalization of Theorem 1"\n',
            ),
            (
                "agentReviewed_axiom",
                'register_result "demo-d" where\n'
                '  title := "Demo"\n'
                '  review := .agentReviewed\n'
                '  scope := "relies on custom axiom"\n',
            ),
            (
                "agentReviewed_tbd",
                'register_result "demo-e" where\n'
                '  title := "Demo"\n'
                '  review := .agentReviewed\n'
                '  scope := "locator TBD"\n',
            ),
            (
                "humanReviewed_only_partially",
                'register_result "demo-f" where\n'
                '  title := "Demo"\n'
                '  review := .humanReviewed\n'
                '  scope := "only partially formalized"\n',
            ),
            (
                "escaped_newline_before_todo",
                'register_result "demo-g" where\n'
                '  title := "Demo"\n'
                '  review := .agentReviewed\n'
                '  scope := "line1\\nTODO finish"\n',
            ),
        ]
        for label, src in pos_cases:
            with self.subTest(pos=label):
                hits = self._scan_one("CslibFrontierResults/Entries/Demo.lean", src, rule="register-result-overclaim")
                self.assertEqual(len(hits), 1, hits)
                self.assertEqual(hits[0].rule, "register-result-overclaim")

        neg_cases = [
            (
                "recorded_with_todo",
                'register_result "demo-ok-1" where\n'
                '  title := "Demo"\n'
                '  review := .recorded\n'
                '  scope := "TODO: check locator"\n',
            ),
            (
                "agentReviewed_math_partial_and_axiom_free",
                'register_result "partial-sums-demo" where\n'
                '  title := "Partial-derivative and Partial Match lower bound"\n'
                '  review := .agentReviewed\n'
                '  scope := "Proves Boolean-axiom-free refutation lower bound for partial-synchrony."\n',
            ),
            (
                "agentReviewed_sorry_free_and_no_custom_axioms",
                'register_result "clean-negated" where\n'
                '  title := "Clean theorem"\n'
                '  review := .agentReviewed\n'
                '  scope := "Complete sorry-free proof with no `sorry` or custom axioms (without extra axioms)."\n',
            ),
            (
                "trailing_todo_comment_before_next_entry_does_not_bleed",
                'register_result "entry-a" where\n'
                '  title := "Entry A"\n'
                '  review := .agentReviewed\n'
                '  scope := "Complete proof."\n\n'
                '-- TODO: review Entry B next\n'
                'register_result "entry-b" where\n'
                '  title := "Entry B"\n'
                '  review := .recorded\n'
                '  scope := "Draft."\n',
            ),
        ]
        for label, src in neg_cases:
            with self.subTest(neg=label):
                hits = self._scan_one("CslibFrontierResults/Entries/Demo.lean", src, rule="register-result-overclaim")
                self.assertEqual(hits, [], hits)
        self.assertEqual(
            self._scan_one("CslibFrontierResults/Registry.lean", pos_cases[0][1], rule="register-result-overclaim"),
            [],
        )

    def test_linear_time_on_adversarial_inputs(self):
        # Regression guard for nested/unclosed/adversarial inputs across all 4 rules.
        for label, src, rel, rule in (
            (
                "unclosed_attr_expose",
                "module\nattribute [" + "expose " * 2000 + "\npublic def myGame : Nat := 0\n",
                "CslibFrontier/Crypto/Q.lean",
                "unexposed-security-game",
            ),
            (
                "open_in_chain",
                "module\n" + "open A in " * 1500 + "public def myGame : Nat := 0\n",
                "CslibFrontier/Crypto/Q.lean",
                "unexposed-security-game",
            ),
            (
                "rfc_spaces",
                "-- RFC" + " " * 4000 + "x\npublic def f (a b : List Bool) := listXor a b\n",
                "CslibFrontier/Crypto/Protocols/Q.lean",
                "unguarded-counter-wrap",
            ),
            (
                "unclosed_uint32_ofnat",
                "public def f (ctr : Nat) := " + "UInt32.ofNat (" * 1500 + "ctr + 1\n",
                "CslibFrontier/Crypto/Primitives/Q.lean",
                "unguarded-counter-wrap",
            ),
            (
                "balanced_nested_uint32_ofnat",
                "public def f (ctr : Nat) := " + "UInt32.ofNat (" * 1500 + "ctr + 1" + ")" * 1500 + "\n",
                "CslibFrontier/Crypto/Primitives/Q.lean",
                "unguarded-counter-wrap",
            ),
            (
                "balanced_nested_uint32_annot",
                "public def f (ctr : UInt32) := " + "(" * 1500 + "ctr + 1" + " : UInt32)" * 1500 + "\n",
                "CslibFrontier/Crypto/Primitives/Q.lean",
                "unguarded-counter-wrap",
            ),
            (
                "suppressed_mod_2_32_round_const",
                "public def f (c : Nat) := " + "(c % 2^32) + " * 2000 + "roundConstants\n",
                "CslibFrontier/Crypto/Primitives/Q.lean",
                "unguarded-counter-wrap",
            ),
            (
                "suppressed_nested_uint32_ofnat_window_guard",
                "public def f (ctr : Nat) := "
                + "UInt32.ofNat (" * 1500
                + "ctr + 1"
                + ")" * 1500
                + "\npublic def g (P_MAX : Nat) := P_MAX\n",
                "CslibFrontier/Crypto/Primitives/Q.lean",
                "unguarded-counter-wrap",
            ),
            (
                "suppressed_mod_2_32_window_guard",
                "public def f (c : Nat) := "
                + "(c % 2^32) + " * 2000
                + "0\npublic def g (P_MAX : Nat) := P_MAX\n",
                "CslibFrontier/Crypto/Primitives/Q.lean",
                "unguarded-counter-wrap",
            ),
            (
                "deep_empty_sections",
                "section\n" * 1500 + "public def myGame : Nat := 0\n" + "end\n" * 1500,
                "CslibFrontier/Crypto/Q.lean",
                "unexposed-security-game",
            ),
            (
                "sorry_spaces_registry",
                'register_result "q" where\n  review := .agentReviewed\n  scope := "sorry'
                + " " * 4000
                + 'x"\n',
                "CslibFrontierResults/Entries/Q.lean",
                "register-result-overclaim",
            ),
        ):
            with self.subTest(case=label, rule=rule):
                self._scan_one(rel, src, rule=rule)


class SemanticAdvisoryCLITests(unittest.TestCase):
    """End-to-end CLI, git-diff hunk scoping, GitHub formatting, and strict-mode tests."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="semantic-advisory-test-")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "maintenance.auto", "false")
        self.git("config", "gc.auto", "0")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.invalid")

    def git(self, *args: str) -> str:
        res = subprocess.run(
            ["git", "-C", str(self.root), *args],
            text=True,
            capture_output=True,
            check=True,
        )
        return res.stdout

    def write(self, rel: str, text: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def _run_cli(self, argv: list[str], *, env_extra: dict[str, str] | None = None) -> tuple[int, str]:
        buf = io.StringIO()
        old_env = os.environ.copy()
        try:
            os.environ.pop("GITHUB_STEP_SUMMARY", None)
            if env_extra:
                os.environ.update(env_extra)
            with redirect_stdout(buf):
                rc = csa.main(["--root", str(self.root), *argv])
        finally:
            os.environ.clear()
            os.environ.update(old_env)
        return rc, buf.getvalue()

    def test_base_diff_scoping_ignores_untouched_legacy_and_proof_edits(self):
        self.write(
            "CslibFrontier/Crypto/Protocols/Legacy.lean",
            "module\n"
            "public def legacyGame : Nat := 0\n"
            "public theorem legacyProof (c : Nat) : c = c := by\n"
            "  rfl\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        base_sha = self.git("rev-parse", "HEAD").strip()

        # Edit only the proof body -> must emit 0 findings.
        self.write(
            "CslibFrontier/Crypto/Protocols/Legacy.lean",
            "module\n"
            "public def legacyGame : Nat := 0\n"
            "public theorem legacyProof (c : Nat) : c = c := by\n"
            "  have _ := (c + 1) % 2 ^ 32\n"
            "  rfl\n",
        )
        rc, out = self._run_cli(["--base", base_sha, "--json"])
        self.assertEqual(rc, 0)
        data = json.loads(out)
        self.assertEqual(data["total_findings"], 0, data)

        # Add a genuinely new unexposed protocol in Legacy and a counter wrap in NewFile.
        self.write(
            "CslibFrontier/Crypto/Protocols/Legacy.lean",
            "module\n"
            "public def legacyGame : Nat := 0\n"
            "public theorem legacyProof (c : Nat) : c = c := by\n"
            "  rfl\n"
            "public def freshProtocol : Nat := 1\n",
        )
        self.write(
            "CslibFrontier/Crypto/Protocols/NewFile.lean",
            "module\n"
            "public def nextCtr (c : Nat) : Nat := (c + 1) % 2 ^ 32\n",
        )
        rc, out = self._run_cli(["--base", base_sha, "--json"])
        self.assertEqual(rc, 0)
        data = json.loads(out)
        found = {(f["rule"], f["path"], f["symbol"]) for f in data["findings"]}
        self.assertEqual(
            found,
            {
                ("unexposed-security-game", "CslibFrontier/Crypto/Protocols/Legacy.lean", "freshProtocol"),
                ("unguarded-counter-wrap", "CslibFrontier/Crypto/Protocols/NewFile.lean", "nextCtr"),
            },
        )
        rc_all, out_all = self._run_cli(["--all", "--json"])
        self.assertEqual(rc_all, 0)
        all_syms = {f["symbol"] for f in json.loads(out_all)["findings"]}
        self.assertEqual(all_syms, {"legacyGame", "freshProtocol", "nextCtr"})

    def test_cli_stats_github_summary_and_strict_modes(self):
        self.write(
            "CslibFrontier/Crypto/Demo.lean",
            "module\n"
            "public def leakedGame : Nat := 0\n",
        )
        self.write(
            "CslibFrontierResults/Entries/Demo.lean",
            'register_result "overclaim-demo" where\n'
            '  title := "Demo"\n'
            '  review := .agentReviewed\n'
            '  scope := "TODO: complete proof"\n',
        )

        rc_adv, out_stats = self._run_cli(["--all", "--stats"])
        self.assertEqual(rc_adv, 0)
        self.assertIn("unexposed-security-game", out_stats)
        self.assertIn("register-result-overclaim", out_stats)

        rc_strict, _ = self._run_cli(["--all", "--strict"])
        self.assertEqual(rc_strict, 1)

        step_summary = self.root / "step_summary.md"
        extra_summary = self.root / "extra_summary.md"
        rc_gh, out_gh = self._run_cli(
            ["--all", "--github", "--summary-file", str(extra_summary)],
            env_extra={"GITHUB_STEP_SUMMARY": str(step_summary)},
        )
        self.assertEqual(rc_gh, 0)
        self.assertIn("::notice file=CslibFrontier/Crypto/Demo.lean,line=2,", out_gh)
        self.assertIn("title=Semantic advisory%3A unexposed-security-game::", out_gh)
        for path in (step_summary, extra_summary):
            md = path.read_text(encoding="utf-8")
            self.assertIn("### Semantic faithfulness notices (advisory)", md)
            self.assertIn("`unexposed-security-game`", md)
            self.assertIn("`register-result-overclaim`", md)

    def test_strict_exits_zero_when_clean(self):
        self.write(
            "CslibFrontier/Crypto/Clean.lean",
            "module\n@[expose] public def cleanGame : Nat := 0\n",
        )
        rc, out = self._run_cli(["--all", "--strict"])
        self.assertEqual(rc, 0, out)
        self.assertIn("No semantic faithfulness advisories", out)

    def test_base_mode_cross_file_caller_and_preexisting_edit(self):
        self.write(
            "CslibFrontier/Crypto/Defs.lean",
            "module\n"
            "public def ValidOld (n : Nat) : Prop := 0 < n\n",
        )
        self.write(
            "CslibFrontier/Crypto/Caller.lean",
            "module\n"
            "public theorem uses_old (h : ValidOld 1) : True := trivial\n"
            "public theorem uses_moved (h : ValidMoved 1) : True := trivial\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        base_sha = self.git("rev-parse", "HEAD").strip()

        self.write(
            "CslibFrontier/Crypto/Defs.lean",
            "module\n"
            "public def ValidOld (n : Nat) : Prop := 1 ≤ n\n"
            "public def ValidBrandNew (n : Nat) : Prop := 0 < n\n",
        )
        self.write(
            "CslibFrontier/Crypto/Defs2.lean",
            "module\n"
            "public def ValidMoved (n : Nat) : Prop := 0 < n\n",
        )
        rc, out = self._run_cli(["--base", base_sha, "--json"])
        self.assertEqual(rc, 0)
        found = {(f["rule"], f["symbol"]) for f in json.loads(out)["findings"]}
        self.assertEqual(found, {("unused-valid-predicate", "ValidBrandNew")})

    def test_github_stdout_and_markdown_sanitize_multiline_injection(self):
        self.write(
            "CslibFrontierResults/Entries/Inject.lean",
            'register_result "bad\\n::error::injected \\| `code` <img src=x> [link](u) '
            + "Z" * 200
            + '" where\n'
            '  title := "Demo"\n'
            '  review := .agentReviewed\n'
            '  scope := "TODO: finish"\n',
        )
        self.write(
            "CslibFrontier/Crypto/Multi.lean",
            "module\n"
            "public def my" + "Long" * 50 + "Game : Nat := 0\n",
        )
        summary = self.root / "summary.md"
        outer_step_summary = self.root / "outer_ci_summary.md"
        old_outer = os.environ.get("GITHUB_STEP_SUMMARY")
        os.environ["GITHUB_STEP_SUMMARY"] = str(outer_step_summary)
        try:
            rc, out = self._run_cli(["--all", "--github", "--summary-file", str(summary)])
        finally:
            if old_outer is None:
                os.environ.pop("GITHUB_STEP_SUMMARY", None)
            else:
                os.environ["GITHUB_STEP_SUMMARY"] = old_outer
        self.assertEqual(rc, 0)
        self.assertFalse(outer_step_summary.exists())
        for line in out.splitlines():
            self.assertFalse(line.startswith("::error::"), f"injected workflow command: {line!r}")
            if line.startswith("::notice"):
                self.assertNotIn("\n", line)
        md = summary.read_text(encoding="utf-8")
        table_rows = [l for l in md.splitlines() if l.startswith("| `CslibFrontier")]
        self.assertEqual(len(table_rows), 2, md)
        inject_rows = [r for r in table_rows if "Inject.lean" in r]
        self.assertEqual(len(inject_rows), 1, table_rows)
        inject_row = inject_rows[0]
        self.assertIn("\\\\\\|", inject_row)
        self.assertIn("&lt;img", inject_row)
        self.assertIn("\\[link\\]", inject_row)
        self.assertNotIn("<img", inject_row)
        self.assertLess(len(inject_row), 450)
        for row in table_rows:
            self.assertNotIn("\r", row)


if __name__ == "__main__":
    unittest.main()
