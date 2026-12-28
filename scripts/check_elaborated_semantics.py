#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Advisory elaborated-type semantic faithfulness notices from compiled `.olean` outputs.

Usage: python3 scripts/check_elaborated_semantics.py
           [--base REF | --all | --report | --list [PREFIX]]
           [--advisory] [--rule RULE] [--json FILE] [--summary-json]
           [--github] [--no-build-check] [--scan-output FILE]

Reads the elaborated `.olean` outputs of `CslibFrontier` via `scripts/SecurityPremises.lean
--semantic` (or a precomputed `--scan-output` file written by `security_premises --bundle`) and
surfaces seven advisory semantic faithfulness checks:

* `frozen-domain-ppt`: public theorems and `Prop`-valued definitions applying `IsPPTOn`,
  `IsOraclePPTOn`, or `IsTidyOraclePPT*` to a frozen/finite input encoding or domain (`Unit`,
  `PUnit`, `Empty`, `PEmpty`, `Bool`, constant `Fin k`/`BitVec k`/`BitString k`, `encUnit`,
  `encSubsingleton`, `encBool`, `encFin`, `encBitVec`, compound `Prod`/`Sum`/`Option`/`Subtype`/
  `ULift`/`PLift`, type synonyms unfolded up to 8 steps, non-recursive finite enumeration,
  structure, or inductive domains up to depth 4, and encoding aliases retained in the loaded
  Crypto environment). Scope note: opaque/axiom types whose finiteness comes only from a
  `[Fintype]`/`[Finite]` instance, function domains, and non-Crypto encoding definitions whose
  bodies are dropped during loading are not detected.
* `fixed-digest-asymptotic-crhf`: public Crypto theorems and `Prop`-valued definitions applying
  `CollisionResistantForOn`/`CollisionResistantFor` (or `*CollisionResistant*`/`*KeyCommitting*`
  families with a `Param : Type _` or `Digest : _ -> Type _` binder) with a frozen `Param` or a
  constant non-variable-length `Digest`.
* `post-adversary-exists`: public Crypto theorems quantifying an adversary in leading `∀` binders
  followed by a top-level `∃` in the positive conclusion (excluding duplicates already reported by
  `check_security_premises.py`). Scope note: adversary binders are recognized by type-name and
  program-variable/binder-name heuristics (skipping known unpack/advice/PPT helper names), so
  adversaries typed under generic or excluded names (such as `*State`, `*View`, or `*Query`) are
  not flagged.
* `unguarded-junk-op-in-prop`: public theorems and `Prop`-valued definitions using totalized
  Mathlib junk operators (`sInf`/`iInf`/`sSup`/`iSup` on `Real`/`Int`/`Rat`/`EReal`,
  `MeasureTheory.integral`, `ENNReal.toReal`, `ENNReal.ofReal`, `Real.log`/`Real.logb`,
  `deriv`/`derivWithin`, `Int.toNat`, `tsum`) without an appropriate guard in the antecedent `∀`
  hypotheses.
* `toy-nonvacuity-witness`: non-vacuity/inhabitation/witness theorems using an uninhabited domain
  or witnessing an existential/`Nonempty` solely with trivial/0-length constants.
* `unread-structure-field`: non-`Prop`, non-class `structure` fields in `CslibFrontier` that are
  never read via `.const`, `.proj`, or `casesOn`/`recOn`/`rec` across the loaded modules. Note that
  the default `CslibFrontier` scan reads library modules only, so fields read solely by
  `CslibFrontierTests` or `CslibFrontierResults` are reported as advisory notices.
* `ideal-headline-standin`: public Crypto theorems ending in `_ideal` that state a `negligible` or
  `indistinguishable` security claim (up to 5 definition unfoldings) without a non-`_ideal`
  companion theorem in the same module. Scope note: relies on the `_ideal` naming convention and
  skips algebraic/bridge helper names (`closeTo_*`, `eval_*`, `*_of_ideal`, etc.), so differently
  named ideal stand-ins or companions in another module are not tracked.

This check is advisory on pull requests (`--base REF --advisory`): findings are prompts for a
reviewer and exit 0, while missing build outputs, malformed scan files, or Lean runner crashes fail
closed with a non-zero exit status.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import json
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_hardness_assumptions as cha  # noqa: E402
import check_security_premises as csp  # noqa: E402
from github_actions import escape_github  # noqa: E402
import lean_outputs as lo  # noqa: E402

RULES: tuple[str, ...] = (
    "frozen-domain-ppt",
    "fixed-digest-asymptotic-crhf",
    "post-adversary-exists",
    "unguarded-junk-op-in-prop",
    "toy-nonvacuity-witness",
    "unread-structure-field",
    "ideal-headline-standin",
)
RULE_SET = frozenset(RULES)
CHECKER_FILES = frozenset({csp.TOOL, "scripts/check_elaborated_semantics.py"})
MAX_GITHUB_NOTICES = 20


@dataclass(frozen=True)
class SemanticHit:
    """One elaborated-type semantic faithfulness finding."""

    rule: str
    name: str
    path: str
    line: int
    detail: str


def parse(output: str) -> tuple[list[SemanticHit], dict]:
    """Parse `SecurityPremises --semantic` JSONL rows and trailing summary line."""
    hits: list[SemanticHit] = []
    summary: dict = {}
    for raw_line in output.splitlines():
        if not raw_line.strip():
            continue
        row = json.loads(raw_line)
        if not isinstance(row, dict):
            raise TypeError(f"expected JSON object row, got {type(row).__name__}")
        if "r" not in row:
            if not ({"theorems", "modules", "missing"} <= row.keys()):
                raise ValueError(f"unexpected semantic scan row keys: {sorted(row)}")
            summary = row
            continue
        required = ("r", "n", "m", "l", "d")
        if any(k not in row for k in required):
            raise ValueError(f"semantic scan row missing keys: {sorted(row)}")
        rule, name, module, line, detail = row["r"], row["n"], row["m"], row["l"], row["d"]
        if (
            not isinstance(rule, str)
            or not isinstance(name, str)
            or not isinstance(module, str)
            or isinstance(line, bool)
            or not isinstance(line, int)
            or not isinstance(detail, str)
        ):
            raise TypeError(f"malformed semantic scan row types: {row!r}")
        if rule not in RULE_SET:
            raise ValueError(f"unknown semantic rule {rule!r}")
        hits.append(SemanticHit(rule, name, csp.module_path(module), line, detail))
    hits.sort(key=lambda h: (h.path, h.line, h.name, h.rule, h.detail))
    return hits, summary


def _hits_from_output(output: str, source: str = csp.TOOL) -> tuple[list[SemanticHit], dict]:
    hits, summary = parse(output)
    csp.validate_scan_summary(summary, source)
    return hits, summary


def load_scan_output(path: Path) -> tuple[list[SemanticHit], dict]:
    """Read precomputed `SecurityPremises --semantic` stdout from `path`."""
    return csp.load_scan_file(path, _hits_from_output, label="--semantic")


def scan(root: Path, build_dir: Path) -> tuple[list[SemanticHit], dict]:
    """Run the compiled Lean reader (`--semantic`) over every library module."""
    upstream = root / ".lake/packages/cslib/.lake/build/lib/lean"
    lines = cha.context_modules(upstream) + csp.library_modules(root)
    output = csp.run_lean_scan(root, build_dir, lines, "--semantic")
    return _hits_from_output(output)


def filter_hits(
    hits: list[SemanticHit],
    *,
    paths: set[str] | None = None,
    rules: set[str] | None = None,
    prefix: str | None = None,
) -> list[SemanticHit]:
    """Filter semantic findings by scoped module paths, rule names, and/or path prefix."""
    out: list[SemanticHit] = []
    for hit in hits:
        if paths is not None and hit.path not in paths:
            continue
        if rules is not None and hit.rule not in rules:
            continue
        if prefix is not None and not hit.path.startswith(prefix):
            continue
        out.append(hit)
    return out


def describe(hit: SemanticHit) -> str:
    return f"  [{hit.rule}] {hit.path}:{hit.line}: {hit.name} -- {hit.detail}"


def format_report(hits: list[SemanticHit], *, advisory: bool = True) -> str:
    if not hits:
        return ""
    header = (
        "Elaborated-type semantic faithfulness notices (advisory; each item is a prompt for review, "
        "not a failure):"
        if advisory
        else "Elaborated-type semantic faithfulness findings:"
    )
    by_rule = Counter(h.rule for h in hits)
    breakdown = ", ".join(f"{rule}={count}" for rule, count in sorted(by_rule.items()))
    lines = [header, f"  Summary by rule: {breakdown}", ""]
    lines.extend(describe(h) for h in hits)
    return "\n".join(lines)


def format_github_notices(hits: list[SemanticHit], *, limit: int = MAX_GITHUB_NOTICES) -> list[str]:
    """Render GitHub Actions `::notice` commands with proper escaping."""
    if not hits:
        return []
    lines: list[str] = []
    for hit in hits[:limit]:
        title = escape_github(f"Elaborated semantic ({hit.rule})", prop=True)
        file_prop = escape_github(hit.path, prop=True)
        msg = escape_github(f"{hit.name}: {hit.detail}")
        if hit.line > 0:
            lines.append(f"::notice file={file_prop},line={hit.line},title={title}::{msg}")
        else:
            lines.append(f"::notice file={file_prop},title={title}::{msg}")
    if len(hits) > limit:
        title = escape_github("Elaborated semantic notices (advisory)", prop=True)
        msg = escape_github(
            f"{len(hits)} total elaborated semantic notice(s) in checked modules "
            f"(showing first {limit}; see step log for the complete list)."
        )
        lines.append(f"::notice title={title}::{msg}")
    return lines


def summary_data(
    scoped_hits: list[SemanticHit],
    all_hits: list[SemanticHit],
    scan_summary: dict,
    *,
    scope_text: str,
    rules_filter: list[str] | None = None,
) -> dict:
    by_rule = Counter(h.rule for h in scoped_hits)
    all_by_rule = Counter(h.rule for h in all_hits)
    data: dict = {
        "scope": scope_text,
        "findings": len(scoped_hits),
        "findings_by_rule": dict(sorted(by_rule.items())),
        "total_findings": len(all_hits),
        "total_findings_by_rule": dict(sorted(all_by_rule.items())),
        "modules_scanned": scan_summary.get("modules", 0),
        "declarations_scanned": scan_summary.get("theorems", 0),
        "ok": len(scoped_hits) == 0,
    }
    if rules_filter:
        data["rules"] = sorted(rules_filter)
    return data


def json_report(
    mode: str,
    scoped_hits: list[SemanticHit],
    all_hits: list[SemanticHit],
    scan_summary: dict,
    *,
    scope_text: str,
    rules_filter: list[str] | None = None,
) -> dict:
    return {
        "schema_version": 1,
        "tool": "check_elaborated_semantics",
        "mode": mode,
        "summary": summary_data(
            scoped_hits, all_hits, scan_summary, scope_text=scope_text, rules_filter=rules_filter
        ),
        "hits": [
            {
                "rule": h.rule,
                "name": h.name,
                "module": h.path,
                "line": h.line,
                "detail": h.detail,
            }
            for h in scoped_hits
        ],
    }


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument(
        "--base",
        default="origin/main",
        help="check the modules changed since the merge base with this revision "
        "(default origin/main)",
    )
    scope.add_argument("--all", action="store_true", help="check every module")
    scope.add_argument(
        "--report",
        action="store_true",
        help="report every finding across the library and succeed",
    )
    scope.add_argument(
        "--list",
        nargs="?",
        const="",
        metavar="PREFIX",
        help="list every finding in modules under path PREFIX and succeed",
    )
    parser.add_argument(
        "--advisory",
        action="store_true",
        help="print findings as prompts for a reviewer and exit 0",
    )
    parser.add_argument(
        "--rule",
        action="append",
        choices=RULES,
        dest="rules",
        metavar="RULE",
        help="restrict output to one or more semantic rules: " + ", ".join(RULES),
    )
    parser.add_argument(
        "--json",
        metavar="FILE",
        help="write structured semantic findings JSON to FILE (or `-` for stdout)",
    )
    parser.add_argument(
        "--summary-json",
        action="store_true",
        help="print compact JSON metrics to stdout",
    )
    parser.add_argument(
        "--github",
        action="store_true",
        help="emit GitHub Actions ::notice workflow annotations",
    )
    parser.add_argument(
        "--no-build-check",
        action="store_true",
        help="do not check that the build outputs are current",
    )
    parser.add_argument(
        "--scan-output",
        type=Path,
        default=None,
        metavar="FILE",
        help=f"read precomputed `{csp.TOOL} --semantic` output from FILE instead of spawning Lean",
    )
    return parser


def _checker_changed(root: Path, ref: str) -> bool:
    return csp.checker_changed(root, ref, CHECKER_FILES)


def main(argv: list[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)
    if args.json == "-" and args.summary_json:
        parser.error("--json - and --summary-json both write JSON to stdout")
    csp.require_build_outputs(args.no_build_check)
    all_hits, scan_summary = (
        load_scan_output(args.scan_output)
        if args.scan_output is not None
        else scan(ROOT, lo.DEFAULT_BUILD_DIR)
    )
    rules_set = set(args.rules) if args.rules else None
    all_filtered = filter_hits(all_hits, rules=rules_set)
    stdout_json = args.json == "-" or args.summary_json
    in_gha = args.github or (args.advisory and os.environ.get("GITHUB_ACTIONS") == "true")

    if args.list is not None:
        chosen = filter_hits(all_filtered, prefix=args.list)
        scope_text = args.list or "all"
        if not csp.emit_json_outputs(
            args,
            lambda: json_report(
                "list", chosen, all_filtered, scan_summary, scope_text=scope_text,
                rules_filter=args.rules,
            ),
            lambda: summary_data(
                chosen, all_filtered, scan_summary, scope_text=scope_text,
                rules_filter=args.rules,
            ),
        ):
            for hit in chosen:
                print(describe(hit))
            print(f"{len(chosen)} semantic notice(s)")
        return 0

    paths, scope_text = csp.resolve_scoped_paths(
        args, ROOT, _checker_changed, "elaborated-semantic", stdout_json
    )
    scoped_hits = filter_hits(all_filtered, paths=paths)
    mode_name = "report" if args.report else ("advisory" if args.advisory else "enforce")
    csp.emit_json_outputs(
        args,
        lambda: json_report(
            mode_name, scoped_hits, all_filtered, scan_summary, scope_text=scope_text,
            rules_filter=args.rules,
        ),
        lambda: summary_data(
            scoped_hits, all_filtered, scan_summary, scope_text=scope_text,
            rules_filter=args.rules,
        ),
    )

    if args.report:
        if not stdout_json:
            if scoped_hits:
                print(format_report(scoped_hits, advisory=True) + "\n")
            print(
                f"{len(scoped_hits)} semantic notice(s) across {scope_text}; "
                "report only, nothing is enforced."
            )
        return 0

    if args.advisory:
        if not stdout_json:
            if scoped_hits:
                print(format_report(scoped_hits, advisory=True) + "\n")
                if in_gha:
                    for notice in format_github_notices(scoped_hits):
                        print(notice)
            elsewhere = len(all_filtered) - len(scoped_hits)
            print(
                f"{len(scoped_hits)} semantic notice(s) in {scope_text}; "
                "advisory, nothing is enforced."
                + (
                    f" {elsewhere} more notice(s) in untouched modules; `--report` lists them."
                    if elsewhere > 0
                    else ""
                )
            )
        return 0

    if scoped_hits:
        if not stdout_json:
            print(format_report(scoped_hits, advisory=False), file=sys.stderr)
            if in_gha:
                for notice in format_github_notices(scoped_hits):
                    print(notice)
        return 1

    if not stdout_json:
        print(f"0 semantic notice(s) in {scope_text}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
