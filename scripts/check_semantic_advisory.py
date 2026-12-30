#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Deterministic, pure-Python source-native faithfulness advisory checks for Lean sources.

Usage:
  python3 -B scripts/check_semantic_advisory.py [--base REF] [--github] [--summary-file PATH]
  python3 -B scripts/check_semantic_advisory.py --all [--stats] [--json] [--strict]

Runs strictly without Lean compilation, reusing `scripts/lean_source.py`,
`scripts/github_actions.py`, `scripts/proof_lengths.py`,
`scripts/results_registry.py`, and `scripts/check_changed_files.py`.
Exits 0 by default (advisory only); pass `--strict` to exit 1 when findings are present.

Rules (source-native; elaborated-type checks belong in compiled `.olean` scanners):
1. `unguarded-counter-wrap`: newly added code in `CslibFrontier/Crypto/Protocols/` or
   `CslibFrontier/Crypto/Primitives/` using `% 2^32`, `% 2 ^ 32`, `% 4294967296`, or `UInt32`
   counter increments without a nearby explicit `< 2^32`/`P_MAX`/`A_MAX`/`dkLen ≤ ...` guard, or
   `listXor`/`zipWith (· ^^^ ·)` inside RFC-citing protocol files.
2. `unused-valid-predicate`: newly added `def`/`abbrev`/`structure`/`inductive` named
   `Valid*`, `IsValid*`, `*Valid`, `WellFormed*`, `*WellFormed`, or `*WF` (excluding `*OWF`) in
   a changed non-test library file with 0 other occurrences across library files.
3. `unexposed-security-game`: newly added public `def` (not `abbrev`, no `@[expose]`, not
   inside an `@[expose]` section) in a `module`-headed `CslibFrontier/Crypto/` file whose
   name ends with `Game`, `Experiment`, `Advantage`, `Scheme`, or `Protocol`.
4. `register-result-overclaim`: newly added/modified `register_result` block in
   `CslibFrontierResults/` combining `review := .agentReviewed` / `.externalAgentReviewed` /
   `.humanReviewed` with placeholder/gap text (`TODO`, `TBD`, `sorry`, `partial`, `axiom`).
"""

from __future__ import annotations

import argparse
import bisect
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from dataclasses import asdict, dataclass
import json
import multiprocessing
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
_SCRIPTS_DIR = Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

from check_changed_files import (  # noqa: E402
    _consume_attr_block,
    _parse_git_hunks,
    changed_lean_files,
    comparison_base,
    has_module_header,
)
from github_actions import escape_github  # noqa: E402
from lean_source import (  # noqa: E402
    ID_FIRST,
    ID_REST,
    NAME,
    command_starts,
    masks,
    split_scope_name,
)
from proof_lengths import signature_end  # noqa: E402
from results_registry import (  # noqa: E402
    _MASKED_REGISTER_CMD_RE,
    _extract_register_slug,
    _mask_strings_from_masks,
)

TITLE = "Semantic faithfulness notices"
DEFAULT_NOTICE_LIMIT = 20
DEFAULT_WORKERS = min(os.cpu_count() or 4, 16)
PARALLEL_THRESHOLD = 64

ALL_RULES: tuple[str, ...] = (
    "unguarded-counter-wrap",
    "unused-valid-predicate",
    "unexposed-security-game",
    "register-result-overclaim",
)

RULE_SUMMARIES: dict[str, str] = {
    "unguarded-counter-wrap": "Unguarded 32-bit counter wrap or raw list XOR in RFC protocol",
    "unused-valid-predicate": "Validity/well-formedness predicate with 0 other references",
    "unexposed-security-game": "Public Crypto game/scheme/protocol def missing @[expose]",
    "register-result-overclaim": "Reviewed register_result with placeholder/gap text",
}


@dataclass(frozen=True)
class Finding:
    """One semantic faithfulness advisory finding."""

    rule: str
    path: str
    line: int
    symbol: str
    message: str
    snippet: str = ""

    def to_dict(self) -> dict[str, object]:
        return asdict(self)


@dataclass(frozen=True)
class DeclInfo:
    """Parsed top-level Lean declaration metadata."""

    kind: str
    name: str
    full_name: str
    cmd_start: int
    cmd_end: int
    decl_line: int
    sig_end_line: int
    is_public: bool
    is_exposed: bool


@dataclass(frozen=True)
class ValidPredCandidate:
    """Candidate for `unused-valid-predicate` needing cross-file lookup."""

    path: str
    line: int
    name: str
    base_name: str
    snippet: str


# --- Offset and line helpers --------------------------------------------------------------------

def _newline_offsets(text: str) -> list[int]:
    offsets: list[int] = []
    pos = text.find("\n")
    while pos != -1:
        offsets.append(pos)
        pos = text.find("\n", pos + 1)
    return offsets


def _line_of(newlines: list[int], offset: int) -> int:
    return bisect.bisect_left(newlines, offset) + 1


def _collapse_ws(text: str) -> str:
    """Collapse all ASCII/Unicode whitespace (including newlines) into single spaces."""
    return " ".join(text.split())


def _truncate_text(text: str, max_len: int = 120) -> str:
    """Collapse whitespace and cap text length so messages/notices stay bounded."""
    s = _collapse_ws(text)
    if len(s) > max_len:
        return s[: max_len - 3] + "..."
    return s


def _line_snippet(lines: list[str], line_no: int, max_len: int = 120) -> str:
    if 1 <= line_no <= len(lines):
        return _truncate_text(lines[line_no - 1], max_len=max_len)
    return ""


def _mp_context() -> multiprocessing.context.BaseContext | None:
    """Prefer `fork` on POSIX where available to avoid re-importing modules across workers."""
    if "fork" in multiprocessing.get_all_start_methods():
        return multiprocessing.get_context("fork")
    return None


def _lines_touched(added_lines: set[int] | None, start_line: int, end_line: int) -> bool:
    if added_lines is None:
        return True
    return not added_lines.isdisjoint(range(start_line, end_line + 1))


# --- Top-level declaration parser ---------------------------------------------------------------

_IDENT_BOUNDARY_RE = re.compile(rf"(?<![{ID_REST}])[{ID_FIRST}][{ID_REST}]*(?![{ID_REST}])")
_SCOPE_NAME = r"(?:[^ \t«\n]|«[^»\n]*»)+"
_SECTION_CMD = re.compile(rf"^section(?![\w'!?])(?:[ \t]+({_SCOPE_NAME}))?")
_NAMESPACE_CMD = re.compile(rf"^namespace(?![\w'!?])[ \t]+({_SCOPE_NAME})")
_MUTUAL_CMD = re.compile(r"^mutual(?![\w'!?])")
_END_CMD = re.compile(rf"^end(?![\w'!?])(?:[ \t]+({_SCOPE_NAME}))?")
_DECL_KIND_RE = re.compile(
    r"^(theorem|lemma|def|abbrev|structure|class|inductive|coinductive|example|instance|"
    r"opaque|axiom|irreducible_def)\b"
)
_ATTR_CMD_PREFIX_RE = re.compile(r"attribute(?![\w'!?])\s+\[")
_PREFIX_HEAD_RE = re.compile(
    r"(?:open(?:[ \t]+scoped)?|set_option|unset_option|attribute|universe|variable|"
    r"include|omit|#[A-Za-z_]\w*)(?![\w'!?])"
)
_PREFIX_SCAN_RE = re.compile(
    r"(?P<open>[(\[{⟨⦃])|(?P<close>[)\]}⟩⦄])"
    r"|(?<![\w'!?«.`])(?P<in>in)(?![\w'!?»])"
    r"|(?<![\w'!?«.`])(?P<stop>theorem|lemma|def|abbrev|structure|class|"
    r"inductive|coinductive|example|instance|opaque|axiom|namespace|section|"
    r"end|mutual|irreducible_def)(?![\w'!?»])"
)
_MOD_LOOP_RE = re.compile(
    r"(?:public|private|protected|noncomputable|unsafe|partial|nonrec|"
    r"scoped(?:\s*\[[^\]]*\])?|local|meta)(?![\w'!?])\s+"
)
_DECL_FALLBACK_RE = re.compile(
    r"(?P<open>[(\[{⟨⦃])|(?P<close>[)\]}⟩⦄])|(?P<assign>:=)"
    r"|(?<![\w'.!?])(?P<where>where)(?![\w'!?])"
)


def _token_extents(text: str) -> tuple[dict[str, int], dict[str, int]]:
    """Return `(first_start, last_start)` maps for every identifier token in `text` in O(n)."""
    first_pos: dict[str, int] = {}
    last_pos: dict[str, int] = {}
    for m in _IDENT_BOUNDARY_RE.finditer(text):
        tok = m.group(0)
        s = m.start()
        if tok not in first_pos:
            first_pos[tok] = s
        last_pos[tok] = s
    return first_pos, last_pos


def _strip_cmd_prefix_multiline(cmd: str) -> tuple[set[str], str, int, bool]:
    """Strip leading `@[...]` blocks, `open/set_option/... in` prefixes, and modifiers from `cmd`.

    Returns `(mods, rest, offset_in_cmd, saw_expose)` in linear time.
    """
    n = len(cmd)
    pos = 0
    saw_expose = False
    while pos < n:
        while pos < n and cmd[pos].isspace():
            pos += 1
        if cmd.startswith("@[", pos):
            new_pos, depth, _ = _consume_attr_block(cmd, pos + 2, 1)
            if depth > 0:
                return set(), "", n, saw_expose
            saw_expose = saw_expose or _attr_block_has_global_expose(cmd[pos + 2 : new_pos - 1])
            pos = new_pos
            continue
        if _PREFIX_HEAD_RE.match(cmd, pos):
            depth = 0
            in_end: int | None = None
            for tok in _PREFIX_SCAN_RE.finditer(cmd, pos):
                grp = tok.lastgroup
                if grp == "open":
                    depth += 1
                elif grp == "close":
                    depth = max(0, depth - 1)
                elif depth:
                    continue
                elif grp == "in":
                    in_end = tok.end()
                    break
                elif grp == "stop":
                    break
            if in_end is not None:
                pos = in_end
                continue
        break

    while pos < n and cmd[pos].isspace():
        pos += 1
    mods: set[str] = set()
    while m := _MOD_LOOP_RE.match(cmd, pos):
        tok = m.group(0).split()[0]
        if tok.startswith("scoped"):
            tok = "scoped"
        mods.add(tok)
        pos = m.end()
    return mods, cmd[pos:], pos, saw_expose


def _attr_block_has_global_expose(attr_body: str) -> bool:
    """Whether a bracketed attribute list contains an unscoped, non-negated `expose` item."""
    depth = 0
    start = 0
    for i, ch in enumerate(attr_body):
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            if attr_body[start:i].strip() == "expose":
                return True
            start = i + 1
    return attr_body[start:].strip() == "expose"


def _collect_attribute_expose_targets(syntax: str, starts: list[int]) -> set[str]:
    """Collect qualified declaration names exposed via standalone unscoped `attribute [expose] ...`."""
    exposed: set[str] = set()
    if "expose" not in syntax or "attribute" not in syntax:
        return exposed
    ends = starts[1:] + [len(syntax)]
    ns_stack: list[str] = []
    ns_parts: list[str] = []
    ns_prefix = ""
    for start, end in zip(starts, ends):
        cmd = syntax[start:end]
        pos = 0
        n = len(cmd)
        while pos < n and cmd[pos].isspace():
            pos += 1
        if pos >= n:
            continue
        _, rest, _, _ = _strip_cmd_prefix_multiline(cmd)
        if m := _SECTION_CMD.match(rest):
            parts = split_scope_name(m.group(1)) if m.group(1) else [""]
            for _ in parts:
                ns_stack.append("")
            continue
        if m := _NAMESPACE_CMD.match(rest):
            for part in split_scope_name(m.group(1)):
                ns_stack.append(part)
                if part:
                    ns_parts.append(part)
            ns_prefix = "".join(p + "." for p in ns_parts)
            continue
        if _MUTUAL_CMD.match(rest):
            ns_stack.append("")
            continue
        if m := _END_CMD.match(rest):
            count = len(split_scope_name(m.group(1))) if m.group(1) else 1
            changed_ns = False
            for _ in range(count):
                if ns_stack:
                    popped = ns_stack.pop()
                    if popped:
                        ns_parts.pop()
                        changed_ns = True
            if changed_ns:
                ns_prefix = "".join(p + "." for p in ns_parts)
            continue

        m_attr = _ATTR_CMD_PREFIX_RE.match(cmd, pos)
        if not m_attr:
            continue
        end_pos, depth, _ = _consume_attr_block(cmd, m_attr.end(), 1)
        if depth > 0:
            continue
        attr_body = cmd[m_attr.end() : end_pos - 1]
        if not _attr_block_has_global_expose(attr_body):
            continue
        tail = cmd[end_pos:]
        tokens = NAME.findall(tail)
        if "in" in tokens:
            continue
        for tok in tokens:
            if tok.startswith("_root_."):
                exposed.add(tok[len("_root_."):])
            else:
                exposed.add(ns_prefix + tok)
                if "." in tok:
                    exposed.add(tok)
    return exposed


def _find_decl_signature_end(sub_syn: str, kind: str) -> int:
    """Return signature end offset relative to `sub_syn`."""
    if kind in ("theorem", "lemma", "example", "def", "abbrev", "irreducible_def"):
        try:
            stop, _ = signature_end(sub_syn)
            return stop
        except ValueError:
            pass
    depth = 0
    for m in _DECL_FALLBACK_RE.finditer(sub_syn):
        grp = m.lastgroup
        if grp == "open":
            depth += 1
        elif grp == "close":
            depth = max(0, depth - 1)
        elif depth == 0:
            return m.start()
    return len(sub_syn)


def _parse_declarations(
    syntax: str,
    newlines: list[int],
    has_mod: bool,
) -> list[DeclInfo]:
    """Parse top-level Lean declarations with visibility, `@[expose]`, and signature line spans."""
    starts = command_starts(syntax)
    if not starts:
        return []
    ends = starts[1:] + [len(syntax)]
    attr_exposed = _collect_attribute_expose_targets(syntax, starts)

    scope_stack: list[tuple[bool, bool, str]] = []
    ns_parts: list[str] = []
    ns_prefix = ""
    pub_depth = 0
    exp_depth = 0
    decls: list[DeclInfo] = []

    for start, end in zip(starts, ends):
        cmd = syntax[start:end]
        mods, rest, rel_off, saw_expose = _strip_cmd_prefix_multiline(cmd)
        if not rest:
            continue

        if m := _SECTION_CMD.match(rest):
            is_pub = "public" in mods
            parts = split_scope_name(m.group(1)) if m.group(1) else [""]
            for idx, _ in enumerate(parts):
                p_flag = is_pub and idx == 0
                e_flag = saw_expose and idx == 0
                scope_stack.append((p_flag, e_flag, ""))
                pub_depth += int(p_flag)
                exp_depth += int(e_flag)
            continue
        if m := _NAMESPACE_CMD.match(rest):
            for part in split_scope_name(m.group(1)):
                scope_stack.append((False, False, part))
                if part:
                    ns_parts.append(part)
            ns_prefix = "".join(part + "." for part in ns_parts)
            continue
        if _MUTUAL_CMD.match(rest):
            scope_stack.append((False, False, ""))
            continue
        if m := _END_CMD.match(rest):
            count = len(split_scope_name(m.group(1))) if m.group(1) else 1
            changed_ns = False
            for _ in range(count):
                if scope_stack:
                    p_flag, e_flag, part = scope_stack.pop()
                    pub_depth -= int(p_flag)
                    exp_depth -= int(e_flag)
                    if part:
                        ns_parts.pop()
                        changed_ns = True
            if changed_ns:
                ns_prefix = "".join(part + "." for part in ns_parts)
            continue

        m_kind = _DECL_KIND_RE.match(rest)
        if not m_kind:
            continue
        kind = m_kind.group(1)
        pos_after_kw = m_kind.end()
        while pos_after_kw < len(rest) and rest[pos_after_kw].isspace():
            pos_after_kw += 1
        if kind == "example":
            name = ""
        else:
            m_name = NAME.match(rest, pos_after_kw)
            name = m_name.group(0) if m_name else ""

        if name.startswith("_root_."):
            full_name = name[len("_root_."):]
        elif name:
            full_name = ns_prefix + name
        else:
            full_name = ""

        is_private = "private" in mods
        is_public = (not is_private) and ((not has_mod) or ("public" in mods) or pub_depth > 0)
        is_exposed = (
            saw_expose
            or exp_depth > 0
            or (bool(full_name) and full_name in attr_exposed)
        )

        decl_offset = start + rel_off
        decl_line = _line_of(newlines, decl_offset)
        sig_rel_end = _find_decl_signature_end(rest, kind)
        sig_end = decl_offset + sig_rel_end
        sig_end_line = _line_of(newlines, max(decl_offset, sig_end - 1))

        decls.append(
            DeclInfo(
                kind=kind,
                name=name,
                full_name=full_name,
                cmd_start=start,
                cmd_end=end,
                decl_line=decl_line,
                sig_end_line=sig_end_line,
                is_public=is_public,
                is_exposed=is_exposed,
            )
        )
    return decls


# --- Rule 1: unguarded-counter-wrap -------------------------------------------------------------

_RULE1_PREFIXES = (
    "CslibFrontier/Crypto/Protocols/",
    "CslibFrontier/Crypto/Primitives/",
)
_MOD_2_32_RE = re.compile(
    r"%\s*(?:\(\s*2\s*\^\s*32\s*\)|2\s*\^\s*32|4294967296|UInt32\.size)(?![0-9\w'])"
)
_ROUND_CONST_LINE_RE = re.compile(r"\broundConstants\b")
_COUNTER_VAR_INC_RE = re.compile(
    r"\b(?:ctr|counter|blockIdx|blkIdx|blkCtr|blockCtr|nonceCtr|seqNum|seqNo)\w*"
    r"\s*\+\s*(?:1\b|UInt32\.ofNat\b|\(\s*1\s*:\s*UInt32\s*\))",
    re.I,
)
_COUNTER_WORD_RE = re.compile(r"\b(?:ctr|counter|block|blk|idx|seq|nonce)\w*", re.I)
_UINT32_OFNAT_RE = re.compile(r"\bUInt32\.ofNat\s*\(")
_UINT32_ANNOT_RE = re.compile(r":\s*UInt32\s*\)")
_COUNTER_GUARD_RE = re.compile(
    r"(?:"
    r"<\s*(?:2\s*\^\s*32|4294967296|0x100000000|UInt32\.size)\b"
    r"|≤\s*(?:\(\s*2\s*\^\s*32\s*-\s*1\s*\)|2\s*\^\s*32\s*-\s*1(?![0-9])|4294967295(?![0-9])|0x[Ff]{8}(?![0-9A-Fa-f]))"
    r"|\bdkLen\s*[≤<]"
    r"|[≥>]\s*dkLen\b"
    r"|\b(?:P_MAX|A_MAX|C_MAX|maxBlocks|maxPlaintext|maxCounter|ctrMax|counterBound|noWrap)\b"
    r")"
)
_RFC_CITE_RE = re.compile(r"\bRFC\s*(?:-\s*)?[0-9]{3,5}\b")
_RAW_XOR_RE = re.compile(
    r"(?:\b(?:BitString\.)?listXor\b|(?:\bList\.|\.)zipWith\s*\(\s*·\s*(?:\^\^\^|\^\^)\s*·\s*\))"
)


def _has_pos_in_range(sorted_positions: list[int], lo: int, hi: int) -> bool:
    idx = bisect.bisect_left(sorted_positions, lo)
    return idx < len(sorted_positions) and sorted_positions[idx] < hi


def _has_span_in_range(spans: list[tuple[int, int]], lo: int, hi: int) -> bool:
    idx = bisect.bisect_left(spans, (lo, -1))
    return idx < len(spans) and spans[idx][1] <= hi


def _find_uint32_counter_incs(syntax: str) -> list[tuple[int, str]]:
    """Find `UInt32` counter increments in O(n log n) even under deeply nested balanced parens."""
    if "UInt32" not in syntax:
        return []
    hits: list[tuple[int, str]] = []
    for m in _COUNTER_VAR_INC_RE.finditer(syntax):
        hits.append((m.start(), _truncate_text(m.group(0))))
    offset = 0
    for line in syntax.split("\n"):
        if "UInt32" in line and "(" in line and ")" in line and "+" in line:
            paren_map: dict[int, int] = {}
            pstack: list[int] = []
            plus_positions: list[int] = []
            for idx, ch in enumerate(line):
                if ch == "(":
                    pstack.append(idx)
                elif ch == ")" and pstack:
                    o = pstack.pop()
                    paren_map[o] = idx
                    paren_map[idx] = o
                elif ch == "+":
                    plus_positions.append(idx)
            if paren_map and plus_positions:
                counter_spans = [(m.start(), m.end()) for m in _COUNTER_WORD_RE.finditer(line)]
                if counter_spans:
                    for m in _UINT32_OFNAT_RE.finditer(line):
                        close_idx = paren_map.get(m.end() - 1)
                        if (
                            close_idx is not None
                            and _has_pos_in_range(plus_positions, m.end(), close_idx)
                            and _has_span_in_range(counter_spans, m.end(), close_idx)
                        ):
                            raw_slice = line[m.start() : min(close_idx + 1, m.start() + 256)]
                            hits.append((offset + m.start(), _truncate_text(raw_slice)))
                    for m in _UINT32_ANNOT_RE.finditer(line):
                        open_idx = paren_map.get(m.end() - 1)
                        if (
                            open_idx is not None
                            and open_idx < m.start()
                            and _has_pos_in_range(plus_positions, open_idx + 1, m.start())
                            and _has_span_in_range(counter_spans, open_idx + 1, m.start())
                        ):
                            raw_slice = line[open_idx : min(m.end(), open_idx + 256)]
                            hits.append((offset + open_idx, _truncate_text(raw_slice)))
        offset += len(line) + 1
    hits.sort(key=lambda x: x[0])
    return hits


def _enclosing_decl(decls: list[DeclInfo], offset: int) -> DeclInfo | None:
    lo, hi = 0, len(decls) - 1
    while lo <= hi:
        mid = (lo + hi) // 2
        d = decls[mid]
        if d.cmd_start <= offset < d.cmd_end:
            return d
        if offset < d.cmd_start:
            hi = mid - 1
        else:
            lo = mid + 1
    return None


def _check_unguarded_counter_wrap(
    rel: str,
    raw: str,
    syntax: str,
    lines: list[str],
    newlines: list[int],
    decls: list[DeclInfo],
    added_lines: set[int] | None,
) -> list[Finding]:
    if not rel.startswith(_RULE1_PREFIXES):
        return []
    findings: list[Finding] = []
    syntax_lines = syntax.split("\n")
    seen_lines: set[tuple[int, str]] = set()
    decl_cache: dict[int, tuple[bool, bool]] = {}

    if "%" in syntax or "UInt32" in syntax:
        candidates: list[tuple[int, str, str]] = []
        if "%" in syntax:
            for m in _MOD_2_32_RE.finditer(syntax):
                candidates.append((m.start(), "mod 2^32 wrap", _collapse_ws(m.group(0))))
        for off, expr in _find_uint32_counter_incs(syntax):
            candidates.append((off, "UInt32 counter increment", expr))
        for off, kind_label, expr in candidates:
            hit_line = _line_of(newlines, off)
            if added_lines is not None and hit_line not in added_lines:
                continue
            key = (hit_line, kind_label)
            if key in seen_lines:
                continue
            seen_lines.add(key)
            decl = _enclosing_decl(decls, off)
            if decl is not None and decl.kind in ("theorem", "lemma", "example"):
                continue
            if kind_label == "mod 2^32 wrap" and _ROUND_CONST_LINE_RE.search(
                syntax_lines[hit_line - 1] if 1 <= hit_line <= len(syntax_lines) else ""
            ):
                continue
            decl_has_guard = False
            decl_has_uint32 = False
            if decl is not None:
                cached = decl_cache.get(decl.cmd_start)
                if cached is None:
                    decl_text = syntax[decl.cmd_start:decl.cmd_end]
                    cached = (bool(_COUNTER_GUARD_RE.search(decl_text)), "UInt32" in decl_text)
                    decl_cache[decl.cmd_start] = cached
                decl_has_guard, decl_has_uint32 = cached
            if decl_has_guard:
                continue
            win_start = max(0, hit_line - 16)
            win_end = min(len(syntax_lines), hit_line + 15)
            window = "\n".join(syntax_lines[win_start:win_end])
            if kind_label.startswith("UInt32") and not (decl_has_uint32 or "UInt32" in window):
                continue
            if _COUNTER_GUARD_RE.search(window):
                continue
            sym = (decl.full_name or decl.name) if decl else ""
            findings.append(
                Finding(
                    rule="unguarded-counter-wrap",
                    path=rel,
                    line=hit_line,
                    symbol=sym,
                    message=(
                        f"{kind_label} `{_truncate_text(expr)}` without nearby `< 2^32` / "
                        "`P_MAX` / `A_MAX` / `dkLen ≤ ...` overflow guard"
                    ),
                    snippet=_line_snippet(lines, hit_line),
                )
            )

    if rel.startswith("CslibFrontier/Crypto/Protocols/") and _RFC_CITE_RE.search(raw):
        if "listXor" in syntax or "zipWith" in syntax:
            for m in _RAW_XOR_RE.finditer(syntax):
                hit_line = _line_of(newlines, m.start())
                if added_lines is not None and hit_line not in added_lines:
                    continue
                decl = _enclosing_decl(decls, m.start())
                if decl is not None and decl.kind in ("theorem", "lemma", "example"):
                    continue
                key = (hit_line, "rfc-xor")
                if key in seen_lines:
                    continue
                seen_lines.add(key)
                sym = (decl.full_name or decl.name) if decl else ""
                findings.append(
                    Finding(
                        rule="unguarded-counter-wrap",
                        path=rel,
                        line=hit_line,
                        symbol=sym,
                        message=(
                            f"raw `{_truncate_text(m.group(0))}` in RFC-citing protocol file "
                            "(check silent truncation or length-mismatch semantics)"
                        ),
                        snippet=_line_snippet(lines, hit_line),
                    )
                )
    return findings


# --- Rule 2: unused-valid-predicate -------------------------------------------------------------

_VALID_PRED_NAME_RE = re.compile(
    r"^(?!decidable|Decidable|instDecidable)"
    r"(?:Valid[\w']*|"
    r"IsValid[\w']*|"
    r"[\w']+Valid|"
    r"WellFormed[\w']*|"
    r"[\w']*WellFormed|"
    r"[\w']*(?<!O)WF)$"
)


def _has_occurrence_outside_span(
    first_pos: dict[str, int],
    last_pos: dict[str, int],
    token: str,
    span_start: int,
    span_end: int,
) -> bool:
    """Whether `token` appears as an identifier outside `[span_start, span_end)` in O(1)."""
    first = first_pos.get(token)
    if first is None:
        return False
    return first < span_start or last_pos[token] >= span_end


def _collect_valid_predicate_candidates(
    rel: str,
    first_pos: dict[str, int],
    last_pos: dict[str, int],
    lines: list[str],
    decls: list[DeclInfo],
    added_lines: set[int] | None,
) -> list[ValidPredCandidate]:
    if not rel.startswith("CslibFrontier/"):
        return []
    candidates: list[ValidPredCandidate] = []
    for d in decls:
        if d.kind not in ("def", "abbrev", "structure", "inductive") or not d.name:
            continue
        if added_lines is not None and d.decl_line not in added_lines:
            continue
        base = d.name.rsplit(".", 1)[-1]
        if not _VALID_PRED_NAME_RE.match(base):
            continue
        if _has_occurrence_outside_span(first_pos, last_pos, base, d.cmd_start, d.cmd_end):
            continue
        candidates.append(
            ValidPredCandidate(
                path=rel,
                line=d.decl_line,
                name=d.full_name or d.name,
                base_name=base,
                snippet=_line_snippet(lines, d.decl_line),
            )
        )
    return candidates


# --- Rule 3: unexposed-security-game ------------------------------------------------------------

_SECURITY_DEF_SUFFIX_RE = re.compile(r"(?:Game|Experiment|Advantage|Scheme|Protocol)$")


def _check_unexposed_security_game(
    rel: str,
    has_mod: bool,
    lines: list[str],
    decls: list[DeclInfo],
    added_lines: set[int] | None,
) -> list[Finding]:
    if not rel.startswith("CslibFrontier/Crypto/") or not has_mod:
        return []
    findings: list[Finding] = []
    for d in decls:
        if d.kind != "def" or not d.is_public or d.is_exposed:
            continue
        if not _lines_touched(added_lines, d.decl_line, d.sig_end_line):
            continue
        base = d.name.rsplit(".", 1)[-1]
        if not _SECURITY_DEF_SUFFIX_RE.search(base):
            continue
        findings.append(
            Finding(
                rule="unexposed-security-game",
                path=rel,
                line=d.decl_line,
                symbol=d.full_name or d.name,
                message=(
                    f"public def `{_truncate_text(d.name)}` in a `module`-headed Crypto file lacks "
                    "`@[expose]` (callers cannot unfold its body; add `@[expose]` or verify public "
                    "interface lemmas suffice)"
                ),
                snippet=_line_snippet(lines, d.decl_line),
            )
        )
    return findings


# --- Rule 4: register-result-overclaim ----------------------------------------------------------

_REGISTER_REVIEW_RE = re.compile(
    r"\breview\s*:=\s*\.?(?P<val>agentReviewed|externalAgentReviewed|humanReviewed)\b"
)
_OVERCLAIM_STRICT_GAP_RE = re.compile(
    r"\b(?:TODO|TBD|FIXME)\b"
    r"|\bsorry\b(?!\s*(?:-\s*)?free\b)",
    re.I,
)
_NEGATED_GAP_PREFIX_RE = re.compile(
    r"\b(?:no|zero|without|free\s+of)\s+(?:any\s+)?(?:[\w'`-]+\s+or\s+)?[`'\"]?\Z",
    re.I,
)
_OVERCLAIM_PARTIAL_GAP_RE = re.compile(
    r"\bpartial(?:ly)?\s+(?:formaliz\w*|proof|cover\w*|result|implement\w*|status|version|only)\b"
    r"|\bonly\s+partial(?:ly)?\b",
    re.I,
)
_OVERCLAIM_AXIOM_GAP_RE = re.compile(
    r"\b(?:custom|extra|unproved|unproven|additional|assumed|axiomatized)\s+axioms?\b"
    r"|\b(?:uses?|relies\s+on|depends\s+on|via)\s+(?:an?\s+)?axioms?\b",
    re.I,
)


def _find_overclaim_gap(block_code: str) -> re.Match[str] | None:
    """Find the first non-negated placeholder/gap marker inside a comment-masked registry entry."""
    scan_text = block_code.replace("\\n", "  ").replace("\\t", "  ")
    for pat in (_OVERCLAIM_STRICT_GAP_RE, _OVERCLAIM_PARTIAL_GAP_RE, _OVERCLAIM_AXIOM_GAP_RE):
        for m in pat.finditer(scan_text):
            prefix = scan_text[max(0, m.start() - 40) : m.start()]
            if _NEGATED_GAP_PREFIX_RE.search(prefix):
                continue
            return m
    return None


def _check_register_result_overclaim(
    rel: str,
    raw: str,
    code: str,
    syntax: str,
    lines: list[str],
    newlines: list[int],
    added_lines: set[int] | None,
) -> list[Finding]:
    if not rel.startswith("CslibFrontierResults/") or rel == "CslibFrontierResults/Registry.lean":
        return []
    if "register_result" not in syntax:
        return []
    try:
        masked_for_reg = _mask_strings_from_masks(code, syntax)
    except ValueError:
        return []
    reg_matches = list(_MASKED_REGISTER_CMD_RE.finditer(masked_for_reg))
    if not reg_matches:
        return []
    all_cmd_starts = command_starts(syntax)
    findings: list[Finding] = []
    for idx, reg_m in enumerate(reg_matches):
        start = reg_m.start()
        next_reg = reg_matches[idx + 1].start() if idx + 1 < len(reg_matches) else len(raw)
        next_cmd_idx = bisect.bisect_right(all_cmd_starts, start)
        next_cmd = all_cmd_starts[next_cmd_idx] if next_cmd_idx < len(all_cmd_starts) else len(raw)
        raw_end = min(next_reg, next_cmd)
        block_code = code[start:raw_end].rstrip()
        entry_end = start + len(block_code)
        block_syn = syntax[start:entry_end]
        start_line = _line_of(newlines, start)
        end_line = _line_of(newlines, max(start, entry_end - 1))
        if not _lines_touched(added_lines, start_line, end_line):
            continue
        review_m = _REGISTER_REVIEW_RE.search(block_syn)
        if review_m is None:
            continue
        gap_m = _find_overclaim_gap(block_code)
        if gap_m is None:
            continue
        slug = _truncate_text(_extract_register_slug(code, start) or "")
        gap_line = _line_of(newlines, start + gap_m.start())
        findings.append(
            Finding(
                rule="register-result-overclaim",
                path=rel,
                line=start_line,
                symbol=slug,
                message=(
                    f"`register_result` `{slug}` combines `{_collapse_ws(review_m.group(0))}` with "
                    f"placeholder/gap text `{_truncate_text(gap_m.group(0), 60)}` (line {gap_line})"
                ),
                snippet=_line_snippet(lines, gap_line),
            )
        )
    return findings


# --- Single-file and cross-file scan driver -----------------------------------------------------

def _analyze_single_file(
    task: tuple[str, str, set[int] | None, frozenset[str]],
) -> tuple[list[Finding], list[ValidPredCandidate]]:
    """Run all per-file rules on one Lean source file."""
    rel, raw, added_lines, active_rules = task
    try:
        code, syntax = masks(raw)
    except ValueError:
        return [], []
    lines = raw.split("\n")
    newlines = _newline_offsets(raw)
    has_mod = has_module_header(raw)
    decls = _parse_declarations(syntax, newlines, has_mod)

    findings: list[Finding] = []
    valid_cands: list[ValidPredCandidate] = []

    if "unguarded-counter-wrap" in active_rules:
        findings.extend(
            _check_unguarded_counter_wrap(rel, raw, syntax, lines, newlines, decls, added_lines)
        )
    if "unused-valid-predicate" in active_rules and rel.startswith("CslibFrontier/"):
        first_pos, last_pos = _token_extents(syntax)
        valid_cands = _collect_valid_predicate_candidates(
            rel, first_pos, last_pos, lines, decls, added_lines
        )
    if "unexposed-security-game" in active_rules:
        findings.extend(_check_unexposed_security_game(rel, has_mod, lines, decls, added_lines))
    if "register-result-overclaim" in active_rules:
        findings.extend(
            _check_register_result_overclaim(rel, raw, code, syntax, lines, newlines, added_lines)
        )
    return findings, valid_cands


def _scan_file_path_worker(
    args: tuple[str, str, set[int] | None, frozenset[str]],
) -> tuple[list[Finding], list[ValidPredCandidate]]:
    root_str, rel, added_lines, active_rules = args
    path = Path(root_str) / rel
    try:
        raw = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return [], []
    return _analyze_single_file((rel, raw, added_lines, active_rules))


def _extract_masked_token_hits(raw: str, token_set: frozenset[str]) -> set[str]:
    """Return subset of `token_set` appearing as identifiers in comment/string-masked `raw`."""
    raw_hits = set(_IDENT_BOUNDARY_RE.findall(raw)) & token_set
    if not raw_hits:
        return set()
    try:
        _, syntax = masks(raw)
    except ValueError:
        return set()
    return set(_IDENT_BOUNDARY_RE.findall(syntax)) & raw_hits


def _has_masked_token(raw: str, tok_re: re.Pattern[str]) -> bool:
    """Whether single-token boundary regex `tok_re` matches comment/string-masked `raw`."""
    if not tok_re.search(raw):
        return False
    try:
        _, syntax = masks(raw)
    except ValueError:
        return False
    return tok_re.search(syntax) is not None


def _cross_file_hits_worker(
    args: tuple[str, list[str], frozenset[str]],
) -> dict[str, set[str]]:
    """Return `{token: {rel_paths_referencing_token}}` for a batch of library files in O(n)."""
    root_str, rels, token_set = args
    if not token_set:
        return {}
    hits: dict[str, set[str]] = defaultdict(set)
    root_path = Path(root_str)
    for rel in rels:
        try:
            raw = (root_path / rel).read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        for tok in _extract_masked_token_hits(raw, token_set):
            hits[tok].add(rel)
    return dict(hits)


def _candidates_to_findings(
    valid_cands: list[ValidPredCandidate],
    token_files: dict[str, set[str]],
) -> list[Finding]:
    """Convert unresolved `unused-valid-predicate` candidates into `Finding` records."""
    findings: list[Finding] = []
    for c in valid_cands:
        if not (token_files.get(c.base_name, set()) - {c.path}):
            findings.append(
                Finding(
                    rule="unused-valid-predicate",
                    path=c.path,
                    line=c.line,
                    symbol=c.name,
                    message=(
                        f"validity/well-formedness declaration `{_truncate_text(c.name)}` has 0 "
                        "other occurrences across scanned library files"
                    ),
                    snippet=c.snippet,
                )
            )
    return findings


def _git_show_file(root: Path, cmp_base: str, base_rel: str) -> str | None:
    """Return file contents at `cmp_base:base_rel`, or `None` if unavailable."""
    res = subprocess.run(
        ["git", "show", f"{cmp_base}:{base_rel}"],
        cwd=root,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    return res.stdout if res.returncode == 0 else None


def _filter_preexisting_candidates(
    root: Path,
    cmp_base: str,
    base_rel_by_path: dict[str, str | None],
    valid_cands: list[ValidPredCandidate],
) -> list[ValidPredCandidate]:
    """Drop `unused-valid-predicate` candidates already declared in `base_rel` at `cmp_base`."""
    if not valid_cands:
        return valid_cands
    base_decls_cache: dict[str, set[str]] = {}

    def _load_base_names(rel: str) -> set[str]:
        cached = base_decls_cache.get(rel)
        if cached is not None:
            return cached
        base_rel = base_rel_by_path.get(rel)
        if base_rel is None:
            base_decls_cache[rel] = set()
            return set()
        raw = _git_show_file(root, cmp_base, base_rel)
        if raw is None:
            base_decls_cache[rel] = set()
            return set()
        try:
            _, syn = masks(raw)
        except ValueError:
            base_decls_cache[rel] = set()
            return set()
        nls = _newline_offsets(raw)
        decls = _parse_declarations(syn, nls, has_module_header(raw))
        valid_names = {
            d.name.rsplit(".", 1)[-1]
            for d in decls
            if d.kind in ("def", "abbrev", "structure", "inductive") and d.name
        }
        base_decls_cache[rel] = valid_names
        return valid_names

    return [c for c in valid_cands if c.base_name not in _load_base_names(c.path)]


_PLAIN_ASCII_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
_GREP_PATTERN_BATCH_SIZE = 128


def _git_grep_files_for_tokens(
    root: Path,
    tokens: list[str],
    *,
    word_regexp: bool,
) -> list[str] | None:
    """Run NUL-delimited `git grep` over `CslibFrontier/*.lean` using `-f` to avoid `ARG_MAX`."""
    if not tokens:
        return []
    matched: set[str] = set()
    for i in range(0, len(tokens), _GREP_PATTERN_BATCH_SIZE):
        batch = tokens[i : i + _GREP_PATTERN_BATCH_SIZE]
        tmp_path: str | None = None
        try:
            with tempfile.NamedTemporaryFile(
                mode="w",
                encoding="utf-8",
                prefix="semantic-advisory-grep-",
                delete=False,
            ) as fh:
                fh.write("\n".join(batch) + "\n")
                tmp_path = fh.name
            cmd = ["git", "grep", "-F", "-l", "-z", "--no-color"]
            if word_regexp:
                cmd.append("-w")
            cmd.extend(["-f", tmp_path, "--", "CslibFrontier/*.lean"])
            res = subprocess.run(
                cmd,
                cwd=root,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
        except OSError:
            return None
        finally:
            if tmp_path is not None:
                try:
                    os.unlink(tmp_path)
                except OSError:
                    pass
        if res.returncode not in (0, 1):
            return None
        for entry in res.stdout.split("\0"):
            if entry and entry.endswith(".lean"):
                matched.add(entry)
    return sorted(matched)


def _all_library_lean_files(root: Path) -> list[str]:
    """Fallback walk of all `CslibFrontier/**/*.lean` files when `git grep` is unavailable."""
    out: list[str] = []
    lib_dir = root / "CslibFrontier"
    if not lib_dir.is_dir():
        return out
    for path in sorted(lib_dir.rglob("*.lean")):
        if not path.is_symlink() and path.is_file():
            out.append(path.relative_to(root).as_posix())
    return out


def _resolve_base_cross_file_candidates(
    root: Path,
    changed_library_rels: list[str],
    valid_cands: list[ValidPredCandidate],
    *,
    workers: int = DEFAULT_WORKERS,
) -> list[Finding]:
    """Resolve `--base` `unused-valid-predicate` candidates via `git grep -z` with early exit."""
    if not valid_cands:
        return []
    declaring_paths: dict[str, set[str]] = defaultdict(set)
    for c in valid_cands:
        declaring_paths[c.base_name].add(c.path)

    token_files: dict[str, set[str]] = defaultdict(set)
    all_tokens = frozenset(declaring_paths)
    if len(changed_library_rels) > 1:
        for tok, rel_set in _cross_file_hits_worker((str(root), changed_library_rels, all_tokens)).items():
            token_files[tok].update(rel_set)

    unresolved = [
        tok
        for tok, decl_set in sorted(declaring_paths.items())
        if any(not (token_files.get(tok, set()) - {p}) for p in decl_set)
    ]
    if unresolved and (root / "CslibFrontier").is_dir():
        changed_set = set(changed_library_rels)
        grep_failed = False
        for tok in unresolved:
            if "\n" in tok or "\0" in tok:
                continue
            word_flag = bool(_PLAIN_ASCII_IDENT_RE.match(tok))
            matched_files = _git_grep_files_for_tokens(root, [tok], word_regexp=word_flag)
            if matched_files is None:
                grep_failed = True
                break
            decl_set = declaring_paths[tok]
            tok_re = re.compile(rf"(?<![{ID_REST}]){re.escape(tok)}(?![{ID_REST}])")
            for rel in matched_files:
                if rel in changed_set:
                    continue
                try:
                    raw = (root / rel).read_text(encoding="utf-8", errors="replace")
                except OSError:
                    continue
                if _has_masked_token(raw, tok_re):
                    token_files[tok].add(rel)
                    if all(bool(token_files[tok] - {p}) for p in decl_set):
                        break
        if grep_failed:
            return _resolve_cross_file_candidates(
                root,
                sorted(set(changed_library_rels) | set(_all_library_lean_files(root))),
                valid_cands,
                workers=workers,
            )

    return _candidates_to_findings(valid_cands, token_files)


def _resolve_cross_file_candidates(
    root: Path,
    library_rels: list[str],
    valid_cands: list[ValidPredCandidate],
    *,
    workers: int = DEFAULT_WORKERS,
) -> list[Finding]:
    """Eliminate `unused-valid-predicate` candidates referenced in any other scanned library file."""
    if not valid_cands:
        return []
    token_set = frozenset(c.base_name for c in valid_cands)
    token_files: dict[str, set[str]] = defaultdict(set)

    if len(library_rels) > 1:
        if len(library_rels) >= PARALLEL_THRESHOLD and workers > 1:
            chunk_size = max(64, (len(library_rels) + workers * 2 - 1) // (workers * 2))
            batches = [
                (str(root), library_rels[i : i + chunk_size], token_set)
                for i in range(0, len(library_rels), chunk_size)
            ]
            with ProcessPoolExecutor(max_workers=workers, mp_context=_mp_context()) as pool:
                for batch_hits in pool.map(_cross_file_hits_worker, batches):
                    for tok, rel_set in batch_hits.items():
                        token_files[tok].update(rel_set)
        else:
            for tok, rel_set in _cross_file_hits_worker((str(root), library_rels, token_set)).items():
                token_files[tok].update(rel_set)

    return _candidates_to_findings(valid_cands, token_files)


def _added_lines_for_file(root: Path, cmp_base: str, rel: str, base_rel: str | None) -> set[int] | None:
    """Return 1-based added/modified line numbers in `rel`, or `None` if the file is newly added."""
    if base_rel is None:
        return None
    if base_rel == rel:
        diff = subprocess.run(
            ["git", "diff", "--no-ext-diff", "-U0", cmp_base, "--", rel],
            cwd=root,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
    else:
        diff = subprocess.run(
            ["git", "diff", "--no-ext-diff", "-U0", "-M", cmp_base, "--", base_rel, rel],
            cwd=root,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
    if diff.returncode != 0:
        return None
    added: set[int] = set()
    for _, _, new_start, new_count in _parse_git_hunks(diff.stdout):
        if new_count > 0:
            added.update(range(new_start, new_start + new_count))
    return added


def scan_texts(
    files: dict[str, str],
    *,
    added_lines_by_file: dict[str, set[int] | None] | None = None,
    rules: frozenset[str] = frozenset(ALL_RULES),
) -> list[Finding]:
    """In-memory scan helper for tests and direct callers."""
    added_map = added_lines_by_file or {}
    findings: list[Finding] = []
    valid_cands: list[ValidPredCandidate] = []
    library_texts: dict[str, str] = {}

    for rel in sorted(files):
        raw = files[rel]
        added = added_map.get(rel, None)
        f_list, v_cands = _analyze_single_file((rel, raw, added, rules))
        findings.extend(f_list)
        valid_cands.extend(v_cands)
        if rel.startswith("CslibFrontier/"):
            library_texts[rel] = raw

    if valid_cands and library_texts:
        token_set = frozenset(c.base_name for c in valid_cands)
        token_files: dict[str, set[str]] = defaultdict(set)
        for rel, raw in library_texts.items():
            for tok in _extract_masked_token_hits(raw, token_set):
                token_files[tok].add(rel)
        findings.extend(_candidates_to_findings(valid_cands, token_files))

    findings.sort(key=lambda f: (ALL_RULES.index(f.rule), f.path, f.line, f.symbol))
    return findings


def scan_repository(
    root: Path,
    *,
    base: str | None = "origin/main",
    scan_all: bool = False,
    rules: frozenset[str] = frozenset(ALL_RULES),
    workers: int = DEFAULT_WORKERS,
) -> tuple[list[Finding], int]:
    """Scan either changed `.lean` files vs `base` or the entire repository (`scan_all=True`)."""
    file_tasks: list[tuple[str, str, set[int] | None, frozenset[str]]] = []
    library_rels: list[str] = []
    cmp_base: str | None = None
    base_rel_by_path: dict[str, str | None] = {}

    if scan_all:
        for dirname in ("CslibFrontier", "CslibFrontierResults"):
            base_dir = root / dirname
            if not base_dir.is_dir():
                continue
            for path in sorted(base_dir.rglob("*.lean")):
                if path.is_symlink() or not path.is_file():
                    continue
                rel = path.relative_to(root).as_posix()
                file_tasks.append((str(root), rel, None, rules))
                if rel.startswith("CslibFrontier/"):
                    library_rels.append(rel)
    else:
        assert base is not None
        cmp_base = comparison_base(root, base)
        changed = changed_lean_files(root, cmp_base)
        for rel, base_rel in changed:
            if not rel.startswith(("CslibFrontier/", "CslibFrontierResults/")):
                continue
            path = root / rel
            if path.is_symlink() or not path.is_file():
                continue
            added = _added_lines_for_file(root, cmp_base, rel, base_rel)
            if added is not None and not added:
                continue
            base_rel_by_path[rel] = base_rel
            file_tasks.append((str(root), rel, added, rules))
            if rel.startswith("CslibFrontier/"):
                library_rels.append(rel)

    if not file_tasks:
        return [], 0

    findings: list[Finding] = []
    valid_cands: list[ValidPredCandidate] = []

    if len(file_tasks) >= PARALLEL_THRESHOLD and workers > 1:
        with ProcessPoolExecutor(max_workers=workers, mp_context=_mp_context()) as pool:
            for f_list, v_cands in pool.map(_scan_file_path_worker, file_tasks, chunksize=32):
                findings.extend(f_list)
                valid_cands.extend(v_cands)
    else:
        for task in file_tasks:
            f_list, v_cands = _scan_file_path_worker(task)
            findings.extend(f_list)
            valid_cands.extend(v_cands)

    if not scan_all and cmp_base is not None and valid_cands:
        valid_cands = _filter_preexisting_candidates(root, cmp_base, base_rel_by_path, valid_cands)
        if valid_cands:
            findings.extend(
                _resolve_base_cross_file_candidates(root, library_rels, valid_cands, workers=workers)
            )
    else:
        findings.extend(
            _resolve_cross_file_candidates(root, library_rels, valid_cands, workers=workers)
        )
    findings.sort(key=lambda f: (ALL_RULES.index(f.rule), f.path, f.line, f.symbol))
    return findings, len(file_tasks)


# --- Formatting and CLI -------------------------------------------------------------------------

def _md_escape_cell(text: str) -> str:
    """Escape backslashes before pipes for a single-line GitHub-Flavored Markdown table cell."""
    return _collapse_ws(text).replace("\\", "\\\\").replace("|", "\\|")


def _md_escape_detail(text: str, max_len: int = 240) -> str:
    """Escape untrusted message text for a GFM table cell, blocking pipes, Markdown, and HTML."""
    s = _truncate_text(text, max_len=max_len)
    s = s.replace("\\", "\\\\")
    s = s.replace("|", "\\|")
    s = s.replace("`", "\\`")
    s = s.replace("<", "&lt;").replace(">", "&gt;")
    s = s.replace("[", "\\[").replace("]", "\\]")
    s = s.replace("*", "\\*").replace("_", "\\_")
    return s


def _md_inline_code(text: str) -> str:
    """Wrap sanitized single-line text in an inline-code span safe inside a Markdown table cell."""
    clean = _md_escape_cell(text)
    max_ticks = 0
    cur = 0
    for ch in clean:
        if ch == "`":
            cur += 1
            if cur > max_ticks:
                max_ticks = cur
        else:
            cur = 0
    fence = "`" * (max_ticks + 1)
    if clean.startswith("`") or clean.endswith("`"):
        return f"{fence} {clean} {fence}"
    return f"{fence}{clean}{fence}"


def format_markdown(findings: list[Finding], files_scanned: int, max_rows: int = 30) -> str:
    """Render a concise Markdown summary for GitHub Actions job summaries."""
    counts = Counter(f.rule for f in findings)
    lines = [
        f"### {TITLE} (advisory)",
        "",
        f"Scanned {files_scanned:,} Lean file(s) and found **{len(findings)}** semantic "
        "faithfulness advisory notice(s) across "
        f"{len(counts)} rule(s). These notices are advisory only and never fail CI; "
        "inspect flagged declarations to confirm the formalization matches its intended semantics.",
        "",
        "| Rule | Count | Signal |",
        "| --- | ---: | --- |",
    ]
    for rule in ALL_RULES:
        if counts[rule]:
            lines.append(f"| `{rule}` | {counts[rule]} | {RULE_SUMMARIES[rule]} |")
    lines += [
        "",
        "| Location | Rule | Detail |",
        "| --- | --- | --- |",
    ]
    for f in findings[:max_rows]:
        loc = _md_inline_code(f"{f.path}:{f.line}")
        detail = _md_escape_detail(f.message)
        lines.append(f"| {loc} | `{f.rule}` | {detail} |")
    if len(findings) > max_rows:
        lines.append("")
        lines.append(f"Showing first {max_rows} of {len(findings)} notice(s).")
    return "\n".join(lines) + "\n"


def format_stats(findings: list[Finding], files_scanned: int, samples_per_rule: int = 5) -> str:
    """Render per-rule hit counts and sample matches."""
    by_rule: dict[str, list[Finding]] = defaultdict(list)
    for f in findings:
        by_rule[f.rule].append(f)
    lines = [
        f"Semantic advisory scan: {files_scanned:,} file(s), {len(findings):,} total finding(s)",
        "",
        "Per-rule counts:",
    ]
    for rule in ALL_RULES:
        hits = by_rule[rule]
        lines.append(f"  {rule:28s} {len(hits):6d}  ({RULE_SUMMARIES[rule]})")
    for rule in ALL_RULES:
        hits = by_rule[rule]
        if not hits:
            continue
        lines.append("")
        lines.append(f"=== {rule} ({len(hits)} hit(s), showing up to {samples_per_rule}) ===")
        for f in hits[:samples_per_rule]:
            snip = f" | {_collapse_ws(f.snippet)}" if f.snippet else ""
            lines.append(
                f"  {_collapse_ws(f.path)}:{f.line} [{_collapse_ws(f.symbol)}] "
                f"{_collapse_ws(f.message)}{snip}"
            )
    return "\n".join(lines) + "\n"


def emit_github_notices(findings: list[Finding], limit: int = DEFAULT_NOTICE_LIMIT) -> list[str]:
    """Format GitHub Actions `::notice` workflow commands."""
    out: list[str] = []
    for f in findings[:limit]:
        file_prop = escape_github(_collapse_ws(f.path), prop=True)
        title_prop = escape_github(f"Semantic advisory: {f.rule}", prop=True)
        msg = escape_github(f"[{f.rule}] {_collapse_ws(f.message)}")
        out.append(f"::notice file={file_prop},line={f.line},title={title_prop}::{msg}")
    if len(findings) > limit:
        extra = len(findings) - limit
        out.append(
            f"::notice title={escape_github(TITLE, prop=True)}::"
            f"{extra} additional semantic advisory notice(s) omitted; see job summary."
        )
    return out


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument(
        "--base",
        default="origin/main",
        help="comparison ref for diff-scoped scan (default: origin/main)",
    )
    scope.add_argument(
        "--all",
        action="store_true",
        help="scan all Lean files under CslibFrontier/ and CslibFrontierResults/",
    )
    parser.add_argument("--root", type=Path, default=ROOT, help="repository root")
    parser.add_argument(
        "--rule",
        action="append",
        choices=ALL_RULES,
        default=None,
        help="restrict scan to specific rule(s) (repeatable)",
    )
    parser.add_argument(
        "--stats",
        action="store_true",
        help="print per-rule hit counts and top sample matches",
    )
    parser.add_argument(
        "--samples",
        type=int,
        default=5,
        help="number of sample matches per rule for --stats (default: 5)",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="emit machine-readable JSON output to stdout",
    )
    parser.add_argument(
        "--github",
        action="store_true",
        help="emit GitHub Actions ::notice annotations and write Markdown summary",
    )
    parser.add_argument(
        "--summary-file",
        type=Path,
        default=None,
        help="write Markdown summary to this file (in addition to $GITHUB_STEP_SUMMARY with --github)",
    )
    parser.add_argument(
        "--limit",
        type=int,
        default=DEFAULT_NOTICE_LIMIT,
        help=f"maximum ::notice annotations emitted with --github (default: {DEFAULT_NOTICE_LIMIT})",
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=DEFAULT_WORKERS,
        help=f"worker processes for large scans (default: {DEFAULT_WORKERS})",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="exit 1 if any findings are reported (default: exit 0, advisory only)",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.limit < 0:
        parser.error("--limit must be non-negative")
    if args.samples < 0:
        parser.error("--samples must be non-negative")
    if args.workers < 1:
        parser.error("--workers must be at least 1")
    active_rules = frozenset(args.rule) if args.rule else frozenset(ALL_RULES)
    root = args.root.resolve()

    findings, files_scanned = scan_repository(
        root,
        base=None if args.all else args.base,
        scan_all=args.all,
        rules=active_rules,
        workers=args.workers,
    )

    if args.json:
        counts = {rule: 0 for rule in ALL_RULES if rule in active_rules}
        for f in findings:
            counts[f.rule] = counts.get(f.rule, 0) + 1
        payload = {
            "files_scanned": files_scanned,
            "total_findings": len(findings),
            "counts": counts,
            "findings": [f.to_dict() for f in findings],
        }
        print(json.dumps(payload, indent=2))
    elif args.stats:
        print(format_stats(findings, files_scanned, samples_per_rule=args.samples), end="")
    else:
        if not findings:
            print(f"No semantic faithfulness advisories ({files_scanned} Lean file(s) scanned).")
        else:
            for f in findings:
                line_text = f"{_collapse_ws(f.path)}:{f.line}: [{f.rule}] {_collapse_ws(f.message)}"
                if args.github:
                    print("  " + escape_github(line_text))
                else:
                    print(line_text)

    if findings and (args.github or args.summary_file is not None):
        md = format_markdown(findings, files_scanned)
        if args.summary_file is not None:
            args.summary_file.parent.mkdir(parents=True, exist_ok=True)
            with args.summary_file.open("a", encoding="utf-8") as fh:
                fh.write("\n" + md)
        if args.github:
            step_summary = os.environ.get("GITHUB_STEP_SUMMARY")
            if step_summary:
                with Path(step_summary).open("a", encoding="utf-8") as fh:
                    fh.write("\n" + md)
            if not args.json:
                for notice in emit_github_notices(findings, limit=args.limit):
                    print(notice)

    return 1 if (args.strict and findings) else 0


if __name__ == "__main__":
    raise SystemExit(main())
