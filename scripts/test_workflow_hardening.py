# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Supply-chain and safety invariants for GitHub Actions workflows and composite actions."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

try:
    import yaml
except ImportError:  # pragma: no cover - stdlib fallback for minimal Python environments
    yaml = None

ROOT = Path(__file__).resolve().parents[1]
WORKFLOWS_DIR = ROOT / ".github/workflows"
ACTIONS_DIR = ROOT / ".github/actions"
YAML_SUFFIXES = frozenset({".yml", ".yaml"})

# External action uses must pin a full 40-char lowercase commit SHA with an inline version comment.
USES_LINE_RE = re.compile(r"""^\s*(?:-\s+)*(?:uses|'uses'|"uses"):\s*(.*?)\s*$""")
PINNED_ACTION_REF_RE = re.compile(
    r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*@[0-9a-f]{40}$"
)
VERSION_COMMENT_RE = re.compile(r"^#\s+\S+")

# Block scalar headers: either a mapping entry (possibly after `- ` sequence indicators) or a
# bare sequence item (`- |`). Supports optional chomping/indentation indicators in either order.
_BLOCK_IND = r"[|>](?:[+-][1-9]?|[1-9][+-]?)?"
BLOCK_SCALAR_MAP_RE = re.compile(
    rf"""^(?P<prefix>\s*(?:-\s+)*)(?:'[^']*'|\"[^\"]*\"|[^:#\s][^:]*):\s*{_BLOCK_IND}\s*(?:#.*)?$"""
)
BLOCK_SCALAR_SEQ_RE = re.compile(rf"^(?P<spaces>\s*)-\s+{_BLOCK_IND}\s*(?:#.*)?$")

# Pre-existing jobs in lean_action_ci.yml (touched separately) not yet bounded by timeout-minutes;
# every other job across all workflows, and any newly added job, must declare timeout-minutes.
ALLOWLISTED_NO_TIMEOUT_JOBS: dict[str, frozenset[str]] = {
    "lean_action_ci.yml": frozenset(
        {"select-checks", "source-checks", "lean-checks", "ci-checks"}
    ),
}


@dataclass(frozen=True)
class JobSpec:
    has_permissions: bool = False
    has_timeout: bool = False
    timeout_minutes: int | None = None


def strip_inline_comment(line: str) -> str:
    """Strip a YAML `# ...` comment outside single- and double-quoted strings."""
    quote: str | None = None
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if quote == "'":
            if ch == "'":
                if i + 1 < n and line[i + 1] == "'":
                    i += 2
                    continue
                quote = None
        elif quote == '"':
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                quote = None
        else:
            if ch in ("'", '"') and (i == 0 or line[i - 1] in " \t:-,[{"):
                quote = ch
            elif ch == "#" and (i == 0 or line[i - 1] in " \t"):
                return line[:i].rstrip()
        i += 1
    return line.rstrip()


def block_scalar_parent_indent(line: str) -> int | None:
    """Return the parent indentation column if `line` opens a YAML block scalar, else `None`.

    For sequence-item mappings such as `      - if: >-`, returns the mapping key column (`8`),
    not the `-` column (`6`), so sibling keys on the same sequence item exit the block scalar.
    """
    match = BLOCK_SCALAR_MAP_RE.match(line)
    if match:
        return len(match.group("prefix"))
    match = BLOCK_SCALAR_SEQ_RE.match(line)
    if match:
        return len(match.group("spaces"))
    return None


def unquote_yaml_key(raw: str) -> str:
    """Unquote a single- or double-quoted YAML mapping key, or return an unquoted key as-is."""
    if len(raw) >= 2 and raw[0] == "'" and raw[-1] == "'":
        return raw[1:-1].replace("''", "'")
    if len(raw) >= 2 and raw[0] == '"' and raw[-1] == '"':
        chars: list[str] = []
        i = 1
        end = len(raw) - 1
        escapes = {"n": "\n", "r": "\r", "t": "\t", "\\": "\\", '"': '"', "/": "/"}
        while i < end:
            if raw[i] == "\\" and i + 1 < end:
                chars.append(escapes.get(raw[i + 1], raw[i + 1]))
                i += 2
            else:
                chars.append(raw[i])
                i += 1
        return "".join(chars)
    return raw


def parse_uses_value(raw: str) -> tuple[str | None, str]:
    """Parse a YAML `uses:` RHS into `(unquoted_ref, inline_comment)`.

    Returns `(None, "")` when the scalar is empty, unclosed, or has non-comment trailing text.
    """
    s = raw.strip()
    if not s or s.startswith("#"):
        return None, ""
    if s[0] == "'":
        i = 1
        chars: list[str] = []
        while i < len(s):
            if s[i] == "'":
                if i + 1 < len(s) and s[i + 1] == "'":
                    chars.append("'")
                    i += 2
                    continue
                trailing = s[i + 1:]
                if not trailing:
                    return "".join(chars), ""
                if trailing[0] in " \t" and trailing.lstrip().startswith("#"):
                    return "".join(chars), trailing.lstrip()
                return None, ""
            chars.append(s[i])
            i += 1
        return None, ""
    if s[0] == '"':
        i = 1
        chars = []
        escapes = {"n": "\n", "r": "\r", "t": "\t", "\\": "\\", '"': '"', "/": "/"}
        while i < len(s):
            if s[i] == "\\":
                if i + 1 >= len(s):
                    return None, ""
                chars.append(escapes.get(s[i + 1], s[i + 1]))
                i += 2
                continue
            if s[i] == '"':
                trailing = s[i + 1:]
                if not trailing:
                    return "".join(chars), ""
                if trailing[0] in " \t" and trailing.lstrip().startswith("#"):
                    return "".join(chars), trailing.lstrip()
                return None, ""
            chars.append(s[i])
            i += 1
        return None, ""
    match = re.search(r"[ \t]+#", s)
    if match:
        return s[:match.start()].rstrip(), s[match.start():].lstrip()
    return s, ""


def iter_uses_entries(text: str) -> list[tuple[int, str | None, str, str]]:
    """Return `(lineno, parsed_ref, inline_comment, raw_rhs)` for every `uses:` outside scalars."""
    entries: list[tuple[int, str | None, str, str]] = []
    in_block_scalar: int | None = None
    for lineno, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        indent = len(line) - len(line.lstrip(" "))
        if in_block_scalar is not None:
            if stripped and indent <= in_block_scalar:
                in_block_scalar = None
            else:
                continue
        if not stripped or stripped.startswith("#"):
            continue
        match = USES_LINE_RE.match(line)
        if match:
            raw = match.group(1)
            ref, comment = parse_uses_value(raw)
            entries.append((lineno, ref, comment, raw))
        parent_indent = block_scalar_parent_indent(line)
        if parent_indent is not None:
            in_block_scalar = parent_indent
    return entries


def find_unpinned_uses(text: str) -> list[tuple[int, str]]:
    """Return `(line_number, raw_value)` for every non-local `uses:` lacking a 40-char SHA pin."""
    bad: list[tuple[int, str]] = []
    for lineno, ref, comment, raw in iter_uses_entries(text):
        if ref is None:
            bad.append((lineno, raw))
            continue
        if ref.startswith("./"):
            continue
        if not (PINNED_ACTION_REF_RE.fullmatch(ref) and VERSION_COMMENT_RE.match(comment)):
            bad.append((lineno, raw))
    return bad


def collect_yaml_uses(data: dict) -> list[object]:
    """Collect every job-level and step-level `uses` value from a parsed workflow or action."""
    found: list[object] = []
    jobs = data.get("jobs")
    if isinstance(jobs, dict):
        for job in jobs.values():
            if not isinstance(job, dict):
                continue
            if "uses" in job:
                found.append(job["uses"])
            steps = job.get("steps")
            if isinstance(steps, list):
                for step in steps:
                    if isinstance(step, dict) and "uses" in step:
                        found.append(step["uses"])
    runs = data.get("runs")
    if isinstance(runs, dict):
        steps = runs.get("steps")
        if isinstance(steps, list):
            for step in steps:
                if isinstance(step, dict) and "uses" in step:
                    found.append(step["uses"])
    return found


def find_unpinned_uses_yaml(data: dict) -> list[object]:
    """Return every parsed non-local `uses` value that is not a 40-char commit-SHA reference."""
    bad: list[object] = []
    for value in collect_yaml_uses(data):
        if not isinstance(value, str):
            bad.append(value)
            continue
        if value.startswith("./"):
            continue
        if not PINNED_ACTION_REF_RE.fullmatch(value):
            bad.append(value)
    return bad


def parse_valid_timeout_minutes(raw: str) -> int | None:
    """Parse a positive integer `timeout-minutes` scalar in `[1, 360]`, or return `None`."""
    value = raw.strip()
    if not re.fullmatch(r"[1-9][0-9]*", value):
        return None
    minutes = int(value)
    return minutes if 1 <= minutes <= 360 else None


def is_valid_timeout_minutes(value: object) -> bool:
    """Return whether a parsed YAML value is a non-boolean integer in `[1, 360]`."""
    return isinstance(value, int) and not isinstance(value, bool) and 1 <= value <= 360


def parse_workflow_jobs_stdlib(text: str) -> tuple[bool, dict[str, JobSpec]]:
    """Parse `(has_top_permissions, {job_name: JobSpec})` using stdlib only."""
    has_top_permissions = False
    pending_top_permissions = False
    jobs: dict[str, JobSpec] = {}
    in_jobs = False
    job_indent: int | None = None
    prop_indent: int | None = None
    current_job: str | None = None
    pending_job_permissions = False
    in_block_scalar: int | None = None

    for line in text.splitlines():
        stripped = line.strip()
        indent = len(line) - len(line.lstrip(" "))
        if in_block_scalar is not None:
            if stripped and indent <= in_block_scalar:
                in_block_scalar = None
            else:
                continue
        if not stripped or stripped.startswith("#"):
            continue
        code = strip_inline_comment(stripped)
        if not code:
            continue
        if pending_top_permissions:
            if indent > 0:
                has_top_permissions = True
            pending_top_permissions = False
        if pending_job_permissions:
            if current_job is not None and prop_indent is not None and indent > prop_indent:
                spec = jobs[current_job]
                jobs[current_job] = JobSpec(
                    has_permissions=True,
                    has_timeout=spec.has_timeout,
                    timeout_minutes=spec.timeout_minutes,
                )
            pending_job_permissions = False
        if indent == 0:
            in_jobs = code == "jobs:"
            job_indent = None
            prop_indent = None
            current_job = None
            if code == "permissions:":
                pending_top_permissions = True
            elif code.startswith("permissions:"):
                rhs = code.split(":", 1)[1].strip()
                if rhs and rhs.lower() not in {"null", "~"}:
                    has_top_permissions = True
        elif in_jobs:
            if job_indent is None:
                job_indent = indent
            if indent == job_indent and code.endswith(":") and not code.startswith("-"):
                current_job = unquote_yaml_key(code[:-1].strip())
                prop_indent = None
                jobs[current_job] = JobSpec()
            elif current_job is not None and indent > job_indent:
                if prop_indent is None:
                    prop_indent = indent
                if indent == prop_indent and not code.startswith("-"):
                    spec = jobs[current_job]
                    if code == "permissions:":
                        pending_job_permissions = True
                    elif code.startswith("permissions:"):
                        rhs = code.split(":", 1)[1].strip()
                        if rhs and rhs.lower() not in {"null", "~"}:
                            jobs[current_job] = JobSpec(
                                has_permissions=True,
                                has_timeout=spec.has_timeout,
                                timeout_minutes=spec.timeout_minutes,
                            )
                    elif code.startswith("timeout-minutes:"):
                        raw_timeout = code.split(":", 1)[1]
                        jobs[current_job] = JobSpec(
                            has_permissions=spec.has_permissions,
                            has_timeout=True,
                            timeout_minutes=parse_valid_timeout_minutes(raw_timeout),
                        )
        parent_indent = block_scalar_parent_indent(line)
        if parent_indent is not None:
            in_block_scalar = parent_indent

    return has_top_permissions, jobs


def check_permissions_violations(text: str) -> list[str]:
    """Return permission violations for a workflow YAML string (stdlib + PyYAML parity check)."""
    violations: list[str] = []
    has_top, jobs = parse_workflow_jobs_stdlib(text)
    if not jobs:
        violations.append("no jobs found")
    elif not has_top:
        for name, spec in jobs.items():
            if not spec.has_permissions:
                violations.append(f"job {name!r} missing permissions")
    if yaml is not None:
        data = yaml.safe_load(text)
        yaml_has_top = isinstance(data, dict) and data.get("permissions") is not None
        yaml_jobs = data.get("jobs") if isinstance(data, dict) and isinstance(data.get("jobs"), dict) else {}
        if has_top != yaml_has_top:
            violations.append(f"stdlib/yaml top-level permissions mismatch: {has_top} vs {yaml_has_top}")
        if list(jobs) != [str(k) for k in yaml_jobs]:
            violations.append(f"stdlib/yaml jobs mismatch: {list(jobs)} vs {list(yaml_jobs)}")
        if not yaml_has_top:
            for jname, jcfg in yaml_jobs.items():
                if not isinstance(jcfg, dict) or jcfg.get("permissions") is None:
                    msg = f"job {str(jname)!r} missing permissions"
                    if msg not in violations:
                        violations.append(msg)
    return violations


def check_timeout_violations(
    text: str,
    allowed_missing: frozenset[str] = frozenset(),
) -> list[str]:
    """Return timeout-minutes violations for a workflow YAML string (stdlib + PyYAML check)."""
    violations: list[str] = []
    _, jobs = parse_workflow_jobs_stdlib(text)
    for name, spec in jobs.items():
        if not spec.has_timeout:
            if name not in allowed_missing:
                violations.append(f"job {name!r} missing timeout-minutes")
        elif spec.timeout_minutes is None:
            violations.append(f"job {name!r} has invalid timeout-minutes")
    if yaml is not None:
        data = yaml.safe_load(text)
        yaml_jobs = data.get("jobs") if isinstance(data, dict) and isinstance(data.get("jobs"), dict) else {}
        if list(jobs) != [str(k) for k in yaml_jobs]:
            violations.append(f"stdlib/yaml jobs mismatch: {list(jobs)} vs {list(yaml_jobs)}")
        for jname, jcfg in yaml_jobs.items():
            key = str(jname)
            if not isinstance(jcfg, dict) or "timeout-minutes" not in jcfg:
                if key not in allowed_missing:
                    msg = f"job {key!r} missing timeout-minutes"
                    if msg not in violations:
                        violations.append(msg)
                continue
            timeout = jcfg["timeout-minutes"]
            if not is_valid_timeout_minutes(timeout):
                msg = f"job {key!r} has invalid timeout-minutes"
                if msg not in violations:
                    violations.append(msg)
            elif key in jobs and jobs[key].timeout_minutes != timeout:
                violations.append(
                    f"stdlib/yaml timeout mismatch for {key!r}: "
                    f"{jobs[key].timeout_minutes} vs {timeout}"
                )
    return violations


def workflow_paths(workflows_dir: Path = WORKFLOWS_DIR) -> list[Path]:
    """Return sorted `.yml` and `.yaml` workflow files under `workflows_dir`."""
    return sorted(
        p for p in workflows_dir.iterdir()
        if p.is_file() and p.suffix in YAML_SUFFIXES
    )


def action_paths(actions_dir: Path = ACTIONS_DIR) -> list[Path]:
    """Return sorted `.yml` and `.yaml` composite action files under `actions_dir`."""
    if not actions_dir.is_dir():
        return []
    return sorted(
        p for p in actions_dir.rglob("*")
        if p.is_file() and p.suffix in YAML_SUFFIXES
    )


class WorkflowHardeningTests(unittest.TestCase):
    def test_all_workflows_and_actions_parse_as_valid_yaml(self):
        if yaml is None:
            self.skipTest("PyYAML not installed")
        paths = workflow_paths() + action_paths()
        self.assertTrue(paths, "expected at least one workflow or action file")
        for path in paths:
            with self.subTest(path=path.relative_to(ROOT)):
                data = yaml.safe_load(path.read_text(encoding="utf-8"))
                self.assertIsInstance(data, dict)

    def test_all_external_actions_are_pinned_to_full_commit_sha(self):
        paths = workflow_paths() + action_paths()
        self.assertTrue(paths)
        for path in paths:
            text = path.read_text(encoding="utf-8")
            with self.subTest(path=path.relative_to(ROOT)):
                self.assertEqual(find_unpinned_uses(text), [])
                if yaml is not None:
                    data = yaml.safe_load(text)
                    self.assertEqual(find_unpinned_uses_yaml(data), [])
                    stdlib_refs = [ref for _, ref, _, _ in iter_uses_entries(text)]
                    self.assertEqual(stdlib_refs, collect_yaml_uses(data))

    def test_all_workflows_declare_explicit_permissions(self):
        paths = workflow_paths()
        self.assertTrue(paths)
        for path in paths:
            text = path.read_text(encoding="utf-8")
            with self.subTest(workflow=path.name):
                self.assertEqual(check_permissions_violations(text), [])

    def test_pr_title_workflow_has_empty_permissions_and_timeout(self):
        text = (WORKFLOWS_DIR / "pr-title.yml").read_text(encoding="utf-8")
        self.assertIn("\npermissions: {}\n", text)
        has_top, jobs = parse_workflow_jobs_stdlib(text)
        self.assertTrue(has_top)
        self.assertEqual(
            jobs,
            {"check-title": JobSpec(has_permissions=False, has_timeout=True, timeout_minutes=5)},
        )
        if yaml is not None:
            data = yaml.safe_load(text)
            self.assertEqual(data["permissions"], {})
            self.assertEqual(data["jobs"]["check-title"]["timeout-minutes"], 5)

    def test_pr_title_runs_on_title_edits_and_shares_its_pattern_with_pr_notices(self):
        title = (WORKFLOWS_DIR / "pr-title.yml").read_text(encoding="utf-8")
        ci = (WORKFLOWS_DIR / "lean_action_ci.yml").read_text(encoding="utf-8")
        self.assertIn("\n    types: [edited]\n", title)
        # A skipped run on a description edit would hide an earlier failure from `queue_pr.py`.
        self.assertNotIn("\n    if:", title)
        grep = re.compile(r"grep -Eq '([^']+)'")
        patterns = grep.findall(title)
        self.assertEqual(len(patterns), 1)
        notices = ci[ci.index("\n  pr-notices:\n"):]
        self.assertEqual(grep.findall(notices[notices.index('- name: "PR title"'):]), patterns)
        # A re-run reuses the event payload, so the step reads the current title through the API.
        self.assertIn('gh api "repos/$GITHUB_REPOSITORY/pulls/$PR_NUMBER" --jq .title', notices)
        pattern = re.compile(patterns[0])
        self.assertTrue(pattern.search("ci(workflows): check the title in pr-notices"))
        self.assertTrue(pattern.search("fix: something"))
        for bad in ("Fix something", "feat(X): ends with a period.", "feat(X):no space"):
            self.assertIsNone(pattern.search(bad))

    def test_hardened_workflow_jobs_declare_positive_timeout_minutes(self):
        paths = workflow_paths()
        self.assertTrue(paths)
        for path in paths:
            text = path.read_text(encoding="utf-8")
            allowed_missing = ALLOWLISTED_NO_TIMEOUT_JOBS.get(path.name, frozenset())
            with self.subTest(workflow=path.name):
                self.assertEqual(check_timeout_violations(text, allowed_missing), [])

    def test_manual_workflow_uses_newline_delimited_xargs(self):
        text = (WORKFLOWS_DIR / "manual.yml").read_text(encoding="utf-8")
        self.assertIn("xargs -d '\\n' -r sudo rm -f --", text)
        self.assertNotIn("| xargs -r sudo rm -f --", text)

        if shutil.which("xargs") is None:
            self.skipTest("xargs not installed")
        version = subprocess.run(
            ["xargs", "--version"], text=True, capture_output=True, check=False
        )
        if version.returncode != 0 or "GNU" not in version.stdout:
            self.skipTest("GNU xargs required for -d '\\n'")
        empty = subprocess.run(
            ["xargs", "-d", "\n", "-r", "printf", "[%s]\n"],
            input="", text=True, capture_output=True, check=True,
        )
        self.assertEqual(empty.stdout, "")
        tricky = subprocess.run(
            ["xargs", "-d", "\n", "-r", "printf", "[%s]\n"],
            input="pkg with spaces 'quote' \"dbl\".deb\nplain.deb\n",
            text=True, capture_output=True, check=True,
        )
        self.assertEqual(
            tricky.stdout,
            "[pkg with spaces 'quote' \"dbl\".deb]\n[plain.deb]\n",
        )

    def test_adversarial_uses_pinning_matrix(self):
        sha = "3d3c42e5aac5ba805825da76410c181273ba90b1"
        sample = "\n".join([
            "jobs:",
            "  a:",
            "    steps:",
            "      - uses: ./local/action",
            "      - uses: './.github/actions/install-lean'",
            '      - uses: "./.github/actions/cache-guide-deps" # local',
            f"      - uses: actions/checkout@{sha} # v7.0.1",
            f'      - uses: "actions/checkout@{sha}" # v7.0.1',
            f"      - uses: 'actions/checkout@{sha}' # v7.0.1",
            "      - if: >-",
            "          github.ref == 'refs/heads/main' &&",
            "          github.event_name == 'schedule'",
            "        uses: actions/upload-artifact@v4",
            "      - name: |-",
            "          multiline step name",
            f"        uses: actions/checkout@{sha}",
            "      - uses: actions/checkout@v4",
            "      - uses: actions/checkout@3d3c42e5aac5",
            f"      - uses: 'actions/checkout@{sha} # v7.0.1'",
            "      - name: Ignore run body",
            "        run: |",
            "          uses: actions/not-a-step@v1",
            "  reusable_bad:",
            "    uses: org/repo/.github/workflows/ci.yml@main",
            "  reusable_ok:",
            f"    uses: org/repo/.github/workflows/ci.yml@{sha} # v1.0.0",
        ])
        self.assertEqual(
            find_unpinned_uses(sample),
            [
                (13, "actions/upload-artifact@v4"),
                (16, f"actions/checkout@{sha}"),
                (17, "actions/checkout@v4"),
                (18, "actions/checkout@3d3c42e5aac5"),
                (19, f"'actions/checkout@{sha} # v7.0.1'"),
                (24, "org/repo/.github/workflows/ci.yml@main"),
            ],
        )
        if yaml is not None:
            data = yaml.safe_load(sample)
            self.assertEqual(
                find_unpinned_uses_yaml(data),
                [
                    "actions/upload-artifact@v4",
                    "actions/checkout@v4",
                    "actions/checkout@3d3c42e5aac5",
                    f"actions/checkout@{sha} # v7.0.1",
                    "org/repo/.github/workflows/ci.yml@main",
                ],
            )
            stdlib_refs = [ref for _, ref, _, _ in iter_uses_entries(sample)]
            self.assertEqual(stdlib_refs, collect_yaml_uses(data))

    def test_adversarial_flow_mapping_uses_caught_by_yaml(self):
        if yaml is None:
            self.skipTest("PyYAML not installed")
        sample = "jobs:\n  a:\n    steps:\n      - { uses: actions/checkout@v4 }\n"
        self.assertEqual(find_unpinned_uses_yaml(yaml.safe_load(sample)), ["actions/checkout@v4"])

    def test_adversarial_inline_comments_and_block_scalars_in_jobs(self):
        valid_with_comments = "\n".join([
            "permissions: # workflow scope",
            "  contents: read",
            "jobs: # all jobs",
            "  job_a: # first job",
            "    runs-on: ubuntu-24.04",
            "    timeout-minutes: 15 # minutes",
            "    steps:",
            "      - if: >-",
            "          true",
            "        run: echo ok",
            "  job_b: # second job",
            "    runs-on: ubuntu-24.04",
            "    timeout-minutes: 30 # minutes",
            "    steps:",
            "      - run: echo ok",
        ])
        has_top, jobs = parse_workflow_jobs_stdlib(valid_with_comments)
        self.assertTrue(has_top)
        self.assertEqual(
            jobs,
            {
                "job_a": JobSpec(has_permissions=False, has_timeout=True, timeout_minutes=15),
                "job_b": JobSpec(has_permissions=False, has_timeout=True, timeout_minutes=30),
            },
        )
        self.assertEqual(check_permissions_violations(valid_with_comments), [])
        self.assertEqual(check_timeout_violations(valid_with_comments), [])

        missing_second_job_perm_and_timeout = "\n".join([
            "jobs: # per-job permissions",
            "  job_a: # complete",
            "    permissions:",
            "      contents: read",
            "    timeout-minutes: 10",
            "    steps:",
            "      - run: echo a",
            "  job_b: # missing permissions and timeout",
            "    runs-on: ubuntu-24.04",
            "    steps:",
            "      - run: echo b",
        ])
        self.assertEqual(
            check_permissions_violations(missing_second_job_perm_and_timeout),
            ["job 'job_b' missing permissions"],
        )
        self.assertEqual(
            check_timeout_violations(missing_second_job_perm_and_timeout),
            ["job 'job_b' missing timeout-minutes"],
        )

        null_top_permissions = "\n".join([
            "permissions: # null mapping does not grant/declare permissions",
            "jobs:",
            "  a:",
            "    runs-on: ubuntu-24.04",
            "    timeout-minutes: 10",
            "    steps:",
            "      - run: echo a",
        ])
        self.assertEqual(
            check_permissions_violations(null_top_permissions),
            ["job 'a' missing permissions"],
        )

    def test_adversarial_timeout_values_rejected(self):
        invalid_cases = [
            "true", "false", "0", "-5", "361", "999", "", "'15'", '"15"', "15.5", "15#bad",
        ]
        for raw in invalid_cases:
            wf = "\n".join([
                "permissions: {}",
                "jobs:",
                "  a:",
                "    runs-on: ubuntu-latest",
                f"    timeout-minutes: {raw}".rstrip(),
                "    steps:",
                "      - run: echo hi",
            ])
            with self.subTest(timeout_raw=raw):
                self.assertEqual(
                    check_timeout_violations(wf),
                    ["job 'a' has invalid timeout-minutes"],
                )
        # Octal-looking leading zeros are also rejected by the stdlib parser (YAML 1.1/1.2 hazard).
        self.assertIsNone(parse_valid_timeout_minutes("015"))
        # Invalid timeout-minutes fails even if the job is allowlisted for omitting timeout-minutes.
        allowlisted_invalid = (
            "permissions: {}\njobs:\n  a:\n    timeout-minutes: true\n    steps:\n      - run: echo hi\n"
        )
        self.assertEqual(
            check_timeout_violations(allowlisted_invalid, allowed_missing=frozenset({"a"})),
            ["job 'a' has invalid timeout-minutes"],
        )

        # Step-level timeout-minutes must not satisfy a missing job-level timeout-minutes.
        step_only = "\n".join([
            "permissions: {}",
            "jobs:",
            "  a:",
            "    runs-on: ubuntu-latest",
            "    steps:",
            "      - timeout-minutes: 5",
            "        run: echo hi",
        ])
        self.assertEqual(check_timeout_violations(step_only), ["job 'a' missing timeout-minutes"])

    def test_discovers_both_yml_and_yaml_extensions(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            wf_dir = root / "workflows"
            act_dir = root / "actions"
            (act_dir / "a").mkdir(parents=True)
            (act_dir / "b").mkdir(parents=True)
            wf_dir.mkdir()
            (wf_dir / "one.yml").write_text("", encoding="utf-8")
            (wf_dir / "two.yaml").write_text("", encoding="utf-8")
            (wf_dir / "README.md").write_text("", encoding="utf-8")
            (act_dir / "a/action.yml").write_text("", encoding="utf-8")
            (act_dir / "b/action.yaml").write_text("", encoding="utf-8")
            (act_dir / "b/helper.py").write_text("", encoding="utf-8")

            self.assertEqual([p.name for p in workflow_paths(wf_dir)], ["one.yml", "two.yaml"])
            self.assertEqual(
                [p.relative_to(act_dir).as_posix() for p in action_paths(act_dir)],
                ["a/action.yml", "b/action.yaml"],
            )

    def test_parallel_defs_advisory_guards_against_silent_timeout(self):
        ci = (WORKFLOWS_DIR / "lean_action_ci.yml").read_text(encoding="utf-8")
        marker = "### Parallel-definition and duplicate-statement notices (incomplete)"
        self.assertIn("id: parallel-defs-advisory", ci)
        self.assertIn('SCAN_TIMEOUT_SEC="${PARALLEL_DEFS_TIMEOUT_SEC:-480}"', ci)
        self.assertIn(
            'timeout -k 30 "$SCAN_TIMEOUT_SEC" python3 -B scripts/parallel_defs.py --theorems',
            ci,
        )
        self.assertIn(
            'timeout -k 30 "$SCAN_TIMEOUT_SEC" python3 -B scripts/parallel_defs.py --both',
            ci,
        )
        self.assertIn(
            "steps.parallel-defs-advisory.outcome == 'failure'",
            ci,
        )
        self.assertGreaterEqual(ci.count(marker), 4)
        if yaml is not None:
            data = yaml.safe_load(ci)
            steps = data["jobs"]["lean-checks"]["steps"]
            advisory_idx = next(
                i for i, s in enumerate(steps) if s.get("id") == "parallel-defs-advisory"
            )
            fallback_idx = next(
                i
                for i, s in enumerate(steps)
                if s.get("name") == "Record interrupted duplication advisory"
            )
            upload_idx = next(
                i
                for i, s in enumerate(steps)
                if s.get("name") == "Upload early Lean advisory notices"
            )
            self.assertEqual(steps[advisory_idx].get("timeout-minutes"), 10)
            self.assertLess(advisory_idx, fallback_idx)
            self.assertLess(fallback_idx, upload_idx)
            self.assertTrue(steps[fallback_idx].get("continue-on-error"))


if __name__ == "__main__":
    unittest.main()
