# Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Exercise the actual Lean entry point without Lake, GitHub credentials or a network."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


def page(*args, total=1, more=False):
    return {"data": {"repository": {"pullRequests": {
        "totalCount": total, "nodes": list(args), "pageInfo": {"hasNextPage": more},
    }}}}


def item(n=1, **fields):
    return dict(number=n, title="feat(SQL): join", url=f"https://example.org/{n}",
                author=None, isDraft=False, headRefOid="a" * 40, baseRefOid="b" * 40,
                updatedAt="2027-01-01T00:00:00Z") | fields


def paths(*names):
    return {"nodes": [{"path": p} for p in names]}


@unittest.skipUnless(shutil.which("lean"), "needs the pinned Lean toolchain")
class ContributorCLI(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.root = Path(temp.name)
        (cls.root / "scripts").mkdir()
        (cls.root / "roadmap").mkdir()
        for path in ("lean-toolchain", "frontier", "scripts/Frontier.lean"):
            shutil.copy(ROOT / path, cls.root / path)
        (cls.root / "roadmap/sample.md").write_text(
            "### Trees\n- **Matching** ([#23](https://github.com/cslib-community/"
            "cslib-frontier/issues/23)): find a matching.\n- **Flow:** capacities\n"
            "  More on cuts in [#42](https://github.com/cslib-community/cslib-frontier/issues/42).\n"
            "### Games ([#11](https://github.com/cslib-community/cslib-frontier/issues/11))\n"
            "| 2 | [#15](https://github.com/cslib-community/cslib-frontier/issues/15) |\n")
        # No writes are supported by this stand-in. Fail on any unrecognized request.
        gh = cls.root / "gh"
        gh.write_text("""#!/bin/sh
set -eu
[ "$1 $2 $3 $4 $5" = "api --hostname github.com graphql -f" ]
case "$6" in
  "query=query("*"pullRequest(number:"*) printf '%s' "$FILES" ;;
  "query=query("*"issueOrPullRequest("*)
    case "$6" in
      *"closedByPullRequestsReferences("*"includeClosedPrs:true"*) printf '%s' "$RESPONSE" ;;
      *) exit 98 ;;
    esac ;;
  "query=query("*) printf '%s' "$RESPONSE" ;;
  *) exit 99 ;;
esac
""")
        gh.chmod(0o755)
        git = cls.root / "git"
        git.write_text("""#!/bin/sh
case "$*" in
  "branch --show-current") echo feat/join ;;
  "rev-parse HEAD") echo 0123456789 ;;
  *) exit 99 ;;
esac
""")
        git.chmod(0o755)

    def cli(self, *args, data=None, files=None, stdin=None, code=0, human=False):
        proc = subprocess.run(
            [self.root / "frontier", *args] + ([] if human else ["--json"]),
            cwd=self.root.parent, timeout=60,
            text=True, input=json.dumps(stdin), capture_output=True,
            env={**os.environ, "PATH": f"{self.root}:{os.environ['PATH']}",
                 "RESPONSE": json.dumps(data), "FILES": json.dumps(files)},
        )
        self.assertEqual(proc.returncode, code, proc.stderr + proc.stdout)
        if code == 2:
            self.assertTrue(proc.stderr)
            self.assertEqual(proc.stdout, "")
            return
        if human:
            return proc.stdout
        result = json.loads(proc.stdout)
        self.assertEqual(result["schema"], 1)
        self.assertEqual(result["command"], args[0])
        return result["data"]

    def test_read_only_offline_workflow(self):
        rows = self.cli("opportunities", "trees", "MATCH")["items"]
        self.assertEqual([(r["line"], r["issues"]) for r in rows], [(2, [23])])
        more = self.cli("opportunities", "cuts")["items"]
        self.assertEqual([(r["title"], r["line"], r["issues"]) for r in more], [("Flow", 3, [42])])
        refs = self.cli("opportunities", "games")["items"]
        self.assertEqual([(r["reference"], r["issues"]) for r in refs], [(True, [11]), (True, [15])])
        for cmd in ("claim", "handoff"):
            draft = self.cli(cmd, "23", "builder", "the matching bound")
            self.assertFalse(draft["posted"])
            self.assertIn("Worker ID: builder\n", draft["draft"])
            self.assertIn("feat/join", draft["draft"])
            self.assertIn("the matching bound", draft["draft"])
            # Only the ownership line should identify the worker to the stale-claim scanner.
            self.assertEqual("Owner: `builder`" in draft["draft"].splitlines(), cmd == "claim")
            self.assertNotIn("RELEASED", draft["draft"])
        release = self.cli("release", "23", "builder", "available for repair")
        self.assertFalse(release["posted"])
        self.assertIn("RELEASED by=builder reason=available for repair", release["draft"].splitlines())
        self.assertFalse((self.root / ".lake/packages").exists())

    def test_tender_keeps_native_flags_json_errors_and_exit_codes(self):
        # The Lean job tests the interface in isolation. The real report and its dependencies
        # run in the source-only job and must stay out of the Lean job's dependency graph.
        with tempfile.TemporaryDirectory() as mock:
            python = Path(mock) / "python3"
            python.write_text("""#!/bin/sh
set -eu
[ "$1 $2" = "-B scripts/tender_report.py" ]
shift 2
printf '%s\\n' "$@" >&2
echo '{"actions":[]}'
exit 2
""")
            python.chmod(0o755)
            opts = ["--actions", "--pr", "42", "--pr", "123", "--json"]
            proc = subprocess.run([self.root / "frontier", "tender", *opts], capture_output=True,
                                  text=True, timeout=60, env={**os.environ, "PATH": f"{mock}:{os.environ['PATH']}"})
            self.assertEqual(proc.stderr.splitlines(), opts)
            self.assertEqual(proc.returncode, 2)
            self.assertEqual(proc.stdout, '{"actions":[]}\n')

    def test_open_roadmap_excludes_closed_links_and_rejects_partial_results(self):
        issues = {"nodes": [item(42, title="Flow"), item(45, title="Support rotation")],
                  "totalCount": 2, "pageInfo": {"hasNextPage": False}}
        data = [{"data": {"repository": {"issues": issues}}}]
        other = self.cli("issues", "support", data=data)
        self.assertEqual([r["number"] for r in other["items"]], [45])
        live = self.cli("opportunities", "--open", data=data)
        self.assertTrue(live["openOnly"])
        self.assertEqual([(r["title"], r["issues"]) for r in live["items"]], [("Flow", [42])])
        issues["totalCount"] = 3
        self.cli("opportunities", "--open", data=data, code=2)

    def test_status_and_invalid_input(self):
        issue = {"__typename": "Issue", "title": "join", "state": "OPEN", "url": "https://example.org",
                 "author": None, "assignees": {"nodes": []},
                 "bodyText": "SQL", "comments": {"totalCount": 0, "nodes": []},
                 "closedByPullRequestsReferences": {"totalCount": 0, "nodes": []}}
        data = {"data": {"repository": {"issueOrPullRequest": issue}}}
        self.assertEqual(self.cli("status", "1", data=data), issue)
        self.cli("status", "@secret", data=data, code=2)
        self.cli("status", "1", data={"errors": [{}], **data}, code=2)
        self.cli("conflicts", "../file", code=2)
        self.cli("opportunities", "--loop", code=2)
        self.cli("opportunities", "--json", code=2)
        self.cli("claim", "23", "builder", "extra\nline", code=2)

    def test_status_uses_all_review_pages_at_the_same_revision(self):
        review = dict(id="r1", state="CHANGES_REQUESTED", author=None, commit=None, bodyText="fix",
                      createdAt="2027-01-01T00:00:00Z", url="https://example.org/r1")
        approval = dict(review, id="r2", state="APPROVED", commit={"oid": "a" * 40})
        pr = item(__typename="PullRequest", baseRefName="main", headRefName="feat/join",
                  state="OPEN", bodyText="change", assignees={"nodes": [{"login": "student"}]},
                  comments={"totalCount": 0, "nodes": []}, reviews={"totalCount": 2, "nodes": [review]})
        data = {"data": {"repository": {"issueOrPullRequest": pr}}}

        def chunk(entry, head="a"):
            return {"data": {"repository": {"pullRequest": dict(
                pr, headRefOid=head * 40, reviews={"nodes": [entry]})}}}

        pages = [chunk(review), chunk(approval)]
        out = self.cli("status", "1", "--thread", data=data, files=pages)
        self.assertEqual(out["reviews"]["nodes"], [review, approval])
        self.assertEqual(out["assignees"], pr["assignees"])
        self.cli("status", "1", data=data, files=[chunk(review)] * 2, code=2)
        self.cli("status", "1", data=data, files=[chunk(review), chunk(approval, "b")], code=2)

    def test_issue_preview_includes_closed_attempts_and_keeps_text_direction(self):
        controls = "\u061c\u200e\u200f\u202a\u202b\u202c\u202d\u202e\u2066\u2067\u2068\u2069"
        title = f"λ{controls}bound"
        refs = [{"url": "https://example.org/2", "state": "CLOSED"},
                {"url": "https://example.org/3", "state": "MERGED"}]
        issue = dict(__typename="Issue", title=title, state="CLOSED", url="https://example.org/1",
                     author=None, assignees={"nodes": []}, bodyText="Previous attempts",
                     comments={"totalCount": 0, "nodes": []},
                     closedByPullRequestsReferences={"totalCount": 2, "nodes": refs})
        data = {"data": {"repository": {"issueOrPullRequest": issue}}}
        preview = self.cli("status", "1", data=data, human=True)
        self.assertIn("λ" + " " * len(controls) + "bound", preview)
        for ref in refs:
            self.assertIn(f"{ref['state']} {ref['url']}", preview)
        self.assertEqual(self.cli("status", "1", data=data)["title"], title)

    def test_drafts_and_later_files_are_visible(self):
        a = item(isDraft=True, changedFiles=2, files=paths("SQLX/F.lean"))
        b = item(2, changedFiles=1, files=paths("SQL.lean"))
        data = [page(a, total=2, more=True), page(b, total=2)]
        def chunk(which, head="a"):
            return {"data": {"repository": {"pullRequest": dict(
                a, state="OPEN", headRefOid=head * 40, files=paths(which))}}}
        chunks = [chunk("SQLX/F.lean"), chunk("SQL/F.lean")]
        result = self.cli("conflicts", "./SQL/", data=data, files=chunks)
        self.assertEqual(result["scanned"], 2)
        self.assertEqual([r["matches"] for r in result["items"]], [["SQL/F.lean"]])
        self.assertEqual(self.cli("conflicts", "SQL", data=data, files=chunks[:1],
                                  code=3)["incomplete"], [1])
        self.cli("conflicts", "SQL", data=data, files=[chunk("SQL/F.lean", "c")], code=2)
        self.cli("conflicts", "SQL", data=data[:1], files=chunks, code=2)

    def test_maintenance_and_unknowns(self):
        check = {"commit": {"statusCheckRollup": {"state": "FAILURE"}}}
        a = item(mergeable="CONFLICTING", reviewDecision=None, commits={"nodes": [check]},
                 author={"login": "Example"})
        b = item(2, isDraft=True)
        c = item(3, mergeable="UNKNOWN", reviewDecision=None, commits={"nodes": []})
        d = item(4, mergeable="UNKNOWN", reviewDecision="CHANGES_REQUESTED", commits={"nodes": []})
        data = [page(a, b, c, d, total=4)]
        result = self.cli("maintenance", "sql", data=data)
        self.assertEqual([r["matches"] for r in result["items"]],
                         [["conflict", "checks failed"], ["changes requested"]])
        one = self.cli("maintenance", "--author", "example", "SQL", data=data)
        self.assertEqual([r["number"] for r in one["items"]], [1])
        self.cli("maintenance", data=[page(a, a, total=2)], code=2)

    def test_only_compare_matched_adjudications(self):
        good = {"workflow": "A", "caught": ["bound"], "unnecessary": 0}
        bad = {"workflow": "B", "caught": [], "unnecessary": 1}
        before = {"caseId": "before", "expected": ["bound"], "runs": [good, bad]}
        after = {"caseId": "after", "expected": [], "runs": [bad, dict(good, caught=[])]}
        scores = self.cli("evaluate", stdin=[before, after])["items"]
        self.assertEqual([(s["caught"], s["missed"], s["cleanCasesChallenged"],
                           s["unnecessary"]) for s in scores], [(1, 0, 0, 0), (0, 1, 1, 2)])
        for labels in ([before, before], [before, dict(after, runs=[bad])],
                       [dict(before, expected=[])], [dict(before, runs=[good, good])]):
            self.cli("evaluate", stdin=labels, code=2)
