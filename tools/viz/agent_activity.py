# Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Christian Reitwiessner
"""Collect and summarize public GitHub work records that identify workers."""

from __future__ import annotations

from collections import defaultdict
import datetime as dt
import itertools
import json
import re
from statistics import median
import urllib.parse
import urllib.request

import github_prs

WINDOWS = (7, 30)
ID = r"[a-z0-9][a-z0-9_-]{3,79}"
WORKER_FIELD = re.compile(rf"^Worker ID:[ \t]*`?({ID})`?[ \t]*$", re.I | re.M)
CLAIM_BRANCH = r"(?:local branch )?`[^`/\s]+/[^`\s]+`"
CODEX_CLAIM_ID = rf"(?=codex-[a-z0-9]){ID}"
WORKER_CLAIMS = (
    re.compile(rf"^Worker `?({ID})`? (?:is taking|is preparing|claims|has claimed)\b", re.I),
    re.compile(rf"^(?:I[’']m|I am) (?:taking|implementing|preparing) [^\n]+? as worker `({ID})`", re.I),
    # This claim style identifies both the worker and the branch, in either order (issue #5801).
    re.compile(rf"^Claiming [^\n]+? as `({CODEX_CLAIM_ID})` on {CLAIM_BRANCH}", re.I),
    re.compile(rf"^Claiming [^\n]+? on {CLAIM_BRANCH} as `({CODEX_CLAIM_ID})`(?=[.,]|[ \t]*(?:\n|$))", re.I),
)
WORKER_SIGNATURE = re.compile(
    rf"^— Codex worker `?({ID})`?(?:,|[ \t]*$)", re.I | re.M,
)


# Preserve the entire worker ID: several distinct workers share the same fleet suffix.
AUTHORING_WORKER = re.compile(
    rf"^[*_-]*[ \t]*(?:\*\*)?(?:Authoring worker|Worker):(?:\*\*)?[ \t]*`({ID})`"
    rf"|^[*_]*(?:Implemented by (?:agent|AI) worker) `({ID})`"
    rf"|^[*_]*(?:Authored with AI assistance|"
    rf"(?:Implemented(?: and locally validated)? (?:by|with)|Drafted, proved, and locally validated by)"
    rf" an? [^\n()]*coding agent) \(`(worker-{ID})`(?=[ \t)]|$)"
    rf"|^Addressed [^\n]*?\((?:posted )?by `(worker-{ID})`\):",
    re.I | re.M,
)


def worker_id(body: str) -> str | None:
    """Read a public worker ID from a field, self-claim, signature, or author credit."""
    body = re.sub(r"(?s)<!--.*?(?:-->|\Z)", "", body.replace("\r\n", "\n"))
    body = re.sub(
        r"(?ms)^[ \t]*(?P<fence>(?P<mark>[`~])(?P=mark){2,})[^\n]*\n"
        r".*?(?:^[ \t]*(?P=fence)(?P=mark)*[ \t]*$|\Z)", "", body,
    )
    fields = WORKER_FIELD.findall(body)
    if fields:
        ids = {value.lower() for value in fields}
        return next(iter(ids)) if len(ids) == 1 else None
    ids = {value.lower() for value in WORKER_SIGNATURE.findall(body)}
    ids.update(value.lower() for match in AUTHORING_WORKER.findall(body) for value in match if value)
    for pattern in WORKER_CLAIMS:
        claim = pattern.match(body.lstrip("\n"))
        if claim:
            ids.add(claim[1].lower())
    return next(iter(ids)) if len(ids) == 1 else None


def _records(url, token):
    """Paginate GitHub REST collections, including cursor-based issue listings."""
    seen_urls: set[str] = set()
    while url:
        if url in seen_urls:
            raise RuntimeError("GitHub REST pagination repeated a next-page URL")
        seen_urls.add(url)
        if urllib.parse.urlsplit(url).netloc != "api.github.com" or not url.startswith("https://"):
            raise ValueError("Unexpected GitHub API pagination URL")
        request = urllib.request.Request(url, headers={
            "Authorization": f"Bearer {token}", "Accept": "application/vnd.github+json",
            "User-Agent": "cslib-frontier-viz",
        })

        def read():
            with urllib.request.urlopen(request, timeout=60) as response:
                return json.load(response), response.headers.get("Link", "")

        rows, links = github_prs.retry(read)
        yield from rows
        match = re.search(r'<([^>]+)>; rel="next"', links)
        url = match[1] if match else None


def _comments(url, since, token):
    """Advance the updated-time cursor before hitting GitHub's 30,000-record offset limit."""
    batch_size = 24_000
    while True:
        query = urllib.parse.urlencode({"since": since.isoformat(), "per_page": 100,
                                       "sort": "updated", "direction": "asc"})
        rows = itertools.islice(_records(f"{url}/comments?{query}", token), batch_size)
        count = 0
        for count, row in enumerate(rows, 1):
            yield row
        if count < batch_size:
            return
        # Keep one second of overlap to retain every record sharing the boundary timestamp.
        # The collector layers deduplication by public URL on top of this pagination.
        cursor = github_prs.parse_iso(row["updated_at"]) - dt.timedelta(seconds=1)
        if cursor <= since:
            raise RuntimeError("GitHub comment pagination could not advance its updated-time cursor")
        since = cursor


def _reviews(repo, numbers, token, review_log=None):
    """Fetch submitted reviews in batches, paging back through the collection when necessary."""
    owner, name = repo.split("/")
    pending = [(number, None) for number in numbers]
    seen_cursors: dict[int, set[str]] = defaultdict(set)
    while pending:
        batch, pending = pending[:50], pending[50:]
        fields = []
        for i, (number, before) in enumerate(batch):
            cursor = f", before: {json.dumps(before)}" if before else ""
            fields.append(f"""
              p{i}: pullRequest(number: {number}) {{
                isDraft headRefOid state
                reviews(last: 20{cursor}) {{
                  pageInfo {{ hasPreviousPage startCursor }}
                  nodes {{ author {{ login }} body submittedAt url state commit {{ oid }} }}
                }}
              }}
            """)
        query = ("query($owner: String!, $name: String!) { repository(owner: $owner, name: $name) {"
                 + "".join(fields) + "}}")
        page = github_prs.graphql(query, {"owner": owner, "name": name}, token)["repository"]
        for i, (number, before) in enumerate(batch):
            pr_node = page.get(f"p{i}")
            if not pr_node:
                continue
            reviews = pr_node.get("reviews")
            if not reviews:
                continue
            rows = [r for r in reviews.get("nodes") or [] if r and r.get("submittedAt")]
            if review_log is not None:
                snapshot = review_log.setdefault(number, {
                    "isDraft": pr_node["isDraft"], "headRefOid": pr_node["headRefOid"],
                    "state": pr_node["state"], "events": [],
                })
                for row in rows:
                    if row["state"] in ("APPROVED", "CHANGES_REQUESTED"):
                        snapshot["events"].append((
                            int(github_prs.parse_iso(row["submittedAt"]).timestamp()), row["state"],
                            (row.get("commit") or {}).get("oid") or "",
                            (row.get("author") or {}).get("login") or row["url"],
                        ))
            yield from rows
            info = reviews.get("pageInfo") or {}
            if info.get("hasPreviousPage"):
                cursor = info.get("startCursor")
                if (
                    not isinstance(cursor, str)
                    or not cursor
                    or cursor == before
                    or cursor in seen_cursors[number]
                ):
                    raise RuntimeError(
                        f"GitHub review pagination for PR #{number} returned a missing or repeated startCursor"
                    )
                seen_cursors[number].add(cursor)
                pending.append((number, cursor))


def review_summary(prs, review_log, now):
    """Describe observed GitHub decisions without inferring who is blocking a PR."""
    end = int(now.timestamp())
    first, after_approval, open_rows = [], [], []
    merged = repeats = missing = 0
    observed = requested = revised = 0
    for pr in prs:
        number = pr["number"]
        created = int(github_prs.parse_iso(pr["createdAt"]).timestamp())
        merge = pr.get("mergedAt")
        finish = int(github_prs.parse_iso(merge).timestamp()) if merge else end
        if merge and end - 7 * 86400 < finish <= end:
            merged += 1
        elif pr["state"] != "OPEN":
            continue
        snapshot = review_log.get(number)
        if not snapshot or snapshot["state"] != pr["state"]:
            missing += int(pr["state"] == "OPEN")
            continue
        # The API pages backwards. Restrict each history to its observation interval.
        events = sorted((t, state, oid, user) for t, state, oid, user in snapshot["events"]
                        if created <= t <= finish)
        approvals = [t for t, state, _, _ in events if state == "APPROVED"]
        if merge:
            observed += 1
            # A different reviewed commit is evidence of follow-up. It cannot say whether
            # the request was justified or the change addressed the finding.
            request = next((e for e in events if e[1] == "CHANGES_REQUESTED"), None)
            if request:
                requested += 1
                revised += any(t > request[0] and state == "APPROVED" and oid and
                               request[2] and oid != request[2] for t, state, oid, _ in events)
            if events:
                first.append(events[0][0] - created)
            if approvals:
                after_approval.append(finish - approvals[-1])
                repeats += any(t > approvals[0] and state == "CHANGES_REQUESTED"
                               for t, state, _, _ in events)
            continue
        if snapshot["isDraft"]:
            continue
        # An approval from the same reviewer replaces their earlier request.
        latest = {user: (state, oid) for _, state, oid, user in events}
        head = snapshot["headRefOid"]
        if not events:
            stage = "first"
        elif not head or any(not oid for _, oid in latest.values()):
            stage = "unknown"
        elif ("CHANGES_REQUESTED", head) in latest.values():
            stage = "changes"
        elif ("APPROVED", head) not in latest.values():
            stage = "updated"
        elif any(state == "CHANGES_REQUESTED" for state, _ in latest.values()):
            stage = "mixed"
        else:
            stage = "approved"
        open_rows.append([number, stage, events[-1][0] if events else None])

    def sample(values):
        return {"n": len(values), "median": median(values) if values else None}

    return {"as_of": end, "merged": merged, "first": sample(first),
            "approval": sample(after_approval), "repeats": repeats,
            "open": open_rows, "missing": missing,
            "followup": {"observed": observed, "requested": requested, "revised": revised}}


def fetch(repo: str, token: str, prs: list[dict], now: dt.datetime,
          review_log: dict | None = None) -> list[dict]:
    """Read only the range used by the dashboard. Keep no raw message text in the report."""
    if not re.fullmatch(r"[\w.-]+/[\w.-]+", repo):
        raise ValueError("Expected a GitHub repository as owner/name")
    since = now - dt.timedelta(days=max(WINDOWS))
    url = f"https://api.github.com/repos/{repo}/issues"
    query = urllib.parse.urlencode({"since": since.isoformat(), "per_page": 100})
    numbers = [int(p["number"]) for p in prs
               if (review_log is not None and p.get("state") == "OPEN")
               or (github_prs.parse_iso(p.get("updatedAt") or p["createdAt"]) >= since
                   and p.get("reviews", {}).get("totalCount", 0))]
    records = itertools.chain(
        ((row, "created_at", "html_url", "user")
         for row in _records(f"{url}?state=all&{query}", token)),
        ((row, "created_at", "html_url", "user")
         for row in _comments(url, since, token)),
        ((row, "submittedAt", "url", "author")
         for row in _reviews(repo, numbers, token, review_log)),
    )
    public_urls = re.compile(rf"https://github\.com/{re.escape(repo)}/(?:issues|pull)/[0-9]+"
                             r"(?:#(?:issuecomment|pullrequestreview)-[0-9]+)?", re.I)
    events = {}
    for row, date_key, url_key, user_key in records:
        when = github_prs.parse_iso(row[date_key])
        if not since <= when <= now:
            continue
        identifier = worker_id(row.get("body") or "")
        if identifier is None:
            continue
        link = row[url_key]
        if not public_urls.fullmatch(link):
            raise ValueError("Unexpected public work record URL")
        login = (row.get(user_key) or {}).get("login")
        events[link] = {"time": int(when.timestamp()), "account": login.lower() if login else None,
                        "worker_id": identifier, "url": link}
    return list(events.values())


def _counts(events):
    return {"workers": len({event["worker_id"] for event in events}), "events": len(events)}


def summarize(events: list[dict], now: dt.datetime) -> dict:
    """Count distinct public worker IDs and link them to their public records."""
    end = int(now.timestamp())
    day = 86400
    ordered = sorted(events, key=lambda event: (event["time"], event["url"]), reverse=True)
    windows = {}
    midnight = now.replace(hour=0, minute=0, second=0, microsecond=0)
    for days in WINDOWS:
        recent = [event for event in ordered if end - day * days < event["time"] <= end]
        by_account = defaultdict(list)
        for event in recent:
            by_account[event["account"]].append(event)
        accounts = []
        for login, activity in by_account.items():
            latest = {}
            for event in activity:
                latest.setdefault(event["worker_id"], event["url"])
            accounts.append({"login": login, **_counts(activity),
                             "workers_by_id": [{"id": key, "url": latest[key]}
                                               for key in sorted(latest)]})
        accounts.sort(key=lambda row: (-row["workers"], -row["events"], row["login"] or ""))
        daily = []
        for offset in reversed(range(days + 1)):
            date = midnight - dt.timedelta(days=offset)
            start = int(date.timestamp())
            if start + day <= end - day * days:
                continue
            daily.append({"date": date.date().isoformat(), **_counts([
                event for event in recent if start <= event["time"] < start + day
            ])})
        windows[str(days)] = {**_counts(recent), "accounts": accounts, "daily": daily}
    return {"metric": "worker_ids", "as_of": end, "windows": windows}
