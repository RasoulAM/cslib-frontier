# Investigate a contributor's path

## Start with the people who could have been affected

For a question about first contributions, use [PR history](https://www.cslib.io/cslib-frontier/viz/prs.json)
and the [Observatory](https://www.cslib.io/cslib-frontier/viz/prs.html). Check the snapshot time
and [how the data were collected](../../../../tools/viz/README.md). A view of merged PRs misses
people still waiting and work closed without merging.

Order the available history by opening time and PR number **before** filtering the study window.
Use only earlier work to describe experience at opening. Note incomplete history, bots and
missing identities. Count accounts separately from PRs. People who submit a later PR are already
a selected group. Return rates need equal follow-up time and say little about personal satisfaction.

Pick the clock that answers the question. A wait for review can start when a draft first becomes
ready. A person's experience may include time before that. For a comparison at a common age, allow
the same time to elapse for everyone, reconstruct the state at that point and report open,
closed and merged outcomes separately. Show how later draft intervals or missing events affect it.

## Read the case

From a trusted current checkout with Python 3 and GitHub CLI authenticated to github.com, set
`number` to a PR number and run the following from the repository root.

```bash
python3 -B .agents/skills/frontier-investigate/scripts/pr_trace.py "$number"
./frontier status "$number" --thread
```

The first command reads a single public PR and its paginated timeline. It prints JSON with
timestamps, draft and queue transitions, links to posts, and observed verdicts. It omits
account names and post text. For merge time use the `merged` event. A commit timestamp can
precede integration and `updatedAt` can include later activity. The second command needs
the pinned Lean and shows the discussion. Add `--json` for raw Markdown link destinations in
`body`. Check inline threads separately on GitHub. If a lookup fails or the PR moves, refresh
before using it. The public timeline can lose deleted posts and show later edits or dismissals.

- Inspect the substance of the first useful answer. A claim, bot notice or repeated hold can
  generate activity without telling the contributor what to do. Also look for help delivered
  without a formal decision.
- Check both submitted reviews and structured verdicts in comments. Treat them as observations.
  The reader uses the current record parser without testing permissions, independence, holds or
  whether a verdict still covers the latest head. Consult [review policy](../../../../policy/review.md)
  for the distinction. For repeat requests, compare the affected revisions and ask which concerns
  could reasonably have been raised together.
- Separate a review approval from permission to run a fork workflow, a passing build, entry to
  the queue and final integration. Check dependencies and competing edits. A request followed by a
  new decision spans both revision and review time. A local commit date cannot establish when
  GitHub received the change.

## Test a suspected CI delay

Follow a check link from the PR. To find runs for a historical revision, set `sha` to the full
reviewed commit. Match the repository, PR branch and event too. Stacked PRs can share commits.

```bash
gh api --paginate "repos/cslib-community/cslib-frontier/actions/runs?event=pull_request&head_sha=$sha&per_page=100" \
  --jq '.workflow_runs[] | [.id,.name,.head_branch,.html_url]'
```

For a numeric Actions run ID in `run`, compare the latest and first attempts.

```bash
base="repos/cslib-community/cslib-frontier/actions/runs/$run"
gh api "$base" --jq '[.event,.head_sha,.run_attempt,.run_started_at,.conclusion]'
gh api "$base/attempts/1" --jq '[.head_sha,.created_at,.conclusion]'
gh api --paginate "$base/attempts/1/jobs?per_page=100" --jq '.jobs[] | [.name,.started_at,.completed_at,.conclusion]'
```

Run records can change. Compare them with contemporaneous comments. Inspect relevant later
attempts by number. An initial `action_required` with no jobs warrants checking the thread and
[workflow approval process](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/approve-runs-from-forks).
It cannot establish who was available to act. Separate time before a run, runner wait and actual
execution. Verify the current PR head before describing a historical run as an outstanding problem.

A useful conclusion might be that the contributor had already done everything needed, but no one
had taken responsibility for the next step. Check that interpretation against an ordinary case
and a case where waiting was appropriate. Keep the case notes private.
