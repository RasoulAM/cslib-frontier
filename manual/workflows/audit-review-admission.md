# Audit a review decision under concurrent updates

This research log accompanies [the development protocol project](https://github.com/cslib-community/cslib-frontier/issues/24787).
It describes a model and a proposed guard. The [review policy](../../policy/review.md) still governs contributions.
Implementation references below use [the December 30 snapshot](https://github.com/cslib-community/cslib-frontier/tree/74bbbffee9a7e714640a1d5ef5ad0f82dd3de82b).
When revising this audit, record the new pin, compare each reader and mutation separately, and rerun the witnesses.

## Reproduce the first result

From a [configured checkout](getting-started.md), run

```bash
scripts/build.sh CslibFrontier.Computability.Distributed.ReviewAdmission --wfail --iofail
```

This checks both the [generic protocol](../../CslibFrontier/Computability/Distributed/OptimisticAdmission.lean)
and the [review instance and executable witnesses](../../CslibFrontier/Computability/Distributed/ReviewAdmission.lean).
If the build fails, check the toolchain and imports before interpreting any failed example as a protocol change.
Use only local synthetic events. No queue command or credentials are needed.

## Reconstruct the decision

Take one contribution, any worker type, immutable revision identities and a mutable head.
Publication prepends to a log. The log order need not match submission time.
An observation reads one coherent head and log, then caches a ticket only if the check passes.
A worker can lose its ticket, refresh it or attempt admission. An attempt consumes that slot.
At the attempt, compare its ticket to the current key in one atomic operation.
`Admits` is the success output in the pre-state. It says nothing about continued queue membership.

For head $r$ and log $L$, require a non-author approval at $r$ and, for **each** objection at $r$,
a strictly later non-author approval at $r$ by the objector or naming them in a justified override.
Only trusted, labelled, complete whole verdicts enter this fragment. A tie leaves the objection open.
A context ID represents an independent participant only under an external identity and conduct assumption.
The type permits arbitrary workers to attempt. It does not certify the queue operator's authority.

For a log-independent classifier $C(r,p)$ on individual posts, compare the key

$$
K(r,L) = (r,\ \#\{i < |L| \mid C(r,L_i)\}).
$$

Count occurrences, including duplicates. The head-only variant counts nothing.
The proposed variant counts just objections on $r$. There is no wraparound or deletion.
The counter can be derived by scanning the model log. A service would need a consistent value
at both observation and use, including a way to serialize publication against admission.

## What Lean checks

* **Necessary and sufficient condition.** `safe_iff` quantifies over every initial head and log,
  empty slots, every finite interleaving and a chosen worker. Success implies current eligibility
  exactly when every uncounted publication preserves an earlier positive check. Each saved count
  stays below or equal to the current count for its own revision, even across a head change and return.
  Equality preserves the check. Conversely a missed invalidation gives an observation followed by
  one publication and an unsafe attempt.
* **Least classifier in this class.** `preserves` and `evidence_of_admits` retain the approval
  and a witness for every request. With a non-author available, `must_count_objection` forces
  every current objection to count. Pair it with a same-time approval. No strictly later answer exists.
  This lower bound allows arbitrary starting logs and timestamp ties. It does not cover classifiers
  that inspect the whole log or re-evaluate the decision at use.
* **Progress.** `frequently_admits` needs one positive state and, from then on, no different
  head, no counted publication and no reset of the selected worker. Its observations and attempts
  must each recur arbitrarily late. No bound on delay, exclusive access or successful attempt is assumed.
  The first attempt after a late observation succeeds. Other workers and uncounted posts may continue.
  Recurrence models repeated demand at a gate. It gives no claim about repeated GitHub enqueueing.
* **Starvation.** The final infinite execution alternates observation, a new objection on a
  different revision and attempt. Eligibility never lapses. A global counter rejects every attempt,
  while the selective counter accepts every attempt. Without scheduling a worker can simply stop.
  Repeated resets, head changes or relevant objections can defeat progress even with frequent attempts.

## Compare to the implementation

Read [queue_pr.py](https://github.com/cslib-community/cslib-frontier/blob/74bbbffee9a7e714640a1d5ef5ad0f82dd3de82b/scripts/queue_pr.py)
in execution order. To project a history, keep the full OID, labelled context, submission time,
verdict and parsed override targets. Keep trust decisions and record completeness separately.
Reject ambiguous projections rather than inferring missing events from a green status.

| Boundary | Observed behavior at the pin | Correspondence gap |
| --- | --- | --- |
| Head and CI, lines 437–458 and 500–545 | Checks current head and latest required check from the configured app. Already queued is a separate return path. | The model covers a fresh attempt. It cannot infer continued eligibility from a previous success. |
| Discussion, lines 777–812 and 1811–1818 | Separate paginated comment and review reads, permission lookups and an optional discussion comparison. | A single coherent read is stronger. Edits, deletions, permission changes and mixed pages need separate events. |
| Verdicts, lines 977–1067 | Trusted first-line SHA prefixes, strict times and same labelled reviewer or explicit supersession. | Lean assumes resolved identities. Unlabelled requests need explicit supersession in Python. Labels alone cannot prove independence. |
| Scope, lines 1223–1270 and 1819–1826 | Follows whole, delta and restack chains. Missing records trigger this refusal for library changes. A delta predecessor may be a request. | The model admits only whole reviews. Policy also requires reviewer judgment, applicable second reviews and human scope authorization under [workflow policy](../../policy/workflow.md#closing-the-loop-post-mortems-and-front-door-hardening). |
| Last reads and use, lines 1827–1855 and 204–210 | Dependency and freeze reads precede a separate mutation with `expectedHeadOid`. | The [GitHub input](https://docs.github.com/en/graphql/reference/pulls#enqueuepullrequestinput) carries no discussion version. Atomic comparison of the pair is a design obligation. |
| Queue and landing | [Lean CI](../../.github/workflows/lean_action_ci.yml) cancels superseded PR runs and separately checks merge groups. [Cleanup](../../.github/workflows/merge-queue-cleanup.yml) targets obsolete runs. | [GitHub groups](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/configuring-pull-request-merges/managing-a-merge-queue) use synthetic revisions. The admission model stops before landing. The separate final review model below does not verify branch rules. |

**Shortest race from an empty log.** Approve, observe, publish a same-head request, attempt.
The head-only key still matches. Think of a trusted textual issue comment arriving after the final
review read. One more separate read leaves the same gap. This is a helper-level interleaving.
Whether GitHub accepts the mutation, ejects the entry or lands anything is unresolved.
A proposed repair would put relevant publications and decisions behind one serialized authority.
An external counter updated asynchronously by webhooks would itself be stale.

## Check the final review decision

The [landing model](../../CslibFrontier/Computability/Distributed/ReviewLanding.lean)
starts with a queued contribution. This is a proposed contract for cooperative participants.
The [helper at the new audit pin](https://github.com/cslib-community/cslib-frontier/blob/5a7920b758502b59477bc8e5da483972224889fe/scripts/queue_pr.py#L1811-L1855)
and the review policy were unchanged from the first audit. Run

```bash
scripts/build.sh CslibFrontier.Computability.Distributed.ReviewLanding --wfail --iofail
```

1. **Publish.** A substantive request opens one concern at a stable position in the
   contribution's append-only log. Only publication order matters for this position.
   Inclusion in this authoritative log is the model's publication event. A delayed worker may
   learn of it later. The correspondence between an actual submission and inclusion is open.
2. **Resolve.** Only the objector or a maintainer can explicitly close that occurrence.
   A push retains the history. The supplied `Policy.applies` says whether an existing closure
   applies to a candidate. The examples require the same revision. A different transport rule
   needs its own justification. A closure never grants independent approval.
3. **Land.** Workers observe and attempt the final review check. The first successful attempt
   ends this instance. Its pre-state is the audit snapshot. The final comparison checks both
   the revision and the number of requests across the contribution. Any intervening request
   requires a new observation, even if it is resolved before use.

`landing_evidence` preserves the earlier whole-review check on the verdict projection, including
the submission-time rules. In addition, for every earlier request it gives a later published
closure with the right position, role and scope. The executable example starts with an approved
head, receives a request after observation, declines the first attempt, records the objector's
approval and closure, refreshes the observation and lands on the second attempt.

`eventually_lands` needs a stable candidate, no more substantive requests, and a worker that
stops resetting and keeps observing and attempting. Ordinary review must qualify at some point
in that interval. Each remaining concern must eventually receive an applicable closure.
No common deadline or successful attempt is assumed. The proof combines the individual
response times for the finite outstanding set. If an objector leaves, a maintainer can act.
Nothing here promises that either will do so.

**Correspondence.** The helper reads verdicts before enqueue. Closure here is a separate
semantic fact. For example, [the response on #24763](https://github.com/cslib-community/cslib-frontier/pull/24763#pullrequestreview-6566479177)
names both the earlier request and its resolution. One post can supply evidence for both
a verdict and a closure. This is a manual interpretation, not a new posting requirement.
The proposed final comparison requires publication and landing to be serialized. A mapping
to the actual merge-group decision, complete delivery, actor attribution, CI, dependencies
and the other gates remains open.

## Check the evidence

* **Bounded search.** Enumerate all words of lengths zero through four, starting at head 7 with
  no posts or tickets. Use moves to 7 and 8, observe, attempt and reset for workers 1 and 2, and
  four posts. At 7 these are reviewer 1 approving at time 1, reviewer 2 objecting at 2 and reviewer
  1 overriding 2 at 3. At 8 reviewer 1 approves at 1. Author 0. Check each attempt against
  `eligible` in its pre-state. Of 22,621 words, only two violate safety with the head-only key
  (one per worker, length four). None violate it with the proposed key.
* **Offline differential check.** For lengths zero through four take the lexicographic product
  of six posts in this order. Approvals by 1 and 2, requests by 1 and 2, approval by 2 explicitly
  overriding 1, request by 1 on the other revision. Use all-zero and all-one 40-digit OIDs,
  author 0, increasing seconds from 00:00:01 UTC on December 30, 2026, trusted writers and all
  five whole-record fields filled. Compare `eligible` on the reversed list against no refusals from
  `review_record_check` and no missing record from `read_record`. Acceptance counts by length
  were 0, 3, 19, 109, 631. All 1,555 decisions agreed. This samples two pure checks, excluding
  free text, parser variation, identity, network reads, long-proof checks and other gates.
* **Historical evidence.** [A watcher crossed a hold](https://github.com/cslib-community/cslib-frontier/pull/5134#issuecomment-6851541304).
  [The investigation](https://github.com/cslib-community/cslib-frontier/issues/5136) left its invocation uncertain.
  On [#21874](https://github.com/cslib-community/cslib-frontier/pull/21874#pullrequestreview-6495852980)
  a reviewer [retracted approval](https://github.com/cslib-community/cslib-frontier/pull/21874#pullrequestreview-6496151644)
  on the same head before [approving a new head](https://github.com/cslib-community/cslib-frontier/pull/21874#pullrequestreview-6496227048).
  Those are delta records, outside the whole-review subcase. Neither history establishes an unsafe merge.

## Other protocol layers at the pin

These observations guide the next models. They are outside the proved admission result.

| Policy or convention | Software observation | Remaining reliance |
| --- | --- | --- |
| Review claim of at most 45 minutes with one renewal, separate from a hold | The helper caps individual claims and caps CI-wait holds at 25 minutes. | Participants must respect the renewal limit and the single two-hour ordinary non-maintainer hold. Expiration waives no gate. |
| Worker claims, release and takeover | `open_release` in [gh_records.py](../../scripts/gh_records.py) folds author releases and authorized takeovers. | The 24-hour wait, or six hours for same-account workers, applies to inactivity without a PR or when author action is due. Silence while awaiting review cannot release ownership. |
| Dequeue before pushing and at most three unlanded stack layers | The restack helper checks an expected old OID. Carry requires a verified replay including the approved lower base where applicable, plus CI. | The coordinator checks scope, dequeue and replay. A body dependency must be merged into the target base at the helper's read. |
| Draft after 48 unanswered hours, notice after seven quiet draft days, closure after fourteen subject to exceptions | The [daily workflow](../../.github/workflows/stale-hygiene.yml) applies a bounded selection. PR closure follows a comment and delay without a new head guard. | A push between selection and closure could be missed. Permissions and eventual successful execution are separate assumptions. |
| Pause new PRs above 500 ready PRs, 60 queued Lean jobs or 15 minutes of wait excluding jobs stuck over 24 hours, or 24 queue entries | The queue helper can pace large rebuilds. This is a different decision from opening a PR. | Workers honor the global pause and two-unlanded-PR cap. Finite capacity alone gives no fairness. |

## Next obligations in priority order

1. **Observation and authorization.** Refine the log to separate API responses, edits, mutable trust,
   abbreviated IDs and authenticated actors. Compare the queue reader, [maintenance records](../../scripts/gh_records.py)
   and [stale sweep](../../scripts/ci/stale_hygiene.py) separately. They differ on bots and native verdicts.
   Carry an audit trail through supersession, scope authorization, holds, freezes and queue removal.
2. **Revisions and landing.** Add a parent DAG, mutable bases, [verified restacks](../../scripts/check_restack.py),
   [dependencies](../../scripts/queue_depends.py), group membership and CI attempts keyed by revision,
   app and run. A changed body can add a dependency after sampling. Two mutually dependent open
   contributions cannot drain by fair retries alone. Prove ordering and draining for stable finite
   acyclic dependencies with per-ready service, eventually successful checks and no perpetual ejection.
3. **Ownership.** Distinguish review leases from author takeover. [Mechanical restacking](../../scripts/restack_mechanical.py)
   checks ancestry and the old OID. Takeover with unchanged OID need not fence an old worker.
   Compare an ownership generation with the OID, and model expiry, release, crashes and recovery.
   [#24763](https://github.com/cslib-community/cslib-frontier/pull/24763) records release, return,
   fresh whole approval, hold release and merge. Selection followed by stale closure by number
   also needs a freshness check across the intervening comment.
4. **Capacity.** Model finite reviewers and runners, admission throttling and queue positions.
   [Creation pressure](../../policy/workflow.md#global-backpressure) and optional hub pacing act at
   different points. Prove eventual review and pressure release under service and arrival constraints.
   Repeated invocations need not supply service, as [denied draft transitions](https://github.com/cslib-community/cslib-frontier/actions/runs/52691510106/job/163069141034) illustrate.
