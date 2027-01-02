# Participant interviews

If you work with mathematics in any field, we'd like to hear how you think about it. Maybe you
switch between two ways of describing the same object and each makes something different obvious.
What would you love to be able to express naturally in Frontier? Bring an example from your own
work or a small example you are comfortable sharing. No Lean setup or code review is needed:
you bring your mathematical point of view, and Frontier takes responsibility for the correctness
of anything it formalizes.

## Interview guide

Answer in your own words, use the questions with a person, or give them to an AI you choose.
Pick the questions that help and follow the example, not the script. If you use an AI, ask it to
follow up on your example, flag anything it doesn't understand instead of filling in gaps, and
draft a short account for you to correct. You don't need to give any tool material you want to
keep private.

1. What would you love to be able to express naturally? Which definitions or notation would you
   reach for?
2. Walk through a small example. What distinction or edge case must your formulation preserve?
3. When do you change how you think about the same object? What becomes obvious in the other
   formulation, and what becomes harder to see?
4. What would you like to be able to state, prove, or reuse next? Is there a source or a second
   example we should try?

## Share an account or arrange a conversation

Write a short account of your preferred definitions, examples, distinctions, and what you hope to
do with them. If someone else drafts it, correct it and approve the exact text before anyone
publishes it. Decide which parts can be shared and indexed, how to credit you (by name, under a
pseudonym, or with no public credit), and separately whether you want Frontier to explore
connections or send you results. You can say no to any of these.

- **Submit a public account.** Find an existing [topic issue][topics] and add only your approved,
  shareable account as a comment. If there is no issue for the topic, [open one][new-topic] titled
  `Participant perspectives: <topic>` and put the account in its body. GitHub issues are public
  and show the posting account. If that would disclose more than you want, don't post it yourself.
- **Arrange a conversation or agree on another way to share.** In an existing topic issue or a
  [new one][new-topic], post just a non-sensitive request, for example “Could we arrange a
  conversation about SQL join semantics?” Don't include contact details or interview material.
  Wait for a maintainer to respond and agree with you on a suitable way to talk or send the
  account before sharing anything private. There is no designated private inbox here. If no
  suitable route is agreed, don't send the material.

Never post raw transcripts, recordings, or AI chat exports to an issue or the repository. Keep
them with you by default; an approved summary is enough. A maintainer sharing on your behalf
posts only what you approved, with the credit and sharing choices you agreed to.

## Prepare outreach, index accounts, and report back

Before directly inviting researchers in an area, audit the definitions and theorems that the
conversation will rely on. Record the library revision, source versions and exact passages, and
compare the models, hypotheses, and conclusions. Try a representative example and a boundary
case to check what the definitions actually do. Fix substantive mismatches before reaching out;
record what remains unchecked and bring one verified worked example to the conversation. This
prepares direct outreach; people responding to the open invitation don't need to do an audit.

Use the [topic issues][topics] as the public index. Keep links to each approved account in the
topic issue's opening post, using only its approved title, credit, and shareable text or excerpt.
Cross-link related topics when useful. Keep differing accounts side by side, including a view
held by only one participant. Don't use votes to choose which accounts remain in the index.

When a participant opts in to exploring connections, try their formulation on their motivating
example and on examples from the other accounts. Look for a translation, a special case, or a
counterexample. Say which assumptions make the bridge work, what it preserves or forgets, and,
if there are two translations to the same formulation, whether they agree. Share common
definitions and proofs where possible; keep distinct formulations when examples show that they
serve different purposes.

If the participant opted in to hear back, send the result in the agreed way: a reply on the
public account if they chose that, or through an arranged contact route. Show what became easier
to state, prove, or reuse, what changed in Frontier, and what did not work or is still unproved.
Invite corrections. Publish only material separately approved for sharing.

## Worked example: SQL rows and streaming frequencies

These are two **fictional perspectives**, not accounts from actual interviews. Both use the same
example: tables `L` and `R` have integer key columns `k` that allow `NULL`. In row order their
keys are `1, NULL, NULL, 2` and `NULL, 1, 1`. Count the rows of `L JOIN R ON L.k = R.k`.

**SQL perspective.** “I start with row pairs. I want to explain which rows get through the
condition, including when a key is missing.” The one left row with key `1` matches both right
rows with key `1`. The key `2` has no partner. Any comparison involving `NULL`, even
`NULL = NULL`, is unknown rather than true, so the join keeps none of those pairs. The answer is
two rows. This view explains which rows survive and why.

**Streaming perspective.** “I want to count the matches without listing the pairs. For each
key, multiply its two frequencies and add the products.” Drop `NULL` first to match what the
SQL condition does. The left stream is `1, 2` and the right stream is `1, 1`, giving
`1 · 2 + 1 · 0 = 2`. This view explains how duplicates contribute through their frequencies
without keeping track of individual matched rows.

**The checked bridge.**
[`Cslib.SQL.Query.eval_join_table_eqCols_length_eq_joinSize_filterMap`](../../CslibFrontier/Languages/SQL/JoinSize.lean#L137)
proves that in Frontier's SQL model, on a database conforming to its schema and with both key
columns declared to have the same type, the inner equijoin succeeds. Its output length is
`Cslib.Streaming.joinSize` of the non-null key lists. The
[`DNull` example](../../CslibFrontierTests/Languages/SQL/JoinSize.lean#L114) checks the two-row
result both by evaluation and by applying the theorem.

**Where it stops.** Treating `NULL` as an ordinary key adds `2 · 1 = 2` matches to the frequency
calculation, giving `4`, not `2`. The same test file checks this discrepancy.
The [structural-count theorem](../../CslibFrontier/Languages/SQL/JoinSize.lean#L108) agrees with
SQL `=` when at least one input has no `NULL` keys in the selected column, so there is no
`NULL` pair to overcount. The bridge preserves the count, not the output rows, their order, or
non-key values. It doesn't establish a count for other join predicates or a guarantee about
the accuracy or memory use of a streaming sketch.

[topics]: https://github.com/cslib-community/cslib-frontier/issues?q=is%3Aissue+%22Participant+perspectives%22+in%3Atitle
[new-topic]: https://github.com/cslib-community/cslib-frontier/issues/new?title=Participant+perspectives%3A+
