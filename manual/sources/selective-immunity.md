<a id="hemaspaandratorenvliet1994optimaladvice"></a>
## hemaspaandratorenvliet1994optimaladvice

Lane A. Hemaspaandra and Leen Torenvliet, [*Optimal Advice*](https://hdl.handle.net/1802/622), University of Rochester Computer Science Department technical report 527, July 1994 (bibliography key `HemaspaandraTorenvliet1994OptimalAdvice`).
Locators use the printed pages of the [repository PostScript](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemId=473&itemFileId=575), SHA-256 `214b577f50ca792af83604327c40f763203cb829f1b7cc3cf3cf71ad0cfd133e`.
Definition 2.1 in §2, p. 3, makes the advice length exactly `f(n)` for all inputs of length `n`, paired with the input first.
Corollary 3.2 in §3, p. 4, states that P-selective binary languages lie in `NP/(n+1) ∩ coNP/(n+1)`.
[LinearAdvice.lean](../../CslibFrontier/Computability/Complexity/Classes/Selective/LinearAdvice.lean) gives both inclusions with identity-encoded binary words and advice-first framing in `WithAdvice`, using separate advice families for `NP` and `coNP`.
The NP verifier checks a flag and two comparisons from the input through an `n`-bit witness toward a length-`n` member, with the opposite edge convention to the report's paths of at most `n` edges.
The report's lower bounds (Theorem 3.4 and Corollary 3.5) are not formalized here.
The [1996 journal version](https://doi.org/10.1016/0304-3975(95)00076-3) was not inspected.

<a id="hemaspaandratorenvliet2005onebit"></a>
## hemaspaandratorenvliet2005onebit

Lane A. Hemaspaandra and Leen Torenvliet, *P-Selectivity, Immunity, and the Power of One Bit*, [arXiv:cs/0504096v1](https://arxiv.org/abs/cs/0504096v1), 25 April 2005 (bibliography key `HemaspaandraTorenvliet2005OneBit`).
Locators use the [v1 PDF](https://arxiv.org/pdf/cs/0504096v1), whose printed and PDF page numbers agree (SHA-256 `fe6b5678371832ff4b514c50077036f66b0aea55f7b9325fc44edae6862f0fb1`).
Section 2, pp. 4–5, defines P-selectivity, immunity and exact-length nonuniform advice.
Theorem 3.2 in §3, pp. 5–6, says that every infinite P-selective language has an infinite subset in `Π₂ᴾ/1`.
[OneBit.lean](../../CslibFrontier/Computability/Complexity/Classes/Selective/OneBit.lean) gives this statement for binary words with the identity encoding, using a uniform `PiP 2` pair language and one advice bit at each original input length.
The paper symmetrizes the selector before forming the tournament; the Lean proof uses the existing Boolean selector and its total covering relation, with a comparison counted as a win if the selector picks that word in either input order.
The advice is true exactly at occupied lengths, and the pair language checks for a two-step winner using universally and existentially quantified words of the original input length.

Theorem 3.1 in §3, pp. 6–8, gives an infinite associatively P-selective language in `P/1` with no infinite `DTIME(f)` subset for each recursive time bound `f`.
The EXP consequence on printed p. 9 passes to the tail of a putative infinite EXP subset, since `2 ^ (2 ^ n)` eventually dominates each individual EXP decider's time bound.
[`exists_associatively_PSelective_mem_PWithAdvice_one_isImmune_EXP`](../../CslibFrontier/Computability/Complexity/Classes/Selective/EXPImmune.lean) gives an infinite associatively P-selective language in exact `P/1` with no infinite EXP subset, for deterministic binary multitape machines on words with the identity encoding.
The [result entry](../../CslibFrontierResults/Entries/SelectiveOneBit.lean) covers only this EXP consequence, not the general recursive-bound theorem or any equivalence between machine models.
The proof uses fixed gaps `m ↦ 2 ^ (2 ^ m)` rather than gaps chosen for a recursive bound, places each decider at an index beyond its domination cutoff, and drops a slice when the least eligible requirement acts, rather than discharging all ready requirements simultaneously as on p. 8.
For distinct marked lengths, the shorter word wins exactly when its slice is kept; replay up to that shorter slice fits in a polynomial in the longer marked length since the next marked length is the clock at the shorter one.
For all other comparisons no slice needs replay: marked lengths beat unmarked lengths, and two unmarked words are compared by length, preferring the longer.
At equal lengths the selector uses the ordinary lexicographic minimum even for two unmarked words, where the source's selector instead takes the maximum (p. 7).
The comparison takes the minimum in a single order: kept lengths rank ahead of discarded marked lengths, which rank ahead of unmarked lengths, with kept lengths ordered increasingly and the other lengths decreasingly.
With longer input length `N`, the marked-length lookup iterates the clock capped at `N + 1`; the two nested powers use `Ladner.capPow`, with exponents also truncated past the logarithm of the cap to avoid oversized intermediates.
During an exact replay, even the last replayed slice has length `m` with `2 ^ (2 ^ m) ≤ N`, so both the simulation clock and the word-index search bound `2 ^ (m + 1)` fit under the cap `N`.
The replay scans `Ladner.word` up to the capped word-index bound and filters by length; `Ladner.word_index` and `Ladner.index_add_two_le` identify exactly the accepting words that the slice enumeration could find.
Its comparison with the uncapped scheduler uses `PriorityDiagonal.act_congr`, since all readiness tests up to the shorter marked slice then have sufficient budget.
The native certificates use `unary_log_two`, `Ladner.computableInPolyTime_capPow`, `iterateWith`, and `findWithInput` for bounded length lookup, and `bits_lex_le` for equal-length comparison.
For every unary budget `N` and stage `k`, not only for an exact replay, the clock and candidate count are at most `N`; a candidate word has length at most `N` and the framed list of candidate indices has size at most `N * (2 * N + 1)`.
`PriorityDiagonal.computableInPolyTime_actWithInput` carries `N` through `courseOfValuesWithInput`: the count is `k`, and each entry is bounded by its stage index, so a table prefix of length `j ≤ k` has encoded size at most `j * (2 * k + 1)`, even if `k > N`.
