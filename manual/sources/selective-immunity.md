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
