<a id="hemaspaandratorenvliet2005onebit"></a>
## hemaspaandratorenvliet2005onebit

Lane A. Hemaspaandra and Leen Torenvliet, *P-Selectivity, Immunity, and the Power of One Bit*, [arXiv:cs/0504096v1](https://arxiv.org/abs/cs/0504096v1), 25 April 2005 (bibliography key `HemaspaandraTorenvliet2005OneBit`).
Locators use the [v1 PDF](https://arxiv.org/pdf/cs/0504096v1), whose printed and PDF page numbers agree (SHA-256 `fe6b5678371832ff4b514c50077036f66b0aea55f7b9325fc44edae6862f0fb1`).
Section 2, pp. 4–5, defines P-selectivity, immunity and exact-length nonuniform advice.
Theorem 3.2 in §3, pp. 5–6, says that every infinite P-selective language has an infinite subset in `Π₂ᴾ/1`.
[OneBit.lean](../../CslibFrontier/Computability/Complexity/Classes/Selective/OneBit.lean) gives this statement for binary words with the identity encoding, using a uniform `PiP 2` pair language and one advice bit at each original input length.
The paper symmetrizes the selector before forming the tournament; the Lean proof uses the existing Boolean selector and its total covering relation, with a comparison counted as a win if the selector picks that word in either input order.
The advice is true exactly at occupied lengths, and the pair language checks for a two-step winner using universally and existentially quantified words of the original input length.
