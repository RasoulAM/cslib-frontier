<a id="arnaultpickettvinatier2012"></a>
## arnaultpickettvinatier2012

François Arnault, Erik Jarl Pickett, and Stéphane Vinatier.
"Construction of self-dual normal bases and their complexity."
*Finite Fields and Their Applications*, 18(2):458-472, 2012 (bibliography key `ArnaultPickettVinatier2012`, https://doi.org/10.1016/j.ffa.2011.10.002, arXiv:1007.4899v2, https://arxiv.org/pdf/1007.4899v2.pdf).
Checked directly against `arXiv:1007.4899v2` (6 May 2011, 22 pages, printed page equals PDF page, SHA-256 `d9cbe7f12327eb21ac2ec93a2cd080481787033f92892ad58dcfe5bdcd5ae003`): the Introduction defines normal bases (p. 1) and self-dual normal bases `Tr(α^(q^i) α^(q^j)) = δ_{i,j}` (p. 2) and states Theorem 1 (Lempel-Weinberger, p. 3: `𝔽_{q^n}/𝔽_q` admits a self-dual normal basis if and only if `n` is odd or both `n = 2 mod 4` and `q` is even).
Section 1.2 (Lemma 1.1 p. 6, Proposition 1.2 p. 7, Lemmas 1.6-1.8 pp. 9-10, via Theorem 2 p. 4) proves sufficiency constructively and Section 1.3 (pp. 10-11) proves necessity.
`CslibFrontier/Foundations/FieldTheory/Finite/SelfDualNormalBasis.lean` formalizes the `q = 2` binary specialization (`Cslib.exists_isSelfDualNormalElem_iff`, `(∃ β : F, IsSelfDualNormalElem F β) ↔ ¬ 4 ∣ Module.finrank (ZMod 2) F`), registered in `CslibFrontierResults/Entries/SelfDualNormalBasis.lean` against `ArnaultPickettVinatier2012` Theorem 1 (`review := .externalAgentReviewed`).

<a id="lempelweinberger1988"></a>
## lempelweinberger1988

Abraham Lempel and Marcelo J. Weinberger.
"Self-Complementary Normal Bases in Finite Fields."
*SIAM Journal on Discrete Mathematics*, 1(2):193-198, 1988 (bibliography key `LempelWeinberger1988`, https://doi.org/10.1137/0401021).
Original paper establishing the self-complementary (self-dual) normal basis characterization; bibliographic metadata and the SIAM abstract were verified directly on `epubs.siam.org` (which states that `GF(q^n)` over `GF(q)` admits a self-complementary normal basis if and only if `n` is odd, or `n = 2 mod 4` and `q` is even), while the full SIAM PDF is paywalled so internal printed theorem and section numbers are not claimed.
In `CslibFrontierResults/Entries/SelfDualNormalBasis.lean`, `LempelWeinberger1988` is credited in `scope` and `reviewNote` as the original paper while the verified open-access source locator points to `ArnaultPickettVinatier2012` (Theorem 1, `arXiv:1007.4899v2`).
