<a id="rothvoss2017"></a>
## rothvoss2017

Thomas Rothvoss.
"The Matching Polytope has Exponential Extension Complexity."
*Journal of the ACM* 64(6), 1-19, 2017 (bibliography key `Rothvoss2017`). https://doi.org/10.1145/3127497 . Bibliographic metadata checked directly against the Crossref record on 2026-12-30 UTC; journal version of STOC 2014 (pp. 263-272).
Locators checked firsthand against arXiv:1311.2369v4 [cs.CC], 17 March 2017 (23 pp.), https://arxiv.org/abs/1311.2369 : Section 1.1 Theorem 1 (p. 3) and Corollary 2 (pp. 3-4), Section 2 Theorem 4 and footnote 2 on `dim P >= 1` (p. 4), odd-cut slack `S_{U, M} = |M ∩ δ(U)| - 1` (p. 6), Lemma 5 (Fiorini's hyperplane separation lower bound, pp. 6-7), Eq. (2) and Lemma 6 (p. 8), and Section 3 (Lemmas 7-15, pp. 8-19).
Cited in [HyperplaneSeparation.lean](../../CslibFrontier/Foundations/Analysis/Convex/ExtendedFormulation/HyperplaneSeparation.lean), which formalizes Section 2 Lemma 5 (pp. 6-7) via support-restricted greedy binary rounding (`exists_rectangle_supportedIn_ge_vecMulVec_of_unit_box`, `frobeniusInner_le_of_hasNonnegFactorization`, `frobeniusInner_le_of_forall_rectangle`, and `frobeniusInner_slackMatrix_le_of_hasExtendedFormulation`).
The Lemma 5 endpoint is registered as `fiorini-hyperplane-separation` in [ExtendedFormulationHyperplaneAndFacet.lean](../../CslibFrontierResults/Entries/ExtendedFormulationHyperplaneAndFacet.lean).
