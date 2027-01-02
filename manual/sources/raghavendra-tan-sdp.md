<a id="barakraghavendrasteurer2011"></a>
## barakraghavendrasteurer2011

Boaz Barak, Prasad Raghavendra, and David Steurer.
"Rounding Semidefinite Programming Hierarchies via Global Correlation."
*2011 IEEE 52nd Annual Symposium on Foundations of Computer Science (FOCS 2011)*, 472--481, 2011, https://doi.org/10.1109/FOCS.2011.95 ; arXiv:1104.4680v1 [cs.DS], https://arxiv.org/abs/1104.4680 . BibTeX key `BarakRaghavendraSteurer2011`.
Checked directly against the 32-page open arXiv preprint `arXiv:1104.4680v1` (SHA-256 `2df4add665399d497b21d60b4b36a4afef2f9f1fcb3369e3941cc0dd7ea912d6`, printed pp. 1--30): Section 3 Equation (3.1) on discrete variance and collision probability (p. 7), Sections 3.2--3.3 on local distributions, the Lasserre hierarchy, and positive semidefinite pairwise covariance matrices (p. 8), Section 5 Lemmas 5.1--5.2 relating pairwise statistical distance and conditional variance reduction to indicator covariances (p. 11), and Appendix C Lemmas C.1--C.2 on orthogonal projection variance decomposition and binary-range conditional variance (p. 30).
`CslibFrontier/Algorithms/Optimization/SDP/Cardinality/Lasserre.lean` formalizes the `r`-round Lasserre SDP hierarchy with consistent `PMF` local distributions, conditioning, and positive semidefinite pairwise covariance matrices (Section 3.3, p. 8).
`CslibFrontier/Probability/PMF/ConditionalVariance.lean` formalizes Appendix C Lemmas C.1--C.2 (p. 30) for general finite `PMF`s, handling zero-variance Boolean observables unconditionally via Lean's `0 / 0 = 0` convention where the corresponding covariance also vanishes.
`CslibFrontier/Algorithms/Optimization/SDP/Cardinality/InformationConditioning.lean` formalizes Section 5 Lemmas 5.1--5.2 (p. 11) atop `ConditionalVariance.lean`, unconditionally handling zero-variance indicators via Lean's `0 / 0 = 0` convention.

<a id="lasserre2001"></a>
## lasserre2001

Jean B. Lasserre.
"An Explicit Exact SDP Relaxation for Nonlinear 0-1 Programs."
*Integer Programming and Combinatorial Optimization (IPCO 2001)*, LNCS vol. 2081, Springer, 293--303, 2001, https://doi.org/10.1007/3-540-45535-3_23 . BibTeX key `Lasserre2001`.
Bibliographic citation only for the origin of the Lasserre SDP hierarchy referenced by [Barak, Raghavendra, and Steurer (2011)](#barakraghavendrasteurer2011) and [Raghavendra and Tan (2012)](#raghavendratan2012); the Springer proceedings PDF is paywalled and was not inspected locally.

<a id="raghavendratan2012"></a>
## raghavendratan2012

Prasad Raghavendra and Ning Tan.
"Approximating CSPs with Global Cardinality Constraints Using SDP Hierarchies."
*Proceedings of the Twenty-Third Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2012)*, 373--387, 2012, https://doi.org/10.1137/1.9781611973099.33 ; arXiv:1110.1064v1 [cs.DS], https://arxiv.org/abs/1110.1064 . BibTeX key `RaghavendraTan2012`.
Checked directly against the 32-page open arXiv preprint `arXiv:1110.1064v1` (SHA-256 `035741765ba3d079691bbc04b140f744ca7c149cb76519188aff93cc5895caa9`, printed pp. 1--30): Definitions 3.1--3.4 on global-cardinality CSPs and Max/Min Bisection (p. 7), Section 3 on the `k`-round Lasserre SDP hierarchy with global cardinality constraints and conditioning (pp. 8--9), Definition 4.1 on `α`-independence and Fact 4.3 / Appendix B Fact B.5 relating mutual information to pairwise independence (pp. 9, 29--30), Algorithm 4.4, Lemma 4.5, and Theorem 4.6 on seed-set conditioning to globally uncorrelated solutions (pp. 10--11), and Section 5 Proposition 5.1 and Lemma 5.2 on Boolean `{±1}` vector extraction and orthogonal correlation bounds (p. 11).
Two minor paper typos were noted during inspection: Appendix B Fact B.5 (p. 30) drops a factor of `1 / 2` when expanding `H²(P, Q)` (`2 / ln 2` instead of `1 / ln 2`), which our formalization avoids by deriving the exact `1 / (2 ln 2)` constant directly from Pinsker's inequality; and Section 4 Algorithm 4.4 prints `k = 1 / √α` while Theorem 4.6 uses `k = O(log q / α²)`, and Lemma 4.5 indexes `t = 1..k - 2` (`k - 2` terms rather than `k`), which our formalization fixes by telescoping over `t = 0..k - 1` with `ℓ ≥ 2` remaining rounds to obtain `log₂ |D| / k` and threshold `k ≥ ⌈2 log₂ |D| / α²⌉ + 1` (sharper than the `4 log₂ |D| / α²` constant stated in Theorem 4.6).
`CslibFrontier/Probability/MutualInformation/Pinsker.lean` formalizes general finite-`PMF` Pinsker bounds relating mutual information to product-marginal statistical distance and covariance (Fact 4.3 and Appendix B Fact B.5, with exact constant `1 / (2 ln 2)`).
`CslibFrontier/Algorithms/Optimization/SDP/Cardinality/Lasserre.lean` formalizes `CardinalitySpec`, `CardinalityGCSP`, `IsBalanced`, `IsEpsBalanced`, `LasserreSolution` with division-free `SatisfiesCardinality`, integral embeddings, bridges to `BasicSdpSolution` and Boolean `SOS.PseudoExpectation`, conditioning with martingale preservation, and Boolean `{±1}` vector extraction (Proposition 5.1).
`CslibFrontier/Algorithms/Optimization/SDP/Cardinality/InformationConditioning.lean` formalizes `pairMutualInfo`, `globalCorrelation`, `IsAlphaIndependent`, pairwise Pinsker covariance bounds, Lemma 5.2, Lemma 4.5, and the existential seed-set conditioning core of Theorem 4.6 (both maximization and minimization forms, from a caller-supplied `(l + m)`-round solution relative to `sol.obj`, leaving SDP solving and algorithmic runtime open).
