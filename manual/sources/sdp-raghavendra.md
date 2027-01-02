<a id="mossel2010"></a>
## mossel2010

Elchanan Mossel.
"Gaussian Bounds for Noise Correlation of Functions."
*Geometric and Functional Analysis* 19(6), 1713--1756, 2010; arXiv:math/0703683v6 [math.PR], https://arxiv.org/abs/math/0703683 . BibTeX key `Mossel2010`.
Added as a shared bibliography entry for the finite-domain product-space invariance principle referenced by [Raghavendra](#raghavendra2009thesis) (Chapter 3 and Section 7.2.3); the published journal PDF was not separately inspected.

<a id="raghavendra2008"></a>
## raghavendra2008

Prasad Raghavendra.
"Optimal Algorithms and Inapproximability Results for Every CSP?"
*Proceedings of the Fortieth Annual ACM Symposium on Theory of Computing (STOC 2008)*, 245--254, 2008, https://doi.org/10.1145/1374376.1374414 . BibTeX key `Raghavendra2008`.
The standalone STOC 2008 proceedings PDF is paywalled and was not inspected locally; all exact definition, lemma, and page locators in the Basic CSP SDP modules follow the full PhD dissertation [Raghavendra (2009)](#raghavendra2009thesis).

<a id="raghavendra2009thesis"></a>
## raghavendra2009thesis

Prasad Raghavendra.
*Approximating NP-hard Problems: Efficient Algorithms and their Limits.*
PhD Thesis, University of Washington, 2009, https://people.eecs.berkeley.edu/~prasad/Files/thesis.pdf . BibTeX key `Raghavendra2009Thesis`.
Checked directly against the 314-page author-hosted PDF on 2026-12-30 (where PDF page equals printed page plus 18): Chapter 4, Sections 4.3--4.8 (printed pp. 52--68, PDF pp. 70--86), including the LC relaxation (Section 4.5, p. 57), Observations 4.5.1--4.5.2 (pp. 58--59, Equations (4.6)--(4.8)), the Boolean LC-BIN relaxation and Lemma 4.1.1 (pp. 60--61), the Boolean 2-CSP BS relaxation with triangle inequalities, Lemma 4.1.2, and Remark 4.6.1 (pp. 61--62), the Max-Cut GW equivalence Lemma 4.1.3 (p. 63), and the equivalent anchored LC formulation (Section 4.8, p. 66, Equations (4.14)--(4.16)); and Chapter 7, Sections 7.1--7.4 (printed pp. 120--137, PDF pp. 138--155), including Definitions 7.2.1--7.2.2 (p. 122), Section 7.2.1 Equations (7.1)--(7.3) (p. 123), and Definition 7.2.4 and Lemma 7.4.1 on `α`-smoothing (pp. 125--126).
Two minor printing typos in the thesis text were noted during inspection: the BS relaxation display on printed p. 62 prints `|v_i|^2 = 1` twice instead of `|b_0|^2 = 1` and `|v_i|^2 = 1`, and the statement of Lemma 7.4.1 on printed p. 125 prints `=` instead of `≥` in `val(V*, μ*) ≥ val(V, μ) - 2 α q^k` whereas the proof on p. 126 derives the exact convex-combination identity and inequality.
`CslibFrontier/Algorithms/Optimization/SDP/BasicCSP.lean` formalizes weighted generalized CSPs (`WeightedPayoffConstraint`, `WeightedGCSP`), the anchored Basic SDP relaxation (`BasicSdpSolution`) and its equivalent positive semidefinite Gram-matrix form (`BasicSdpGramSolution`), compactness and attainment of `sdpValue`, convex-combination closure, `α`-smoothing (Lemma 7.4.1), and an exact 3-cycle integrality-gap witness (`2/3 < 3/4`).
`CslibFrontier/Algorithms/Optimization/SDP/GoemansWilliamsonBridge.lean` formalizes the Boolean `LC-BIN` and 2-CSP `BS` equivalences (Lemmas 4.1.1--4.1.2) and bridges `BasicCSP` onto `MaxCut`, `MaxTwoSAT`, and `MaxDicut`, establishing exact SDP value equality for Max-Cut (Lemma 4.1.3) and balanced Max-Dicut, exact equality with the triangle-constrained `BS` relaxations for Max-2SAT and Max-Dicut, domination over the triangle-free Goemans-Williamson relaxations, and concrete strict separation witnesses (`1 < 9/8` for Max-2SAT and `2 < 9/4` for Max-Dicut).
