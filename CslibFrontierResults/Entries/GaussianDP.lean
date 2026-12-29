/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.HypothesisTesting.TradeOff
import CslibFrontier.Probability.HypothesisTesting.GaussianTradeOff
import CslibFrontier.Privacy.DifferentialPrivacy.GaussianDP

/-!
# Collected results: hypothesis-testing trade-off functions, `f`-DP, and Gaussian DP
-/

register_result "dong-roth-su-tradeoff-functions" where
  title := "Hypothesis-testing trade-off functions: regularity, data processing, Neyman–Pearson \
    sufficiency, and primal–dual equivalence"
  topic := "probability"
  sources := [
    { paper := DongRothSu2022,
      theorem := "Definition 2.1, Proposition 2.2 (regularity properties), Proposition 2.5, \
        Lemma 2.9, Proposition 2.12, Theorem A.1 (sufficiency), Lemma A.2, Lemma A.5, and \
        Proposition D.1(3)",
      locator := "arXiv:1905.02383v3, §§2.1, 2.3–2.4 & Apps. A, D, pp. 6–8, 10–11, 33–38, 50" }
  ]
  theorems := [
    Cslib.Probability.tradeOff_le_one_sub,
    Cslib.Probability.tradeOff_antitoneOn,
    Cslib.Probability.tradeOff_convexOn,
    Cslib.Probability.tradeOff_map_ge,
    Cslib.Probability.tradeOff_bind_ge,
    Cslib.Probability.tradeOff_prod_self_right,
    Cslib.Probability.tradeOff_eq_of_neymanPearson,
    Cslib.Probability.approxClose_iff_tradeOff_ge,
    Cslib.Probability.tradeOff_ge_iff_forall_approxClose,
    Cslib.Probability.tradeOff_ge_comp_of_ge
  ]
  corollaries := [
    Cslib.Probability.tradeOff_map_equiv,
    Cslib.Probability.tradeOffInv_le_tradeOff_swap,
    Cslib.Probability.isSymmetricTradeOff_approxDPTradeOff
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) by tholop-source-fdp-gaussian-dp / tholop-source-24186-r2 on PR #24186 \
    at commit 3925ee11fb5809049c4164ef40efb9fe6c81094a \
    (https://github.com/cslib-community/cslib-frontier/pull/24186): SOURCE PASS against Jinshuo \
    Dong, Aaron Roth, and Weijie J. Su, Gaussian Differential Privacy, arXiv:1905.02383v3 \
    (May 30, 2019; 86 pages; SHA-256 \
    e14c6e526a925687f31d2c0553a7797d150d842fea651ec8028929c0048f39da; §§2.1, 2.3–2.4 & Apps. A, \
    D, printed pp. 6–8, 10–11, 33–38, 50), opening tradeOff, IsTradeOffFunction, tradeOffInv, \
    IsSymmetricTradeOff, approxDPTradeOff, tradeOffConj, and tradeOffComp; published JRSS-B \
    pagination not inspected."
  scope := "Measure-level trade-off functions T(P, Q)(α) over probability measures on arbitrary \
    measurable spaces (defaulting to sInf ∅ = 0 for α < 0; theorems restrict to 0 ≤ α or \
    α ∈ [0, 1]). Proves convexity, antitonicity, and T(P, Q)(α) ≤ 1 - α from Proposition 2.2 \
    (without continuity at 0 of general T(P, Q) or the sufficiency construction on [0, 1]), \
    deterministic and Markov-kernel data processing (Lemma 2.9, omitting unused \
    IsProbabilityMeasure P), tensoring invariance generalized from a point mass to any \
    probability measure R (Proposition D.1(3)), Neyman–Pearson sufficiency for density pairs and \
    finite threshold c ≥ 0 (sufficiency direction of Theorem A.1, correcting the manuscript's \
    p/q swap on p. 33 and omitting c = +∞ and necessity), the lower-bound half of Lemma A.2 \
    (tradeOffInv_le_tradeOff_swap), symmetric (ε, δ)-event equivalence (Proposition 2.5 core; \
    isSymmetricTradeOff_approxDPTradeOff assumes 0 ≤ ε and 0 ≤ δ without requiring δ ≤ 1), \
    primal–dual convex-conjugate equivalence for symmetric trade-off functions (Proposition 2.12 \
    core), and the group-composition triangle step (Lemma A.5, taking 0 ≤ f and AntitoneOn g \
    directly)."

register_result "dong-roth-su-gaussian-tradeoff" where
  title := "Exact Gaussian trade-off function, convex conjugate, and tensor-product composition"
  topic := "probability"
  sources := [
    { paper := DongRothSu2022,
      theorem := "Section 2.2 eq. (6), Proof of Theorem 2.7, Corollary 2.13 & Proof of \
        Corollary 2.13, Theorem 2.14 & Proof of Theorem 2.14, Corollary 3.3 & Appendix C \
        Lemmas C.1 & C.3 (Gaussian specialization), and Proposition D.1(5)",
      locator := "arXiv:1905.02383v3, §§2.2, 2.4–2.5, 3.1 & Apps. A, C–D, pp. 8–9, 11–12, 15, \
        35–37, 39, 47–51" }
  ]
  theorems := [
    Cslib.Probability.tradeOff_gaussianReal_std,
    Cslib.Probability.tradeOff_gaussianReal,
    Cslib.Probability.isSymmetricTradeOff_gaussianTradeOff,
    Cslib.Probability.one_add_tradeOffConj_gaussianTradeOff,
    Cslib.Probability.tradeOff_prod_gaussianReal,
    Cslib.Probability.tradeOff_pi_gaussianReal,
    Cslib.Probability.tradeOff_compProd_gaussianTradeOff_ge,
    Cslib.Probability.tradeOff_pi_gaussianTradeOff_ge
  ]
  corollaries := [
    Cslib.Probability.gaussianTradeOff_comp,
    Cslib.Probability.gaussianTradeOff_group,
    Cslib.Probability.tradeOff_prod_gaussianReal_le_compProd,
    Cslib.Probability.tradeOff_prod_gaussianTradeOff_ge
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) by tholop-source-fdp-gaussian-dp / tholop-source-24186-r2 on PR #24186 \
    at commit 3925ee11fb5809049c4164ef40efb9fe6c81094a \
    (https://github.com/cslib-community/cslib-frontier/pull/24186): SOURCE PASS against Jinshuo \
    Dong, Aaron Roth, and Weijie J. Su, Gaussian Differential Privacy, arXiv:1905.02383v3 \
    (May 30, 2019; 86 pages; SHA-256 \
    e14c6e526a925687f31d2c0553a7797d150d842fea651ec8028929c0048f39da; §§2.2, 2.4–2.5, 3.1 & \
    Apps. A, C–D, printed pp. 8–9, 11–12, 15, 35–37, 39, 47–51), opening gaussianTradeOff, \
    gaussianDelta, tradeOff, IsSymmetricTradeOff, tradeOffConj, tradeOffComp, tradeOffGroup, and \
    gaussianQuantile; published JRSS-B pagination not inspected."
  scope := "Pure-probability characterization of G_μ(α) = Φ(Φ⁻¹(1 - α) - μ) (extended by 1 at \
    α ≤ 0 and 0 at α ≥ 1). Establishes exact Neyman–Pearson equality T(𝒩(0, 1), 𝒩(μ, 1)) = G_μ \
    for 0 ≤ μ, isSymmetricTradeOff_gaussianTradeOff for 0 ≤ μ, T(𝒩(m₁, v), 𝒩(m₂, v)) = \
    G_{|m₁ - m₂|/√v} for v ≠ 0, exact convex conjugate 1 + G_μ*(-e^ε) = \
    Φ(-ε/μ + μ/2) - e^ε Φ(-ε/μ - μ/2) for 0 < μ and all ε : ℝ (guarding division by zero at \
    μ = 0), exact finite product identity T(𝒩(0, I_ι), 𝒩(μ, I_ι)) = G_{√(∑ μ_i²)} for any \
    Fintype ι and unrestricted μ_i : ℝ (including negative entries and empty ι), and both \
    adaptive two-step Measure.compProd and finite Measure.pi lower bounds for arbitrary Markov \
    kernels / product measures (vacuous when any μ_i < 0)."

register_result "dong-roth-su-fdp-gaussian-dp" where
  title := "f-differential privacy and Gaussian differential privacy: post-processing, duality, \
    Gaussian mechanism, group privacy, and composition"
  topic := "differential privacy"
  sources := [
    { paper := DongRothSu2022,
      theorem := "Definitions 2.3 & 2.6, Propositions 2.4, 2.5, 2.8, 2.11, 2.12, Theorem 2.7 \
        & eq. (7), Corollary 2.13, Theorem 2.14, and Corollary 3.3",
      locator := "arXiv:1905.02383v3, §§2.1–2.5 & §3.1, pp. 6–15" }
  ]
  theorems := [
    Cslib.Privacy.FDP.map,
    Cslib.Privacy.FDP.bind,
    Cslib.Privacy.FDP.symmetrize,
    Cslib.Privacy.approxDP_iff_fdp_approxDPTradeOff,
    Cslib.Privacy.differentiallyPrivate_iff_fdp_approxDPTradeOff,
    Cslib.Privacy.forall_approxDP_iff_fdp_iSup,
    Cslib.Privacy.fdp_iff_forall_approxDP,
    Cslib.Privacy.gaussianDP_gaussianMechanism,
    Cslib.Privacy.gaussianDP_gaussianMechanism_of_mu,
    Cslib.Privacy.gaussianDP_iff_forall_approxDP,
    Cslib.Privacy.FDP.group_dist_le,
    Cslib.Privacy.GaussianDP.group_dist_le,
    Cslib.Privacy.GaussianDP.compProd,
    Cslib.Privacy.GaussianDP.adaptiveCompose,
    Cslib.Privacy.GaussianDP.pi
  ]
  corollaries := [
    Cslib.Privacy.tradeOff_gaussianMechanism_eq_of_dist_eq,
    Cslib.Privacy.fdp_toMeasure_iff_forall_differentiallyPrivate,
    Cslib.Privacy.gaussianDP_toMeasure_iff_forall_differentiallyPrivate,
    Cslib.Privacy.gaussianDP_zero_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) by tholop-source-fdp-gaussian-dp / tholop-source-24186-r2 on PR #24186 \
    at commit 3925ee11fb5809049c4164ef40efb9fe6c81094a \
    (https://github.com/cslib-community/cslib-frontier/pull/24186): SOURCE PASS against Jinshuo \
    Dong, Aaron Roth, and Weijie J. Su, Gaussian Differential Privacy, arXiv:1905.02383v3 \
    (May 30, 2019; 86 pages; SHA-256 \
    e14c6e526a925687f31d2c0553a7797d150d842fea651ec8028929c0048f39da; §§2.1–2.5 & §3.1, \
    printed pp. 6–15), opening FDP, GaussianDP, gaussianMechanism, AdaptiveTranscript, \
    adaptiveCompose, Sensitivity, DifferentiallyPrivate, tradeOff, approxDPTradeOff, \
    tradeOffConj, tradeOffGroup, gaussianTradeOff, and gaussianDelta; published JRSS-B \
    pagination not inspected."
  scope := "Measure-valued mechanisms M : D → Measure Ω over arbitrary (D, Adj) with explicit \
    bridges to discrete PMF mechanisms over any [MeasurableSingletonClass R] via PMF.toMeasure \
    and Cslib.Privacy.DifferentiallyPrivate. \
    FDP leaves IsTradeOffFunction f and symmetry of Adj unbundled; Propositions 2.4, 2.5, 2.11, \
    2.12, and Corollary 2.13 assume symmetric Adj explicitly; \
    differentiallyPrivate_iff_fdp_approxDPTradeOff requires 0 ≤ δ (guarding ENNReal.ofReal δ); \
    Proposition 2.11 additionally requires Nonempty ι and 0 ≤ ε i, 0 ≤ δ i (guarding ciSup \
    against empty-set junk, without requiring δ i ≤ 1). Theorem 2.7 requires 0 < σ in \
    gaussianDP_gaussianMechanism and tradeOff_gaussianMechanism_eq_of_dist_eq (which proves \
    pointwise equality for a pair attaining |q x - q y| = Δ rather than an inf over neighbors) \
    and 0 < μ in gaussianDP_gaussianMechanism_of_mu (allowing Δ ≤ 0 directly). Corollary 2.13 \
    requires 0 < μ (with μ = 0 characterized separately by gaussianDP_zero_iff). Theorem 2.14 \
    generalizes k-neighbors (k ≥ 2) to all k : ℕ and any ℕ-valued distance with zero-distance \
    equality and exact-distance one-step adjacency interpolation (with 0 ≤ μ in \
    GaussianDP.group_dist_le). Corollary 3.3 covers finite-horizon n : ℕ adaptive \
    Measure.compProd composition with static per-step parameters μ : ℕ → ℝ over \
    AdaptiveTranscript Y n (base PUnit at 0, requiring GDP only for rounds k < n) and finite \
    non-adaptive Measure.pi composition (GaussianDP.pi). Blackwell's converse (Theorem 2.10), \
    general f ⊗ g composition (Theorem 3.2), central limit theorems (Theorems 3.4–3.7), \
    subsampling (Section 4), and noisy SGD (Section 5) are not formalized."
