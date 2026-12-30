/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.PrivacyLossDistribution

/-!
# Collected results: privacy loss distributions, dominating pairs, and discretization accounting
-/

register_result "pld-dominating-pairs-discretization" where
  title := "Discrete privacy loss distributions, hockey-stick dominating pairs, adaptive \
    composition dominance, and sound grid discretization"
  topic := "differential privacy"
  sources := [
    { paper := DoroshenkoGhaziKamathKumarManurangsi2022,
      theorem := "Definitions 2.2, 2.3 & 2.5, Theorem 2.4, Lemma 2.6, Lemma 2.7, and Section 2.5",
      locator := "arXiv:2207.04380v1, §§2.2–2.5 & App. A, pp. 3–4, 18" },
    { paper := ZhuDongWang2022,
      theorem := "Definition 4, Definition 7, Theorem 10, Theorem 27, and Proposition 38 \
        (infinite-loss atom composition)",
      locator := "arXiv:2106.08567v3, §§2, 4.1, Apps. C.2 & D, pp. 4, 6–7, 23–24, 34" },
    { paper := KoskelaJalkoPredigerHonkela2021,
      theorem := "Definition 3, Lemma 4, Theorem 5, Section 4.2, Lemma 6, Theorem A.4, \
        Corollary A.5, Lemma B.1, and Corollary B.2",
      locator := "arXiv:2006.07134v3, §§3.1, 3.3, 4.2 & Apps. A–B, pp. 3–5, 7, 24–26" }
  ]
  theorems := [
    Cslib.Privacy.hockeyStick_eq_pldDelta,
    Cslib.Privacy.differentiallyPrivate_iff_pldDelta_le,
    Cslib.Privacy.privacyLossDist_indepCoupling,
    Cslib.Privacy.pldConv_top_apply,
    Cslib.Privacy.hockeyStickDominates_iff_pldDelta_le,
    Cslib.Privacy.HockeyStickDominates.bind_pair,
    Cslib.Privacy.IsDominatingPair.bind_pair,
    Cslib.Privacy.IsDominatingPair.adaptiveComposition,
    Cslib.Privacy.differentiallyPrivate_adaptiveComposition_of_dominating,
    Cslib.Privacy.pldDelta_floorGrid_le,
    Cslib.Privacy.pldDelta_le_ceilGrid,
    Cslib.Privacy.pldDelta_pldPow_floorGrid_le,
    Cslib.Privacy.pldDelta_le_pldPow_ceilGrid,
    Cslib.Privacy.differentiallyPrivate_adaptiveComposition_of_pessimistic
  ]
  corollaries := [
    Cslib.Privacy.privacyLossDist_top_apply,
    Cslib.Privacy.pldDelta_eq_top_add_tsum_coe,
    Cslib.Privacy.iInf_pldDelta_eq_top,
    Cslib.Privacy.IsDominatingPair.differentiallyPrivate,
    Cslib.Privacy.IsDominatingPair.prod,
    Cslib.Privacy.differentiallyPrivate_adaptiveComposition_of_dominating_homog,
    Cslib.Privacy.pldDelta_pldConvRange_floorGrid_le,
    Cslib.Privacy.pldDelta_pldConvRange_le_ceilGrid,
    Cslib.Privacy.pldDelta_pldPow_ceilGrid_le_shift,
    Cslib.Privacy.pldDelta_shift_le_pldPow_floorGrid
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) by tholop-source-pld-accounting at commit \
    7bf601486e8c74f1e3ef72d42d66abfb34215c1d (meaning hash cab000526da10b5a, \
    https://github.com/cslib-community/cslib-frontier/pull/24376): SOURCE PASS against \
    (1) Doroshenko, Ghazi, Kamath, Kumar, and Manurangsi, Connect the Dots: Tighter \
    Discrete Approximations of Privacy Loss Distributions, arXiv:2207.04380v1 (July 10, 2022; \
    19 pp.; SHA-256 8d6db1259b3a2ec14887b8b1ea41a0314b3de44df9741ba3613dcedc35f3a9cf; \
    §§2.2–2.5 & App. A, pp. 3–4, 18), (2) Zhu, Dong, and Wang, Optimal Accounting of \
    Differential Privacy via Characteristic Function, arXiv:2106.08567v3 (May 31, 2022; \
    43 pp.; SHA-256 f8d1f56a3beda8c31ac6663c5dffc9108033670f1656d9a047d9343fd4686322; \
    §§2, 4.1, Apps. C.2 & D, pp. 4, 6–7, 23–24, 34; PMLR pagination not inspected), and \
    (3) Koskela, Jälkö, Prediger, and Honkela, Tight Differential Privacy for Discrete-Valued \
    Mechanisms and for the Subsampled Gaussian Mechanism Using FFT, arXiv:2006.07134v3 \
    (June 21, 2021; 41 pp.; SHA-256 \
    92cca17862b15e92e51bfea77ce3d78a2ff9e18bde6cc9626473f03fe345cc94; §§3.1–3.3, 4.2 & \
    Apps. A–B, pp. 3–5, 7, 24–26; PMLR pagination not inspected), opening privacyLoss, \
    privacyLossDist, pldWeight, pldDelta, pldConv, pldConvRange, pldPow, HockeyStickDominates, \
    IsDominatingPair, Cslib.Probability.PMF.piFin, ceilGrid, floorGrid, DifferentiallyPrivate, \
    adaptiveComposition, hockeyStick, indepCoupling, and StochasticallyDominates."
  scope := "Discrete PMF mechanisms M : D → PMF R over arbitrary (D, Adj) (including asymmetric \
    adjacency relations). Models the discrete privacy loss distribution privacyLossDist p q as a \
    single PMF (WithTop ℝ) bundling infinite privacy loss (p a > 0, q a = 0) into the ⊤ atom \
    (whose mass equals hockeyStick ⊤ p q, bridging the separate δ(∞) term of Koskela et al. \
    2021 Lemma 4 / Theorem 5 / Corollary A.5 and Zhu–Dong–Wang 2022 Proposition 38; note that \
    printed Definition 2.5 of Doroshenko et al. 2022 omits log while Lemma 2.6 and Appendix A \
    use log (P(ω)/Q(ω))). Covers arbitrary discrete output spaces α rather than only ℝ-valued \
    outputs, and proves hockeyStick_eq_pldDelta and hockeyStickDominates_iff_pldDelta_le across \
    all ε : ℝ and c : ℝ≥0∞ (including c = 0 and c = ⊤). Adaptive composition dominance covers \
    two-stage bind_pair and finite-horizon k-round heterogeneous adaptiveComposition M k with \
    per-round dominating pairs (P i, Q i) on arbitrary output types Ω i. Uniform-grid rounding \
    (floorGrid Δ, ceilGrid Δ, defined on Δ · ℤ ∪ {⊤} for 0 < Δ and identity for Δ ≤ 0) establishes \
    single-step and k-fold convolved optimistic/pessimistic sandwiches without requiring bounded \
    support [-L, L - Δx] or finite truncation, together with additive shift bounds \
    pldDelta_pldPow_ceilGrid_le_shift and pldDelta_shift_le_pldPow_floorGrid. Characteristic \
    functions, Gaussian quadrature, FFT runtime/truncation error analysis, subsampling dominating \
    pairs (Zhu–Dong–Wang Theorem 11), existence of tightly dominating pairs (Proposition 8 / \
    Lemma 9), and piecewise-linear Connect-the-Dots optimality (Doroshenko et al. Sections 3–5) \
    are not formalized here."
