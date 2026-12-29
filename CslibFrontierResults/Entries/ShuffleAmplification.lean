/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.ShuffleAmplification

/-!
# Collected results: privacy amplification by shuffling (the clone reduction)
-/

register_result "dp-shuffle-amplification" where
  title := "Privacy amplification by shuffling via the clone reduction"
  topic := "differential privacy"
  sources := [
    { paper := FeldmanMcMillanTalwar2021,
      theorem := "Theorems 3.1, 3.2, and 3.8; Lemmas 3.3, 3.4, 3.5, and A.1",
      locator := "arXiv:2012.12803v3 (7 Sep 2021): Section 2 (pp. 4–5), Section 3 (pp. 5–11), \
        Section 6.1 (p. 19), Appendix A (pp. 25–27), Appendix C (pp. 27–31)" }
  ]
  theorems := [
    Cslib.Privacy.exists_binaryRR_decomp,
    Cslib.Privacy.exists_postprocessing_adaptiveShuffle_of_cloneDecomp,
    Cslib.Privacy.exists_postprocessing_adaptiveShuffle,
    Cslib.Privacy.hockeyStick_cloneP0_cloneQ0_le,
    Cslib.Privacy.hockeyStick_cloneP_cloneQ_le,
    Cslib.Privacy.differentiallyPrivate_adaptiveShuffle,
    Cslib.Privacy.differentiallyPrivate_adaptiveShuffle_approx
  ]
  corollaries := [
    Cslib.Privacy.shuffleEpsilon_nonneg,
    Cslib.Privacy.shuffleEpsilon_zero,
    Cslib.Privacy.le_log_div_iff_mul_log_le_exp_neg_mul,
    Cslib.Privacy.cloneQ0_eq_map_swap,
    Cslib.Privacy.cloneQ_eq_map_swap,
    Cslib.Privacy.clonePairLaw_apply,
    Cslib.Privacy.mul_cloneP0_eq_mul_cloneQ0,
    Cslib.Privacy.exists_leftover_decomp,
    Cslib.Privacy.shuffleReports_eq_adaptiveShuffle,
    Cslib.Privacy.shuffleReports_map_multiset,
    Cslib.Privacy.shuffleMultiset_bind_eq_shuffleReports,
    Cslib.Privacy.hockeyStick_adaptiveShuffle_le,
    Cslib.Privacy.renyiDiv_adaptiveShuffle_le,
    Cslib.Privacy.efDiv_adaptiveShuffle_le,
    Cslib.Privacy.hockeyStick_cloneP0_cloneQ0_le_log_two,
    Cslib.Privacy.hockeyStick_cloneP_cloneQ_le_mul,
    Cslib.Privacy.differentiallyPrivateWithValidBudget_adaptiveShuffle,
    Cslib.Privacy.differentiallyPrivate_shuffleReports,
    Cslib.Privacy.differentiallyPrivate_multisetReports,
    Cslib.Privacy.differentiallyPrivate_shuffleReports_randomizedResponseLaw
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author primary-source audit (not human review) by \
    tholop-source-24188-r2 on 2026-12-29 at commit \
    68e4ff369968b55d3311c28d51018d007f23d5c6 on PR #24188 \
    (https://github.com/cslib-community/cslib-frontier/pull/24188; meaning hash \
    6f5401123939825d, signature hash 89e5fb06f4bf260c) against FeldmanMcMillanTalwar2021 \
    (arXiv:2012.12803v3, 7 Sep 2021, https://arxiv.org/abs/2012.12803v3, PDF SHA-256 \
    266205a134b06df2d8e69fdae952a9c9b03e6af28a2b331e7e4bc12087d32e97): verified Section 2 \
    (pp. 4-5), Section 3 (Theorems 3.1, 3.2, and 3.8; Lemmas 3.3, 3.4, and 3.5; pp. 5-11, \
    reusing SmoothedDP.lean for Lemma 3.7), Section 6.1 (p. 19), Appendix A (Lemma A.1, \
    pp. 25-27), and Appendix C (pp. 27-31) across all 6 points of policy/statements.md with \
    zero stand-in premises and three non-vacuous concrete witnesses."
  scope := "Discrete-PMF formalization of the Feldman-McMillan-Talwar (arXiv:2012.12803v3) clone \
    reduction and closed-form privacy amplification bounds for shuffling n users running adaptive \
    or non-adaptive ε₀-LDP and (ε₀, δ₀)-LDP local randomizers over arbitrary input type D and \
    common output type S (discrete PMFs without measurability or floating-point modeling; \
    homogeneous round output type S rather than per-round output types S_i). Covers: (1) Lemma 3.4 \
    binary randomized-response decomposition (exists_binaryRR_decomp) and eq. (5) leftover \
    decomposition (exists_leftover_decomp); (2) equivalence of adaptiveShuffle, shuffleReports, \
    and anonymized multiset release; (3) Lemma 3.3 and Theorem 3.2 data-independent \
    post-processing reductions to the scalar clone-count pairs (cloneP0, cloneQ0) and \
    (cloneP, cloneQ), with immediate hockey-stick, Rényi (α > 1), and f-divergence transfer \
    corollaries; (4) Appendix A Lemma A.1 and Lemma 3.5 closed-form hockey-stick bounds matching \
    exact paper constants under the division-free threshold 16 * log (2 / δ) ≤ exp (-ε₀) * n for \
    0 < δ ≤ 1 (excluding δ = 0 where log (4 / δ) is undefined; \
    le_log_div_iff_mul_log_le_exp_neg_mul equates this to ε₀ ≤ log (n / (16 * log (2 / δ))) for \
    0 < n and 0 < δ < 2); (5) Theorem 3.1 pure-LDP shuffle \
    amplification (with valid-budget, non-adaptive shuffleReports, multiset, and binary randomized \
    response corollaries); and (6) Theorem 3.8 approximate (ε₀, δ₀)-LDP shuffle amplification \
    (using Cslib.Privacy.hockeyStick_le_iff_exists_closeTo and \
    Cslib.Privacy.DifferentiallyPrivate.exists_closeTo from SmoothedDP.lean for Lemma 3.7's \
    per-distribution (ε, δ)-to-ε projection). Numerical optimization algorithms (Section 4), \
    frequency estimation (Section 5), and noisy SGD applications (Section 6.2) are outside scope."
