/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.ComputableDiscreteGaussian

/-!
# Collected results: strict-PPT computable 1-D discrete Gaussian differential privacy mechanism
-/

register_result "computable-samplez-discrete-gaussian-dp" where
  title := "Strict-PPT computable 1-D discrete Gaussian (ε, δ)-DP mechanism via TV-slack transfer \
    and finite-support separation"
  topic := "differential privacy"
  original := true
  sources := []
  theorems := [
    Cslib.Privacy.isPPTOn_computableDiscreteGaussian,
    Cslib.Privacy.differentiallyPrivate_computableDiscreteGaussian,
    Cslib.Privacy.toOuterMeasure_eval_computableDiscreteGaussian_abs_sub_le,
    Cslib.Privacy.not_differentiallyPrivate_zero_computableDiscreteGaussian,
    Cslib.Privacy.not_zeroConcentratedDP_computableDiscreteGaussian
  ]
  corollaries := [
    Cslib.Privacy.closeTo_eval_computableDiscreteGaussian,
    Cslib.Privacy.mem_support_eval_computableDiscreteGaussian_abs_sub_le,
    Cslib.Privacy.renyiDiv_addNoise_eq_top_of_finite_support,
    Cslib.Privacy.not_differentiallyPrivate_zero_addNoise_of_finite_support,
    Cslib.Privacy.not_renyiDifferentiallyPrivate_addNoise_of_finite_support
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point statement and soundness \
    audit by tholop-source-computable-samplez-dp on 2026-12-28 at commit bfb0212a7d (not human \
    review; https://github.com/cslib-community/cslib-frontier/pull/23908): SOURCE PASS. \
    Library-original entry (original := true, sources := []); verified computableDiscreteGaussian, \
    sampleZTVSlack, DifferentiallyPrivate.of_closeTo, all five registered theorems (including \
    uniformly parameterized isPPTOn_computableDiscreteGaussian), and all five registered \
    corollaries against opened definitions (DifferentiallyPrivate, ZeroConcentratedDP, zcdpDelta, \
    RenyiDifferentiallyPrivate, Sensitivity, addNoise, sampleZ, SampleZInput.enc, IsPPTOn, \
    CloseTo, ZLattice.discreteGaussianInt, Probability.PMF.renyiDiv, \
    ProbComp.eval_support_finite), standard-3 axioms, hypothesis tightness, scope honesty, and \
    both fixed-parameter and parameter-varying non-vacuous witnesses in \
    CslibFrontierTests.DiscreteGaussian1D."
  scope := "Library-original composition (original := true, sources := []) coupling the \
    finite-parameter strict-PPT 1-D discrete Gaussian sampler Cslib.Probability.sampleZ \
    (CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D, after GPV08 §4.1 Lemmas \
    4.2–4.3) \
    with the ideal 1-D discrete Gaussian zCDP and sub-Gaussian tail bounds \
    (CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussian, after CKS20 Thm 4 / Cor 17) \
    via pointwise statistical-distance transfer DifferentiallyPrivate.of_closeTo. All three \
    positive guarantees—uniform strict-PPT computability (IsPPTOn uniformly across polynomial-time \
    scaling query q : α → ℤ in encIntBin, squared width sSq : α → ℚ in encRat, and unary \
    tail/prec/maxTrials : α → ℕ in encUnary, specializing fixed parameters via \
    ComputableInPolyTime.const), explicit (ε, zcdpDelta (π Δ² / sSq) ε + (1 + exp ε) · \
    sampleZTVSlack)-DP over \
    arbitrary (D, Adj), and two-sided accuracy 2 exp (-π r² / sSq) + sampleZTVSlack plus \
    deterministic support radius tail * √sSq + 3—are proved on the exact same named ProbComp \
    mechanism computableDiscreteGaussian (for 1 ≤ sSq and 8 * (2 * tail + 6) ≤ 2 ^ prec, covering \
    all tail : ℕ including tail = 0 where sampleZTVSlack ≥ 6 ≥ 1; specializing the 1-D dual-mass \
    bound at ρ_{1/√sSq}(ℤ* \\ {0}) ≤ 1 / 2 for 1 ≤ sSq; deterministic support bound for 0 < sSq). \
    The separation theorems prove that any finite-support additive integer noise (and \
    computableDiscreteGaussian unconditionally via ProbComp.eval_support_finite) has infinite \
    order-α Rényi divergence on shifted supports whenever q distinguishes an adjacent pair, ruling \
    out exact pure (ε, 0)-DP, RDP, and zCDP and witnessing why capped-trial PPT samplers require \
    TV slack, whereas exact zCDP or pure DP requires unbounded-support (e.g., Las Vegas) \
    sampling."
