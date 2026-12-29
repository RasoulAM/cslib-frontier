/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.CorrelationDistillation

/-!
# Correlation distillation on noisy and erasure channels (O'Donnell Exercise 2.56)
-/

register_result "odonnell-correlation-distillation" where
  title := "Correlation distillation on 2- and 3-party noisy channels and the 2-party erasure \
    channel"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.56",
      locator := "arXiv:2105.10386v1, §2.6, printed pp. 66–67" }
  ]
  theorems := [
    Cslib.BitString.twoPartyAgreeProb_eq,
    Cslib.BitString.twoPartyAgreeProb_le,
    Cslib.BitString.twoPartyAgreeProb_eq_iff,
    Cslib.BitString.threePartyAgreeProb_eq,
    Cslib.BitString.threePartyAgreeProb_le,
    Cslib.BitString.threePartyAgreeProb_eq_iff,
    Cslib.BitString.erasureAgreeProbReal_le,
    Cslib.BitString.erasureAgreeProb_le,
    Cslib.BitString.erasureAgreeProbReal_xor_eq,
    Cslib.BitString.erasureAgreeProb_xor_eq,
    Cslib.BitString.erasureAgreeProbReal_xor_le,
    Cslib.BitString.erasureAgreeProb_xor_le,
    Cslib.BitString.exists_erasureAgreeProbReal_gt_dictator,
    Cslib.BitString.exists_erasureAgreeProb_gt_dictator
  ]
  scope := "Covers all parts (a)–(d) of Exercise 2.56 over arbitrary finite coordinate types ι \
    (and Fin n with n ≥ 3 for part (d)): (a) for q = 2 on N_ρ, unbiased f₁ and arbitrary f₂ \
    agree with probability at most (1 + ρ²)/2 for all |ρ| ≤ 1, with equality for ρ ≠ 0, |ρ| < 1 \
    iff f₁ = f₂ = ±χ_i; (b) for q = 3, unbiased f₁, f₂ and arbitrary f₃ agree with probability \
    at most (1 + 3ρ²)/4 for all |ρ| ≤ 1, with equality for ρ ≠ 0, |ρ| < 1 iff \
    f₁ = f₂ = f₃ = ±χ_i; (c) on the 2-party erasure channel with ρ ∈ [1/2, 1], agreement is at \
    most 1/2 + ρ/2 for every unbiased f₁ and every randomized (|g₂ y| ≤ 1) or deterministic \
    party-2 strategy, attained by any literal f₁ = ±χ_i (with an unbiased randomized party-2 \
    strategy); (d) every literal achieves at most 1/2 + ρ/2 for all 0 ≤ ρ ≤ 1, whereas for all \
    n ≥ 3 and ρ ∈ (0, 1/2), there exist unbiased strategies strictly exceeding 1/2 + ρ/2 (proved \
    via 3-bit majority, which attains 1/2 + (3/4)ρ - (3/4)ρ² + (1/2)ρ³)."
