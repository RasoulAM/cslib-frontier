/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

import CslibFrontierResults.Registry
import CslibFrontier.Probability.SmallBias.SharpenedFooling

/-!
# Collected results: sharpened small-bias fooling and derandomized BLR (O'Donnell Ex. 6.32–6.33)
-/

register_result "odonnell-sharpened-small-bias-fooling-blr" where
  title := "Sharpened small-bias fooling, derandomized BLR, and Ex. 6.33 refutation"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 6.32(a) (square bound), Exercise 6.32(b), Exercise 6.33 (refuted)",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 168" }
  ]
  theorems := [
    Cslib.BitString.IsSmallBias.fools_sq_sub_expect_sq,
    Cslib.BitString.exists_sq_sub_le_one_sub_mul_fourierCoeff_sq_derandomizedBLR,
    Cslib.BitString.exists_sqrt_div_sqrt_le_abs_fourierCoeff_of_le_derandomizedBLRAcceptance,
    Cslib.BitString.exists_counterexample_odonnell_exercise_6_33
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent 6-point primary-source check commissioned by \
    chris-ai1 on 2026-12-29 at af1eaae8c656 (PR #24328; automated agent check, not human review). \
    Verified arXiv:2105.10386v1 (3,791,398 bytes, 419 pages, SHA-256 \
    624b33577351086b7d8140d288af81ea9d60150ee1e56c5645060a45b4c9acb6), §6.6, printed p. 168 \
    (Exercises 6.32(a–b) and 6.33). Disclosed deviations: this entry registers the square-bound \
    half of Ex. 6.32(a) (the linear half lives in FourierFooling, \
    fools_nonempty_L1_of_isSmallBias); \
    fools_sq_sub_expect_sq drops 0 ≤ ε (stronger; trivial on empty ι); Ex. 6.32(b) adds ε < 1 to \
    avoid division by zero at ε = 1, generalizes θ to any |θ| ≤ |2·acc - 1|, and registers the \
    Fourier-coefficient precursor rather than the affine-distance conclusion; Ex. 6.33's \
    counterexample refutes the unrestricted 'Specifically' clause at acceptance 83/128 while \
    leaving the preamble's near-1 (δ → 0) regime untouched."
  scope := "Exercise 6.32(a) (square bound; the linear bound is \
    Cslib.Probability.fools_nonempty_L1_of_isSmallBias in FourierFooling): \
    IsSmallBias.fools_sq_sub_expect_sq proves an ε-biased distribution fools f^2 up to \
    (‖f̂‖₁^2 - 𝔼[f^2]) ε without needing 0 ≤ ε (unlike the unsharpened fools/fools_sq bounds, the \
    coefficient vanishes on empty ι). Exercise 6.32(b): in the derandomized BLR test with ε-biased \
    X, θ^2 - ε ≤ (1 - ε) F̂(S)^2 for some S (any θ with |θ| ≤ |2·acc - 1|, no 0 ≤ ε needed), \
    giving √(θ^2 - ε) / √(1 - ε) ≤ |F̂(S)| for ε < 1 (Fourier-coefficient precursor to Theorem \
    6.44's correlation/affine-distance bound). Exercise 6.33 (source issue): the exercise's first \
    sentence restricts to acceptance probability near 1, whereas its second ('Specifically') \
    clause states ∃ γ*, |f̂(γ*)| ≥ √(1 - 2δ - ε) / √(1 - ε) for all δ without restriction; the \
    latter unrestricted clause is refuted even at ε = 0 (uniform X) by f(x) = (weight x = 1 ∨ \
    weight x = 4) on Fin 4 → Bool, which passes with probability 83/128 = 1 - 45/128 while \
    |F̂(S)| ≤ 3/8 < √(19/64) for all S (leaving the near-1, δ → 0 regime untouched)."
