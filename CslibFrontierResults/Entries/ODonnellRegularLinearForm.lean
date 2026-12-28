/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.RegularLinearForm

/-!
# Collected results: mean absolute value of a regular linear form
-/

register_result "odonnell-regular-linear-form-mean-absolute" where
  title := "The mean absolute value of a regular linear form is close to √(2/π)"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 5.16",
      locator := "arXiv:2105.10386v1, §5.2, printed p. 119" }
  ]
  theorems := [Cslib.BitString.abs_expect_abs_sum_signVal_mul_sub_sqrt_two_div_pi_le]
  scope := "For any finite family of real weights aᵢ with Σ aᵢ² = 1 and |aᵢ| ≤ ε for every i, \
    the absolute difference between E|Σ aᵢ xᵢ| and √(2/π) is at most 4ε. The xᵢ are independent \
    uniform signs. The proof uses the Stein equation for the absolute value. The tail-integral \
    argument requested separately in Exercise 5.31 is not claimed."
