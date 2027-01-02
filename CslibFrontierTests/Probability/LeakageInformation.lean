/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests for the leakage budget of Gaussian traces)

import CslibFrontier.Probability.Distinguishing.Information

/-!
# Leakage budget of Gaussian traces: a one-bit secret

A secret bit `b` selects scalar traces (`d = 1`): trace `j` is `x j` plus Gaussian noise when
`b = true` and noise alone when `b = false`, with `|x j| ≤ 10⁻⁵` and noise variance at least
`σ² = 10⁻⁶`, in the units of `CslibFrontierTests/Probability/Distinguishing`. The observation
kernel `bitTraces` is built with `Kernel.ofFunOfCountable`, so the hypotheses of the budget
theorem are met by an actual kernel. For any prior, the mutual information between the bit and
`N` traces is at most `N / 20000` nats. If neither value of the bit has prior mass above `1/2`,
a guess of the bit from the traces succeeds with probability at most `1/2 + √(N / 40000)`.
-/

set_option linter.privateModule false

namespace Cslib.Probability.LeakageInformationTests

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal

/-- Scalar traces of the signal `x` (if the bit is set) or of zero, in Gaussian noise of
variance `v`. -/
private noncomputable def bitTraces (N : ℕ) (x : Fin N → ℝ) (v : ℝ≥0) :
    Kernel Bool (Fin N → Fin 1 → ℝ) :=
  Kernel.ofFunOfCountable fun b =>
    Measure.pi fun j => Measure.pi fun _ : Fin 1 => gaussianReal (bif b then x j else 0) v

private theorem bitTraces_apply (N : ℕ) (x : Fin N → ℝ) (v : ℝ≥0) (b : Bool) :
    bitTraces N x v b = Measure.pi fun j => Measure.pi fun k : Fin 1 =>
      gaussianReal ((fun b j (_ : Fin 1) => bif b then x j else 0) b j k) v := rfl

private theorem bitTraces_sum_sq_le {N : ℕ} {x : Fin N → ℝ} (hx : ∀ j, |x j| ≤ 1 / 100000)
    (b b' : Bool) (j : Fin N) :
    ∑ k : Fin 1, ((fun b j (_ : Fin 1) => bif b then x j else 0) b j k -
      (fun b j (_ : Fin 1) => bif b then x j else 0) b' j k) ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by
  have h := abs_le.mp (hx j)
  rw [Fin.sum_univ_one]
  cases b <;> cases b' <;>
    simp only [Bool.cond_true, Bool.cond_false, sub_self, sub_zero, zero_sub, even_two,
      Even.neg_pow] <;>
    nlinarith

/-- For any prior on the bit, `N` traces carry at most `N / 20000` nats about it. -/
example {N : ℕ} {x : Fin N → ℝ} {v : ℝ≥0} (hx : ∀ j, |x j| ≤ 1 / 100000)
    (hv : (1 / 10 ^ 6 : ℝ) ≤ v) (π : Measure Bool) [IsProbabilityMeasure π] :
    measureMutualInfo (π ⊗ₘ bitTraces N x v) ≤ ENNReal.ofReal (N / 20000) := by
  have h := measureMutualInfo_compProd_pi_gaussianReal_le π (bitTraces N x v)
    (bitTraces_apply N x v) (by norm_num) hv (bitTraces_sum_sq_le hx)
  convert h using 2
  ring

/-- If neither value of the bit has prior mass above `1/2` (the uniform prior, for instance), a
measurable guess of the bit from `N` traces succeeds with probability at most
`1/2 + √(N / 40000)`. -/
example {N : ℕ} {x : Fin N → ℝ} {v : ℝ≥0} (hx : ∀ j, |x j| ≤ 1 / 100000)
    (hv : (1 / 10 ^ 6 : ℝ) ≤ v) (π : Measure Bool) [IsProbabilityMeasure π]
    (hπ : ∀ b, π.real {b} ≤ 1 / 2) {g : (Fin N → Fin 1 → ℝ) → Bool} (hg : Measurable g) :
    (π ⊗ₘ bitTraces N x v).real {p | g p.2 = p.1} ≤ 1 / 2 + √(N / 40000) := by
  have h := measureReal_compProd_pi_gaussianReal_setOf_eq_le π (bitTraces N x v)
    (bitTraces_apply N x v) (by norm_num) hv (bitTraces_sum_sq_le hx) hg hπ
  convert h using 3
  ring

end Cslib.Probability.LeakageInformationTests
