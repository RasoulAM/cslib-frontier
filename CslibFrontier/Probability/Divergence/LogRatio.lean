/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# Extended log-likelihood ratios

Assigning zero at a common zero preserves antisymmetry for finite densities.
A positive finite intermediate value splits the log ratio unless both inputs vanish.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, (2.10) and Remark 2.1, p. 25.
-/

public section

namespace Cslib.Probability

open scoped ENNReal

/-- Extended logarithm of a quotient in nats, with value zero at a common zero.
For finite inputs this is (2.10) of [PolyanskiyWu2025]. -/
noncomputable def extendedLogRatio (a b : ℝ≥0∞) : EReal :=
  if a = 0 ∧ b = 0 then 0 else ENNReal.log (a / b)

/-- Evaluate the signed log ratio, including the common-zero convention of (2.10). -/
theorem extendedLogRatio_eq (a b : ℝ≥0∞) :
    extendedLogRatio a b = if a = 0 ∧ b = 0 then 0 else ENNReal.log (a / b) := by
  unfold extendedLogRatio
  rfl

/-- Exchanging arguments negates the log ratio unless both are infinite. -/
theorem extendedLogRatio_swap {a b : ℝ≥0∞} (hfin : a ≠ ⊤ ∨ b ≠ ⊤) :
    extendedLogRatio b a = -extendedLogRatio a b := by
  by_cases h : a = 0 ∧ b = 0
  · simp [extendedLogRatio, h.1, h.2]
  rw [extendedLogRatio, extendedLogRatio, ite_eq_right (mt And.symm h), ite_eq_right h,
    ← ENNReal.log_inv, ENNReal.inv_div hfin.symm (by tauto)]

/-- A positive finite intermediate density splits the log ratio away from a common zero. -/
theorem extendedLogRatio_chain {a b c : ℝ≥0∞} (h : ¬ (a = 0 ∧ b = 0))
    (hc : c ≠ 0) (hct : c ≠ ⊤) :
    extendedLogRatio a b = extendedLogRatio a c + extendedLogRatio c b := by
  simp only [extendedLogRatio, h, hc, false_and, and_false, ↓reduceIte]
  rw [← ENNReal.log_mul_add, div_eq_mul_inv c b, ← mul_assoc, ENNReal.div_mul_cancel hc hct,
    div_eq_mul_inv]

/-- Scaling the numerator by a positive finite factor adds its logarithm. -/
theorem extendedLogRatio_mul_left {a b c : ℝ≥0∞} (h : ¬ (a = 0 ∧ b = 0))
    (hc : c ≠ 0) (hct : c ≠ ⊤) :
    extendedLogRatio a b = extendedLogRatio (a * c) b - ENNReal.log c := by
  have hn : ¬ (a * c = 0 ∧ b = 0) := by simp [hc, h]
  rw [extendedLogRatio, extendedLogRatio, ite_eq_right h, ite_eq_right hn,
    div_eq_mul_inv (a * c), mul_right_comm, ← div_eq_mul_inv, ENNReal.log_mul_add,
    ENNReal.log_pos_real hc hct,
    EReal.add_sub_cancel_right]

end Cslib.Probability
