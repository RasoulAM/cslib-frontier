/-
Copyright (c) 2026 Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Resampling a coordinate of a Rademacher sum

`BitString.expect_signVal_mul_rademacher` writes a correlation with one summand as the average
of a symmetric difference. Both the normal cdf and absolute first moment estimates use it.
-/

public section

namespace Cslib.BitString

open scoped BigOperators

/-- Resampling coordinate `r` of a Rademacher sum gives the symmetric difference over `±c r`. -/
theorem expect_signVal_mul_rademacher {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (r : ι) (F : ℝ → ℝ) :
    (𝔼 ε : ι → Bool, signVal (ε r) * c r * F (∑ s, signVal (ε s) * c s)) =
      𝔼 ε : ι → Bool,
        c r / 2 * (F ((∑ s ∈ Finset.univ.erase r, signVal (ε s) * c s) + c r) -
          F ((∑ s ∈ Finset.univ.erase r, signVal (ε s) * c s) - c r)) := by
  rw [← Fintype.expect_expect_update
    (fun ε : ι → Bool => signVal (ε r) * c r * F (∑ s, signVal (ε s) * c s)) r]
  refine Finset.expect_congr rfl fun ε _ => ?_
  have hsum_upd (b : Bool) : (∑ s, signVal (Function.update ε r b s) * c s) =
      (∑ s ∈ Finset.univ.erase r, signVal (ε s) * c s) + signVal b * c r := by
    rw [← Finset.add_sum_erase Finset.univ (fun s => signVal (Function.update ε r b s) * c s)
      (Finset.mem_univ r), Function.update_self, add_comm]
    exact congrArg (· + _)
      (Finset.sum_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)])
  simp only [Function.update_self, hsum_upd, Fintype.expect_bool, signVal_false, signVal_true,
    one_mul, neg_one_mul, ← sub_eq_add_neg]
  ring

end Cslib.BitString
