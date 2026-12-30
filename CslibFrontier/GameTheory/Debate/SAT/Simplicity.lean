/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.Configurations
import CslibFrontier.Foundations.Data.Nat.Choose.Alternating
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A lower bound on simplicity

A uniform matching of the stubs is simple with probability at least 0.126 for
`N ≥ 2000` [HeckettCostaWaldchen2026, Appendix A.5, display (6), p. 36].
Bonferroni's inequality through order nine reduces this to ten binomial moments.
We use the lower bounds at even orders and the upper bounds at odd orders.

## Main results

* `simple_probability_ge`

## References

* [HeckettCostaWaldchen2026, A.5, (6), pp. 35 to 36]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

open Classical in
private theorem simple_lower (N : ℕ) :
    ∑ k ∈ range 10, (-1 : ℚ)^k * doubledMoment N k ≤
      (#{σ : Equiv.Perm (Fin N × Fin 3) | CubicBipartite (stubGraph σ)} : ℚ) /
        (3 * N).factorial := by
  simp only [doubledMoment, div_eq_mul_inv, ← mul_assoc, ← sum_mul, mul_sum]
  rw [sum_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (sum_le_sum fun σ _ =>
    Cslib.ForMathlib.sum_neg_one_pow_mul_choose_even_le ℚ (doubledPairs σ) 5).trans_eq ?_
  simp only [sum_boole, cubicBipartite_stubGraph_iff]

private def signedBound (k : ℕ) : ℚ :=
  let c := (2 : ℚ)^k / k.factorial
  if Even k then
    c * (1 - k * ((k : ℚ) - 1) / 2000) * (1 - 2 * (k : ℚ) / (18000 - 6 * k))
  else -(c * (1 + 1 / 5999))

private theorem signedBound_le (hn : 2000 ≤ N) (k : ℕ) (hk : k < 10) :
    signedBound k ≤ (-1 : ℚ)^k * doubledMoment N k := by
  obtain ⟨lo, hi⟩ := doubledMoment_bounds (N := N) (k := k) (by omega) (by omega)
  have hN : (2000 : ℚ) ≤ N := by exact_mod_cast hn
  have hK : (k : ℚ) ≤ 9 := by exact_mod_cast (show k ≤ 9 by omega)
  unfold signedBound
  dsimp only
  split_ifs with he
  · rw [he.neg_one_pow, one_mul]
    apply le_trans _ lo
    have hp : 0 ≤ (k : ℚ) * (k - 1 : ℚ) := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))
    have h1 : 0 ≤ 1 - k * ((k : ℚ) - 1) / 2000 := by nlinarith
    have h2 : 0 ≤ 1 - 2 * (k : ℚ) / (18000 - 6 * k) := by
      exact sub_nonneg.mpr ((div_le_one (by linarith : (0 : ℚ) < 18000 - 6 * k)).mpr
        (by linarith))
    have h3 : 0 ≤ 1 - k * ((k : ℚ) - 1) / N :=
      h1.trans (sub_le_sub_left (div_le_div_of_nonneg_left hp (by norm_num) hN) _)
    have h4 := mul_nonneg (show 0 ≤ (2 : ℚ)^k / k.factorial by positivity) h3
    gcongr <;> linarith
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, neg_one_mul, neg_le_neg_iff]
    refine hi.trans ?_
    gcongr
    linarith

open Classical in
/-- At least 12.6 percent of the matchings give simple cubic graphs for every `N ≥ 2000`
[HeckettCostaWaldchen2026, Appendix A.5, display (6), p. 36]. -/
theorem simple_probability_ge (hn : 2000 ≤ N) :
    63 / 500 ≤
      (#{σ : Equiv.Perm (Fin N × Fin 3) | CubicBipartite (stubGraph σ)} : ℚ) /
        (3 * N).factorial := by
  have h : (63 : ℚ) / 500 ≤ ∑ k ∈ range 10, signedBound k := by
    norm_num [sum_range_succ, signedBound, Nat.factorial, Nat.even_iff]
  exact h.trans ((sum_le_sum fun k hk => signedBound_le hn k (mem_range.mp hk)).trans
    (simple_lower N))

end

end Cslib.GameTheory.Debate.SAT
