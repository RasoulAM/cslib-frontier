/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A lower tail bound for finite occupancy counts

For a uniform finite sample space, suppose each box is empty with probability
`q` and two distinct boxes are simultaneously empty with probability at most
`q²`. The expected number of occupied boxes bounds its variance, even though
occupancies need not be independent.

## Main results

* `Cslib.ForMathlib.Finset.card_lt_half_occupied_le` bounds the probability of fewer than
  half the expected number of occupied boxes by four divided by the mean.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 4.18(d).
-/

public section

open Finset

namespace Cslib.ForMathlib.Finset

variable {Ω ι : Type*} (F : Finset Ω) (I : Finset ι) (E : ι → Ω → Prop)
  [∀ i, DecidablePred (E i)] {q : ℝ}

private theorem centered_empty_sum_sq_le
    (h : ∀ i ∈ I, (#{x ∈ F | E i x} : ℝ) = #F * q)
    (h₂ : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (#{x ∈ F | E i x ∧ E j x} : ℝ) ≤ #F * q ^ 2) :
    ∑ x ∈ F, ((#{i ∈ I | E i x} : ℝ) - #I * q) ^ 2 ≤ #F * (#I * (1 - q)) := by
  classical
  let z (i : ι) (x : Ω) : ℝ := (if E i x then 1 else 0) - q
  have hz (x : Ω) : (#{i ∈ I | E i x} : ℝ) - #I * q = ∑ i ∈ I, z i x := by
    simp [z, sum_sub_distrib, sum_boole]
  simp_rw [hz, sq, sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ I, (#F : ℝ) * (1 - q) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_comm, ← sum_ite_eq_of_mem I i (fun _ => (#F : ℝ) * (1 - q)) hi]
      refine sum_le_sum fun j hj => ?_
      have he (x : Ω) : z i x * z j x = (if E i x ∧ E j x then 1 else 0) -
          (if E i x then (1 : ℝ) else 0) * q - (if E j x then 1 else 0) * q + q ^ 2 := by
        unfold z
        split_ifs <;> first | ring1 | tauto
      simp_rw [he]
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
        sum_boole, sum_boole, sum_boole, h i hi, h j hj, sum_const, nsmul_eq_mul]
      by_cases hij : i = j
      · subst j
        simp only [and_self, h i hi, ↓reduceIte]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) #F) (sq_nonneg (1 - q))]
      · rw [ite_eq_right hij]
        linarith [h₂ i hi j hj hij]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- If empty-box indicators are pairwise nonpositively correlated and have the
same expectation, fewer than half the expected number `μ` of occupied boxes
occurs with probability at most `4/μ` when `μ > 0`. The count bound also
holds for zero mean. -/
theorem card_lt_half_occupied_le
    (h : ∀ i ∈ I, (#{x ∈ F | E i x} : ℝ) = #F * q)
    (h₂ : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (#{x ∈ F | E i x ∧ E j x} : ℝ) ≤ #F * q ^ 2)
    {μ : ℝ} (hμ : μ = #I * (1 - q)) :
    (#{x ∈ F | (#{i ∈ I | ¬ E i x} : ℝ) < μ / 2} : ℝ) * μ ≤ 4 * #F := by
  rcases le_or_gt μ 0 with hp | hp
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp).trans (by positivity)
  have hv := centered_empty_sum_sq_le F I E h h₂
  rw [← hμ] at hv
  have hb : (#{x ∈ F | (#{i ∈ I | ¬ E i x} : ℝ) < μ / 2} : ℝ) * (μ / 2) ^ 2 ≤
      (#F : ℝ) * μ := by
    refine le_trans ?_ hv
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sq_nonneg _))
    intro x hx
    have hc : (#{i ∈ I | E i x} : ℝ) + #{i ∈ I | ¬ E i x} = #I := by
      exact_mod_cast card_filter_add_card_filter_not (s := I) (fun i => E i x)
    exact pow_le_pow_left₀ (by positivity) (by linarith [(mem_filter.mp hx).2]) _
  apply le_of_mul_le_mul_right _ hp
  linarith

end Cslib.ForMathlib.Finset
