/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Coding.SymmetricChannel
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MacWilliams
import CslibFrontier.Probability.PMF.Event

/-!
# Undetected errors on the symmetric channel

An error-detecting decoder accepts a received word in the code and otherwise
declares an erasure. For a linear code, an undetected error occurs precisely
when the added noise is a nonzero codeword. Its probability can be evaluated
from the homogeneous weight enumerator.
-/

public section

namespace Cslib.Code

open Finset Cslib.Probability MacWilliamsGleason

/-- Accept the received word if it is a codeword, or declare an erasure. -/
def detectCodeword {X : Type*} (C : Set X) [DecidablePred (· ∈ C)] (y : X) : Option X :=
  if y ∈ C then some y else none

/-- The error-detecting decoder accepts a word with exactly the code's membership test. -/
theorem detectCodeword_eq_some_iff {X : Type*} {C : Set X} [DecidablePred (· ∈ C)] {x y : X} :
    detectCodeword C y = some x ↔ y ∈ C ∧ y = x := by
  by_cases hy : y ∈ C <;> simp [detectCodeword, hy]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} {p : ℝ}

/-- Roth's misdetection formula [Roth2006], Chapter 4, Problem 4.20, pp. 125–126,
for each transmitted codeword. The sum is the evaluated homogeneous weight
enumerator, and the subtracted term is the probability of receiving the sent word. -/
theorem qarySymmetric_toOuterMeasure_undetected_eq_weightCount
    (hp : p ∈ Set.Icc 0 1) (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    (c : Fin n → F) (hc : c ∈ C) :
    ((PMF.pi (qarySymmetric hp ∘ c)).toOuterMeasure
      {y | ∃ x ≠ c, detectCodeword (C : Set _) y = some x}).toReal =
      (∑ w ∈ range (n + 1), (weightCount C w : ℝ) * (1 - p) ^ (n - w) *
        (p / (Fintype.card F - 1 : ℝ)) ^ w) - (1 - p) ^ n := by
  classical
  rw [qarySymmetric_toOuterMeasure]
  change ((PMF.pi fun _ : Fin n => qaryNoise hp).toOuterMeasure
    {e | ∃ x ≠ c, detectCodeword (C : Set _) (c + e) = some x}).toReal = _
  have hevent : {e : Fin n → F | ∃ x ≠ c, detectCodeword (C : Set _) (c + e) = some x} =
      {e | e ∈ C ∧ e ≠ 0} := by
    ext e
    simp only [Set.mem_ofPred_eq, detectCodeword_eq_some_iff]
    constructor
    · rintro ⟨_, hne, he, rfl⟩
      exact ⟨(C.add_mem_iff_right hc).mp he, fun h => hne (by rw [h, add_zero])⟩
    · rintro ⟨he, hne⟩
      refine ⟨c + e, fun h => hne (add_left_cancel (h.trans (add_zero c).symm)), ?_, rfl⟩
      exact C.add_mem hc he
  rw [hevent, PMF.toOuterMeasure_apply_toReal]
  simp only [Set.mem_ofPred_eq]
  have hsum :
      (∑ e : Fin n → F, @ite ℝ (e ∈ C ∧ e ≠ 0) (Classical.propDecidable _)
        ((PMF.pi fun _ : Fin n => qaryNoise hp) e).toReal 0) =
        ∑ e ∈ univ.filter (fun e : Fin n → F => e ∈ C ∧ e ≠ 0),
          ((PMF.pi fun _ : Fin n => qaryNoise hp) e).toReal := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : e ∈ C ∧ e ≠ 0 <;> simp [h]
  rw [hsum]
  let a : ℝ := p / (Fintype.card F - 1)
  let mass (e : Fin n → F) := (1 - p) ^ (n - hammingNorm e) * a ^ hammingNorm e
  have hmass (e : Fin n → F) :
      ((PMF.pi fun _ : Fin n => qaryNoise hp) e).toReal = mass e := by
    rw [qaryNoise_mass, Fintype.card_fin, mul_comm]
  simp only [hmass]
  have h0 : (0 : Fin n → F) ∈ univ.filter (· ∈ C) := mem_filter.mpr ⟨mem_univ _, C.zero_mem⟩
  have hfilter : (univ.filter fun e : Fin n → F => e ∈ C ∧ e ≠ 0) =
      (univ.filter (· ∈ C)).erase 0 := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_comm]
  rw [hfilter, sum_erase_eq_sub h0]
  have hmass0 : mass 0 = (1 - p) ^ n := by
    simp only [mass, hammingNorm_zero, Nat.sub_zero, pow_zero, mul_one]
  rw [hmass0]
  congr 1
  rw [← sum_fiberwise_of_maps_to (g := hammingNorm) (t := range (n + 1))
    (fun e _ => mem_range.mpr (Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using
      (hammingNorm_le_card_fintype (x := e)))))]
  refine sum_congr rfl fun w _ => ?_
  rw [filter_filter, sum_congr (g := fun _ => (1 - p) ^ (n - w) * a ^ w) rfl (fun e he => by
    simp only [mass, (mem_filter.mp he).2.2]), sum_const, nsmul_eq_mul, mul_assoc]
  rfl

end Cslib.Code
