/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.CanonicalTree
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
public import CslibFrontier.Logics.Propositional.DNF.ModelCount
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Width of a term after independent random restriction

A restriction kills a term as soon as it fixes any literal to false.
Otherwise, the remaining distinct variables are precisely its free variables.

## Main results

* `rpProb_not_falsifiedBy` gives the exact survival probability of a consistent term.
* `rpProb_restricted_width_ge_le` bounds the probability of retaining a given width.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Lemma 4.19, p. 99.
-/

public section

namespace Cslib.Logic.PL.Term

open Cslib.BitString Finset

variable {n : ℕ} {t : Term (Fin n)}

private theorem rpProb_avoid (p : ℝ) (S : Finset (Fin n)) (x : BitString n) :
    rpProb p {ρ | ∀ i ∈ S, ρ i ≠ some (!x i)} = ((1 + p) / 2) ^ #S := by
  apply rpProb_forall_mem_eq_pow p S (fun i o => o ≠ some (!x i))
  intro i _
  cases hx : x i <;> simp [sum_filter, Fintype.sum_option, rpCoordWeight] <;> ring

/-- Each distinct variable of a consistent term contributes a factor of `(1 + p) / 2`
to the probability that the term is not falsified. -/
theorem rpProb_not_falsifiedBy (ht : t.consistent = true) (p : ℝ) :
    rpProb p {ρ | ¬ t.FalsifiedBy ρ} = ((1 + p) / 2) ^ t.varWidth := by
  let S := (t.map Prod.fst).toFinset
  obtain ⟨x, hx⟩ := consistent_iff_exists_eval.mp ht
  have h (ρ : PartialAssignment (Fin n)) :
      ¬ t.FalsifiedBy ρ ↔ ∀ i ∈ S, ρ i ≠ some (!x i) := by
    constructor
    · intro ha i hi he
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      rw [(eval_eq_true_iff x t).mp hx l hl] at he
      exact ha ⟨l, hl, he⟩
    · rintro ha ⟨l, hl, he⟩
      apply ha l.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))
      rwa [(eval_eq_true_iff x t).mp hx l hl]
  simp_rw [h]
  exact rpProb_avoid p S x

private theorem rpProb_not_falsifiedBy_le (t : Term (Fin n)) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    rpProb p {ρ | ¬ t.FalsifiedBy ρ} ≤ ((1 + p) / 2) ^ t.varWidth := by
  let S := (t.map Prod.fst).toFinset
  let x : BitString n := fun i => decide ((i, true) ∈ t)
  refine (rpProb_mono hp hp' ?_).trans_eq (rpProb_avoid p S x)
  intro ρ hρ
  refine mem_filter.mpr ⟨mem_univ _, fun i hi he => (mem_filter.mp hρ).2 ⟨(i, x i), ?_, he⟩⟩
  obtain ⟨⟨j, b⟩, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  by_cases h : (j, true) ∈ t
  · simp [x, h]
  · cases b
    · simpa [x, h] using hb
    · contradiction

/-- **Lemma 4.19** [O'Donnell][ODonnell2014]. For any term, retaining width
at least `w` has probability at most `(3/4)^w`. A falsified term has width zero.
Otherwise count distinct free variables, even if a variable occurs with both signs. -/
theorem rpProb_restricted_width_ge_le (t : Term (Fin n)) (w : ℕ) :
    rpProb (1 / 2) {ρ | w ≤ if t.FalsifiedBy ρ then 0 else #(t.freeVars ρ).toFinset} ≤
      (3 / 4 : ℝ) ^ w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [rpProb, sum_rpWeight]
  by_cases h : w ≤ t.varWidth
  · refine (rpProb_mono (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (T := {ρ | ¬ t.FalsifiedBy ρ}) ?_).trans ?_
    · intro ρ hρ
      refine mem_filter.mpr ⟨mem_univ _, fun he => ?_⟩
      exact hw.not_ge (by simpa only [ite_eq_left he] using (mem_filter.mp hρ).2)
    · refine (rpProb_not_falsifiedBy_le t (by norm_num) (by norm_num)).trans ?_
      rw [show (1 + 1 / 2) / 2 = (3 / 4 : ℝ) by norm_num]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  · rw [rpProb, sum_eq_zero]
    · exact pow_nonneg (by norm_num) _
    intro ρ hρ
    have hle : #(t.freeVars ρ).toFinset ≤ t.varWidth := by
      refine card_le_card fun i hi => ?_
      obtain ⟨b, hb, -⟩ := mem_freeVars.mp (List.mem_toFinset.mp hi)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i, b), hb, rfl⟩)
    exact (h ((mem_filter.mp hρ).2.trans (by split <;> simp [hle]))).elim

end Cslib.Logic.PL.Term
