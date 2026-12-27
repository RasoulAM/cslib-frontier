/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Restriction
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
import Mathlib.Tactic.Ring

/-!
# Composition of independent random restrictions

The first step of [O'Donnell, Lemma 4.28][ODonnell2014] converts a sequence
of independent restrictions to one restriction. A bit stays free precisely
when both restrictions leave it free.

## Main results

* `rpProb_comp` computes the mass of an event under successive restrictions.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §4.5, p. 104.
-/

public section

namespace Cslib.BitString

open Finset

variable {n : ℕ}

private theorem rpWeight_comp (p q : ℝ) (σ : PartialAssignment (Fin n)) :
    rpWeight (p * q) σ = ∑ ρ : PartialAssignment (Fin n),
      ∑ θ : PartialAssignment (Fin n), if ρ.comp θ = σ then rpWeight p ρ * rpWeight q θ else 0 := by
  let g (i : Fin n) (a b : Option Bool) :=
    if a.or b = σ i then rpCoordWeight p a * rpCoordWeight q b else 0
  have hg (i) : rpCoordWeight (p * q) (σ i) = ∑ a, ∑ b, g i a b := by
    unfold g
    cases σ i with
    | none => simp [Fintype.sum_option, rpCoordWeight]
    | some b =>
      cases b <;> simp [Fintype.sum_option, rpCoordWeight] <;> ring
  rw [rpWeight, prod_congr rfl fun i _ => hg i, Fintype.prod_sum]
  refine sum_congr rfl fun ρ _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun θ _ => ?_
  split_ifs with h
  · rw [rpWeight, rpWeight, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => ite_eq_left (congrFun h i)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- The event `E` under a product restriction of free probability `p q`
has the same mass as applying two independent restrictions in succession.
This is a polynomial identity, so neither parameter needs a range bound. -/
theorem rpProb_comp (p q : ℝ) (E : Finset (PartialAssignment (Fin n))) :
    rpProb (p * q) E = ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ *
      rpProb q {θ | ρ.comp θ ∈ E} := by
  rw [rpProb]
  simp_rw [rpWeight_comp p q]
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [sum_comm, rpProb, sum_filter, mul_sum]
  simp only [sum_ite_eq, mul_ite, mul_zero]

end Cslib.BitString
