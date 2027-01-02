/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Ring.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Difference Representation Counts in Abelian Groups

This lightweight additive-combinatorics module defines the difference representation count
`R_A^-(x) = #{(a, b) ∈ A × A | a - b = x}` for a finite subset `A` of an arbitrary abelian group
`G` (without finiteness hypotheses on `G`), together with its basic `[AddCommGroup G]` interface:
boundary values (`diffRep_empty`, `diffRep_zero`, `diffRep_eq_zero_of_not_mem_sub`), negation
symmetry (`diffRep_neg`), double-sum fiberwise grouping (`sum_diffRep_mul_eq_double_sum`), and
total count (`sum_diffRep_eq_card_sq`).

## Main definitions

* `Cslib.Combinatorics.Additive.diffRep`: difference representation count
  `R_A^-(x) = #{(a, b) ∈ A × A | a - b = x}`.

## Main results

* `Cslib.Combinatorics.Additive.diffRep_eq_card`: defining cardinality formula for `diffRep`.
* `Cslib.Combinatorics.Additive.diffRep_empty`: empty set has zero difference representations.
* `Cslib.Combinatorics.Additive.diffRep_zero`: difference representations of `0` count `A`.
* `Cslib.Combinatorics.Additive.diffRep_neg`: negation symmetry `diffRep A (-x) = diffRep A x`.
* `Cslib.Combinatorics.Additive.diffRep_eq_zero_of_not_mem_sub`: support inside `A - A`.
* `Cslib.Combinatorics.Additive.sum_diffRep_mul_eq_double_sum`: grouping double sums over `A × A`
  by difference `x ∈ A - A`.
* `Cslib.Combinatorics.Additive.sum_diffRep_eq_card_sq`: `∑ x ∈ A - A, diffRep A x = A.card ^ 2`.

## References

* Extracted and adapted from
  `CslibFrontier/Foundations/Combinatorics/Additive/BalogSzemerediGowers.lean` by Edward Lockhart in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0, commit
  `578cc1ac6d93160f595193eb500b7db716de5e52`), where `diffRep`, `diffRep_neg`, and
  `sum_diffRep_eq_card_sq` originated as private helpers, and extended with `[AddCommGroup G]`
  interface lemmas for shared reuse across `BalogSzemerediGowers.lean` and
  `CslibFrontier/Foundations/Combinatorics/Additive/BogolyubovRuzsa/Sifting.lean`.
-/

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Difference representation count `R_A^-(x) = #{(a, b) ∈ A × A | a - b = x}`. -/
def diffRep (A : Finset G) (x : G) : ℕ :=
  ((A ×ˢ A).filter fun p => p.1 - p.2 = x).card

/-- Defining cardinality formula for `diffRep`. -/
theorem diffRep_eq_card (A : Finset G) (x : G) :
    diffRep A x = ((A ×ˢ A).filter fun p => p.1 - p.2 = x).card := by
  rfl

/-- Empty set has zero difference representations. -/
@[simp, scoped grind =]
theorem diffRep_empty (x : G) : diffRep (∅ : Finset G) x = 0 := by
  simp [diffRep_eq_card]

/-- Difference representations of `0` count elements of `A`. -/
@[simp, scoped grind =]
theorem diffRep_zero (A : Finset G) : diffRep A 0 = A.card := by
  rw [diffRep_eq_card]
  refine Finset.card_bij (fun p _ => p.1)
    (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun a ha => ⟨(a, a), ?_, rfl⟩)
  · have h1 := sub_eq_zero.mp (Finset.mem_filter.mp hp₁).2
    have h2 := sub_eq_zero.mp (Finset.mem_filter.mp hp₂).2
    exact Prod.ext h (h1.symm.trans (h.trans h2))
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, sub_self a⟩

/-- Negation symmetry of difference representation counts: `R_A^-(-x) = R_A^-(x)`. -/
@[simp, scoped grind =]
theorem diffRep_neg (A : Finset G) (x : G) : diffRep A (-x) = diffRep A x := by
  rw [diffRep_eq_card, diffRep_eq_card]
  exact card_equiv (.prodComm _ _) fun ⟨a, b⟩ => by
    simp only [mem_filter, mem_product, Equiv.prodComm_apply, Prod.swap_prod_mk,
      and_comm, ← neg_sub a b, neg_eq_iff_eq_neg]

/-- Elements outside `A - A` have zero difference representations. -/
theorem diffRep_eq_zero_of_not_mem_sub {A : Finset G} {x : G} (hx : x ∉ A - A) :
    diffRep A x = 0 := by
  rw [diffRep_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hsub
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  exact hx (Finset.mem_sub.mpr ⟨p.1, hp1, p.2, hp2, hsub⟩)

/-- Double sum of `f (a - b)` over `A × A` grouped by difference `x ∈ A - A`. -/
theorem sum_diffRep_mul_eq_double_sum {R : Type*} [Semiring R] (A : Finset G) (f : G → R) :
    ∑ x ∈ A - A, (diffRep A x : R) * f x = ∑ a ∈ A, ∑ b ∈ A, f (a - b) := by
  rw [← Finset.sum_product']
  have hmap : ∀ p ∈ A ×ˢ A, p.1 - p.2 ∈ A - A := fun p hp =>
    Finset.mem_sub.mpr ⟨p.1, (Finset.mem_product.mp hp).1, p.2, (Finset.mem_product.mp hp).2, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diffRep_eq_card, ← nsmul_eq_mul, ← Finset.sum_const]
  exact (Finset.sum_congr rfl fun p hp => congrArg f (Finset.mem_filter.mp hp).2).symm

/-- Difference representations sum to `|A|²`. -/
theorem sum_diffRep_eq_card_sq (A : Finset G) :
    ∑ x ∈ A - A, diffRep A x = A.card ^ 2 := by
  rw [sq, ← card_product, ← filter_true_of_mem (s := A ×ˢ A)
    (p := fun p : G × G => p.1 - p.2 ∈ A - A) (by simp +contextual [sub_mem_sub]),
    ← sum_card_fiberwise_eq_card_filter]
  simp_rw [diffRep_eq_card]

end Cslib.Combinatorics.Additive
