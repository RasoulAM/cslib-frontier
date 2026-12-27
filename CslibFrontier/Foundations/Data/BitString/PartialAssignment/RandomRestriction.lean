/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Product `p`-random restrictions on partial assignments

This module defines the product `p`-random restriction distribution `R_p` on
`PartialAssignment (Fin n)`: each coordinate is independently left free (`none`) with probability
`p`, or fixed to `false` or `true` each with probability `(1 - p) / 2`.

## Main definitions

* `Cslib.BitString.rpCoordWeight`: single-coordinate weight under `R_p`.
* `Cslib.BitString.rpWeight`: product weight of a partial assignment `ρ`.
* `Cslib.BitString.rpProb`: total `R_p`-probability mass of a finite set of partial assignments.

## Main results

* `Cslib.BitString.rpCoordWeight_nonneg`, `Cslib.BitString.sum_rpCoordWeight`: nonnegativity and
  unit-sum normalization of single-coordinate weights.
* `Cslib.BitString.rpWeight_eq_pow`, `Cslib.BitString.rpWeight_ratio`: dependence on the
  number of free coordinates and the weight ratio when fixing coordinates.
* `Cslib.BitString.rpWeight_nonneg`, `Cslib.BitString.sum_rpWeight`: nonnegativity and unit-sum
  normalization of `rpWeight p` over `PartialAssignment (Fin n)`.
* `Cslib.BitString.rpProb_nonneg`, `Cslib.BitString.rpProb_mono`: basic probability properties of
  `rpProb`.
* `Cslib.BitString.rpProb_le_mul_of_assign`: comparison of event masses by fixing a common
  set of free coordinates.
* `Cslib.BitString.rpWeight_eq_mul_update_some`: ratio identity for fixing a free coordinate.
* `Cslib.BitString.sum_rpWeight_mul_pow_card_inter_free`: generating function for the number
  of free coordinates in a given set.
* `Cslib.BitString.rpProb_forall_mem_eq_pow`: joint probability of independent tests.
* `Cslib.BitString.rpProb_all_free_eq_pow`: under `R_p`, the probability that every coordinate in
  `T` stays free equals `p ^ #T`.
* `Cslib.BitString.sum_rpWeight_mul_comp_embedding`: marginalization of `rpWeight p` along an
  embedding `emb : ι ↪ Fin n`.
-/

public section

namespace Cslib.BitString

open Finset Function

/-- Single-coordinate weight of the `p`-random restriction distribution `R_p`: `none` gets weight
`p` and each constant `some b` gets weight `(1 - p) / 2`. -/
@[expose] noncomputable def rpCoordWeight (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

/-- Product weight of a partial assignment `ρ` under `R_p`. -/
@[expose] noncomputable def rpWeight {n : ℕ} (p : ℝ) (ρ : PartialAssignment (Fin n)) : ℝ :=
  ∏ i : Fin n, rpCoordWeight p (ρ i)

/-- Total `R_p`-probability mass of a finite set `S` of partial assignments. -/
@[expose] noncomputable def rpProb {n : ℕ} (p : ℝ) (S : Finset (PartialAssignment (Fin n))) : ℝ :=
  ∑ ρ ∈ S, rpWeight p ρ

section Properties

variable {n : ℕ}

theorem rpCoordWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (o : Option Bool) :
    0 ≤ rpCoordWeight p o := by
  cases o <;> simp [rpCoordWeight] <;> linarith

/-- The single-coordinate weights `rpCoordWeight p` sum to `1` over `Option Bool`. -/
theorem sum_rpCoordWeight (p : ℝ) : ∑ o : Option Bool, rpCoordWeight p o = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  dsimp only [rpCoordWeight]
  ring

theorem rpWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : PartialAssignment (Fin n)) :
    0 ≤ rpWeight p ρ :=
  Finset.prod_nonneg fun i _ => rpCoordWeight_nonneg hp0 hp1 (ρ i)

theorem rpProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (PartialAssignment (Fin n))) :
    0 ≤ rpProb p S :=
  Finset.sum_nonneg fun ρ _ => rpWeight_nonneg hp0 hp1 ρ

theorem rpProb_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S T : Finset (PartialAssignment (Fin n))} (hST : S ⊆ T) :
    rpProb p S ≤ rpProb p T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun ρ _ _ => rpWeight_nonneg hp0 hp1 ρ

/-- The weights `rpWeight p ρ` sum to `1` over all partial assignments
`PartialAssignment (Fin n)`. -/
theorem sum_rpWeight (p : ℝ) :
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ = 1 := by
  calc ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ
      = ∑ ρ : Fin n → Option Bool, ∏ i : Fin n, rpCoordWeight p (ρ i) := rfl
    _ = ∏ i : Fin n, ∑ o : Option Bool, rpCoordWeight p o :=
        (Fintype.prod_sum (fun (_ : Fin n) (o : Option Bool) => rpCoordWeight p o)).symm
    _ = ∏ _ : Fin n, (1 : ℝ) := Finset.prod_congr rfl fun _ _ => sum_rpCoordWeight p
    _ = 1 := Finset.prod_const_one

/-- The product weight depends only on the number of free coordinates. -/
theorem rpWeight_eq_pow (p : ℝ) (ρ : PartialAssignment (Fin n)) :
    rpWeight p ρ = p ^ #ρ.free * ((1 - p) / 2) ^ (n - #ρ.free) := by
  have h (i : Fin n) : rpCoordWeight p (ρ i) = if ρ i = none then p else (1 - p) / 2 := by
    cases ρ i <;> simp [rpCoordWeight]
  simp only [rpWeight, h, prod_ite, prod_const, PartialAssignment.free]
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => ρ i = none)
  rw [card_univ, Fintype.card_fin] at hc
  rw [← Nat.sub_eq_of_eq_add' hc.symm]

/-- When `ρ` has `s` more free coordinates than `θ`, their weights differ by a factor
of `(2p/(1-p))^s`. Neither restriction needs to extend the other. -/
theorem rpWeight_ratio {ρ θ : PartialAssignment (Fin n)} {p : ℝ} {s : ℕ} (hp : p ≠ 1)
    (h : #ρ.free = #θ.free + s) :
    rpWeight p ρ = (2 * p / (1 - p)) ^ s * rpWeight p θ := by
  have hn : #ρ.free ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [rpWeight_eq_pow, rpWeight_eq_pow, h, show n - #θ.free = n - (#θ.free + s) + s by omega,
    pow_add, pow_add]
  simp only [div_pow, mul_pow]
  have ht : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  field_simp

/-- If all restrictions in `A` leave `S` free and fixing `S` to `a` sends them
into `B`, the mass of `A` is bounded by the mass of `B` times the weight ratio.
Freeing `S` recovers the original restriction, so no multiplicity factor is needed. -/
theorem rpProb_le_mul_of_assign {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    {A B : Finset (PartialAssignment (Fin n))} (S : Finset (Fin n)) (a : BitString n)
    (hfree : ∀ ρ ∈ A, S ⊆ ρ.free) (hmap : ∀ ρ ∈ A, ρ.assign S a ∈ B) :
    rpProb p A ≤ (2 * p / (1 - p)) ^ #S * rpProb p B := by
  let f := fun ρ : PartialAssignment (Fin n) => ρ.assign S a
  have hinj : Set.InjOn f ↑A := by
    intro ρ hρ θ hθ he
    have h := congrArg (fun τ : PartialAssignment (Fin n) => τ.unassign (∅ ∪ S)) he
    simpa only [f, PartialAssignment.unassign_union_assign (hfree ρ hρ),
      PartialAssignment.unassign_union_assign (hfree θ hθ), PartialAssignment.unassign_empty]
      using h
  have hsum : rpProb p A = (2 * p / (1 - p)) ^ #S * rpProb p (A.image f) := by
    rw [rpProb, rpProb, sum_image hinj, mul_sum]
    refine sum_congr rfl fun ρ hρ => rpWeight_ratio hp'.ne ?_
    rw [PartialAssignment.free_assign, card_sdiff_add_card_eq_card (hfree ρ hρ)]
  rw [hsum]
  exact mul_le_mul_of_nonneg_left (rpProb_mono hp hp'.le (image_subset_iff.mpr hmap))
    (pow_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)) _)

/-- When `ρ i = none` and `p ≠ 1`,
`rpWeight p ρ = (2 * p / (1 - p)) * rpWeight p (update ρ i (some b))`. -/
theorem rpWeight_eq_mul_update_some {p : ℝ} (hp1 : p ≠ 1)
    {ρ : PartialAssignment (Fin n)} {i : Fin n} (hi : ρ i = none) (b : Bool) :
    rpWeight p ρ = (2 * p / (1 - p)) * rpWeight p (update ρ i (some b)) := by
  simpa only [pow_one] using rpWeight_ratio (ρ := ρ) (θ := update ρ i (some b))
    (s := 1) hp1 (by rw [PartialAssignment.free_update, card_erase_add_one
      (PartialAssignment.mem_free.mpr hi)])

/-- Probability generating function of the number of coordinates in `U` left free
by an independent restriction. The polynomial identity holds for all real `p` and `t`. -/
theorem sum_rpWeight_mul_pow_card_inter_free (p t : ℝ) (U : Finset (Fin n)) :
    ∑ ρ, rpWeight p ρ * t ^ #(U ∩ ρ.free) = (1 - p + p * t) ^ #U := by
  let g := fun (i : Fin n) (o : Option Bool) =>
    rpCoordWeight p o * (if i ∈ U ∧ o = none then t else 1)
  have hw (ρ : PartialAssignment (Fin n)) :
      rpWeight p ρ * t ^ #(U ∩ ρ.free) = ∏ i, g i (ρ i) := by
    simp only [g, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one, rpWeight]
    rw [show U ∩ ρ.free = univ.filter (fun i => i ∈ U ∧ ρ i = none) by ext; simp]
  have hg (i : Fin n) : ∑ o, g i o = if i ∈ U then 1 - p + p * t else 1 := by
    by_cases hi : i ∈ U
    · simp [g, hi, Fintype.sum_option, rpCoordWeight]
      ring
    · simpa [g, hi] using sum_rpCoordWeight p
  rw [sum_congr rfl fun ρ _ => hw ρ, ← Fintype.prod_sum g]
  simp only [hg, prod_ite, prod_const, one_pow, mul_one, filter_mem_eq_inter, univ_inter]

/-- Independent coordinate tests of common success probability `q` succeed together
on `T` with probability `q ^ #T`. -/
theorem rpProb_forall_mem_eq_pow (p : ℝ) (T : Finset (Fin n))
    (P : Fin n → Option Bool → Prop) [∀ i, DecidablePred (P i)] {q : ℝ}
    (hq : ∀ i ∈ T, ∑ o with P i o, rpCoordWeight p o = q) :
    rpProb p {ρ | ∀ i ∈ T, P i (ρ i)} = q ^ #T := by
  let g := fun (i : Fin n) (o : Option Bool) =>
    if i ∈ T → P i o then rpCoordWeight p o else 0
  have hw (ρ : PartialAssignment (Fin n)) :
      (if ∀ i ∈ T, P i (ρ i) then rpWeight p ρ else 0) = ∏ i, g i (ρ i) := by
    split_ifs with ha
    · exact prod_congr rfl fun i _ => (ite_eq_left (ha i)).symm
    · push Not at ha
      obtain ⟨i, hi, he⟩ := ha
      exact (prod_eq_zero (mem_univ i) (by simp [g, hi, he])).symm
  have hg (i : Fin n) : ∑ o, g i o = if i ∈ T then q else 1 := by
    by_cases hi : i ∈ T
    · simpa [g, hi, sum_filter] using hq i hi
    · simpa [g, hi] using sum_rpCoordWeight p
  rw [rpProb, sum_filter, sum_congr rfl fun ρ _ => hw ρ, ← Fintype.prod_sum g]
  simp only [hg, prod_ite, prod_const, one_pow, mul_one, filter_mem_eq_inter, univ_inter]

/-- Under `R_p`, the probability that every coordinate in `T` stays free (`none`) is `p ^ #T`. -/
theorem rpProb_all_free_eq_pow (p : ℝ) (T : Finset (Fin n)) :
    rpProb p (univ.filter fun ρ => ∀ i ∈ T, ρ i = none) = p ^ T.card := by
  apply rpProb_forall_mem_eq_pow p T (fun _ o => o = none)
  intro i _
  simp [sum_filter, rpCoordWeight]

/-- Marginalizing `rpWeight p` over coordinates outside the image of an injection
`emb : ι ↪ Fin n`: the `R_p`-weighted sum of `g (ρ ∘ emb)` equals the product-weighted sum over
`ι → Option Bool`. -/
theorem sum_rpWeight_mul_comp_embedding {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (emb : ι ↪ Fin n) (g : (ι → Option Bool) → ℝ) :
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * g (ρ ∘ emb) =
      ∑ q : ι → Option Bool, (∏ j : ι, rpCoordWeight p (q j)) * g q := by
  classical
  let eRange : ι ≃ {i : Fin n // i ∈ Set.range emb} := Equiv.ofInjective emb emb.injective
  let e : PartialAssignment (Fin n) ≃
      (ι → Option Bool) × ({i : Fin n // i ∉ Set.range emb} → Option Bool) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range emb) fun _ => Option Bool).trans
      ((eRange.symm.arrowCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
  have hfactor (ρ : PartialAssignment (Fin n)) :
      rpWeight p ρ * g (ρ ∘ emb) =
        ((∏ j : ι, rpCoordWeight p ((e ρ).1 j)) * g (e ρ).1) *
          (∏ k : {i : Fin n // i ∉ Set.range emb}, rpCoordWeight p ((e ρ).2 k)) := by
    have hprod : rpWeight p ρ =
        (∏ j : ι, rpCoordWeight p (ρ (emb j))) *
          (∏ k : {i : Fin n // i ∉ Set.range emb}, rpCoordWeight p (ρ k.val)) := by
      unfold rpWeight
      rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range emb)
          (fun i => rpCoordWeight p (ρ i)),
        ← Fintype.prod_equiv eRange (fun j => rpCoordWeight p (ρ (emb j)))
          (fun x => rpCoordWeight p (ρ x.val)) (fun _ => rfl)]
    rw [hprod]
    change ((∏ j : ι, rpCoordWeight p (ρ (emb j))) *
        ∏ k : {i : Fin n // i ∉ Set.range emb}, rpCoordWeight p (ρ k.val)) * g (ρ ∘ emb) =
      ((∏ j : ι, rpCoordWeight p (ρ (emb j))) * g (ρ ∘ emb)) *
        ∏ k : {i : Fin n // i ∉ Set.range emb}, rpCoordWeight p (ρ k.val)
    ring
  rw [Fintype.sum_equiv e _
      (fun x => ((∏ j : ι, rpCoordWeight p (x.1 j)) * g x.1) *
        (∏ k : {i : Fin n // i ∉ Set.range emb}, rpCoordWeight p (x.2 k))) hfactor,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only
  rw [← Finset.mul_sum,
    ← Fintype.prod_sum (fun (_ : {i : Fin n // i ∉ Set.range emb}) (o : Option Bool) =>
      rpCoordWeight p o),
    Finset.prod_congr rfl (fun _ _ => sum_rpCoordWeight p), Finset.prod_const_one, mul_one]

end Properties

end Cslib.BitString
