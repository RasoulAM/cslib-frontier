/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Code.Concatenation
import CslibFrontier.Foundations.Data.Code.LinearConcatenation
import Mathlib.FieldTheory.Finiteness
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey

/-!
# Tuple and parity powers of words

Exercise 2.18(1–2, 4–5) of [GuruswamiRudraSudan2025]. Tuple powering preserves message
cardinality over an alphabet of tuples. It need not give a linear code over the extension
field (the proposed dimension need not be integral). Parity powering is binary linear.
-/

public section

namespace Cslib.Code

open Finset

variable {ι α : Type*} {m : ℕ}

/-- Read the word on each ordered tuple of coordinates, allowing repetition. -/
def tuplePower (m : ℕ) (x : ι → α) (s : Fin m → ι) : Fin m → α := x ∘ s

theorem tuplePower_injective (hm : 0 < m) : Function.Injective (tuplePower (ι := ι) (α := α) m) :=
  fun _ _ h => funext fun i => congrFun (congrFun h (fun _ => i)) ⟨0, hm⟩

variable [Fintype ι]

/-- Replacing each symbol by a distinct block preserves cardinality and cannot
decrease distance. The target alphabet need not be a field. -/
theorem exists_block_expansion (β : Type*) [Fintype β] [DecidableEq β] [Fintype α]
    [DecidableEq α] (h : Fintype.card α = Fintype.card β ^ m) {C : Set (ι → α)}
    {d : ℕ} (hd : (d : ℕ∞) ≤ minDist C) :
    ∃ D : Set (ι × Fin m → β), D.ncard = C.ncard ∧ (d : ℕ∞) ≤ minDist D := by
  let e : α ≃ (Fin m → β) := Fintype.equivOfCardEq (by simp [h])
  refine ⟨concat e '' C, Set.ncard_image_of_injective C (concat_injective e.injective), ?_⟩
  simpa using le_minDist_image_concat hd (inner := e) (dIn := 1)
    (fun _ _ hn => hammingDist_pos.mpr (e.injective.ne hn))

/-- Expanding a field extension in a basis multiplies dimension by the extension degree
and preserves the outer distance lower bound. -/
theorem exists_linear_block_expansion (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (h : Fintype.card E = Fintype.card F ^ m) (C : Submodule E (ι → E))
    {d : ℕ} (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → E))) :
    ∃ D : Submodule F (ι × Fin m → F), Module.finrank F D = m * Module.finrank E C ∧
      (d : ℕ∞) ≤ minDist (D : Set (ι × Fin m → F)) := by
  have hm : Module.finrank F E = m :=
    Nat.pow_right_injective Fintype.one_lt_card
      ((Module.card_eq_pow_finrank (K := F) (V := E)).symm.trans h)
  let e := (Module.finBasisOfFinrankEq F E hm).equivFun
  refine ⟨linearConcatCode (fun _ => e.toLinearMap) C, ?_, ?_⟩
  · rw [finrank_linearConcatCode (fun _ => e.injective), hm]
  · change (d : ℕ∞) ≤ minDist (concat e '' (C : Set (ι → E)))
    simpa using le_minDist_image_concat hd (inner := e) (dIn := 1)
      (fun _ _ hn => hammingDist_pos.mpr (e.injective.ne hn))

/-- A tuple agrees precisely when every one of its entries belongs to the agreement set. -/
theorem hammingDist_tuplePower [DecidableEq α] (m : ℕ) (x y : ι → α) :
    hammingDist (tuplePower m x) (tuplePower m y) =
      Fintype.card ι ^ m - (Fintype.card ι - hammingDist x y) ^ m := by
  let e : {s : Fin m → ι // tuplePower m x s = tuplePower m y s} ≃
      (Fin m → {i // x i = y i}) :=
    { toFun := fun s j => ⟨s.val j, congrFun s.property j⟩
      invFun := fun v => ⟨fun j => (v j).val, funext fun j => (v j).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_subtype, Fintype.card_fin] at he
  have h := card_filter_eq_add_hammingDist (tuplePower m x) (tuplePower m y)
  rw [he, Fintype.card_fun, Fintype.card_fin] at h
  rw [← Nat.eq_sub_of_add_eq (card_filter_eq_add_hammingDist x y)]
  omega

/-- Binary parity of a word on each ordered tuple. -/
def parityPower (ι : Type*) (m : ℕ) : (ι → ZMod 2) →ₗ[ZMod 2] ((Fin m → ι) → ZMod 2) where
  toFun x s := ∑ j, x (s j)
  map_add' _ _ := funext fun _ => sum_add_distrib
  map_smul' a _ := funext fun _ => (Finset.mul_sum _ _ a).symm

omit [Fintype ι] in
theorem parityPower_injective (hm : Odd m) : Function.Injective (parityPower ι m) := by
  have h (x : ι → ZMod 2) (i : ι) : parityPower ι m x (fun _ => i) = x i := by
    change ∑ _ : Fin m, x i = x i
    obtain ⟨k, rfl⟩ := hm
    simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]
  intro x y he
  exact funext fun i => (h x i).symm.trans ((congrFun he _).trans (h y i))

private theorem sum_sign_eq_card_sub_twice_weight (x : ι → ZMod 2) :
    ∑ i, (-1 : ℤ) ^ (x i).val = Fintype.card ι - 2 * (hammingNorm x : ℤ) := by
  have h : ∀ b : ZMod 2, (-1 : ℤ) ^ b.val = 1 - 2 * (if b ≠ 0 then 1 else 0) := by decide
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rfl

/-- The signed weight imbalance is raised to the power `m`. -/
theorem hammingNorm_parityPower (m : ℕ) (x : ι → ZMod 2) :
    (Fintype.card ι : ℤ) ^ m - 2 * hammingNorm (parityPower ι m x) =
      ((Fintype.card ι : ℤ) - 2 * hammingNorm x) ^ m := by
  have h := sum_sign_eq_card_sub_twice_weight (parityPower ι m x)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
  rw [← h, ← sum_sign_eq_card_sub_twice_weight x,
    ← show ∏ _ : Fin m, ∑ i, (-1 : ℤ) ^ (x i).val = (∑ i, (-1 : ℤ) ^ (x i).val) ^ m by simp,
    prod_univ_sum]
  exact sum_congr rfl fun s _ => ZMod.neg_one_pow_val_sum univ (fun j => x (s j))

/-- Odd powers preserve the ordering of distances. In particular a minimum-distance
pair in the input remains a minimum-distance pair. -/
theorem hammingDist_parityPower_le_iff (hm : Odd m) (x y u v : ι → ZMod 2) :
    hammingDist (parityPower ι m x) (parityPower ι m y) ≤
      hammingDist (parityPower ι m u) (parityPower ι m v) ↔ hammingDist x y ≤ hammingDist u v := by
  simp only [hammingDist_eq_hammingNorm, ← map_neg, ← map_add]
  have h₁ := hammingNorm_parityPower m (-x + y)
  have h₂ := hammingNorm_parityPower m (-u + v)
  have h := hm.pow_le_pow (a := (Fintype.card ι : ℤ) - 2 * hammingNorm (-u + v))
    (b := (Fintype.card ι : ℤ) - 2 * hammingNorm (-x + y))
  omega

/-- The tuple power preserves cardinality and has the distance obtained by counting
all tuples outside the agreement set of a closest pair. -/
theorem tuplePower_parameters [DecidableEq α] (hm : 0 < m) {C : Set (ι → α)}
    {d : ℕ} (hd : minDist C = d) :
    (tuplePower m '' C).ncard = C.ncard ∧
    minDist (tuplePower m '' C) = ↑(Fintype.card ι ^ m - (Fintype.card ι - d) ^ m) := by
  have hc : C.Nontrivial := Set.not_subsingleton_iff.mp fun h =>
    ENat.natCast_ne_top d (hd.symm.trans (minDist_eq_top_iff.mpr h))
  obtain ⟨x, hx, y, hy, hn, hxy⟩ := exists_hammingDist_eq_minDist hc
  have he := Nat.cast_injective (R := ℕ∞) (hxy.trans hd)
  refine ⟨Set.ncard_image_of_injective _ (tuplePower_injective hm), le_antisymm ?_
    (le_minDist_iff.mpr ?_)⟩
  · rw [← he, ← hammingDist_tuplePower]
    exact minDist_le_hammingDist (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
      ((tuplePower_injective hm).ne hn)
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    have hu' := minDist_le_hammingDist hu hv (fun h => huv (congrArg (tuplePower m) h))
    rw [hd, Nat.cast_le] at hu'
    rw [hammingDist_tuplePower, Nat.cast_le]
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_left (Nat.sub_le_sub_left hu' _) _) _

/-- The odd parity power preserves dimension. Its distance satisfies the signed
power identity even when the input relative distance exceeds one half. -/
theorem parityPower_parameters (hm : Odd m) (C : Submodule (ZMod 2) (ι → ZMod 2))
    {d : ℕ}
    (hd : minDist (C : Set (ι → ZMod 2)) = d) :
    let D := C.map (parityPower ι m)
    Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) C ∧
    ∃ t : ℕ, minDist (D : Set ((Fin m → ι) → ZMod 2)) = t ∧
      (Fintype.card ι : ℤ) ^ m - 2 * t = ((Fintype.card ι : ℤ) - 2 * d) ^ m := by
  have hc : (C : Set (ι → ZMod 2)).Nontrivial := Set.not_subsingleton_iff.mp fun h =>
    ENat.natCast_ne_top d (hd.symm.trans (minDist_eq_top_iff.mpr h))
  obtain ⟨x, hx, y, hy, hn, hxy⟩ := exists_hammingDist_eq_minDist hc
  have he := Nat.cast_injective (R := ℕ∞) (hxy.trans hd)
  refine ⟨(Submodule.equivMapOfInjective _ (parityPower_injective hm) C).finrank_eq.symm,
    hammingDist (parityPower ι m x) (parityPower ι m y), le_antisymm ?_ (le_minDist_iff.mpr ?_), ?_⟩
  · exact minDist_le_hammingDist ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ((parityPower_injective hm).ne hn)
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    rw [Nat.cast_le, hammingDist_parityPower_le_iff hm, he]
    exact Nat.cast_le.mp (hd.ge.trans (minDist_le_hammingDist hu hv
      (fun h => huv (congrArg (parityPower ι m) h))))
  · rw [← he, hammingDist_eq_hammingNorm, ← map_neg, ← map_add, hammingDist_eq_hammingNorm]
    exact hammingNorm_parityPower m _

end Cslib.Code
