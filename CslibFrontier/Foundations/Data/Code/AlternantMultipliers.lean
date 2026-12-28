/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.AlternantCode
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS
public import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Foundations.Data.Code.BallVolume

/-!
# Choosing multipliers for alternant codes

[Roth2006], Problems 5.28 and 5.29. With fixed locators, multipliers can make the
minimum distance equal to the design distance or avoid all short nonzero words.
The counting argument determines the multipliers at a set of check positions
from the remaining multipliers and a surviving codeword.

## Main results

* `Cslib.Code.exists_minDist_alternantCode_eq`: multipliers attaining the designed distance.
* `Cslib.Code.card_mem_alternantCode_le`: multiplicity of a fixed nonzero word.
* `Cslib.Code.exists_le_minDist_alternantCode_of_ball_card_le`: the finite alternant GV bound.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problems 5.28–5.29, pp. 175–176][Roth2006]
-/

public section

namespace Cslib.Code

open Finset

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable {n D : ℕ} {α : Fin n → E}

private theorem mem_alternantCode_iff_mul_mem {v : Fin n → E} {x : Fin n → F} :
    x ∈ alternantCode F α v D ↔
      (fun i => algebraMap F E (x i) * v i) ∈ parityCheckCode (grsParityCheck α 1 (D - 1)) := by
  rw [alternantCode, mem_subfieldSubcode, mem_parityCheckCode_grsParityCheck,
    mem_parityCheckCode_grsParityCheck]
  simp only [Pi.mul_apply, Pi.one_apply, mul_one]

variable [DecidableEq F]

/-- With any distinct locators, some nonzero column multipliers give an alternant
code whose minimum distance is exactly its designed distance [Roth2006], Problem 5.28. -/
theorem exists_minDist_alternantCode_eq (hα : Function.Injective α) (hD : 1 ≤ D) (hDn : D ≤ n) :
    ∃ v : Fin n → Eˣ,
      minDist (alternantCode F α (fun i => (v i : E)) D : Set (Fin n → F)) = D := by
  classical
  let C := parityCheckCode (grsParityCheck α 1 (D - 1))
  have hd : minDist (C : Set (Fin n → E)) = (D : ℕ∞) := by
    have h := (finrank_minDist_parityCheckCode_grsParityCheck
      (k := n - (D - 1)) (v := (1 : Fin n → E)) (by omega) (by omega) hα
      (fun _ => one_ne_zero)).2
    rwa [show n - (n - (D - 1)) = D - 1 by omega, Nat.sub_add_cancel hD] at h
  have hC : (C : Set (Fin n → E)).Nontrivial := by
    rw [← Set.not_subsingleton_iff, ← minDist_eq_top_iff, hd]
    exact ENat.natCast_ne_top D
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_hammingDist_eq_minDist hC
  let w := -x + y
  have hw : w ∈ C := C.add_mem (C.neg_mem hx) hy
  have hwt : hammingNorm w = D := by
    rw [hd, hammingDist_eq_hammingNorm] at hdist
    exact Nat.cast_injective (R := ℕ∞) hdist
  let v (i : Fin n) : Eˣ := if h : w i = 0 then 1 else Units.mk0 (w i) h
  let u (i : Fin n) : F := if w i = 0 then 0 else 1
  have hu : u ∈ alternantCode F α (fun i => (v i : E)) D := by
    apply mem_alternantCode_iff_mul_mem.mpr
    convert hw using 1
    funext i
    by_cases hi : w i = 0 <;> simp [u, v, hi]
  have huwt : hammingNorm u = D := by
    rw [← hwt, hammingNorm, hammingNorm]
    congr 1
    ext i
    simp [u]
  have hu0 : u ≠ 0 := hammingNorm_ne_zero_iff.mp (huwt ▸ (by omega : D ≠ 0))
  refine ⟨v, le_antisymm ?_ (le_minDist_alternantCode hα fun i => (v i).ne_zero)⟩
  have h := (le_minDist_iff_hammingNorm _).mp le_rfl u hu hu0
  rwa [huwt] at h

omit [DecidableEq F] in
private theorem multiplier_eq_of_eq_off_support (hα : Function.Injective α) (hD : 1 ≤ D)
    (hDn : D ≤ n) {x : Fin n → F} {s : Finset (Fin n)} (hs : ∀ i ∈ s, x i ≠ 0)
    (hcard : #s = D - 1) {v u : Fin n → Eˣ}
    (hv : x ∈ alternantCode F α (fun i => (v i : E)) D)
    (hu : x ∈ alternantCode F α (fun i => (u i : E)) D)
    (he : ∀ i ∉ s, v i = u i) : v = u := by
  classical
  let w (i : Fin n) : E := algebraMap F E (x i) * (v i : E) - algebraMap F E (x i) * (u i : E)
  have hw := (parityCheckCode (grsParityCheck α 1 (D - 1))).sub_mem
    (mem_alternantCode_iff_mul_mem.mp hv)
    (mem_alternantCode_iff_mul_mem.mp hu)
  have hzero (i : Fin n) (hi : i ∉ s) : w i = 0 := by
    have hui := he i hi
    simp only [w, hui, sub_self]
  have hw_le : hammingNorm w ≤ D - 1 := by
    rw [← hcard]
    exact card_le_card fun i hi =>
      by_contra fun hn => (mem_filter.mp hi).2 (hzero i hn)
  have hw0 : w = 0 := by
    by_contra hne
    have hmin : (D : ℕ∞) ≤ minDist
        (parityCheckCode (grsParityCheck α 1 (D - 1)) : Set (Fin n → E)) := by
      have h := (finrank_minDist_parityCheckCode_grsParityCheck
        (k := n - (D - 1)) (v := (1 : Fin n → E)) (by omega) (by omega) hα
        (fun _ => one_ne_zero)).2
      rw [show n - (n - (D - 1)) = D - 1 by omega, Nat.sub_add_cancel hD] at h
      exact h.ge
    have h := ENat.natCast_le_natCast.mp ((le_minDist_iff_hammingNorm _).mp hmin w hw hne)
    omega
  funext i
  by_cases hi : i ∈ s
  · apply Units.ext
    apply mul_left_cancel₀ ((map_ne_zero (algebraMap F E)).mpr (hs i hi))
    exact sub_eq_zero.mp (congrFun hw0 i)
  · exact he i hi

variable [Fintype E]

omit [DecidableEq F] in
/-- A fixed nonzero word survives at most `(|E| - 1) ^ (n - (D - 1))` multiplier
vectors with the given locators [Roth2006], Problem 5.29(1). -/
theorem card_mem_alternantCode_le (hα : Function.Injective α)
    {x : Fin n → F} (hx : x ≠ 0) :
    Nat.card {v : Fin n → Eˣ // x ∈ alternantCode F α (fun i => (v i : E)) D} ≤
      (Fintype.card E - 1) ^ (n - (D - 1)) := by
  classical
  let Good := {v : Fin n → Eˣ // x ∈ alternantCode F α (fun i => (v i : E)) D}
  change Nat.card Good ≤ _
  by_cases hD : D = 0
  · have hcard := Nat.card_le_card_of_injective (fun (v : Good) => v.val) Subtype.val_injective
    simpa only [Nat.card_eq_fintype_card (α := Fin n → Eˣ), Fintype.card_fun,
      Fintype.card_units, Fintype.card_fin, hD, Nat.zero_sub, Nat.sub_zero] using hcard
  rcases isEmpty_or_nonempty Good with h | ⟨⟨v₀⟩⟩
  · rw [@Nat.card_of_isEmpty Good h]
    exact Nat.zero_le _
  have hm := le_minDist_alternantCode (F := F) (D := D) hα (fun i => (v₀.val i).ne_zero)
  have hweight : D ≤ hammingNorm x := ENat.natCast_le_natCast.mp
    ((le_minDist_iff_hammingNorm _).mp hm x v₀.property hx)
  have hDn : D ≤ n := hweight.trans (by simpa only [Fintype.card_fin]
    using (hammingNorm_le_card_fintype (x := x)))
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq (s := univ.filter fun i => x i ≠ 0)
    (n := D - 1) ((Nat.sub_le D 1).trans hweight)
  let outside : Finset (Fin n) := sᶜ
  have hcount : Nat.card (outside → Eˣ) = (Fintype.card E - 1) ^ (n - (D - 1)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_units, Fintype.card_coe]
    change (Fintype.card E - 1) ^ #(sᶜ) = _
    rw [card_compl, Fintype.card_fin, hcard]
  rw [← hcount]
  refine Nat.card_le_card_of_injective (fun (v : Good) (i : outside) => v.val i) ?_
  intro v u he
  apply Subtype.ext
  exact multiplier_eq_of_eq_off_support hα (by omega) hDn
    (fun i hi => (mem_filter.mp (hs hi)).2) hcard v.property u.property
    (fun i hi => congrFun he (⟨i, mem_compl.mpr hi⟩ : outside))

variable [Fintype F]

/-- If the radius-`d-1` Hamming ball has at most `(|E|-1)^(D-1)` words, some choice
of nonzero multipliers gives distance at least `d` [Roth2006], Problem 5.29(2). -/
theorem exists_le_minDist_alternantCode_of_ball_card_le
    (hα : Function.Injective α) {d : ℕ}
    (hball : #{x : Fin n → F | hammingNorm x ≤ d - 1} ≤ (Fintype.card E - 1) ^ (D - 1)) :
    ∃ v : Fin n → Eˣ, (d : ℕ∞) ≤
      minDist (alternantCode F α (fun i => (v i : E)) D : Set (Fin n → F)) := by
  classical
  by_cases hDn : n < D
  · refine ⟨1, ?_⟩
    rw [alternantCode_eq_bot_of_length_lt hα (fun _ => Units.ne_zero _) hDn]
    exact le_top.trans_eq (minDist_eq_top_iff.mpr (by simp)).symm
  let B : Finset (Fin n → F) := univ.filter fun x => hammingNorm x ≤ d - 1
  let bad (x : Fin n → F) : Finset (Fin n → Eˣ) := univ.filter fun v =>
    x ∈ alternantCode F α (fun i => (v i : E)) D
  have hcount := card_biUnion_le_card_mul (B.erase 0) bad
    ((Fintype.card E - 1) ^ (n - (D - 1))) fun x hx => by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      have e : (bad x : Type _) ≃
          {v : Fin n → Eˣ // x ∈ alternantCode F α (fun i => (v i : E)) D} :=
        Equiv.subtypeEquivRight fun v => by
          simp only [bad, mem_filter, mem_univ, true_and]
      rw [Nat.card_congr e]
      exact card_mem_alternantCode_le hα (mem_erase.mp hx).1
  have hzero : 0 ∈ B :=
    mem_filter.mpr ⟨mem_univ _, by rw [hammingNorm_zero]; exact Nat.zero_le _⟩
  have hlt : #(B.erase 0) < (Fintype.card E - 1) ^ (D - 1) := by
    rw [card_erase_of_mem hzero]
    have hpos := card_pos.mpr ⟨0, hzero⟩
    change #B ≤ _ at hball
    omega
  have htotal : #(univ : Finset (Fin n → Eˣ)) =
      (Fintype.card E - 1) ^ (D - 1) * (Fintype.card E - 1) ^ (n - (D - 1)) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_units,
      ← pow_add, Nat.add_sub_of_le (by omega : D - 1 ≤ n)]
  have hbase : 0 < Fintype.card E - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card
    (hcount.trans_lt (htotal ▸ Nat.mul_lt_mul_of_pos_right hlt (pow_pos hbase _)))
  refine ⟨v, (le_minDist_iff_hammingNorm _).mpr fun x hx hx0 => ENat.natCast_le_natCast.mpr ?_⟩
  by_contra! h
  apply hv
  refine mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hx0, ?_⟩, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

/-- The finite entropy form of the alternant Gilbert–Varshamov bound,
[Roth2006], Problem 5.29(3). The entropy is in nats: the hypothesis is precisely
`q ^ (n * H_q(δ)) ≤ (|E| - 1) ^ (D - 1)` in Roth's base-`q` units. The dimension
bound counts the `(D - 1) * [E : F]` expanded parity checks. -/
theorem exists_alternantCode_of_qaryEntropy_le
    (hα : Function.Injective α) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδq : δ ≤ 1 - 1 / (Fintype.card F : ℝ))
    (hentropy : (n : ℝ) * Real.qaryEntropy (Fintype.card F) δ ≤
      (D - 1 : ℕ) * Real.log ((Fintype.card E - 1 : ℕ) : ℝ)) :
    ∃ (v : Fin n → Eˣ) (d : ℕ), δ * n ≤ d ∧
      (d : ℕ∞) ≤ minDist (alternantCode F α (fun i => (v i : E)) D : Set (Fin n → F)) ∧
      n - (D - 1) * Module.finrank F E ≤
        Module.finrank F (alternantCode F α (fun i => (v i : E)) D) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Fin.elim0, 0, by simp, zero_le, by simp⟩
  let t := ⌊δ * n⌋₊
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hvol := card_filter_hammingDist_le_le_exp_mul_qaryEntropy
    (β := fun _ : Fin n => F) (fun _ => rfl) 0 hδq (r := t) (by
      rw [Fintype.card_fin]
      exact Nat.floor_le (mul_nonneg hδ (Nat.cast_nonneg _)))
  simp only [hammingDist_zero_left, Fintype.card_fin] at hvol
  have hq : 0 < Fintype.card E - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hpow : Real.exp ((n : ℝ) * Real.qaryEntropy (Fintype.card F) δ) ≤
      (((Fintype.card E - 1) ^ (D - 1) : ℕ) : ℝ) := by
    refine (Real.exp_le_exp.mpr hentropy).trans_eq ?_
    rw [Real.exp_natCast_mul, Real.exp_log (by exact_mod_cast hq), Nat.cast_pow]
  have hbound : #{x : Fin n → F | hammingNorm x ≤ (t + 1) - 1} ≤
      (Fintype.card E - 1) ^ (D - 1) := by
    rw [Nat.add_sub_cancel]
    exact_mod_cast hvol.trans hpow
  obtain ⟨v, hv⟩ := exists_le_minDist_alternantCode_of_ball_card_le hα hbound
  refine ⟨v, t + 1, ?_, hv, ?_⟩
  · have h := Nat.lt_floor_add_one (δ * (n : ℝ))
    exact_mod_cast h.le
  · simpa only [Fintype.card_fin] using
      sub_le_finrank_alternantCode (F := F) (D := D) α (fun i => (v i : E))

end Cslib.Code
