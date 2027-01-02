/-
Copyright (c) 2026 Christian Reitwiessner et al. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Builder
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Core
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.EvalLow
import CslibFrontier.Computability.Circuit.Boolean.UniformAC0DNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit

/-!
# Circuit semantics versus `MaxInstance` encodings

Relates the layer-`18` output bit of `maxTC` on valid `encBitQuery encMaxInstance` and
`encVecBitQuery encMaxInstance` inputs to the shape, `{2, 3}` indicator parameters, raw integer
parameters, and simplex-barycenter initializations of `MaxInstance`.
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Part 5c: Circuit semantics vs. `MaxInstance` -/

private theorem xBit_eq_uBit_drop {N off : ℕ} (x : BitString N)
    (hxoff : xBit x off = false) (j : ℕ) (hj : off ≤ j) :
    xBit x j = uBit ((List.ofFn x).drop (off + 1)) (j - off) := by
  by_cases hjk : j = off
  · subst hjk
    simp [uBit, hxoff]
  · by_cases hjN : j < N <;>
      simp [uBit, show j - off ≠ 0 by omega, List.getD_eq_getElem?_getD, List.getElem?_drop,
        show off + 1 + (j - off - 1) = j by omega, xBit, hjN]

private theorem pFirstFalse_unique {N a b : ℕ} (x : BitString N)
    (ha : pFirstFalse x a = true) (hb : pFirstFalse x b = true) : a = b := by
  simp only [pFirstFalse, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Bool.noConfusion ((hb.2 a hlt).symm.trans ha.1.2)
  · exact Bool.noConfusion ((ha.2 b hgt).symm.trans hb.1.2)

private theorem pIsTerm_iff_isTerm1 {N k : ℕ} (x : BitString N)
    (hff : pFirstFalse x (2 * k) = true) :
    let u := (List.ofFn x).drop (2 * k + 1)
    (∀ p ≤ 2 * k, pIsTerm x p = false) ∧
      (∀ p, 2 * k < p → p < N → (pIsTerm x p = true ↔ IsTerm1 u (p - 2 * k))) := by
  have hff' := hff
  simp only [pFirstFalse, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hff'
  rcases hff' with ⟨⟨_, hx2k⟩, hones⟩
  let u := (List.ofFn x).drop (2 * k + 1)
  have hx_uBit := xBit_eq_uBit_drop x hx2k
  refine ⟨fun p hp => ?_, fun p hp2k hpN => ?_⟩
  · simp only [pIsTerm, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_exists, not_and]
    by_cases hpN : p < N
    · right
      intro q hq hsp
      simp only [pTermSpan, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsp
      exact Bool.noConfusion ((hones q (by omega)).symm.trans hsp.1.1.2)
    · exact Or.inl hpN
  · simp only [pIsTerm, hpN, decide_true, Bool.true_and, decide_eq_true_eq, pTermSpan,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨q, hqp, ⟨⟨⟨hqp', _, hpar⟩, hxq⟩, hxp⟩, hbtw⟩
      have hq2k : 2 * k ≤ q := by
        by_contra hlt
        exact Bool.noConfusion ((hones q (by omega)).symm.trans hxq)
      refine ⟨by omega, by
        simp only [List.length_drop, List.length_ofFn]
        omega, by rwa [← hx_uBit p hp2k.le], q - 2 * k,
        by omega, by rwa [← hx_uBit q hq2k], fun r hr1 hr2 => ?_, by omega⟩
      simpa [hx_uBit (2 * k + r) (by omega)] using hbtw (2 * k + r) (by omega) (by omega)
    · rintro ⟨_, _, hup, q', hq'p, huq', hbtw, hpar⟩
      refine ⟨2 * k + q', by omega, ⟨⟨⟨by omega, trivial, by omega⟩, ?_⟩, ?_⟩,
        fun r hr1 hr2 => ?_⟩
      · rwa [hx_uBit (2 * k + q') (by omega), Nat.add_sub_cancel_left]
      · rwa [hx_uBit p hp2k.le]
      · simpa [hx_uBit r (by omega)] using hbtw (r - 2 * k) (by omega) (by omega)

private theorem isTerm1_encIntList_iff (entries : List ℤ) :
    ∀ p, IsTerm1 (encIntList entries) p ↔
      ∃ t : Fin entries.length,
        p = ∑ j ∈ Finset.range (t.val + 1),
          (delimit (encIntBin (entries.getD j 0))).length := by
  induction entries with
  | nil =>
    intro p
    refine ⟨fun h => ?_, fun ⟨t, _⟩ => t.elim0⟩
    exact absurd (h.1.trans h.2.1) (by decide)
  | cons z rest ih =>
    intro p
    rw [encIntList, encList_cons, isTerm1_delimit_append]
    refine ⟨fun h => ?_, ?_⟩
    · rcases h with rfl | ⟨hlt, hr⟩
      · exact ⟨0, by simp⟩
      · obtain ⟨t, ht⟩ := (ih _).mp hr
        refine ⟨t.succ, ?_⟩
        rw [Fin.val_succ, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        omega
    · rintro ⟨t, rfl⟩
      cases t using Fin.cases with
      | zero => exact Or.inl (by simp)
      | succ t =>
        have hdz : 0 < (delimit (encIntBin z)).length :=
          (length_delimit _).symm ▸ Nat.succ_pos _
        have hdz0 : 0 < (delimit (encIntBin (rest.getD 0 0))).length :=
          (length_delimit _).symm ▸ Nat.succ_pos _
        have hfirst : 0 < ∑ j ∈ Finset.range (t.val + 1),
            (delimit (encIntBin (rest.getD j 0))).length :=
          Nat.lt_of_lt_of_le hdz0
            (Finset.single_le_sum (f := fun j => (delimit (encIntBin (rest.getD j 0))).length)
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos _)))
        rw [Fin.val_succ, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        exact Or.inr ⟨by omega, (ih _).mpr ⟨t, by rw [Nat.add_sub_cancel]⟩⟩

private def frameLen (z : ℤ) : ℕ := (delimit (encIntBin z)).length

private def start1 (entries : List ℤ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, frameLen (entries.getD j 0) + 1

private def end1 (entries : List ℤ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (t + 1), frameLen (entries.getD j 0)

private theorem frameLen_eq (z : ℤ) : frameLen z = 2 * (z.natAbs.size + 1) + 1 := by
  rw [frameLen, length_delimit, length_encIntBin]

private theorem sum_frameLen_eq_length (entries : List ℤ) :
    ∑ j ∈ Finset.range entries.length, frameLen (entries.getD j 0) =
      (encIntList entries).length := by
  induction entries with
  | nil => rfl
  | cons z rest ih =>
    rw [List.length_cons, Finset.sum_range_succ', encIntList, encList_cons, List.length_append]
    have hfz : (delimit (encIntBin z)).length = frameLen z := rfl
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hfz]
    simp only [encIntList] at ih
    omega

private theorem start1_pos (entries : List ℤ) (t : ℕ) : 1 ≤ start1 entries t :=
  Nat.le_add_left _ _

private theorem end1_eq_start1_add (entries : List ℤ) (t : Fin entries.length) :
    end1 entries t.val = start1 entries t.val - 1 + frameLen entries[t.val] := by
  simp [end1, start1, Finset.sum_range_succ, List.getD_eq_getElem?_getD, t.isLt]

private theorem end1_le_length (entries : List ℤ) (t : Fin entries.length) :
    end1 entries t.val ≤ (encIntList entries).length := by
  rw [← sum_frameLen_eq_length entries]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt t.isLt))

private theorem end1_pos (entries : List ℤ) (t : Fin entries.length) : 0 < end1 entries t.val := by
  have := frameLen_eq entries[t.val]
  have := end1_eq_start1_add entries t
  have := start1_pos entries t.val
  omega

private theorem end1_strictMono (entries : List ℤ) {t₁ t₂ : ℕ} (ht : t₁ < t₂) :
    end1 entries t₁ < end1 entries t₂ := by
  have hd := frameLen_eq (entries.getD t₂ 0)
  have hle : end1 entries t₁ ≤ ∑ j ∈ Finset.range t₂, frameLen (entries.getD j 0) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono ht)
  simp only [end1, Finset.sum_range_succ] at hle ⊢
  omega

private theorem end1_lt_iff (entries : List ℤ) {u v : ℕ} :
    end1 entries u < end1 entries v ↔ u < v := by
  refine ⟨fun hlt => ?_, fun hlt => end1_strictMono entries hlt⟩
  by_contra hge
  rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
  · rw [heq] at hlt
    exact lt_irrefl _ hlt
  · exact (end1_strictMono entries hgt).not_gt hlt

private theorem start1_lt_end1 (entries : List ℤ) (t : Fin entries.length) :
    start1 entries t.val < end1 entries t.val := by
  have := frameLen_eq entries[t.val]
  have := end1_eq_start1_add entries t
  have := start1_pos entries t.val
  omega

private theorem start1_strictMono (entries : List ℤ) {t₁ t₂ : ℕ} (ht : t₁ < t₂) :
    start1 entries t₁ < start1 entries t₂ := by
  have h0 := frameLen_eq (entries.getD t₁ 0)
  have hle : ∑ j ∈ Finset.range (t₁ + 1), frameLen (entries.getD j 0) ≤
      ∑ j ∈ Finset.range t₂, frameLen (entries.getD j 0) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono ht)
  simp only [start1, Finset.sum_range_succ] at hle ⊢
  omega

private theorem start1_inj (entries : List ℤ) {t₁ t₂ : Fin entries.length}
    (heq : start1 entries t₁.val = start1 entries t₂.val) : t₁ = t₂ := by
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd heq (start1_strictMono entries hlt).ne
  · exact absurd heq.symm (start1_strictMono entries hlt).ne

private theorem isFrame1_encIntList_mp (entries : List ℤ) {s' p' : ℕ} (hs'lt : s' < p')
    (hs' : s' = 1 ∨ IsTerm1 (encIntList entries) (s' - 1))
    (hp' : IsTerm1 (encIntList entries) p')
    (hnone : ∀ r', s' ≤ r' → r' < p' → ¬ IsTerm1 (encIntList entries) r') :
    ∃ t : Fin entries.length, s' = start1 entries t.val ∧ p' = end1 entries t.val := by
  have hit' : ∀ q, IsTerm1 (encIntList entries) q ↔
      ∃ t : Fin entries.length, q = end1 entries t.val := isTerm1_encIntList_iff entries
  obtain ⟨t, rfl⟩ := (hit' p').mp hp'
  rcases hs' with rfl | hs'
  · have ht0 : t.val = 0 := by
      by_contra hne
      have h0len : 0 < entries.length := Fin.pos t
      have hlt := end1_strictMono entries (Nat.pos_of_ne_zero hne)
      have h1 : 1 ≤ end1 entries 0 :=
        (start1_pos entries 0).trans (start1_lt_end1 entries ⟨0, h0len⟩).le
      exact hnone (end1 entries 0) h1 hlt ((hit' _).mpr ⟨⟨0, h0len⟩, rfl⟩)
    exact ⟨t, by simp [start1, ht0], rfl⟩
  · obtain ⟨u, hu⟩ := (hit' (s' - 1)).mp hs'
    have hs1 : 1 ≤ s' := by
      have := hs'.1
      omega
    have hsu : s' = start1 entries (u.val + 1) := by
      simp only [start1, end1] at hu ⊢
      omega
    have hut : u.val < t.val := (end1_lt_iff entries).mp (by omega)
    have hu1 : u.val + 1 = t.val := by
      by_contra hne
      have hlt := end1_strictMono entries (show u.val + 1 < t.val by omega)
      have hge := (start1_lt_end1 entries ⟨u.val + 1, by omega⟩).le
      exact hnone _ (hsu ▸ hge) hlt ((hit' _).mpr ⟨⟨u.val + 1, by omega⟩, rfl⟩)
    exact ⟨t, by rw [hsu, hu1], rfl⟩

private theorem isFrame1_encIntList_iff (entries : List ℤ) :
    ∀ s' p', s' < p' ∧ (s' = 1 ∨ IsTerm1 (encIntList entries) (s' - 1)) ∧
        IsTerm1 (encIntList entries) p' ∧
        (∀ r', s' ≤ r' → r' < p' → ¬ IsTerm1 (encIntList entries) r') ↔
      ∃ t : Fin entries.length, s' = start1 entries t.val ∧ p' = end1 entries t.val := by
  have hit' : ∀ q, IsTerm1 (encIntList entries) q ↔
      ∃ t : Fin entries.length, q = end1 entries t.val := isTerm1_encIntList_iff entries
  intro s' p'
  refine ⟨fun ⟨hs'lt, hs', hp', hnone⟩ =>
      isFrame1_encIntList_mp entries hs'lt hs' hp' hnone, ?_⟩
  rintro ⟨t, rfl, rfl⟩
  refine ⟨start1_lt_end1 entries t, ?_, (hit' _).mpr ⟨t, rfl⟩, fun r' hr1 hr2 htr => ?_⟩
  · cases hk : t.val with
    | zero => exact Or.inl (by simp [start1])
    | succ u =>
      exact Or.inr (by
        simp only [start1, Nat.add_sub_cancel]
        exact (hit' _).mpr ⟨⟨u, by omega⟩, rfl⟩)
  · obtain ⟨rIdx, rfl⟩ := (hit' r').mp htr
    have hrt : rIdx.val < t.val := (end1_lt_iff entries).mp hr2
    have hle : end1 entries rIdx.val ≤ end1 entries (t.val - 1) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have : start1 entries t.val = end1 entries (t.val - 1) + 1 := by
      cases hk : t.val with
      | zero => omega
      | succ u => simp [start1, end1]
    omega

private theorem encList_map_getElem?_slice {β : Type} (enc : β ↪ List Bool) (f : ℤ → β)
    (entries : List ℤ) (t : Fin entries.length) (r : ℕ)
    (hr : r < (delimit (enc (f entries[t.val]))).length) :
    (encList enc (entries.map f))[(∑ j ∈ Finset.range t.val,
        (delimit (enc (f (entries.getD j 0)))).length) + r]? =
      some ((delimit (enc (f entries[t.val])))[r]'hr) := by
  induction entries with
  | nil => exact t.elim0
  | cons z rest ih =>
    cases t using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Finset.range_zero, Finset.sum_empty, zero_add,
        List.getElem_cons_zero, List.map_cons, encList_cons] at hr ⊢
      rw [List.getElem?_append_left hr, List.getElem?_eq_getElem hr]
    | succ t =>
      have hstart : (∑ j ∈ Finset.range t.succ.val,
          (delimit (enc (f ((z :: rest).getD j 0)))).length) =
          (delimit (enc (f z))).length +
            ∑ j ∈ Finset.range t.val, (delimit (enc (f (rest.getD j 0)))).length := by
        simp only [Fin.val_succ, Finset.sum_range_succ', List.getD_cons_zero,
          List.getD_cons_succ]
        rw [Nat.add_comm]
      rw [hstart, Nat.add_assoc, List.map_cons, encList_cons,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simp only [Fin.val_succ, List.getElem_cons_succ] at hr ⊢
      exact ih t hr

private theorem encIntList_getElem?_slice (entries : List ℤ) (t : Fin entries.length)
    (r : ℕ) (hr : r < frameLen entries[t.val]) :
    (encIntList entries)[(start1 entries t.val - 1) + r]? =
      some ((delimit (encIntBin entries[t.val]))[r]'hr) := by
  have hst : start1 entries t.val - 1 =
      ∑ j ∈ Finset.range t.val, (delimit (encIntBin (id (entries.getD j 0)))).length := by
    simp [start1, frameLen]
  rw [hst, show encIntList entries = encList encIntBin (entries.map id) by simp [encIntList]]
  exact encList_map_getElem?_slice encIntBin id entries t r hr

private theorem MaxInstance.length_le_encIntList (a : MaxInstance) :
    a.entries.length ≤ (encIntList a.entries).length :=
  length_le_length_encList encIntBin a.entries

private theorem sum_pIsTerm_eq_card_filter {N : ℕ} (x : BitString N) (n : ℕ) :
    ∑ j ∈ Finset.range n, (pIsTerm x j).toNat =
      ((Finset.range n).filter fun j => pIsTerm x j = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.range_add_one, Finset.filter_insert]
    cases hb : pIsTerm x n <;> simp

/-! #### Single-prefix semantics (`shape_eval`) -/

private theorem length_ofFn_encProd_encUnary {α : Type} (enc : α ↪ List Bool)
    {N k : ℕ} (x : BitString N) (a : α) (hx : List.ofFn x = encProd encUnary enc (k, a)) :
    N = 2 * k + 1 + (enc a).length := by
  have h := congrArg List.length hx
  simpa [encProd_apply, length_delimit, encUnary_apply] using h

private theorem pFirstFalse_of_encProd {N k : ℕ} (x : BitString N) (w : List Bool)
    (hx : List.ofFn x = encProd encUnary encBits (k, w)) :
    pFirstFalse x (2 * k) = true ∧ ∀ m, pFirstFalse x m = true ↔ m = 2 * k := by
  obtain ⟨h2k, hones, hzero, _⟩ := (ofFn_eq_encProd_encUnary_encBits_iff x k w).mp hx
  have hff : pFirstFalse x (2 * k) = true := by
    simp only [pFirstFalse, h2k, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    refine ⟨by simp [xBit, h2k, hzero], fun r hr => ?_⟩
    simp [xBit, hr.trans h2k, hones ⟨r, hr.trans h2k⟩ hr]
  exact ⟨hff, fun m => ⟨fun hm => pFirstFalse_unique x hm hff, fun h => h ▸ hff⟩⟩

private theorem pIsTerm_of_encProd_iff {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) :
    ∀ j < N, pIsTerm x j = true ↔
      ∃ t : Fin entries.length, j = 2 * k + end1 entries t.val := by
  obtain ⟨hff, _⟩ := pFirstFalse_of_encProd x (encIntList entries) hx
  obtain ⟨_, _, _, hdrop⟩ :=
    (ofFn_eq_encProd_encUnary_encBits_iff x k (encIntList entries)).mp hx
  obtain ⟨hlow, hshift⟩ := pIsTerm_iff_isTerm1 x hff
  intro j hjN
  by_cases hj : 2 * k < j
  · rw [hshift j hj hjN, ← hdrop, isTerm1_encIntList_iff entries]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, by
        simp only [end1, frameLen] at ht ⊢
        omega⟩,
      fun ⟨t, hjt⟩ => ⟨t, by simp only [end1, frameLen, hjt, Nat.add_sub_cancel_left]⟩⟩
  · refine ⟨fun h => absurd h (by simp [hlow j (by omega)]), fun ⟨t, hjt⟩ => ?_⟩
    have := end1_pos entries t
    omega

private theorem sum_pIsTerm_encProd_all {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) :
    ∑ j ∈ Finset.range N, (pIsTerm x j).toNat = entries.length := by
  have hit := pIsTerm_of_encProd_iff x entries hx
  have hN := length_ofFn_encProd_encUnary encIntList x entries hx
  rw [sum_pIsTerm_eq_card_filter]
  have hset : (Finset.range N).filter (fun j => pIsTerm x j = true) =
      (Finset.range entries.length).image (fun u => 2 * k + end1 entries u) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hjN, hjT⟩
      obtain ⟨u, rfl⟩ := (hit j hjN).mp hjT
      exact ⟨u.val, u.isLt, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hle : end1 entries u ≤ (encIntList entries).length := end1_le_length entries ⟨u, hu⟩
      have hlt : 2 * k + end1 entries u < N := by omega
      exact ⟨hlt, (hit _ hlt).mpr ⟨⟨u, hu⟩, rfl⟩⟩
  have hinj : Set.InjOn (fun u => 2 * k + end1 entries u) (Finset.range entries.length) := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd heq (Nat.add_lt_add_left (end1_strictMono entries hlt) (2 * k)).ne
    · exact absurd heq.symm (Nat.add_lt_add_left (end1_strictMono entries hlt) (2 * k)).ne
  rw [hset, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- Valid-query semantic evaluation of `evalL .shape 18 N x 0 0 0 0`. -/
theorem shape_eval (a : MaxInstance) (i : ℕ) {N : ℕ} (x : BitString N)
    (hx : List.ofFn x = encBitQuery encMaxInstance (i, a)) :
    evalL .shape 18 N x 0 0 0 0 = true ↔ i < a.entries.length := by
  have hx' : List.ofFn x = encProd encUnary encIntList (i, a.entries) := hx
  obtain ⟨_, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries) hx'
  have hsum := sum_pIsTerm_encProd_all x a.entries hx'
  have hN := length_ofFn_encProd_encUnary encIntList x a.entries hx'
  have hl := a.length_le_encIntList
  have h2 := a.two_le_length
  simp only [evalL, ↓reduceIte, decide_eq_true_eq, pShapeQ, pCountGe, Bool.and_eq_true]
  constructor
  · rintro ⟨k, _, ⟨_, hff⟩, _, hge⟩
    have hki : k = i := by
      have := (hff_eq (2 * k)).mp hff
      omega
    omega
  · intro hi
    refine ⟨i, by omega, ⟨by omega, (hff_eq (2 * i)).mpr rfl⟩, ⟨le_rfl, by omega⟩, by omega⟩

/-! #### Double-prefix (`encVecBitQuery`) semantics -/

private theorem length_ofFn_encVecBitQuery {α : Type} (enc : α ↪ List Bool)
    {N i j : ℕ} (x : BitString N) (a : α) (hx : List.ofFn x = encVecBitQuery enc (i, j, a)) :
    N = 2 * i + 2 * j + 2 + (enc a).length := by
  have h := congrArg List.length hx
  simp only [List.length_ofFn, encVecBitQuery, encProd_apply, List.length_append, length_delimit,
    encUnary_apply, List.length_replicate] at h
  omega

private theorem pVec_prefix_match {N i j : ℕ} (x : BitString N) (u : List Bool)
    (hx : List.ofFn x = encVecBitQuery encBits (i, j, u)) :
    2 * i + 2 * j + 1 < N ∧
      (∀ m, pFirstFalse x m = true ↔ m = 2 * i) ∧
      (∀ p, pTermSpan x (2 * i) p = true ↔ p = 2 * i + 2 * j + 1) := by
  obtain ⟨hlen, hpref, _⟩ := (ofFn_eq_encVecBitQuery_encBits_iff x i j u).mp hx
  have hp₀N : 2 * i + 2 * j + 1 < N := by omega
  have hbit (r : ℕ) (hr : r < 2 * i + 2 * j + 2) :
      xBit x r = (decide (r ≠ 2 * i) && decide (r ≠ 2 * i + 2 * j + 1)) := by
    rw [xBit, dite_eq_left (hr.trans_le hlen)]
    exact hpref ⟨r, hr.trans_le hlen⟩ hr
  have hx2i : xBit x (2 * i) = false := by simp [hbit (2 * i) (by omega)]
  have hxp₀ : xBit x (2 * i + 2 * j + 1) = false := by
    simp [hbit (2 * i + 2 * j + 1) (by omega)]
  have hff : pFirstFalse x (2 * i) = true := by
    simp only [pFirstFalse, show 2 * i < N by omega, hx2i, decide_true, Bool.not_false,
      Bool.true_and, decide_eq_true_eq]
    intro r hr
    simp [hbit r (by omega), show r ≠ 2 * i by omega, show r ≠ 2 * i + 2 * j + 1 by omega]
  refine ⟨hp₀N, fun m => ⟨fun hm => pFirstFalse_unique x hm hff, fun h => h ▸ hff⟩, fun p => ?_⟩
  simp only [pTermSpan, hx2i, Bool.not_false, Bool.and_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h2ip, hpN, _⟩, hxp⟩, hbtw⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htrue : xBit x p = true := by
        simp [hbit p (by omega), show p ≠ 2 * i by omega, hlt.ne]
      exact Bool.noConfusion (htrue.symm.trans hxp)
    · exact Bool.noConfusion ((hbtw _ hgt (by omega)).symm.trans hxp₀)
  · rintro rfl
    refine ⟨⟨⟨by omega, hp₀N, by omega⟩, hxp₀⟩, fun r hr1 hr2 => ?_⟩
    simp [hbit r (by omega), show r ≠ 2 * i by omega, hr1.ne]

private theorem pVec_pIsTerm_facts {N i j : ℕ} (x : BitString N) (u : List Bool)
    (hx : List.ofFn x = encVecBitQuery encBits (i, j, u)) :
    (∀ p < 2 * i + 2 * j + 1, pIsTerm x p = false) ∧
      pIsTerm x (2 * i + 2 * j + 1) = true ∧
      (∀ p, 2 * i + 2 * j + 1 < p → p < N →
        (pIsTerm x p = true ↔ IsTerm1 u (p - (2 * i + 2 * j + 1)))) := by
  obtain ⟨hlen, hpref, hdrop⟩ := (ofFn_eq_encVecBitQuery_encBits_iff x i j u).mp hx
  obtain ⟨hp₀N, _, hspan⟩ := pVec_prefix_match x u hx
  have hbit (r : ℕ) (hr : r < 2 * i + 2 * j + 2) :
      xBit x r = (decide (r ≠ 2 * i) && decide (r ≠ 2 * i + 2 * j + 1)) := by
    rw [xBit, dite_eq_left (hr.trans_le hlen)]
    exact hpref ⟨r, hr.trans_le hlen⟩ hr
  have hxp₀ : xBit x (2 * i + 2 * j + 1) = false := by
    simp [hbit (2 * i + 2 * j + 1) (by omega)]
  have hux (r : ℕ) (hr1 : 2 * i + 2 * j + 1 ≤ r) :
      xBit x r = uBit u (r - (2 * i + 2 * j + 1)) := by
    rw [hdrop]
    exact xBit_eq_uBit_drop x hxp₀ r hr1
  refine ⟨fun p hp => Bool.eq_false_iff.mpr fun ht => ?_, ?_, fun p hp1 hpN => ?_⟩
  · simp only [pIsTerm, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with ⟨_, q, hqp, hqs⟩
    have hq_f : xBit x q = false := by
      simp only [pTermSpan, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hqs
      exact hqs.1.1.2
    have hq2i : q = 2 * i := by
      by_contra hne
      have htrue : xBit x q = true := by
        simp [hbit q (by omega), hne, show q ≠ 2 * i + 2 * j + 1 by omega]
      exact Bool.noConfusion (htrue.symm.trans hq_f)
    have hp_eq := (hspan p).mp (hq2i ▸ hqs)
    omega
  · simp only [pIsTerm, hp₀N, decide_true, Bool.true_and, decide_eq_true_eq]
    exact ⟨2 * i, by omega, (hspan _).mpr rfl⟩
  · simp only [pIsTerm, hpN, decide_true, Bool.true_and, decide_eq_true_eq, pTermSpan,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨q, hqp, ⟨⟨⟨_, _, hpar⟩, hxq⟩, hxp⟩, hbtw⟩
      have hqge : 2 * i + 2 * j + 1 ≤ q := by
        by_contra hlt
        by_cases hq2i : q = 2 * i
        · exact Bool.noConfusion ((hbtw _ hp1 (by omega)).symm.trans hxp₀)
        · have htrue : xBit x q = true := by
            simp [hbit q (by omega), hq2i, show q ≠ 2 * i + 2 * j + 1 by omega]
          exact Bool.noConfusion (htrue.symm.trans hxq)
      have hulen : p - (2 * i + 2 * j + 1) ≤ u.length := by
        rw [hdrop]
        simp only [List.length_drop, List.length_ofFn]
        omega
      refine ⟨by omega, hulen, by rwa [← hux p hp1.le], q - (2 * i + 2 * j + 1), by omega,
        by rwa [← hux q hqge], fun r hr1 hr2 => ?_, by omega⟩
      simpa [hux (2 * i + 2 * j + 1 + r) (by omega)] using
        hbtw (2 * i + 2 * j + 1 + r) (by omega) (by omega)
    · rintro ⟨_, _, hup, q', hq'p, huq', hbtw, hpar⟩
      refine ⟨2 * i + 2 * j + 1 + q', by omega, ⟨⟨⟨by omega, trivial, by omega⟩, ?_⟩, ?_⟩,
        fun r hr1 hr2 => ?_⟩
      · rwa [hux (2 * i + 2 * j + 1 + q') (by omega), Nat.add_sub_cancel_left]
      · rwa [hux p hp1.le]
      · simpa [hux r (by omega)] using hbtw (r - (2 * i + 2 * j + 1)) (by omega) (by omega)

private theorem pIsTerm_of_encVec_iff {N i j : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encVecBitQuery encIntList (i, j, entries)) :
    ∀ r < N, pIsTerm x r = true ↔
      r = 2 * i + 2 * j + 1 ∨
        ∃ t : Fin entries.length, r = 2 * i + 2 * j + 1 + end1 entries t.val := by
  have hx' : List.ofFn x = encVecBitQuery encBits (i, j, encIntList entries) := hx
  obtain ⟨hlow, hterm_p₀, hshift⟩ := pVec_pIsTerm_facts x (encIntList entries) hx'
  intro r hrN
  rcases lt_trichotomy r (2 * i + 2 * j + 1) with hlt | rfl | hgt
  · refine ⟨fun h => absurd h (by simp [hlow r hlt]), ?_⟩
    rintro (h | ⟨t, hrt⟩)
    · omega
    · have := end1_pos entries t
      omega
  · exact ⟨fun _ => Or.inl rfl, fun _ => hterm_p₀⟩
  · rw [hshift r hgt hrN, isTerm1_encIntList_iff entries]
    constructor
    · rintro ⟨t, ht⟩
      exact Or.inr ⟨t, by
        simp only [end1, frameLen] at ht ⊢
        omega⟩
    · rintro (h | ⟨t, hrt⟩)
      · omega
      · exact ⟨t, by simp only [end1, frameLen, hrt, Nat.add_sub_cancel_left]⟩

private theorem end1_add_lt_of_encVec {N i j : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encVecBitQuery encIntList (i, j, entries)) (u : Fin entries.length) :
    2 * i + 2 * j + 1 + end1 entries u.val < N := by
  have hN := length_ofFn_encVecBitQuery encIntList x entries hx
  have := end1_le_length entries u
  omega

private theorem sum_pIsTerm_vec_range {N i j : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encVecBitQuery encIntList (i, j, entries))
    (m M : ℕ) (hm : m ≤ entries.length) (hp₀M : 2 * i + 2 * j + 1 < M)
    (hiff : ∀ u : Fin entries.length, 2 * i + 2 * j + 1 + end1 entries u.val < M ↔ u.val < m) :
    ∑ r ∈ Finset.range M, (pIsTerm x r).toNat = m + 1 := by
  let p₀ := 2 * i + 2 * j + 1
  have hN := length_ofFn_encVecBitQuery encIntList x entries hx
  have hit := pIsTerm_of_encVec_iff x entries hx
  rw [sum_pIsTerm_eq_card_filter]
  have hset : (Finset.range M).filter (fun r => pIsTerm x r = true) =
      insert p₀ ((Finset.range m).image (fun u => p₀ + end1 entries u)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hrM, hrT⟩
      have hrN : r < N := by
        simp only [pIsTerm, Bool.and_eq_true, decide_eq_true_eq] at hrT
        exact hrT.1
      rcases (hit r hrN).mp hrT with rfl | ⟨u, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u.val, (hiff u).mp hrM, rfl⟩
    · rintro (rfl | ⟨u, hum, rfl⟩)
      · exact ⟨hp₀M, (hit p₀ (by omega)).mpr (Or.inl rfl)⟩
      · have hu : u < entries.length := hum.trans_le hm
        have hlt : p₀ + end1 entries u < M := (hiff ⟨u, hu⟩).mpr hum
        exact ⟨hlt, (hit _ (end1_add_lt_of_encVec x entries hx ⟨u, hu⟩)).mpr
          (Or.inr ⟨⟨u, hu⟩, rfl⟩)⟩
  have hnotmem : p₀ ∉ (Finset.range m).image (fun u => p₀ + end1 entries u) := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro u hum heq
    have hpos_u : 0 < end1 entries u := end1_pos entries ⟨u, hum.trans_le hm⟩
    omega
  have hinj : Set.InjOn (fun u => p₀ + end1 entries u) (Finset.range m) := by
    intro u₁ _ u₂ _ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd heq (Nat.add_lt_add_left (end1_strictMono entries hlt) p₀).ne
    · exact absurd heq.symm (Nat.add_lt_add_left (end1_strictMono entries hlt) p₀).ne
  rw [hset, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj,
    Finset.card_range]

private theorem sum_pIsTerm_vec_eq {N i j : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encVecBitQuery encIntList (i, j, entries)) :
    let p₀ := 2 * i + 2 * j + 1
    (∑ r ∈ Finset.range N, (pIsTerm x r).toNat = entries.length + 1) ∧
      (∀ t : Fin entries.length,
        ∑ r ∈ Finset.range (p₀ + end1 entries t.val), (pIsTerm x r).toNat = t.val + 1) ∧
      (∀ t : Fin entries.length,
        ∑ r ∈ Finset.range (p₀ + start1 entries t.val), (pIsTerm x r).toNat = t.val + 1) := by
  have he_lt := end1_add_lt_of_encVec x entries hx
  have hN := length_ofFn_encVecBitQuery encIntList x entries hx
  refine ⟨sum_pIsTerm_vec_range x entries hx entries.length N le_rfl (by omega)
      (fun u => ⟨fun _ => u.isLt, fun _ => he_lt u⟩), fun t => ?_, fun t => ?_⟩
  · have hpos_t := end1_pos entries t
    exact sum_pIsTerm_vec_range x entries hx t.val (2 * i + 2 * j + 1 + end1 entries t.val)
      t.isLt.le (by omega) fun u => by rw [Nat.add_lt_add_iff_left, end1_lt_iff entries]
  · have hs1 := start1_pos entries t.val
    have hlt_e := start1_lt_end1 entries t
    refine sum_pIsTerm_vec_range x entries hx t.val (2 * i + 2 * j + 1 + start1 entries t.val)
      t.isLt.le (by omega) fun u => ⟨fun hlt => ?_, fun hlt => ?_⟩
    · exact (end1_lt_iff entries).mp (by omega)
    · have hle : end1 entries u.val ≤ start1 entries t.val - 1 :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
      omega

private theorem pIsFrame_of_encVec_iff {N i j : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encVecBitQuery encIntList (i, j, entries)) :
    ∀ s p, pIsFrame true x s p = true ↔
      ∃ t : Fin entries.length,
        s = 2 * i + 2 * j + 1 + start1 entries t.val ∧
        p = 2 * i + 2 * j + 1 + end1 entries t.val := by
  have hx' : List.ofFn x = encVecBitQuery encBits (i, j, encIntList entries) := hx
  obtain ⟨hlow, hterm_p₀, hshift⟩ := pVec_pIsTerm_facts x (encIntList entries) hx'
  have he_lt := end1_add_lt_of_encVec x entries hx
  intro s p
  simp only [pIsFrame, pIsStart, ↓reduceIte, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨_, hsp, hpN⟩, _, hst⟩, htp⟩, hnone⟩
    have hge : 2 * i + 2 * j + 1 ≤ s - 1 := by
      by_contra hlt
      exact Bool.noConfusion ((hlow (s - 1) (by omega)).symm.trans hst)
    have hs1 : s - (2 * i + 2 * j + 1) = 1 ∨
        IsTerm1 (encIntList entries) (s - (2 * i + 2 * j + 1) - 1) := by
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact Or.inl (by omega)
      · exact Or.inr (by
          simpa [show s - 1 - (2 * i + 2 * j + 1) = s - (2 * i + 2 * j + 1) - 1 by omega] using
            (hshift (s - 1) hgt (by omega)).mp hst)
    have hnone' : ∀ r', s - (2 * i + 2 * j + 1) ≤ r' → r' < p - (2 * i + 2 * j + 1) →
        ¬ IsTerm1 (encIntList entries) r' := by
      intro r' hr1 hr2 htr
      exact Bool.noConfusion (((hshift (2 * i + 2 * j + 1 + r') (by omega) (by omega)).mpr
        (by simpa using htr)).symm.trans (hnone (2 * i + 2 * j + 1 + r') (by omega) (by omega)))
    obtain ⟨t, ht1, ht2⟩ := (isFrame1_encIntList_iff entries
      (s - (2 * i + 2 * j + 1)) (p - (2 * i + 2 * j + 1))).mp
      ⟨by omega, hs1, (hshift p (by omega) hpN).mp htp, hnone'⟩
    exact ⟨t, by omega, by omega⟩
  · rintro ⟨t, rfl, rfl⟩
    obtain ⟨hsp', hs1, hp1, hnone⟩ := (isFrame1_encIntList_iff entries
      (start1 entries t.val) (end1 entries t.val)).mpr ⟨t, rfl, rfl⟩
    have hspos := start1_pos entries t.val
    have hlt_t := he_lt t
    have hstart : pIsTerm x (2 * i + 2 * j + 1 + start1 entries t.val - 1) = true := by
      rcases hs1 with h1 | ht1
      · rw [show 2 * i + 2 * j + 1 + start1 entries t.val - 1 = 2 * i + 2 * j + 1 by omega]
        exact hterm_p₀
      · have := ht1.1
        refine (hshift _ (by omega) (by omega)).mpr ?_
        have hsub : 2 * i + 2 * j + 1 + start1 entries t.val - 1 - (2 * i + 2 * j + 1) =
            start1 entries t.val - 1 := by omega
        rwa [hsub]
    refine ⟨⟨⟨⟨by omega, by omega, hlt_t⟩, ⟨by omega, by omega⟩, hstart⟩,
      (hshift _ (by omega) hlt_t).mpr (by simpa using hp1)⟩, fun r hsr hrp => ?_⟩
    exact Bool.eq_false_iff.mpr fun htr =>
      hnone (r - (2 * i + 2 * j + 1)) (by omega) (by omega)
        ((hshift r (by omega) (hrp.trans hlt_t)).mp htr)

private theorem pIsFrame_encVec_bounds {N i j : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encVecBitQuery encIntList (i, j, entries)) (t : Fin entries.length) :
    let s := 2 * i + 2 * j + 1 + start1 entries t.val
    let p := 2 * i + 2 * j + 1 + end1 entries t.val
    pIsFrame true x s p = true ∧ 1 ≤ s ∧ s < p ∧ p < N := by
  have hf := (pIsFrame_of_encVec_iff x entries hx _ _).mpr ⟨t, rfl, rfl⟩
  have hf' := hf
  simp only [pIsFrame, Bool.and_eq_true, decide_eq_true_eq] at hf'
  exact ⟨hf, hf'.1.1.1⟩

private theorem xBit_encVec_slice {N i j : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encVecBitQuery encIntList (i, j, entries))
    (t : Fin entries.length) (r : ℕ) (hr : r < frameLen entries[t.val]) :
    xBit x (2 * i + 2 * j + 1 + start1 entries t.val + r) =
      (delimit (encIntBin entries[t.val]))[r]'hr := by
  obtain ⟨_, _, hdrop⟩ :=
    (ofFn_eq_encVecBitQuery_encBits_iff x i j (encIntList entries)).mp hx
  have hN := length_ofFn_encVecBitQuery encIntList x entries hx
  have hle := end1_le_length entries t
  have he := end1_eq_start1_add entries t
  have hs1 := start1_pos entries t.val
  have hidx : 2 * i + 2 * j + 2 + (start1 entries t.val - 1 + r) =
      2 * i + 2 * j + 1 + start1 entries t.val + r := by omega
  have hlt : 2 * i + 2 * j + 1 + start1 entries t.val + r < N := by omega
  have hd := congrArg (fun l : List Bool => l[(start1 entries t.val - 1) + r]?) hdrop
  rw [List.getElem?_drop, hidx, List.getElem?_ofFn, dite_eq_left hlt,
    encIntList_getElem?_slice entries t r hr, Option.some.injEq] at hd
  rw [xBit, dite_eq_left hlt]
  exact hd.symm

private theorem xBit_of_encVec_encIntList {N i j : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encVecBitQuery encIntList (i, j, entries)) (t : Fin entries.length) :
    let p₀ := 2 * i + 2 * j + 1
    let s := p₀ + start1 entries t.val
    let p := p₀ + end1 entries t.val
    p - s = 2 * (entries[t.val].natAbs.size + 1) ∧
    ∀ r (_hr : r < entries[t.val].natAbs.size),
      xBit x (s + 3 + 2 * r) = entries[t.val].natAbs.testBit r := by
  have he := end1_eq_start1_add entries t
  have hfl := frameLen_eq entries[t.val]
  have hs1 := start1_pos entries t.val
  refine ⟨by omega, fun r hr => ?_⟩
  have hb := xBit_encVec_slice x entries hx t (3 + 2 * r) (by omega)
  simp only [delimit_eq_ofFn_bits, List.getElem_ofFn, Fin.val_cast, length_encIntBin,
    show 3 + 2 * r ≠ 2 * (entries[t.val].natAbs.size + 1) by omega, ↓reduceIte,
    show (3 + 2 * r) % 2 ≠ 0 by omega, show (3 + 2 * r) / 2 = r + 1 by omega] at hb
  rw [encIntBin_apply, List.getD_cons_succ, BinarySub.bits_getD] at hb
  simpa [Nat.add_assoc] using hb

private theorem lt_of_size_lt {a b : ℕ} (h : a.size < b.size) : a < b :=
  lt_of_not_ge fun hle => (Nat.size_le_size hle).not_gt h

private theorem pLenGe_of_encVec_iff {N i j : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encVecBitQuery encIntList (i, j, entries)) (d : ℕ) :
    pLenGe true x d = true ↔
      ∃ t : Fin entries.length, d ≤ 2 * (entries[t.val].natAbs.size + 1) := by
  have hpf := pIsFrame_of_encVec_iff x entries hx
  simp only [pLenGe, pLenExists, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨d', _, hdd', _, s, _, _, _, hf⟩⟩
    obtain ⟨t, rfl, hp⟩ := (hpf s (s + d')).mp hf
    have hxb := xBit_of_encVec_encIntList x entries hx t
    exact ⟨t, by omega⟩
  · rintro ⟨t, hdt⟩
    have hxb := xBit_of_encVec_encIntList x entries hx t
    obtain ⟨hf, hs1, hsp, hpN⟩ := pIsFrame_encVec_bounds x entries hx t
    let p₀ := 2 * i + 2 * j + 1
    let d' := p₀ + end1 entries t.val - (p₀ + start1 entries t.val)
    have hadd : p₀ + start1 entries t.val + d' = p₀ + end1 entries t.val := by omega
    refine ⟨by omega, d', by omega, hdt.trans hxb.1.symm.le, by omega,
      p₀ + start1 entries t.val, by omega, hs1, by omega, hadd.symm ▸ hf⟩

private theorem pSameLenBeats_of_encVec_iff {N i j : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encVecBitQuery encIntList (i, j, entries))
    {u t : Fin entries.length} (hsz : entries[u.val].natAbs.size = entries[t.val].natAbs.size) :
    pSameLenBeats x (2 * i + 2 * j + 1 + start1 entries u.val)
      (2 * i + 2 * j + 1 + start1 entries t.val) (2 * i + 2 * j + 1 + end1 entries t.val) = true ↔
      entries[u.val].natAbs < entries[t.val].natAbs := by
  by_cases hut : u = t
  · subst hut
    simp [pSameLenBeats]
  have hxu := xBit_of_encVec_encIntList x entries hx u
  have hxt := xBit_of_encVec_encIntList x entries hx t
  obtain ⟨_, _, _, hpuN⟩ := pIsFrame_encVec_bounds x entries hx u
  obtain ⟨_, hs1, hsp, hpN⟩ := pIsFrame_encVec_bounds x entries hx t
  have hne_s : 2 * i + 2 * j + 1 + start1 entries u.val ≠
      2 * i + 2 * j + 1 + start1 entries t.val :=
    fun heq => hut (start1_inj entries (by omega))
  simp only [pSameLenBeats, pWinsAt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  conv_rhs => rw [Nat.lt_iff_exists_testBit]
  constructor
  · rintro ⟨_, δ, hδ, h3δ, hpar, ⟨⟨_, hx1⟩, hx2⟩, hrest⟩
    refine ⟨(δ - 3) / 2, by omega,
      (hxu.2 _ (by omega)).symm.trans ((by omega : 2 * i + 2 * j + 1 + start1 entries u.val + 3 +
        2 * ((δ - 3) / 2) = 2 * i + 2 * j + 1 + start1 entries u.val + δ) ▸ hx1),
      (hxt.2 _ (by omega)).symm.trans ((by omega : 2 * i + 2 * j + 1 + start1 entries t.val + 3 +
        2 * ((δ - 3) / 2) = 2 * i + 2 * j + 1 + start1 entries t.val + δ) ▸ hx2),
      fun r _ _ => ?_⟩
    by_cases hr_sz : r < entries[t.val].natAbs.size
    · have hr' := hrest (3 + 2 * r) (by omega) (by omega) (by omega)
      rw [← Nat.add_assoc, ← Nat.add_assoc] at hr'
      exact (hxu.2 r (by omega)).symm.trans (hr'.trans (hxt.2 r hr_sz))
    · rw [Nat.testBit_eq_false_of_lt (Nat.size_le.mp (by omega)),
        Nat.testBit_eq_false_of_lt (Nat.size_le.mp (by omega))]
  · rintro ⟨r, hr, ha_f, hb_t, hrest⟩
    refine ⟨⟨by omega, hs1, hsp, hpN, hne_s, by omega⟩, 3 + 2 * r, by omega, by omega, by omega,
      ⟨⟨⟨⟨by omega, hs1, hsp, hpN, by omega, by omega, by omega, by omega⟩,
        by simpa [← Nat.add_assoc, hxu.2 r (by omega)] using ha_f⟩,
        by simpa [← Nat.add_assoc, hxt.2 r hr] using hb_t⟩, fun δ' _ _ _ => ?_⟩⟩
    have hδ' : δ' = 3 + 2 * ((δ' - 3) / 2) := by omega
    rw [hδ', ← Nat.add_assoc, ← Nat.add_assoc, hxu.2 ((δ' - 3) / 2) (by omega),
      hxt.2 ((δ' - 3) / 2) (by omega)]
    exact hrest ((δ' - 3) / 2) (by omega) (by omega)

private theorem pLenGe_succ_eq_false_iff {N i j : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encVecBitQuery encIntList (i, j, entries)) (t : Fin entries.length) :
    pLenGe true x (2 * i + 2 * j + 1 + end1 entries t.val -
        (2 * i + 2 * j + 1 + start1 entries t.val) + 1) = false ↔
      ∀ u : Fin entries.length, entries[u.val].natAbs.size ≤ entries[t.val].natAbs.size := by
  have hxt := xBit_of_encVec_encIntList x entries hx t
  rw [Bool.eq_false_iff, ne_eq, pLenGe_of_encVec_iff x entries hx]
  exact ⟨fun h u => by_contra fun hgt => h ⟨u, by omega⟩, fun h ⟨u, hu⟩ => by
    have := h u
    omega⟩

private theorem pStrictMax_of_encVec_mp {N i j : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encVecBitQuery encIntList (i, j, entries)) {s p : ℕ}
    (hsm : pStrictMax true x s p = true) :
    ∃ t : Fin entries.length,
      s = 2 * i + 2 * j + 1 + start1 entries t.val ∧ p = 2 * i + 2 * j + 1 + end1 entries t.val ∧
      ∀ u : Fin entries.length, u ≠ t → entries[u.val].natAbs < entries[t.val].natAbs := by
  simp only [pStrictMax, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsm
  rcases hsm with ⟨⟨⟨_, hf⟩, hnl⟩, hall⟩
  obtain ⟨t, rfl, rfl⟩ := (pIsFrame_of_encVec_iff x entries hx s p).mp hf
  have hxt := xBit_of_encVec_encIntList x entries hx t
  have hlen := (pLenGe_succ_eq_false_iff x entries hx t).mp hnl
  refine ⟨t, rfl, rfl, fun u hut => ?_⟩
  rcases Nat.lt_or_eq_of_le (hlen u) with hsz_lt | hsz_eq
  · exact lt_of_size_lt hsz_lt
  · have hxu := xBit_of_encVec_encIntList x entries hx u
    obtain ⟨hfp0, _, _, hpuN⟩ := pIsFrame_encVec_bounds x entries hx u
    simp only [pAllSameLenBeats, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hb := hall.2 (2 * i + 2 * j + 1 + start1 entries u.val) (by omega)
    have hne_s : 2 * i + 2 * j + 1 + start1 entries u.val ≠
        2 * i + 2 * j + 1 + start1 entries t.val := fun heq => hut (start1_inj entries (by omega))
    simp only [pBeatsOrNotFrame, hne_s, show 2 * i + 2 * j + 1 + start1 entries u.val ≠ 0 by omega,
      decide_false, Bool.false_or,
      show 2 * i + 2 * j + 1 + start1 entries u.val +
        (2 * i + 2 * j + 1 + end1 entries t.val - (2 * i + 2 * j + 1 + start1 entries t.val)) =
        2 * i + 2 * j + 1 + end1 entries u.val by omega,
      hpuN, ↓reduceIte, hfp0, Bool.not_true, Bool.and_eq_true] at hb
    exact (pSameLenBeats_of_encVec_iff x entries hx hsz_eq).mp hb.2

private theorem pStrictMax_of_encVec_mpr {N i j : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encVecBitQuery encIntList (i, j, entries)) (t : Fin entries.length)
    (hmax : ∀ u : Fin entries.length, u ≠ t → entries[u.val].natAbs < entries[t.val].natAbs) :
    pStrictMax true x (2 * i + 2 * j + 1 + start1 entries t.val)
      (2 * i + 2 * j + 1 + end1 entries t.val) = true := by
  have hxt := xBit_of_encVec_encIntList x entries hx t
  obtain ⟨hpf, hs1, hsp, hpN⟩ := pIsFrame_encVec_bounds x entries hx t
  have hnl := (pLenGe_succ_eq_false_iff x entries hx t).mpr fun u =>
    if hut : u = t then hut ▸ le_rfl else Nat.size_le_size (hmax u hut).le
  simp only [pStrictMax, hs1, hsp, hpN, and_self, decide_true, Bool.true_and, hpf, hnl,
    Bool.not_false, pAllSameLenBeats, decide_eq_true_eq]
  intro s' hs'N
  simp only [pBeatsOrNotFrame, hs'N, hs1, hsp, hpN, and_self, decide_true, Bool.true_and,
    Bool.or_eq_true]
  by_cases hseq : s' = 2 * i + 2 * j + 1 + start1 entries t.val ∨ s' = 0
  · rcases hseq with h | h <;> simp [h]
  right
  split_ifs with hlt
  · rw [Bool.or_eq_true]
    by_cases hfr : pIsFrame true x s' (s' + (2 * i + 2 * j + 1 + end1 entries t.val -
        (2 * i + 2 * j + 1 + start1 entries t.val))) = true
    · obtain ⟨u, rfl, hp'⟩ := (pIsFrame_of_encVec_iff x entries hx _ _).mp hfr
      have hut : u ≠ t := fun h =>
        hseq (.inl (congrArg (fun z => 2 * i + 2 * j + 1 + start1 entries z.val) h))
      have hxu := xBit_of_encVec_encIntList x entries hx u
      exact Or.inr ((pSameLenBeats_of_encVec_iff x entries hx (by omega)).mpr (hmax u hut))
    · exact Or.inl (by simp [hfr])
  · simp

private theorem indicatorMaxHit_vec_iff {N i j : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encVecBitQuery encMaxInstance (i, j, a)) (t : ℕ) :
    pIndicatorMaxHit true x (t + 1) = true ↔ t = a.maxIdx.val := by
  have hx' : List.ofFn x = encVecBitQuery encIntList (i, j, a.entries) := hx
  have hN := length_ofFn_encVecBitQuery encIntList x a.entries hx'
  have hsum := (sum_pIsTerm_vec_eq x a.entries hx').2.1
  simp only [pIndicatorMaxHit, pMaxTermCountEq, pMaxTerm, pCountEq, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, p, _, ⟨⟨_, s, _, _, hsm⟩, _, hcnt⟩⟩
    obtain ⟨u, rfl, rfl, hmax_u⟩ := pStrictMax_of_encVec_mp x a.entries hx' hsm
    have hu_eq : u = a.maxIdx := by_contra fun hne => by
      have h1 : a.entries[u.val] < a.entries[a.maxIdx.val] := a.strict_max u hne
      have h2 := hmax_u a.maxIdx (Ne.symm hne)
      have hpu : 0 < a.entries[u.val] := a.pos u
      have hpm : 0 < a.entries[a.maxIdx.val] := a.pos a.maxIdx
      omega
    rw [hsum u, hu_eq] at hcnt
    omega
  · rintro rfl
    obtain ⟨_, _, hsp, hpN⟩ := pIsFrame_encVec_bounds x a.entries hx' a.maxIdx
    have hl := a.length_le_encIntList
    refine ⟨by omega, 2 * i + 2 * j + 1 + end1 a.entries a.maxIdx.val, hpN,
      ⟨⟨⟨hpN, by omega⟩, hpN, 2 * i + 2 * j + 1 + start1 a.entries a.maxIdx.val, by omega,
        pStrictMax_of_encVec_mpr x a.entries hx' a.maxIdx fun u hu => ?_⟩,
        ⟨hpN.le, by omega⟩, (hsum a.maxIdx).symm⟩⟩
    have h1 : a.entries[u.val] < a.entries[a.maxIdx.val] := a.strict_max u hu
    have hpu : 0 < a.entries[u.val] := a.pos u
    have hpm : 0 < a.entries[a.maxIdx.val] := a.pos a.maxIdx
    omega

private theorem exists_vec_prefix_iff {N i j : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encVecBitQuery encMaxInstance (i, j, a)) (Q : ℕ → ℕ → Prop) :
    (∃ i' < N, ∃ j' < N, 2 * i' + 2 * j' + 1 < N ∧ pFirstFalse x (2 * i') = true ∧
      pTermSpan x (2 * i') (2 * i' + 2 * j' + 1) = true ∧ Q i' j') ↔ Q i j := by
  have hx' : List.ofFn x = encVecBitQuery encBits (i, j, encIntList a.entries) := hx
  obtain ⟨hp₀N, hff_eq, hsp_eq⟩ := pVec_prefix_match x (encIntList a.entries) hx'
  constructor
  · rintro ⟨i', _, j', _, _, hff, hsp, hQ⟩
    have hi' : i' = i := by
      have := (hff_eq (2 * i')).mp hff
      omega
    subst hi'
    have hj' : j' = j := by
      have := (hsp_eq (2 * i' + 2 * j' + 1)).mp hsp
      omega
    exact hj' ▸ hQ
  · intro hQ
    exact ⟨i, by omega, j, by omega, hp₀N, (hff_eq (2 * i)).mpr rfl,
      (hsp_eq (2 * i + 2 * j + 1)).mpr rfl, hQ⟩

private theorem indicatorCell_vec_iff (isBit : Bool) (a : MaxInstance) (i j : ℕ) {N : ℕ}
    (x : BitString N) (hx : List.ofFn x = encVecBitQuery encMaxInstance (i, j, a)) :
    (∃ i' < N, ∃ j' < N, pIndicatorCell true isBit x i' j' = true) ↔
      i < a.entries.length ∧ j < 8 ∧
        (!isBit || if j = 3 then pIndicatorMaxHit true x (i + 1)
          else decide (j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 5 ∨ j = 7)) = true := by
  have hx' : List.ofFn x = encVecBitQuery encIntList (i, j, a.entries) := hx
  have hsum := (sum_pIsTerm_vec_eq x a.entries hx').1
  have hN := length_ofFn_encVecBitQuery encIntList x a.entries hx'
  have hl := a.length_le_encIntList
  simp only [pIndicatorCell, pCountGe, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  have hrw : (∃ i' < N, ∃ j' < N,
      2 * i' + 2 * j' + 1 < N ∧ j' < 8 ∧ pFirstFalse x (2 * i') = true ∧
        pTermSpan x (2 * i') (2 * i' + 2 * j' + 1) = true ∧ N ≤ N ∧ i' + 2 ≤ N ∧
        i' + 2 ≤ ∑ r ∈ Finset.range N, (pIsTerm x r).toNat ∧
        (if !isBit then true
         else if j' = 3 then pIndicatorMaxHit true x (i' + 1)
         else decide (j' = 0 ∨ j' = 2 ∨ j' = 4 ∨ j' = 5 ∨ j' = 7)) = true) ↔
      ∃ i' < N, ∃ j' < N, 2 * i' + 2 * j' + 1 < N ∧ pFirstFalse x (2 * i') = true ∧
        pTermSpan x (2 * i') (2 * i' + 2 * j' + 1) = true ∧
        (j' < 8 ∧ i' + 2 ≤ N ∧ i' + 2 ≤ ∑ r ∈ Finset.range N, (pIsTerm x r).toNat ∧
          (if !isBit then true
           else if j' = 3 then pIndicatorMaxHit true x (i' + 1)
           else decide (j' = 0 ∨ j' = 2 ∨ j' = 4 ∨ j' = 5 ∨ j' = 7)) = true) :=
    exists_congr fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => by tauto
  have hcond (b : Bool) : (if !isBit then true else b) = (!isBit || b) := by cases isBit <;> rfl
  rw [hrw, exists_vec_prefix_iff x a hx, hsum, hcond]
  exact ⟨fun ⟨hj, _, hi, hb⟩ => ⟨by omega, hj, hb⟩,
    fun ⟨hi, hj, hb⟩ => ⟨hj, by omega, by omega, hb⟩⟩

/-- Valid-query semantic evaluation of `evalL .indicatorLen 18 N x 0 0 0 0`. -/
theorem indicatorLen_eval (a : MaxInstance) (i j : ℕ) {N : ℕ} (x : BitString N)
    (hx : List.ofFn x = encVecBitQuery encMaxInstance (i, j, a)) :
    evalL .indicatorLen 18 N x 0 0 0 0 = true ↔ i < a.entries.length ∧ j < 8 := by
  simp only [evalL, ↓reduceIte, decide_eq_true_eq]
  dsimp only [MaxTCQuery.isVec, MaxTCQuery.isBit]
  simpa using indicatorCell_vec_iff false a i j x hx

private theorem encRat_two_three_bit_iff (b : Bool) (j : ℕ) :
    (encRat (if b then 3 else 2))[j]? = some true ↔
      j < 8 ∧ (if j = 3 then b else decide (j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 5 ∨ j = 7)) = true := by
  cases b with
  | true =>
    simp only [↓reduceIte, encRat_three_eq]
    by_cases hj : j < 8
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [List.getElem?_eq_none (by simp [show 8 ≤ j by omega])]
      simp [hj]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, encRat_two_eq]
    by_cases hj : j < 8
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [List.getElem?_eq_none (by simp [show 8 ≤ j by omega])]
      simp [hj]

/-- Valid-query semantic evaluation of `evalL .indicatorBit 18 N x 0 0 0 0`. -/
theorem indicatorBit_eval (a : MaxInstance) (i j : ℕ) {N : ℕ} (x : BitString N)
    (hx : List.ofFn x = encVecBitQuery encMaxInstance (i, j, a)) :
    evalL .indicatorBit 18 N x 0 0 0 0 = true ↔
      ∃ hi : i < a.entries.length, (encRat (maxIndicatorParams a ⟨i, hi⟩))[j]? = some true := by
  simp only [evalL, ↓reduceIte, decide_eq_true_eq]
  dsimp only [MaxTCQuery.isVec, MaxTCQuery.isBit]
  rw [indicatorCell_vec_iff true a i j x hx]
  have hhit : pIndicatorMaxHit true x (i + 1) = decide (i = a.maxIdx.val) :=
    Bool.eq_iff_iff.mpr
      ((indicatorMaxHit_vec_iff x a hx i).trans (Iff.of_eq decide_eq_true_eq.symm))
  have hpar (hi : i < a.entries.length) :
      maxIndicatorParams a ⟨i, hi⟩ = if decide (i = a.maxIdx.val) then 3 else 2 := by
    simp [maxIndicatorParams, Fin.ext_iff]
  simp only [Bool.not_true, Bool.false_or, hhit]
  exact ⟨fun ⟨hi, hj8, hb⟩ => ⟨hi, hpar hi ▸ (encRat_two_three_bit_iff _ j).mpr ⟨hj8, hb⟩⟩,
    fun ⟨hi, hb⟩ =>
      let ⟨hj8, hb'⟩ := (encRat_two_three_bit_iff _ j).mp (hpar hi ▸ hb)
      ⟨hi, hj8, hb'⟩⟩

private theorem encRat_intCast_eq (z : ℤ) :
    encRat (z : ℚ) = delimit (encIntBin z) ++ [true] := by
  have hnum : (z : ℚ).num = z := Rat.num_intCast z
  have hden : (z : ℚ).den = 1 := Rat.den_intCast z
  simp only [encRat_apply, encRatData, encProd_apply, hnum, hden, encNat_apply,
    show (1 : ℕ).bits = [true] from rfl]

private theorem paramCell_re (isBit : Bool) {N : ℕ} (x : BitString N) (i' j' : ℕ) :
    (∃ s < N, ∃ p < N, pParamCell true isBit x i' j' s p = true) ↔
      2 * i' + 2 * j' + 1 < N ∧ pFirstFalse x (2 * i') = true ∧
        pTermSpan x (2 * i') (2 * i' + 2 * j' + 1) = true ∧
        ∃ s < N, ∃ p < N, 2 * i' + 2 * j' + 1 < s ∧ s < p ∧ j' < p - s + 2 ∧
          pIsFrame true x s p = true ∧ pCountEq x s (i' + 1) = true ∧
          (if isBit then (if j' < p - s + 1 then xBit x (s + j') else true) else true) = true := by
  simp only [pParamCell, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨s, hs, p, hp, ⟨⟨⟨⟨⟨h1, h2, h3, _, h5⟩, hff⟩, hsp⟩, hfr'⟩, hc⟩, hb⟩ =>
      ⟨h1, hff, hsp, s, hs, p, hp, h2, h3, h5, hfr', hc, hb⟩,
    fun ⟨h1, hff, hsp, s, hs, p, hp, h2, h3, h5, hfr', hc, hb⟩ =>
      ⟨s, hs, p, hp, ⟨⟨⟨⟨⟨h1, h2, h3, hp, h5⟩, hff⟩, hsp⟩, hfr'⟩, hc⟩, hb⟩⟩

private theorem paramCell_eval (isBit : Bool) (a : MaxInstance) (i j : ℕ) {N : ℕ}
    (x : BitString N) (hx : List.ofFn x = encVecBitQuery encMaxInstance (i, j, a)) :
    (∃ i' < N, ∃ j' < N, ∃ s < N, ∃ p < N, pParamCell true isBit x i' j' s p = true) ↔
      ∃ hi : i < a.entries.length,
        j < (encRat (maxParams a ⟨i, hi⟩)).length ∧
        (isBit = true → (encRat (maxParams a ⟨i, hi⟩))[j]? = some true) := by
  have hx' : List.ofFn x = encVecBitQuery encIntList (i, j, a.entries) := hx
  have hN := length_ofFn_encVecBitQuery encIntList x a.entries hx'
  have hfr := pIsFrame_of_encVec_iff x a.entries hx'
  have hcnt := (sum_pIsTerm_vec_eq x a.entries hx').2.2
  have hl := a.length_le_encIntList
  have hfl (u : Fin a.entries.length) :
      2 * i + 2 * j + 1 + end1 a.entries u.val -
        (2 * i + 2 * j + 1 + start1 a.entries u.val) + 1 = frameLen a.entries[u.val] := by
    have := end1_eq_start1_add a.entries u
    have := start1_pos a.entries u.val
    have := start1_lt_end1 a.entries u
    omega
  have hrat_len (u : Fin a.entries.length) (hi : i < a.entries.length) (hui : u.val = i) :
      (encRat (maxParams a ⟨i, hi⟩)).length = frameLen a.entries[u.val] + 1 := by
    simp only [maxParams, encRat_intCast_eq, List.length_append, List.length_singleton, frameLen,
      ← hui, Fin.getElem_fin]
  simp_rw [paramCell_re]
  rw [exists_vec_prefix_iff x a hx]
  refine ⟨fun ⟨s, _, p, _, _, _, hjlt, hfr', hcnt', hbit⟩ => ?_, fun ⟨hi, hjlt, hbit⟩ => ?_⟩
  · obtain ⟨u, rfl, rfl⟩ := (hfr s p).mp hfr'
    simp only [pCountEq, hcnt u, Bool.and_eq_true, decide_eq_true_eq] at hcnt'
    have hui : u.val = i := by omega
    have hi : i < a.entries.length := hui ▸ u.isLt
    have hfl_u := hfl u
    have hrl_u := hrat_len u hi hui
    refine ⟨hi, by omega, fun his => ?_⟩
    subst his
    simp only [↓reduceIte, hfl_u] at hbit
    simp only [maxParams, encRat_intCast_eq, ← hui, Fin.getElem_fin]
    by_cases hjb : j < frameLen a.entries[u.val]
    · simp only [hjb, ↓reduceIte] at hbit
      rw [List.getElem?_append_left hjb, List.getElem?_eq_getElem hjb, Option.some.injEq,
        ← xBit_encVec_slice x a.entries hx' u j hjb]
      exact hbit
    · rw [show j = frameLen a.entries[u.val] by omega]
      exact (List.getElem?_append_right (le_refl (frameLen a.entries[u.val]))).trans
        (by simp [frameLen])
  · obtain ⟨hfr', _, hsp, hpN⟩ := pIsFrame_encVec_bounds x a.entries hx' ⟨i, hi⟩
    have hs1 := start1_pos a.entries i
    have hfl_u := hfl ⟨i, hi⟩
    have hrl_u := hrat_len ⟨i, hi⟩ hi rfl
    dsimp only at hfr' hsp hpN hfl_u hrl_u
    refine ⟨2 * i + 2 * j + 1 + start1 a.entries i, by omega,
      2 * i + 2 * j + 1 + end1 a.entries i, hpN, by omega, hsp, by omega, hfr',
      by simp [pCountEq, show 2 * i + 2 * j + 1 + start1 a.entries i ≤ N by omega,
        show i + 1 < N by omega, hcnt ⟨i, hi⟩], ?_⟩
    cases isBit
    · rfl
    · simp only [↓reduceIte, hfl_u]
      by_cases hjb : j < frameLen a.entries[i]
      · have hb : (delimit (encIntBin a.entries[i]) ++ [true])[j]? = some true := by
          simpa only [maxParams, encRat_intCast_eq, Fin.getElem_fin] using hbit rfl
        rw [List.getElem?_append_left hjb, List.getElem?_eq_getElem hjb, Option.some.injEq] at hb
        simp only [hjb, ↓reduceIte]
        exact (xBit_encVec_slice x a.entries hx' ⟨i, hi⟩ j hjb).trans hb
      · simp [hjb]

/-- Valid-query semantic evaluation of `evalL .paramLen 18 N x 0 0 0 0`. -/
theorem paramLen_eval (a : MaxInstance) (i j : ℕ) {N : ℕ} (x : BitString N)
    (hx : List.ofFn x = encVecBitQuery encMaxInstance (i, j, a)) :
    evalL .paramLen 18 N x 0 0 0 0 = true ↔
      ∃ hi : i < a.entries.length, j < (encRat (maxParams a ⟨i, hi⟩)).length := by
  simp only [evalL, ↓reduceIte, decide_eq_true_eq]
  dsimp only [MaxTCQuery.isVec, MaxTCQuery.isBit]
  rw [paramCell_eval false a i j x hx]
  simp

/-- Valid-query semantic evaluation of `evalL .paramBit 18 N x 0 0 0 0`. -/
theorem paramBit_eval (a : MaxInstance) (i j : ℕ) {N : ℕ} (x : BitString N)
    (hx : List.ofFn x = encVecBitQuery encMaxInstance (i, j, a)) :
    evalL .paramBit 18 N x 0 0 0 0 = true ↔
      ∃ hi : i < a.entries.length, (encRat (maxParams a ⟨i, hi⟩))[j]? = some true := by
  simp only [evalL, ↓reduceIte, decide_eq_true_eq]
  dsimp only [MaxTCQuery.isVec, MaxTCQuery.isBit]
  rw [paramCell_eval true a i j x hx]
  refine exists_congr fun hi => ⟨fun h => h.2 rfl, fun h => ⟨?_, fun _ => h⟩⟩
  by_contra hge
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
  cases h

private theorem initCell_eval (isBit : Bool) (a : MaxInstance) (i j : ℕ) {N : ℕ}
    (x : BitString N) (hx : List.ofFn x = encVecBitQuery encMaxInstance (i, j, a)) :
    (∃ i' < N, ∃ j' < N, ∃ m < N, pInitCell isBit x i' j' m = true) ↔
      i < a.entries.length ∧ j < 5 + a.entries.length.size ∧
        (isBit = true → rawInvRatBit a.entries.length j = true) := by
  have hx' : List.ofFn x = encVecBitQuery encIntList (i, j, a.entries) := hx
  have hsum := (sum_pIsTerm_vec_eq x a.entries hx').1
  have hN := length_ofFn_encVecBitQuery encIntList x a.entries hx'
  have hl := a.length_le_encIntList
  have h2 := a.two_le_length
  have hre : (∃ i' < N, ∃ j' < N, ∃ m < N, pInitCell isBit x i' j' m = true) ↔
      ∃ i' < N, ∃ j' < N, 2 * i' + 2 * j' + 1 < N ∧ pFirstFalse x (2 * i') = true ∧
        pTermSpan x (2 * i') (2 * i' + 2 * j' + 1) = true ∧
        ∃ m < N, 0 < m ∧ m + 1 < N ∧ i' < m ∧ j' < 5 + m.size ∧
          (!isBit || rawInvRatBit m j') = true ∧ pCountEq x N (m + 1) = true := by
    refine exists_congr fun i' => and_congr_right fun _ =>
      exists_congr fun j' => and_congr_right fun _ => ?_
    simp only [pInitCell, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨m, hmN, ⟨⟨⟨⟨h1, h2', h3, h4, h5, h6⟩, hff⟩, hsp⟩, hcnt⟩⟩
      exact ⟨h1, hff, hsp, m, hmN, h2', h3, h4, h5, h6, hcnt⟩
    · rintro ⟨h1, hff, hsp, m, hmN, h2', h3, h4, h5, h6, hcnt⟩
      exact ⟨m, hmN, ⟨⟨⟨⟨h1, h2', h3, h4, h5, h6⟩, hff⟩, hsp⟩, hcnt⟩⟩
  rw [hre, exists_vec_prefix_iff x a hx]
  constructor
  · rintro ⟨m, _, _, _, him, hjsz, hraw, hcnt⟩
    simp only [pCountEq, hsum, Bool.and_eq_true, decide_eq_true_eq] at hcnt
    obtain rfl : m = a.entries.length := by omega
    refine ⟨him, hjsz, fun his => ?_⟩
    subst his
    simpa using hraw
  · rintro ⟨hi, hj, hraw⟩
    refine ⟨a.entries.length, by omega, by omega, by omega, hi, hj, ?_, ?_⟩
    · cases isBit
      · rfl
      · simpa using hraw rfl
    · simp [pCountEq, show a.entries.length + 1 < N by omega, hsum]

/-- Valid-query semantic evaluation of `evalL .initLen 18 N x 0 0 0 0`. -/
theorem initLen_eval (a : MaxInstance) (i j : ℕ) {N : ℕ} (x : BitString N)
    (hx : List.ofFn x = encVecBitQuery encMaxInstance (i, j, a)) :
    evalL .initLen 18 N x 0 0 0 0 = true ↔
      i < a.entries.length ∧ j < (encRat ((a.entries.length : ℚ)⁻¹)).length := by
  have hm : 0 < a.entries.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) a.two_le_length
  simp only [evalL, ↓reduceIte, decide_eq_true_eq]
  dsimp only [MaxTCQuery.isBit]
  rw [initCell_eval false a i j x hx, encRat_inv_length hm]
  simp

/-- Valid-query semantic evaluation of `evalL .initBit 18 N x 0 0 0 0`. -/
theorem initBit_eval (a : MaxInstance) (i j : ℕ) {N : ℕ} (x : BitString N)
    (hx : List.ofFn x = encVecBitQuery encMaxInstance (i, j, a)) :
    evalL .initBit 18 N x 0 0 0 0 = true ↔
      i < a.entries.length ∧ (encRat ((a.entries.length : ℚ)⁻¹))[j]? = some true := by
  have hm : 0 < a.entries.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) a.two_le_length
  simp only [evalL, ↓reduceIte, decide_eq_true_eq]
  dsimp only [MaxTCQuery.isBit]
  rw [initCell_eval true a i j x hx, encRat_inv_getElem?_iff hm]
  simp

end Cslib.Complexity.ContinuousTime
