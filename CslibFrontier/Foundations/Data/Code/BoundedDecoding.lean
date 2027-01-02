/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Data.List.Sublists
public import CslibFrontier.Foundations.Data.Code.HammingCode
import CslibFrontier.Foundations.Data.Hamming

/-!
# Bounded-distance search and binary syndrome decoding

Algorithms 2.5.1–2.5.3 of [GuruswamiRudraSudan2025]. Search enumerates errors by
weight and support. The syndrome decoder uses one-based column
numbers, so syndrome zero leaves the input unchanged. The machine programs are in
Algorithms.WordRAM.HammingDecoding and Algorithms.WordRAM.DecoderBoost.
-/

public section

namespace Cslib.Code

open Function Matrix

variable {n r : ℕ} {α : Type*}

/-- Enumerate the radius-`t` ball by at most `t` single-coordinate replacements. -/
def editBall (alphabet : List α) (x : Fin n → α) : ℕ → List (Fin n → α)
  | 0 => [x]
  | t + 1 => (editBall alphabet x t).flatMap fun y =>
      y :: (List.finRange n).flatMap fun i => alphabet.map fun a => update y i a

theorem mem_editBall_iff [DecidableEq α] {alphabet : List α} (ha : ∀ a, a ∈ alphabet)
    {x y : Fin n → α} {t : ℕ} : y ∈ editBall alphabet x t ↔ hammingDist x y ≤ t := by
  induction t generalizing y with
  | zero => simp [editBall, eq_comm]
  | succ t ih =>
    simp only [editBall, List.mem_flatMap, List.mem_cons, List.mem_finRange, true_and,
      List.mem_map, ha, ih]
    constructor
    · rintro ⟨z, hz, rfl | ⟨i, a, rfl⟩⟩
      · exact Nat.le_succ_of_le hz
      · refine (hammingDist_triangle x z _).trans (Nat.add_le_add hz ?_)
        by_cases h : z i = a
        · simp [← h]
        · exact (hammingDist_update_of_ne h).le
    · intro h
      obtain ⟨z, hz, hzy⟩ := exists_hammingDist_le_and_hammingDist_le (s := 1) h
      refine ⟨z, hz, ?_⟩
      by_cases hy : z = y
      · exact Or.inl hy.symm
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      exact Or.inr ⟨i, y i, update_eq_of_hammingDist_le_one hzy hi⟩

/-- Exact candidate count including duplicates. -/
theorem length_editBall (alphabet : List α) (x : Fin n → α) (t : ℕ) :
    (editBall alphabet x t).length = (n * alphabet.length + 1) ^ t := by
  induction t with
  | zero => simp [editBall]
  | succ t ih =>
    simp [editBall, List.length_flatMap, List.map_const', ih, pow_succ]

/-- Run a codeword-valued decoder on every edited input and retain the first output
within the enlarged radius. -/
def boostDecoder [DecidableEq α] {C : Set (Fin n → α)} (D : (Fin n → α) → C)
    (alphabet : List α) (e c : ℕ) (y : Fin n → α) : Option C :=
  ((editBall alphabet y c).map D).find? fun x => decide (hammingDist x.val y ≤ e + c)

/-- Corrected Exercise 2.27: the enlarged balls must still be disjoint. A decoder
for radius `e` alone does not imply this. -/
theorem boostDecoder_eq_some [DecidableEq α] {C : Set (Fin n → α)} {D : (Fin n → α) → C}
    {alphabet : List α} (ha : ∀ a, a ∈ alphabet) {e c : ℕ}
    (hd : 2 * ((e + c : ℕ) : ℕ∞) < minDist C)
    (hD : ∀ (x : C) y, hammingDist x.val y ≤ e → D y = x)
    (x : C) (y : Fin n → α) (h : hammingDist x.val y ≤ e + c) :
    boostDecoder D alphabet e c y = some x := by
  obtain ⟨z, hz, hy⟩ := exists_hammingDist_le_and_hammingDist_le h
  rw [hammingDist_comm] at hy
  have hx : x ∈ (editBall alphabet y c).map D :=
    List.mem_map.mpr ⟨z, (mem_editBall_iff ha).mpr hy, hD x z hz⟩
  unfold boostDecoder
  cases he : ((editBall alphabet y c).map D).find?
      (fun w => decide (hammingDist w.val y ≤ e + c)) with
  | none => exact False.elim (List.find?_eq_none.mp he x hx (by simp [h]))
  | some w =>
    have hw : hammingDist w.val y ≤ e + c := by simpa using List.find?_some he
    exact congrArg some (Subtype.ext
      (eq_of_hammingDist_le_of_two_mul_lt_minDist hd w.property x.property hw h))

/-- A decoder cannot correct overlapping balls. In particular the distance
hypothesis for boosting is necessary even for unrestricted computation. -/
theorem two_mul_lt_minDist_of_decoder [DecidableEq α] {C : Set (Fin n → α)}
    {t : ℕ} (D : (Fin n → α) → Option C)
    (hD : ∀ (x : C) y, hammingDist x.val y ≤ t → D y = some x) :
    2 * (t : ℕ∞) < minDist C := by
  rw [two_mul, ← Nat.cast_add, natCast_lt_minDist_iff]
  intro x hx y hy hne
  by_contra! h
  obtain ⟨z, hz, hw⟩ := exists_hammingDist_le_and_hammingDist_le h
  rw [hammingDist_comm] at hw
  exact hne (congrArg Subtype.val (Option.some.inj
    ((hD ⟨x, hx⟩ z hz).symm.trans (hD ⟨y, hy⟩ z hw))))

/-- The printed radius in Exercise 2.27 forces a code of size at most one. -/
theorem subsingleton_of_decoder_length_add [DecidableEq α] {C : Set (Fin n → α)}
    {c : ℕ} (D : (Fin n → α) → Option C)
    (hD : ∀ (x : C) y, hammingDist x.val y ≤ n + c → D y = some x) :
    C.Subsingleton := by
  have hd := two_mul_lt_minDist_of_decoder D hD
  rw [two_mul, ← Nat.cast_add, natCast_lt_minDist_iff] at hd
  intro x hx y hy
  by_contra h
  have hl := hd x hx y hy h
  have hu := hammingDist_le_card_fintype (x := x) (y := y)
  rw [Fintype.card_fin] at hu
  omega

private theorem find_codeword_iff [DecidableEq α] {C : Set (Fin n → α)}
    [inst : DecidablePred (· ∈ C)] {x y : Fin n → α} {t : ℕ} {l : List (Fin n → α)}
    (hl : ∀ z, z ∈ l ↔ hammingDist z y ≤ t) (hd : 2 * (t : ℕ∞) < minDist C) :
    l.find? (fun z => decide (z ∈ C)) = some x ↔ x ∈ C ∧ hammingDist x y ≤ t := by
  constructor
  · intro h
    exact ⟨by simpa using List.find?_some h, (hl x).mp (List.mem_of_find?_eq_some h)⟩
  · rintro ⟨hx, hxy⟩
    cases h : l.find? (fun z => decide (z ∈ C)) with
    | none => exact False.elim (List.find?_eq_none.mp h x ((hl x).mpr hxy) (by simp [hx]))
    | some z =>
      exact congrArg some (eq_of_hammingDist_le_of_two_mul_lt_minDist hd
        (by simpa using List.find?_some h) hx ((hl z).mp (List.mem_of_find?_eq_some h)) hxy)

variable {F : Type*} [Field F] [DecidableEq F]

private def errorsOn (alphabet : List F) : List (Fin n) → List (Fin n → F)
  | [] => [0]
  | i :: s => (errorsOn alphabet s).flatMap fun z =>
      (alphabet.filter (· != 0)).map fun a => update z i a

private theorem mem_errorsOn {alphabet : List F} (ha : ∀ a, a ∈ alphabet)
    {s : List (Fin n)} (hs : s.Nodup) (z : Fin n → F) :
    z ∈ errorsOn alphabet s ↔ ∀ i, z i ≠ 0 ↔ i ∈ s := by
  induction s generalizing z with
  | nil => simp [errorsOn, funext_iff]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp hs
    simp only [errorsOn, List.mem_flatMap, List.mem_map, List.mem_filter, ha,
      true_and, bne_iff_ne, ih hs, List.mem_cons]
    constructor
    · rintro ⟨w, hw, a, ha, rfl⟩ j
      by_cases hj : j = i
      · simp [hj, ha]
      · simp [hj, hw]
    · intro hz
      refine ⟨update z i 0, ?_, z i, (hz i).mpr (Or.inl rfl), by simp⟩
      intro j
      by_cases hj : j = i
      · simp [hj, hi]
      · simp [hj, hz]

/-- Enumerate errors by weight, then by support, then by the nonzero symbols on
that support, as in Algorithm 2.5.2. -/
def errorsUpTo (alphabet : List F) (n t : ℕ) : List (Fin n → F) :=
  (List.range (t + 1)).flatMap fun i =>
    (List.sublistsLen i (List.finRange n)).flatMap (errorsOn alphabet)

theorem mem_errorsUpTo_iff {alphabet : List F} (ha : ∀ a, a ∈ alphabet)
    {t : ℕ} (z : Fin n → F) : z ∈ errorsUpTo alphabet n t ↔ hammingNorm z ≤ t := by
  simp only [errorsUpTo, List.mem_flatMap, List.mem_range, Nat.lt_succ_iff, List.mem_sublistsLen]
  constructor
  · rintro ⟨i, hi, s, ⟨hs, rfl⟩, hz⟩
    have hn := hs.nodup (List.nodup_finRange n)
    have he : Finset.univ.filter (fun j => z j ≠ 0) = s.toFinset := by
      ext j
      simpa using (mem_errorsOn ha hn z).mp hz j
    rw [hammingNorm, he, List.toFinset_card_of_nodup hn]
    exact hi
  · intro h
    let s := (List.finRange n).filter fun j => decide (z j ≠ 0)
    have hs : s.Sublist (List.finRange n) := List.filter_sublist
    have hn := hs.nodup (List.nodup_finRange n)
    refine ⟨s.length, ?_, s, ⟨hs, rfl⟩, (mem_errorsOn ha hn z).mpr (by simp [s])⟩
    rw [← List.toFinset_card_of_nodup hn]
    simpa [s, List.toFinset_filter, hammingNorm] using h

private theorem length_errorsOn (alphabet : List F) (s : List (Fin n)) :
    (errorsOn alphabet s).length = (alphabet.filter (· != 0)).length ^ s.length := by
  induction s with
  | nil => simp [errorsOn]
  | cons i s ih => simp [errorsOn, List.length_flatMap, List.map_const', ih, pow_succ]

/-- The exact search volume. For an alphabet listing each symbol once, the filtered
list has length `q - 1`. -/
theorem length_errorsUpTo (alphabet : List F) (n t : ℕ) :
    (errorsUpTo alphabet n t).length =
      ∑ i ∈ Finset.range (t + 1), n.choose i * (alphabet.filter (· != 0)).length ^ i := by
  rw [errorsUpTo, List.length_flatMap, ← List.sum_toFinset _ List.nodup_range]
  refine Finset.sum_congr (by ext; simp) fun i _ => ?_
  rw [List.length_flatMap]
  have he : ((List.sublistsLen i (List.finRange n)).map
      (fun s => (errorsOn alphabet s).length)) =
      (List.sublistsLen i (List.finRange n)).map
        (fun _ => (alphabet.filter (· != 0)).length ^ i) := by
    refine List.map_congr_left fun s hs => ?_
    rw [length_errorsOn, (List.mem_sublistsLen.mp hs).2]
  rw [he, List.map_const', List.sum_replicate, List.length_sublistsLen, List.length_finRange,
    smul_eq_mul]

private theorem mem_sub_errorsUpTo_iff {alphabet : List F} (ha : ∀ a, a ∈ alphabet)
    {t : ℕ} (x y : Fin n → F) :
    x ∈ (errorsUpTo alphabet n t).map (y - ·) ↔ hammingDist x y ≤ t := by
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [hammingDist_comm, ← ForMathlib.hammingNorm_sub, sub_sub_cancel]
    exact (mem_errorsUpTo_iff ha z).mp hz
  · intro h
    refine ⟨y - x, (mem_errorsUpTo_iff ha _).mpr ?_, sub_sub_cancel _ _⟩
    rwa [ForMathlib.hammingNorm_sub, hammingDist_comm]

/-- Search for a word passing all parity checks within the given radius. -/
def decodeBySearch (H : Matrix (Fin r) (Fin n) F) (alphabet : List F) (t : ℕ) (y : Fin n → F) :=
  ((errorsUpTo alphabet n t).map (y - ·)).find? fun z => decide (z ∈ parityCheckCode H)

theorem decodeBySearch_eq_some_iff {H : Matrix (Fin r) (Fin n) F} {alphabet : List F}
    (ha : ∀ a, a ∈ alphabet) {t : ℕ}
    (hd : 2 * (t : ℕ∞) < minDist (parityCheckCode H : Set (Fin n → F))) (x y : Fin n → F) :
    decodeBySearch H alphabet t y = some x ↔ x ∈ parityCheckCode H ∧ hammingDist x y ≤ t := by
  refine find_codeword_iff (x := x)
    (inst := fun z => inferInstanceAs (Decidable (z ∈ parityCheckCode H)))
    (l := (errorsUpTo alphabet n t).map (y - ·)) (y := y)
    (fun z => mem_sub_errorsUpTo_iff ha z y) hd

/-- Try the received word and then flip each bit in turn. -/
def decodeByFlip (y : Fin n → Bool) :=
  (y :: (List.finRange n).map fun i => update y i (!y i)).find? fun z =>
    decide (z ∈ parityCheckCode (hammingCheckMatrix n))

private theorem two_lt_hamming (n : ℕ) :
    2 * ((1 : ℕ) : ℕ∞) < minDist (parityCheckCode (hammingCheckMatrix n) : Set (Fin n → Bool)) :=
  lt_of_lt_of_le (by decide) (three_le_minDist_hammingParityCheckCode n)

theorem decodeByFlip_eq_some_iff (x y : Fin n → Bool) :
    decodeByFlip y = some x ↔ x ∈ parityCheckCode (hammingCheckMatrix n) ∧
      hammingDist x y ≤ 1 := by
  refine find_codeword_iff
    (inst := fun z => inferInstanceAs (Decidable (z ∈ parityCheckCode (hammingCheckMatrix n))))
    (l := y :: (List.finRange n).map fun i => update y i (!y i))
    (y := y) ?_ (two_lt_hamming n)
  intro z
  rw [hammingDist_comm]
  simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · simp
    · exact (hammingDist_update_of_ne (by cases y i <;> decide : y i ≠ !y i)).le
  · intro h
    by_cases hz : y = z
    · exact Or.inl hz.symm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Or.inr ⟨i, update_not_eq_of_hammingDist_le_one h hi⟩

/-- Read the syndrome as a binary numeral, flip the indicated bit if present, and verify. -/
def decodeHamming (y : Fin n → Bool) : Option (Fin n → Bool) :=
  let b := (BitString.equivFin _ (syndrome (hammingCheckMatrix n) y)).val
  let z := fun i : Fin n => if i.val + 1 = b then !y i else y i
  if z ∈ parityCheckCode (hammingCheckMatrix n) then some z else none

private theorem syndrome_index_of_one {x y : Fin n → Bool}
    (hx : x ∈ parityCheckCode (hammingCheckMatrix n)) (h : hammingDist x y ≤ 1)
    {i : Fin n} (hi : x i ≠ y i) :
    (BitString.equivFin _ (syndrome (hammingCheckMatrix n) y)).val = i.val + 1 := by
  have hy : y = x + Pi.single i 1 := by
    rw [← update_not_eq_of_hammingDist_le_one h hi]
    funext j
    by_cases hj : j = i
    · subst j
      simp only [update_self, Pi.add_apply, Pi.single_eq_same]
      cases x i <;> rfl
    · simp [hj]
  rw [hy, syndrome_eq, mulVec_add, mem_parityCheckCode.mp hx, zero_add, mulVec_single_one]
  change (BitString.equivFin _ (BitString.indexBits
    (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)))).val = _
  simp [BitString.indexBits]

/-- The syndrome decoder returns precisely the codeword at distance at most one, also
for shortened codes where the indicated position may lie outside the block. -/
theorem decodeHamming_eq_some_iff (x y : Fin n → Bool) :
    decodeHamming y = some x ↔ x ∈ parityCheckCode (hammingCheckMatrix n) ∧
      hammingDist x y ≤ 1 := by
  unfold decodeHamming
  dsimp only
  let b := (BitString.equivFin _ (syndrome (hammingCheckMatrix n) y)).val
  let z := fun i : Fin n => if i.val + 1 = b then !y i else y i
  change (if z ∈ parityCheckCode (hammingCheckMatrix n) then some z else none) = _ ↔ _
  constructor
  · split
    · intro heq
      rw [← Option.some.inj heq]
      refine ⟨by assumption, ?_⟩
      by_cases hz : z = y
      · simp [hz]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      have hi' : i.val + 1 = b := by by_contra hn; simp [z, hn] at hi
      exact (hammingDist_eq_one_iff.mpr ⟨i, hi, fun j hj => by
        simp [z, ← hi', Fin.val_inj, hj]⟩).le
    · simp
  · rintro ⟨hx, h⟩
    have hz : z = x := by
      by_cases he : x = y
      · subst x
        have hb : b = 0 := by
          simp [b, mem_parityCheckCode.mp hx, BitString.val_equivFin_eq_sum,
            show (0 : Bool) = false from rfl]
        simp [z, hb]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp he
      have hb : b = i.val + 1 := syndrome_index_of_one hx h hi
      rw [hammingDist_comm] at h
      exact (show z = update y i (!y i) by
        funext j
        by_cases hj : j = i <;> simp [z, hb, Fin.val_inj, hj]).trans
          (update_not_eq_of_hammingDist_le_one h (Ne.symm hi))
    simp [hz, hx]

/-- Under the decoding promise, the unverified bit flip already gives the sent word. -/
theorem hamming_flip_eq {x y : Fin n → Bool}
    (hx : x ∈ parityCheckCode (hammingCheckMatrix n)) (h : hammingDist x y ≤ 1)
    (i : Fin n) :
    (if i.val + 1 = (BitString.equivFin _ (syndrome (hammingCheckMatrix n) y)).val
      then !y i else y i) = x i := by
  have he := (decodeHamming_eq_some_iff x y).mpr ⟨hx, h⟩
  unfold decodeHamming at he
  dsimp only at he
  split at he
  · exact congrFun (Option.some.inj he) i
  · contradiction

end Cslib.Code
