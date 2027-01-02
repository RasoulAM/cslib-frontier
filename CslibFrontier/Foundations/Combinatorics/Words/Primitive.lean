/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Words.Power
public import Mathlib.Data.List.Rotate

import CslibFrontier.Foundations.Combinatorics.Words.DefectTheorem

/-!
# Primitive words

A finite word is *primitive* if it is nonempty and equals none of its nontrivial cyclic
rotations. Equivalently, it is nonempty and not a proper power `zⁿ = wordPow z n` (`n ≠ 1`) of
another word;
the equivalence uses the two-word defect theorem (`uv = vu` iff `u` and `v` are powers of a
common word). Every nonempty word is a power of a unique primitive word, its primitive root
([Choffrut–Karhumäki, Theorem 2.1][ChoffrutKarhumaki1997]); uniqueness uses the Fine–Wilf
periodicity lemma `List.HasPeriod.gcd`.

## Main definitions

* `Cslib.Combinatorics.Words.IsPrimitive`: nonempty words that equal no nontrivial rotation.
* `Cslib.Combinatorics.Words.primitiveRoot`: the primitive root `ρ(w)` of a nonempty word.

## Main results

* `Cslib.Combinatorics.Words.isPrimitive_iff_forall_wordPow`: a word is primitive iff it is
  nonempty and not a proper power.
* `Cslib.Combinatorics.Words.exists_isPrimitive_pow`: every nonempty word is a power of a
  primitive word.
* `Cslib.Combinatorics.Words.wordPow_eq_wordPow_iff_of_isPrimitive`,
  `Cslib.Combinatorics.Words.primitiveRoot_eq_iff`: uniqueness of the primitive root; every
  nonempty word is a power of exactly one primitive word.
* `Cslib.Combinatorics.Words.primitiveRoot_wordPow`: `ρ(rᵏ) = ρ(r)` for `k ≠ 0`.
* `Cslib.Combinatorics.Words.isPrimitive_of_count_eq_one`: a word in which some letter occurs
  exactly once is primitive.

## References

* [C. Choffrut and J. Karhumäki, *Combinatorics of Words*, Handbook of Formal Languages, Vol. 1,
  Ch. 6][ChoffrutKarhumaki1997]
-/

public section

namespace Cslib.Combinatorics.Words

variable {α : Type*}

/-- A nonempty finite word `w` is primitive if no nontrivial cyclic rotation equals `w`. -/
@[expose] def IsPrimitive (w : List α) : Prop :=
  0 < w.length ∧ ∀ k : ℕ, 0 < k → k < w.length → w.rotate k ≠ w

/-- A word is primitive iff it is nonempty and not a proper power of another word. -/
theorem isPrimitive_iff_forall_wordPow {w : List α} :
    IsPrimitive w ↔ w ≠ [] ∧ ∀ (z : List α) (n : ℕ), wordPow z n = w → n = 1 := by
  constructor
  · rintro ⟨hpos, hrot⟩
    refine ⟨List.ne_nil_of_length_pos hpos, fun z n hzn => ?_⟩
    subst hzn
    rw [wordPow_length] at hpos hrot
    obtain _ | _ | n := n
    · simp at hpos
    · rfl
    · have hz : 0 < z.length := Nat.pos_of_mul_pos_left hpos
      have hlt : z.length < (n + 1 + 1) * z.length := by
        have := Nat.mul_le_mul_right z.length (show 2 ≤ n + 1 + 1 by omega)
        omega
      refine (hrot z.length hz hlt ?_).elim
      rw [wordPow, List.replicate_succ, List.flatten_cons, List.rotate_append_length_eq]
      exact ((append_eq_append_comm_iff_exists_common_root _ _).mpr
        ⟨z, 1, n + 1, by simp, rfl⟩).symm
  · rintro ⟨hne, hpow⟩
    refine ⟨List.length_pos_of_ne_nil hne, fun k hk0 hkl hrot => ?_⟩
    rw [List.rotate_eq_drop_append_take hkl.le] at hrot
    obtain ⟨t, i, j, hi, hj⟩ := (append_eq_append_comm_iff_exists_common_root
      (w.take k) (w.drop k)).mp (by rw [List.take_append_drop]; exact hrot.symm)
    have hij := hpow t (i + j) (by
      rw [wordPow, List.replicate_add, List.flatten_append, ← hi, ← hj, List.take_append_drop])
    have hilen := congrArg List.length hi
    have hjlen := congrArg List.length hj
    rw [show (List.replicate i t).flatten = wordPow t i from rfl, wordPow_length,
      List.length_take] at hilen
    rw [show (List.replicate j t).flatten = wordPow t j from rfl, wordPow_length,
      List.length_drop] at hjlen
    rcases Nat.add_eq_one_iff.mp hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- A word in which some letter occurs exactly once is primitive. -/
theorem isPrimitive_of_count_eq_one [BEq α] {w : List α} {a : α} (h : w.count a = 1) :
    IsPrimitive w := by
  refine isPrimitive_iff_forall_wordPow.mpr ⟨?_, fun z n hzn => ?_⟩
  · rintro rfl
    simp at h
  · rw [← hzn, wordPow_count] at h
    exact Nat.eq_one_of_mul_eq_one_right h

/-- Every nonempty word is a power of a primitive word. -/
theorem exists_isPrimitive_pow {w : List α} (hw : w ≠ []) :
    ∃ z, IsPrimitive z ∧ ∃ n, w = wordPow z n := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    by_cases hprim : IsPrimitive w
    · exact ⟨w, hprim, 1, by simp [wordPow]⟩
    simp only [isPrimitive_iff_forall_wordPow, hw, ne_eq, not_false_eq_true, true_and,
      not_forall] at hprim
    obtain ⟨z, n, hzn, hn1⟩ := hprim
    have hz : z ≠ [] := by
      rintro rfl
      exact hw (by simpa [wordPow] using hzn.symm)
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hw (by simpa [wordPow] using hzn.symm)
    have hlt : z.length < k := by
      rw [← hlen, ← hzn, wordPow_length]
      have := List.length_pos_of_ne_nil hz
      calc z.length < 2 * z.length := by omega
        _ ≤ n * z.length := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨y, hy, m, rfl⟩ := ih _ hlt hz rfl
    exact ⟨y, hy, m * n, by rw [← hzn, wordPow_mul]⟩

/-- A primitive word has no period that is a proper divisor of its length. -/
private theorem IsPrimitive.length_eq_of_hasPeriod {y : List α} (hy : IsPrimitive y) {g : ℕ}
    (hper : y.HasPeriod g) (hdvd : g ∣ y.length) : y.length = g := by
  have hk := (isPrimitive_iff_forall_wordPow.mp hy).2 _ _
    (eq_wordPow_take_of_hasPeriod hper hdvd).symm
  rw [← Nat.div_mul_cancel hdvd, hk, one_mul]

/-- **Uniqueness of the primitive root** [ChoffrutKarhumaki1997, Theorem 2.1, p. 335]: if
`zⁿ = z'ᵐ` with `z` and `z'` primitive and `n ≠ 0`, then `z = z'` and `n = m`. -/
theorem wordPow_eq_wordPow_iff_of_isPrimitive {z z' : List α} (hz : IsPrimitive z)
    (hz' : IsPrimitive z') {n m : ℕ} (hn : n ≠ 0) :
    wordPow z n = wordPow z' m ↔ z = z' ∧ n = m := by
  refine ⟨fun h => ?_, fun ⟨hzz, hnm⟩ => hzz ▸ hnm ▸ rfl⟩
  have hp := hz.1
  have hq := hz'.1
  have hlen := congrArg List.length h
  rw [wordPow_length, wordPow_length] at hlen
  suffices hzz : z = z' by
    subst hzz
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hp hlen⟩
  have hm : m ≠ 0 := by
    rintro rfl
    have := Nat.mul_pos (Nat.pos_of_ne_zero hn) hp
    omega
  by_cases hn1 : n = 1
  · subst hn1
    rw [wordPow_one] at h
    obtain rfl := (isPrimitive_iff_forall_wordPow.mp hz).2 _ _ h.symm
    rwa [wordPow_one] at h
  by_cases hm1 : m = 1
  · subst hm1
    rw [wordPow_one] at h
    exact (hn1 ((isPrimitive_iff_forall_wordPow.mp hz').2 _ _ h)).elim
  set w := wordPow z n with hw
  have hpw : w.HasPeriod z.length := hasPeriod_wordPow n z
  have hqw : w.HasPeriod z'.length := h ▸ hasPeriod_wordPow m z'
  have hwl : w.length = n * z.length := wordPow_length z n
  have hg := hpw.gcd hqw (by
    have := Nat.mul_le_mul_right z.length (show 2 ≤ n by omega)
    have := Nat.mul_le_mul_right z'.length (show 2 ≤ m by omega)
    omega)
  -- A primitive prefix of `w` whose length is a multiple of the gcd has length the gcd.
  have key : ∀ y : List α, IsPrimitive y → y <+: w → z.length.gcd z'.length ∣ y.length →
      y = w.take (z.length.gcd z'.length) := by
    intro y hy hyw hdvd
    have hyl := hy.length_eq_of_hasPeriod (hg.infix hyw.isInfix) hdvd
    rw [List.prefix_iff_eq_take.mp hyw, hyl]
  have hzw : z <+: w := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero hn)
    exact ⟨wordPow z k, (wordPow_succ' z k).symm⟩
  have hz'w : z' <+: w := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero hm)
    exact ⟨wordPow z' k, by rw [← wordPow_succ']; exact h.symm⟩
  exact (key z hz hzw (Nat.gcd_dvd_left _ _)).trans (key z' hz' hz'w (Nat.gcd_dvd_right _ _)).symm

/-- The *primitive root* `ρ(w)` of a nonempty word `w`: the unique primitive word of which `w` is a
power (`primitiveRoot_eq_iff`). It is `[]` for `w = []`. -/
noncomputable def primitiveRoot (w : List α) : List α :=
  if hw : w = [] then [] else Classical.choose (exists_isPrimitive_pow hw)

/-- **Primitive roots** [ChoffrutKarhumaki1997, Theorem 2.1, p. 335]: every nonempty word `w` is
a power of a unique primitive word, its primitive root `ρ(w)`. -/
theorem primitiveRoot_eq_iff {w z : List α} (hw : w ≠ []) :
    primitiveRoot w = z ↔ IsPrimitive z ∧ ∃ n, w = wordPow z n := by
  have hspec := Classical.choose_spec (exists_isPrimitive_pow hw)
  simp only [primitiveRoot, hw, ↓reduceDIte]
  refine ⟨fun h => h ▸ hspec, fun ⟨hz, n, hwn⟩ => ?_⟩
  obtain ⟨n', hwn'⟩ := hspec.2
  have hn' : n' ≠ 0 := by
    rintro rfl
    exact hw hwn'
  exact ((wordPow_eq_wordPow_iff_of_isPrimitive hspec.1 hz hn').mp (hwn' ▸ hwn)).1

/-- A nonzero power of a word has the same primitive root. -/
theorem primitiveRoot_wordPow (r : List α) {k : ℕ} (hk : k ≠ 0) :
    primitiveRoot (wordPow r k) = primitiveRoot r := by
  rcases eq_or_ne r [] with rfl | hr
  · rw [wordPow_nil]
  obtain ⟨hρ, n, hrn⟩ := (primitiveRoot_eq_iff hr).mp rfl
  have hne : wordPow r k ≠ [] := by
    rw [← List.length_pos_iff, wordPow_length]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hk) (List.length_pos_iff.mpr hr)
  refine (primitiveRoot_eq_iff hne).mpr ⟨hρ, n * k, ?_⟩
  rw [wordPow_mul, ← hrn]

end Cslib.Combinatorics.Words
