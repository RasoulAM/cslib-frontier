/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.NearestDecoding
public import CslibFrontier.Foundations.Data.Code.TreeCode.Basic
import Mathlib.Tactic.Linarith

/-!
# Nearest-codeword suffix decoding for tree codes

This module develops nearest-codeword decoding for online tree codes, reusing
`Cslib.BitString.IsNearestDecoder` from `CslibFrontier.Foundations.Data.Code.NearestDecoding`.

The core observation is that because `Cslib.Code.TreeCode.encodeVec` is online, two messages
`D r` and `m` that first diverge at index `j` have identical encoded prefixes strictly before `j`,
so minimizing full Hamming distance to the received word `r` minimizes suffix Hamming distance from
`j` onward (`Cslib.Code.TreeCode.suffixHammingDist_le_of_isNearestDecoder`). Combined with the
tree-code distance bound and the suffix triangle inequality, any decoding error starting at `j`
requires at least `δ * (n - j) / 2` channel corruptions in the suffix `[j, n)`
(`Cslib.Code.TreeCode.mul_divergenceLen_div_two_le_suffixHammingDist`, [Gelles2017, Lemma 2.4;
BravermanRao2014, Lemma 4]).

From this error-budget converse we derive:
* unique full-message decoding whenever `relSuffixDist r (T.encodeVec m) < δ / 2`
  (`Cslib.Code.TreeCode.decode_eq_of_relSuffixDist_lt`, [Gelles2017, Lemma 2.3]);
* prefix correctness on `[0, j₀)` whenever every suffix starting before `j₀` has error fraction
  strictly below `δ / 2` (`Cslib.Code.TreeCode.decode_eq_on_prefix_of_suffixHammingDist_lt`);
* the block-distance error-budget converse and prefix-correctness analogue for block alphabets
  `κ → γ`, in particular `Fin b → Bool`
  (`Cslib.Code.TreeCode.mul_block_divergenceLen_div_two_le_suffixBlockHammingDist`,
  `Cslib.Code.TreeCode.decode_block_eq_on_prefix_of_suffixBlockHammingDist_lt`,
  [BravermanRao2014, Section 7]);
* the greedy small-suffix-distance partition lemma
  (`Cslib.Code.TreeCode.exists_finset_relSuffixDist_lt`, [Gelles2017, Lemma 2.6]).

## Main results

* `Cslib.Code.TreeCode.mul_divergenceLen_div_two_le_suffixHammingDist`: decoding error-budget
  converse at the first divergence of `D r` and `m` [Gelles2017, Lemma 2.4; BravermanRao2014,
  Lemma 4].
* `Cslib.Code.TreeCode.decode_eq_of_relSuffixDist_lt`: unique decoding under relative suffix
  distance strictly below `δ / 2` [Gelles2017, Lemma 2.3].
* `Cslib.Code.TreeCode.decode_eq_on_prefix_of_suffixHammingDist_lt`: prefix correctness from
  suffix error bounds.
* `Cslib.Code.TreeCode.mul_block_divergenceLen_div_two_le_suffixBlockHammingDist`: block-distance
  error-budget converse for `κ → γ` (including `Fin b → Bool`) [BravermanRao2014, Section 7].
* `Cslib.Code.TreeCode.exists_finset_relSuffixDist_lt`: greedy small-suffix-distance partition
  `θ * (n - #I) ≤ hammingDist r s` [Gelles2017, Lemma 2.6].

## References

* [M. Braverman, A. Rao, *Toward Coding for Maximum Errors in Interactive Communication*]
  [BravermanRao2014], Lemma 4 and Section 7.
* [R. Gelles, *Coding for Interactive Communication: A Survey*][Gelles2017], Lemmas 2.3, 2.4,
  and 2.6 (v1.3, pp. 11-14).
-/

public section

namespace Cslib.Code.TreeCode

open Finset

variable {α β : Type*}

/-! ### Nearest-codeword error-budget converse and unique suffix decoding -/

/-- A nearest-codeword decoder minimizes suffix Hamming distance starting at the first divergence
between `D r` and `m`, because both encodings agree strictly before that index. -/
theorem suffixHammingDist_le_of_isNearestDecoder [DecidableEq α] [DecidableEq β]
    {T : TreeCode α β} {n : ℕ} {D : (Fin n → β) → (Fin n → α)}
    (hD : Cslib.BitString.IsNearestDecoder T.encodeVec D)
    {m : Fin n → α} {r : Fin n → β} (hne : D r ≠ m) :
    suffixHammingDist (T.encodeVec (D r)) r (firstDiff (D r) m hne).val ≤
      suffixHammingDist (T.encodeVec m) r (firstDiff (D r) m hne).val := by
  set j := (firstDiff (D r) m hne).val
  have hpref :
      (univ.filter fun i : Fin n => i.val < j ∧ T.encodeVec (D r) i ≠ r i) =
        (univ.filter fun i : Fin n => i.val < j ∧ T.encodeVec m i ≠ r i) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_right fun hi => ?_
    rw [T.encodeVec_eq_of_lt_firstDiff hne (Fin.lt_def.mpr hi)]
  have hsplit₁ := suffixHammingDist_prefix_add (T.encodeVec (D r)) r j
  have hsplit₂ := suffixHammingDist_prefix_add (T.encodeVec m) r j
  have hmin := hD r m
  rw [hpref] at hsplit₁
  omega

/-- **Decoding error-budget converse** [Gelles2017, Lemma 2.4; BravermanRao2014, Lemma 4]: if a
nearest-codeword decoder `D` outputs `D r ≠ m` with first divergence `j = firstDiff (D r) m hne`,
then the received word `r` disagrees with `T.encodeVec m` on at least `δ * (n - j) / 2` positions
in the suffix from `j` onward. -/
theorem mul_divergenceLen_div_two_le_suffixHammingDist [DecidableEq α] [DecidableEq β]
    {T : TreeCode α β} {δ : ℝ} {n : ℕ} (hT : T.HasDistanceUpTo δ n)
    {D : (Fin n → β) → (Fin n → α)} (hD : Cslib.BitString.IsNearestDecoder T.encodeVec D)
    {m : Fin n → α} {r : Fin n → β} (hne : D r ≠ m) :
    δ * ((n - (firstDiff (D r) m hne).val : ℕ) : ℝ) / 2 ≤
      (suffixHammingDist (T.encodeVec m) r (firstDiff (D r) m hne).val : ℝ) := by
  have hdist := hT n le_rfl (D r) m hne
  have htri :
      suffixHammingDist (T.encodeVec (D r)) (T.encodeVec m) (firstDiff (D r) m hne).val ≤
        suffixHammingDist (T.encodeVec (D r)) r (firstDiff (D r) m hne).val +
          suffixHammingDist (T.encodeVec m) r (firstDiff (D r) m hne).val := by
    simpa only [suffixHammingDist_comm r (T.encodeVec m)] using
      suffixHammingDist_triangle (T.encodeVec (D r)) r (T.encodeVec m) (firstDiff (D r) m hne).val
  have hle := suffixHammingDist_le_of_isNearestDecoder hD hne
  have htwo :
      (hammingDist (T.encodeVec (D r)) (T.encodeVec m) : ℝ) ≤
        2 * (suffixHammingDist (T.encodeVec m) r (firstDiff (D r) m hne).val : ℝ) := by
    have hnat : hammingDist (T.encodeVec (D r)) (T.encodeVec m) ≤
        2 * suffixHammingDist (T.encodeVec m) r (firstDiff (D r) m hne).val := by
      rw [← T.suffixHammingDist_encodeVec_firstDiff hne]
      omega
    exact_mod_cast hnat
  rw [divergenceLen_eq] at hdist
  linarith

/-- **Unique nearest-codeword decoding** [Gelles2017, Lemma 2.3]: if `T` has distance `δ` up to
depth `n` and `relSuffixDist r (T.encodeVec m) < δ / 2`, then every nearest-codeword decoder `D`
recovers `m` verbatim. -/
theorem decode_eq_of_relSuffixDist_lt [DecidableEq α] [DecidableEq β]
    {T : TreeCode α β} {δ : ℝ} {n : ℕ} (hT : T.HasDistanceUpTo δ n)
    {D : (Fin n → β) → (Fin n → α)} (hD : Cslib.BitString.IsNearestDecoder T.encodeVec D)
    {m : Fin n → α} {r : Fin n → β}
    (hr : relSuffixDist r (T.encodeVec m) < δ / 2) :
    D r = m := by
  by_contra hne
  set j := firstDiff (D r) m hne
  have hlb := mul_divergenceLen_div_two_le_suffixHammingDist hT hD hne
  have hub := (relSuffixDist_lt_iff.mp hr).right j
  rw [suffixHammingDist_comm] at hub
  linarith

/-- **Prefix-correctness corollary**: if every suffix starting before `j₀` has strictly fewer than
`δ * (n - j) / 2` errors, then every nearest-codeword decoder recovers the prefix `m[0..j₀)`
verbatim. -/
theorem decode_eq_on_prefix_of_suffixHammingDist_lt [DecidableEq α] [DecidableEq β]
    {T : TreeCode α β} {δ : ℝ} {n : ℕ} (hT : T.HasDistanceUpTo δ n)
    {D : (Fin n → β) → (Fin n → α)} (hD : Cslib.BitString.IsNearestDecoder T.encodeVec D)
    {m : Fin n → α} {r : Fin n → β} {j₀ : ℕ}
    (hr : ∀ j : Fin n, j.val < j₀ →
      (suffixHammingDist (T.encodeVec m) r j.val : ℝ) < δ * ((n - j.val : ℕ) : ℝ) / 2) :
    ∀ i : Fin n, i.val < j₀ → D r i = m i := by
  intro i hi
  by_contra hne_i
  have hne : D r ≠ m := fun heq => hne_i (congrFun heq i)
  have hle : firstDiff (D r) m hne ≤ i := firstDiff_le_of_ne hne hne_i
  have hlt : (firstDiff (D r) m hne).val < j₀ := lt_of_le_of_lt hle hi
  have hlb := mul_divergenceLen_div_two_le_suffixHammingDist hT hD hne
  have hub := hr (firstDiff (D r) m hne) hlt
  linarith

/-! ### Block-distance nearest-codeword decoding -/

/-- Block-level analogue of `suffixHammingDist_le_of_isNearestDecoder`: a nearest-codeword decoder
for the uncurried block encoding `Fin n × κ → γ` minimizes block suffix Hamming distance from the
first divergence `j` onward. -/
theorem suffixBlockHammingDist_le_of_isNearestDecoder [DecidableEq α] {κ γ : Type*} [Fintype κ]
    [DecidableEq γ] {T : TreeCode α (κ → γ)} {n : ℕ}
    {D : (Fin n × κ → γ) → (Fin n → α)}
    (hD : Cslib.BitString.IsNearestDecoder (fun u => Function.uncurry (T.encodeVec u)) D)
    {m : Fin n → α} {r : Fin n × κ → γ} (hne : D r ≠ m) :
    suffixBlockHammingDist (T.encodeVec (D r)) (Function.curry r) (firstDiff (D r) m hne).val ≤
      suffixBlockHammingDist (T.encodeVec m) (Function.curry r) (firstDiff (D r) m hne).val := by
  set j := (firstDiff (D r) m hne).val
  have hpref :
      (∑ i ∈ univ.filter fun i : Fin n => i.val < j,
          hammingDist (T.encodeVec (D r) i) (Function.curry r i)) =
        (∑ i ∈ univ.filter fun i : Fin n => i.val < j,
          hammingDist (T.encodeVec m i) (Function.curry r i)) := by
    refine sum_congr rfl fun i hi => ?_
    have hlt : i.val < j := (mem_filter.mp hi).right
    rw [T.encodeVec_eq_of_lt_firstDiff hne (Fin.lt_def.mpr hlt)]
  have hsplit₁ := suffixBlockHammingDist_prefix_add (T.encodeVec (D r)) (Function.curry r) j
  have hsplit₂ := suffixBlockHammingDist_prefix_add (T.encodeVec m) (Function.curry r) j
  have hmin := hD r m
  dsimp only at hmin
  rw [Function.uncurry_curry] at hsplit₁ hsplit₂
  rw [hpref] at hsplit₁
  omega

/-- **Block-distance error-budget converse** [BravermanRao2014, Section 7]: for any block tree code
`T : TreeCode α (κ → γ)` (in particular `Fin b → Bool`) with block distance `δ` up to depth `n`,
if a bit-level nearest-codeword decoder outputs `D r ≠ m` with first divergence `j`, then at least
`δ * (Fintype.card κ * (n - j)) / 2` block coordinates in the suffix `[j, n)` are corrupted. -/
theorem mul_block_divergenceLen_div_two_le_suffixBlockHammingDist [DecidableEq α] {κ γ : Type*}
    [Fintype κ] [DecidableEq γ] {T : TreeCode α (κ → γ)} {δ : ℝ} {n : ℕ}
    (hT : T.HasBlockDistanceUpTo δ n) {D : (Fin n × κ → γ) → (Fin n → α)}
    (hD : Cslib.BitString.IsNearestDecoder (fun u => Function.uncurry (T.encodeVec u)) D)
    {m : Fin n → α} {r : Fin n × κ → γ} (hne : D r ≠ m) :
    δ * ((Fintype.card κ * (n - (firstDiff (D r) m hne).val) : ℕ) : ℝ) / 2 ≤
      (suffixBlockHammingDist (T.encodeVec m) (Function.curry r)
        (firstDiff (D r) m hne).val : ℝ) := by
  have hdist := hT n le_rfl (D r) m hne
  have htri :
      suffixBlockHammingDist (T.encodeVec (D r)) (T.encodeVec m) (firstDiff (D r) m hne).val ≤
        suffixBlockHammingDist (T.encodeVec (D r)) (Function.curry r) (firstDiff (D r) m hne).val +
          suffixBlockHammingDist (T.encodeVec m) (Function.curry r) (firstDiff (D r) m hne).val :=
    by
    simpa only [suffixBlockHammingDist_comm (Function.curry r) (T.encodeVec m)] using
      suffixBlockHammingDist_triangle (T.encodeVec (D r)) (Function.curry r) (T.encodeVec m)
        (firstDiff (D r) m hne).val
  have hle := suffixBlockHammingDist_le_of_isNearestDecoder hD hne
  have htwo :
      (hammingDist (Function.uncurry (T.encodeVec (D r)))
          (Function.uncurry (T.encodeVec m)) : ℝ) ≤
        2 * (suffixBlockHammingDist (T.encodeVec m) (Function.curry r)
          (firstDiff (D r) m hne).val : ℝ) := by
    have hnat :
        hammingDist (Function.uncurry (T.encodeVec (D r)))
            (Function.uncurry (T.encodeVec m)) ≤
          2 * suffixBlockHammingDist (T.encodeVec m) (Function.curry r)
            (firstDiff (D r) m hne).val := by
      rw [← T.suffixBlockHammingDist_encodeVec_firstDiff hne]
      omega
    exact_mod_cast hnat
  rw [divergenceLen_eq] at hdist
  linarith

/-- **Block-distance prefix-correctness corollary**: if every suffix starting before `j₀` has
strictly fewer than `δ * (Fintype.card κ * (n - j)) / 2` corrupted block coordinates, then a
block-level nearest-codeword decoder recovers the prefix `m[0..j₀)` verbatim. -/
theorem decode_block_eq_on_prefix_of_suffixBlockHammingDist_lt [DecidableEq α] {κ γ : Type*}
    [Fintype κ] [DecidableEq γ] {T : TreeCode α (κ → γ)} {δ : ℝ} {n : ℕ}
    (hT : T.HasBlockDistanceUpTo δ n) {D : (Fin n × κ → γ) → (Fin n → α)}
    (hD : Cslib.BitString.IsNearestDecoder (fun u => Function.uncurry (T.encodeVec u)) D)
    {m : Fin n → α} {r : Fin n × κ → γ} {j₀ : ℕ}
    (hr : ∀ j : Fin n, j.val < j₀ →
      (suffixBlockHammingDist (T.encodeVec m) (Function.curry r) j.val : ℝ) <
        δ * ((Fintype.card κ * (n - j.val) : ℕ) : ℝ) / 2) :
    ∀ i : Fin n, i.val < j₀ → D r i = m i := by
  intro i hi
  by_contra hne_i
  have hne : D r ≠ m := fun heq => hne_i (congrFun heq i)
  have hle : firstDiff (D r) m hne ≤ i := firstDiff_le_of_ne hne hne_i
  have hlt : (firstDiff (D r) m hne).val < j₀ := lt_of_le_of_lt hle hi
  have hlb := mul_block_divergenceLen_div_two_le_suffixBlockHammingDist hT hD hne
  have hub := hr (firstDiff (D r) m hne) hlt
  linarith

/-! ### Greedy small-suffix-distance partition lemma -/

/-- **Greedy small-suffix-distance partition** [Gelles2017, Lemma 2.6]: for any two length-`n`
words `r` and `s` and any threshold `θ`, there exists a subset `I : Finset (Fin n)` of rounds at
which the prefix of length `i + 1` has relative suffix distance strictly less than `θ`, satisfying
`θ * (n - #I) ≤ hammingDist r s`. -/
theorem exists_finset_relSuffixDist_lt [DecidableEq β] {n : ℕ} (r s : Fin n → β) (θ : ℝ) :
    ∃ I : Finset (Fin n),
      (∀ i ∈ I,
        relSuffixDist (r ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt))
          (s ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) < θ) ∧
      θ * ((n - #I : ℕ) : ℝ) ≤ (hammingDist r s : ℝ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · exact ⟨∅, by simp, by simp⟩
    rcases le_or_gt θ 0 with hθ0 | hθpos
    · exact ⟨∅, by simp,
        le_trans (mul_nonpos_of_nonpos_of_nonneg hθ0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)⟩
    by_cases hlt : relSuffixDist r s < θ
    · have hm : m < m + 1 := Nat.lt_succ_self m
      obtain ⟨I', hI'_lt, hI'_dist⟩ :=
        ih m hm (r ∘ Fin.castLE hm.le) (s ∘ Fin.castLE hm.le)
      let last : Fin (m + 1) := ⟨m, hm⟩
      have hnotmem : last ∉ I'.image (Fin.castLE hm.le) := by
        simp only [mem_image]
        rintro ⟨k, -, hk⟩
        have hval : k.val = m := congrArg Fin.val hk
        omega
      have hcard : #(insert last (I'.image (Fin.castLE hm.le))) = #I' + 1 := by
        rw [card_insert_of_notMem hnotmem, card_image_of_injective _ (Fin.castLE_injective _)]
      refine ⟨insert last (I'.image (Fin.castLE hm.le)), ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | himg
        · simpa using hlt
        · obtain ⟨k, hk, rfl⟩ := mem_image.mp himg
          simpa [Function.comp_assoc] using hI'_lt k hk
      · have hsplit := suffixHammingDist_split hm.le r s (Nat.zero_le _)
        simp only [suffixHammingDist_zero] at hsplit
        have hsub : m + 1 - #(insert last (I'.image (Fin.castLE hm.le))) = m - #I' := by omega
        rw [hsub]
        have hle_dist :
            hammingDist (r ∘ Fin.castLE hm.le) (s ∘ Fin.castLE hm.le) ≤ hammingDist r s := by
          omega
        exact le_trans hI'_dist (by exact_mod_cast hle_dist)
    · obtain ⟨j, hj⟩ := (le_relSuffixDist_iff.mp (le_of_not_gt hlt)).resolve_left hθpos.not_ge
      obtain ⟨I', hI'_lt, hI'_dist⟩ :=
        ih j.val j.isLt (r ∘ Fin.castLE j.isLt.le) (s ∘ Fin.castLE j.isLt.le)
      have hcard : #(I'.image (Fin.castLE j.isLt.le)) = #I' :=
        card_image_of_injective _ (Fin.castLE_injective _)
      have hI'_le : #I' ≤ j.val := by simpa using card_le_univ I'
      refine ⟨I'.image (Fin.castLE j.isLt.le), ?_, ?_⟩
      · intro i hi
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
        simpa [Function.comp_assoc] using hI'_lt k hk
      · have hsplit := suffixHammingDist_split j.isLt.le r s (Nat.zero_le _)
        simp only [suffixHammingDist_zero] at hsplit
        have hlen : ((m + 1 - #(I'.image (Fin.castLE j.isLt.le)) : ℕ) : ℝ) =
            ((j.val - #I' : ℕ) : ℝ) + ((m + 1 - j.val : ℕ) : ℝ) := by
          exact_mod_cast (show m + 1 - #(I'.image (Fin.castLE j.isLt.le)) =
            (j.val - #I') + (m + 1 - j.val) by omega)
        have hsum :
            (hammingDist (r ∘ Fin.castLE j.isLt.le) (s ∘ Fin.castLE j.isLt.le) : ℝ) +
              (suffixHammingDist r s j.val : ℝ) = (hammingDist r s : ℝ) := by
          exact_mod_cast hsplit
        rw [hlen, mul_add]
        linarith

/-! ### Inline positive and negative boundary witnesses -/

-- Tightness witness for `decode_block_eq_on_prefix_of_suffixBlockHammingDist_lt` and
-- `mul_block_divergenceLen_div_two_le_suffixBlockHammingDist`: on the depth-1 repetition block
-- code `Bool → (Fin 2 → Bool)` (block distance `δ = 1`, `b = 2`), flipping `1` of the `2` bits
-- meets the error-budget boundary `δ * b / 2 = 1` and allows a nearest decoder to output the wrong
-- message (`false` instead of `true`).
private example :
    let T : TreeCode Bool (Fin 2 → Bool) := ⟨fun _ b _ => b⟩
    let D : (Fin 1 × Fin 2 → Bool) → (Fin 1 → Bool) := fun y _ => y (0, 0) && y (0, 1)
    let r : Fin 1 × Fin 2 → Bool := fun p => decide (p.snd = 0)
    let m : Fin 1 → Bool := fun _ => true
    T.HasBlockDistanceUpTo 1 1 ∧
      Cslib.BitString.IsNearestDecoder (fun u => Function.uncurry (T.encodeVec u)) D ∧
      D r ≠ m ∧
      suffixBlockHammingDist (T.encodeVec m) (Function.curry r) 0 = 1 := by
  intro T D r m
  have hEnc : ∀ u : Fin 1 → Bool, Function.uncurry (T.encodeVec u) = fun _ => u 0 := by
    intro u
    funext p
    have hp : p.fst = 0 := Fin.eq_zero p.fst
    simp [Function.uncurry, hp, T]
  have hT : T.HasBlockDistanceUpTo 1 1 := by
    intro n hn u v hne
    have hn1 : n = 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact (hne (Subsingleton.elim u v)).elim
      · omega
    subst hn1
    have huv : u 0 ≠ v 0 := fun h => hne (funext fun i => by simpa [Fin.eq_zero i] using h)
    have hfd : (firstDiff u v hne).val = 0 := by omega
    have hdist : hammingDist (Function.uncurry (T.encodeVec u))
        (Function.uncurry (T.encodeVec v)) = 2 := by
      rw [hEnc u, hEnc v]
      simp [hammingDist, huv]
    rw [divergenceLen_eq, hfd, hdist]
    simp
  have hD : Cslib.BitString.IsNearestDecoder (fun u => Function.uncurry (T.encodeVec u)) D := by
    intro y u
    dsimp only
    rw [hEnc (D y), hEnc u]
    have hdec : ∀ (y : Fin 1 × Fin 2 → Bool) (b : Bool),
        hammingDist (fun _ : Fin 1 × Fin 2 => y (0, 0) && y (0, 1)) y ≤
          hammingDist (fun _ : Fin 1 × Fin 2 => b) y := by
      decide
    exact hdec y (u 0)
  refine ⟨hT, hD, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    simp [D, r, m] at h0
  · rw [suffixBlockHammingDist_zero, Function.uncurry_curry, hEnc m]
    decide

end Cslib.Code.TreeCode
