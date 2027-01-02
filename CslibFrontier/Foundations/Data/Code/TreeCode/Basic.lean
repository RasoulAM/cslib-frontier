/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Online tree codes and relative suffix distance

Developed for coding interactive communication over noisy channels
[Schulman1992; Schulman1993; Schulman1996], a *tree code* (`Cslib.Code.TreeCode`) labels every
edge of the infinite rooted `α`-ary tree with a symbol from an output alphabet `β`, defining an
online (prefix-preserving) encoder on finite lists (`Cslib.Code.TreeCode.encodeList`) and
length-`n` vectors (`Cslib.Code.TreeCode.encodeVec`)
[BravermanRao2014, Section 3; Gelles2017, Definition 2.1].

Given two distinct length-`n` input vectors `u` and `v`, `Cslib.Code.TreeCode.firstDiff` is their
first index of disagreement and `Cslib.Code.TreeCode.divergenceLen` is the suffix length
`n - (firstDiff u v h).val`. A tree code has relative distance `δ`
(`Cslib.Code.TreeCode.HasDistance`, or up to finite depth `N`,
`Cslib.Code.TreeCode.HasDistanceUpTo`) if distinct length-`n` messages produce codewords at
Hamming distance at least `δ * divergenceLen u v h`. We also define the block-level distance
predicates (`Cslib.Code.TreeCode.HasBlockDistance`,
`Cslib.Code.TreeCode.HasBlockDistanceUpTo`) for block alphabets such as `Fin b → Bool`
[BravermanRao2014, Section 7].

The relative suffix distance `Cslib.Code.TreeCode.relSuffixDist` [Gelles2017, Definition 2.2]
maximizes `suffixHammingDist x y j / (n - j)` over all nonempty suffixes (and equals `0` at
`n = 0`). It yields the equivalent characterization of tree-code distance
(`Cslib.Code.TreeCode.hasDistance_iff_relSuffixDist`, [Gelles2017, Lemma 2.1]), alphabet lower
bounds (`Cslib.Code.TreeCode.card_le_card_of_hasDistanceUpTo`), and the sharp `δ = 1` impossibility
over any finite output alphabet (`Cslib.Code.TreeCode.not_exists_treeCode_hasDistance_one`).

## Main definitions

* `Cslib.Code.TreeCode`: online edge-labeling tree code over input alphabet `α` and output
  alphabet `β`.
* `Cslib.Code.TreeCode.encodeList`, `Cslib.Code.TreeCode.encodeVec`: online list and vector
  encoders.
* `Cslib.Code.TreeCode.firstDiff`, `Cslib.Code.TreeCode.divergenceLen`: first coordinate of
  disagreement and remaining suffix length.
* `Cslib.Code.TreeCode.suffixHammingDist`, `Cslib.Code.TreeCode.suffixBlockHammingDist`: suffix
  Hamming distance on symbols and blocks.
* `Cslib.Code.TreeCode.relSuffixDist`: relative suffix distance [Gelles2017, Definition 2.2].
* `Cslib.Code.TreeCode.HasDistance`, `Cslib.Code.TreeCode.HasDistanceUpTo`: infinite-depth and
  finite-horizon tree-code distance predicates [Gelles2017, Definition 2.1].
* `Cslib.Code.TreeCode.HasBlockDistance`, `Cslib.Code.TreeCode.HasBlockDistanceUpTo`: block-level
  tree-code distance predicates [BravermanRao2014, Section 7].

## Main results

* `Cslib.Code.TreeCode.hasDistanceUpTo_iff_relSuffixDist`,
  `Cslib.Code.TreeCode.hasDistance_iff_relSuffixDist`: equivalence of tree-code distance and
  relative suffix distance [Gelles2017, Lemma 2.1].
* `Cslib.Code.TreeCode.encodeVec_injective_of_hasDistanceUpTo`,
  `Cslib.Code.TreeCode.card_le_card_of_hasDistanceUpTo`: injectivity and alphabet lower bound
  `Fintype.card α ≤ Fintype.card β` for positive distance.
* `Cslib.Code.TreeCode.card_pow_le_card_of_hasDistanceUpTo_one`,
  `Cslib.Code.TreeCode.not_exists_treeCode_hasDistance_one`: sharp `δ = 1` impossibility for
  finite output alphabets over any nontrivial input alphabet `α`.

## References

* [M. Braverman, A. Rao, *Toward Coding for Maximum Errors in Interactive Communication*]
  [BravermanRao2014], Section 3 and Section 7.
* [R. Gelles, *Coding for Interactive Communication: A Survey*][Gelles2017], Definitions 2.1, 2.2
  and Lemma 2.1 (v1.3, pp. 8-9).
* [L. J. Schulman, *Communication on Noisy Channels: A Coding Theorem for Computation*]
  [Schulman1992].
* [L. J. Schulman, *Deterministic Coding for Interactive Communication*][Schulman1993].
* [L. J. Schulman, *Coding for Interactive Communication*][Schulman1996].
* In-repo Hamming-distance lemmas from `CslibFrontier.Foundations.Data.Hamming` (Samuel
  Schlesinger, Johannes Bausch).
-/

public section

namespace Cslib.Code

/-- An online tree code over input alphabet `α` and output alphabet `β`, specified by the output
symbol `edgeLabel hist a` emitted on reading input symbol `a` after input history `hist`
[Gelles2017, Definition 2.1]. -/
@[ext]
structure TreeCode (α β : Type*) where
  /-- Output symbol assigned to the edge labeled by `a` out of the node reached by `hist`. -/
  edgeLabel : List α → α → β

namespace TreeCode

open Finset

variable {α β : Type*}

/-! ### Online list and vector encoders -/

/-- Online encoding of a finite input list `l`, emitting `T.edgeLabel (l.take i) l[i]` at step
`i < l.length`. -/
def encodeList (T : TreeCode α β) (l : List α) : List β :=
  List.ofFn fun i : Fin l.length => T.edgeLabel (l.take i.val) l[i.val]

/-- The encoded list has the same length as the input list. -/
@[simp, scoped grind =]
theorem encodeList_length (T : TreeCode α β) (l : List α) :
    (T.encodeList l).length = l.length := by
  simp [encodeList]

/-- Encoding the empty input list gives the empty output list. -/
@[simp, scoped grind =]
theorem encodeList_nil (T : TreeCode α β) :
    T.encodeList [] = [] := by
  simp [encodeList]

/-- Indexing into the encoded list gives the edge label for the corresponding prefix and symbol. -/
@[simp, scoped grind =]
theorem encodeList_getElem (T : TreeCode α β) (l : List α) (i : ℕ)
    (hi : i < (T.encodeList l).length) :
    (T.encodeList l)[i] = T.edgeLabel (l.take i) (l[i]'(by simpa using hi)) := by
  simp [encodeList]

/-- Encoding a prefix equals taking the same prefix of the encoded list (online property). -/
@[simp, scoped grind =]
theorem encodeList_take (T : TreeCode α β) (l : List α) (k : ℕ) :
    T.encodeList (l.take k) = (T.encodeList l).take k := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have hik : i < k := by
    simp only [encodeList_length, List.length_take] at hi₁
    omega
  simp [List.take_take, Nat.min_eq_left hik.le]

/-- Extending an input list by one symbol appends a single edge label to the encoded list. -/
@[simp, scoped grind =]
theorem encodeList_append_singleton (T : TreeCode α β) (l : List α) (a : α) :
    T.encodeList (l ++ [a]) = T.encodeList l ++ [T.edgeLabel l a] := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  rw [encodeList_getElem]
  by_cases hi : i < l.length
  · rw [List.take_append_of_le_length hi.le, List.getElem_append_left hi,
      List.getElem_append_left (by simpa using hi), encodeList_getElem]
  · have hlen : i < l.length + 1 := by simpa using hi₁
    have heq : i = l.length := by omega
    subst heq
    simp

/-- Online encoding of a length-`n` input vector `u : Fin n → α`. -/
def encodeVec (T : TreeCode α β) {n : ℕ} (u : Fin n → α) : Fin n → β :=
  fun i => T.edgeLabel (List.ofFn fun j : Fin i.val => u ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (u i)

/-- Explicit formula for the `i`-th symbol of `T.encodeVec u`. -/
@[scoped grind =]
theorem encodeVec_apply (T : TreeCode α β) {n : ℕ} (u : Fin n → α) (i : Fin n) :
    T.encodeVec u i =
      T.edgeLabel (List.ofFn fun j : Fin i.val => u ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (u i) := by
  rfl

/-- At coordinate `0`, `encodeVec` emits the root edge label. -/
@[simp, scoped grind =]
theorem encodeVec_zero (T : TreeCode α β) {n : ℕ} (u : Fin (n + 1) → α) :
    T.encodeVec u 0 = T.edgeLabel [] (u 0) := by
  simp [encodeVec]

/-- List encoding and vector encoding agree via `List.ofFn`. -/
@[simp, scoped grind =]
theorem encodeList_ofFn (T : TreeCode α β) {n : ℕ} (u : Fin n → α) :
    T.encodeList (List.ofFn u) = List.ofFn (T.encodeVec u) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have hin : i < n := by simpa using hi₂
  simp only [encodeList_getElem, List.getElem_ofFn, encodeVec_apply]
  congr 1
  refine List.ext_getElem (by simp [Nat.min_eq_left hin.le]) fun j hj₁ hj₂ => ?_
  simp

/-- Restricting an input vector to a prefix commutes with `encodeVec`. -/
@[simp, scoped grind =]
theorem encodeVec_comp_castLE (T : TreeCode α β) {m n : ℕ} (hm : m ≤ n) (u : Fin n → α) :
    T.encodeVec (u ∘ Fin.castLE hm) = T.encodeVec u ∘ Fin.castLE hm := by
  funext i
  rfl

/-- If two input vectors agree on all coordinates `j ≤ i`, their encodings agree at `i`. -/
theorem encodeVec_eq_of_prefix_eq (T : TreeCode α β) {n : ℕ} {u v : Fin n → α} {i : Fin n}
    (h : ∀ j : Fin n, j ≤ i → u j = v j) :
    T.encodeVec u i = T.encodeVec v i := by
  simp only [encodeVec_apply]
  have hpref : (fun j : Fin i.val => u ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) =
      (fun j : Fin i.val => v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) := by
    funext j
    exact h ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ (Fin.le_def.mpr j.isLt.le)
  rw [hpref, h i le_rfl]

/-! ### First divergence and divergence length -/

/-- The first index where two distinct length-`n` vectors `u` and `v` differ. -/
def firstDiff [DecidableEq α] {n : ℕ} (u v : Fin n → α) (h : u ≠ v) : Fin n :=
  (univ.filter fun i : Fin n => u i ≠ v i).min' <| by
    by_contra hempty
    apply h
    funext i
    by_contra hne
    exact hempty ⟨i, mem_filter.mpr ⟨mem_univ i, hne⟩⟩

/-- Two distinct vectors indeed differ at `firstDiff u v h`. -/
theorem apply_firstDiff_ne [DecidableEq α] {n : ℕ} (u v : Fin n → α) (h : u ≠ v) :
    u (firstDiff u v h) ≠ v (firstDiff u v h) := by
  unfold firstDiff
  exact (mem_filter.mp (min'_mem (univ.filter fun i : Fin n => u i ≠ v i) _)).right

/-- Two distinct vectors agree strictly before `firstDiff u v h`. -/
theorem eq_of_lt_firstDiff [DecidableEq α] {n : ℕ} {u v : Fin n → α} (h : u ≠ v)
    {i : Fin n} (hi : i < firstDiff u v h) : u i = v i := by
  by_contra hne
  exact hi.not_ge (min'_le _ _ (mem_filter.mpr ⟨mem_univ i, hne⟩))

/-- Every coordinate of disagreement is at least `firstDiff u v h`. -/
theorem firstDiff_le_of_ne [DecidableEq α] {n : ℕ} {u v : Fin n → α} (h : u ≠ v)
    {i : Fin n} (hi : u i ≠ v i) : firstDiff u v h ≤ i :=
  min'_le _ _ (mem_filter.mpr ⟨mem_univ i, hi⟩)

/-- Characterization of `firstDiff u v h`: the unique index where `u` and `v` differ after
agreeing on all strictly earlier indices. -/
theorem firstDiff_eq_iff [DecidableEq α] {n : ℕ} {u v : Fin n → α} (h : u ≠ v) {i : Fin n} :
    firstDiff u v h = i ↔ u i ≠ v i ∧ ∀ j < i, u j = v j := by
  constructor
  · rintro rfl
    exact ⟨apply_firstDiff_ne u v h, fun j hj => eq_of_lt_firstDiff h hj⟩
  · rintro ⟨hne, hlt⟩
    refine le_antisymm (firstDiff_le_of_ne h hne) ?_
    by_contra hlt'
    exact apply_firstDiff_ne u v h (hlt _ (lt_of_not_ge hlt'))

/-- `firstDiff` is symmetric in `u` and `v`. -/
theorem firstDiff_comm [DecidableEq α] {n : ℕ} (u v : Fin n → α) (h : u ≠ v) :
    firstDiff v u h.symm = firstDiff u v h := by
  rw [firstDiff_eq_iff]
  exact ⟨(apply_firstDiff_ne u v h).symm, fun j hj => (eq_of_lt_firstDiff h hj).symm⟩

/-- Encodings of distinct vectors agree strictly before their first divergence. -/
theorem encodeVec_eq_of_lt_firstDiff [DecidableEq α] (T : TreeCode α β) {n : ℕ}
    {u v : Fin n → α} (h : u ≠ v) {i : Fin n} (hi : i < firstDiff u v h) :
    T.encodeVec u i = T.encodeVec v i :=
  T.encodeVec_eq_of_prefix_eq fun _ hj => eq_of_lt_firstDiff h (lt_of_le_of_lt hj hi)

/-- Restricting two distinct vectors to a prefix that still contains their first divergence
preserves the index of first divergence. -/
theorem firstDiff_comp_castLE [DecidableEq α] {m n : ℕ} (hm : m ≤ n) {u v : Fin n → α}
    (h : u ≠ v) (hfd : (firstDiff u v h).val < m) :
    ∃ h' : u ∘ Fin.castLE hm ≠ v ∘ Fin.castLE hm,
      (firstDiff (u ∘ Fin.castLE hm) (v ∘ Fin.castLE hm) h').val = (firstDiff u v h).val := by
  have h' : u ∘ Fin.castLE hm ≠ v ∘ Fin.castLE hm := fun heq =>
    apply_firstDiff_ne u v h (congrFun heq ⟨(firstDiff u v h).val, hfd⟩)
  refine ⟨h', ?_⟩
  have heq : firstDiff (u ∘ Fin.castLE hm) (v ∘ Fin.castLE hm) h' =
      ⟨(firstDiff u v h).val, hfd⟩ := by
    rw [firstDiff_eq_iff]
    exact ⟨apply_firstDiff_ne u v h, fun j hj =>
      eq_of_lt_firstDiff h (Fin.lt_def.mpr hj)⟩
  simp [heq]

/-- The suffix length `n - (firstDiff u v h).val` starting from the first divergence of `u` and
`v`. -/
def divergenceLen [DecidableEq α] {n : ℕ} (u v : Fin n → α) (h : u ≠ v) : ℕ :=
  n - (firstDiff u v h).val

/-- Explicit formula for `divergenceLen`. -/
@[scoped grind =]
theorem divergenceLen_eq [DecidableEq α] {n : ℕ} (u v : Fin n → α) (h : u ≠ v) :
    divergenceLen u v h = n - (firstDiff u v h).val := by
  rfl

/-- Distinct length-`n` vectors have positive divergence length. -/
theorem divergenceLen_pos [DecidableEq α] {n : ℕ} (u v : Fin n → α) (h : u ≠ v) :
    0 < divergenceLen u v h :=
  Nat.sub_pos_of_lt (firstDiff u v h).isLt

scoped grind_pattern divergenceLen_pos => divergenceLen u v h

/-- Divergence length never exceeds the vector length `n`. -/
theorem divergenceLen_le [DecidableEq α] {n : ℕ} (u v : Fin n → α) (h : u ≠ v) :
    divergenceLen u v h ≤ n :=
  Nat.sub_le n _

scoped grind_pattern divergenceLen_le => divergenceLen u v h

/-- `divergenceLen` is symmetric in `u` and `v`. -/
theorem divergenceLen_comm [DecidableEq α] {n : ℕ} (u v : Fin n → α) (h : u ≠ v) :
    divergenceLen v u h.symm = divergenceLen u v h := by
  rw [divergenceLen_eq, divergenceLen_eq, firstDiff_comm]

/-- First divergence index plus divergence length equals the vector length `n`. -/
@[simp, scoped grind =]
theorem firstDiff_add_divergenceLen [DecidableEq α] {n : ℕ} (u v : Fin n → α) (h : u ≠ v) :
    (firstDiff u v h).val + divergenceLen u v h = n :=
  Nat.add_sub_of_le (firstDiff u v h).isLt.le

/-! ### Suffix Hamming distance and relative suffix distance -/

/-- The Hamming distance between length-`n` words `x` and `y` restricted to coordinates `i ≥ j`. -/
def suffixHammingDist [DecidableEq β] {n : ℕ} (x y : Fin n → β) (j : ℕ) : ℕ :=
  #(univ.filter fun i : Fin n => j ≤ i.val ∧ x i ≠ y i)

/-- Suffix Hamming distance as an indicator sum over coordinates `i ≥ j`. -/
theorem suffixHammingDist_eq_sum_filter [DecidableEq β] {n : ℕ} (x y : Fin n → β) (j : ℕ) :
    suffixHammingDist x y j =
      ∑ i ∈ univ.filter (fun i : Fin n => j ≤ i.val), if x i ≠ y i then 1 else 0 := by
  rw [suffixHammingDist, ← filter_filter, card_filter]

/-- Starting at `j = 0` recovers the full Hamming distance. -/
@[simp, scoped grind =]
theorem suffixHammingDist_zero [DecidableEq β] {n : ℕ} (x y : Fin n → β) :
    suffixHammingDist x y 0 = hammingDist x y := by
  simp [suffixHammingDist, hammingDist]

/-- The suffix Hamming distance from a word to itself is zero. -/
@[simp, scoped grind =]
theorem suffixHammingDist_self [DecidableEq β] {n : ℕ} (x : Fin n → β) (j : ℕ) :
    suffixHammingDist x x j = 0 := by
  simp [suffixHammingDist]

/-- An empty suffix (`n ≤ j`) has suffix Hamming distance zero. -/
@[simp, scoped grind =]
theorem suffixHammingDist_of_le [DecidableEq β] {n : ℕ} (x y : Fin n → β) {j : ℕ} (hj : n ≤ j) :
    suffixHammingDist x y j = 0 := by
  simp only [suffixHammingDist, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_true_left,
    not_and]
  intro i hi
  omega

/-- Suffix Hamming distance is symmetric. -/
theorem suffixHammingDist_comm [DecidableEq β] {n : ℕ} (x y : Fin n → β) (j : ℕ) :
    suffixHammingDist x y j = suffixHammingDist y x j := by
  simp only [suffixHammingDist]
  congr 1
  ext i
  simp [ne_comm]

/-- Suffix Hamming distance from `j` is at most the suffix length `n - j`. -/
theorem suffixHammingDist_le [DecidableEq β] {n : ℕ} (x y : Fin n → β) (j : ℕ) :
    suffixHammingDist x y j ≤ n - j := by
  calc
    suffixHammingDist x y j
        ≤ #(univ.filter fun i : Fin n => j ≤ i.val) :=
      card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).right.left⟩
    _ = n - j := Cslib.ForMathlib.Fin.card_filter_le_val j

scoped grind_pattern suffixHammingDist_le => suffixHammingDist x y j

/-- Suffix Hamming distance is bounded above by full Hamming distance. -/
theorem suffixHammingDist_le_hammingDist [DecidableEq β] {n : ℕ} (x y : Fin n → β) (j : ℕ) :
    suffixHammingDist x y j ≤ hammingDist x y :=
  card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).right.right⟩

scoped grind_pattern suffixHammingDist_le_hammingDist => suffixHammingDist x y j

/-- Suffix Hamming distance is antitone in the starting index `j`. -/
theorem suffixHammingDist_anti [DecidableEq β] {n : ℕ} (x y : Fin n → β) {j₁ j₂ : ℕ}
    (h : j₁ ≤ j₂) : suffixHammingDist x y j₂ ≤ suffixHammingDist x y j₁ :=
  card_le_card fun i hi => by
    obtain ⟨_, hji, hne⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ i, le_trans h hji, hne⟩

/-- Triangle inequality for suffix Hamming distance. -/
theorem suffixHammingDist_triangle [DecidableEq β] {n : ℕ} (x y z : Fin n → β) (j : ℕ) :
    suffixHammingDist x z j ≤ suffixHammingDist x y j + suffixHammingDist y z j :=
  card_filter_le_add univ fun i _ ⟨hji, hxz⟩ =>
    if hxy : x i = y i then Or.inr ⟨hji, hxy ▸ hxz⟩ else Or.inl ⟨hji, hxy⟩

/-- If `x` and `y` agree strictly before `j`, then `suffixHammingDist x y j = hammingDist x y`. -/
theorem suffixHammingDist_eq_hammingDist_of_eq_lt [DecidableEq β] {n : ℕ} {x y : Fin n → β}
    {j : ℕ} (h : ∀ i : Fin n, i.val < j → x i = y i) :
    suffixHammingDist x y j = hammingDist x y := by
  simp only [suffixHammingDist, hammingDist]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro hne
  by_contra hlt
  exact hne (h i (lt_of_not_ge hlt))

/-- For distinct messages `u` and `v`, the suffix Hamming distance of their encodings from
`firstDiff u v h` equals their full Hamming distance. -/
@[simp, scoped grind =]
theorem suffixHammingDist_encodeVec_firstDiff [DecidableEq α] [DecidableEq β]
    (T : TreeCode α β) {n : ℕ} {u v : Fin n → α} (h : u ≠ v) :
    suffixHammingDist (T.encodeVec u) (T.encodeVec v) (firstDiff u v h).val =
      hammingDist (T.encodeVec u) (T.encodeVec v) :=
  suffixHammingDist_eq_hammingDist_of_eq_lt fun _ hi =>
    T.encodeVec_eq_of_lt_firstDiff h (Fin.lt_def.mpr hi)

/-- Splitting Hamming distance into disagreements strictly before `j` and from `j` onward. -/
theorem suffixHammingDist_prefix_add [DecidableEq β] {n : ℕ} (x y : Fin n → β) (j : ℕ) :
    #(univ.filter fun i : Fin n => i.val < j ∧ x i ≠ y i) + suffixHammingDist x y j =
      hammingDist x y := by
  rw [suffixHammingDist, hammingDist]
  exact (card_filter_eq_add univ
    (fun i _ => ⟨fun h => (lt_or_ge i.val j).imp (fun hlt => ⟨hlt, h⟩) (fun hge => ⟨hge, h⟩),
      fun h => h.elim And.right And.right⟩)
    (fun _ _ h₁ h₂ => (not_le_of_gt h₁.left) h₂.left)).symm

/-- Splitting `suffixHammingDist x y j` at an intermediate position `k` (`j ≤ k ≤ n`) into the
prefix restriction up to `k` plus the tail from `k` onward. -/
theorem suffixHammingDist_split [DecidableEq β] {n k : ℕ} (hk : k ≤ n) (x y : Fin n → β)
    {j : ℕ} (hjk : j ≤ k) :
    suffixHammingDist (x ∘ Fin.castLE hk) (y ∘ Fin.castLE hk) j + suffixHammingDist x y k =
      suffixHammingDist x y j := by
  have hcard :
      suffixHammingDist (x ∘ Fin.castLE hk) (y ∘ Fin.castLE hk) j =
        #(univ.filter fun i : Fin n => j ≤ i.val ∧ i.val < k ∧ x i ≠ y i) := by
    refine card_nbij (fun i : Fin k => Fin.castLE hk i) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, hji, hne⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _, hji, i.isLt, hne⟩
    · intro a _ b _ hab
      exact Fin.castLE_injective hk hab
    · intro i hi
      obtain ⟨_, hji, hik, hne⟩ := mem_filter.mp hi
      exact ⟨⟨i.val, hik⟩, mem_filter.mpr ⟨mem_univ _, hji, hne⟩, Fin.ext rfl⟩
  rw [hcard, suffixHammingDist, suffixHammingDist]
  exact (card_filter_eq_add univ
    (fun i _ => ⟨fun ⟨hji, hne⟩ =>
        (lt_or_ge i.val k).imp (fun hik => ⟨hji, hik, hne⟩) (fun hki => ⟨hki, hne⟩),
      fun h => h.elim (fun ⟨hji, _, hne⟩ => ⟨hji, hne⟩)
        (fun ⟨hki, hne⟩ => ⟨le_trans hjk hki, hne⟩)⟩)
    (fun _ _ h₁ h₂ => (not_le_of_gt h₁.right.left) h₂.left)).symm

/-- Relative suffix distance of two length-`n` words [Gelles2017, Definition 2.2]: the maximum of
`suffixHammingDist x y j / (n - j)` over all nonempty suffixes `j : Fin n`, and `0` when `n = 0`.
-/
noncomputable def relSuffixDist [DecidableEq β] {n : ℕ} (x y : Fin n → β) : ℝ :=
  if h : 0 < n then
    haveI : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
    univ.sup' univ_nonempty fun j : Fin n =>
      (suffixHammingDist x y j.val : ℝ) / ((n - j.val : ℕ) : ℝ)
  else
    0

/-- At length `n = 0`, relative suffix distance is `0`. -/
@[simp, scoped grind =]
theorem relSuffixDist_zero [DecidableEq β] (x y : Fin 0 → β) :
    relSuffixDist x y = 0 := by
  simp [relSuffixDist]

/-- Relative suffix distance is nonnegative. -/
theorem relSuffixDist_nonneg [DecidableEq β] {n : ℕ} (x y : Fin n → β) :
    0 ≤ relSuffixDist x y := by
  unfold relSuffixDist
  split_ifs with h
  · have : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
    exact le_trans (by positivity)
      (le_sup' (f := fun j : Fin n => (suffixHammingDist x y j.val : ℝ) / ((n - j.val : ℕ) : ℝ))
        (mem_univ ⟨0, h⟩))
  · exact le_rfl

scoped grind_pattern relSuffixDist_nonneg => relSuffixDist x y

/-- Relative suffix distance is at most `1`. -/
theorem relSuffixDist_le_one [DecidableEq β] {n : ℕ} (x y : Fin n → β) :
    relSuffixDist x y ≤ 1 := by
  unfold relSuffixDist
  split_ifs with h
  · have : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
    refine sup'_le _ _ fun j _ => ?_
    have hpos : (0 : ℝ) < ((n - j.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt j.isLt
    rw [div_le_one hpos]
    exact_mod_cast suffixHammingDist_le x y j.val
  · exact zero_le_one

scoped grind_pattern relSuffixDist_le_one => relSuffixDist x y

/-- Relative suffix distance is symmetric. -/
theorem relSuffixDist_comm [DecidableEq β] {n : ℕ} (x y : Fin n → β) :
    relSuffixDist x y = relSuffixDist y x := by
  unfold relSuffixDist
  split_ifs with h
  · congr 1
    funext j
    rw [suffixHammingDist_comm]
  · rfl

/-- Every nonempty suffix ratio is bounded above by `relSuffixDist`. -/
theorem div_le_relSuffixDist [DecidableEq β] {n : ℕ} (x y : Fin n → β) (j : Fin n) :
    (suffixHammingDist x y j.val : ℝ) / ((n - j.val : ℕ) : ℝ) ≤ relSuffixDist x y := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  unfold relSuffixDist
  split_ifs
  exact le_sup' (f := fun i : Fin n => (suffixHammingDist x y i.val : ℝ) / ((n - i.val : ℕ) : ℝ))
    (mem_univ j)

/-- Zero-length-safe characterization of lower bounds `r ≤ relSuffixDist x y`. -/
theorem le_relSuffixDist_iff [DecidableEq β] {n : ℕ} {x y : Fin n → β} {r : ℝ} :
    r ≤ relSuffixDist x y ↔
      r ≤ 0 ∨ ∃ j : Fin n, r * ((n - j.val : ℕ) : ℝ) ≤ (suffixHammingDist x y j.val : ℝ) := by
  unfold relSuffixDist
  split_ifs with hn
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [le_sup'_iff]
    constructor
    · rintro ⟨j, -, hj⟩
      have hpos : (0 : ℝ) < ((n - j.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt j.isLt
      exact Or.inr ⟨j, (le_div_iff₀ hpos).mp hj⟩
    · rintro (hr0 | ⟨j, hj⟩)
      · exact ⟨⟨0, hn⟩, mem_univ _, le_trans hr0 (by positivity)⟩
      · have hpos : (0 : ℝ) < ((n - j.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt j.isLt
        exact ⟨j, mem_univ _, (le_div_iff₀ hpos).mpr hj⟩
  · have hn0 : n = 0 := by omega
    subst hn0
    simp

/-- Zero-length-safe characterization of upper bounds `relSuffixDist x y ≤ r`. -/
theorem relSuffixDist_le_iff [DecidableEq β] {n : ℕ} {x y : Fin n → β} {r : ℝ} :
    relSuffixDist x y ≤ r ↔
      0 ≤ r ∧ ∀ j : Fin n, (suffixHammingDist x y j.val : ℝ) ≤ r * ((n - j.val : ℕ) : ℝ) := by
  unfold relSuffixDist
  split_ifs with hn
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [sup'_le_iff]
    constructor
    · intro h
      refine ⟨le_trans (by positivity) (h ⟨0, hn⟩ (mem_univ _)), fun j => ?_⟩
      have hpos : (0 : ℝ) < ((n - j.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt j.isLt
      exact (div_le_iff₀ hpos).mp (h j (mem_univ _))
    · rintro ⟨_, h⟩ j -
      have hpos : (0 : ℝ) < ((n - j.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt j.isLt
      exact (div_le_iff₀ hpos).mpr (h j)
  · have hn0 : n = 0 := by omega
    subst hn0
    simp

/-- The relative suffix distance from a word to itself is `0`. -/
@[simp, scoped grind =]
theorem relSuffixDist_self [DecidableEq β] {n : ℕ} (x : Fin n → β) :
    relSuffixDist x x = 0 :=
  le_antisymm (relSuffixDist_le_iff.mpr ⟨le_rfl, fun _ => by simp⟩) (relSuffixDist_nonneg x x)

/-- Zero-length-safe characterization of strict upper bounds `relSuffixDist x y < r`. -/
theorem relSuffixDist_lt_iff [DecidableEq β] {n : ℕ} {x y : Fin n → β} {r : ℝ} :
    relSuffixDist x y < r ↔
      0 < r ∧ ∀ j : Fin n, (suffixHammingDist x y j.val : ℝ) < r * ((n - j.val : ℕ) : ℝ) := by
  rw [← not_le, le_relSuffixDist_iff]
  push Not
  rfl

/-- Two words have relative suffix distance `0` if and only if they are equal. -/
@[simp, scoped grind =]
theorem relSuffixDist_eq_zero_iff [DecidableEq β] {n : ℕ} {x y : Fin n → β} :
    relSuffixDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Subsingleton.elim x y
    · have h0 := (relSuffixDist_le_iff.mp h.le).right ⟨0, hn⟩
      simp only [suffixHammingDist_zero, zero_mul] at h0
      have hnat : hammingDist x y ≤ 0 := by exact_mod_cast h0
      exact hammingDist_eq_zero.mp (Nat.le_zero.mp hnat)
  · rintro rfl
    exact relSuffixDist_self x

/-! ### Block suffix Hamming distance -/

/-- The block-level Hamming distance between length-`n` sequences of blocks `x y : Fin n → κ → γ`,
summed over suffix positions `i ≥ j`. -/
def suffixBlockHammingDist {κ γ : Type*} [Fintype κ] [DecidableEq γ] {n : ℕ}
    (x y : Fin n → κ → γ) (j : ℕ) : ℕ :=
  ∑ i ∈ univ.filter fun i : Fin n => j ≤ i.val, hammingDist (x i) (y i)

/-- At `j = 0`, `suffixBlockHammingDist` equals the uncurried Hamming distance on `Fin n × κ`. -/
@[simp, scoped grind =]
theorem suffixBlockHammingDist_zero {κ γ : Type*} [Fintype κ] [DecidableEq γ] {n : ℕ}
    (x y : Fin n → κ → γ) :
    suffixBlockHammingDist x y 0 = hammingDist (Function.uncurry x) (Function.uncurry y) := by
  simp [suffixBlockHammingDist, Cslib.ForMathlib.hammingDist_prod_type]

/-- The block suffix Hamming distance from a sequence to itself is zero. -/
@[simp, scoped grind =]
theorem suffixBlockHammingDist_self {κ γ : Type*} [Fintype κ] [DecidableEq γ] {n : ℕ}
    (x : Fin n → κ → γ) (j : ℕ) :
    suffixBlockHammingDist x x j = 0 := by
  simp [suffixBlockHammingDist]

/-- An empty block suffix (`n ≤ j`) has block suffix Hamming distance zero. -/
@[simp, scoped grind =]
theorem suffixBlockHammingDist_of_le {κ γ : Type*} [Fintype κ] [DecidableEq γ] {n : ℕ}
    (x y : Fin n → κ → γ) {j : ℕ} (hj : n ≤ j) :
    suffixBlockHammingDist x y j = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have hji := (mem_filter.mp hi).right
  omega

/-- Block suffix Hamming distance from `j` is at most `Fintype.card κ * (n - j)`. -/
theorem suffixBlockHammingDist_le {κ γ : Type*} [Fintype κ] [DecidableEq γ] {n : ℕ}
    (x y : Fin n → κ → γ) (j : ℕ) :
    suffixBlockHammingDist x y j ≤ Fintype.card κ * (n - j) := by
  calc
    suffixBlockHammingDist x y j
        ≤ ∑ _i ∈ univ.filter fun i : Fin n => j ≤ i.val, Fintype.card κ :=
      sum_le_sum fun i _ => hammingDist_le_card_fintype
    _ = #(univ.filter fun i : Fin n => j ≤ i.val) * Fintype.card κ := by simp
    _ = Fintype.card κ * (n - j) := by rw [Cslib.ForMathlib.Fin.card_filter_le_val, mul_comm]

scoped grind_pattern suffixBlockHammingDist_le => suffixBlockHammingDist x y j

/-- Block suffix Hamming distance is symmetric. -/
theorem suffixBlockHammingDist_comm {κ γ : Type*} [Fintype κ] [DecidableEq γ] {n : ℕ}
    (x y : Fin n → κ → γ) (j : ℕ) :
    suffixBlockHammingDist x y j = suffixBlockHammingDist y x j := by
  simp only [suffixBlockHammingDist]
  exact sum_congr rfl fun i _ => hammingDist_comm (x i) (y i)

/-- Triangle inequality for block suffix Hamming distance. -/
theorem suffixBlockHammingDist_triangle {κ γ : Type*} [Fintype κ] [DecidableEq γ] {n : ℕ}
    (x y z : Fin n → κ → γ) (j : ℕ) :
    suffixBlockHammingDist x z j ≤
      suffixBlockHammingDist x y j + suffixBlockHammingDist y z j := by
  simp only [suffixBlockHammingDist, ← sum_add_distrib]
  exact sum_le_sum fun i _ => hammingDist_triangle (x i) (y i) (z i)

/-- If `x` and `y` agree on all blocks strictly before `j`, their block suffix Hamming distance
from `j` equals the full uncurried Hamming distance. -/
theorem suffixBlockHammingDist_eq_hammingDist_of_eq_lt {κ γ : Type*} [Fintype κ] [DecidableEq γ]
    {n : ℕ} {x y : Fin n → κ → γ} {j : ℕ} (h : ∀ i : Fin n, i.val < j → x i = y i) :
    suffixBlockHammingDist x y j = hammingDist (Function.uncurry x) (Function.uncurry y) := by
  rw [Cslib.ForMathlib.hammingDist_prod_type, suffixBlockHammingDist]
  refine sum_subset (filter_subset _ _) fun i _ hi => ?_
  have hlt : i.val < j := by
    simp only [mem_filter, mem_univ, true_and, not_le] at hi
    exact hi
  simp [h i hlt]

/-- For distinct messages `u` and `v`, the block suffix Hamming distance of their encodings from
`firstDiff u v h` equals the full uncurried Hamming distance. -/
@[simp, scoped grind =]
theorem suffixBlockHammingDist_encodeVec_firstDiff [DecidableEq α] {κ γ : Type*} [Fintype κ]
    [DecidableEq γ] (T : TreeCode α (κ → γ)) {n : ℕ} {u v : Fin n → α} (h : u ≠ v) :
    suffixBlockHammingDist (T.encodeVec u) (T.encodeVec v) (firstDiff u v h).val =
      hammingDist (Function.uncurry (T.encodeVec u)) (Function.uncurry (T.encodeVec v)) :=
  suffixBlockHammingDist_eq_hammingDist_of_eq_lt fun _ hi =>
    T.encodeVec_eq_of_lt_firstDiff h (Fin.lt_def.mpr hi)

/-- Splitting the full uncurried Hamming distance at index `j` into prefix blocks plus suffix
blocks. -/
theorem suffixBlockHammingDist_prefix_add {κ γ : Type*} [Fintype κ] [DecidableEq γ] {n : ℕ}
    (x y : Fin n → κ → γ) (j : ℕ) :
    (∑ i ∈ univ.filter fun i : Fin n => i.val < j, hammingDist (x i) (y i)) +
        suffixBlockHammingDist x y j =
      hammingDist (Function.uncurry x) (Function.uncurry y) := by
  rw [suffixBlockHammingDist, Cslib.ForMathlib.hammingDist_prod_type, ← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact lt_or_ge i.val j
  · rw [disjoint_left]
    intro i hi₁ hi₂
    have h₁ := (mem_filter.mp hi₁).right
    have h₂ := (mem_filter.mp hi₂).right
    omega

/-! ### Tree-code distance predicates -/

/-- Finite-horizon tree-code distance predicate: `T` has relative distance `δ` up to depth `N` if
for every `n ≤ N` and distinct `u, v : Fin n → α`, their encodings differ on at least
`δ * divergenceLen u v h` coordinates. -/
@[expose] def HasDistanceUpTo [DecidableEq α] [DecidableEq β]
    (T : TreeCode α β) (δ : ℝ) (N : ℕ) : Prop :=
  ∀ n ≤ N, ∀ (u v : Fin n → α) (h : u ≠ v),
    δ * (divergenceLen u v h : ℝ) ≤ (hammingDist (T.encodeVec u) (T.encodeVec v) : ℝ)

/-- Infinite-depth tree-code distance predicate [Gelles2017, Definition 2.1]: `T` has relative
distance `δ` at all depths `n : ℕ`. -/
@[expose] def HasDistance [DecidableEq α] [DecidableEq β]
    (T : TreeCode α β) (δ : ℝ) : Prop :=
  ∀ (n : ℕ) (u v : Fin n → α) (h : u ≠ v),
    δ * (divergenceLen u v h : ℝ) ≤ (hammingDist (T.encodeVec u) (T.encodeVec v) : ℝ)

/-- Finite-horizon block tree-code distance predicate [BravermanRao2014, Section 7] for block
alphabets `κ → γ` (in particular `Fin b → Bool` or `Fin b → ZMod 2`). -/
@[expose] def HasBlockDistanceUpTo [DecidableEq α] {κ γ : Type*} [Fintype κ] [DecidableEq γ]
    (T : TreeCode α (κ → γ)) (δ : ℝ) (N : ℕ) : Prop :=
  ∀ n ≤ N, ∀ (u v : Fin n → α) (h : u ≠ v),
    δ * ((Fintype.card κ * divergenceLen u v h : ℕ) : ℝ) ≤
      (hammingDist (Function.uncurry (T.encodeVec u)) (Function.uncurry (T.encodeVec v)) : ℝ)

/-- Infinite-depth block tree-code distance predicate [BravermanRao2014, Section 7]. -/
@[expose] def HasBlockDistance [DecidableEq α] {κ γ : Type*} [Fintype κ] [DecidableEq γ]
    (T : TreeCode α (κ → γ)) (δ : ℝ) : Prop :=
  ∀ (n : ℕ) (u v : Fin n → α) (h : u ≠ v),
    δ * ((Fintype.card κ * divergenceLen u v h : ℕ) : ℝ) ≤
      (hammingDist (Function.uncurry (T.encodeVec u)) (Function.uncurry (T.encodeVec v)) : ℝ)

/-- Infinite-depth distance restricts to any finite depth `N`. -/
theorem HasDistance.hasDistanceUpTo [DecidableEq α] [DecidableEq β] {T : TreeCode α β} {δ : ℝ}
    (hT : T.HasDistance δ) (N : ℕ) : T.HasDistanceUpTo δ N :=
  fun n _ => hT n

/-- Infinite-depth distance is equivalent to finite-horizon distance at every depth `N`. -/
theorem hasDistance_iff_forall_hasDistanceUpTo [DecidableEq α] [DecidableEq β]
    {T : TreeCode α β} {δ : ℝ} :
    T.HasDistance δ ↔ ∀ N, T.HasDistanceUpTo δ N :=
  ⟨fun hT N => hT.hasDistanceUpTo N, fun h n => h n n le_rfl⟩

/-- `HasDistanceUpTo` is antitone in the depth bound `N`. -/
theorem HasDistanceUpTo.mono_depth [DecidableEq α] [DecidableEq β] {T : TreeCode α β} {δ : ℝ}
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (hT : T.HasDistanceUpTo δ N₂) :
    T.HasDistanceUpTo δ N₁ :=
  fun n hn => hT n (le_trans hn hN)

/-- `HasDistanceUpTo` is antitone in the relative distance `δ`. -/
theorem HasDistanceUpTo.mono_dist [DecidableEq α] [DecidableEq β] {T : TreeCode α β}
    {δ₁ δ₂ : ℝ} {N : ℕ} (hδ : δ₁ ≤ δ₂) (hT : T.HasDistanceUpTo δ₂ N) :
    T.HasDistanceUpTo δ₁ N :=
  fun n hn u v h =>
    le_trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)) (hT n hn u v h)

/-- Infinite-depth block distance restricts to any finite horizon `N`. -/
theorem HasBlockDistance.hasBlockDistanceUpTo [DecidableEq α] {κ γ : Type*} [Fintype κ]
    [DecidableEq γ] {T : TreeCode α (κ → γ)} {δ : ℝ} (hT : T.HasBlockDistance δ) (N : ℕ) :
    T.HasBlockDistanceUpTo δ N :=
  fun n _ => hT n

/-! ### Suffix-distance equivalence, injectivity, and sharp `δ = 1` impossibility -/

/-- **Finite-horizon suffix-distance equivalence** [Gelles2017, Lemma 2.1]: a tree code has
distance `δ` up to depth `N` if and only if every pair of distinct length-`n ≤ N` messages has
encoded relative suffix distance at least `δ`. -/
theorem hasDistanceUpTo_iff_relSuffixDist [DecidableEq α] [DecidableEq β]
    {T : TreeCode α β} {δ : ℝ} {N : ℕ} :
    T.HasDistanceUpTo δ N ↔
      ∀ n ≤ N, ∀ u v : Fin n → α, u ≠ v →
        δ ≤ relSuffixDist (T.encodeVec u) (T.encodeVec v) := by
  constructor
  · intro hT n hn u v hne
    have hdist := hT n hn u v hne
    rw [← T.suffixHammingDist_encodeVec_firstDiff hne, divergenceLen_eq] at hdist
    exact le_relSuffixDist_iff.mpr (Or.inr ⟨firstDiff u v hne, hdist⟩)
  · intro hsfx n hn
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u v hne
      rcases le_or_gt δ 0 with hδ0 | hδpos
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hδ0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      · obtain ⟨k, hk⟩ :=
          (le_relSuffixDist_iff.mp (hsfx n hn u v hne)).resolve_left hδpos.not_ge
        rw [← T.suffixHammingDist_encodeVec_firstDiff hne, divergenceLen_eq]
        rcases le_or_gt k.val (firstDiff u v hne).val with hkj | hjk
        · have hsub : ((n - (firstDiff u v hne).val : ℕ) : ℝ) ≤ ((n - k.val : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_le_sub_left hkj n
          have hk_eq : suffixHammingDist (T.encodeVec u) (T.encodeVec v) k.val =
              suffixHammingDist (T.encodeVec u) (T.encodeVec v) (firstDiff u v hne).val := by
            rw [T.suffixHammingDist_encodeVec_firstDiff hne]
            exact suffixHammingDist_eq_hammingDist_of_eq_lt fun i hi =>
              T.encodeVec_eq_of_lt_firstDiff hne (Fin.lt_def.mpr (lt_of_lt_of_le hi hkj))
          rw [hk_eq] at hk
          exact le_trans (mul_le_mul_of_nonneg_left hsub hδpos.le) hk
        · obtain ⟨h', hfd'⟩ := firstDiff_comp_castLE k.isLt.le hne hjk
          have hih := ih k.val k.isLt (le_trans k.isLt.le hn) (u ∘ Fin.castLE k.isLt.le)
            (v ∘ Fin.castLE k.isLt.le) h'
          rw [divergenceLen_eq, ← T.suffixHammingDist_encodeVec_firstDiff h', hfd',
            encodeVec_comp_castLE, encodeVec_comp_castLE] at hih
          have hsplit := suffixHammingDist_split k.isLt.le (T.encodeVec u) (T.encodeVec v) hjk.le
          have hlen :
              ((k.val - (firstDiff u v hne).val : ℕ) : ℝ) + ((n - k.val : ℕ) : ℝ) =
                ((n - (firstDiff u v hne).val : ℕ) : ℝ) := by
            exact_mod_cast
              (show (k.val - (firstDiff u v hne).val) + (n - k.val) = n - (firstDiff u v hne).val
                by omega)
          have hsum :
              (suffixHammingDist (T.encodeVec u ∘ Fin.castLE k.isLt.le)
                  (T.encodeVec v ∘ Fin.castLE k.isLt.le) (firstDiff u v hne).val : ℝ) +
                (suffixHammingDist (T.encodeVec u) (T.encodeVec v) k.val : ℝ) =
                (suffixHammingDist (T.encodeVec u) (T.encodeVec v) (firstDiff u v hne).val : ℝ) :=
            by exact_mod_cast hsplit
          rw [← hlen, mul_add]
          linarith

/-- **Suffix-distance characterization of tree codes** [Gelles2017, Lemma 2.1]: `T` has distance
`δ` if and only if distinct length-`n` messages have encoded relative suffix distance at least `δ`
for all `n`. -/
theorem hasDistance_iff_relSuffixDist [DecidableEq α] [DecidableEq β]
    {T : TreeCode α β} {δ : ℝ} :
    T.HasDistance δ ↔
      ∀ (n : ℕ) (u v : Fin n → α), u ≠ v →
        δ ≤ relSuffixDist (T.encodeVec u) (T.encodeVec v) := by
  rw [hasDistance_iff_forall_hasDistanceUpTo]
  simp only [hasDistanceUpTo_iff_relSuffixDist]
  exact ⟨fun h n => h n n le_rfl, fun h _ n _ => h n⟩

/-- Positive distance makes `encodeVec` injective at every depth `n ≤ N`. -/
theorem encodeVec_injective_of_hasDistanceUpTo [DecidableEq α] [DecidableEq β]
    {T : TreeCode α β} {δ : ℝ} {N n : ℕ} (hδ : 0 < δ) (hn : n ≤ N)
    (hT : T.HasDistanceUpTo δ N) :
    Function.Injective (T.encodeVec (n := n)) := by
  intro u v heq
  by_contra hne
  have hdist := hT n hn u v hne
  rw [heq, hammingDist_self, Nat.cast_zero] at hdist
  have hpos : (0 : ℝ) < δ * (divergenceLen u v hne : ℝ) :=
    mul_pos hδ (Nat.cast_pos.mpr (divergenceLen_pos u v hne))
  linarith

/-- Alphabet lower bound: any tree code with positive distance at depth `1` requires at least as
many output symbols as input symbols. -/
theorem card_le_card_of_hasDistanceUpTo [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {T : TreeCode α β} {δ : ℝ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N)
    (hT : T.HasDistanceUpTo δ N) :
    Fintype.card α ≤ Fintype.card β := by
  have hinj := encodeVec_injective_of_hasDistanceUpTo hδ hN hT
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa using hcard

/-- Sharp `δ = 1` finite-depth alphabet bound: `HasDistanceUpTo T 1 n` for `n > 0` forces every
distinct pair of length-`n` inputs to receive distinct final output symbols, so
`Fintype.card α ^ n ≤ Fintype.card β`. -/
theorem card_pow_le_card_of_hasDistanceUpTo_one [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {T : TreeCode α β} {n : ℕ} (hn : 0 < n)
    (hT : T.HasDistanceUpTo 1 n) :
    Fintype.card α ^ n ≤ Fintype.card β := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hinj : Function.Injective fun u : Fin n → α => T.encodeVec u last := by
    intro u v heq
    by_contra hne
    set j := firstDiff u v hne
    have hdist : n - j.val ≤ suffixHammingDist (T.encodeVec u) (T.encodeVec v) j.val := by
      have h1 := hT n le_rfl u v hne
      rw [one_mul, divergenceLen_eq, ← T.suffixHammingDist_encodeVec_firstDiff hne] at h1
      exact_mod_cast h1
    have hsub : (univ.filter fun i : Fin n => j.val ≤ i.val ∧ T.encodeVec u i ≠ T.encodeVec v i) ⊆
        (univ.filter fun i : Fin n => j.val ≤ i.val) :=
      fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).right.left⟩
    have hEq := eq_of_subset_of_card_le hsub
      ((Cslib.ForMathlib.Fin.card_filter_le_val (n := n) j.val).symm ▸ hdist)
    have hlast_mem : last ∈ univ.filter fun i : Fin n => j.val ≤ i.val :=
      mem_filter.mpr ⟨mem_univ _, Nat.le_sub_one_of_lt j.isLt⟩
    rw [← hEq] at hlast_mem
    exact (mem_filter.mp hlast_mem).right.right heq
  simpa using Fintype.card_le_of_injective _ hinj

/-- **Sharp `δ = 1` impossibility for infinite tree codes**: no tree code over a nontrivial input
alphabet `α` and finite output alphabet `β` can achieve relative distance `1`. Hence `δ < 1` is
necessary for constant-alphabet infinite tree codes. -/
theorem not_exists_treeCode_hasDistance_one [Nontrivial α] [Finite β]
    [DecidableEq α] [DecidableEq β] :
    ¬∃ T : TreeCode α β, T.HasDistance 1 := by
  have := Fintype.ofFinite β
  rintro ⟨T, hT⟩
  obtain ⟨a₀, a₁, hab⟩ := exists_pair_ne α
  let f : Bool → α := fun b => cond b a₁ a₀
  have hf : Function.Injective f := by
    intro b₁ b₂ h
    cases b₁ <;> cases b₂
    · rfl
    · exact (hab h).elim
    · exact (hab h.symm).elim
    · rfl
  let T' : TreeCode Bool β := ⟨fun hist b => T.edgeLabel (hist.map f) (f b)⟩
  have hEnc : ∀ {n : ℕ} (u : Fin n → Bool), T'.encodeVec u = T.encodeVec (f ∘ u) := by
    intro n u
    funext i
    simp [T', encodeVec_apply, List.map_ofFn, Function.comp_def]
  have hT' : T'.HasDistance 1 := by
    intro n u v hne
    have hne' : f ∘ u ≠ f ∘ v := fun heq => hne (funext fun i => hf (congrFun heq i))
    have hfd : firstDiff (f ∘ u) (f ∘ v) hne' = firstDiff u v hne := by
      rw [firstDiff_eq_iff]
      exact ⟨hf.ne (apply_firstDiff_ne u v hne),
        fun j hj => congrArg f (eq_of_lt_firstDiff hne hj)⟩
    have hlen : divergenceLen (f ∘ u) (f ∘ v) hne' = divergenceLen u v hne := by
      rw [divergenceLen_eq, divergenceLen_eq, hfd]
    rw [hEnc u, hEnc v, ← hlen]
    exact hT n (f ∘ u) (f ∘ v) hne'
  set n := Fintype.card β + 1
  have hle := card_pow_le_card_of_hasDistanceUpTo_one (T := T') (n := n) (Nat.succ_pos _)
    (hT'.hasDistanceUpTo n)
  simp only [Fintype.card_bool] at hle
  have hlt : Fintype.card β < 2 ^ n := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  omega

/-! ### Inline positive and negative boundary witnesses -/

-- Positive boundary witness: over an infinite output alphabet `List Bool`, emitting the full
-- path history achieves distance `δ = 1` at all depths (showing `[Finite β]` is sharp in
-- `not_exists_treeCode_hasDistance_one`).
private example :
    (⟨fun hist a => hist ++ [a]⟩ : TreeCode Bool (List Bool)).HasDistance 1 := by
  intro n u v hne
  set j := firstDiff u v hne
  have hsub : (univ.filter fun i : Fin n => j.val ≤ i.val) ⊆
      univ.filter fun i : Fin n =>
        (⟨fun hist a => hist ++ [a]⟩ : TreeCode Bool (List Bool)).encodeVec u i ≠
          (⟨fun hist a => hist ++ [a]⟩ : TreeCode Bool (List Bool)).encodeVec v i := by
    intro i hi
    have hji : j.val ≤ i.val := (mem_filter.mp hi).right
    refine mem_filter.mpr ⟨mem_univ i, fun heq => ?_⟩
    simp only [encodeVec_apply] at heq
    rcases lt_or_eq_of_le hji with hlt | hEq
    · have hget := congrArg (fun l : List Bool => l[j.val]?) heq
      have hlu :
          j.val < (List.ofFn fun k : Fin i.val => u ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩).length :=
        by simpa using hlt
      rw [List.getElem?_append_left hlu, List.getElem?_append_left (by simpa using hlt),
        List.getElem?_eq_getElem hlu, List.getElem?_eq_getElem (by simpa using hlt)] at hget
      simp only [List.getElem_ofFn, Option.some.injEq] at hget
      exact apply_firstDiff_ne u v hne hget
    · have hget := congrArg List.getLast? heq
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hget
      exact apply_firstDiff_ne u v hne (by simpa [Fin.ext hEq.symm] using hget)
  rw [one_mul, divergenceLen_eq]
  exact_mod_cast (Cslib.ForMathlib.Fin.card_filter_le_val (n := n) j.val) ▸ card_le_card hsub

-- Positive and negative boundary witness: the memoryless identity tree code on `Bool` achieves
-- finite-horizon distance `1 / 2` up to depth `2`, but fails `HasDistance δ` for every `0 < δ`.
private example :
    let T : TreeCode Bool Bool := ⟨fun _ a => a⟩
    T.HasDistanceUpTo (1 / 2) 2 ∧ ∀ δ : ℝ, 0 < δ → ¬T.HasDistance δ := by
  intro T
  have hEnc : ∀ {n : ℕ} (u : Fin n → Bool), T.encodeVec u = u := fun _ => rfl
  have hup : T.HasDistanceUpTo (1 / 2) 2 := by
    intro n hn u v hne
    rw [hEnc, hEnc]
    have hpos : (1 : ℝ) ≤ (hammingDist u v : ℝ) := by exact_mod_cast hammingDist_pos.mpr hne
    have hlen' : (divergenceLen u v hne : ℝ) ≤ 2 := by
      exact_mod_cast le_trans (divergenceLen_le u v hne) hn
    linarith
  refine ⟨hup, fun δ hδ hT => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : 0 < m := by
    by_contra h0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, Nat.cast_zero] at hm
    exact not_lt_of_ge (by positivity) hm
  let u : Fin m → Bool := fun i => decide (i.val = 0)
  let v : Fin m → Bool := fun _ => false
  have hne : u ≠ v := fun heq => by
    have h0 := congrFun heq ⟨0, hm0⟩
    simp [u, v] at h0
  have hfd : firstDiff u v hne = ⟨0, hm0⟩ := by
    rw [firstDiff_eq_iff]
    exact ⟨by simp [u, v], fun j hj => absurd hj (by simp [Fin.lt_def])⟩
  have hdist := hT m u v hne
  rw [hEnc, hEnc, divergenceLen_eq, hfd] at hdist
  have hham : hammingDist u v = 1 := by
    rw [hammingDist_eq_one_iff]
    exact ⟨⟨0, hm0⟩, by simp [u, v], fun i hi => by
      have hi0 : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      simp [u, v, hi0]⟩
  rw [hham] at hdist
  simp only [Nat.sub_zero, Nat.cast_one] at hdist
  have hgt : 1 < δ * (m : ℝ) := by rwa [div_lt_iff₀ hδ, mul_comm] at hm
  linarith

-- Negative witness for `HasDistanceUpTo T 1 2` on `Bool → Bool` via
-- `card_pow_le_card_of_hasDistanceUpTo_one`.
private example (T : TreeCode Bool Bool) : ¬T.HasDistanceUpTo 1 2 := by
  intro hT
  have h := card_pow_le_card_of_hasDistanceUpTo_one (T := T) (n := 2) (by omega) hT
  simp at h

end TreeCode

end Cslib.Code
