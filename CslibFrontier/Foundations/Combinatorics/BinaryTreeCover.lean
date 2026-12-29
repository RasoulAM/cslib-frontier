/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogSum
import CslibFrontier.Tactic.LinarithCast

/-!
# Complete Binary Tree Cover Bound

This module formalizes the minimal covering set `cover S` of a leaf subset `S` in a complete
binary tree of height `h` (`n = 2 ^ h` leaves) and proves the logarithmic cover-size bound of
[BonehShoup2023], Section 5.6 (Definition 5.4 and Theorem 5.8, pp. 206–207).

## Main definitions

* `Cslib.CompleteBinaryTree.Node`: nodes `(level, index)` in a complete binary tree of height `h`.
* `Cslib.CompleteBinaryTree.Node.ancestor`, `Cslib.CompleteBinaryTree.Node.inPrefix`: unique
  level ancestors and the canonical dyadic prefix decomposition of `{u | u < m}`.
* `Cslib.CompleteBinaryTree.Covers`: `Covers W S` holds when the leaves descending from `W` are
  precisely `S`.
* `Cslib.CompleteBinaryTree.cover`: canonical minimal covering set `cover S` of `S`.

## Main results

* `Cslib.CompleteBinaryTree.covers_cover`: `cover S` covers `S`.
* `Cslib.CompleteBinaryTree.card_cover_le_of_covers`: every cover of `S` has cardinality at least
  `(cover S).card`.
* `Cslib.CompleteBinaryTree.card_cover_le`: for `1 ≤ r` and `S.card + r = 2 ^ h`,
  `(cover S).card ≤ r * Real.logb 2 (2 ^ h / r)` (Theorem 5.8).
* `Cslib.CompleteBinaryTree.Node.existsUnique_inPrefix_coversLeaf`,
  `Cslib.CompleteBinaryTree.Node.card_inPrefix_le`: exact dyadic prefix partition of `{u | u < m}`
  into at most `max 1 h` nodes (at most `h` when `m < 2 ^ h`).

## Deviations from [BonehShoup2023]

* Theorem 5.8 writes `|S| = n - r` with `1 ≤ r ≤ n`; here the hypothesis is stated as
  `S.card + r = 2 ^ h` together with `1 ≤ r` so `r ≤ 2 ^ h` is built in without natural-number
  subtraction truncation.
* In the `r₁ = 0` branch of the inductive proof of Theorem 5.8 ([BonehShoup2023], p. 207), the
  printed display writes `|cover(S)| = |cover(S₂)|`, omitting the `+ 1` for the full half's root;
  `card_cover_le` accounts for that `+ 1` using `1 ≤ r`.

## References

* [BonehShoup2023] Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*,
  version 0.6, Section 5.6, Definition 5.4 and Theorem 5.8, pp. 206–207.
-/

public section

namespace Cslib.CompleteBinaryTree

open Finset

/-- A node in the complete binary tree of height `h` (`2 ^ h` leaves).
Nodes at `level` cover `2 ^ level` contiguous leaves; `level = 0` is a leaf and `level = h` is
the root. -/
@[ext]
structure Node (h : ℕ) where
  /-- Height above the leaf layer (`0` at leaves, `h` at the root). -/
  level : ℕ
  /-- Left-to-right index among nodes at `level`. -/
  index : ℕ
  /-- Level is bounded by the tree height. -/
  level_le : level ≤ h
  /-- Index is bounded by the number of nodes at `level`. -/
  index_lt : index < 2 ^ (h - level)
  deriving @[expose] DecidableEq

/-- The root of the complete binary tree of height `h`. -/
@[expose]
def Node.root (h : ℕ) : Node h :=
  ⟨h, 0, le_rfl, by simp⟩

/-- Leaf `i` belongs to the subtree rooted at `v` ([BonehShoup2023], Definition 5.4). -/
@[expose]
def Node.CoversLeaf {h : ℕ} (v : Node h) (i : Fin (2 ^ h)) : Prop :=
  i.val / 2 ^ v.level = v.index

instance {h : ℕ} (v : Node h) (i : Fin (2 ^ h)) : Decidable (v.CoversLeaf i) :=
  inferInstanceAs (Decidable (i.val / 2 ^ v.level = v.index))

/-- The root node covers every leaf of the complete binary tree. -/
theorem Node.root_coversLeaf {h : ℕ} (i : Fin (2 ^ h)) : (Node.root h).CoversLeaf i := by
  simp [Node.CoversLeaf, Node.root, Nat.div_eq_of_lt i.isLt]

/-- Embedding of the left subtree of height `h` into height `h + 1`. -/
@[expose]
def Node.leftEmb {h : ℕ} : Node h ↪ Node (h + 1) where
  toFun v :=
    ⟨v.level, v.index, v.level_le.trans (Nat.le_succ h),
      v.index_lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))⟩
  inj' u v hEq := by
    cases u; cases v
    simp only [Node.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    rfl

/-- Embedding of the right subtree of height `h` into height `h + 1`. -/
@[expose]
def Node.rightEmb {h : ℕ} : Node h ↪ Node (h + 1) where
  toFun v :=
    ⟨v.level, 2 ^ (h - v.level) + v.index, v.level_le.trans (Nat.le_succ h), by
      have hvl : v.level ≤ h := v.level_le
      have hexp : h + 1 - v.level = (h - v.level) + 1 := by omega
      rw [hexp, pow_succ', two_mul]
      exact Nat.add_lt_add_left v.index_lt _⟩
  inj' u v hEq := by
    cases u; cases v
    simp only [Node.mk.injEq] at hEq
    rcases hEq with ⟨rfl, hidx⟩
    simp only [Nat.add_left_cancel_iff] at hidx
    subst hidx
    rfl

@[simp]
private theorem Node.level_leftEmb {h : ℕ} (v : Node h) : (Node.leftEmb v).level = v.level := rfl

@[simp]
private theorem Node.index_leftEmb {h : ℕ} (v : Node h) : (Node.leftEmb v).index = v.index := rfl

@[simp]
private theorem Node.level_rightEmb {h : ℕ} (v : Node h) : (Node.rightEmb v).level = v.level := rfl

@[simp]
private theorem Node.index_rightEmb {h : ℕ} (v : Node h) :
    (Node.rightEmb v).index = 2 ^ (h - v.level) + v.index := rfl

private theorem Node.leftEmb_ne_rightEmb {h : ℕ} (u v : Node h) :
    Node.leftEmb u ≠ Node.rightEmb v := fun hEq => by
  have := u.index_lt
  simp only [Node.ext_iff, Node.level_leftEmb, Node.index_leftEmb, Node.level_rightEmb,
    Node.index_rightEmb] at hEq
  grind

private theorem nat_two_pow_add_div {a k h : ℕ} (hk : k ≤ h) :
    (a + 2 ^ h) / 2 ^ k = 2 ^ (h - k) + a / 2 ^ k := by
  rw [add_comm, show 2 ^ h = 2 ^ k * 2 ^ (h - k) by rw [← pow_add, Nat.add_sub_cancel' hk],
    Nat.mul_add_div (by positivity)]

private theorem leftEmb_coversLeaf_castAdd {h : ℕ} (v : Node h) (i : Fin (2 ^ h)) :
    (Node.leftEmb v).CoversLeaf
      (Fin.cast (by rw [pow_succ', two_mul]) (Fin.castAdd (2 ^ h) i)) ↔ v.CoversLeaf i := by
  simp [Node.CoversLeaf]

private theorem rightEmb_coversLeaf_natAdd {h : ℕ} (v : Node h) (i : Fin (2 ^ h)) :
    (Node.rightEmb v).CoversLeaf
      (Fin.cast (by rw [pow_succ', two_mul]) (Fin.natAdd (2 ^ h) i)) ↔ v.CoversLeaf i := by
  simp [Node.CoversLeaf, nat_two_pow_add_div v.level_le]

private theorem not_leftEmb_coversLeaf_natAdd {h : ℕ} (v : Node h) (i : Fin (2 ^ h)) :
    ¬ (Node.leftEmb v).CoversLeaf
      (Fin.cast (by rw [pow_succ', two_mul]) (Fin.natAdd (2 ^ h) i)) := by
  simp only [Node.CoversLeaf, Node.level_leftEmb, Node.index_leftEmb, Fin.val_cast,
    Fin.val_natAdd, Nat.add_comm (2 ^ h), nat_two_pow_add_div v.level_le]
  exact Nat.ne_of_gt (v.index_lt.trans_le (Nat.le_add_right _ _))

private theorem not_rightEmb_coversLeaf_castAdd {h : ℕ} (v : Node h) (i : Fin (2 ^ h)) :
    ¬ (Node.rightEmb v).CoversLeaf
      (Fin.cast (by rw [pow_succ', two_mul]) (Fin.castAdd (2 ^ h) i)) := by
  have hdiv : i.val / 2 ^ v.level < 2 ^ (h - v.level) :=
    Nat.div_lt_of_lt_mul (by simpa only [← pow_add, Nat.add_sub_cancel' v.level_le] using i.isLt)
  simp [Node.CoversLeaf]; omega

/-- A set `W` of nodes *covers* a leaf set `S` iff the leaves descending from `W` are
precisely the leaves in `S` ([BonehShoup2023], Definition 5.4). -/
@[expose]
def Covers {h : ℕ} (W : Finset (Node h)) (S : Finset (Fin (2 ^ h))) : Prop :=
  ∀ i : Fin (2 ^ h), i ∈ S ↔ ∃ v ∈ W, v.CoversLeaf i

/-- Left-half restriction of a leaf set `S : Finset (Fin (2 ^ (h + 1)))`. -/
@[expose]
def leftPart {h : ℕ} (S : Finset (Fin (2 ^ (h + 1)))) : Finset (Fin (2 ^ h)) :=
  Finset.univ.filter fun i =>
    Fin.cast (by rw [pow_succ', two_mul]) (Fin.castAdd (2 ^ h) i) ∈ S

/-- Right-half restriction of a leaf set `S : Finset (Fin (2 ^ (h + 1)))`. -/
@[expose]
def rightPart {h : ℕ} (S : Finset (Fin (2 ^ (h + 1)))) : Finset (Fin (2 ^ h)) :=
  Finset.univ.filter fun i =>
    Fin.cast (by rw [pow_succ', two_mul]) (Fin.natAdd (2 ^ h) i) ∈ S

private theorem card_leftPart_add_rightPart {h : ℕ} (S : Finset (Fin (2 ^ (h + 1)))) :
    (leftPart S).card + (rightPart S).card = S.card := by
  have he : 2 ^ h + 2 ^ h = 2 ^ (h + 1) := by rw [pow_succ', two_mul]
  simp only [leftPart, rightPart, Finset.card_filter]
  rw [← Fin.sum_univ_add (f := fun i => if Fin.cast he i ∈ S then 1 else 0),
    Fintype.sum_equiv (finCongr he) (fun i => if Fin.cast he i ∈ S then 1 else 0)
      (fun j => if j ∈ S then 1 else 0) fun _ => rfl]
  simp

/-- The canonical optimal cover `cover S` of a leaf subset `S` in the complete binary tree of
height `h` ([BonehShoup2023], Definition 5.4 and remark before Theorem 5.8). -/
@[expose]
def cover : {h : ℕ} → Finset (Fin (2 ^ h)) → Finset (Node h)
  | 0, S => if S = Finset.univ then {Node.root 0} else ∅
  | h + 1, S =>
      if S = Finset.univ then {Node.root (h + 1)}
      else (cover (leftPart S)).map Node.leftEmb ∪ (cover (rightPart S)).map Node.rightEmb

/-- Covering all leaves yields the singleton root `{Node.root h}`
([BonehShoup2023], Definition 5.4). -/
theorem cover_univ {h : ℕ} : cover (h := h) Finset.univ = {Node.root h} := by
  cases h <;> simp [cover]

private theorem disjoint_map_leftEmb_rightEmb {h : ℕ} (A B : Finset (Node h)) :
    Disjoint (A.map Node.leftEmb) (B.map Node.rightEmb) := by
  simp only [Finset.disjoint_left, Finset.mem_map]
  rintro _ ⟨u, -, rfl⟩ ⟨v, -, hv⟩
  exact Node.leftEmb_ne_rightEmb u v hv.symm

private theorem card_cover_of_ne_univ {h : ℕ} {S : Finset (Fin (2 ^ (h + 1)))}
    (hS : S ≠ Finset.univ) :
    (cover S).card = (cover (leftPart S)).card + (cover (rightPart S)).card := by
  simp [cover, hS, Finset.card_union_of_disjoint (disjoint_map_leftEmb_rightEmb _ _)]

/-- A cover split along the two halves covers each half of the leaf set. -/
private theorem covers_map_union_iff {h : ℕ} {A B : Finset (Node h)}
    {S : Finset (Fin (2 ^ (h + 1)))} :
    Covers (A.map Node.leftEmb ∪ B.map Node.rightEmb) S ↔
      Covers A (leftPart S) ∧ Covers B (rightPart S) := by
  have he : 2 ^ h + 2 ^ h = 2 ^ (h + 1) := by rw [pow_succ', two_mul]
  rw [Covers, ← (finCongr he).forall_congr_right, Fin.forall_fin_add]
  simp only [Covers, leftPart, rightPart, Finset.mem_filter, Finset.mem_univ, true_and,
    finCongr_apply, Finset.mem_union, Finset.mem_map, or_and_right, exists_or,
    exists_exists_and_eq_and, leftEmb_coversLeaf_castAdd, not_rightEmb_coversLeaf_castAdd,
    rightEmb_coversLeaf_natAdd, not_leftEmb_coversLeaf_natAdd, and_false, exists_false, or_false,
    false_or]

/-- `cover S` covers `S` ([BonehShoup2023], Definition 5.4). -/
theorem covers_cover {h : ℕ} (S : Finset (Fin (2 ^ h))) : Covers (cover S) S := by
  induction h with
  | zero =>
    have : Subsingleton (Fin (2 ^ 0)) := inferInstanceAs (Subsingleton (Fin 1))
    obtain rfl | hne := S.eq_empty_or_nonempty
    · simp [cover, Covers, (Finset.singleton_nonempty _).ne_empty.symm]
    · rw [hne.eq_univ, cover_univ]
      simp [Covers, Node.root_coversLeaf]
  | succ h ih =>
    by_cases hS : S = Finset.univ
    · simp [hS, cover_univ, Covers, Node.root_coversLeaf]
    · simp only [cover, hS, ↓reduceIte]
      exact covers_map_union_iff.2 ⟨ih _, ih _⟩

private theorem Node.exists_leftEmb_or_rightEmb {h : ℕ} {w : Node (h + 1)}
    (hw : w ≠ Node.root (h + 1)) :
    (∃ u : Node h, Node.leftEmb u = w) ∨ (∃ u : Node h, Node.rightEmb u = w) := by
  have hwl : w.level ≤ h := Nat.lt_succ_iff.mp <| lt_of_le_of_ne w.level_le fun hl =>
    hw (Node.ext hl (by simpa [hl, Node.root] using w.index_lt))
  have hwidx : w.index < 2 ^ (h - w.level) + 2 ^ (h - w.level) := by
    simpa only [show h + 1 - w.level = h - w.level + 1 by omega, pow_succ', two_mul] using
      w.index_lt
  by_cases hli : w.index < 2 ^ (h - w.level)
  · exact .inl ⟨⟨w.level, w.index, hwl, hli⟩, Node.ext rfl rfl⟩
  · exact .inr ⟨⟨w.level, w.index - 2 ^ (h - w.level), hwl, by omega⟩,
      Node.ext rfl (by simp; omega)⟩

/-- Every cover of `S` has at least as many nodes as `cover S`, justifying `cover S` as the
smallest covering set ([BonehShoup2023], Definition 5.4). -/
theorem card_cover_le_of_covers {h : ℕ} {W : Finset (Node h)} {S : Finset (Fin (2 ^ h))}
    (hW : Covers W S) : (cover S).card ≤ W.card := by
  have huniv {h : ℕ} {W : Finset (Node h)} (hW : Covers W Finset.univ) :
      (cover (h := h) Finset.univ).card ≤ W.card := by
    obtain ⟨v, hv, -⟩ := (hW ⟨0, Nat.two_pow_pos _⟩).1 (Finset.mem_univ _)
    simpa [cover_univ] using Finset.card_pos.2 ⟨v, hv⟩
  induction h with
  | zero =>
    by_cases hS : S = Finset.univ
    · exact hS ▸ huniv (hS ▸ hW)
    · simp only [cover, hS, ↓reduceIte, Finset.card_empty, zero_le]
  | succ h ih =>
    by_cases hS : S = Finset.univ
    · exact hS ▸ huniv (hS ▸ hW)
    have hnotRoot : Node.root (h + 1) ∉ W := fun hroot =>
      hS (Finset.eq_univ_of_forall fun i => (hW i).2 ⟨_, hroot, Node.root_coversLeaf i⟩)
    let A := W.preimage Node.leftEmb Node.leftEmb.injective.injOn
    let B := W.preimage Node.rightEmb Node.rightEmb.injective.injOn
    have hW_eq : W = A.map Node.leftEmb ∪ B.map Node.rightEmb := Finset.ext fun w => by
      simp only [A, B, Finset.mem_union, Finset.mem_map, Finset.mem_preimage]
      refine ⟨fun hw => ?_, by rintro (⟨_, hu, rfl⟩ | ⟨_, hu, rfl⟩) <;> exact hu⟩
      exact (Node.exists_leftEmb_or_rightEmb (ne_of_mem_of_not_mem hw hnotRoot)).imp
        (fun ⟨u, hu⟩ => ⟨u, hu.symm ▸ hw, hu⟩) fun ⟨u, hu⟩ => ⟨u, hu.symm ▸ hw, hu⟩
    obtain ⟨hA, hB⟩ := covers_map_union_iff.1 (hW_eq ▸ hW)
    simp only [card_cover_of_ne_univ hS, hW_eq,
      Finset.card_union_of_disjoint (disjoint_map_leftEmb_rightEmb A B), Finset.card_map]
    exact Nat.add_le_add (ih hA) (ih hB)

/-- The binary log-sum inequality `(a + b) log₂ (a + b) ≤ a log₂ a + b log₂ b + (a + b)`. -/
private theorem add_mul_logb_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) * Real.logb 2 (a + b) ≤ a * Real.logb 2 a + b * Real.logb 2 b + (a + b) := by
  have hsum := Real.sum_mul_log_div_card_le (Finset.univ : Finset Bool)
    (x := fun t => if t then a else b) (fun t _ => by cases t <;> positivity)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.card_univ,
    Fintype.card_bool, Nat.cast_ofNat, Real.log_div (by positivity : a + b ≠ 0) two_ne_zero] at hsum
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← mul_le_mul_iff_left₀ hlog2]
  simp only [Real.logb, add_mul, mul_assoc, div_mul_cancel₀ _ hlog2.ne']; linarith

private theorem logb_two_pow_div (h : ℕ) {m : ℝ} (hm : 0 < m) :
    Real.logb 2 (2 ^ h / m) = h - Real.logb 2 m := by
  rw [Real.logb_div (by positivity) hm.ne', Real.logb_pow, Real.logb_self_eq_one one_lt_two,
    mul_one]

/-- **Theorem 5.8 ([BonehShoup2023], p. 207):** In a complete binary tree with `n = 2 ^ h` leaves,
for every `1 ≤ r ≤ n` and every subset `S` of `n - r` leaves (written `S.card + r = 2 ^ h` so
`r ≤ 2 ^ h` is built in without natural-number subtraction truncation),
`|cover(S)| ≤ r * log₂(n / r)`. In the `r₁ = 0` case, the printed proof omits the `+ 1` for the
full half's root (`|cover(S)| = |cover(S₂)|`); the bound still holds because `1 ≤ r`. -/
theorem card_cover_le {h r : ℕ} {S : Finset (Fin (2 ^ h))}
    (hr : 1 ≤ r) (hS : S.card + r = 2 ^ h) :
    ((cover S).card : ℝ) ≤ (r : ℝ) * Real.logb 2 ((2 ^ h : ℝ) / r) := by
  induction h generalizing r with
  | zero =>
    obtain rfl : S = ∅ := Finset.card_eq_zero.1 (by omega)
    obtain rfl : r = 1 := by simpa using hS
    simp [cover]
  | succ h ih =>
    have hSne : S ≠ Finset.univ := fun h => by simp [h] at hS; omega
    obtain ⟨r1, hS1⟩ := Nat.exists_eq_add_of_le (by simpa using (leftPart S).card_le_univ)
    obtain ⟨r2, hS2⟩ := Nat.exists_eq_add_of_le (by simpa using (rightPart S).card_le_univ)
    have hrsum : r1 + r2 = r := by cast_linarith [card_leftPart_add_rightPart S, pow_succ 2 h]
    have hhalf {T : Finset (Fin (2 ^ h))} {m : ℕ} (hm : 1 ≤ m) (hT : 2 ^ h = T.card + m) :
        ((cover T).card : ℝ) ≤ m * (h - Real.logb 2 m) := by
      simpa only [logb_two_pow_div _ (by positivity : (0 : ℝ) < m)] using ih hm hT.symm
    have hfull {T : Finset (Fin (2 ^ h))} (hT : 2 ^ h = T.card + 0) : ((cover T).card : ℝ) = 1 := by
      simp [Finset.eq_univ_of_card T (by simpa using hT.symm), cover_univ]
    rw [card_cover_of_ne_univ hSne, Nat.cast_add, logb_two_pow_div _ (by positivity)]
    rcases Nat.eq_zero_or_pos r1 with rfl | h1
    · obtain rfl : r2 = r := by omega
      cast_linarith [hfull hS1, hhalf hr hS2]
    rcases Nat.eq_zero_or_pos r2 with rfl | h2
    · obtain rfl : r1 = r := by omega
      cast_linarith [hfull hS2, hhalf hr hS1]
    subst hrsum
    cast_linarith [hhalf h1 hS1, hhalf h2 hS2,
      add_mul_logb_le (Nat.cast_pos.2 h1 : (0 : ℝ) < r1) (Nat.cast_pos.2 h2)]

section PrefixCover

/-- The only node at level `h` is the root `Node.root h`. -/
theorem Node.eq_root_of_level_eq {h : ℕ} {v : Node h} (hv : v.level = h) : v = Node.root h := by
  refine Node.ext hv ?_
  have hlt : v.index < 1 := calc
    v.index < 2 ^ (h - v.level) := v.index_lt
    _ = 1 := by rw [hv, Nat.sub_self, pow_zero]
  change v.index = 0
  omega

/-- Equivalence between `Node h` and the dependent pair of its level and block index. -/
@[expose] def Node.equivSigma (h : ℕ) :
    Node h ≃ (l : Fin (h + 1)) × Fin (2 ^ (h - l.val)) where
  toFun v := ⟨⟨v.level, Nat.lt_succ_of_le v.level_le⟩, ⟨v.index, v.index_lt⟩⟩
  invFun p := ⟨p.1.val, p.2.val, Nat.lt_succ_iff.mp p.1.isLt, p.2.isLt⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

instance (h : ℕ) : Fintype (Node h) :=
  Fintype.ofEquiv _ (Node.equivSigma h).symm

/-- The unique node at level `l` covering leaf `u : Fin (2 ^ h)`. -/
@[expose] def Node.ancestor {h : ℕ} (u : Fin (2 ^ h)) (l : Fin (h + 1)) : Node h :=
  ⟨l.val, u.val / 2 ^ l.val, Nat.lt_succ_iff.mp l.isLt, Nat.div_lt_of_lt_mul <| by
    calc u.val < 2 ^ h := u.isLt
      _ = 2 ^ (l.val + (h - l.val)) := by
        congr 1
        omega
      _ = 2 ^ l.val * 2 ^ (h - l.val) := pow_add 2 l.val (h - l.val)⟩

/-- A node `v` covers leaf `u` iff `v` is the unique ancestor of `u` at `v.level`. -/
theorem Node.coversLeaf_iff_eq_ancestor {h : ℕ} (v : Node h) (u : Fin (2 ^ h)) :
    v.CoversLeaf u ↔ v = Node.ancestor u ⟨v.level, Nat.lt_succ_of_le v.level_le⟩ := by
  constructor
  · intro hv
    exact Node.ext rfl hv.symm
  · intro hv
    rw [hv]
    rfl

/-- Predicate selecting the canonical dyadic nodes whose disjoint subtrees partition `{u | u < m}`:
at level `l`, the block with index `m / 2 ^ l - 1` is selected iff bit `l` of `m` is `1`. -/
@[expose] def Node.inPrefix {h : ℕ} (m : ℕ) (v : Node h) : Prop :=
  (m / 2 ^ v.level) % 2 = 1 ∧ v.index + 1 = m / 2 ^ v.level

instance {h : ℕ} (m : ℕ) (v : Node h) : Decidable (v.inPrefix m) :=
  inferInstanceAs
    (Decidable ((m / 2 ^ v.level) % 2 = 1 ∧ v.index + 1 = m / 2 ^ v.level))

/-- No node is selected for the empty prefix `m = 0`. -/
@[simp] theorem Node.not_inPrefix_zero {h : ℕ} (v : Node h) : ¬ v.inPrefix 0 := by
  simp [Node.inPrefix]

/-- At each level, at most one node belongs to `inPrefix m`. -/
theorem Node.eq_of_inPrefix_of_level_eq {h m : ℕ} {v₁ v₂ : Node h}
    (h₁ : v₁.inPrefix m) (h₂ : v₂.inPrefix m) (hl : v₁.level = v₂.level) : v₁ = v₂ := by
  refine Node.ext hl ?_
  have e1 := h₁.2
  have e2 := h₂.2
  rw [hl] at e1
  omega

/-- Every prefix `m < 2 ^ h` uses at most `h` dyadic nodes (none at the root level `h`). -/
theorem Node.card_inPrefix_le_of_lt {h m : ℕ} (hm : m < 2 ^ h) :
    (Finset.univ.filter fun v : Node h => v.inPrefix m).card ≤ h := by
  let S := Finset.univ.filter fun v : Node h => v.inPrefix m
  have hinj : Set.InjOn (fun v : Node h => v.level) S := by
    intro v₁ hv₁ v₂ hv₂ heq
    exact eq_of_inPrefix_of_level_eq (Finset.mem_filter.mp hv₁).2
      (Finset.mem_filter.mp hv₂).2 heq
  have himg : S.image (fun v : Node h => v.level) ⊆ Finset.range h := by
    intro k hk
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    have hmem := (Finset.mem_filter.mp hv).2
    refine Finset.mem_range.mpr ?_
    have hle : v.level ≤ h := v.level_le
    by_contra hge
    have heq : v.level = h := by omega
    have hlt : m < 2 ^ v.level := by
      rw [heq]
      exact hm
    have hdiv : m / 2 ^ v.level = 0 := Nat.div_eq_of_lt hlt
    have := hmem.1
    omega
  calc S.card = (S.image fun v : Node h => v.level).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range h).card := Finset.card_le_card himg
    _ = h := Finset.card_range h

/-- The full prefix `m = 2 ^ h` uses exactly one dyadic node (the root). -/
theorem Node.card_inPrefix_two_pow (h : ℕ) :
    (Finset.univ.filter fun v : Node h => v.inPrefix (2 ^ h)).card = 1 := by
  have hfilter : (Finset.univ.filter fun v : Node h => v.inPrefix (2 ^ h)) = {Node.root h} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hv
      have hl : v.level = h := by
        have hle := v.level_le
        by_contra hne
        have hlt : v.level < h := by omega
        have hpow : 2 ^ h = 2 ^ v.level * 2 ^ (h - v.level) := by
          rw [← pow_add]
          congr 1
          omega
        have hdiv : 2 ^ h / 2 ^ v.level = 2 ^ (h - v.level) := by
          rw [hpow, Nat.mul_div_right _ (by positivity)]
        have heven : 2 ^ (h - v.level) % 2 = 0 := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h - v.level ≠ 0)
          rw [hk, pow_succ]
          omega
        have := hv.1
        omega
      exact eq_root_of_level_eq hl
    · rintro rfl
      simp [Node.inPrefix, Node.root]
  rw [hfilter, Finset.card_singleton]

/-- Every prefix `m ≤ 2 ^ h` uses at most `max 1 h` dyadic nodes. -/
theorem Node.card_inPrefix_le {h m : ℕ} (hm : m ≤ 2 ^ h) :
    (Finset.univ.filter fun v : Node h => v.inPrefix m).card ≤ max 1 h := by
  rcases hm.eq_or_lt with rfl | hlt
  · rw [card_inPrefix_two_pow]
    exact le_max_left 1 h
  · exact (card_inPrefix_le_of_lt hlt).trans (le_max_right 1 h)

/-- Every leaf covered by a node in `inPrefix m` lies strictly below `m`. -/
theorem Node.lt_of_inPrefix_of_coversLeaf {h m : ℕ} {v : Node h} {u : Fin (2 ^ h)}
    (hp : v.inPrefix m) (hc : v.CoversLeaf u) : u.val < m := by
  have h1 : u.val < 2 ^ v.level * (u.val / 2 ^ v.level + 1) :=
    Nat.lt_mul_div_succ u.val (Nat.two_pow_pos _)
  have h2 : (m / 2 ^ v.level) * 2 ^ v.level ≤ m :=
    Nat.div_mul_le_self m (2 ^ v.level)
  have h3 : u.val / 2 ^ v.level + 1 = m / 2 ^ v.level := by
    rw [hc, hp.2]
  have h4 : u.val < (m / 2 ^ v.level) * 2 ^ v.level := by
    rw [← h3, Nat.mul_comm]
    exact h1
  omega

private theorem level_le_of_inPrefix_of_coversLeaf {h m : ℕ} {v₁ v₂ : Node h}
    {u : Fin (2 ^ h)} (hp₁ : v₁.inPrefix m) (hc₁ : v₁.CoversLeaf u)
    (hp₂ : v₂.inPrefix m) (hc₂ : v₂.CoversLeaf u) : v₂.level ≤ v₁.level := by
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ v₂.level = 2 ^ v₁.level * 2 ^ (v₂.level - v₁.level) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : 2 ^ (v₂.level - v₁.level) = 2 * 2 ^ (v₂.level - v₁.level - 1) := by
    conv_lhs => rw [show v₂.level - v₁.level = (v₂.level - v₁.level - 1) + 1 by omega, pow_succ']
  have hstep : (u.val / 2 ^ v₁.level) / 2 = (m / 2 ^ v₁.level) / 2 := by
    have h1 := hp₁.1
    have h2 : u.val / 2 ^ v₁.level + 1 = m / 2 ^ v₁.level := by rw [hc₁, hp₁.2]
    omega
  have hu2 : u.val / 2 ^ v₂.level = m / 2 ^ v₂.level := by
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hpow2,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hstep]
  have hcontra : u.val / 2 ^ v₂.level + 1 = m / 2 ^ v₂.level := by rw [hc₂, hp₂.2]
  omega

/-- Every leaf `u < m` (`m ≤ 2 ^ h`) is covered by a unique dyadic node in `inPrefix m`. -/
theorem Node.existsUnique_inPrefix_coversLeaf {h m : ℕ} (hm : m ≤ 2 ^ h) {u : Fin (2 ^ h)}
    (hu : u.val < m) : ∃! v : Node h, v.inPrefix m ∧ v.CoversLeaf u := by
  let S : Finset (Fin (h + 1)) := Finset.univ.filter fun l => u.val / 2 ^ l.val < m / 2 ^ l.val
  have h0 : (⟨0, Nat.zero_lt_succ h⟩ : Fin (h + 1)) ∈ S := by
    simp [S, hu]
  let l := S.max' ⟨_, h0⟩
  have hl_mem : l ∈ S := Finset.max'_mem S ⟨_, h0⟩
  have hl_lt : u.val / 2 ^ l.val < m / 2 ^ l.val := (Finset.mem_filter.mp hl_mem).2
  have hbit : (m / 2 ^ l.val) % 2 = 1 ∧ u.val / 2 ^ l.val + 1 = m / 2 ^ l.val := by
    by_cases htop : l.val = h
    · have hu_lt : u.val < 2 ^ l.val := by
        rw [htop]
        exact u.isLt
      have hu0 : u.val / 2 ^ l.val = 0 := Nat.div_eq_of_lt hu_lt
      have hm1 : m / 2 ^ l.val ≤ 1 := by
        rw [htop]
        exact (Nat.div_le_div_right hm).trans_eq (Nat.div_self (Nat.two_pow_pos _))
      omega
    · let l' : Fin (h + 1) := ⟨l.val + 1, by omega⟩
      have hl'_not : l' ∉ S := fun hmem => by
        have hle := Finset.le_max' S l' hmem
        have : l'.val ≤ l.val := hle
        simp only [l'] at this
        omega
      have hge : m / 2 ^ (l.val + 1) ≤ u.val / 2 ^ (l.val + 1) := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, l'] at hl'_not
        exact hl'_not
      have hle : u.val / 2 ^ (l.val + 1) ≤ m / 2 ^ (l.val + 1) := Nat.div_le_div_right hu.le
      have heq : (u.val / 2 ^ l.val) / 2 = (m / 2 ^ l.val) / 2 := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ]
        exact le_antisymm hle hge
      omega
  have hanc_p : (Node.ancestor u l).inPrefix m := hbit
  have hanc_c : (Node.ancestor u l).CoversLeaf u := rfl
  refine ⟨Node.ancestor u l, ⟨hanc_p, hanc_c⟩, fun v ⟨hvp, hvc⟩ => ?_⟩
  have hle1 := level_le_of_inPrefix_of_coversLeaf hanc_p hanc_c hvp hvc
  have hle2 := level_le_of_inPrefix_of_coversLeaf hvp hvc hanc_p hanc_c
  exact Node.eq_of_inPrefix_of_level_eq hvp hanc_p (le_antisymm hle1 hle2)

end PrefixCover

end Cslib.CompleteBinaryTree

end
