/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.MergeTree

/-!
# Addressing a forest of sparse merge trees

A layout packs several segments of length at most `2 ^ R` into `D` slots. Slots of
one segment need not be contiguous. The key carries the physical slot as a remainder.
In the proof, each segment is completed on the right by distinct smaller keys.
In memory each level has just one row per physical slot.
-/

public section

namespace Cslib.Algorithms.Cole.Segmented

/-- The segment name and the block number at a given height. -/
structure Node where
  /-- Name of the segment. -/
  group : ℕ
  /-- Index among blocks of the same height. -/
  block : ℕ
  deriving DecidableEq

/-- A packing of contiguous logical segments into arbitrary slots. -/
structure Layout (D R : ℕ) where
  /-- Name shared by all slots in a segment. -/
  group : ℕ → ℕ
  /-- Zero-based position in the segment. -/
  pos : ℕ → ℕ
  /-- Physical slot at a position, or the sentinel `D`. -/
  atPos : ℕ → ℕ → ℕ
  /-- Positive sortable key of each slot. -/
  key : ℕ → ℕ
  /-- The height covers every segment. -/
  bound : ∀ i < D, pos i < 2 ^ R
  /-- All real keys exceed all dummy keys. -/
  lower : ∀ i < D, 2 ^ R ≤ key i
  /-- A key can be used as a physical address. -/
  decode : ∀ i < D, key i % D = i
  /-- Each slot has its own position. -/
  locate : ∀ i < D, atPos (group i) (pos i) = i
  /-- No aliases. -/
  inverse : ∀ g j, atPos g j < D → group (atPos g j) = g ∧ pos (atPos g j) = j
  /-- After a missing position every further position is absent. -/
  absent : ∀ g j, D ≤ atPos g j → ∀ k ≥ j, atPos g k = D

variable {D R h i x s : ℕ} {n : Node}

namespace Node

/-- First position of the block. -/
@[expose] def start (n : Node) (h : ℕ) : ℕ := n.block * 2 ^ h

/-- Upper endpoint in the complete tree. -/
@[expose] def Fits (n : Node) (R h : ℕ) : Prop := n.start h + 2 ^ h ≤ 2 ^ R

theorem Fits.height (hn : n.Fits R h) : h ≤ R :=
  (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp ((Nat.le_add_left _ _).trans hn)

/-- Left (`false`) or right (`true`) child. -/
@[expose] def child (n : Node) (b : Bool) : Node :=
  ⟨n.group, n.block * 2 + b.toNat⟩

theorem start_left (n : Node) (h : ℕ) :
    (n.child false).start h = n.start (h + 1) := by
  simp [child, start, pow_succ', Nat.mul_assoc]

theorem start_right (n : Node) (h : ℕ) :
    (n.child true).start h = n.start (h + 1) + 2 ^ h := by
  simp [child, start, pow_succ', Nat.add_mul, Nat.mul_assoc]

theorem Fits.child (hn : n.Fits R (h + 1)) (b : Bool) : (n.child b).Fits R h := by
  unfold Fits at *
  rw [pow_succ] at hn
  cases b
  · rw [start_left]
    omega
  · rw [start_right]
    omega

end Node

namespace Layout

variable (A : Layout D R)

/-- The block containing slot `i`. -/
@[expose] def node (h i : ℕ) : Node := ⟨A.group i, A.pos i / 2 ^ h⟩

/-- Is this a right child? -/
@[expose] def side (h i : ℕ) : Bool := decide (A.pos i / 2 ^ h % 2 = 1)

/-- First slot in a block or the absent sentinel. -/
@[expose] def first (h : ℕ) (n : Node) : ℕ := A.atPos n.group (n.start h)

/-- A physical representative for the block of `i` at height `h`. -/
@[expose] def anchor (h i : ℕ) : ℕ := A.first h (A.node h i)

theorem node_eq (i h : ℕ) :
    (A.node (h + 1) i).child (A.side h i) = A.node h i := by
  simp only [node, Node.child, side, pow_succ, ← Nat.div_div_eq_div_mul]
  congr 1
  by_cases e : A.pos i / 2 ^ h % 2 = 1 <;> simp [e] <;> omega

theorem node_fits (hi : i < D) (hh : h ≤ R) : (A.node h i).Fits R h := by
  have dvd : 2 ^ h ∣ 2 ^ R := pow_dvd_pow 2 hh
  have lt : A.pos i / 2 ^ h < 2 ^ R / 2 ^ h :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' dvd]; exact A.bound i hi)
  have hm := Nat.mul_le_mul_right (2 ^ h) lt
  rwa [Nat.succ_mul, Nat.div_mul_cancel dvd] at hm

theorem start_le (h i : ℕ) : (A.node h i).start h ≤ A.pos i := Nat.div_mul_le_self _ _

theorem before_end (h i : ℕ) : A.pos i < (A.node h i).start h + 2 ^ h :=
  Nat.lt_div_mul_add (Nat.pow_pos (by decide) : 0 < 2 ^ h)

theorem anchor_lt (hi : i < D) (h : ℕ) : A.anchor h i < D := by
  by_contra! bad
  have he := A.absent _ _ bad _ (A.start_le h i)
  change A.atPos (A.group i) (A.pos i) = D at he
  rw [A.locate i hi] at he
  exact hi.ne he

private theorem node_of_atPos (h : ℕ) {j : ℕ} (lo : n.start h ≤ j) (hi : j < n.start h + 2 ^ h)
    (live : A.atPos n.group j < D) : A.node h (A.atPos n.group j) = n := by
  obtain ⟨hg, hp⟩ := A.inverse _ _ live
  rw [node, hg, hp, Nat.div_eq_of_lt_le lo (by rw [Nat.succ_mul]; exact hi)]

theorem node_first (live : A.first h n < D) : A.node h (A.first h n) = n :=
  A.node_of_atPos h le_rfl (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide) : 0 < 2 ^ h)) live

theorem node_anchor (hi : i < D) (h : ℕ) : A.node h (A.anchor h i) = A.node h i :=
  A.node_first (A.anchor_lt hi h)

theorem anchor_zero (hi : i < D) : A.anchor 0 i = i := by
  simpa [anchor, first, node, Node.start] using A.locate i hi

theorem anchor_self (live : A.first h n < D) :
    A.anchor h (A.first h n) = A.first h n := by rw [anchor, A.node_first live]

theorem anchor_step (h i : ℕ) :
    A.anchor h i = if A.side h i then A.first h ((A.node (h + 1) i).child true)
      else A.anchor (h + 1) i := by
  rw [anchor, ← A.node_eq i h]
  cases A.side h i
  · simp only [first, Node.start_left, anchor, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rfl

theorem parent_of_node {b : Bool} (eq : A.node h i = n.child b) :
    A.node (h + 1) i = n ∧ A.side h i = b := by
  rw [← A.node_eq] at eq
  generalize A.node (h + 1) i = p, A.side h i = c at *
  simp only [Node.child, Node.mk.injEq] at eq
  obtain ⟨hg, he⟩ := eq
  have hb : c = b := by cases c <;> cases b <;> simp_all <;> omega
  exact ⟨by cases p; cases n; simp_all; omega, hb⟩

/-- The full tree is only used for reasoning. Within its range `j < 2 ^ R`,
a missing position uses its own index as a dummy key below the common threshold. -/
@[expose] def padded (g j : ℕ) : ℕ :=
  if A.atPos g j < D then A.key (A.atPos g j) else j

/-- The subtree of a block. -/
@[expose] def tree (h : ℕ) (n : Node) : MergeTree ℕ h :=
  MergeTree.ofInterval (A.padded n.group) (n.start h) h

/-- Real keys in a block. -/
@[expose] def all (h : ℕ) (n : Node) : Finset ℕ := (A.tree h n).keys.filter (2 ^ R ≤ ·)

theorem tree_succ (n : Node) (h : ℕ) :
    A.tree (h + 1) n = .node (A.tree h (n.child false)) (A.tree h (n.child true)) := by
  simp only [tree, MergeTree.ofInterval, Node.start_left, Node.start_right]
  rfl

theorem tree_zero (hi : i < D) : A.tree 0 (A.node 0 i) = .leaf (A.key i) := by
  simp [tree, MergeTree.ofInterval, node, Node.start, padded, A.locate i hi, hi]

theorem distinct (hn : n.Fits R h) : (A.tree h n).Distinct := by
  apply MergeTree.distinct_ofInterval
  rintro i ⟨_, hi⟩ j ⟨_, hj⟩ eq
  have ix := hi.trans_le hn
  have jx := hj.trans_le hn
  unfold padded at eq
  split at eq <;> rename_i li
  · have il := A.lower _ li
    split at eq <;> rename_i lj
    · have loc := congrArg (· % D) eq
      rw [A.decode _ li, A.decode _ lj] at loc
      rw [← (A.inverse _ _ li).2, loc, (A.inverse _ _ lj).2]
    · omega
  · split at eq <;> rename_i lj
    · have jl := A.lower _ lj
      omega
    · exact eq

theorem key_mem (hi : i < D) (h : ℕ) :
    A.key i ∈ A.all h (A.node h i) := by
  refine Finset.mem_filter.2 ⟨(MergeTree.mem_keys_ofInterval _ _ _).2
    ⟨A.pos i, A.start_le _ _, A.before_end _ _, ?_⟩, A.lower _ hi⟩
  change A.padded (A.group i) _ = _
  rw [padded, A.locate _ hi, ite_eq_left hi]

theorem key_of_mem (hn : n.Fits R h) (hx : x ∈ A.all h n) :
    x % D < D ∧ A.key (x % D) = x ∧ A.node h (x % D) = n := by
  obtain ⟨hm, hl⟩ := Finset.mem_filter.1 hx
  obtain ⟨j, lo, hi, rfl⟩ := (MergeTree.mem_keys_ofInterval _ _ _).1 hm
  have live : A.atPos n.group j < D := by
    by_contra bad
    rw [padded, ite_eq_right bad] at hl
    exact hl.not_gt (hi.trans_le hn)
  rw [padded, ite_eq_left live, A.decode _ live]
  exact ⟨live, rfl, A.node_of_atPos _ lo hi live⟩

theorem first_lt_of_mem (hn : n.Fits R h)
    (hx : x ∈ A.all h n) : A.first h n < D := by
  obtain ⟨hi, _, eq⟩ := A.key_of_mem hn hx
  rw [← eq]
  exact A.anchor_lt hi h

/-- Each real key belongs to the root of exactly its segment. -/
theorem keys_root (hi : i < D) :
    x ∈ A.all R (A.node R i) ↔
      ∃ j < D, A.group j = A.group i ∧ A.key j = x := by
  constructor
  · intro hx
    obtain ⟨hj, he, eq⟩ := A.key_of_mem (A.node_fits hi le_rfl) hx
    exact ⟨_, hj, congrArg Node.group eq, he⟩
  · rintro ⟨j, hj, eq, rfl⟩
    have hnode : A.node R j = A.node R i := by
      rw [node, node, Nat.div_eq_of_lt (A.bound _ hj), Nat.div_eq_of_lt (A.bound _ hi), eq]
    rw [← hnode]
    exact A.key_mem hj R

end Layout

namespace Segments

variable {D i j : ℕ}

/-- Positive sortable key with a physical tie breaker. -/
@[expose] def encode (D R v i : ℕ) : ℕ := (2 ^ R + v) * D + i

theorem encode_mod (hi : i < D) (R v : ℕ) : encode D R v i % D = i :=
  Nat.mul_add_mod_of_lt hi

theorem encode_lt_bound (hi : i < D) {v B : ℕ} (hv : v < B) (R : ℕ) :
    encode D R v i < (2 ^ R + B) * D := by
  have below := Nat.mul_le_mul_right D (show (2 ^ R + v).succ ≤ 2 ^ R + B by omega)
  rw [Nat.succ_mul] at below
  unfold encode
  omega

theorem encode_lt (hi : i < D) (hj : j < D) (R v u : ℕ) :
    encode D R v i < encode D R u j ↔ v < u ∨ v = u ∧ i < j := by
  rcases lt_trichotomy v u with lt | rfl | gt
  · exact iff_of_true ((encode_lt_bound hi lt R).trans_le (Nat.le_add_right _ _)) (.inl lt)
  · simp [encode]
  · have h : encode D R u j < encode D R v i :=
      (encode_lt_bound hj gt R).trans_le (Nat.le_add_right _ _)
    omega

end Segments

end Cslib.Algorithms.Cole.Segmented
