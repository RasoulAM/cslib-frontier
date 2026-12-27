/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Arena
public import CslibFrontier.Computability.WordRAM.Realization.While

import CslibFrontier.Computability.WordRAM.Realization.LoopFrame

/-!
# Internal Verification Core for AVL Euler-Tour Trees

Shared internal verification infrastructure for the `Memory.Prog` AVL Euler-tour operations:
zipper decomposition (`Side`, `ZipperFrame`, `plug`, `mkPair`), internal Hoare-triple combinator
(`ProgSpec`), `LevelMem` field-update lemmas, rotation parent invariants (`ParentLink`,
`ParPreserved`), and zipper ascent invariants (`JoinAscFrame`, `JoinAscInv`).

## Main definitions

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.Side`, `ZipperFrame`, `plug`, `mkPair`,
  `zipperNodes`, `ctxParent`: directional child helpers and binary tree zippers.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.ProgSpec`: internal Hoare-triple structure
  bridging compositional `Memory.Prog` proofs to `Memory.Triple`.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.ParentLink`, `ParPreserved`: parent-child
  pointer and metadata preservation invariants across local rotations and rebalances.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.JoinAscFrame`, `JoinAscInv`: zipper-indexed
  ascent invariant shared by `joinP` and `splitAtP`.

## Implementation notes

This module is imported privately by `Queries`, `Rebalance`, `Join`, and `Split`, and is not
re-exported by the public `EulerTourAVL` facade. `ProgSpec`, `ParentLink`, `ParPreserved`, and
`JoinAscFrame` are formulated as `Prop`-valued structures with named fields so downstream proofs
avoid positional conjunction chains and duplicated `.left`/`.right` case splits.
-/

public section

namespace Cslib.DataStructure.DynamicGraph.HolmConnectivity

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open scoped Cslib.WordRAM

/-! ## Tree Combinatorics and Bound Helpers -/

/-- A non-empty `NodeTree` has duplicate-free inorder traversal iff its root is absent from both
subtrees and the subtrees are duplicate-free and disjoint. -/
theorem NodeTree.nodup_node_iff {id : ℕ} {l r : NodeTree} :
    (NodeTree.node id l r).inorder.Nodup ↔
      id ∉ l.inorder ∧ id ∉ r.inorder ∧ l.inorder.Nodup ∧ r.inorder.Nodup ∧
        ∀ a ∈ l.inorder, a ∉ r.inorder := by
  rw [NodeTree.inorder, List.nodup_append, List.nodup_append]
  refine ⟨fun ⟨⟨hl, _, h1⟩, hr, h2⟩ =>
    ⟨fun h => h1 id h id (List.mem_singleton_self id) rfl,
      fun h => h2 id (List.mem_append_right _ (List.mem_singleton_self id)) id h rfl, hl, hr,
      fun a ha har => h2 a (List.mem_append_left _ ha) a har rfl⟩,
    fun ⟨hnl, hnr, hl, hr, hlr⟩ => ⟨⟨hl, List.nodup_singleton id,
      fun _ ha _ hb h => hnl ((List.mem_singleton.mp hb).symm ▸ h ▸ ha)⟩, hr,
      fun a ha _ hb h => (List.mem_append.mp ha).elim (fun hal => hlr a hal (h ▸ hb))
        fun har => hnr ((List.mem_singleton.mp har).symm ▸ h ▸ hb)⟩⟩

/-- Aggregate mask of a `NodeTree` is bounded by `3` whenever every per-node mask is. -/
theorem NodeTree.aggMask_le_three {own : ℕ → ℕ} (hown : ∀ i, own i ≤ 3) (t : NodeTree) :
    t.aggMask own ≤ 3 := by
  induction t with
  | nil => simp [NodeTree.aggMask]
  | node x l r ihl ihr =>
    have h1 := Nat.or_lt_two_pow (n := 2) (Nat.lt_succ_of_le ihl) (Nat.lt_succ_of_le (hown x))
    simpa only [NodeTree.aggMask] using
      Nat.le_of_lt_succ (Nat.or_lt_two_pow h1 (Nat.lt_succ_of_le ihr))

/-- Every matching tree admits a duplicate-free height path of length `t.ht` inside `[1, 3 * n]`. -/
private theorem NodeTree.Matches.exists_height_path {n : ℕ} {M : LevelMem n} :
    ∀ {par : ℕ} (u : NodeTree), u.Matches n M par →
      ∃ p : List ℕ, p.length = u.ht ∧ p.Nodup ∧
        ∀ x ∈ p, x ∈ Finset.Icc 1 (3 * n) ∧ M.height x ≤ u.ht
  | _, .nil, _ => ⟨[], rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | _, .node x l r, hm => by
    obtain ⟨p, hlen, hnd, hp⟩ : ∃ p : List ℕ, p.length = max l.ht r.ht ∧ p.Nodup ∧
        ∀ y ∈ p, y ∈ Finset.Icc 1 (3 * n) ∧ M.height y ≤ max l.ht r.ht := by
      rcases le_total r.ht l.ht with hlr | hrl
      · simpa only [Nat.max_eq_left hlr] using exists_height_path l hm.left_matches
      · simpa only [Nat.max_eq_right hrl] using exists_height_path r hm.right_matches
    refine ⟨x :: p, by simp [NodeTree.ht, hlen], List.nodup_cons.mpr ⟨fun hx => ?_, hnd⟩,
      List.forall_mem_cons.mpr ⟨⟨Finset.mem_Icc.mpr ⟨hm.pos, hm.le_bound⟩, hm.height_eq.le⟩,
        fun y hy => ⟨(hp y hy).1, (hp y hy).2.trans (Nat.le_succ _)⟩⟩⟩
    have := (hp x hx).2
    have hH := hm.height_eq
    simp only [NodeTree.ht] at hH
    omega

/-- Every matching `NodeTree` has height at most `3 * n`. -/
theorem NodeTree.Matches.ht_le {n par : ℕ} {M : LevelMem n} {t : NodeTree}
    (hm : t.Matches n M par) : t.ht ≤ 3 * n := by
  obtain ⟨p, hlen, hnd, hp⟩ := hm.exists_height_path
  simpa [← hlen, List.toFinset_card_of_nodup hnd] using
    Finset.card_le_card (s := p.toFinset) (t := Finset.Icc 1 (3 * n))
      fun x hx => (hp x (List.mem_toFinset.mp hx)).1

/-- A non-zero root ID belongs to the tree's inorder traversal. -/
theorem root_mem_inorder_of_ne_zero {t : NodeTree} (h : t.root ≠ 0) :
    t.root ∈ t.inorder := by
  cases t with
  | nil => exact absurd rfl h
  | node => simp [NodeTree.root, NodeTree.inorder]

/-! ## Directional Helpers and Binary Tree Zippers -/

/-- Child side along a binary tree spine. -/
inductive Side where
  | left
  | right
  deriving DecidableEq

/-- One frame of a binary tree zipper along a root-to-focus path. -/
structure ZipperFrame where
  /-- Whether the focused subtree is the left or right child of `node`. -/
  side : Side
  /-- Parent node ID at this step. -/
  node : ℕ
  /-- Sibling subtree attached to the other side of `node`. -/
  sibling : NodeTree

/-- Field offset (`0` for left child, `1` for right child) of a `Side`. -/
@[expose] def Side.field : Side → ℕ
  | .left => 0
  | .right => 1

/-- Opposite child side. -/
@[expose] def Side.flip : Side → Side
  | .left => .right
  | .right => .left

/-- Selects between a right-side value and a left-side value. -/
@[expose] def Side.pick {α : Type} : Side → α → α → α
  | .right, onRight, _ => onRight
  | .left, _, onLeft => onLeft

/-- `Side.field` is always strictly less than `2`. -/
theorem Side.field_lt_two (dir : Side) : dir.field < 2 := by
  cases dir <;> decide

/-- A side and its opposite have distinct field indices. -/
theorem Side.flip_field_ne (dir : Side) : dir.flip.field ≠ dir.field := by
  cases dir <;> decide

/-- Constructs `NodeTree.node x a b` oriented according to `dir` (`a` on side `dir`, `b` on
`dir.flip`). -/
@[expose] def mkPair (dir : Side) (x : ℕ) (a b : NodeTree) : NodeTree :=
  match dir with
  | .left => .node x a b
  | .right => .node x b a

/-- Reconstructs the full `NodeTree` by plugging a focused subtree into a zipper context. -/
@[expose] def plug : List ZipperFrame → NodeTree → NodeTree
  | [], t => t
  | ⟨.left, x, r⟩ :: ctx, t => plug ctx (.node x t r)
  | ⟨.right, x, l⟩ :: ctx, t => plug ctx (.node x l t)

/-- Parent node ID at the bottom of a zipper (`0` if empty). -/
@[expose] def ctxParent : List ZipperFrame → ℕ
  | [] => 0
  | f :: _ => f.node

/-- All node IDs belonging to the zipper frames `ctx` (spine nodes and sibling subtrees). -/
@[expose] def zipperNodes : List ZipperFrame → List ℕ
  | [] => []
  | f :: ctx => f.node :: f.sibling.inorder ++ zipperNodes ctx

section MkPairLemmas

/-- Root of `mkPair dir x a b` is always `x`. -/
theorem mkPair_root (dir : Side) (x : ℕ) (a b : NodeTree) :
    (mkPair dir x a b).root = x := by
  cases dir <;> rfl

/-- Height of `mkPair dir x a b` is `max a.ht b.ht + 1`. -/
theorem mkPair_ht (dir : Side) (x : ℕ) (a b : NodeTree) :
    (mkPair dir x a b).ht = max a.ht b.ht + 1 := by
  cases dir <;> simp [mkPair, NodeTree.ht, Nat.max_comm]

/-- Duplicate-freeness characterization of `mkPair dir x a b`. -/
theorem mkPair_nodup_iff (dir : Side) (x : ℕ) (a b : NodeTree) :
    (mkPair dir x a b).inorder.Nodup ↔
      x ∉ a.inorder ∧ x ∉ b.inorder ∧ a.inorder.Nodup ∧ b.inorder.Nodup ∧
        ∀ u ∈ a.inorder, u ∉ b.inorder := by
  cases dir with
  | left => exact NodeTree.nodup_node_iff
  | right =>
    rw [mkPair, NodeTree.nodup_node_iff]
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h4, h3, fun u ha hb => h5 u hb ha⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h4, h3, fun u hb ha => h5 u ha hb⟩⟩

/-- Inorder membership characterization of `mkPair dir x a b`. -/
theorem mkPair_mem_inorder_iff (dir : Side) (x i : ℕ) (a b : NodeTree) :
    i ∈ (mkPair dir x a b).inorder ↔ i ∈ a.inorder ∨ i = x ∨ i ∈ b.inorder := by
  cases dir <;> simp [mkPair, NodeTree.inorder, or_assoc, or_left_comm, or_comm]

end MkPairLemmas

section ZipperLemmas

private theorem plug_inorder : ∀ (ctx : List ZipperFrame) (t : NodeTree),
    ∃ pre suf : List ℕ, (plug ctx t).inorder = pre ++ t.inorder ++ suf
  | [], _ => ⟨[], [], by simp [plug]⟩
  | ⟨.left, x, sib⟩ :: ctx, t =>
    let ⟨pre, suf, h⟩ := plug_inorder ctx (.node x t sib)
    ⟨pre, [x] ++ sib.inorder ++ suf,
      by simpa only [plug, NodeTree.inorder, List.append_assoc] using h⟩
  | ⟨.right, x, sib⟩ :: ctx, t =>
    let ⟨pre, suf, h⟩ := plug_inorder ctx (.node x sib t)
    ⟨pre ++ sib.inorder ++ [x], suf,
      by simpa only [plug, NodeTree.inorder, List.append_assoc] using h⟩

/-- Plugging through a concatenated zipper composes the two plugs. -/
private theorem plug_append : ∀ (c₁ c₂ : List ZipperFrame) (t : NodeTree),
    plug (c₁ ++ c₂) t = plug c₂ (plug c₁ t)
  | [], _, _ => rfl
  | ⟨.left, _, _⟩ :: fs, c₂, _ => plug_append fs c₂ _
  | ⟨.right, _, _⟩ :: fs, c₂, _ => plug_append fs c₂ _

/-- Every node occurring in `t.inorder` admits a zipper decomposition focusing on that node. -/
theorem exists_zipper_of_mem_inorder {t : NodeTree} {x : ℕ} (hx : x ∈ t.inorder) :
    ∃ ctx l r, plug ctx (.node x l r) = t := by
  induction t with
  | nil => simp [NodeTree.inorder] at hx
  | node y l r ihl ihr =>
    rcases List.mem_append.mp hx with h | hr
    · rcases List.mem_append.mp h with hl | hx'
      · obtain ⟨ctx, lx, rx, h⟩ := ihl hl
        exact ⟨ctx ++ [⟨.left, y, r⟩], lx, rx,
          (plug_append ctx [⟨.left, y, r⟩] _).trans (congrArg (NodeTree.node y · r) h)⟩
      · exact ⟨[], l, r, List.mem_singleton.mp hx' ▸ rfl⟩
    · obtain ⟨ctx, lx, rx, h⟩ := ihr hr
      exact ⟨ctx ++ [⟨.right, y, l⟩], lx, rx,
        (plug_append ctx [⟨.right, y, l⟩] _).trans (congrArg (NodeTree.node y l) h)⟩

/-- Stepping `plug` over one zipper frame builds `mkPair` at that frame's side and parent node. -/
theorem plug_cons (f : ZipperFrame) (ctx : List ZipperFrame) (t : NodeTree) :
    plug (f :: ctx) t = plug ctx (mkPair f.side f.node t f.sibling) := by
  rcases f with ⟨_ | _, _, _⟩ <;> rfl

/-- Zipper depth plus focus height never exceeds the plugged tree height. -/
theorem length_add_ht_le_plug_ht (ctx : List ZipperFrame) (t : NodeTree) :
    ctx.length + t.ht ≤ (plug ctx t).ht := by
  induction ctx generalizing t with
  | nil => simp [plug]
  | cons f ctx ih =>
    have h := ih (mkPair f.side f.node t f.sibling)
    rw [plug_cons]
    rw [mkPair_ht] at h
    simp only [List.length_cons]
    omega

/-- Focus subtree height never exceeds the plugged tree height. -/
theorem ht_le_plug_ht (ctx : List ZipperFrame) (t : NodeTree) : t.ht ≤ (plug ctx t).ht :=
  (Nat.le_add_left t.ht ctx.length).trans (length_add_ht_le_plug_ht ctx t)

/-- Duplicate-freeness of `plug ctx sub` descends to `sub`. -/
theorem nodup_of_plug {ctx : List ZipperFrame} {sub : NodeTree}
    (hnd : (plug ctx sub).inorder.Nodup) : sub.inorder.Nodup := by
  obtain ⟨pre, suf, heq⟩ := plug_inorder ctx sub
  rw [heq] at hnd
  exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1

/-- Membership in `(plug ctx sub).inorder` splits into `sub.inorder` and `zipperNodes ctx`. -/
theorem mem_plug_inorder_iff (ctx : List ZipperFrame) (sub : NodeTree) (i : ℕ) :
    i ∈ (plug ctx sub).inorder ↔ i ∈ sub.inorder ∨ i ∈ zipperNodes ctx := by
  induction ctx generalizing sub with
  | nil => simp [plug, zipperNodes]
  | cons f ctx ih =>
    rcases f with ⟨_ | _, _, _⟩ <;>
      simp only [plug, zipperNodes, ih, NodeTree.inorder, List.mem_append, List.mem_cons] <;> tauto

/-- In a duplicate-free plugged tree, the focus subtree is disjoint from `zipperNodes ctx`. -/
theorem disjoint_sub_zipperNodes {ctx : List ZipperFrame} {sub : NodeTree}
    (hnd : (plug ctx sub).inorder.Nodup) :
    ∀ i ∈ sub.inorder, i ∉ zipperNodes ctx := by
  induction ctx generalizing sub with
  | nil => simp [zipperNodes]
  | cons f ctx ih =>
    rw [plug_cons] at hnd
    obtain ⟨hnid, _, _, _, hdisj⟩ := (mkPair_nodup_iff f.side f.node sub f.sibling).mp
      (nodup_of_plug hnd)
    intro i hi hiz
    rcases List.mem_append.mp hiz with hhead | hrest
    · exact (List.mem_cons.mp hhead).elim (fun h => hnid (h ▸ hi)) (hdisj i hi)
    · exact ih hnd i ((mkPair_mem_inorder_iff ..).mpr (Or.inl hi)) hrest

end ZipperLemmas

/-! ## `LevelMem` Field Accessors, Updates, and Memory Read Helpers -/

/-- Directional child accessor on `LevelMem`. -/
@[expose] def LevelMem.child {n : ℕ} (M : LevelMem n) : Side → ℕ → ℕ
  | .left => M.left
  | .right => M.right

section LevelMemUpdates

variable {n : ℕ}

/-- Updating a non-`dir` field leaves `child dir` unchanged. -/
theorem LevelMem.setF_child_ne_field {k i v j : ℕ} {dir : Side} {M : LevelMem n}
    (hk : k ≠ dir.field) : (M.setF k i v).child dir j = M.child dir j := by
  cases dir <;> exact ite_eq_right fun h => hk h.1

/-- Updating field `dir.field` at node `i` sets `child dir i`. -/
theorem LevelMem.setF_child_self {i v : ℕ} {dir : Side} {M : LevelMem n} :
    (M.setF dir.field i v).child dir i = v := by
  cases dir <;> exact ite_eq_left ⟨rfl, rfl⟩

/-- Updating a non-parent field leaves `parent` unchanged. -/
theorem LevelMem.setF_parent_ne_field {k i v j : ℕ} {M : LevelMem n} (hk : k ≠ 2) :
    (M.setF k i v).parent j = M.parent j :=
  ite_eq_right fun h => hk h.1

/-- Updating another node leaves `parent j` unchanged. -/
theorem LevelMem.setF_parent_ne_node {k i v j : ℕ} {M : LevelMem n} (hj : j ≠ i) :
    (M.setF k i v).parent j = M.parent j :=
  ite_eq_right fun h => hj h.2

/-- Updating field `2` at node `i` sets `parent i`. -/
theorem LevelMem.setF_parent_self {i v : ℕ} {M : LevelMem n} :
    (M.setF 2 i v).parent i = v :=
  ite_eq_left ⟨rfl, rfl⟩

/-- Lifting an invariance property `f (M.setF k i v) = f M` across a conditional update. -/
theorem LevelMem.apply_ite_setF {k i v : ℕ} {P : Prop} [Decidable P] {M : LevelMem n}
    (f : LevelMem n → ℕ) (h : f (M.setF k i v) = f M) :
    f (if P then M else M.setF k i v) = f M := by
  split_ifs
  · rfl
  · exact h

/-- Updating a structural field (`k < 6`) of a node outside `t.inorder` preserves `t.Matches`. -/
theorem LevelMem.matches_setF_of_notMem {k i v par : ℕ} {M : LevelMem n} {t : NodeTree}
    (hk : k < 6) (hi : i ∉ t.inorder) (hm : t.Matches n M par) :
    t.Matches n (M.setF k i v) par :=
  NodeTree.Matches.congr (fun y hy => by
    have hne : y ≠ i := fun h => hi (h ▸ hy)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [LevelMem.setF, hne, show k ≠ 6 by omega]) hm

/-- Updating the parent field of a non-empty tree's root updates its `Matches` parent parameter. -/
theorem LevelMem.matches_setF_parent_root {par par' : ℕ} {M : LevelMem n} {t : NodeTree}
    (ht : t ≠ .nil) (hnd : t.inorder.Nodup) (hm : t.Matches n M par) :
    t.Matches n (M.setF 2 t.root par') par' := by
  cases t with
  | nil => exact absurd rfl ht
  | node id l r =>
    obtain ⟨hnl, hnr, _, _, _⟩ := NodeTree.nodup_node_iff.mp hnd
    exact ⟨hm.pos, hm.le_bound,
      by simp [NodeTree.root, LevelMem.setF, hm.left_eq],
      by simp [NodeTree.root, LevelMem.setF, hm.right_eq],
      by simp [NodeTree.root, LevelMem.setF],
      by simp [NodeTree.root, LevelMem.setF, hm.height_eq],
      by simp [NodeTree.root, LevelMem.setF, hm.sz_eq],
      by simp [NodeTree.root, LevelMem.setF, hm.mask_eq],
      LevelMem.matches_setF_of_notMem (by decide) hnl hm.left_matches,
      LevelMem.matches_setF_of_notMem (by decide) hnr hm.right_matches⟩

/-- Directional characterization of `(mkPair dir x a b).Matches n M par`. -/
theorem mkPair_matches_iff {par x : ℕ} {M : LevelMem n} {dir : Side} {a b : NodeTree} :
    (mkPair dir x a b).Matches n M par ↔
      1 ≤ x ∧ x ≤ 3 * n ∧
      M.child dir x = a.root ∧ M.child dir.flip x = b.root ∧ M.parent x = par ∧
      M.height x = (mkPair dir x a b).ht ∧
      M.sz x = (mkPair dir x a b).vertCount n ∧
      M.mask x = (mkPair dir x a b).aggMask M.ownMask ∧
      a.Matches n M x ∧ b.Matches n M x := by
  cases dir
  · exact ⟨fun h => ⟨h.pos, h.le_bound, h.left_eq, h.right_eq, h.parent_eq, h.height_eq, h.sz_eq,
        h.mask_eq, h.left_matches, h.right_matches⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩
  · exact ⟨fun h => ⟨h.pos, h.le_bound, h.right_eq, h.left_eq, h.parent_eq, h.height_eq, h.sz_eq,
        h.mask_eq, h.right_matches, h.left_matches⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ⟨h1, h2, h4, h3, h5, h6, h7, h8, h10, h9⟩⟩

end LevelMemUpdates

section MemHelpers

variable {base n ℓ : ℕ}

/-- Combined `NilZero` and `ownMask ≤ 3` preservation across `OnlyModNodes`. -/
theorem OnlyModNodes.preserves_nilZero_ownMask {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (h0 : 0 ∉ S)
    (hmod : OnlyModNodes base n ℓ S m₁ m₂)
    (hnil : (LevelMem.ofMem n base ℓ m₁).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ m₁).ownMask i ≤ 3) :
    (LevelMem.ofMem n base ℓ m₂).NilZero ∧
      ∀ i, (LevelMem.ofMem n base ℓ m₂).ownMask i ≤ 3 :=
  ⟨hmod.preserves_nilZero hS h0 hnil, fun i => hmod.preserves_ownMask hS ▸ hown i⟩

/-- Single-node specialization of `OnlyModNodes.preserves_tree`. -/
theorem OnlyModNodes.preserves_tree_single {x : ℕ} {m₁ m₂ : ℕ → ℕ}
    {t : NodeTree} {par : ℕ} (hxN : x < nodeCount n) (hnot : x ∉ t.inorder)
    (hmod : OnlyModNodes base n ℓ [x] m₁ m₂) (hm : t.Matches n (LevelMem.ofMem n base ℓ m₁) par) :
    t.Matches n (LevelMem.ofMem n base ℓ m₂) par :=
  hmod.preserves_tree (List.forall_mem_singleton.mpr hxN)
    (fun _ hi h => hnot (List.mem_singleton.mp h ▸ hi)) hm

/-- Writing all three pointer fields (`0, 1, 2`) of node `x` modifies only `[x]`. -/
theorem onlyModNodes_write3 {x v0 v1 v2 : ℕ} {m : ℕ → ℕ} :
    OnlyModNodes base n ℓ [x] m
      (Function.update (Function.update (Function.update m
        (levelBase base n ℓ + x) v0)
        (levelBase base n ℓ + nodeCount n + x) v1)
        (levelBase base n ℓ + 2 * nodeCount n + x) v2) := by
  have h0 : OnlyModNodes base n ℓ [x] m (Function.update m (levelBase base n ℓ + x) v0) := by
    simpa only [Nat.zero_mul, Nat.add_zero] using
      OnlyModNodes.of_update (k := 0) (by decide) (List.mem_singleton_self x)
  have h1 : OnlyModNodes base n ℓ [x] (Function.update m (levelBase base n ℓ + x) v0)
      (Function.update (Function.update m (levelBase base n ℓ + x) v0)
        (levelBase base n ℓ + nodeCount n + x) v1) := by
    simpa only [Nat.one_mul] using
      OnlyModNodes.of_update (k := 1) (by decide) (List.mem_singleton_self x)
  exact ((h0.trans h1).trans
    (OnlyModNodes.of_update (by decide) (List.mem_singleton_self x))).mono (by simp)

/-- Every node field address `(k, i)` (`k < 7`, `i < nodeCount n`) lies strictly below `s.frontier`
when the level block fits below `s.frontier`. -/
theorem field_addr_lt_frontier {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (k : ℕ) (hk : k < 7) (i : ℕ) (hi : i < nodeCount n) :
    levelBase base n ℓ + k * nodeCount n + i < s.frontier := by
  have := field_addr_lt_levelStride hk hi
  omega

/-- Raw RAM read of `left i` from `LevelMem.ofMem`. -/
theorem mem_left_of_ofMem {i v : ℕ} {m : ℕ → ℕ}
    (hi : i < nodeCount n) (h : (LevelMem.ofMem n base ℓ m).left i = v) :
    m (levelBase base n ℓ + i) = v := by
  simpa only [LevelMem.ofMem, hi, ↓reduceIte] using h

/-- Raw RAM read of `right i` from `LevelMem.ofMem`. -/
theorem mem_right_of_ofMem {i v : ℕ} {m : ℕ → ℕ}
    (hi : i < nodeCount n) (h : (LevelMem.ofMem n base ℓ m).right i = v) :
    m (levelBase base n ℓ + nodeCount n + i) = v := by
  simpa only [LevelMem.ofMem, hi, ↓reduceIte] using h

/-- Raw RAM read of `parent i` from `LevelMem.ofMem`. -/
theorem mem_parent_of_ofMem {i v : ℕ} {m : ℕ → ℕ}
    (hi : i < nodeCount n) (h : (LevelMem.ofMem n base ℓ m).parent i = v) :
    m (levelBase base n ℓ + 2 * nodeCount n + i) = v := by
  simpa only [LevelMem.ofMem, hi, ↓reduceIte] using h

/-- Raw RAM read of `height t.root` from a matching tree. -/
theorem mem_height_of_matches {par : ℕ} {m : ℕ → ℕ} {t : NodeTree}
    (hnil : (LevelMem.ofMem n base ℓ m).NilZero)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ m) par) :
    m (levelBase base n ℓ + 3 * nodeCount n + t.root) = t.ht := by
  simpa only [LevelMem.ofMem, hm.root_lt_nodeCount, ↓reduceIte] using hm.root_height hnil

/-- Raw RAM read of `mask t.root` from a matching tree. -/
theorem mem_mask_of_matches {par : ℕ} {m : ℕ → ℕ} {t : NodeTree}
    (hnil : (LevelMem.ofMem n base ℓ m).NilZero)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ m) par) :
    m (levelBase base n ℓ + 5 * nodeCount n + t.root) =
      t.aggMask (LevelMem.ofMem n base ℓ m).ownMask := by
  simpa only [LevelMem.ofMem, hm.root_lt_nodeCount, ↓reduceIte] using hm.root_mask hnil

/-- Raw RAM read of `ownMask i` from `LevelMem.ofMem`. -/
theorem mem_ownMask_ofMem {i : ℕ} {m : ℕ → ℕ} (hi : i < nodeCount n) :
    m (levelBase base n ℓ + 6 * nodeCount n + i) = (LevelMem.ofMem n base ℓ m).ownMask i := by
  simp only [LevelMem.ofMem, hi, ↓reduceIte]

end MemHelpers

/-! ## Internal Hoare-Triple Combinator (`ProgSpec`) -/

/-- Internal Hoare triple for `Memory.Prog`, equivalent to `Memory.Triple` via
`Realization.triple_iff_realization`. -/
structure ProgSpec {α : Type} (w : ℕ) (p : Memory.Prog α) (s : Memory.State) (C : ℕ)
    (Post : α → Memory.State → Prop) : Prop where
  /-- All reads stay below frontier and all written values fit in `w`-bit words. -/
  valid : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p)
  /-- Memory operation cost is bounded by `C`. -/
  cost_le : memoryCost p s ≤ C
  /-- Final result and state satisfy `Post`. -/
  post : Post ((Memory.spec 0).clientResult s p) ((Memory.spec 0).clientState s p)

section ProgSpecAPI

/-- Unfolding `boundedWhile` inside `ProgSpec` when fuel is positive and the loop guard holds. -/
theorem ProgSpec.boundedWhile_pos {δ σ : Type} {w C : ℕ} {guard : δ → σ → Prop}
    [∀ d a, Decidable (guard d a)] {body : δ × σ → Memory.Prog σ}
    {d : δ} {fuel : ℕ} {st : σ} {s : Memory.State} {Post : σ → Memory.State → Prop}
    (hg : guard d st)
    (h : ProgSpec w (body (d, st) >>= boundedWhile guard body d fuel) s C Post) :
    ProgSpec w (boundedWhile guard body d (fuel + 1) st) s C Post := by
  simpa [boundedWhile, hg, ← PFunctor.FreeM.bind_eq_bind] using h

/-- Converts a `ProgSpec` into a public `Memory.Triple`. -/
theorem ProgSpec.to_triple {α : Type} {w C : ℕ} {p : Memory.Prog α} {s : Memory.State}
    {Post : α → Memory.State → Prop} (h : ProgSpec w p s C Post) :
    Memory.Triple w s p C Post :=
  Realization.triple_iff_realization.mpr ⟨h.valid, h.cost_le, h.post⟩

/-- Converts a public `Memory.Triple` into an internal `ProgSpec`. -/
theorem ProgSpec.of_triple {α : Type} {w C : ℕ} {p : Memory.Prog α} {s : Memory.State}
    {Post : α → Memory.State → Prop} (h : Memory.Triple w s p C Post) :
    ProgSpec w p s C Post :=
  let ⟨hv, hc, hp⟩ := Realization.triple_iff_realization.mp h
  ⟨hv, hc, hp⟩

/-- `ProgSpec` rule for `pure`. -/
theorem ProgSpec.pure {α : Type} {w : ℕ} {a : α} {s : Memory.State}
    {Post : α → Memory.State → Prop} (h : Post a s) : ProgSpec w (pure a) s 0 Post :=
  ⟨validHistory_pure w s a, by rw [memoryCost_pure], h⟩

/-- `ProgSpec` rule for a single `Memory.read`. -/
theorem ProgSpec.read {w a : ℕ} {s : Memory.State} {Post : ℕ → Memory.State → Prop}
    (ha : a < s.frontier) (h : Post (s.mem a) s) : ProgSpec w (Memory.read a) s 1 Post :=
  ⟨validHistory_read ha, by rw [memoryCost_read], h⟩

/-- `ProgSpec` rule for a single `Memory.write`. -/
theorem ProgSpec.write {w a v : ℕ} {s : Memory.State} {Post : Unit → Memory.State → Prop}
    (ha : a < s.frontier) (hv : Fits w v) (h : Post () ⟨Function.update s.mem a v, s.frontier⟩) :
    ProgSpec w (Memory.write a v) s 1 Post :=
  ⟨validHistory_write ha hv, by rw [memoryCost_write], h⟩

/-- Sequencing rule for `ProgSpec`. -/
theorem ProgSpec.bind {α β : Type} {w C₁ C₂ : ℕ} {p : Memory.Prog α}
    {q : α → Memory.Prog β} {s : Memory.State} {Q : α → Memory.State → Prop}
    {Post : β → Memory.State → Prop} (hp : ProgSpec w p s C₁ Q)
    (hq : ∀ a s₁, Q a s₁ → ProgSpec w (q a) s₁ C₂ Post) :
    ProgSpec w (p >>= q) s (C₁ + C₂) Post := by
  have hq' := hq _ _ hp.post
  refine ⟨validHistory_bind_step hp.valid hq'.valid, ?_, ?_⟩
  · rw [memoryCost_bind']
    exact Nat.add_le_add hp.cost_le hq'.cost_le
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind]
    exact hq'.post

/-- Combined `Memory.read` followed by continuation `q`. -/
theorem ProgSpec.read_bind {β : Type} {w a C : ℕ} {q : ℕ → Memory.Prog β}
    {s : Memory.State} {Post : β → Memory.State → Prop} (ha : a < s.frontier)
    (hq : ProgSpec w (q (s.mem a)) s C Post) : ProgSpec w (Memory.read a >>= q) s (1 + C) Post :=
  (ProgSpec.read (Post := fun r s' => r = s.mem a ∧ s' = s) ha ⟨rfl, rfl⟩).bind
    fun _ _ ⟨hr, hs⟩ => hr ▸ hs ▸ hq

/-- Combined `Memory.write` followed by continuation `q`. -/
theorem ProgSpec.write_bind {β : Type} {w a v C : ℕ} {q : Unit → Memory.Prog β}
    {s : Memory.State} {Post : β → Memory.State → Prop} (ha : a < s.frontier) (hv : Fits w v)
    (hq : ProgSpec w (q ()) ⟨Function.update s.mem a v, s.frontier⟩ C Post) :
    ProgSpec w (Memory.write a v >>= q) s (1 + C) Post :=
  (ProgSpec.write (Post := fun r s' => r = () ∧ s' = ⟨Function.update s.mem a v, s.frontier⟩)
    ha hv ⟨rfl, rfl⟩).bind fun _ _ ⟨hr, hs⟩ => hr ▸ hs ▸ hq

/-- Dependent-cost sequencing rule for `ProgSpec`. -/
theorem ProgSpec.bind_dep {α β : Type} {w C₁ C : ℕ} {p : Memory.Prog α}
    {q : α → Memory.Prog β} {s : Memory.State} {Q : α → Memory.State → Prop}
    {Post : β → Memory.State → Prop} (hp : ProgSpec w p s C₁ Q)
    (hq : ∀ a s₁, Q a s₁ → ∃ C₂, C₁ + C₂ ≤ C ∧ ProgSpec w (q a) s₁ C₂ Post) :
    ProgSpec w (p >>= q) s C Post := by
  obtain ⟨C₂, hle, hq'⟩ := hq _ _ hp.post
  refine ⟨validHistory_bind_step hp.valid hq'.valid, ?_, ?_⟩
  · rw [memoryCost_bind']
    exact (Nat.add_le_add hp.cost_le hq'.cost_le).trans hle
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind]
    exact hq'.post

/-- Cost and postcondition weakening rule for `ProgSpec`. -/
theorem ProgSpec.weaken {α : Type} {w C₁ C₂ : ℕ} {p : Memory.Prog α} {s : Memory.State}
    {P Q : α → Memory.State → Prop} (hC : C₁ ≤ C₂) (hPQ : ∀ a s', P a s' → Q a s')
    (h : ProgSpec w p s C₁ P) : ProgSpec w p s C₂ Q :=
  ⟨h.valid, h.cost_le.trans hC, hPQ _ _ h.post⟩

/-- Reads both `left x` and `right x` before invoking continuation `q`. -/
theorem ProgSpec.read_children_bind {β : Type} {w base n ℓ x l r C : ℕ}
    {q : ℕ → ℕ → Memory.Prog β} {s : Memory.State} {Post : β → Memory.State → Prop}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hxN : x < nodeCount n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left x = l)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right x = r)
    (hq : ProgSpec w (q l r) s C Post) :
    ProgSpec w (Memory.read (levelBase base n ℓ + x) >>= fun lv =>
      Memory.read (levelBase base n ℓ + nodeCount n + x) >>= fun rv => q lv rv) s
      (1 + (1 + C)) Post := by
  refine ProgSpec.read_bind
    (by simpa only [Nat.zero_mul, Nat.add_zero] using
      field_addr_lt_frontier hfr 0 (by decide) x hxN) ?_
  rw [mem_left_of_ofMem hxN hL]
  refine ProgSpec.read_bind
    (by simpa only [Nat.one_mul] using field_addr_lt_frontier hfr 1 (by decide) x hxN) ?_
  rw [mem_right_of_ofMem hxN hR]
  exact hq

/-- Conditionally writes `parent[t.root] := v` when `t` is non-empty (`memoryCost ≤ 1`). -/
theorem setRootParent_spec {w base n ℓ v par : ℕ} {t : NodeTree} {S : List ℕ}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hfit : Fits w v) (hnd : t.inorder.Nodup)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ s.mem) par)
    (hS : t.root ≠ 0 → t.root ∈ S) :
    ProgSpec w (if 0 < t.root then Memory.write (levelBase base n ℓ + 2 * nodeCount n + t.root) v
      else pure ()) s 1 fun _ s' =>
      s'.frontier = s.frontier ∧ OnlyModNodes base n ℓ S s.mem s'.mem ∧
      LevelMem.ofMem n base ℓ s'.mem =
        (if t.root = 0 then LevelMem.ofMem n base ℓ s.mem
         else (LevelMem.ofMem n base ℓ s.mem).setF 2 t.root v) ∧
      t.Matches n (LevelMem.ofMem n base ℓ s'.mem) v := by
  cases t with
  | nil =>
    exact (ProgSpec.pure ⟨rfl, OnlyModNodes.refl s.mem, rfl, trivial⟩).weaken
      (Nat.zero_le 1) fun _ _ h => h
  | node id l r =>
    have hidN : id < nodeCount n := Nat.lt_succ_of_le hm.le_bound
    have hne : id ≠ 0 := Nat.ne_of_gt hm.pos
    simp only [NodeTree.root, show 0 < id from hm.pos, hne, ↓reduceIte]
    refine ProgSpec.write (field_addr_lt_frontier hfr 2 (by decide) id hidN) hfit
      ⟨rfl, OnlyModNodes.of_update (by decide) (hS hne),
        LevelMem.ofMem_update_field (by decide) hidN, ?_⟩
    rw [LevelMem.ofMem_update_field (by decide) hidN]
    exact LevelMem.matches_setF_parent_root (by simp) hnd hm

/-- Setting the root parent pointer of `t` preserves `Matches` for any disjoint tree `u`. -/
theorem setRootParent_preserves_disj {n v par : ℕ} {M₁ M₂ : LevelMem n}
    {t u : NodeTree}
    (hM : M₂ = if t.root = 0 then M₁ else M₁.setF 2 t.root v)
    (hdisj : ∀ i ∈ t.inorder, i ∉ u.inorder)
    (hm : u.Matches n M₁ par) : u.Matches n M₂ par := by
  rw [hM]
  split_ifs with h0
  · exact hm
  · exact LevelMem.matches_setF_of_notMem (by decide)
      (hdisj t.root (root_mem_inorder_of_ne_zero h0)) hm

end ProgSpecAPI

/-! ## Parent-Link and Zipper Ascent Invariants -/

/-- Parent-child link invariant for local rotations and rebalances at level `ℓ`. -/
structure ParentLink (n : ℕ) (M : LevelMem n) (par : ℕ) (t : NodeTree) (isLeft : Bool) : Prop where
  /-- Non-zero parent ID is positive. -/
  pos : par ≠ 0 → 1 ≤ par
  /-- Non-zero parent ID lies within `[1, 3 * n]`. -/
  le_bound : par ≠ 0 → par ≤ 3 * n
  /-- Non-zero parent does not occur inside `t`. -/
  not_mem : par ≠ 0 → par ∉ t.inorder
  /-- Non-zero parent points to `t.root` on the indicated child side. -/
  child_eq : par ≠ 0 → if isLeft then M.left par = t.root else M.right par = t.root
  /-- When `t` is a right child, the parent's left child ID is absent from `t.inorder`. -/
  left_not_mem : par ≠ 0 → isLeft = false → M.left par ∉ t.inorder

/-- Parent metadata and opposite child pointer preserved across a local rotation or rebalance. -/
structure ParPreserved {n : ℕ} (M₀ M₁ : LevelMem n) (par : ℕ) (isLeft : Bool) : Prop where
  /-- Parent's own parent pointer is preserved. -/
  parent_eq : par ≠ 0 → M₁.parent par = M₀.parent par
  /-- Parent's cached height is preserved. -/
  height_eq : par ≠ 0 → M₁.height par = M₀.height par
  /-- Parent's cached vertex count is preserved. -/
  sz_eq : par ≠ 0 → M₁.sz par = M₀.sz par
  /-- Parent's cached aggregate mask is preserved. -/
  mask_eq : par ≠ 0 → M₁.mask par = M₀.mask par
  /-- Parent's opposite child pointer is preserved. -/
  otherChild_eq : par ≠ 0 →
    if isLeft then M₁.right par = M₀.right par else M₁.left par = M₀.left par

/-- Single zipper frame invariant for `JoinAscInv` at parent `id` with child root `childRoot`,
original replaced height `origHt`, and remaining ascent invariant `rest`. -/
structure JoinAscFrame (n : ℕ) (M : LevelMem n) (side : Side) (id : ℕ) (sib : NodeTree)
    (ctx : List ZipperFrame) (childRoot origHt : ℕ) (rest : Prop) : Prop where
  /-- Frame node ID is positive. -/
  pos : 1 ≤ id
  /-- Frame node ID lies within `[1, 3 * n]`. -/
  le_bound : id ≤ 3 * n
  /-- Sibling subtree is AVL-balanced. -/
  sib_balanced : sib.Balanced
  /-- Original subtree height is at most `sib.ht + 1`. -/
  orig_le_sib_succ : origHt ≤ sib.ht + 1
  /-- Sibling height is at most `origHt + 1`. -/
  sib_le_orig_succ : sib.ht ≤ origHt + 1
  /-- Child pointer on `side` points to `childRoot`. -/
  child_eq : M.child side id = childRoot
  /-- Opposite child pointer points to `sib.root`. -/
  sib_eq : M.child side.flip id = sib.root
  /-- Parent pointer points to `ctxParent ctx`. -/
  parent_eq : M.parent id = ctxParent ctx
  /-- Sibling subtree matches `M` with parent `id`. -/
  sib_matches : sib.Matches n M id
  /-- Remaining parent frames satisfy `JoinAscInv`. -/
  tail : rest

/-- Zipper invariant for `joinAscStepP` and `splitAtStepP`, indexed by child root ID `childRoot`
and original height `origHt` of the subtree replaced at the bottom of the zipper. -/
@[expose] def JoinAscInv (n : ℕ) (M : LevelMem n) : List ZipperFrame → ℕ → ℕ → Prop
  | [], _, _ => True
  | ⟨side, id, sib⟩ :: ctx, childRoot, origHt =>
    JoinAscFrame n M side id sib ctx childRoot origHt
      (JoinAscInv n M ctx id (max origHt sib.ht + 1))

/-- Framing preservation of `JoinAscInv` under `OnlyModNodes` disjoint from `zipperNodes ctx`. -/
theorem joinAscInv_pres {base n ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂) :
    ∀ {ctx : List ZipperFrame} {r oh : ℕ},
      (∀ i ∈ zipperNodes ctx, i ∉ S) →
      JoinAscInv n (LevelMem.ofMem n base ℓ m₁) ctx r oh →
      JoinAscInv n (LevelMem.ofMem n base ℓ m₂) ctx r oh
  | [], _, _, _, _ => trivial
  | ⟨side, id, sib⟩ :: ctx, _, _, hdisj, hinv => by
    have heq := hmod.ofMem_eq_of_notMem hS (hdisj id (by simp [zipperNodes]))
    refine ⟨hinv.pos, hinv.le_bound, hinv.sib_balanced, hinv.orig_le_sib_succ,
      hinv.sib_le_orig_succ, ?_, ?_, heq.parent_eq.trans hinv.parent_eq,
      hmod.preserves_tree hS (fun i hi => hdisj i (by simp [zipperNodes, hi])) hinv.sib_matches,
      joinAscInv_pres hS hmod (fun i hi => hdisj i (by simp [zipperNodes, hi])) hinv.tail⟩
    · cases side
      exacts [heq.left_eq.trans hinv.child_eq, heq.right_eq.trans hinv.child_eq]
    · cases side
      exacts [heq.right_eq.trans hinv.sib_eq, heq.left_eq.trans hinv.sib_eq]

end Cslib.DataStructure.DynamicGraph.HolmConnectivity
