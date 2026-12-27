/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Spec
public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.NodeTree
public import CslibFrontier.DataStructure.Memory.Triple

import CslibFrontier.Tactic.StrideOmega

/-!
# Flat Word-RAM Arena Layout, `LevelMem`, and Level-Scoped Framing

Memory layout arithmetic (`nodeCount`, `levelStride`, `levelBase`, `slotBase`, `edgeBase`),
level array projection (`LevelMem`), sentinel invariant (`LevelMem.NilZero`), tree-to-memory
faithfulness (`NodeTree.Matches` backed by `NodeTree.NodeMatches`), and level-scoped memory
framing (`OnlyModNodes`).

## Main definitions

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.nodeCount`, `levelStride`, `levelBase`,
  `slotBase`, `edgeBase`: flat arena address offsets inside `holmSpace n mCap`.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.LevelMem`, `LevelMem.ofMem`, `LevelMem.setF`,
  `LevelMem.NilZero`, `LevelMem.StructEqAt`, `LevelMem.FieldsEqAt`: structured level memory view
  and pointwise agreement predicates.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.NodeTree.NodeMatches`, `NodeTree.Matches`:
  faithfulness invariant coupling a pure `NodeTree` to a `LevelMem`.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.OnlyModNodes`: level-scoped framing predicate
  restricting writes to structural fields `k < 6` of a node list `S`.

## Main results

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.edgeBase_add_edges_le_space`,
  `level_end_le_slotBase`, `field_addr_lt_levelStride`, `ntHead_addr_lt_levelStride`: arena
  footprint bounds.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.LevelMem.ofMem_update_field`: single-cell
  writes correspond to `LevelMem.setF`.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.NodeTree.Matches.root_height`,
  `NodeTree.Matches.root_sz`, `NodeTree.Matches.root_lt_nodeCount`,
  `NodeTree.Matches.mem_bounds`, `NodeTree.Matches.congr`: core `Matches` accessors and framing.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.OnlyModNodes.preserves_tree`,
  `OnlyModNodes.preserves_nilZero`, `OnlyModNodes.preserves_ownMask`,
  `OnlyModNodes.preserves_ntHead`, `OnlyModNodes.preserves_outside_level`,
  `OnlyModNodes.to_modifies`: framing preservation laws.

## Implementation notes

`NodeTree.Matches` delegates the `.node` case to the `Prop`-valued structure
`NodeTree.NodeMatches`, providing named field projections (`pos`, `le_bound`, `left_eq`,
`parent_eq`, `height_eq`, `sz_eq`, `mask_eq`, `left_matches`, `right_matches`) instead of deep
conjunction projection chains. Similarly, `LevelMem.StructEqAt` and `LevelMem.FieldsEqAt` bundle
pointwise agreement of structural and flag fields across memory states.
-/

public section

namespace Cslib.DataStructure.DynamicGraph.HolmConnectivity

open Cslib.WordRAM
open Cslib.DataStructure

/-! ## Arena Layout Offsets -/

/-- Number of node slots per level (`3 * n + 1`, with `0` = NIL). -/
@[expose] def nodeCount (n : ℕ) : ℕ := 3 * n + 1

/-- Words per level (`7 * (3 * n + 1) + n = 22 * n + 7`). -/
@[expose] def levelStride (n : ℕ) : ℕ := 22 * n + 7

/-- Starting address of level `ℓ`'s array block. -/
@[expose] def levelBase (base n ℓ : ℕ) : ℕ := base + 16 + ℓ * levelStride n

/-- Starting address of the global `2 * n`-word tree-slot pool (`freeStack` and `slotToEid`). -/
@[expose] def slotBase (base n : ℕ) : ℕ := base + 16 + (Nat.log 2 n + 1) * levelStride n

/-- Starting address of the `10 * mCap`-word edge metadata table. -/
@[expose] def edgeBase (base n : ℕ) : ℕ := slotBase base n + 2 * n

/-- The entire arena layout (levels, slot pool, and edge table) fits within `holmSpace n mCap`. -/
theorem edgeBase_add_edges_le_space {n mCap base : ℕ} :
    edgeBase base n + 10 * mCap ≤ base + holmSpace n mCap := by
  unfold edgeBase slotBase levelStride holmSpace
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · rw [Nat.log_eq_zero_iff.mpr (Or.inl hlt)]
    omega
  · have h2 := Nat.mul_le_mul_left (Nat.log 2 n + 1) (show 22 * n + 7 ≤ 26 * n by omega)
    have h3 : 2 * n ≤ (Nat.log 2 n + 1) * (2 * n) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos (Nat.log 2 n))
    have h4 : (Nat.log 2 n + 1) * (26 * n) + (Nat.log 2 n + 1) * (2 * n) =
        28 * n * (Nat.log 2 n + 1) := by
      rw [← Nat.mul_add, show 26 * n + 2 * n = 28 * n by omega, Nat.mul_comm]
    omega

/-- Every level `ℓ ≤ Nat.log 2 n` fits strictly before `slotBase base n`. -/
theorem level_end_le_slotBase {n base ℓ : ℕ} (hℓ : ℓ ≤ Nat.log 2 n) :
    levelBase base n ℓ + levelStride n ≤ slotBase base n := by
  unfold levelBase slotBase
  stride_omega

/-- Every node field offset `k * nodeCount n + i` (`k < 7`, `i < nodeCount n`) fits in
`levelStride n`. -/
theorem field_addr_lt_levelStride {n k i : ℕ} (hk : k < 7) (hi : i < nodeCount n) :
    k * nodeCount n + i < levelStride n := by
  have h7 : k * nodeCount n + i < 7 * nodeCount n := by stride_omega
  dsimp only [nodeCount, levelStride] at h7 ⊢
  omega

/-- Every non-tree adjacency list head offset `7 * nodeCount n + v` (`v < n`) fits in
`levelStride n`. -/
theorem ntHead_addr_lt_levelStride {n v : ℕ} (hv : v < n) :
    7 * nodeCount n + v < levelStride n := by
  dsimp only [nodeCount, levelStride]
  omega

/-- Field-and-node coordinates `(k, i)` with `i < nodeCount n` determine a unique address within
level `ℓ`. -/
private theorem field_addr_inj {base n ℓ k₁ k₂ i₁ i₂ : ℕ}
    (hi₁ : i₁ < nodeCount n) (hi₂ : i₂ < nodeCount n)
    (heq : levelBase base n ℓ + k₁ * nodeCount n + i₁ =
           levelBase base n ℓ + k₂ * nodeCount n + i₂) :
    k₁ = k₂ ∧ i₁ = i₂ := by
  stride_omega

/-! ## Level Memory View and Tree Faithfulness -/

/-- Projection of level `ℓ`'s arrays from raw RAM memory `mem : ℕ → ℕ`. -/
structure LevelMem (n : ℕ) where
  /-- Left child pointer array (`0` for nil). -/
  left : ℕ → ℕ
  /-- Right child pointer array (`0` for nil). -/
  right : ℕ → ℕ
  /-- Parent pointer array (`0` for root). -/
  parent : ℕ → ℕ
  /-- Cached subtree height array. -/
  height : ℕ → ℕ
  /-- Cached subtree vertex-representative count array. -/
  sz : ℕ → ℕ
  /-- Cached bitwise-OR subtree flag mask array. -/
  mask : ℕ → ℕ
  /-- Per-node flag bits (`bit 0` = level-`ℓ` tree edge, `bit 1` = incident non-tree edge). -/
  ownMask : ℕ → ℕ
  /-- Head pointer of each vertex's doubly-linked level-`ℓ` non-tree half-edge list. -/
  ntHead : ℕ → ℕ

/-- Projects raw Word-RAM memory `mem` onto the level-`ℓ` `LevelMem` arrays. -/
@[expose] def LevelMem.ofMem (n base ℓ : ℕ) (mem : ℕ → ℕ) : LevelMem n where
  left i := if i < nodeCount n then mem (levelBase base n ℓ + i) else 0
  right i := if i < nodeCount n then mem (levelBase base n ℓ + nodeCount n + i) else 0
  parent i := if i < nodeCount n then mem (levelBase base n ℓ + 2 * nodeCount n + i) else 0
  height i := if i < nodeCount n then mem (levelBase base n ℓ + 3 * nodeCount n + i) else 0
  sz i := if i < nodeCount n then mem (levelBase base n ℓ + 4 * nodeCount n + i) else 0
  mask i := if i < nodeCount n then mem (levelBase base n ℓ + 5 * nodeCount n + i) else 0
  ownMask i := if i < nodeCount n then mem (levelBase base n ℓ + 6 * nodeCount n + i) else 0
  ntHead v := if v < n then mem (levelBase base n ℓ + 7 * nodeCount n + v) else 0

/-- Updates field `k ∈ {0, …, 6}` at node index `i` of a `LevelMem` to value `v`. -/
@[expose] def LevelMem.setF {n : ℕ} (M : LevelMem n) (k i v : ℕ) : LevelMem n where
  left j := if k = 0 ∧ j = i then v else M.left j
  right j := if k = 1 ∧ j = i then v else M.right j
  parent j := if k = 2 ∧ j = i then v else M.parent j
  height j := if k = 3 ∧ j = i then v else M.height j
  sz j := if k = 4 ∧ j = i then v else M.sz j
  mask j := if k = 5 ∧ j = i then v else M.mask j
  ownMask j := if k = 6 ∧ j = i then v else M.ownMask j
  ntHead := M.ntHead

/-- Sentinel invariant stating that slot `0` stores `0` in all seven node-field arrays. -/
structure LevelMem.NilZero {n : ℕ} (M : LevelMem n) : Prop where
  /-- Nil slot has left child `0`. -/
  left0 : M.left 0 = 0
  /-- Nil slot has right child `0`. -/
  right0 : M.right 0 = 0
  /-- Nil slot has parent `0`. -/
  parent0 : M.parent 0 = 0
  /-- Nil slot has height `0`. -/
  height0 : M.height 0 = 0
  /-- Nil slot has vertex count `0`. -/
  sz0 : M.sz 0 = 0
  /-- Nil slot has aggregate mask `0`. -/
  mask0 : M.mask 0 = 0
  /-- Nil slot has own mask `0`. -/
  ownMask0 : M.ownMask 0 = 0

/-- Pointwise agreement of the six structural fields (`left` through `mask`) of two `LevelMem`
views at node index `i`. -/
structure LevelMem.StructEqAt {n : ℕ} (M₁ M₂ : LevelMem n) (i : ℕ) : Prop where
  /-- Left child pointers agree at `i`. -/
  left_eq : M₁.left i = M₂.left i
  /-- Right child pointers agree at `i`. -/
  right_eq : M₁.right i = M₂.right i
  /-- Parent pointers agree at `i`. -/
  parent_eq : M₁.parent i = M₂.parent i
  /-- Cached heights agree at `i`. -/
  height_eq : M₁.height i = M₂.height i
  /-- Cached vertex counts agree at `i`. -/
  sz_eq : M₁.sz i = M₂.sz i
  /-- Cached aggregate masks agree at `i`. -/
  mask_eq : M₁.mask i = M₂.mask i

/-- Pointwise agreement of all seven node fields (`left` through `ownMask`) at node index `i`. -/
structure LevelMem.FieldsEqAt {n : ℕ} (M₁ M₂ : LevelMem n) (i : ℕ) : Prop extends
    M₁.StructEqAt M₂ i where
  /-- Per-node flag masks agree at `i`. -/
  ownMask_eq : M₁.ownMask i = M₂.ownMask i

/-- Single-node faithfulness record coupling `NodeTree.node x l r` to `M` with parent `par` and
recursive child-matching obligations `ml` and `mr`. -/
structure NodeTree.NodeMatches (n : ℕ) (M : LevelMem n) (par x : ℕ) (l r : NodeTree)
    (ml mr : Prop) : Prop where
  /-- Node ID is positive (non-nil). -/
  pos : 1 ≤ x
  /-- Node ID lies within the level's `3 * n` node slots. -/
  le_bound : x ≤ 3 * n
  /-- Stored left child equals `l.root`. -/
  left_eq : M.left x = l.root
  /-- Stored right child equals `r.root`. -/
  right_eq : M.right x = r.root
  /-- Stored parent equals `par`. -/
  parent_eq : M.parent x = par
  /-- Stored height equals the tree height. -/
  height_eq : M.height x = (NodeTree.node x l r).ht
  /-- Stored vertex count equals `vertCount n`. -/
  sz_eq : M.sz x = (NodeTree.node x l r).vertCount n
  /-- Stored aggregate mask equals `aggMask M.ownMask`. -/
  mask_eq : M.mask x = (NodeTree.node x l r).aggMask M.ownMask
  /-- Left subtree recursively matches `M` with parent `x`. -/
  left_matches : ml
  /-- Right subtree recursively matches `M` with parent `x`. -/
  right_matches : mr

/-- Faithfulness relation stating that pure `NodeTree` matches level memory `M` with parent
`par`. -/
@[expose] def NodeTree.Matches (n : ℕ) (M : LevelMem n) (par : ℕ) : NodeTree → Prop
  | .nil => True
  | .node x l r => NodeTree.NodeMatches n M par x l r (l.Matches n M x) (r.Matches n M x)

/-- Updating field `k < 7` of node `i < nodeCount n` at level `ℓ` updates only that single field in
`LevelMem.ofMem`. -/
theorem LevelMem.ofMem_update_field {n base ℓ k i v : ℕ} {mem : ℕ → ℕ}
    (hk : k < 7) (hi : i < nodeCount n) :
    LevelMem.ofMem n base ℓ (Function.update mem (levelBase base n ℓ + k * nodeCount n + i) v) =
      (LevelMem.ofMem n base ℓ mem).setF k i v := by
  have hcell (k' j : ℕ) :
      (if j < nodeCount n then
        Function.update mem (levelBase base n ℓ + k * nodeCount n + i) v
          (levelBase base n ℓ + k' * nodeCount n + j) else 0) =
      if k = k' ∧ j = i then v
      else if j < nodeCount n then mem (levelBase base n ℓ + k' * nodeCount n + j) else 0 := by
    by_cases hj : j < nodeCount n
    · by_cases heq : k = k' ∧ j = i
      · rcases heq with ⟨rfl, rfl⟩
        simp [hj]
      · simp only [hj, heq, ↓reduceIte]
        exact Function.update_of_ne (fun h =>
          heq ⟨(field_addr_inj hj hi h).1.symm, (field_addr_inj hj hi h).2⟩) ..
    · simp [hj, show ¬(k = k' ∧ j = i) from fun h => hj (h.2 ▸ hi)]
  simp only [LevelMem.ofMem, LevelMem.setF, LevelMem.mk.injEq]
  refine ⟨funext fun j => by simpa only [Nat.zero_mul, Nat.add_zero] using hcell 0 j,
    funext fun j => by simpa only [Nat.one_mul] using hcell 1 j,
    funext (hcell 2), funext (hcell 3), funext (hcell 4), funext (hcell 5), funext (hcell 6),
    funext fun u => ?_⟩
  split_ifs with hu
  · exact Function.update_of_ne (by stride_omega) ..
  · rfl

section MatchesAPI

variable {n : ℕ} {M M₁ M₂ : LevelMem n} {par : ℕ} {t : NodeTree}

/-- The stored height at the root of a matching `NodeTree` equals `t.ht`. -/
theorem NodeTree.Matches.root_height (hnil : M.NilZero) (hm : t.Matches n M par) :
    M.height t.root = t.ht :=
  match t, hm with | .nil, _ => hnil.height0 | .node .., hm => hm.height_eq

/-- The stored vertex count at the root of a matching `NodeTree` equals `t.vertCount n`. -/
theorem NodeTree.Matches.root_sz (hnil : M.NilZero) (hm : t.Matches n M par) :
    M.sz t.root = t.vertCount n :=
  match t, hm with | .nil, _ => hnil.sz0 | .node .., hm => hm.sz_eq

/-- The stored aggregate mask at the root of a matching `NodeTree` equals `t.aggMask M.ownMask`. -/
theorem NodeTree.Matches.root_mask (hnil : M.NilZero) (hm : t.Matches n M par) :
    M.mask t.root = t.aggMask M.ownMask :=
  match t, hm with | .nil, _ => hnil.mask0 | .node .., hm => hm.mask_eq

/-- The root ID of a matching `NodeTree` is strictly less than `nodeCount n`. -/
theorem NodeTree.Matches.root_lt_nodeCount (hm : t.Matches n M par) :
    t.root < nodeCount n :=
  match t, hm with | .nil, _ => Nat.succ_pos _ | .node .., hm => Nat.lt_succ_of_le hm.le_bound

/-- Every node ID in a matching `NodeTree` lies in `[1, 3 * n]`. -/
theorem NodeTree.Matches.mem_bounds (hm : t.Matches n M par) {y : ℕ} (hy : y ∈ t.inorder) :
    1 ≤ y ∧ y ≤ 3 * n := by
  induction t generalizing par with
  | nil => simp [NodeTree.inorder] at hy
  | node _ _ _ ihl ihr =>
    rcases List.mem_append.mp hy with h | hr
    · exact (List.mem_append.mp h).elim (ihl hm.left_matches)
        fun hx => List.mem_singleton.mp hx ▸ ⟨hm.pos, hm.le_bound⟩
    · exact ihr hm.right_matches hr

/-- `NodeTree.Matches` depends only on the fields of nodes present in `t.inorder`. -/
theorem NodeTree.Matches.congr (h : ∀ x ∈ t.inorder, M₂.FieldsEqAt M₁ x)
    (hm : t.Matches n M₁ par) : t.Matches n M₂ par := by
  induction t generalizing par with
  | nil => trivial
  | node x l r ihl ihr =>
    have hx := h x (by simp [NodeTree.inorder])
    exact ⟨hm.pos, hm.le_bound, hx.left_eq.trans hm.left_eq, hx.right_eq.trans hm.right_eq,
      hx.parent_eq.trans hm.parent_eq, hx.height_eq.trans hm.height_eq, hx.sz_eq.trans hm.sz_eq,
      (hx.mask_eq.trans hm.mask_eq).trans
        (NodeTree.aggMask_congr (.node x l r) fun y hy => (h y hy).ownMask_eq).symm,
      ihl (fun y hy => h y (by simp [NodeTree.inorder, hy])) hm.left_matches,
      ihr (fun y hy => h y (by simp [NodeTree.inorder, hy])) hm.right_matches⟩

end MatchesAPI

/-! ## Level-Scoped Memory Framing (`OnlyModNodes`) -/

/-- Framing predicate on raw memory `ℕ → ℕ`: `m₂` differs from `m₁` only on structural node fields
`k < 6` of nodes in `S` at level `ℓ`. -/
@[expose] def OnlyModNodes (base n ℓ : ℕ) (S : List ℕ) (m₁ m₂ : ℕ → ℕ) : Prop :=
  ∀ a, m₂ a ≠ m₁ a → ∃ k < 6, ∃ i ∈ S, a = levelBase base n ℓ + k * nodeCount n + i

section OnlyModNodesAPI

variable {base n ℓ : ℕ}

/-- Reflexivity of `OnlyModNodes`. -/
theorem OnlyModNodes.refl {S : List ℕ} (m : ℕ → ℕ) :
    OnlyModNodes base n ℓ S m m := fun _ h => absurd rfl h

/-- Single structural-field update satisfies `OnlyModNodes`. -/
theorem OnlyModNodes.of_update {k i v : ℕ} {S : List ℕ} {m : ℕ → ℕ}
    (hk : k < 6) (hi : i ∈ S) :
    OnlyModNodes base n ℓ S m (Function.update m (levelBase base n ℓ + k * nodeCount n + i) v) :=
  fun a hne => by
    by_cases ha : a = levelBase base n ℓ + k * nodeCount n + i
    · exact ⟨k, hk, i, hi, ha⟩
    · exact absurd (Function.update_of_ne ha ..) hne

/-- Transitivity of `OnlyModNodes`, concatenating modified node lists. -/
theorem OnlyModNodes.trans {S₁ S₂ : List ℕ} {m₁ m₂ m₃ : ℕ → ℕ}
    (h₁ : OnlyModNodes base n ℓ S₁ m₁ m₂) (h₂ : OnlyModNodes base n ℓ S₂ m₂ m₃) :
    OnlyModNodes base n ℓ (S₁ ++ S₂) m₁ m₃ := fun a hne => by
  by_cases h12 : m₂ a = m₁ a
  · obtain ⟨k, hk, i, hi, ha⟩ := h₂ a (h12 ▸ hne)
    exact ⟨k, hk, i, List.mem_append_right S₁ hi, ha⟩
  · obtain ⟨k, hk, i, hi, ha⟩ := h₁ a h12
    exact ⟨k, hk, i, List.mem_append_left S₂ hi, ha⟩

/-- Monotonicity of `OnlyModNodes` under node-list inclusion. -/
theorem OnlyModNodes.mono {S₁ S₂ : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hsub : ∀ i ∈ S₁, i ∈ S₂) (h : OnlyModNodes base n ℓ S₁ m₁ m₂) :
    OnlyModNodes base n ℓ S₂ m₁ m₂ := fun a ha =>
  let ⟨k, hk, i, hi, hEq⟩ := h a ha
  ⟨k, hk, i, hsub i hi, hEq⟩

/-- Any field cell `(k, j)` of a node `j ∉ S` is preserved by `OnlyModNodes`. -/
private theorem OnlyModNodes.mem_cell_eq_of_notMem {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂)
    {k j : ℕ} (hjN : j < nodeCount n) (hj : j ∉ S) :
    m₂ (levelBase base n ℓ + k * nodeCount n + j) =
      m₁ (levelBase base n ℓ + k * nodeCount n + j) := by
  by_contra hne
  obtain ⟨_, _, i, hi, hEq⟩ := hmod _ hne
  exact hj ((field_addr_inj hjN (hS i hi) hEq).2 ▸ hi)

/-- All seven node fields of any index `j ∉ S` agree across an `OnlyModNodes` update. -/
theorem OnlyModNodes.ofMem_eq_of_notMem {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂) {j : ℕ} (hj : j ∉ S) :
    (LevelMem.ofMem n base ℓ m₂).FieldsEqAt (LevelMem.ofMem n base ℓ m₁) j := by
  by_cases hjN : j < nodeCount n
  · have hc (k : ℕ) := hmod.mem_cell_eq_of_notMem hS (k := k) hjN hj
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [LevelMem.ofMem, hjN, ↓reduceIte]
    exacts [by simpa only [Nat.zero_mul, Nat.add_zero] using hc 0,
      by simpa only [Nat.one_mul] using hc 1, hc 2, hc 3, hc 4, hc 5, hc 6]
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [LevelMem.ofMem, hjN]

/-- `OnlyModNodes` preserves `Matches` for any tree disjoint from `S`. -/
theorem OnlyModNodes.preserves_tree {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    {t : NodeTree} {par : ℕ} (hS : ∀ i ∈ S, i < nodeCount n) (hdisj : ∀ i ∈ t.inorder, i ∉ S)
    (hmod : OnlyModNodes base n ℓ S m₁ m₂) (hm : t.Matches n (LevelMem.ofMem n base ℓ m₁) par) :
    t.Matches n (LevelMem.ofMem n base ℓ m₂) par :=
  NodeTree.Matches.congr (fun i hi => hmod.ofMem_eq_of_notMem hS (hdisj i hi)) hm

/-- `OnlyModNodes` preserves `NilZero` whenever `0 ∉ S`. -/
theorem OnlyModNodes.preserves_nilZero {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (h0 : 0 ∉ S) (hmod : OnlyModNodes base n ℓ S m₁ m₂)
    (hnil : (LevelMem.ofMem n base ℓ m₁).NilZero) :
    (LevelMem.ofMem n base ℓ m₂).NilZero :=
  let h := hmod.ofMem_eq_of_notMem hS h0
  ⟨h.left_eq.trans hnil.left0, h.right_eq.trans hnil.right0,
    h.parent_eq.trans hnil.parent0, h.height_eq.trans hnil.height0,
    h.sz_eq.trans hnil.sz0, h.mask_eq.trans hnil.mask0, h.ownMask_eq.trans hnil.ownMask0⟩

/-- `OnlyModNodes` leaves the `ownMask` array (field `6`) unchanged. -/
theorem OnlyModNodes.preserves_ownMask {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂) :
    (LevelMem.ofMem n base ℓ m₂).ownMask = (LevelMem.ofMem n base ℓ m₁).ownMask := by
  funext i
  simp only [LevelMem.ofMem]
  split_ifs with hiN
  · by_contra hne
    obtain ⟨k, hk, j, hj, hEq⟩ := hmod _ hne
    exact absurd (field_addr_inj hiN (hS j hj) hEq).1 (by omega)
  · rfl

/-- `OnlyModNodes` leaves the non-tree adjacency-list head array unchanged. -/
theorem OnlyModNodes.preserves_ntHead {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂) :
    (LevelMem.ofMem n base ℓ m₂).ntHead = (LevelMem.ofMem n base ℓ m₁).ntHead := by
  funext v
  simp only [LevelMem.ofMem]
  split_ifs with hv
  · by_contra hne
    obtain ⟨_, _, j, hj, hEq⟩ := hmod _ hne
    have := hS j hj
    stride_omega
  · rfl

/-- `OnlyModNodes` leaves every memory cell outside level `ℓ` unchanged. -/
theorem OnlyModNodes.preserves_outside_level {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hS : ∀ i ∈ S, i < nodeCount n) (hmod : OnlyModNodes base n ℓ S m₁ m₂) {a : ℕ}
    (ha : a < levelBase base n ℓ ∨ levelBase base n ℓ + levelStride n ≤ a) : m₂ a = m₁ a := by
  by_contra hne
  obtain ⟨k, hk, i, hi, rfl⟩ := hmod a hne
  have := field_addr_lt_levelStride (by omega : k < 7) (hS i hi)
  omega

end OnlyModNodesAPI

/-- Any `OnlyModNodes` update at a valid level `ℓ ≤ Nat.log 2 n` lies inside the `holmSpace`
arena footprint. -/
theorem OnlyModNodes.to_modifies {base n mCap ℓ : ℕ} {S : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (hℓ : ℓ ≤ Nat.log 2 n) (hS : ∀ i ∈ S, i < nodeCount n)
    (hmod : OnlyModNodes base n ℓ S m₁ m₂) :
    Modifies (Block.mk base (holmSpace n mCap)).footprint m₁ m₂ := fun a ha => by
  by_contra hne
  obtain ⟨k, hk, i, hi, rfl⟩ := hmod a hne
  have h1 := field_addr_lt_levelStride (by omega : k < 7) (hS i hi)
  have h2 := level_end_le_slotBase (base := base) hℓ
  have h3 := edgeBase_add_edges_le_space (n := n) (mCap := mCap) (base := base)
  unfold edgeBase levelBase at *
  refine ha (Block.mem_footprint.mpr ?_)
  dsimp only [Block.Owns]
  omega

end Cslib.DataStructure.DynamicGraph.HolmConnectivity
