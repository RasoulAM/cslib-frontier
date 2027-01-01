/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.TreeDecomposition.BoundedSeparator
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD

/-!
# Treewidth 4-approximation algorithm

Implements the classic Robertson-Seymour fixed-parameter tractable `4`-approximation algorithm for
treewidth ([CyganEtAl2015], Section 7.6.2; [RobertsonSeymour1986]; [FlumGrohe2006], Section 11.2),
producing a rooted tree decomposition of width at most `4 * tw + 4`.

Given an `n`-vertex adjacency bitvector `adj`, target width `k`, and bipartition budget `maskLimit`,
`twApproxWithBudget` runs `2 * n` worklist iterations (`approxStep`) on subproblems
`(parentIdx, comp, boundary)` with `|boundary| ≤ 3 * k + 4`: growing `boundary` by one vertex when
`|boundary| < 3 * k + 4`, or splitting `boundary` via `findBalancedSep` and `boundedMinSeparator`
when `|boundary| = 3 * k + 4`. The potential `Φ(C, W) = 2 * |C| + [|W| = 3 * k + 4]` strictly
decreases at each active step, draining the worklist in at most `2 * n` iterations and emitting at
most `2 * n + 1` nodes of bag size at most `4 * k + 5`.

## Main definitions and results

* `Cslib.Algorithms.Lean.TreeDecomposition.TreeBagNode`, `RootedTreeList`, `RootedTreeList.Valid`,
  `RootedTreeList.toRootedTreeDecomposition`, `RootedTreeList.toRootedTreeDecomposition_bag`,
  `RootedTreeList.toRootedTreeDecomposition_parent`,
  `RootedTreeList.width_toRootedTreeDecomposition`, `ApproxState`, `ApproxStructuralBound`,
  `twApproxWithBudget`, `twApprox`.
* `Cslib.Algorithms.Lean.TreeDecomposition.twApproxWithBudget_sound`, `twApprox_sound`: valid
  rooted tree decomposition of width at most `4 * k + 4` and at most `2 * n + 1` nodes.
* `Cslib.Algorithms.Lean.TreeDecomposition.twApproxWithBudget_complete`, `twApprox_complete`:
  completeness whenever `G.treewidth ≤ k` (and `2 ^ (3 * k + 4) ≤ maskLimit`).

## References

* [CyganEtAl2015], Section 7.6.2 (*An FPT approximation algorithm for treewidth*; full Chapter 7 is
  publisher-paywalled, with TOC and preview inspected only, so internal theorem and lemma numbers
  are omitted); [RobertsonSeymour1986] (see also Robertson and Seymour, *Graph Minors. XIII*, 1995
  for the original 4-approximation); [FlumGrohe2006], Section 11.2 (*Computing Tree
  Decompositions*; full Chapter 11 is publisher-paywalled, with TOC and preview inspected only, so
  internal theorem numbers are omitted).
* Direct in-repo imports with collaborator authorship:
  Christian Reitwiessner (`CslibFrontier.Foundations.Data.List.Lookup`), alongside Samuel
  Schlesinger across this and all remaining direct imports.
-/

public section

namespace Cslib.Algorithms.Lean.TreeDecomposition

open SimpleGraph

/-! ### Section 1: Flat rooted tree list and conversion to `RootedTreeDecomposition` -/

/-- One node of a flat parent-indexed rooted tree decomposition. -/
structure TreeBagNode where
  /-- Index of the parent node (`0` for the root; strictly less than node index otherwise). -/
  parent : ℕ
  /-- Vertex indices (in `0, ..., n - 1`) in this node's bag. -/
  bag : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Flat pre-order list representation of a rooted tree decomposition on `{0, ..., n - 1}`. -/
structure RootedTreeList where
  /-- Pre-order list of `(parent, bag)` nodes (`nodes[0]` is the root). -/
  nodes : List TreeBagNode
  deriving DecidableEq, Repr, Inhabited

namespace RootedTreeList

/-- Width of a flat rooted tree decomposition: maximum bag length minus one (`0` when empty). -/
@[expose] def width (R : RootedTreeList) : ℕ :=
  (R.nodes.foldl (fun acc nd => max acc nd.bag.length) 0) - 1

/-- The bag of node `i` as a `Finset (Fin n)`. -/
@[expose] def bagFinset (R : RootedTreeList) (n : ℕ) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => v.val ∈ (R.nodes.getD i default).bag

@[simp, scoped grind =]
theorem mem_bagFinset {R : RootedTreeList} {n i : ℕ} {v : Fin n} :
    v ∈ R.bagFinset n i ↔ v.val ∈ (R.nodes.getD i default).bag := by
  simp [bagFinset]

/-- Validity certificate that `R : RootedTreeList` encodes a `SimpleGraph.RootedTreeDecomposition`
of `G : SimpleGraph (Fin n)`. -/
structure Valid {n : ℕ} (G : SimpleGraph (Fin n)) (R : RootedTreeList) : Prop where
  /-- The tree has at least one node (the root `0`). -/
  nonempty : 0 < R.nodes.length
  /-- The root is its own parent. -/
  parent_zero : (R.nodes.getD 0 default).parent = 0
  /-- Every non-root node has a strictly smaller parent index. -/
  parent_lt : ∀ i, 0 < i → i < R.nodes.length → (R.nodes.getD i default).parent < i
  /-- Every bag has no duplicate vertex indices. -/
  bag_nodup : ∀ i < R.nodes.length, (R.nodes.getD i default).bag.Nodup
  /-- Every vertex index in every bag is strictly less than `n`. -/
  bag_lt : ∀ i < R.nodes.length, ∀ v ∈ (R.nodes.getD i default).bag, v < n
  /-- Every vertex `v : Fin n` lies in some bag. -/
  exists_mem_bag : ∀ v : Fin n, ∃ i < R.nodes.length, v.val ∈ (R.nodes.getD i default).bag
  /-- Both endpoints of every edge of `G` lie in a common bag. -/
  exists_adj_mem_bag : ∀ ⦃u v : Fin n⦄, G.Adj u v →
    ∃ i < R.nodes.length,
      u.val ∈ (R.nodes.getD i default).bag ∧ v.val ∈ (R.nodes.getD i default).bag
  /-- Each vertex has at most one topmost node. -/
  top_unique : ∀ (v : Fin n) (i j : ℕ),
    i < R.nodes.length → j < R.nodes.length →
    v.val ∈ (R.nodes.getD i default).bag →
    (i = 0 ∨ v.val ∉ (R.nodes.getD (R.nodes.getD i default).parent default).bag) →
    v.val ∈ (R.nodes.getD j default).bag →
    (j = 0 ∨ v.val ∉ (R.nodes.getD (R.nodes.getD j default).parent default).bag) →
    i = j

theorem width_le_iff (R : RootedTreeList) {w : ℕ} :
    R.width ≤ w ↔ ∀ nd ∈ R.nodes, nd.bag.length ≤ w + 1 := by
  have hfold : ∀ (l : List TreeBagNode) (a : ℕ),
      l.foldl (fun acc nd => max acc nd.bag.length) a ≤ w + 1 ↔
        a ≤ w + 1 ∧ ∀ nd ∈ l, nd.bag.length ≤ w + 1 := by
    intro l
    induction l with
    | nil =>
      intro a
      simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp, and_assoc]
  rw [width, Nat.sub_le_iff_le_add, hfold]
  simp

theorem card_bagFinset_eq_length {n : ℕ} {G : SimpleGraph (Fin n)} {R : RootedTreeList}
    (h : R.Valid G) {i : ℕ} :
    (R.bagFinset n i).card = (R.nodes.getD i default).bag.length := by
  by_cases hi : i < R.nodes.length
  · have hmap : ((R.bagFinset n i).image Fin.val) = (R.nodes.getD i default).bag.toFinset := by
      ext x
      simp only [Finset.mem_image, mem_bagFinset, List.mem_toFinset]
      exact ⟨fun ⟨v, hv, hxv⟩ => hxv ▸ hv, fun hx => ⟨⟨x, h.bag_lt i hi x hx⟩, hx, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hmap,
      List.toFinset_card_of_nodup (h.bag_nodup i hi)]
  · rw [bagFinset, List.getD_eq_default _ default (Nat.not_lt.mp hi),
      show (default : TreeBagNode).bag = [] from rfl]
    simp

/-- Convert a valid `RootedTreeList` to a `SimpleGraph.RootedTreeDecomposition` on `Fin n`. -/
def toRootedTreeDecomposition {n : ℕ} (G : SimpleGraph (Fin n)) {R : RootedTreeList}
    (h : R.Valid G) : G.RootedTreeDecomposition (R.nodes.length - 1) where
  parent i :=
    ⟨(R.nodes.getD i.val default).parent, by
      have hi : i.val < R.nodes.length := by
        have := i.isLt
        have := h.nonempty
        omega
      by_cases h0 : i.val = 0
      · rw [h0, h.parent_zero]
        omega
      · have := h.parent_lt i.val (Nat.pos_of_ne_zero h0) hi
        omega⟩
  parent_zero := Fin.ext (by simpa using h.parent_zero)
  parent_lt i hi := by
    have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h0 => hi (Fin.ext h0)
    have hlt : i.val < R.nodes.length := by
      have := i.isLt
      have := h.nonempty
      omega
    exact Fin.lt_def.mpr (h.parent_lt i.val hpos hlt)
  bag i := R.bagFinset n i.val
  exists_mem_bag v :=
    let ⟨i, hi, hvi⟩ := h.exists_mem_bag v
    ⟨⟨i, Nat.lt_succ_of_le (Nat.le_sub_one_of_lt hi)⟩, mem_bagFinset.mpr hvi⟩
  exists_adj_mem_bag _ _ huv :=
    let ⟨i, hi, hu, hv⟩ := h.exists_adj_mem_bag huv
    ⟨⟨i, Nat.lt_succ_of_le (Nat.le_sub_one_of_lt hi)⟩, mem_bagFinset.mpr hu, mem_bagFinset.mpr hv⟩
  top_unique v i j hi hit hj hjt := by
    have hne := h.nonempty
    have hi_lt : i.val < R.nodes.length := by
      have := i.isLt
      omega
    have hj_lt : j.val < R.nodes.length := by
      have := j.isLt
      omega
    refine Fin.ext (h.top_unique v i.val j.val hi_lt hj_lt (mem_bagFinset.mp hi) ?_
      (mem_bagFinset.mp hj) ?_)
    · exact hit.imp (fun h0 => by simp [h0]) (fun hn => by simpa [mem_bagFinset] using hn)
    · exact hjt.imp (fun h0 => by simp [h0]) (fun hn => by simpa [mem_bagFinset] using hn)

/-- The bag of node `i` in `R.toRootedTreeDecomposition G h` is `R.bagFinset n i.val`. -/
@[simp, scoped grind =]
theorem toRootedTreeDecomposition_bag {n : ℕ} (G : SimpleGraph (Fin n)) {R : RootedTreeList}
    (h : R.Valid G) (i : Fin (R.nodes.length - 1 + 1)) :
    (R.toRootedTreeDecomposition G h).bag i = R.bagFinset n i.val := by
  rfl

/-- The parent of node `i` in `R.toRootedTreeDecomposition G h` has index
`(R.nodes.getD i.val default).parent`. -/
@[simp, scoped grind =]
theorem toRootedTreeDecomposition_parent {n : ℕ} (G : SimpleGraph (Fin n)) {R : RootedTreeList}
    (h : R.Valid G) (i : Fin (R.nodes.length - 1 + 1)) :
    ((R.toRootedTreeDecomposition G h).parent i).val = (R.nodes.getD i.val default).parent := by
  rfl

/-- Converting a valid `RootedTreeList` to a `RootedTreeDecomposition` preserves width. -/
@[simp, scoped grind =]
theorem width_toRootedTreeDecomposition {n : ℕ} (G : SimpleGraph (Fin n)) {R : RootedTreeList}
    (h : R.Valid G) : (R.toRootedTreeDecomposition G h).width = R.width := by
  refine le_antisymm ?_ ?_
  · rw [RootedTreeDecomposition.width_le_iff]
    intro i
    have hi : i.val < R.nodes.length := by
      have := i.isLt
      have := h.nonempty
      omega
    rw [toRootedTreeDecomposition_bag, card_bagFinset_eq_length h]
    have hmem : R.nodes.getD i.val default ∈ R.nodes := by
      rw [List.getD_eq_getElem _ default hi]
      exact List.getElem_mem hi
    exact (R.width_le_iff.mp le_rfl) _ hmem
  · rw [R.width_le_iff]
    intro nd hnd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnd
    have hi' : i < R.nodes.length - 1 + 1 := by
      have := h.nonempty
      omega
    have hcard := (R.toRootedTreeDecomposition G h).card_bag_le ⟨i, hi'⟩
    rw [toRootedTreeDecomposition_bag, card_bagFinset_eq_length h,
      List.getD_eq_getElem _ default hi] at hcard
    exact hcard

end RootedTreeList

/-! ### Section 2: Iterative worklist 4-approximation algorithm -/

/-- A pending subproblem `(parentIdx, comp, boundary)` in the treewidth 4-approximation worklist. -/
structure WorkItem where
  /-- Index in `nodes` of the parent node (`0` when `nodes` is empty). -/
  parentIdx : ℕ
  /-- Length-`n` bitmask of interior vertices `C` remaining to be decomposed. -/
  comp : List Bool
  /-- Length-`n` bitmask of boundary vertices `W` (`C ∩ W = ∅`, `N(C) ⊆ W`, `|W| ≤ 3k + 4`). -/
  boundary : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- State of the iterative worklist 4-approximation algorithm. -/
structure ApproxState where
  /-- Pre-order list of emitted `(parent, bag)` nodes. -/
  nodes : List TreeBagNode
  /-- Pending subproblems (`[]` once all vertices are covered). -/
  worklist : List WorkItem
  /-- `false` if some `|W| = 3k + 4` subproblem lacked a balanced small separator. -/
  ok : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A chosen balanced bipartition `(W₁, W₂)` of `W` together with its certified separator. -/
structure BalancedSepChoice where
  /-- Length-`n` bitmask of `W₁ ⊆ W` (`|W₁| ≤ 2k + 2`). -/
  left : List Bool
  /-- Length-`n` bitmask of `W₂ = W \ W₁` (`|W₂| ≤ 2k + 2`). -/
  right : List Bool
  /-- Certified separator `sep ⊆ C ∪ W` (`|sep| ≤ k + 1`) and side labelling. -/
  result : BoundedSepResult
  deriving DecidableEq, Repr, Inhabited

/-- Test bipartition mask `m` of `wVerts` (the active indices of `W`): if both sides have size at
most `2 * k + 2` and `boundedMinSeparator` finds a separator of size at most `k + 1` in `C ∪ W`,
return the resulting `BalancedSepChoice`. -/
@[expose] def tryMaskSep (n : ℕ) (adj C W : List Bool) (wVerts : List ℕ) (k m : ℕ) :
    Option BalancedSepChoice :=
  let W₁ := (List.range n).map fun v => W.getD v false && m.testBit (wVerts.idxOf v)
  let W₂ := (List.range n).map fun v => W.getD v false && !(m.testBit (wVerts.idxOf v))
  if W₁.count true ≤ 2 * k + 2 && W₂.count true ≤ 2 * k + 2 then
    let Z := (List.range n).map fun v => !(C.getD v false || W.getD v false)
    (boundedMinSeparator n adj Z W₁ W₂ (k + 1)).map fun res =>
      { left := W₁, right := W₂, result := res }
  else
    none

/-- Search bipartition masks `0, ..., maskLimit - 1` for a balanced small separator of `W` in
`C ∪ W`. -/
@[expose] def findBalancedSep (n : ℕ) (adj C W : List Bool) (wVerts : List ℕ)
    (k maskLimit : ℕ) : Option BalancedSepChoice :=
  ((List.range maskLimit).find? fun m => (tryMaskSep n adj C W wVerts k m).isSome).bind
    (tryMaskSep n adj C W wVerts k)

/-- One step of the iterative worklist treewidth 4-approximation algorithm. -/
@[expose] def approxStep (n : ℕ) (adj : List Bool) (k maskLimit : ℕ) (st : ApproxState) :
    ApproxState :=
  if !st.ok then st
  else match st.worklist with
  | [] => st
  | item :: rest =>
    let C := item.comp
    let W := item.boundary
    let p := item.parentIdx
    let newId := st.nodes.length
    let wVerts := indicesOfBits n W
    if wVerts.length < 3 * k + 4 then
      match (List.range n).find? fun v => C.getD v false with
      | none =>
        { nodes := st.nodes ++ [{ parent := p, bag := wVerts }]
          worklist := rest
          ok := true }
      | some v =>
        let W' := (List.range n).map fun x => W.getD x false || decide (x = v)
        let C' := (List.range n).map fun x => C.getD x false && decide (x ≠ v)
        let bag := indicesOfBits n W'
        let nodes' := st.nodes ++ [{ parent := p, bag := bag }]
        let wl' := if C'.any id then { parentIdx := newId, comp := C', boundary := W' } :: rest
          else rest
        { nodes := nodes', worklist := wl', ok := true }
    else
      match findBalancedSep n adj C W wVerts k maskLimit with
      | none => { st with ok := false }
      | some ch =>
        let sep := ch.result.sep
        let side := ch.result.side
        let B := (List.range n).map fun x => W.getD x false || sep.getD x false
        let bag := indicesOfBits n B
        let nodes' := st.nodes ++ [{ parent := p, bag := bag }]
        let C₁ := (List.range n).map fun x =>
          C.getD x false && !(sep.getD x false) && side.getD x false
        let C₂ := (List.range n).map fun x =>
          C.getD x false && !(sep.getD x false) && !(side.getD x false)
        let W₁' := (List.range n).map fun x => ch.left.getD x false || sep.getD x false
        let W₂' := (List.range n).map fun x => ch.right.getD x false || sep.getD x false
        let wl₁ := if C₂.any id then { parentIdx := newId, comp := C₂, boundary := W₂' } :: rest
          else rest
        let wl₂ := if C₁.any id then { parentIdx := newId, comp := C₁, boundary := W₁' } :: wl₁
          else wl₁
        { nodes := nodes', worklist := wl₂, ok := true }

/-- Initial worklist state for an `n`-vertex graph. -/
@[expose] def approxInit (n : ℕ) : ApproxState :=
  if n == 0 then
    { nodes := [{ parent := 0, bag := [] }], worklist := [], ok := true }
  else
    { nodes := []
      worklist := [{ parentIdx := 0
                     comp := List.replicate n true
                     boundary := List.replicate n false }]
      ok := true }

/-- Iterative treewidth 4-approximation with explicit bipartition budget `maskLimit`. -/
@[expose] def twApproxWithBudget (n : ℕ) (adj : List Bool) (k maskLimit : ℕ) :
    Option RootedTreeList :=
  let finalSt := (List.range (2 * n)).foldl (fun st _ => approxStep n adj k maskLimit st)
    (approxInit n)
  if finalSt.ok && finalSt.worklist.isEmpty then some { nodes := finalSt.nodes } else none

/-- Treewidth 4-approximation algorithm on `G : SimpleGraph (Fin n)` with target width `k`:
searches all `2 ^ (3 * k + 4)` bipartitions of full `3 * k + 4` boundary sets. -/
@[expose] def twApprox {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    Option RootedTreeList :=
  twApproxWithBudget n (graphAdjBits G) k (2 ^ (3 * k + 4))

/-! ### Section 3: Unconditional structural bounds for Turing machine certification -/

/-- Purely structural size bounds on `ApproxState` after `t` steps (valid for all inputs, without
assuming `adj` encodes a graph). -/
structure ApproxStructuralBound (n t : ℕ) (st : ApproxState) : Prop where
  /-- Number of emitted tree nodes is at most `t + 1`. -/
  nodes_len : st.nodes.length ≤ t + 1
  /-- Number of pending worklist items is at most `t + 1`. -/
  wl_len : st.worklist.length ≤ t + 1
  /-- Every emitted node has bounded parent index and bag entries strictly below `n`. -/
  nodes_ok : ∀ nd ∈ st.nodes, nd.parent ≤ t ∧ nd.bag.length ≤ n ∧ ∀ v ∈ nd.bag, v < n
  /-- Every pending worklist item has bounded parent index and length-`n` bitmasks. -/
  wl_ok : ∀ item ∈ st.worklist,
    item.parentIdx ≤ t + 1 ∧ item.comp.length = n ∧ item.boundary.length = n

theorem approxStructuralBound_init (n : ℕ) : ApproxStructuralBound n 0 (approxInit n) := by
  unfold approxInit
  split_ifs <;> refine ⟨by simp, by simp, ?_, ?_⟩ <;> simp

theorem approxStructuralBound_step (n : ℕ) (adj : List Bool) (k maskLimit t : ℕ)
    {st : ApproxState} (h : ApproxStructuralBound n t st) :
    ApproxStructuralBound n (t + 1) (approxStep n adj k maskLimit st) := by
  have hweaken : ApproxStructuralBound n (t + 1) st :=
    ⟨h.nodes_len.trans (Nat.le_succ _), h.wl_len.trans (Nat.le_succ _),
      fun nd hnd => ⟨(h.nodes_ok nd hnd).1.trans (Nat.le_succ _), (h.nodes_ok nd hnd).2⟩,
      fun it hit => ⟨(h.wl_ok it hit).1.trans (Nat.le_succ _), (h.wl_ok it hit).2⟩⟩
  unfold approxStep
  split_ifs with hok
  · exact hweaken
  · cases hwl : st.worklist with
    | nil => exact hweaken
    | cons item rest =>
      have hitem := h.wl_ok item (hwl ▸ List.mem_cons_self)
      have hrest : ∀ it ∈ rest,
          it.parentIdx ≤ t + 2 ∧ it.comp.length = n ∧ it.boundary.length = n := fun it hit =>
        ⟨(h.wl_ok it (hwl ▸ List.mem_cons_of_mem _ hit)).1.trans (Nat.le_succ _),
          (h.wl_ok it (hwl ▸ List.mem_cons_of_mem _ hit)).2⟩
      have hnd_add (bs : List Bool) : ∀ nd ∈ st.nodes ++ [TreeBagNode.mk item.parentIdx
          (indicesOfBits n bs)],
          nd.parent ≤ t + 1 ∧ nd.bag.length ≤ n ∧ ∀ v ∈ nd.bag, v < n :=
        fun nd hnd => (List.mem_append.mp hnd).elim
          (fun h0 => ⟨(h.nodes_ok nd h0).1.trans (Nat.le_succ _), (h.nodes_ok nd h0).2⟩)
          fun h1 => (List.mem_singleton.mp h1) ▸ ⟨hitem.1,
            (length_indicesOfBits_eq_card n bs).trans_le ((Finset.card_le_univ _).trans_eq
              (Fintype.card_fin n)), fun v hv => (mem_indicesOfBits.mp hv).1⟩
      have hwl_cons (b : Bool) (c : WorkItem) (wl : List WorkItem)
          (hc : c.parentIdx ≤ t + 2 ∧ c.comp.length = n ∧ c.boundary.length = n)
          (hw : ∀ it ∈ wl, it.parentIdx ≤ t + 2 ∧ it.comp.length = n ∧ it.boundary.length = n) :
          ∀ it ∈ (if b then c :: wl else wl),
            it.parentIdx ≤ t + 2 ∧ it.comp.length = n ∧ it.boundary.length = n := fun it hit => by
        split_ifs at hit
        · exact (List.mem_cons.mp hit).elim (· ▸ hc) (hw it)
        · exact hw it hit
      have hwl_len_rest : rest.length ≤ t := by
        have := h.wl_len
        rw [hwl, List.length_cons] at this
        omega
      have hnd_len : st.nodes.length + 1 ≤ t + 2 := Nat.add_le_add_right h.nodes_len 1
      dsimp only
      split_ifs with hlt
      · cases (List.range n).find? fun v => item.comp.getD v false with
        | none =>
          dsimp only
          exact ⟨by simpa using hnd_len, hwl_len_rest.trans (Nat.le_add_right t 2),
            hnd_add item.boundary, hrest⟩
        | some v =>
          dsimp only
          exact ⟨by simpa using hnd_len, by split_ifs <;> simp <;> omega, hnd_add _,
            hwl_cons _ _ _ ⟨h.nodes_len.trans (Nat.le_succ _), by simp, by simp⟩ hrest⟩
      · cases findBalancedSep n adj item.comp item.boundary (indicesOfBits n item.boundary) k
            maskLimit with
        | none =>
          dsimp only
          exact ⟨hweaken.nodes_len, hwl ▸ hweaken.wl_len, hweaken.nodes_ok, hwl ▸ hweaken.wl_ok⟩
        | some ch =>
          dsimp only
          exact ⟨by simpa using hnd_len, by split_ifs <;> simp <;> omega, hnd_add _,
            hwl_cons _ _ _ ⟨h.nodes_len.trans (Nat.le_succ _), by simp, by simp⟩
              (hwl_cons _ _ _ ⟨h.nodes_len.trans (Nat.le_succ _), by simp, by simp⟩ hrest)⟩

/-! ### Section 4: Soundness, size/width bounds, and completeness -/

section ApproxCorrectness

/-- Potential of a single worklist item: `2 * |C| + [|W| = 3 * k + 4]`. -/
private def itemPot (n k : ℕ) (item : WorkItem) : ℕ :=
  2 * (finsetOfBits n item.comp).card +
    if (finsetOfBits n item.boundary).card = 3 * k + 4 then 1 else 0

/-- Total potential of a worklist. -/
private def totalPot (n k : ℕ) (wl : List WorkItem) : ℕ :=
  (wl.map (itemPot n k)).sum

private theorem totalPot_ite_singleton (n k : ℕ) (b : Bool) (c : WorkItem) :
    totalPot n k (if b then [c] else []) ≤ itemPot n k c := by
  split_ifs <;> simp [totalPot]

private theorem itemPot_of_bound_lt {n k : ℕ} {c : WorkItem}
    (hW : (finsetOfBits n c.boundary).card < 3 * k + 4) :
    itemPot n k c = 2 * (finsetOfBits n c.comp).card := by
  simp only [itemPot]
  split_ifs <;> omega

private theorem mem_ite_singleton {α : Type*} {b : Bool} {x : α} (hb : b = true) :
    x ∈ if b then [x] else [] := by
  simp [hb]

private theorem pairwise_ite_append {α : Type*} {R : α → α → Prop} (b₁ b₂ : Bool) (x₁ x₂ : α)
    (h : b₁ = true → b₂ = true → R x₁ x₂) :
    ((if b₁ then [x₁] else []) ++ (if b₂ then [x₂] else [])).Pairwise R := by
  split_ifs with h1 h2
  · simp [h h1 h2]
  · simp
  · simp
  · simp

private theorem finsetOfBits_or (n : ℕ) (a b : List Bool) :
    finsetOfBits n ((List.range n).map fun x => a.getD x false || b.getD x false) =
      finsetOfBits n a ∪ finsetOfBits n b :=
  Finset.ext fun x => by
    simp only [mem_finsetOfBits, List.getD_map_range _ false x.isLt, Bool.or_eq_true,
      Finset.mem_union]

/-- Vertices already covered by some emitted node bag. -/
private def coveredVerts (n : ℕ) (nodes : List TreeBagNode) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => ∃ i < nodes.length, v.val ∈ (nodes.getD i default).bag

private theorem mem_coveredVerts {n : ℕ} {nodes : List TreeBagNode} {v : Fin n} :
    v ∈ coveredVerts n nodes ↔ ∃ i < nodes.length, v.val ∈ (nodes.getD i default).bag := by
  simp [coveredVerts]

/-- Invariant on the emitted prefix `nodes` of the tree decomposition. -/
private structure TreePrefixInv {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (nodes : List TreeBagNode) : Prop where
  parent_zero : 0 < nodes.length → (nodes.getD 0 default).parent = 0
  parent_lt : ∀ i, 0 < i → i < nodes.length → (nodes.getD i default).parent < i
  bag_nodup : ∀ i < nodes.length, (nodes.getD i default).bag.Nodup
  bag_lt : ∀ i < nodes.length, ∀ v ∈ (nodes.getD i default).bag, v < n
  bag_card : ∀ i < nodes.length, (nodes.getD i default).bag.length ≤ 4 * k + 5
  top_unique : ∀ (v : Fin n) (i j : ℕ),
    i < nodes.length → j < nodes.length →
    v.val ∈ (nodes.getD i default).bag →
    (i = 0 ∨ v.val ∉ (nodes.getD (nodes.getD i default).parent default).bag) →
    v.val ∈ (nodes.getD j default).bag →
    (j = 0 ∨ v.val ∉ (nodes.getD (nodes.getD j default).parent default).bag) →
    i = j
  edges_covered : ∀ ⦃u v : Fin n⦄, G.Adj u v →
    u ∈ coveredVerts n nodes → v ∈ coveredVerts n nodes →
    ∃ i < nodes.length,
      u.val ∈ (nodes.getD i default).bag ∧ v.val ∈ (nodes.getD i default).bag

/-- Invariant for one pending worklist item relative to the emitted partial tree `nodes`. -/
private structure ItemInv {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (nodes : List TreeBagNode) (item : WorkItem) : Prop where
  comp_len : item.comp.length = n
  bound_len : item.boundary.length = n
  comp_nonempty : (finsetOfBits n item.comp).Nonempty
  parent_ok : (nodes = [] ∧ item.parentIdx = 0 ∧ finsetOfBits n item.boundary = ∅) ∨
    (item.parentIdx < nodes.length ∧
      ∀ v : Fin n, v ∈ finsetOfBits n item.boundary →
        v.val ∈ (nodes.getD item.parentIdx default).bag)
  bound_card : (finsetOfBits n item.boundary).card ≤ 3 * k + 4
  nbr_closed : ∀ u v : Fin n, u ∈ finsetOfBits n item.comp → G.Adj u v →
    v ∈ finsetOfBits n item.comp ∨ v ∈ finsetOfBits n item.boundary

/-- Invariant on the pending worklist `wl` relative to `nodes`. -/
private structure WorklistInv {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (nodes : List TreeBagNode) (wl : List WorkItem) : Prop where
  items_inv : ∀ item ∈ wl, ItemInv G k nodes item
  disj_covered : ∀ item ∈ wl, Disjoint (coveredVerts n nodes) (finsetOfBits n item.comp)
  pairwise_disj : wl.Pairwise fun a b => Disjoint (finsetOfBits n a.comp) (finsetOfBits n b.comp)
  cover_all : ∀ v : Fin n,
    v ∈ coveredVerts n nodes ∨ ∃ item ∈ wl, v ∈ finsetOfBits n item.comp
  empty_nodes_wl : nodes = [] → wl.length ≤ 1
  pot_bound : nodes.length + totalPot n k wl ≤ 2 * n + 1

/-- Full loop invariant of `ApproxState` across iterations of `approxStep`. -/
private abbrev ApproxInv {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (st : ApproxState) : Prop :=
  TreePrefixInv G k st.nodes ∧ WorklistInv G k st.nodes st.worklist

private theorem mem_coveredVerts_append {n : ℕ} {nodes : List TreeBagNode} {p : ℕ}
    {Bbits : List Bool} {v : Fin n} :
    v ∈ coveredVerts n (nodes ++ [{ parent := p, bag := indicesOfBits n Bbits }]) ↔
      v ∈ coveredVerts n nodes ∨ v ∈ finsetOfBits n Bbits := by
  simp only [mem_coveredVerts, List.length_append, List.length_singleton, Nat.lt_succ_iff]
  constructor
  · rintro ⟨i, hi, hvi⟩
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · rw [List.getD_append _ _ _ _ hlt] at hvi
      exact Or.inl ⟨i, hlt, hvi⟩
    · rw [List.getD_append_cons_length _ []] at hvi
      exact Or.inr (mem_finsetOfBits.mpr (mem_indicesOfBits.mp hvi).2)
  · rintro (⟨i, hi, hvi⟩ | hvB)
    · exact ⟨i, hi.le, (List.getD_append _ _ _ _ hi).symm ▸ hvi⟩
    · exact ⟨nodes.length, le_rfl, (List.getD_append_cons_length _ [] ..).symm ▸
        mem_indicesOfBits.mpr ⟨v.isLt, mem_finsetOfBits.mp hvB⟩⟩

private theorem any_id_eq_true_iff_nonempty {n : ℕ} {bs : List Bool} (hlen : bs.length = n) :
    bs.any id = true ↔ (finsetOfBits n bs).Nonempty := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hb
    refine ⟨⟨i, hlen ▸ hi⟩, mem_finsetOfBits.mpr ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hget
  · rintro ⟨v, hv⟩
    have hvlt : v.val < bs.length := hlen.symm ▸ v.isLt
    have hget := mem_finsetOfBits.mp hv
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvlt, Option.getD_some] at hget
    exact ⟨true, hget ▸ List.getElem_mem hvlt, rfl⟩

/-- Preserving `top_unique` when emitting one new bag `Bbits` for `item`. -/
private theorem top_unique_append {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ}
    {nodes : List TreeBagNode} {item : WorkItem} {Bbits : List Bool}
    (htree : TreePrefixInv G k nodes) (hitem : ItemInv G k nodes item)
    (hdisjC : Disjoint (coveredVerts n nodes) (finsetOfBits n item.comp))
    (hB_sub_CW : finsetOfBits n Bbits ⊆ finsetOfBits n item.comp ∪ finsetOfBits n item.boundary)
    (v : Fin n) (i j : ℕ)
    (hi : i < (nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n Bbits)]).length)
    (hj : j < (nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n Bbits)]).length)
    (hvi : v.val ∈ ((nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n Bbits)]).getD i
      default).bag)
    (hti : i = 0 ∨ v.val ∉ ((nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n Bbits)]).getD
      ((nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n Bbits)]).getD i default).parent
      default).bag)
    (hvj : v.val ∈ ((nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n Bbits)]).getD j
      default).bag)
    (htj : j = 0 ∨ v.val ∉ ((nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n Bbits)]).getD
      ((nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n Bbits)]).getD j default).parent
      default).bag) : i = j := by
  set nodes' := nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n Bbits)]
  have hlt_or {r : ℕ} (hr : r < nodes'.length) : r < nodes.length ∨ r = nodes.length :=
    Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa [nodes'] using hr))
  have htop_old {r : ℕ} (hr : r < nodes.length)
      (ht : r = 0 ∨ v.val ∉ (nodes'.getD (nodes.getD r default).parent default).bag) :
      r = 0 ∨ v.val ∉ (nodes.getD (nodes.getD r default).parent default).bag :=
    ht.imp id fun hn => by
      have hp : (nodes.getD r default).parent < nodes.length := by
        by_cases h0 : r = 0
        · exact h0 ▸ (htree.parent_zero (h0 ▸ hr)).symm ▸ (h0 ▸ hr)
        · exact (htree.parent_lt r (Nat.pos_of_ne_zero h0) hr).trans hr
      rwa [List.getD_append _ _ _ _ hp] at hn
  have hnot_top (hvr : v.val ∈ (nodes'.getD nodes.length default).bag)
      (htr : nodes.length = 0 ∨
        v.val ∉ (nodes'.getD (nodes'.getD nodes.length default).parent default).bag)
      (hvc : v ∈ coveredVerts n nodes) : False := by
    rw [List.getD_append_cons_length _ []] at hvr htr
    have hvW : v ∈ finsetOfBits n item.boundary :=
      (Finset.mem_union.mp (hB_sub_CW (mem_finsetOfBits.mpr
        (mem_indicesOfBits.mp hvr).2))).resolve_left (Finset.disjoint_left.mp hdisjC hvc)
    exact hitem.parent_ok.elim (fun ⟨_, _, he⟩ => Finset.notMem_empty v (he ▸ hvW))
      fun ⟨hp, hbp⟩ => htr.elim (by omega) fun hn =>
        hn ((List.getD_append _ _ _ _ hp).symm ▸ hbp v hvW)
  rcases hlt_or hi with hi' | rfl <;> rcases hlt_or hj with hj' | rfl
  · rw [List.getD_append _ _ _ _ hi'] at hvi hti
    rw [List.getD_append _ _ _ _ hj'] at hvj htj
    exact htree.top_unique v i j hi' hj' hvi (htop_old hi' hti) hvj (htop_old hj' htj)
  · exact (hnot_top hvj htj (mem_coveredVerts.mpr
      ⟨i, hi', List.getD_append _ _ _ _ hi' ▸ hvi⟩)).elim
  · exact (hnot_top hvi hti (mem_coveredVerts.mpr
      ⟨j, hj', List.getD_append _ _ _ _ hj' ▸ hvj⟩)).elim
  · rfl

/-- Preserving `edges_covered` when emitting one new bag `Bbits` for `item`. -/
private theorem edges_covered_append {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ}
    {nodes : List TreeBagNode} {item : WorkItem} {Bbits : List Bool}
    (htree : TreePrefixInv G k nodes) (hitem : ItemInv G k nodes item)
    (hdisjC : Disjoint (coveredVerts n nodes) (finsetOfBits n item.comp))
    (hW_sub_B : finsetOfBits n item.boundary ⊆ finsetOfBits n Bbits)
    (hB_sub_CW : finsetOfBits n Bbits ⊆ finsetOfBits n item.comp ∪ finsetOfBits n item.boundary)
    ⦃u v : Fin n⦄ (huv : G.Adj u v)
    (hu : u ∈ coveredVerts n (nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n Bbits)]))
    (hv : v ∈ coveredVerts n (nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n Bbits)])) :
    ∃ i < (nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n Bbits)]).length,
      u.val ∈ ((nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n Bbits)]).getD i
        default).bag ∧
      v.val ∈ ((nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n Bbits)]).getD i
        default).bag := by
  set nodes' := nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n Bbits)]
  have hlen' : nodes'.length = nodes.length + 1 := by simp [nodes']
  have hW_cov (x : Fin n) (hx : x ∈ finsetOfBits n item.boundary) : x ∈ coveredVerts n nodes :=
    hitem.parent_ok.elim (fun ⟨_, _, he⟩ => (Finset.notMem_empty x (he ▸ hx)).elim)
      fun ⟨hp, hbp⟩ => mem_coveredVerts.mpr ⟨item.parentIdx, hp, hbp x hx⟩
  have hcross {x y : Fin n} (hxy : G.Adj x y) (hx0 : x ∈ coveredVerts n nodes)
      (hyB : y ∈ finsetOfBits n Bbits) :
      ∃ i < nodes'.length,
        x.val ∈ (nodes'.getD i default).bag ∧ y.val ∈ (nodes'.getD i default).bag :=
    (Finset.mem_union.mp (hB_sub_CW hyB)).elim
      (fun hyC => ⟨nodes.length, by omega,
        (List.getD_append_cons_length _ [] ..).symm ▸ mem_indicesOfBits.mpr
          ⟨x.isLt, mem_finsetOfBits.mp (hW_sub_B ((hitem.nbr_closed y x hyC hxy.symm).resolve_left
            (Finset.disjoint_left.mp hdisjC hx0)))⟩,
        (List.getD_append_cons_length _ [] ..).symm ▸
          mem_indicesOfBits.mpr ⟨y.isLt, mem_finsetOfBits.mp hyB⟩⟩)
      fun hyW => let ⟨i, hi, hxi, hyi⟩ := htree.edges_covered hxy hx0 (hW_cov y hyW)
        ⟨i, by omega, (List.getD_append _ _ _ _ hi).symm ▸ hxi,
          (List.getD_append _ _ _ _ hi).symm ▸ hyi⟩
  rcases mem_coveredVerts_append.mp hu with hu0 | huB <;>
    rcases mem_coveredVerts_append.mp hv with hv0 | hvB
  · obtain ⟨i, hi, hui, hvi⟩ := htree.edges_covered huv hu0 hv0
    exact ⟨i, by omega, (List.getD_append _ _ _ _ hi).symm ▸ hui,
      (List.getD_append _ _ _ _ hi).symm ▸ hvi⟩
  · exact hcross huv hu0 hvB
  · obtain ⟨i, hi, hvi, hui⟩ := hcross huv.symm hv0 huB
    exact ⟨i, hi, hui, hvi⟩
  · exact ⟨nodes.length, by omega,
      (List.getD_append_cons_length _ [] ..).symm ▸
        mem_indicesOfBits.mpr ⟨u.isLt, mem_finsetOfBits.mp huB⟩,
      (List.getD_append_cons_length _ [] ..).symm ▸
        mem_indicesOfBits.mpr ⟨v.isLt, mem_finsetOfBits.mp hvB⟩⟩

/-- Preserving `TreePrefixInv` when emitting one new bag `Bbits` for `item`. -/
private theorem treePrefixInv_append {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ}
    {nodes : List TreeBagNode} {item : WorkItem} {Bbits : List Bool}
    (htree : TreePrefixInv G k nodes) (hitem : ItemInv G k nodes item)
    (hdisjC : Disjoint (coveredVerts n nodes) (finsetOfBits n item.comp))
    (hbag_card : (finsetOfBits n Bbits).card ≤ 4 * k + 5)
    (hW_sub_B : finsetOfBits n item.boundary ⊆ finsetOfBits n Bbits)
    (hB_sub_CW : finsetOfBits n Bbits ⊆ finsetOfBits n item.comp ∪ finsetOfBits n item.boundary) :
    TreePrefixInv G k (nodes ++ [{ parent := item.parentIdx, bag := indicesOfBits n Bbits }]) := by
  set nd : TreeBagNode := { parent := item.parentIdx, bag := indicesOfBits n Bbits }
  set nodes' := nodes ++ [nd]
  have hlt_or {i : ℕ} (hi : i < nodes'.length) : i < nodes.length ∨ i = nodes.length :=
    Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa [nodes'] using hi))
  refine ⟨fun _ => ?_, fun i hi0 hi => (hlt_or hi).elim
      (fun hlt => (List.getD_append _ _ _ _ hlt).symm ▸ htree.parent_lt i hi0 hlt)
      fun heq => heq ▸ (List.getD_append_cons_length _ [] ..).symm ▸ hitem.parent_ok.elim
        (fun ⟨h0, _, _⟩ => absurd (heq ▸ hi0) (by simp [h0])) fun ⟨hp, _⟩ => hp,
    fun i hi => (hlt_or hi).elim
      (fun hlt => (List.getD_append _ _ _ _ hlt).symm ▸ htree.bag_nodup i hlt)
      fun heq => heq ▸ (List.getD_append_cons_length _ [] ..).symm ▸ nodup_indicesOfBits n Bbits,
    fun i hi v hv => (hlt_or hi).elim
      (fun hlt => htree.bag_lt i hlt v ((List.getD_append _ _ _ _ hlt) ▸ hv))
      fun heq => (mem_indicesOfBits.mp ((List.getD_append_cons_length _ [] ..) ▸ (heq ▸ hv))).1,
    fun i hi => (hlt_or hi).elim
      (fun hlt => (List.getD_append _ _ _ _ hlt).symm ▸ htree.bag_card i hlt)
      fun heq => heq ▸ (List.getD_append_cons_length _ [] ..).symm ▸
        (length_indicesOfBits_eq_card n Bbits).trans_le hbag_card,
    top_unique_append htree hitem hdisjC hB_sub_CW,
    edges_covered_append htree hitem hdisjC hW_sub_B hB_sub_CW⟩
  by_cases hne : nodes = []
  · exact hitem.parent_ok.elim
      (fun ⟨_, hp0, _⟩ => by simpa [nodes', nd, hne, List.getD_eq_getElem?_getD] using hp0)
      fun ⟨hp, _⟩ => by simp [hne] at hp
  · have h0 : 0 < nodes.length := List.length_pos_of_ne_nil hne
    exact (List.getD_append _ _ _ _ h0).symm ▸ htree.parent_zero h0

/-- Preserving `WorklistInv` when replacing head `item` by `newChildren` and appending `Bbits`. -/
private theorem worklistInv_append {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ}
    {nodes : List TreeBagNode} {item : WorkItem} {rest newChildren : List WorkItem}
    {Bbits : List Bool}
    (hwl : WorklistInv G k nodes (item :: rest))
    (hB_sub_CW : finsetOfBits n Bbits ⊆ finsetOfBits n item.comp ∪ finsetOfBits n item.boundary)
    (hch_inv : ∀ c ∈ newChildren,
      ItemInv G k (nodes ++ [{ parent := item.parentIdx, bag := indicesOfBits n Bbits }]) c)
    (hch_sub : ∀ c ∈ newChildren,
      finsetOfBits n c.comp ⊆ finsetOfBits n item.comp \ finsetOfBits n Bbits)
    (hch_pw : newChildren.Pairwise fun a b =>
      Disjoint (finsetOfBits n a.comp) (finsetOfBits n b.comp))
    (hch_cov : ∀ v : Fin n, v ∈ finsetOfBits n item.comp → v ∉ finsetOfBits n Bbits →
      ∃ c ∈ newChildren, v ∈ finsetOfBits n c.comp)
    (hpot : totalPot n k newChildren < itemPot n k item) :
    WorklistInv G k (nodes ++ [{ parent := item.parentIdx, bag := indicesOfBits n Bbits }])
      (newChildren ++ rest) := by
  have hitem := hwl.items_inv item List.mem_cons_self
  have hdisjC := hwl.disj_covered item List.mem_cons_self
  have hpw_cons := List.pairwise_cons.mp hwl.pairwise_disj
  have hW_cov (v : Fin n) (hv : v ∈ finsetOfBits n item.boundary) : v ∈ coveredVerts n nodes :=
    hitem.parent_ok.elim (fun ⟨_, _, he⟩ => (Finset.notMem_empty v (he ▸ hv)).elim)
      fun ⟨hp, hbp⟩ => mem_coveredVerts.mpr ⟨item.parentIdx, hp, hbp v hv⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, fun v => ?_, fun h => by simp at h, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hch_inv x hx
    · have hxi := hwl.items_inv x (List.mem_cons_of_mem _ hx)
      refine ⟨hxi.comp_len, hxi.bound_len, hxi.comp_nonempty, ?_, hxi.bound_card, hxi.nbr_closed⟩
      rcases hxi.parent_ok with ⟨h0, _, _⟩ | ⟨hp, hbp⟩
      · have := hwl.empty_nodes_wl h0
        cases rest <;> simp_all
      · exact Or.inr ⟨by simpa using Nat.lt_succ_of_lt hp,
          fun v hv => (List.getD_append _ _ _ _ hp).symm ▸ hbp v hv⟩
  · refine Finset.disjoint_left.mpr fun v hv hvc => ?_
    rcases List.mem_append.mp hx with hx | hx
    · have hv' := Finset.mem_sdiff.mp (hch_sub x hx hvc)
      exact (mem_coveredVerts_append.mp hv).elim
        (fun hv0 => Finset.disjoint_left.mp hdisjC hv0 hv'.1) fun hvB => hv'.2 hvB
    · have hdx := hwl.disj_covered x (List.mem_cons_of_mem _ hx)
      exact (mem_coveredVerts_append.mp hv).elim (fun hv0 => Finset.disjoint_left.mp hdx hv0 hvc)
        fun hvB => (Finset.mem_union.mp (hB_sub_CW hvB)).elim
          (fun hvC => Finset.disjoint_left.mp (hpw_cons.1 x hx) hvC hvc)
          fun hvW => Finset.disjoint_left.mp hdx (hW_cov v hvW) hvc
  · exact List.pairwise_append.mpr ⟨hch_pw, hpw_cons.2, fun a ha b hb =>
      (hpw_cons.1 b hb).mono_left ((hch_sub a ha).trans Finset.sdiff_subset)⟩
  · rcases hwl.cover_all v with hv0 | ⟨x, hx, hxv⟩
    · exact Or.inl (mem_coveredVerts_append.mpr (Or.inl hv0))
    · rcases List.mem_cons.mp hx with rfl | hx'
      · by_cases hvB : v ∈ finsetOfBits n Bbits
        · exact Or.inl (mem_coveredVerts_append.mpr (Or.inr hvB))
        · obtain ⟨c, hc, hvc⟩ := hch_cov v hxv hvB
          exact Or.inr ⟨c, List.mem_append_left _ hc, hvc⟩
      · exact Or.inr ⟨x, List.mem_append_right _ hx', hxv⟩
  · have hpb := hwl.pot_bound
    simp only [totalPot, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.length_append, List.length_singleton] at hpb hpot ⊢
    omega

private theorem approxInv_init {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    ApproxInv G k (approxInit n) := by
  unfold approxInit
  by_cases hn : n = 0
  · subst hn
    simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨⟨fun _ => rfl, fun i hi0 hi => by
        simp only [List.length_singleton] at hi
        omega,
      fun i hi => by
        simp only [List.length_singleton, Nat.lt_one_iff] at hi
        subst hi
        exact List.nodup_nil,
      fun i hi v hv => by
        simp only [List.length_singleton, Nat.lt_one_iff] at hi
        simp [hi] at hv,
      fun i hi => by
        simp only [List.length_singleton, Nat.lt_one_iff] at hi
        simp [hi],
      fun v => v.elim0, fun u => u.elim0⟩,
      ⟨by simp, by simp, List.Pairwise.nil, fun v => v.elim0, fun h => by simp at h,
        by simp [totalPot]⟩⟩
  · simp only [beq_iff_eq, hn, ↓reduceIte]
    have hcomp_all : finsetOfBits n (List.replicate n true) = Finset.univ := by
      ext v
      simp [List.getD_eq_getElem?_getD, v.isLt]
    have hbound_emp : finsetOfBits n (List.replicate n false) = ∅ := by
      ext v
      simp [List.getD_eq_getElem?_getD, v.isLt]
    refine ⟨⟨fun h => by simp at h, fun _ _ h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ _ h => by simp at h,
      fun _ _ _ hu => by simp [mem_coveredVerts] at hu⟩,
      ⟨fun item hitem => by
          obtain rfl := List.mem_singleton.mp hitem
          exact ⟨by simp, by simp,
            hcomp_all ▸ ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩,
            Or.inl ⟨rfl, rfl, hbound_emp⟩, by simp [hbound_emp],
            fun _ _ _ _ => Or.inl (by simp [hcomp_all])⟩,
        fun item hitem => Finset.disjoint_left.mpr fun _ hv => by
          obtain rfl := List.mem_singleton.mp hitem
          simp [mem_coveredVerts] at hv,
        List.pairwise_singleton _ _,
        fun v => Or.inr ⟨_, List.mem_singleton_self _, by simp [hcomp_all]⟩,
        fun _ => by simp, by
          simp only [List.length_nil, zero_add, totalPot, List.map_singleton, List.sum_singleton,
            itemPot, hcomp_all, Finset.card_univ, Fintype.card_fin, hbound_emp, Finset.card_empty]
          split_ifs <;> omega⟩⟩

private theorem branch1_child_itemInv {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ}
    {nodes : List TreeBagNode} {item : WorkItem} {v : ℕ} (hv_lt : v < n)
    (hitem : ItemInv G k nodes item) (hW_lt : (finsetOfBits n item.boundary).card < 3 * k + 4)
    (hany : ((List.range n).map fun x => item.comp.getD x false && decide (x ≠ v)).any id = true) :
    ItemInv G k
      (nodes ++ [{ parent := item.parentIdx
                   bag := indicesOfBits n ((List.range n).map fun x =>
                     item.boundary.getD x false || decide (x = v)) }])
      { parentIdx := nodes.length
        comp := (List.range n).map fun x => item.comp.getD x false && decide (x ≠ v)
        boundary := (List.range n).map fun x => item.boundary.getD x false || decide (x = v) } := by
  let W' := (List.range n).map fun x => item.boundary.getD x false || decide (x = v)
  let C' := (List.range n).map fun x => item.comp.getD x false && decide (x ≠ v)
  have hW'_set : finsetOfBits n W' = insert ⟨v, hv_lt⟩ (finsetOfBits n item.boundary) := by
    ext x
    simp only [mem_finsetOfBits, W', List.getD_map_range _ false x.isLt, Bool.or_eq_true,
      decide_eq_true_eq, Finset.mem_insert, Fin.ext_iff, or_comm]
  have hC'_set : finsetOfBits n C' = (finsetOfBits n item.comp).erase ⟨v, hv_lt⟩ := by
    ext x
    simp only [mem_finsetOfBits, C', List.getD_map_range _ false x.isLt, Bool.and_eq_true,
      decide_eq_true_eq, Finset.mem_erase, ne_eq, Fin.ext_iff, and_comm]
  refine ⟨by simp, by simp,
    (any_id_eq_true_iff_nonempty (n := n) (bs := C') (by simp [C'])).mp hany,
    Or.inr ⟨by simp, fun x hx => (List.getD_append_cons_length _ [] ..).symm ▸
      mem_indicesOfBits.mpr ⟨x.isLt, mem_finsetOfBits.mp hx⟩⟩,
    (hW'_set ▸ Finset.card_insert_le _ _).trans (by omega), fun u w hu huw => ?_⟩
  exact (hitem.nbr_closed u w (Finset.mem_erase.mp (hC'_set ▸ hu)).2 huw).elim
    (fun hwC => if hwv : w = ⟨v, hv_lt⟩ then Or.inr (hW'_set ▸ hwv ▸ Finset.mem_insert_self _ _)
      else Or.inl (hC'_set ▸ Finset.mem_erase.mpr ⟨hwv, hwC⟩))
    fun hwW => Or.inr (hW'_set ▸ Finset.mem_insert_of_mem hwW)

private theorem approxStep_branch1 {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    {k maskLimit : ℕ} {nodes : List TreeBagNode} {item : WorkItem} {rest : List WorkItem}
    (hinv : ApproxInv G k { nodes := nodes, worklist := item :: rest, ok := true })
    (hlt : (indicesOfBits n item.boundary).length < 3 * k + 4) :
    (approxStep n adj k maskLimit { nodes := nodes, worklist := item :: rest, ok := true }).ok =
        true ∧
      ApproxInv G k
        (approxStep n adj k maskLimit { nodes := nodes, worklist := item :: rest, ok := true }) ∧
      totalPot n k (approxStep n adj k maskLimit
        { nodes := nodes, worklist := item :: rest, ok := true }).worklist <
        totalPot n k (item :: rest) := by
  have hitem := hinv.2.items_inv item List.mem_cons_self
  obtain ⟨v₀, hv₀⟩ := hitem.comp_nonempty
  obtain ⟨v, hv_eq⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := fun v => item.comp.getD v false).mpr
      ⟨v₀.val, List.mem_range.mpr v₀.isLt, mem_finsetOfBits.mp hv₀⟩)
  have hv_lt : v < n := List.mem_range.mp (List.mem_of_find?_eq_some hv_eq)
  have hv_mem : (⟨v, hv_lt⟩ : Fin n) ∈ finsetOfBits n item.comp :=
    mem_finsetOfBits.mpr (List.find?_some (p := fun x => item.comp.getD x false) hv_eq)
  let W' := (List.range n).map fun x => item.boundary.getD x false || decide (x = v)
  let C' := (List.range n).map fun x => item.comp.getD x false && decide (x ≠ v)
  have hW'_set : finsetOfBits n W' = insert ⟨v, hv_lt⟩ (finsetOfBits n item.boundary) :=
    Finset.ext fun x => by simp [W', Fin.ext_iff, or_comm]
  have hC'_set : finsetOfBits n C' = (finsetOfBits n item.comp).erase ⟨v, hv_lt⟩ :=
    Finset.ext fun x => by simp [C', Fin.ext_iff, and_comm]
  have hW_lt : (finsetOfBits n item.boundary).card < 3 * k + 4 :=
    (length_indicesOfBits_eq_card n item.boundary).symm ▸ hlt
  have hC'_card : (finsetOfBits n C').card + 1 = (finsetOfBits n item.comp).card :=
    hC'_set ▸ Finset.card_erase_add_one hv_mem
  let ch : WorkItem := { parentIdx := nodes.length, comp := C', boundary := W' }
  let newCh : List WorkItem := if C'.any id then [ch] else []
  have hstep_eq : approxStep n adj k maskLimit
      { nodes := nodes, worklist := item :: rest, ok := true } =
      { nodes := nodes ++ [{ parent := item.parentIdx, bag := indicesOfBits n W' }]
        worklist := newCh ++ rest, ok := true } := by
    unfold approxStep
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt, hv_eq, newCh, ch, W', C']
    split_ifs <;> rfl
  have hpot_drop : totalPot n k newCh < itemPot n k item := by
    have : totalPot n k newCh ≤ itemPot n k ch := totalPot_ite_singleton n k (C'.any id) ch
    have := itemPot_of_bound_lt (c := item) hW_lt
    have : itemPot n k ch ≤ 2 * (finsetOfBits n C').card + 1 :=
      Nat.add_le_add_left (by split_ifs <;> omega) _
    omega
  have hB_sub : finsetOfBits n W' ⊆ finsetOfBits n item.comp ∪ finsetOfBits n item.boundary :=
    hW'_set ▸ Finset.insert_subset (Finset.mem_union_left _ hv_mem) Finset.subset_union_right
  have hch_mem {c : WorkItem} (hc : c ∈ newCh) : C'.any id = true ∧ c = ch := by
    dsimp only [newCh] at hc
    split_ifs at hc with hany
    · exact ⟨hany, List.mem_singleton.mp hc⟩
    · exact (List.not_mem_nil hc).elim
  rw [hstep_eq]
  refine ⟨rfl, ⟨treePrefixInv_append hinv.1 hitem (hinv.2.disj_covered item List.mem_cons_self)
      ((hW'_set ▸ Finset.card_insert_le _ _).trans (by omega)) (hW'_set ▸ Finset.subset_insert _ _)
      hB_sub, worklistInv_append hinv.2 hB_sub
      (fun c hc => (hch_mem hc).2 ▸ branch1_child_itemInv hv_lt hitem hW_lt (hch_mem hc).1)
      (fun c hc x hx =>
        have hx' := Finset.mem_erase.mp (hC'_set ▸ ((hch_mem hc).2 ▸ hx))
        Finset.mem_sdiff.mpr ⟨hx'.2, fun hxW' => (Finset.mem_insert.mp (hW'_set ▸ hxW')).elim
          hx'.1 fun hxW => hitem.parent_ok.elim (fun ⟨_, _, he⟩ => Finset.notMem_empty x (he ▸ hxW))
            fun ⟨hp, hbp⟩ => Finset.disjoint_left.mp (hinv.2.disj_covered item List.mem_cons_self)
              (mem_coveredVerts.mpr ⟨item.parentIdx, hp, hbp x hxW⟩) hx'.2⟩)
      (by simpa [newCh] using (pairwise_ite_append (R := fun a b : WorkItem =>
        Disjoint (finsetOfBits n a.comp) (finsetOfBits n b.comp)) (C'.any id) false ch ch
          fun _ h => Bool.noConfusion h))
      (fun x hxC hxW' =>
        have hxC' : x ∈ finsetOfBits n C' := hC'_set ▸ Finset.mem_erase.mpr
          ⟨fun h => hxW' (hW'_set ▸ h ▸ Finset.mem_insert_self _ _), hxC⟩
        ⟨ch, mem_ite_singleton ((any_id_eq_true_iff_nonempty (by simp [C'])).mpr ⟨x, hxC'⟩), hxC'⟩)
      hpot_drop⟩, by simpa only [totalPot, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] using Nat.add_lt_add_right hpot_drop (totalPot n k rest)⟩

/-- **Soundness of `tryMaskSep`:** whenever a bipartition mask `m` produces a `BalancedSepChoice`,
its two sides partition `W` into pieces of size at most `2 * k + 2` and `result.sep` is a valid
separator in `C ∪ W` of size at most `k + 1` with side certificate `result.side`. -/
theorem tryMaskSep_sound {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj C W : List Bool} (hadj : AdjEncodes G adj) {wVerts : List ℕ} {k m : ℕ}
    {ch : BalancedSepChoice} (hch : tryMaskSep n adj C W wVerts k m = some ch) :
    finsetOfBits n ch.left ∪ finsetOfBits n ch.right = finsetOfBits n W ∧
    (finsetOfBits n ch.left).card ≤ 2 * k + 2 ∧
    (finsetOfBits n ch.right).card ≤ 2 * k + 2 ∧
    (finsetOfBits n ch.result.sep).card ≤ k + 1 ∧
    finsetOfBits n ch.result.sep ⊆ finsetOfBits n C ∪ finsetOfBits n W ∧
    (∀ u v : Fin n, G.Adj u v →
      u ∈ finsetOfBits n C ∪ finsetOfBits n W → v ∈ finsetOfBits n C ∪ finsetOfBits n W →
      u ∉ finsetOfBits n ch.result.sep → v ∉ finsetOfBits n ch.result.sep →
      ch.result.side.getD u.val false = ch.result.side.getD v.val false) ∧
    (∀ v : Fin n, v ∈ finsetOfBits n ch.left → v ∉ finsetOfBits n ch.result.sep →
      ch.result.side.getD v.val false = true) ∧
    (∀ v : Fin n, v ∈ finsetOfBits n ch.right → ch.result.side.getD v.val false = false) := by
  unfold tryMaskSep at hch
  dsimp only at hch
  split_ifs at hch with hbal
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbal
    obtain ⟨res, hres, rfl⟩ := Option.map_eq_some_iff.mp hch
    have hZ (v : Fin n) :
        ((List.range n).map fun x => !(C.getD x false || W.getD x false)).getD v.val false =
          false ↔ v ∈ finsetOfBits n C ∪ finsetOfBits n W := by
      rw [List.getD_map_range _ false v.isLt]
      simp only [Bool.not_eq_false', Bool.or_eq_true, Finset.mem_union, mem_finsetOfBits]
    obtain ⟨_, _, hsepcard, hsepZ, hsideAdj, hsideTrue, hsideFalse, -⟩ :=
      boundedMinSeparator_sound hadj hres
    refine ⟨?_,
      by
        rw [← count_true_eq_card_finsetOfBits (n := n) (by simp)]
        exact hbal.1,
      by
        rw [← count_true_eq_card_finsetOfBits (n := n) (by simp)]
        exact hbal.2,
      hsepcard,
      fun v hv => (hZ v).mp (hsepZ v (mem_finsetOfBits.mp hv)),
      fun u v huv huCW hvCW huS hvS => hsideAdj u v huv ((hZ u).mpr huCW) ((hZ v).mpr hvCW)
        (Bool.eq_false_iff.mpr fun h => huS (mem_finsetOfBits.mpr h))
        (Bool.eq_false_iff.mpr fun h => hvS (mem_finsetOfBits.mpr h)),
      fun v hvL hvS => hsideTrue v (mem_finsetOfBits.mp hvL) ((hZ v).mpr <| Finset.mem_union_right _
        (by
          have h1 := mem_finsetOfBits.mp hvL
          simp only [List.getD_map_range _ false v.isLt, Bool.and_eq_true] at h1
          exact mem_finsetOfBits.mpr h1.1))
        (Bool.eq_false_iff.mpr fun h => hvS (mem_finsetOfBits.mpr h)),
      fun v hvR => hsideFalse v (mem_finsetOfBits.mp hvR)⟩
    ext v
    simp only [Finset.mem_union, mem_finsetOfBits, List.getD_map_range _ false v.isLt,
      Bool.and_eq_true, Bool.not_eq_true']
    cases W.getD v.val false <;> cases m.testBit (wVerts.idxOf v.val) <;> simp

/-- Shared child `ItemInv` proof for both sides (`flag = true` and `flag = false`) of Branch 2. -/
private theorem branch2_child_itemInv {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ}
    {nodes : List TreeBagNode} {item : WorkItem} {B C' Wside Wother sep side : List Bool}
    (flag : Bool) (hitem : ItemInv G k nodes item) (hC'_len : C'.length = n)
    (hC'_set : finsetOfBits n C' = (finsetOfBits n item.comp \ finsetOfBits n sep).filter
      fun x => side.getD x.val false = flag)
    (hB_set : finsetOfBits n B = finsetOfBits n item.boundary ∪ finsetOfBits n sep)
    (hunion : finsetOfBits n Wside ∪ finsetOfBits n Wother = finsetOfBits n item.boundary)
    (hcardS : (finsetOfBits n Wside).card + (finsetOfBits n sep).card ≤ 3 * k + 3)
    (hsideAdj : ∀ u v : Fin n, G.Adj u v →
      u ∈ finsetOfBits n item.comp ∪ finsetOfBits n item.boundary →
      v ∈ finsetOfBits n item.comp ∪ finsetOfBits n item.boundary →
      u ∉ finsetOfBits n sep → v ∉ finsetOfBits n sep →
      side.getD u.val false = side.getD v.val false)
    (hother : ∀ v : Fin n, v ∈ finsetOfBits n Wother → v ∉ finsetOfBits n sep →
      side.getD v.val false ≠ flag) (hany : C'.any id = true) :
    ItemInv G k (nodes ++ [{ parent := item.parentIdx, bag := indicesOfBits n B }])
      { parentIdx := nodes.length, comp := C'
        boundary := (List.range n).map fun x => Wside.getD x false || sep.getD x false } := by
  let W' := (List.range n).map fun x => Wside.getD x false || sep.getD x false
  have hW'_set : finsetOfBits n W' = finsetOfBits n Wside ∪ finsetOfBits n sep :=
    finsetOfBits_or n Wside sep
  refine ⟨hC'_len, by simp, (any_id_eq_true_iff_nonempty hC'_len).mp hany,
    Or.inr ⟨by simp, fun x hx => (List.getD_append_cons_length _ [] ..).symm ▸ mem_indicesOfBits.mpr
      ⟨x.isLt, mem_finsetOfBits.mp (hB_set ▸ Finset.union_subset_union_left
        (hunion ▸ Finset.subset_union_left) (hW'_set ▸ hx))⟩⟩,
    (hW'_set ▸ Finset.card_union_le _ _).trans (by omega), fun u w hu huw => ?_⟩
  rw [hC'_set, Finset.mem_filter, Finset.mem_sdiff] at hu
  have hwCW : w ∈ finsetOfBits n item.comp ∪ finsetOfBits n item.boundary :=
    Finset.mem_union.mpr (hitem.nbr_closed u w hu.1.1 huw)
  by_cases hwS : w ∈ finsetOfBits n sep
  · exact Or.inr (hW'_set ▸ Finset.mem_union_right _ hwS)
  · have hsw : side.getD w.val false = flag :=
      (hsideAdj u w huw (Finset.mem_union_left _ hu.1.1) hwCW hu.1.2 hwS).symm.trans hu.2
    rcases Finset.mem_union.mp hwCW with hwC | hwW
    · exact Or.inl (hC'_set ▸ Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwC, hwS⟩, hsw⟩)
    · rcases Finset.mem_union.mp (hunion.symm ▸ hwW) with hwL | hwR
      · exact Or.inr (hW'_set ▸ Finset.mem_union_left _ hwL)
      · exact absurd hsw (hother w hwR hwS)

private def branch2Child (n pIdx : ℕ) (item : WorkItem) (Wside sep side : List Bool)
    (flag : Bool) : WorkItem where
  parentIdx := pIdx
  comp := (List.range n).map fun x =>
    item.comp.getD x false && !(sep.getD x false) && (side.getD x false == flag)
  boundary := (List.range n).map fun x => Wside.getD x false || sep.getD x false

private def branch2Children (n pIdx : ℕ) (item : WorkItem) (ch : BalancedSepChoice) :
    List WorkItem :=
  let c₁ := branch2Child n pIdx item ch.left ch.result.sep ch.result.side true
  let c₂ := branch2Child n pIdx item ch.right ch.result.sep ch.result.side false
  (if c₁.comp.any id then [c₁] else []) ++ (if c₂.comp.any id then [c₂] else [])

private theorem finsetOfBits_branch2Child_comp {n pIdx : ℕ} {item : WorkItem}
    {Wside sep side : List Bool} (flag : Bool) :
    finsetOfBits n (branch2Child n pIdx item Wside sep side flag).comp =
      (finsetOfBits n item.comp \ finsetOfBits n sep).filter
        fun x => side.getD x.val false = flag :=
  Finset.ext fun x => by simp [branch2Child, and_assoc]

private theorem branch2_worklistInv {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ}
    {nodes : List TreeBagNode} {item : WorkItem} {rest : List WorkItem} {ch : BalancedSepChoice}
    (hwl : WorklistInv G k nodes (item :: rest))
    (hW_eq : (finsetOfBits n item.boundary).card = 3 * k + 4)
    (hunionLR : finsetOfBits n ch.left ∪ finsetOfBits n ch.right = finsetOfBits n item.boundary)
    (hcardL : (finsetOfBits n ch.left).card ≤ 2 * k + 2)
    (hcardR : (finsetOfBits n ch.right).card ≤ 2 * k + 2)
    (hcardS : (finsetOfBits n ch.result.sep).card ≤ k + 1)
    (hS_sub : finsetOfBits n ch.result.sep ⊆
      finsetOfBits n item.comp ∪ finsetOfBits n item.boundary)
    (hsideAdj : ∀ u v : Fin n, G.Adj u v →
      u ∈ finsetOfBits n item.comp ∪ finsetOfBits n item.boundary →
      v ∈ finsetOfBits n item.comp ∪ finsetOfBits n item.boundary →
      u ∉ finsetOfBits n ch.result.sep → v ∉ finsetOfBits n ch.result.sep →
      ch.result.side.getD u.val false = ch.result.side.getD v.val false)
    (hsideTrue : ∀ v : Fin n, v ∈ finsetOfBits n ch.left → v ∉ finsetOfBits n ch.result.sep →
      ch.result.side.getD v.val false = true)
    (hsideFalse : ∀ v : Fin n, v ∈ finsetOfBits n ch.right →
      ch.result.side.getD v.val false = false) :
    let B := (List.range n).map fun x => item.boundary.getD x false || ch.result.sep.getD x false
    let newCh := branch2Children n nodes.length item ch
    WorklistInv G k (nodes ++ [{ parent := item.parentIdx, bag := indicesOfBits n B }])
      (newCh ++ rest) ∧ totalPot n k newCh < itemPot n k item := by
  intro B newCh
  let c₁ := branch2Child n nodes.length item ch.left ch.result.sep ch.result.side true
  let c₂ := branch2Child n nodes.length item ch.right ch.result.sep ch.result.side false
  have hitem := hwl.items_inv item List.mem_cons_self
  have hB_set := finsetOfBits_or n item.boundary ch.result.sep
  have hC₁ : finsetOfBits n c₁.comp =
      (finsetOfBits n item.comp \ finsetOfBits n ch.result.sep).filter
        fun x => ch.result.side.getD x.val false = true := finsetOfBits_branch2Child_comp true
  have hC₂ : finsetOfBits n c₂.comp =
      (finsetOfBits n item.comp \ finsetOfBits n ch.result.sep).filter
        fun x => ch.result.side.getD x.val false = false := finsetOfBits_branch2Child_comp false
  have hdisjC12 : Disjoint (finsetOfBits n c₁.comp) (finsetOfBits n c₂.comp) :=
    Finset.disjoint_left.mpr fun x h1 h2 => Bool.noConfusion
      ((Finset.mem_filter.mp (hC₁ ▸ h1)).2.symm.trans (Finset.mem_filter.mp (hC₂ ▸ h2)).2)
  have hmem_ch {c : WorkItem} (hc : c ∈ newCh) :
      (c₁.comp.any id = true ∧ c = c₁) ∨ (c₂.comp.any id = true ∧ c = c₂) := by
    rcases List.mem_append.mp hc with h | h <;> split_ifs at h with hany <;>
      first | exact Or.inl ⟨hany, List.mem_singleton.mp h⟩
            | exact Or.inr ⟨hany, List.mem_singleton.mp h⟩ | exact (List.not_mem_nil h).elim
  have hpot_drop : totalPot n k newCh < itemPot n k item := by
    have hsum : (finsetOfBits n c₁.comp).card + (finsetOfBits n c₂.comp).card ≤
        (finsetOfBits n item.comp).card :=
      (Finset.card_union_of_disjoint hdisjC12).symm ▸ Finset.card_le_card fun x hx =>
        (Finset.mem_union.mp hx).elim (fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp
          (hC₁ ▸ h)).1).1) fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hC₂ ▸ h)).1).1
    have htot : totalPot n k newCh ≤
        2 * (finsetOfBits n c₁.comp).card + 2 * (finsetOfBits n c₂.comp).card := by
      simp only [newCh, totalPot, branch2Children, List.map_append, List.sum_append]
      exact Nat.add_le_add ((totalPot_ite_singleton n k _ c₁).trans_eq <| itemPot_of_bound_lt
          ((finsetOfBits_or .. ▸ Finset.card_union_le _ _).trans_lt (by omega)))
        ((totalPot_ite_singleton n k _ c₂).trans_eq <| itemPot_of_bound_lt
          ((finsetOfBits_or .. ▸ Finset.card_union_le _ _).trans_lt (by omega)))
    simp only [itemPot, hW_eq, ↓reduceIte]
    omega
  refine ⟨worklistInv_append hwl (hB_set ▸ Finset.union_subset Finset.subset_union_right hS_sub)
    (fun c hc => (hmem_ch hc).elim
      (fun ⟨hany, heq⟩ => heq ▸ branch2_child_itemInv true hitem (by simp)
        hC₁ hB_set hunionLR (by omega) hsideAdj
        (fun v hv _ h => Bool.noConfusion ((hsideFalse v hv).symm.trans h)) hany)
      fun ⟨hany, heq⟩ => heq ▸ branch2_child_itemInv false hitem (by simp)
        hC₂ hB_set (Finset.union_comm (finsetOfBits n ch.left) _ ▸ hunionLR) (by omega) hsideAdj
        (fun v hv hvS h => Bool.noConfusion ((hsideTrue v hv hvS).symm.trans h)) hany)
    (fun c hc x hx => let ⟨hxC, hxS⟩ := Finset.mem_sdiff.mp ((hmem_ch hc).elim
        (fun ⟨_, heq⟩ => (Finset.mem_filter.mp (hC₁ ▸ (heq ▸ hx))).1)
        fun ⟨_, heq⟩ => (Finset.mem_filter.mp (hC₂ ▸ (heq ▸ hx))).1)
      Finset.mem_sdiff.mpr ⟨hxC, fun hxB => (Finset.mem_union.mp (hB_set ▸ hxB)).elim
        (fun hxW => hitem.parent_ok.elim (fun ⟨_, _, he⟩ => Finset.notMem_empty x (he ▸ hxW))
          fun ⟨hp, hbp⟩ => Finset.disjoint_left.mp (hwl.disj_covered item List.mem_cons_self)
            (mem_coveredVerts.mpr ⟨item.parentIdx, hp, hbp x hxW⟩) hxC) hxS⟩)
    (pairwise_ite_append (c₁.comp.any id) (c₂.comp.any id) c₁ c₂ fun _ _ => hdisjC12)
    (fun x hxC hxB => match hsx : ch.result.side.getD x.val false with
      | true => have hx1 := hC₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨hxC, fun h => hxB (hB_set ▸ Finset.mem_union_right _ h)⟩, hsx⟩
        ⟨c₁, List.mem_append_left _ (mem_ite_singleton ((any_id_eq_true_iff_nonempty
          (by simp [branch2Child])).mpr ⟨x, hx1⟩)), hx1⟩
      | false => have hx2 := hC₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨hxC, fun h => hxB (hB_set ▸ Finset.mem_union_right _ h)⟩, hsx⟩
        ⟨c₂, List.mem_append_right _ (mem_ite_singleton ((any_id_eq_true_iff_nonempty
          (by simp [branch2Child])).mpr ⟨x, hx2⟩)), hx2⟩) hpot_drop, hpot_drop⟩

private theorem approxStep_branch2 {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : List Bool} (hadj : AdjEncodes G adj) {k maskLimit : ℕ}
    {nodes : List TreeBagNode} {item : WorkItem} {rest : List WorkItem}
    (hinv : ApproxInv G k { nodes := nodes, worklist := item :: rest, ok := true })
    (hge : ¬ (indicesOfBits n item.boundary).length < 3 * k + 4)
    {ch : BalancedSepChoice}
    (hfind : findBalancedSep n adj item.comp item.boundary (indicesOfBits n item.boundary) k
      maskLimit = some ch) :
    (approxStep n adj k maskLimit { nodes := nodes, worklist := item :: rest, ok := true }).ok =
        true ∧
      ApproxInv G k
        (approxStep n adj k maskLimit { nodes := nodes, worklist := item :: rest, ok := true }) ∧
      totalPot n k (approxStep n adj k maskLimit
        { nodes := nodes, worklist := item :: rest, ok := true }).worklist <
        totalPot n k (item :: rest) := by
  have hitem := hinv.2.items_inv item List.mem_cons_self
  have hW_eq : (finsetOfBits n item.boundary).card = 3 * k + 4 := by
    have := hitem.bound_card
    rw [length_indicesOfBits_eq_card] at hge
    omega
  obtain ⟨m, _, hch_eq⟩ := Option.bind_eq_some_iff.mp hfind
  obtain ⟨hunionLR, hcardL, hcardR, hcardS, hS_sub, hsideAdj, hsideTrue, hsideFalse⟩ :=
    tryMaskSep_sound hadj hch_eq
  obtain ⟨hwl', hpot_drop⟩ := branch2_worklistInv hinv.2 hW_eq hunionLR hcardL hcardR hcardS
    hS_sub hsideAdj hsideTrue hsideFalse
  let B := (List.range n).map fun x => item.boundary.getD x false || ch.result.sep.getD x false
  have hB_set : finsetOfBits n B = finsetOfBits n item.boundary ∪ finsetOfBits n ch.result.sep :=
    finsetOfBits_or n item.boundary ch.result.sep
  have hstep_eq : approxStep n adj k maskLimit
      { nodes := nodes, worklist := item :: rest, ok := true } =
      { nodes := nodes ++ [TreeBagNode.mk item.parentIdx (indicesOfBits n B)]
        worklist := branch2Children n nodes.length item ch ++ rest, ok := true } := by
    unfold approxStep branch2Children branch2Child
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hge, hfind, beq_true, beq_false]
    dsimp only [B]
    split_ifs <;> simp
  rw [hstep_eq]
  refine ⟨rfl, ⟨treePrefixInv_append hinv.1 hitem (hinv.2.disj_covered item List.mem_cons_self)
      ((hB_set ▸ Finset.card_union_le _ _).trans (by omega)) (hB_set ▸ Finset.subset_union_left)
      (hB_set ▸ Finset.union_subset Finset.subset_union_right hS_sub), hwl'⟩, ?_⟩
  rw [totalPot, List.map_append, List.sum_append, totalPot, List.map_cons, List.sum_cons]
  exact Nat.add_lt_add_right hpot_drop _

private theorem approxStep_sound {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : List Bool} (hadj : AdjEncodes G adj) {k maskLimit : ℕ} {st : ApproxState}
    (hok : st.ok = true) (hinv : ApproxInv G k st)
    (hok' : (approxStep n adj k maskLimit st).ok = true) :
    ApproxInv G k (approxStep n adj k maskLimit st) := by
  rcases st with ⟨nodes, wl, ok⟩
  simp only at hok
  subst hok
  cases wl with
  | nil => simpa [approxStep] using hinv
  | cons item rest =>
    by_cases hlt : (indicesOfBits n item.boundary).length < 3 * k + 4
    · exact (approxStep_branch1 hinv hlt).2.1
    · cases hfind : findBalancedSep n adj item.comp item.boundary
        (indicesOfBits n item.boundary) k maskLimit with
      | none =>
        have heq : approxStep n adj k maskLimit ⟨nodes, item :: rest, true⟩ =
            ⟨nodes, item :: rest, false⟩ := by
          unfold approxStep
          simp [hlt, hfind]
        rw [heq] at hok'
        simp at hok'
      | some ch => exact (approxStep_branch2 hadj hinv hlt hfind).2.1

private theorem exists_mask_testBit (m : ℕ) (p : ℕ → Bool) :
    ∃ mask < 2 ^ m, ∀ j < m, mask.testBit j = p j := by
  induction m with
  | zero => exact ⟨0, by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨mask, hlt, hbit⟩ := ih
    refine ⟨mask + 2 ^ m * (if p m then 1 else 0), ?_, fun j hj => ?_⟩
    · split_ifs <;> simp [Nat.pow_succ] <;> omega
    · rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlt]
      by_cases hjm : j < m
      · simp [hjm, hbit j hjm]
      · have hjm' : j - m = 0 := by omega
        have hjeq : j = m := by omega
        rw [ite_eq_right hjm, hjm', hjeq]
        cases p m <;> simp

/-- **Completeness of `findBalancedSep`:** when `G.treewidth ≤ k`, `|W| ≤ 3 * k + 4`, and
`2 ^ |W| ≤ maskLimit`, `findBalancedSep` finds a balanced small separator. -/
theorem findBalancedSep_complete {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj C W : List Bool} (hadj : AdjEncodes G adj) {k maskLimit : ℕ}
    (htw : G.treewidth ≤ k) (hW : (finsetOfBits n W).card ≤ 3 * k + 4)
    (hlim : 2 ^ (finsetOfBits n W).card ≤ maskLimit) :
    (findBalancedSep n adj C W (indicesOfBits n W) k maskLimit).isSome = true := by
  obtain ⟨S, W₁, W₂, hScard, hdisj, hunion, hW₁card, hW₂card, hsep⟩ :=
    exists_balanced_bipartition_separator htw hW
  set wVerts := indicesOfBits n W
  have hwlen : wVerts.length = (finsetOfBits n W).card := length_indicesOfBits_eq_card n W
  obtain ⟨m, hm_lt, hm_bit⟩ := exists_mask_testBit wVerts.length fun j =>
    if hv : wVerts.getD j 0 < n then decide ((⟨wVerts.getD j 0, hv⟩ : Fin n) ∈ W₁) else false
  have hm_side (v : Fin n) (hv : v ∈ finsetOfBits n W) :
      m.testBit (wVerts.idxOf v.val) = true ↔ v ∈ W₁ := by
    have hvmem : v.val ∈ wVerts := mem_indicesOfBits.mpr ⟨v.isLt, mem_finsetOfBits.mp hv⟩
    have hidx : wVerts.idxOf v.val < wVerts.length := List.idxOf_lt_length_iff.mpr hvmem
    rw [hm_bit _ hidx]
    simp only [List.getD_idxOf hvmem 0, v.isLt, ↓reduceDIte, decide_eq_true_eq]
  let W₁b := (List.range n).map fun v => W.getD v false && m.testBit (wVerts.idxOf v)
  let W₂b := (List.range n).map fun v => W.getD v false && !(m.testBit (wVerts.idxOf v))
  have hW₁_eq : finsetOfBits n W₁b = W₁ := by
    ext v
    simp only [mem_finsetOfBits, W₁b, List.getD_map_range _ false v.isLt, Bool.and_eq_true]
    exact ⟨fun ⟨hvW, hb⟩ => (hm_side v (mem_finsetOfBits.mpr hvW)).mp hb,
      fun hv1 => let hvW := hunion ▸ Finset.mem_union_left _ hv1
        ⟨mem_finsetOfBits.mp hvW, (hm_side v hvW).mpr hv1⟩⟩
  have hW₂_eq : finsetOfBits n W₂b = W₂ := by
    ext v
    simp only [mem_finsetOfBits, W₂b, List.getD_map_range _ false v.isLt, Bool.and_eq_true,
      Bool.not_eq_true']
    exact ⟨fun ⟨hvW, hb⟩ =>
        (Finset.mem_union.mp (hunion.symm ▸ mem_finsetOfBits.mpr hvW)).resolve_left
          fun h => Bool.false_ne_true (hb ▸ (hm_side v (mem_finsetOfBits.mpr hvW)).mpr h),
      fun hv2 => let hvW := hunion ▸ Finset.mem_union_right _ hv2
        ⟨mem_finsetOfBits.mp hvW, Bool.eq_false_iff.mpr fun h =>
          Finset.disjoint_right.mp hdisj hv2 ((hm_side v hvW).mp h)⟩⟩
  have hbal : (W₁b.count true ≤ 2 * k + 2 && W₂b.count true ≤ 2 * k + 2) = true := by
    rw [count_true_eq_card_finsetOfBits (n := n) (by simp [W₁b]),
      count_true_eq_card_finsetOfBits (n := n) (by simp [W₂b]), hW₁_eq, hW₂_eq]
    simp [hW₁card, hW₂card]
  have hsepSome := boundedMinSeparator_complete hadj hScard (Y := S)
      (Z := (List.range n).map fun v => !(C.getD v false || W.getD v false))
      (A := W₁b) (B := W₂b) <| by
    have hA : {v : Fin n | W₁b.getD v.val false = true} = (W₁ : Set (Fin n)) := by
      ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, ← mem_finsetOfBits, hW₁_eq]
    have hB : {v : Fin n | W₂b.getD v.val false = true} = (W₂ : Set (Fin n)) := by
      ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, ← mem_finsetOfBits, hW₂_eq]
    rw [hA, hB]
    exact hsep.mono Set.subset_union_right
  have htrySome : (tryMaskSep n adj C W wVerts k m).isSome = true := by
    unfold tryMaskSep
    change (if W₁b.count true ≤ 2 * k + 2 && W₂b.count true ≤ 2 * k + 2 then
      (boundedMinSeparator n adj _ W₁b W₂b (k + 1)).map _ else none).isSome = true
    rw [ite_eq_left hbal, Option.isSome_map]
    exact hsepSome
  obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := fun m' => (tryMaskSep n adj C W wVerts k m').isSome).mpr
      ⟨m, (List.mem_range (n := maskLimit)).mpr ((hwlen ▸ hm_lt).trans_le hlim), htrySome⟩)
  rw [findBalancedSep, hm', Option.bind_some]
  exact List.find?_some (p := fun m' => (tryMaskSep n adj C W wVerts k m').isSome) hm'

/-- **Soundness of `twApproxWithBudget`:** for ANY bipartition budget `maskLimit`, whenever
`twApproxWithBudget n adj k maskLimit = some R` and `adj` encodes `G`, `R` is a valid flat rooted
tree decomposition of `G` of width at most `4 * k + 4` and at most `2 * n + 1` nodes. -/
theorem twApproxWithBudget_sound {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : List Bool} (hadj : AdjEncodes G adj) {k maskLimit : ℕ} {R : RootedTreeList}
    (hR : twApproxWithBudget n adj k maskLimit = some R) :
    R.Valid G ∧ R.width ≤ 4 * k + 4 ∧ R.nodes.length ≤ 2 * n + 1 := by
  have hfold : ∀ t,
      ((List.range t).foldl (fun st _ => approxStep n adj k maskLimit st) (approxInit n)).ok =
        true →
      ApproxInv G k
        ((List.range t).foldl (fun st _ => approxStep n adj k maskLimit st) (approxInit n)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact approxInv_init G k
    | succ t ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      intro hok'
      set prev := (List.range t).foldl (fun st _ => approxStep n adj k maskLimit st) (approxInit n)
      have hok_prev : prev.ok = true := by
        by_contra h
        have hf : prev.ok = false := Bool.eq_false_iff.mpr h
        have hstay : approxStep n adj k maskLimit prev = prev := by
          unfold approxStep
          simp [hf]
        rw [hstay, hf] at hok'
        simp at hok'
      exact approxStep_sound hadj hok_prev (ih hok_prev) hok'
  unfold twApproxWithBudget at hR
  dsimp only at hR
  split_ifs at hR with hcond
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at hcond
    obtain rfl := Option.some.inj hR
    obtain ⟨htree, hwl⟩ := hfold (2 * n) hcond.1
    have hcov_all (v : Fin n) : v ∈ coveredVerts n _ :=
      (hwl.cover_all v).resolve_right (by simp [hcond.2])
    have hne : 0 < ((List.range (2 * n)).foldl (fun st _ => approxStep n adj k maskLimit st)
        (approxInit n)).nodes.length := by
      by_cases hn : n = 0
      · subst hn
        simp [approxInit]
      · obtain ⟨_, hi, _⟩ := mem_coveredVerts.mp (hcov_all ⟨0, Nat.pos_of_ne_zero hn⟩)
        omega
    refine ⟨⟨hne, htree.parent_zero hne, htree.parent_lt, htree.bag_nodup, htree.bag_lt,
      fun v => mem_coveredVerts.mp (hcov_all v),
      fun u v huv => htree.edges_covered huv (hcov_all u) (hcov_all v), htree.top_unique⟩, ?_,
      by
        dsimp only
        have := hwl.pot_bound
        omega⟩
    rw [RootedTreeList.width_le_iff]
    intro nd hnd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnd
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using htree.bag_card i hi

/-- **Completeness of `twApproxWithBudget`:** if `G.treewidth ≤ k` and
`2 ^ (3 * k + 4) ≤ maskLimit`, then `twApproxWithBudget n adj k maskLimit` succeeds. -/
theorem twApproxWithBudget_complete {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : List Bool} (hadj : AdjEncodes G adj) {k maskLimit : ℕ}
    (htw : G.treewidth ≤ k) (hlim : 2 ^ (3 * k + 4) ≤ maskLimit) :
    (twApproxWithBudget n adj k maskLimit).isSome = true := by
  have hfold : ∀ t,
      let st := (List.range t).foldl (fun st _ => approxStep n adj k maskLimit st) (approxInit n)
      st.ok = true ∧ ApproxInv G k st ∧ totalPot n k st.worklist ≤ 2 * n - t := by
    intro t
    induction t with
    | zero =>
      refine ⟨by
          unfold approxInit
          split_ifs <;> rfl,
        approxInv_init G k, ?_⟩
      unfold approxInit
      split_ifs with hn
      · simp [totalPot]
      · have hc : finsetOfBits n (List.replicate n true) = Finset.univ :=
          Finset.ext fun v => by simp [List.getD_eq_getElem?_getD, v.isLt]
        have hb : finsetOfBits n (List.replicate n false) = ∅ :=
          Finset.ext fun v => by simp [List.getD_eq_getElem?_getD, v.isLt]
        simp [totalPot, itemPot, hc, hb]
    | succ t ih =>
      obtain ⟨hok, hinv, hpot⟩ := ih
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range t).foldl (fun st _ => approxStep n adj k maskLimit st) (approxInit n)
      rcases hprev : prev with ⟨nodes, wl, ok⟩
      simp only [hprev] at hok hinv hpot
      subst hok
      cases wl with
      | nil =>
        rw [show approxStep n adj k maskLimit ⟨nodes, [], true⟩ = ⟨nodes, [], true⟩ by
          simp [approxStep]]
        exact ⟨rfl, hinv, by simp [totalPot]⟩
      | cons item rest =>
        by_cases hlt : (indicesOfBits n item.boundary).length < 3 * k + 4
        · obtain ⟨hok', hinv', hdrop⟩ := approxStep_branch1 (adj := adj) (maskLimit := maskLimit)
            hinv hlt
          exact ⟨hok', hinv', by omega⟩
        · have hW := (hinv.2.items_inv item List.mem_cons_self).bound_card
          obtain ⟨ch, hch⟩ := Option.isSome_iff_exists.mp
            (findBalancedSep_complete hadj htw hW
              ((Nat.pow_le_pow_right (by omega) hW).trans hlim))
          obtain ⟨hok', hinv', hdrop⟩ := approxStep_branch2 hadj hinv hlt hch
          exact ⟨hok', hinv', by omega⟩
  obtain ⟨hok, hinv, hpot⟩ := hfold (2 * n)
  unfold twApproxWithBudget
  dsimp only
  have hwl : ((List.range (2 * n)).foldl (fun st _ => approxStep n adj k maskLimit st)
      (approxInit n)).worklist = [] := by
    cases h : ((List.range (2 * n)).foldl (fun st _ => approxStep n adj k maskLimit st)
        (approxInit n)).worklist with
    | nil => rfl
    | cons item rest =>
      have hpos := Finset.Nonempty.card_pos
        (hinv.2.items_inv item (h ▸ List.mem_cons_self)).comp_nonempty
      have : 2 ≤ totalPot n k (item :: rest) := by
        simp only [totalPot, List.map_cons, List.sum_cons, itemPot]
        omega
      rw [h] at hpot
      omega
  simp [hok, hwl]

/-- **Soundness of `twApprox`:** whenever `twApprox G k = some R`, `R` is a valid flat rooted tree
decomposition of `G` with width at most `4 * k + 4` and at most `2 * n + 1` nodes. -/
theorem twApprox_sound {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {k : ℕ}
    {R : RootedTreeList} (hR : twApprox G k = some R) :
    R.Valid G ∧ R.width ≤ 4 * k + 4 ∧ R.nodes.length ≤ 2 * n + 1 :=
  twApproxWithBudget_sound (adjEncodes_graphAdjBits G) hR

/-- **Completeness of `twApprox`:** whenever `G.treewidth ≤ k`, `twApprox G k` returns `some R`. -/
theorem twApprox_complete {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {k : ℕ}
    (htw : G.treewidth ≤ k) : (twApprox G k).isSome = true :=
  twApproxWithBudget_complete (adjEncodes_graphAdjBits G) htw le_rfl

end ApproxCorrectness

/-! ### Section 5: Non-vacuity and boundary witnesses -/

/-- Boundary witness: empty graph on `Fin 0` succeeds at `k = 0` with 1 empty bag. -/
private example :
    twApprox (⊥ : SimpleGraph (Fin 0)) 0 = some { nodes := [{ parent := 0, bag := [] }] } := by
  decide

/-- Boundary witness: 3-vertex edgeless graph succeeds at `k = 0` with width at most `4`. -/
private example :
    ∃ R, twApprox (⊥ : SimpleGraph (Fin 3)) 0 = some R ∧ R.width ≤ 4 ∧ R.nodes.length ≤ 7 := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp
    (twApprox_complete (G := (⊥ : SimpleGraph (Fin 3))) (k := 0) (by rw [treewidth_bot]))
  obtain ⟨_, hw, hlen⟩ := twApprox_sound hR
  exact ⟨R, hR, hw, hlen⟩

/-- Boundary witness: complete graph `K_4` succeeds at `k = 3` (`treewidth K_4 = 3`). -/
private example :
    ∃ R, twApprox (⊤ : SimpleGraph (Fin 4)) 3 = some R ∧ R.Valid (⊤ : SimpleGraph (Fin 4)) ∧
      R.width ≤ 16 := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp
    (twApprox_complete (G := (⊤ : SimpleGraph (Fin 4))) (k := 3) (by simp [treewidth_top]))
  obtain ⟨hval, hw, _⟩ := twApprox_sound hR
  exact ⟨R, hR, hval, hw⟩

end Cslib.Algorithms.Lean.TreeDecomposition
