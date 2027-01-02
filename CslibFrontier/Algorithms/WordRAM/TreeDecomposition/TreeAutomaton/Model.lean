/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Basic
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Data.List.GetD

/-!
# Serialized binary tree-automaton model and post-order tree encoding

This module defines the pure serialized data model, post-order binary ranked-tree encoding,
explicit bottom-up state evaluation semantics, and logarithmic word-width and linear step
envelopes for bottom-up binary deterministic finite tree automaton (DFTA) evaluation on a Word-RAM.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.BinaryTreeNode`: 4-word post-order tree node
  descriptor (`arity`, `sym`, `left`, `right`) with `BinaryTreeNode.encode`,
  `BinaryTreeNode.Valid`, and `encodeBinaryTreeNodes`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.BinarySymbolEnum`: per-arity finite enumeration of
  symbols in a ranked alphabet of maximal rank at most `2`, with `BinarySymbolEnum.symIdx`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.binaryNodesOfRTreeAux`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.binaryNodesOfRTree`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.encodeBinaryRTreeAux`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.encodeBinaryRTree`: 4-word-per-node post-order
  serialization of `Cslib.Automata.Tree.RTree`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.BinaryDFTAInstance`: serialized flat binary DFTA and
  post-order tree instance with `BinaryDFTAInstance.numNodes`, `BinaryDFTAInstance.Valid`,
  `BinaryDFTAInstance.encode`, `BinaryDFTAInstance.evalNode`, `BinaryDFTAInstance.evalPrefix`,
  `BinaryDFTAInstance.evalStates`, `BinaryDFTAInstance.result`, `BinaryDFTAInstance.wordBound`,
  `BinaryDFTAInstance.stepBound`, and `BinaryDFTAInstance.ofTreeAutomaton`.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.length_encodeBinaryRTree`:
  `(encodeBinaryRTree symIdx t).length = 4 * t.size` for ranked alphabets with `A.maxRank ≤ 2`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.BinaryDFTAInstance.evalStates_getD_step`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.BinaryDFTAInstance.evalStates_lt`: bottom-up
  recurrence and state-range invariant for valid instances.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.BinaryDFTAInstance.wordBound_le`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.BinaryDFTAInstance.mem_encode_le_wordBound`:
  logarithmic word-width envelope `O(numNodes + numSym0 + numSym1 * Q + numSym2 * Q ^ 2 + Q)`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.BinaryDFTAInstance.valid_ofTreeAutomaton`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.BinaryDFTAInstance.result_ofTreeAutomaton`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.BinaryDFTAInstance.result_ofTreeAutomaton_eq_one_iff`:
  exact evaluation agreement between `BinaryDFTAInstance.ofTreeAutomaton` and
  `Cslib.Automata.Tree.TreeAutomaton.language`.

## References

* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, M. Tommasi,
  *Tree Automata Techniques and Applications*][ComonEtAl2008]
* [J. W. Thatcher, J. B. Wright, *Generalized finite automata theory with an application to a
  decision problem of second-order logic*][ThatcherWright1968]
* B. Courcelle and J. Engelfriet, *Graph Structure and Monadic Second-Order Logic: A
  Language-Theoretic Approach* (Cambridge University Press, 2012), Theorem 6.3(1).
* Builds directly on the ranked tree and bottom-up tree automaton definitions in
  `CslibFrontier/Computability/Automata/Tree/Basic.lean` (Edward Lockhart).
-/

public section

universe u

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open Cslib.Automata.Tree

/-! ### Post-order binary tree nodes and 4-word serialization -/

/-- A single node in a post-order serialized binary ranked tree. -/
structure BinaryTreeNode where
  /-- Arity of the node (`0`, `1`, or `2`). -/
  arity : ℕ
  /-- Per-arity symbol index (`< numSym0`, `< numSym1`, or `< numSym2`). -/
  sym : ℕ
  /-- Post-order index of the first child (`0` when `arity = 0`). -/
  left : ℕ
  /-- Post-order index of the second child (`0` when `arity ≤ 1`). -/
  right : ℕ
  deriving DecidableEq, Repr

namespace BinaryTreeNode

/-- Flat 4-word encoding `[arity, sym, left, right]` of a `BinaryTreeNode`. -/
@[expose] def encode (node : BinaryTreeNode) : List ℕ :=
  [node.arity, node.sym, node.left, node.right]

/-- Every serialized `BinaryTreeNode` occupies exactly `4` machine words. -/
@[simp]
theorem length_encode (node : BinaryTreeNode) : node.encode.length = 4 := rfl

/-- Post-order well-formedness of a node appearing at index `idx` relative to per-arity symbol
counts `numSym0`, `numSym1`, `numSym2`: arity is in `{0, 1, 2}`, its symbol index is in range,
active child pointers strictly precede `idx`, and unused child pointers are `0`. -/
@[expose] def Valid (numSym0 numSym1 numSym2 idx : ℕ) (node : BinaryTreeNode) : Prop :=
  (node.arity = 0 ∧ node.sym < numSym0 ∧ node.left = 0 ∧ node.right = 0) ∨
  (node.arity = 1 ∧ node.sym < numSym1 ∧ node.left < idx ∧ node.right = 0) ∨
  (node.arity = 2 ∧ node.sym < numSym2 ∧ node.left < idx ∧ node.right < idx)

/-- Every valid `BinaryTreeNode` has arity at most `2`. -/
theorem Valid.arity_le_two {n0 n1 n2 idx : ℕ} {node : BinaryTreeNode}
    (h : node.Valid n0 n1 n2 idx) : node.arity ≤ 2 := by
  rcases h with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨h2, -⟩ <;> omega

/-- Every word in a valid node's 4-word encoding is bounded by the symbol counts, `idx`, and `2`. -/
theorem Valid.mem_encode_le {n0 n1 n2 idx : ℕ} {node : BinaryTreeNode}
    (h : node.Valid n0 n1 n2 idx) :
    ∀ x ∈ node.encode, x ≤ max 2 (max n0 (max n1 (max n2 idx))) := by
  intro x hx
  simp only [encode, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases h with ⟨h0, hs, hl, hr⟩ | ⟨h1, hs, hl, hr⟩ | ⟨h2, hs, hl, hr⟩ <;>
    rcases hx with rfl | rfl | rfl | rfl <;> omega

end BinaryTreeNode

/-- Flat 4-word-per-node serialization of a post-order list of `BinaryTreeNode`s. -/
@[expose] def encodeBinaryTreeNodes (nodes : List BinaryTreeNode) : List ℕ :=
  nodes.flatMap BinaryTreeNode.encode

/-- Serializing the empty node list yields the empty word list. -/
@[simp, scoped grind =]
theorem encodeBinaryTreeNodes_nil : encodeBinaryTreeNodes [] = [] := rfl

/-- Serializing `node :: rest` prepends the four words of `node`. -/
@[simp, scoped grind =]
theorem encodeBinaryTreeNodes_cons (node : BinaryTreeNode) (rest : List BinaryTreeNode) :
    encodeBinaryTreeNodes (node :: rest) =
      node.arity :: node.sym :: node.left :: node.right :: encodeBinaryTreeNodes rest := rfl

/-- `encodeBinaryTreeNodes` distributes over list concatenation. -/
@[simp, scoped grind =]
theorem encodeBinaryTreeNodes_append (xs ys : List BinaryTreeNode) :
    encodeBinaryTreeNodes (xs ++ ys) = encodeBinaryTreeNodes xs ++ encodeBinaryTreeNodes ys :=
  List.flatMap_append

/-- `encodeBinaryTreeNodes nodes` has length `4 * nodes.length`. -/
@[simp, scoped grind =]
theorem length_encodeBinaryTreeNodes (nodes : List BinaryTreeNode) :
    (encodeBinaryTreeNodes nodes).length = 4 * nodes.length := by
  induction nodes with
  | nil => rfl
  | cons _ _ ih =>
    simp only [encodeBinaryTreeNodes_cons, List.length_cons, ih]
    omega

/-- Reading word `4 * i + off` (`off < 4`) of `encodeBinaryTreeNodes nodes` retrieves word `off`
of `nodes[i].encode`. -/
theorem encodeBinaryTreeNodes_getElem (nodes : List BinaryTreeNode) {i off : ℕ}
    (hi : i < nodes.length) (hoff : off < 4) :
    (encodeBinaryTreeNodes nodes)[4 * i + off]'(by
      rw [length_encodeBinaryTreeNodes]
      omega) =
      nodes[i].encode[off]'(by
        rw [BinaryTreeNode.length_encode]
        exact hoff) := by
  induction nodes generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons hd tl ih =>
    cases i with
    | zero =>
      rcases (show off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 by omega) with
        rfl | rfl | rfl | rfl <;> rfl
    | succ i =>
      have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
      have hidx : 4 * (i + 1) + off = (4 * i + off) + 4 := by omega
      simp only [encodeBinaryTreeNodes_cons, hidx, List.getElem_cons_succ]
      exact ih hi'

/-! ### Finite symbol enumerations and post-order serialization of `RTree` -/

/-- Per-arity finite enumeration of symbols in a ranked alphabet `A` of maximal rank at most `2`. -/
structure BinarySymbolEnum (A : RankedAlphabet.{u}) where
  /-- Number of rank-`0` symbols. -/
  numSym0 : ℕ
  /-- Number of rank-`1` symbols. -/
  numSym1 : ℕ
  /-- Number of rank-`2` symbols. -/
  numSym2 : ℕ
  /-- Equivalence between rank-`0` symbols and `Fin numSym0`. -/
  equiv0 : { f : A.Symbol // A.rank f = 0 } ≃ Fin numSym0
  /-- Equivalence between rank-`1` symbols and `Fin numSym1`. -/
  equiv1 : { f : A.Symbol // A.rank f = 1 } ≃ Fin numSym1
  /-- Equivalence between rank-`2` symbols and `Fin numSym2`. -/
  equiv2 : { f : A.Symbol // A.rank f = 2 } ≃ Fin numSym2

namespace BinarySymbolEnum

/-- Map a symbol `f : A.Symbol` of rank at most `2` to its per-arity index. -/
@[expose] def symIdx {A : RankedAlphabet.{u}} (E : BinarySymbolEnum A) (f : A.Symbol) : ℕ :=
  if h0 : A.rank f = 0 then (E.equiv0 ⟨f, h0⟩).val
  else if h1 : A.rank f = 1 then (E.equiv1 ⟨f, h1⟩).val
  else if h2 : A.rank f = 2 then (E.equiv2 ⟨f, h2⟩).val
  else 0

/-- For a rank-`0` symbol `f`, `E.symIdx f` equals `(E.equiv0 ⟨f, h0⟩).val`. -/
@[simp]
theorem symIdx_of_rank_zero {A : RankedAlphabet.{u}} (E : BinarySymbolEnum A) {f : A.Symbol}
    (h0 : A.rank f = 0) : E.symIdx f = (E.equiv0 ⟨f, h0⟩).val := by
  simp [symIdx, h0]

/-- For a rank-`1` symbol `f`, `E.symIdx f` equals `(E.equiv1 ⟨f, h1⟩).val`. -/
@[simp]
theorem symIdx_of_rank_one {A : RankedAlphabet.{u}} (E : BinarySymbolEnum A) {f : A.Symbol}
    (h1 : A.rank f = 1) : E.symIdx f = (E.equiv1 ⟨f, h1⟩).val := by
  simp [symIdx, h1]

/-- For a rank-`2` symbol `f`, `E.symIdx f` equals `(E.equiv2 ⟨f, h2⟩).val`. -/
@[simp]
theorem symIdx_of_rank_two {A : RankedAlphabet.{u}} (E : BinarySymbolEnum A) {f : A.Symbol}
    (h2 : A.rank f = 2) : E.symIdx f = (E.equiv2 ⟨f, h2⟩).val := by
  simp [symIdx, h2]

/-- Every finite ranked alphabet admits a `BinarySymbolEnum`. -/
theorem nonempty (A : RankedAlphabet.{u}) : Nonempty (BinarySymbolEnum A) := by
  classical
  exact ⟨{
    numSym0 := Fintype.card { f : A.Symbol // A.rank f = 0 }
    numSym1 := Fintype.card { f : A.Symbol // A.rank f = 1 }
    numSym2 := Fintype.card { f : A.Symbol // A.rank f = 2 }
    equiv0 := Fintype.equivFin _
    equiv1 := Fintype.equivFin _
    equiv2 := Fintype.equivFin _
  }⟩

end BinarySymbolEnum

private theorem sum_fin_eq_zero {n : ℕ} (hn : n = 0) (f : Fin n → ℕ) : ∑ i : Fin n, f i = 0 := by
  subst hn
  simp

private theorem sum_fin_eq_one {n : ℕ} (hn : n = 1) (f : Fin n → ℕ) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ := by
  subst hn
  simp

private theorem sum_fin_eq_two {n : ℕ} (hn : n = 2) (f : Fin n → ℕ) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn
  simp [Fin.sum_univ_two]

/-- Post-order list of `BinaryTreeNode` descriptors for `t : RTree A` starting at node index
`offset`, using symbol index map `symIdx : A.Symbol → ℕ` (intended for `A.maxRank ≤ 2`). -/
@[expose] def binaryNodesOfRTreeAux {A : RankedAlphabet.{u}} (symIdx : A.Symbol → ℕ) :
    ℕ → RTree A → List BinaryTreeNode
  | offset, .node f children =>
    if h0 : A.rank f = 0 then
      [⟨0, symIdx f, 0, 0⟩]
    else if h1 : A.rank f = 1 then
      let c0 := children ⟨0, by omega⟩
      binaryNodesOfRTreeAux symIdx offset c0 ++
        [⟨1, symIdx f, offset + c0.size - 1, 0⟩]
    else if h2 : A.rank f = 2 then
      let c0 := children ⟨0, by omega⟩
      let c1 := children ⟨1, by omega⟩
      binaryNodesOfRTreeAux symIdx offset c0 ++
        binaryNodesOfRTreeAux symIdx (offset + c0.size) c1 ++
        [⟨2, symIdx f, offset + c0.size - 1, offset + c0.size + c1.size - 1⟩]
    else
      [⟨0, symIdx f, 0, 0⟩]

/-- Unfolding `binaryNodesOfRTreeAux` at a rank-`0` node. -/
theorem binaryNodesOfRTreeAux_of_rank_zero {A : RankedAlphabet.{u}} (symIdx : A.Symbol → ℕ)
    (offset : ℕ) {f : A.Symbol} (h0 : A.rank f = 0) (children : Fin (A.rank f) → RTree A) :
    binaryNodesOfRTreeAux symIdx offset (.node f children) = [⟨0, symIdx f, 0, 0⟩] := by
  rw [binaryNodesOfRTreeAux, dite_eq_left h0]

/-- Unfolding `binaryNodesOfRTreeAux` at a rank-`1` node. -/
theorem binaryNodesOfRTreeAux_of_rank_one {A : RankedAlphabet.{u}} (symIdx : A.Symbol → ℕ)
    (offset : ℕ) {f : A.Symbol} (h1 : A.rank f = 1) (children : Fin (A.rank f) → RTree A) :
    let c0 := children ⟨0, by omega⟩
    binaryNodesOfRTreeAux symIdx offset (.node f children) =
      binaryNodesOfRTreeAux symIdx offset c0 ++ [⟨1, symIdx f, offset + c0.size - 1, 0⟩] := by
  rw [binaryNodesOfRTreeAux, dite_eq_right (by omega), dite_eq_left h1]

/-- Unfolding `binaryNodesOfRTreeAux` at a rank-`2` node. -/
theorem binaryNodesOfRTreeAux_of_rank_two {A : RankedAlphabet.{u}} (symIdx : A.Symbol → ℕ)
    (offset : ℕ) {f : A.Symbol} (h2 : A.rank f = 2) (children : Fin (A.rank f) → RTree A) :
    let c0 := children ⟨0, by omega⟩
    let c1 := children ⟨1, by omega⟩
    binaryNodesOfRTreeAux symIdx offset (.node f children) =
      binaryNodesOfRTreeAux symIdx offset c0 ++
        binaryNodesOfRTreeAux symIdx (offset + c0.size) c1 ++
        [⟨2, symIdx f, offset + c0.size - 1, offset + c0.size + c1.size - 1⟩] := by
  rw [binaryNodesOfRTreeAux, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h2]

/-- Post-order list of `BinaryTreeNode` descriptors for `t : RTree A` rooted at `t.size - 1`. -/
@[expose] def binaryNodesOfRTree {A : RankedAlphabet.{u}} (symIdx : A.Symbol → ℕ)
    (t : RTree A) : List BinaryTreeNode :=
  binaryNodesOfRTreeAux symIdx 0 t

/-- Post-order 4-word-per-node serialization of `t : RTree A` starting at node index `offset`. -/
@[expose] def encodeBinaryRTreeAux {A : RankedAlphabet.{u}} (symIdx : A.Symbol → ℕ)
    (offset : ℕ) (t : RTree A) : List ℕ :=
  encodeBinaryTreeNodes (binaryNodesOfRTreeAux symIdx offset t)

/-- Post-order 4-word-per-node serialization of `t : RTree A` rooted at `t.size - 1`. -/
@[expose] def encodeBinaryRTree {A : RankedAlphabet.{u}} (symIdx : A.Symbol → ℕ)
    (t : RTree A) : List ℕ :=
  encodeBinaryRTreeAux symIdx 0 t

/-- When `A.maxRank ≤ 2`, `binaryNodesOfRTreeAux symIdx offset t` has length `t.size`. -/
theorem length_binaryNodesOfRTreeAux {A : RankedAlphabet.{u}} (hmax : A.maxRank ≤ 2)
    (symIdx : A.Symbol → ℕ) (offset : ℕ) (t : RTree A) :
    (binaryNodesOfRTreeAux symIdx offset t).length = t.size := by
  induction t generalizing offset with
  | node f children ih =>
    have hrf : A.rank f ≤ 2 := (A.rank_le_maxRank f).trans hmax
    rcases (show A.rank f = 0 ∨ A.rank f = 1 ∨ A.rank f = 2 by omega) with h0 | h1 | h2
    · rw [binaryNodesOfRTreeAux_of_rank_zero symIdx offset h0, RTree.size_node,
        sum_fin_eq_zero h0]
      rfl
    · rw [binaryNodesOfRTreeAux_of_rank_one symIdx offset h1, RTree.size_node,
        sum_fin_eq_one h1, List.length_append, List.length_singleton, ih]
      omega
    · rw [binaryNodesOfRTreeAux_of_rank_two symIdx offset h2, RTree.size_node,
        sum_fin_eq_two h2, List.length_append, List.length_append, List.length_singleton, ih, ih]
      omega

/-- When `A.maxRank ≤ 2`, `binaryNodesOfRTree symIdx t` has length `t.size`. -/
theorem length_binaryNodesOfRTree {A : RankedAlphabet.{u}} (hmax : A.maxRank ≤ 2)
    (symIdx : A.Symbol → ℕ) (t : RTree A) :
    (binaryNodesOfRTree symIdx t).length = t.size :=
  length_binaryNodesOfRTreeAux hmax symIdx 0 t

/-- When `A.maxRank ≤ 2`, `encodeBinaryRTreeAux symIdx offset t` has length `4 * t.size`. -/
theorem length_encodeBinaryRTreeAux {A : RankedAlphabet.{u}} (hmax : A.maxRank ≤ 2)
    (symIdx : A.Symbol → ℕ) (offset : ℕ) (t : RTree A) :
    (encodeBinaryRTreeAux symIdx offset t).length = 4 * t.size := by
  rw [encodeBinaryRTreeAux, length_encodeBinaryTreeNodes, length_binaryNodesOfRTreeAux hmax]

/-- When `A.maxRank ≤ 2`, `encodeBinaryRTree symIdx t` has length `4 * t.size`. -/
theorem length_encodeBinaryRTree {A : RankedAlphabet.{u}} (hmax : A.maxRank ≤ 2)
    (symIdx : A.Symbol → ℕ) (t : RTree A) :
    (encodeBinaryRTree symIdx t).length = 4 * t.size :=
  length_encodeBinaryRTreeAux hmax symIdx 0 t

/-- Predicate stating that `xs` occurs contiguously inside `nodes` starting at `offset`. -/
private def SliceAt (nodes : List BinaryTreeNode) (offset : ℕ)
    (xs : List BinaryTreeNode) : Prop :=
  offset + xs.length ≤ nodes.length ∧
    ∀ (j : ℕ) (hj : j < xs.length), nodes[offset + j]? = some xs[j]

private theorem SliceAt.left {nodes xs ys : List BinaryTreeNode} {offset : ℕ}
    (h : SliceAt nodes offset (xs ++ ys)) : SliceAt nodes offset xs := by
  have h1 := h.1
  rw [List.length_append] at h1
  refine ⟨by omega, fun j hj => ?_⟩
  have hlt : j < (xs ++ ys).length := by
    rw [List.length_append]
    omega
  simpa only [List.getElem_append_left hj] using h.2 j hlt

private theorem SliceAt.right {nodes xs ys : List BinaryTreeNode} {offset : ℕ}
    (h : SliceAt nodes offset (xs ++ ys)) : SliceAt nodes (offset + xs.length) ys := by
  have h1 := h.1
  rw [List.length_append] at h1
  refine ⟨by omega, fun j hj => ?_⟩
  have hlt : xs.length + j < (xs ++ ys).length := by
    rw [List.length_append]
    omega
  have hget := h.2 (xs.length + j) hlt
  rw [← Nat.add_assoc] at hget
  simpa only [List.getElem_append_right (Nat.le_add_right xs.length j),
    Nat.add_sub_cancel_left] using hget

private theorem SliceAt.singleton {nodes : List BinaryTreeNode} {offset : ℕ} {x : BinaryTreeNode}
    (h : SliceAt nodes offset [x]) :
    offset < nodes.length ∧ nodes[offset]'(by
      have h1 := h.1
      simp only [List.length_singleton] at h1
      omega) = x := by
  have hlt : offset < nodes.length := by
    have := h.1
    simp only [List.length_singleton] at this
    omega
  have h0 := h.2 0 Nat.zero_lt_one
  rw [Nat.add_zero, List.getElem?_eq_getElem hlt, Option.some.injEq] at h0
  exact ⟨hlt, h0⟩

private theorem getElem_append_valid {xs ys : List BinaryTreeNode} {n0 n1 n2 offset i : ℕ}
    (hi : i < (xs ++ ys).length)
    (hxs : ∀ (j : ℕ) (hj : j < xs.length), xs[j].Valid n0 n1 n2 (offset + j))
    (hys : ∀ (j : ℕ) (hj : j < ys.length), ys[j].Valid n0 n1 n2 (offset + xs.length + j)) :
    (xs ++ ys)[i].Valid n0 n1 n2 (offset + i) := by
  by_cases hlt : i < xs.length
  · rw [List.getElem_append_left hlt]
    exact hxs i hlt
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
    have hj : i - xs.length < ys.length := by
      rw [List.length_append] at hi
      omega
    have hadd : offset + xs.length + (i - xs.length) = offset + i := by omega
    simpa only [hadd] using hys (i - xs.length) hj

private theorem singleton_valid_of {x : BinaryTreeNode} {n0 n1 n2 offset : ℕ}
    (hx : x.Valid n0 n1 n2 offset) :
    ∀ (j : ℕ) (hj : j < [x].length), [x][j].Valid n0 n1 n2 (offset + j) := by
  intro j hj
  have hj0 : j = 0 := by
    simp only [List.length_singleton] at hj
    omega
  subst hj0
  simpa only [Nat.add_zero, List.getElem_singleton] using hx

/-- Every node emitted by `binaryNodesOfRTreeAux E.symIdx offset t` at relative index `i` is
valid at global post-order index `offset + i`. -/
theorem binaryNodesOfRTreeAux_valid {A : RankedAlphabet.{u}} (hmax : A.maxRank ≤ 2)
    (E : BinarySymbolEnum A) (offset : ℕ) (t : RTree A) :
    ∀ (i : ℕ) (hi : i < (binaryNodesOfRTreeAux E.symIdx offset t).length),
      (binaryNodesOfRTreeAux E.symIdx offset t)[i].Valid
        E.numSym0 E.numSym1 E.numSym2 (offset + i) := by
  induction t generalizing offset with
  | node f children ih =>
    have hrf : A.rank f ≤ 2 := (A.rank_le_maxRank f).trans hmax
    rcases (show A.rank f = 0 ∨ A.rank f = 1 ∨ A.rank f = 2 by omega) with h0 | h1 | h2
    · intro i hi
      simp only [binaryNodesOfRTreeAux_of_rank_zero E.symIdx offset h0] at hi ⊢
      exact singleton_valid_of (Or.inl ⟨rfl, by simp [h0], rfl, rfl⟩) i hi
    · intro i hi
      simp only [binaryNodesOfRTreeAux_of_rank_one E.symIdx offset h1] at hi ⊢
      have hlen0 := length_binaryNodesOfRTreeAux hmax E.symIdx offset (children ⟨0, by omega⟩)
      have hp0 := (children ⟨0, by omega⟩).size_pos
      refine getElem_append_valid hi (ih ⟨0, by omega⟩ offset) (singleton_valid_of ?_)
      rw [hlen0]
      exact Or.inr (Or.inl ⟨rfl, by simp [h1], by
        dsimp only
        omega, rfl⟩)
    · intro i hi
      simp only [binaryNodesOfRTreeAux_of_rank_two E.symIdx offset h2] at hi ⊢
      have hlen0 := length_binaryNodesOfRTreeAux hmax E.symIdx offset (children ⟨0, by omega⟩)
      have hlen1 := length_binaryNodesOfRTreeAux hmax E.symIdx
        (offset + (children ⟨0, by omega⟩).size) (children ⟨1, by omega⟩)
      have hp0 := (children ⟨0, by omega⟩).size_pos
      have hp1 := (children ⟨1, by omega⟩).size_pos
      refine getElem_append_valid hi (fun j hj => getElem_append_valid hj
        (ih ⟨0, by omega⟩ offset) (by simpa only [hlen0] using ih ⟨1, by omega⟩ _))
        (singleton_valid_of ?_)
      rw [List.length_append, hlen0, hlen1]
      refine Or.inr (Or.inr ⟨rfl, by simp [h2], ?_, ?_⟩)
      · dsimp only
        omega
      · dsimp only
        omega

/-! ### Serialized binary DFTA instance, pure evaluation, and word/step envelopes -/

/-- Flat word-serializable instance pairing a bottom-up deterministic binary tree automaton
(`delta0`, `delta1`, `delta2`, `accept`) with a post-order binary ranked tree (`nodes`). -/
structure BinaryDFTAInstance where
  /-- Number of automaton states `Q`. -/
  numStates : ℕ
  /-- Number of rank-`0` symbols. -/
  numSym0 : ℕ
  /-- Number of rank-`1` symbols. -/
  numSym1 : ℕ
  /-- Number of rank-`2` symbols. -/
  numSym2 : ℕ
  /-- Flat rank-`0` transition table of length `numSym0`: `delta0[sym]`. -/
  delta0 : List ℕ
  /-- Flat rank-`1` transition table of length `numSym1 * numStates`:
  `delta1[sym * numStates + s0]`. -/
  delta1 : List ℕ
  /-- Flat rank-`2` transition table of length `numSym2 * numStates * numStates`:
  `delta2[(sym * numStates + s0) * numStates + s1]`. -/
  delta2 : List ℕ
  /-- Accepting-state flags of length `numStates`. -/
  accept : List Bool
  /-- Post-order list of binary tree nodes (root at index `numNodes - 1`). -/
  nodes : List BinaryTreeNode

namespace BinaryDFTAInstance

/-- Number of nodes in the serialized binary tree. -/
@[expose] def numNodes (inst : BinaryDFTAInstance) : ℕ :=
  inst.nodes.length

/-- Structural well-formedness of a `BinaryDFTAInstance`: exact flat table sizes, all transition
targets strictly below `numStates`, non-empty post-order node list, and every node valid at its
post-order index. -/
structure Valid (inst : BinaryDFTAInstance) : Prop where
  /-- `delta0` has length `numSym0`. -/
  delta0_len : inst.delta0.length = inst.numSym0
  /-- `delta1` has length `numSym1 * numStates`. -/
  delta1_len : inst.delta1.length = inst.numSym1 * inst.numStates
  /-- `delta2` has length `numSym2 * numStates * numStates`. -/
  delta2_len : inst.delta2.length = inst.numSym2 * inst.numStates * inst.numStates
  /-- `accept` has length `numStates`. -/
  accept_len : inst.accept.length = inst.numStates
  /-- Every rank-`0` transition target is `< numStates`. -/
  delta0_lt : ∀ q ∈ inst.delta0, q < inst.numStates
  /-- Every rank-`1` transition target is `< numStates`. -/
  delta1_lt : ∀ q ∈ inst.delta1, q < inst.numStates
  /-- Every rank-`2` transition target is `< numStates`. -/
  delta2_lt : ∀ q ∈ inst.delta2, q < inst.numStates
  /-- The serialized tree has at least one node. -/
  nodes_pos : 0 < inst.nodes.length
  /-- Every node at index `i` is valid with children strictly preceding `i`. -/
  nodes_valid : ∀ (i : ℕ) (hi : i < inst.nodes.length),
    inst.nodes[i].Valid inst.numSym0 inst.numSym1 inst.numSym2 i

/-- Every valid instance has at least one state (witnessed by the transition of node `0`, which
must be a leaf since no child index is strictly less than `0`). -/
theorem Valid.numStates_pos {inst : BinaryDFTAInstance} (h : inst.Valid) :
    0 < inst.numStates := by
  have h0 := h.nodes_valid 0 h.nodes_pos
  rcases h0 with ⟨_, hsym, _, _⟩ | ⟨_, _, hlt, _⟩ | ⟨_, _, hlt, _⟩
  · have hlt : (inst.nodes[0]'h.nodes_pos).sym < inst.delta0.length := h.delta0_len.symm ▸ hsym
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (h.delta0_lt _ (List.getElem_mem hlt))
  · exact absurd hlt (Nat.not_lt_zero _)
  · exact absurd hlt (Nat.not_lt_zero _)

/-- Flat word-list encoding loaded into `Memory.State.init`:
`[numStates, numSym0, numSym1, numSym2, numNodes] ++ delta0 ++ delta1 ++ delta2 ++
  accept.map (if · then 1 else 0) ++ encodeBinaryTreeNodes nodes`. -/
@[expose] def encode (inst : BinaryDFTAInstance) : List ℕ :=
  [inst.numStates, inst.numSym0, inst.numSym1, inst.numSym2, inst.numNodes] ++
    inst.delta0 ++ inst.delta1 ++ inst.delta2 ++
    inst.accept.map (fun b => if b then 1 else 0) ++
    encodeBinaryTreeNodes inst.nodes

/-- Length of `inst.encode` in words. -/
@[simp]
theorem length_encode (inst : BinaryDFTAInstance) :
    inst.encode.length =
      5 + inst.delta0.length + inst.delta1.length + inst.delta2.length +
        inst.accept.length + 4 * inst.numNodes := by
  simp only [encode, numNodes, List.length_append, List.length_cons, List.length_nil,
    List.length_map, length_encodeBinaryTreeNodes]

/-- Exact encoded word length for a valid `BinaryDFTAInstance`. -/
theorem length_encode_of_valid {inst : BinaryDFTAInstance} (h : inst.Valid) :
    inst.encode.length =
      5 + inst.numSym0 + inst.numSym1 * inst.numStates +
        inst.numSym2 * inst.numStates * inst.numStates + inst.numStates + 4 * inst.numNodes := by
  rw [length_encode, h.delta0_len, h.delta1_len, h.delta2_len, h.accept_len]

/-- Compute the bottom-up state for a single `BinaryTreeNode` from previously computed child
states `states`. -/
@[expose] def evalNode (inst : BinaryDFTAInstance) (states : List ℕ)
    (node : BinaryTreeNode) : ℕ :=
  if node.arity = 0 then
    inst.delta0.getD node.sym 0
  else if node.arity = 1 then
    let s0 := states.getD node.left 0
    inst.delta1.getD (node.sym * inst.numStates + s0) 0
  else
    let s0 := states.getD node.left 0
    let s1 := states.getD node.right 0
    inst.delta2.getD ((node.sym * inst.numStates + s0) * inst.numStates + s1) 0

/-- Bottom-up state array computed sequentially across `inst.nodes[0 .. k - 1]`. -/
@[expose] def evalPrefix (inst : BinaryDFTAInstance) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let prev := inst.evalPrefix k
    prev ++ [inst.evalNode prev (inst.nodes.getD k ⟨0, 0, 0, 0⟩)]

/-- `inst.evalPrefix k` has length `k`. -/
@[simp]
theorem length_evalPrefix (inst : BinaryDFTAInstance) (k : ℕ) :
    (inst.evalPrefix k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [evalPrefix, ih]

/-- Full bottom-up state array across all `inst.numNodes` nodes. -/
@[expose] def evalStates (inst : BinaryDFTAInstance) : List ℕ :=
  inst.evalPrefix inst.numNodes

/-- `inst.evalStates` has length `inst.numNodes`. -/
@[simp]
theorem length_evalStates (inst : BinaryDFTAInstance) :
    inst.evalStates.length = inst.numNodes :=
  inst.length_evalPrefix inst.numNodes

private theorem evalPrefix_getD_of_le (inst : BinaryDFTAInstance) {j k m : ℕ}
    (hjk : j < k) (hkm : k ≤ m) :
    (inst.evalPrefix m).getD j 0 = (inst.evalPrefix k).getD j 0 := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt_succ
    · rfl
    · have hkn : k ≤ n := Nat.lt_succ_iff.mp hlt_succ
      have hlt : j < (inst.evalPrefix n).length := by
        rw [length_evalPrefix]
        omega
      have hlt_app : j < (inst.evalPrefix n ++
          [inst.evalNode (inst.evalPrefix n) (inst.nodes.getD n ⟨0, 0, 0, 0⟩)]).length := by
        simp only [List.length_append, List.length_singleton, length_evalPrefix]
        omega
      rw [evalPrefix, List.getD_eq_getElem _ 0 hlt_app, List.getElem_append_left hlt,
        ← List.getD_eq_getElem _ 0 hlt, ih hkn]

/-- For every `j < k ≤ inst.numNodes`, `(inst.evalPrefix k).getD j 0 = inst.evalStates.getD j 0`. -/
theorem evalStates_getD_eq_evalPrefix (inst : BinaryDFTAInstance) {j k : ℕ}
    (hjk : j < k) (hk : k ≤ inst.numNodes) :
    (inst.evalPrefix k).getD j 0 = inst.evalStates.getD j 0 :=
  (inst.evalPrefix_getD_of_le hjk hk).symm

/-- Direct bottom-up recurrence for `inst.evalStates.getD k 0` on a valid instance. -/
theorem evalStates_getD_step {inst : BinaryDFTAInstance} (h : inst.Valid) {k : ℕ}
    (hk : k < inst.numNodes) :
    let node := inst.nodes[k]'hk
    inst.evalStates.getD k 0 =
      if node.arity = 0 then
        inst.delta0.getD node.sym 0
      else if node.arity = 1 then
        inst.delta1.getD (node.sym * inst.numStates + inst.evalStates.getD node.left 0) 0
      else
        inst.delta2.getD
          ((node.sym * inst.numStates + inst.evalStates.getD node.left 0) * inst.numStates +
            inst.evalStates.getD node.right 0) 0 := by
  have hk_step : inst.evalStates.getD k 0 = (inst.evalPrefix (k + 1)).getD k 0 :=
    inst.evalPrefix_getD_of_le (Nat.lt_succ_self k) hk
  have hget : (inst.evalPrefix (k + 1)).getD k 0 =
      inst.evalNode (inst.evalPrefix k) (inst.nodes[k]'hk) := by
    have hlt : k < (inst.evalPrefix k ++
        [inst.evalNode (inst.evalPrefix k) (inst.nodes.getD k ⟨0, 0, 0, 0⟩)]).length := by
      simp only [List.length_append, List.length_singleton, length_evalPrefix]
      omega
    rw [evalPrefix, List.getD_eq_getElem _ 0 hlt,
      List.getElem_append_right (by rw [length_evalPrefix])]
    simp only [List.getElem_singleton, List.getD_eq_getElem _ ⟨0, 0, 0, 0⟩ hk]
  rw [hk_step, hget, evalNode]
  rcases h.nodes_valid k hk with ⟨h0, -⟩ | ⟨h1, _, hl, _⟩ | ⟨h2, _, hl, hr⟩
  · simp only [h0, ↓reduceIte]
  · simp only [h1, ↓reduceIte, inst.evalStates_getD_eq_evalPrefix hl hk.le]
  · simp only [h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      inst.evalStates_getD_eq_evalPrefix hl hk.le, inst.evalStates_getD_eq_evalPrefix hr hk.le]

/-- Every bottom-up state computed on a valid instance lies strictly below `inst.numStates`. -/
theorem evalStates_lt {inst : BinaryDFTAInstance} (h : inst.Valid) :
    ∀ {k : ℕ}, k < inst.numNodes → inst.evalStates.getD k 0 < inst.numStates := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [inst.evalStates_getD_step h hk]
    rcases h.nodes_valid k hk with ⟨h0, hsym, _, _⟩ | ⟨h1, hsym, hl, _⟩ | ⟨h2, hsym, hl, hr⟩
    · simp only [h0, ↓reduceIte]
      have hidx : (inst.nodes[k]'hk).sym < inst.delta0.length := h.delta0_len.symm ▸ hsym
      rw [List.getD_eq_getElem _ 0 hidx]
      exact h.delta0_lt _ (List.getElem_mem hidx)
    · simp only [h1, ↓reduceIte]
      have hs0 := ih _ hl (hl.trans hk)
      have hidx : (inst.nodes[k]'hk).sym * inst.numStates +
          inst.evalStates.getD (inst.nodes[k]'hk).left 0 < inst.delta1.length := by
        rw [h.delta1_len]
        have : ((inst.nodes[k]'hk).sym + 1) * inst.numStates ≤ inst.numSym1 * inst.numStates :=
          Nat.mul_le_mul_right _ hsym
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      rw [List.getD_eq_getElem _ 0 hidx]
      exact h.delta1_lt _ (List.getElem_mem hidx)
    · simp only [h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      have hs0 := ih _ hl (hl.trans hk)
      have hs1 := ih _ hr (hr.trans hk)
      have hmid : (inst.nodes[k]'hk).sym * inst.numStates +
          inst.evalStates.getD (inst.nodes[k]'hk).left 0 < inst.numSym2 * inst.numStates := by
        have : ((inst.nodes[k]'hk).sym + 1) * inst.numStates ≤ inst.numSym2 * inst.numStates :=
          Nat.mul_le_mul_right _ hsym
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have hidx : ((inst.nodes[k]'hk).sym * inst.numStates +
          inst.evalStates.getD (inst.nodes[k]'hk).left 0) * inst.numStates +
          inst.evalStates.getD (inst.nodes[k]'hk).right 0 < inst.delta2.length := by
        rw [h.delta2_len]
        have : ((inst.nodes[k]'hk).sym * inst.numStates +
            inst.evalStates.getD (inst.nodes[k]'hk).left 0 + 1) * inst.numStates ≤
            inst.numSym2 * inst.numStates * inst.numStates :=
          Nat.mul_le_mul_right _ hmid
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      rw [List.getD_eq_getElem _ 0 hidx]
      exact h.delta2_lt _ (List.getElem_mem hidx)

/-- Pure decision output: `1` if the root state (at index `numNodes - 1`) is accepting, else `0`. -/
@[expose] def result (inst : BinaryDFTAInstance) : ℕ :=
  if inst.accept.getD (inst.evalStates.getD (inst.numNodes - 1) 0) false then 1 else 0

/-- `inst.result` is always `0` or `1`. -/
theorem result_le_one (inst : BinaryDFTAInstance) : inst.result ≤ 1 := by
  unfold result
  split_ifs <;> omega

/-- `inst.result = 1` if and only if the root state is accepting. -/
theorem result_eq_one_iff (inst : BinaryDFTAInstance) :
    inst.result = 1 ↔
      inst.accept.getD (inst.evalStates.getD (inst.numNodes - 1) 0) false = true := by
  unfold result
  cases inst.accept.getD (inst.evalStates.getD (inst.numNodes - 1) 0) false <;> simp

/-- Word-value upper bound covering all header words, table and node indices, peak memory
frontier `inst.encode.length + 1 + inst.numNodes`, and transition-table arithmetic. -/
@[expose] def wordBound (inst : BinaryDFTAInstance) : ℕ :=
  inst.encode.length + 1 + inst.numNodes + inst.numSym1 + inst.numSym2 + inst.numStates + 6

/-- Linear memory-cost envelope `8 * (inst.numNodes + 1)`, independent of `inst.numStates`. -/
@[expose] def stepBound (inst : BinaryDFTAInstance) : ℕ :=
  8 * (inst.numNodes + 1)

/-- Closed-form logarithmic word-width envelope on valid instances:
`wordBound ≤ 12 + 5 * numNodes + numSym0 + 2 * (numSym1 * Q) + 2 * (numSym2 * Q ^ 2) + 2 * Q`. -/
theorem wordBound_le {inst : BinaryDFTAInstance} (h : inst.Valid) :
    inst.wordBound ≤
      12 + 5 * inst.numNodes + inst.numSym0 +
        2 * (inst.numSym1 * inst.numStates) +
        2 * (inst.numSym2 * inst.numStates ^ 2) +
        2 * inst.numStates := by
  have hq := h.numStates_pos
  have h1 : inst.numSym1 ≤ inst.numSym1 * inst.numStates := Nat.le_mul_of_pos_right _ hq
  have h2 : inst.numSym2 ≤ inst.numSym2 * inst.numStates * inst.numStates :=
    (Nat.le_mul_of_pos_right _ hq).trans (Nat.le_mul_of_pos_right _ hq)
  have hsq : inst.numSym2 * inst.numStates * inst.numStates =
      inst.numSym2 * inst.numStates ^ 2 := by
    rw [Nat.pow_two, Nat.mul_assoc]
  rw [wordBound, length_encode_of_valid h]
  omega

/-- Every word in `inst.encode` is bounded by `inst.wordBound` on any valid instance. -/
theorem mem_encode_le_wordBound {inst : BinaryDFTAInstance} (h : inst.Valid) :
    ∀ x ∈ inst.encode, x ≤ inst.wordBound := by
  intro x hx
  have hlen := inst.length_encode_of_valid h
  unfold encode at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
  unfold wordBound
  rcases hx with (((((rfl | rfl | rfl | rfl | rfl) | hd0) | hd1) | hd2) | ⟨b, _, rfl⟩) | hnd
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact (h.delta0_lt x hd0).le.trans (by omega)
  · exact (h.delta1_lt x hd1).le.trans (by omega)
  · exact (h.delta2_lt x hd2).le.trans (by omega)
  · cases b <;> simp
  · obtain ⟨node, hmem, hx_node⟩ := List.mem_flatMap.mp hnd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hle := (h.nodes_valid i hi).mem_encode_le x hx_node
    have hi_le : i ≤ inst.numNodes := hi.le
    omega

/-! ### Compilation from arbitrary `TreeAutomaton` with `A.maxRank ≤ 2` -/

private theorem equiv_symm_mk {α : Type*} {n : ℕ} (e : α ≃ Fin n) (x : α) {k : ℕ}
    (hk : k < n) (h : k = (e x).val) : e.symm ⟨k, hk⟩ = x := by
  rw [show (⟨k, hk⟩ : Fin n) = e x from Fin.ext h, Equiv.symm_apply_apply]

/-- Compile any bottom-up deterministic tree automaton `M : TreeAutomaton A` (over a ranked
alphabet `A` equipped with `E : BinarySymbolEnum A` and state enumeration `eQ : M.State ≃ Fin Q`)
and ranked tree `t : RTree A` into a flat `BinaryDFTAInstance`. -/
@[expose] def ofTreeAutomaton {A : RankedAlphabet.{u}} {Q : ℕ} (E : BinarySymbolEnum A)
    (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q) (t : RTree A) : BinaryDFTAInstance where
  numStates := Q
  numSym0 := E.numSym0
  numSym1 := E.numSym1
  numSym2 := E.numSym2
  delta0 := List.ofFn fun s : Fin E.numSym0 =>
    let f := E.equiv0.symm s
    (eQ (M.delta f.val fun i => Fin.elim0 (f.property ▸ i))).val
  delta1 := List.ofFn fun idx : Fin (E.numSym1 * Q) =>
    let hQ : 0 < Q := Nat.pos_of_ne_zero fun h0 =>
      Nat.not_lt_zero idx.val (by simpa [h0] using idx.isLt)
    let s : Fin E.numSym1 :=
      ⟨idx.val / Q, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))⟩
    let q0 : Fin Q := ⟨idx.val % Q, Nat.mod_lt _ hQ⟩
    let f := E.equiv1.symm s
    (eQ (M.delta f.val fun _ => eQ.symm q0)).val
  delta2 := List.ofFn fun idx : Fin (E.numSym2 * Q * Q) =>
    let hQ : 0 < Q := Nat.pos_of_ne_zero fun h0 =>
      Nat.not_lt_zero idx.val (by simpa [h0] using idx.isLt)
    let hi := idx.val / Q
    let q1 : Fin Q := ⟨idx.val % Q, Nat.mod_lt _ hQ⟩
    let hhi : hi < E.numSym2 * Q :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
    let s : Fin E.numSym2 :=
      ⟨hi / Q, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hhi (Nat.mul_comm _ _))⟩
    let q0 : Fin Q := ⟨hi % Q, Nat.mod_lt _ hQ⟩
    let f := E.equiv2.symm s
    (eQ (M.delta f.val fun i => if i.val = 0 then eQ.symm q0 else eQ.symm q1)).val
  accept := List.ofFn fun q : Fin Q => decide (eQ.symm q ∈ M.accept)
  nodes := binaryNodesOfRTree E.symIdx t

/-- State count of `ofTreeAutomaton`. -/
@[simp]
theorem numStates_ofTreeAutomaton {A : RankedAlphabet.{u}} {Q : ℕ} (E : BinarySymbolEnum A)
    (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q) (t : RTree A) :
    (ofTreeAutomaton E M eQ t).numStates = Q := rfl

/-- Rank-`0` symbol count of `ofTreeAutomaton`. -/
@[simp]
theorem numSym0_ofTreeAutomaton {A : RankedAlphabet.{u}} {Q : ℕ} (E : BinarySymbolEnum A)
    (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q) (t : RTree A) :
    (ofTreeAutomaton E M eQ t).numSym0 = E.numSym0 := rfl

/-- Rank-`1` symbol count of `ofTreeAutomaton`. -/
@[simp]
theorem numSym1_ofTreeAutomaton {A : RankedAlphabet.{u}} {Q : ℕ} (E : BinarySymbolEnum A)
    (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q) (t : RTree A) :
    (ofTreeAutomaton E M eQ t).numSym1 = E.numSym1 := rfl

/-- Rank-`2` symbol count of `ofTreeAutomaton`. -/
@[simp]
theorem numSym2_ofTreeAutomaton {A : RankedAlphabet.{u}} {Q : ℕ} (E : BinarySymbolEnum A)
    (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q) (t : RTree A) :
    (ofTreeAutomaton E M eQ t).numSym2 = E.numSym2 := rfl

/-- When `A.maxRank ≤ 2`, `(ofTreeAutomaton E M eQ t).numNodes = t.size`. -/
theorem numNodes_ofTreeAutomaton {A : RankedAlphabet.{u}} (hmax : A.maxRank ≤ 2) {Q : ℕ}
    (E : BinarySymbolEnum A) (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q) (t : RTree A) :
    (ofTreeAutomaton E M eQ t).numNodes = t.size :=
  length_binaryNodesOfRTree hmax E.symIdx t

/-- `ofTreeAutomaton` always produces a valid `BinaryDFTAInstance` when `A.maxRank ≤ 2`. -/
theorem valid_ofTreeAutomaton {A : RankedAlphabet.{u}} (hmax : A.maxRank ≤ 2) {Q : ℕ}
    (E : BinarySymbolEnum A) (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q) (t : RTree A) :
    (ofTreeAutomaton E M eQ t).Valid where
  delta0_len := List.length_ofFn
  delta1_len := List.length_ofFn
  delta2_len := List.length_ofFn
  accept_len := List.length_ofFn
  delta0_lt := fun _ hq => by
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hq
    exact Fin.isLt _
  delta1_lt := fun _ hq => by
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hq
    exact Fin.isLt _
  delta2_lt := fun _ hq => by
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hq
    exact Fin.isLt _
  nodes_pos := by
    change 0 < (binaryNodesOfRTree E.symIdx t).length
    rw [length_binaryNodesOfRTree hmax]
    exact t.size_pos
  nodes_valid := fun i hi => by
    dsimp only [ofTreeAutomaton, binaryNodesOfRTree] at hi ⊢
    simpa only [Nat.zero_add] using binaryNodesOfRTreeAux_valid hmax E 0 t i hi

private theorem delta_eq_of_subtype_eq {A : RankedAlphabet.{u}} (M : TreeAutomaton A)
    {r : ℕ} {g : { f : A.Symbol // A.rank f = r }} {f : A.Symbol} (hr : A.rank f = r)
    (hg : g = ⟨f, hr⟩) (u : Fin (A.rank g.val) → M.State) (v : Fin (A.rank f) → M.State)
    (huv : ∀ (i : Fin (A.rank f)), u ⟨i.val, hg.symm ▸ i.isLt⟩ = v i) :
    M.delta g.val u = M.delta f v := by
  subst hg
  exact congrArg (M.delta f) (funext huv)

/-- Flat rank-`0` table lookup in `ofTreeAutomaton` matches `M.delta`. -/
theorem delta0_ofTreeAutomaton_getD {A : RankedAlphabet.{u}} {Q : ℕ}
    (E : BinarySymbolEnum A) (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q) (t : RTree A)
    {f : A.Symbol} (h0 : A.rank f = 0) (ch : Fin (A.rank f) → M.State) :
    (ofTreeAutomaton E M eQ t).delta0.getD (E.symIdx f) 0 = (eQ (M.delta f ch)).val := by
  have hlt : E.symIdx f < E.numSym0 := by simp [h0]
  rw [ofTreeAutomaton, List.getD_eq_getElem _ 0 (by simp [List.length_ofFn, hlt]),
    List.getElem_ofFn]
  have hsym := equiv_symm_mk E.equiv0 ⟨f, h0⟩ hlt (E.symIdx_of_rank_zero h0)
  exact congrArg (fun x => (eQ x).val) (delta_eq_of_subtype_eq M h0 hsym _ _ fun i =>
    absurd (lt_of_lt_of_eq i.isLt h0) (Nat.not_lt_zero _))

/-- Flat rank-`1` table lookup in `ofTreeAutomaton` matches `M.delta`. -/
theorem delta1_ofTreeAutomaton_getD {A : RankedAlphabet.{u}} {Q : ℕ}
    (E : BinarySymbolEnum A) (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q) (t : RTree A)
    {f : A.Symbol} (h1 : A.rank f = 1) (q0 : M.State) (ch : Fin (A.rank f) → M.State)
    (hch : ch ⟨0, by omega⟩ = q0) :
    (ofTreeAutomaton E M eQ t).delta1.getD (E.symIdx f * Q + (eQ q0).val) 0 =
      (eQ (M.delta f ch)).val := by
  have hsym_lt : E.symIdx f < E.numSym1 := by simp [h1]
  have hq0_lt : (eQ q0).val < Q := (eQ q0).isLt
  have hidx : E.symIdx f * Q + (eQ q0).val < E.numSym1 * Q := by stride_omega
  rw [ofTreeAutomaton, List.getD_eq_getElem _ 0 (by simp [List.length_ofFn, hidx]),
    List.getElem_ofFn]
  have hsym := equiv_symm_mk E.equiv1 ⟨f, h1⟩ (by stride_omega)
    ((by stride_omega : (E.symIdx f * Q + (eQ q0).val) / Q = E.symIdx f).trans
      (E.symIdx_of_rank_one h1))
  have hq0 := equiv_symm_mk (k := (E.symIdx f * Q + (eQ q0).val) % Q) eQ q0
    (by stride_omega) (by stride_omega)
  refine congrArg (fun x => (eQ x).val) (delta_eq_of_subtype_eq M h1 hsym _ _ fun i => ?_)
  have hi : i = ⟨0, by omega⟩ := Fin.ext (by
    have hlt_i := lt_of_lt_of_eq i.isLt h1
    omega)
  rw [hi, hch, hq0]

/-- Flat rank-`2` table lookup in `ofTreeAutomaton` matches `M.delta`. -/
theorem delta2_ofTreeAutomaton_getD {A : RankedAlphabet.{u}} {Q : ℕ}
    (E : BinarySymbolEnum A) (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q) (t : RTree A)
    {f : A.Symbol} (h2 : A.rank f = 2) (q0 q1 : M.State) (ch : Fin (A.rank f) → M.State)
    (hch0 : ch ⟨0, by omega⟩ = q0) (hch1 : ch ⟨1, by omega⟩ = q1) :
    (ofTreeAutomaton E M eQ t).delta2.getD
        ((E.symIdx f * Q + (eQ q0).val) * Q + (eQ q1).val) 0 =
      (eQ (M.delta f ch)).val := by
  have hsym_lt : E.symIdx f < E.numSym2 := by simp [h2]
  have hq0_lt : (eQ q0).val < Q := (eQ q0).isLt
  have hq1_lt : (eQ q1).val < Q := (eQ q1).isLt
  have hmid : E.symIdx f * Q + (eQ q0).val < E.numSym2 * Q := by stride_omega
  have hidx : (E.symIdx f * Q + (eQ q0).val) * Q + (eQ q1).val < E.numSym2 * Q * Q := by
    stride_omega
  rw [ofTreeAutomaton, List.getD_eq_getElem _ 0 (by simp [List.length_ofFn, hidx]),
    List.getElem_ofFn]
  have hdiv1 : ((E.symIdx f * Q + (eQ q0).val) * Q + (eQ q1).val) / Q =
      E.symIdx f * Q + (eQ q0).val := by stride_omega
  have hsym := equiv_symm_mk E.equiv2 ⟨f, h2⟩
    (by
      rw [hdiv1]
      stride_omega)
    ((congrArg (· / Q) hdiv1).trans
      ((by stride_omega : (E.symIdx f * Q + (eQ q0).val) / Q = E.symIdx f).trans
        (E.symIdx_of_rank_two h2)))
  have hq0 := equiv_symm_mk (k := ((E.symIdx f * Q + (eQ q0).val) * Q + (eQ q1).val) / Q % Q)
    eQ q0 (by stride_omega) ((congrArg (· % Q) hdiv1).trans (by stride_omega))
  have hq1 := equiv_symm_mk (k := ((E.symIdx f * Q + (eQ q0).val) * Q + (eQ q1).val) % Q)
    eQ q1 (by stride_omega) (by stride_omega)
  refine congrArg (fun x => (eQ x).val) (delta_eq_of_subtype_eq M h2 hsym _ _ fun i => ?_)
  have hlt_i := lt_of_lt_of_eq i.isLt h2
  dsimp only
  by_cases hi0 : i.val = 0
  · rw [ite_eq_left hi0, hq0, show i = ⟨0, by omega⟩ from Fin.ext hi0, hch0]
  · have hi1 : i = ⟨1, by omega⟩ := Fin.ext (by
      change i.val = 1
      omega)
    rw [ite_eq_right hi0, hq1, hi1, hch1]

private theorem evalStates_ofTreeAutomaton_slice {A : RankedAlphabet.{u}} (hmax : A.maxRank ≤ 2)
    {Q : ℕ} (E : BinarySymbolEnum A) (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q) (t : RTree A) :
    ∀ (sub : RTree A) (offset : ℕ),
      SliceAt (ofTreeAutomaton E M eQ t).nodes offset (binaryNodesOfRTreeAux E.symIdx offset sub) →
      (ofTreeAutomaton E M eQ t).evalStates.getD (offset + sub.size - 1) 0 =
        (eQ (M.eval sub)).val := by
  intro sub
  have hval := valid_ofTreeAutomaton hmax E M eQ t
  induction sub with
  | node f children ih =>
    intro offset hslice
    have hrf : A.rank f ≤ 2 := (A.rank_le_maxRank f).trans hmax
    rcases (show A.rank f = 0 ∨ A.rank f = 1 ∨ A.rank f = 2 by omega) with h0 | h1 | h2
    · rw [binaryNodesOfRTreeAux_of_rank_zero E.symIdx offset h0] at hslice
      obtain ⟨hroot_lt, hnd⟩ := hslice.singleton
      have hsz : (RTree.node f children).size = 1 := by simp [sum_fin_eq_zero h0]
      have hstep := (ofTreeAutomaton E M eQ t).evalStates_getD_step hval hroot_lt
      rw [hsz, Nat.add_sub_cancel, hstep, hnd]
      simpa only [↓reduceIte, TreeAutomaton.eval_node] using
        delta0_ofTreeAutomaton_getD E M eQ t h0 (fun i => M.eval (children i))
    · rw [binaryNodesOfRTreeAux_of_rank_one E.symIdx offset h1] at hslice
      have hlen0 := length_binaryNodesOfRTreeAux hmax E.symIdx offset (children ⟨0, by omega⟩)
      have hsz : (RTree.node f children).size = (children ⟨0, by omega⟩).size + 1 := by
        rw [RTree.size_node, sum_fin_eq_one h1]
        omega
      have hc0 := ih ⟨0, by omega⟩ offset hslice.left
      have hsing := hslice.right
      rw [hlen0] at hsing
      obtain ⟨hroot_lt, hnd⟩ := hsing.singleton
      have hstep := (ofTreeAutomaton E M eQ t).evalStates_getD_step hval hroot_lt
      rw [hsz, ← Nat.add_assoc, Nat.add_sub_cancel, hstep, hnd]
      dsimp only
      simp only [↓reduceIte, numStates_ofTreeAutomaton, TreeAutomaton.eval_node]
      rw [hc0]
      exact delta1_ofTreeAutomaton_getD E M eQ t h1 (M.eval (children ⟨0, by omega⟩))
        (fun i => M.eval (children i)) rfl
    · rw [binaryNodesOfRTreeAux_of_rank_two E.symIdx offset h2] at hslice
      have hlen0 := length_binaryNodesOfRTreeAux hmax E.symIdx offset (children ⟨0, by omega⟩)
      have hlen1 := length_binaryNodesOfRTreeAux hmax E.symIdx
        (offset + (children ⟨0, by omega⟩).size) (children ⟨1, by omega⟩)
      have hsz : (RTree.node f children).size =
          (children ⟨0, by omega⟩).size + (children ⟨1, by omega⟩).size + 1 := by
        rw [RTree.size_node, sum_fin_eq_two h2]
        omega
      have hc0 := ih ⟨0, by omega⟩ offset hslice.left.left
      have hright1 := hslice.left.right
      rw [hlen0] at hright1
      have hc1 := ih ⟨1, by omega⟩ (offset + (children ⟨0, by omega⟩).size) hright1
      have hsing := hslice.right
      rw [List.length_append, hlen0, hlen1, ← Nat.add_assoc] at hsing
      obtain ⟨hroot_lt, hnd⟩ := hsing.singleton
      have hstep := (ofTreeAutomaton E M eQ t).evalStates_getD_step hval hroot_lt
      rw [hsz, show offset + ((children ⟨0, by omega⟩).size + (children ⟨1, by omega⟩).size + 1) -
        1 = offset + (children ⟨0, by omega⟩).size + (children ⟨1, by omega⟩).size by omega,
        hstep, hnd]
      dsimp only
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, numStates_ofTreeAutomaton,
        TreeAutomaton.eval_node]
      rw [hc0, hc1]
      exact delta2_ofTreeAutomaton_getD E M eQ t h2
        (M.eval (children ⟨0, by omega⟩)) (M.eval (children ⟨1, by omega⟩))
        (fun i => M.eval (children i)) rfl rfl

/-- Exact root-state agreement for `ofTreeAutomaton`. -/
theorem evalStates_ofTreeAutomaton_root {A : RankedAlphabet.{u}} (hmax : A.maxRank ≤ 2) {Q : ℕ}
    (E : BinarySymbolEnum A) (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q) (t : RTree A) :
    (ofTreeAutomaton E M eQ t).evalStates.getD (t.size - 1) 0 = (eQ (M.eval t)).val := by
  have hslice : SliceAt (ofTreeAutomaton E M eQ t).nodes 0 (binaryNodesOfRTreeAux E.symIdx 0 t) :=
    ⟨by simp [ofTreeAutomaton, binaryNodesOfRTree], fun j hj => by
      simp [ofTreeAutomaton, binaryNodesOfRTree, List.getElem?_eq_getElem hj]⟩
  simpa only [Nat.zero_add] using evalStates_ofTreeAutomaton_slice hmax E M eQ t t 0 hslice

/-- Exact evaluation agreement: `(ofTreeAutomaton E M eQ t).result` equals `1` if `M.eval t ∈
M.accept` and `0` otherwise. -/
theorem result_ofTreeAutomaton {A : RankedAlphabet.{u}} (hmax : A.maxRank ≤ 2) {Q : ℕ}
    (E : BinarySymbolEnum A) (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q) (t : RTree A) :
    (ofTreeAutomaton E M eQ t).result = if M.eval t ∈ M.accept then 1 else 0 := by
  rw [result, numNodes_ofTreeAutomaton hmax, evalStates_ofTreeAutomaton_root hmax]
  have hlt : (eQ (M.eval t)).val < Q := (eQ (M.eval t)).isLt
  rw [ofTreeAutomaton, List.getD_eq_getElem _ false (by simp [List.length_ofFn, hlt]),
    List.getElem_ofFn]
  have hsym : eQ.symm ⟨(eQ (M.eval t)).val, hlt⟩ = M.eval t := by
    simpa only [Fin.eta] using eQ.symm_apply_apply (M.eval t)
  rw [hsym]
  by_cases hmem : M.eval t ∈ M.accept <;> simp [hmem]

/-- `(ofTreeAutomaton E M eQ t).result = 1` if and only if `t ∈ M.language`. -/
theorem result_ofTreeAutomaton_eq_one_iff {A : RankedAlphabet.{u}} (hmax : A.maxRank ≤ 2) {Q : ℕ}
    (E : BinarySymbolEnum A) (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q) (t : RTree A) :
    (ofTreeAutomaton E M eQ t).result = 1 ↔ t ∈ M.language := by
  rw [result_ofTreeAutomaton hmax, TreeAutomaton.mem_language_iff]
  split_ifs with h <;> simp [h]

/-- Closed-form word-width upper bound for `ofTreeAutomaton E M eQ t`:
`O(t.size + numSym0 + numSym1 * Q + numSym2 * Q ^ 2 + Q)`. -/
theorem wordBound_ofTreeAutomaton_le {A : RankedAlphabet.{u}} (hmax : A.maxRank ≤ 2) {Q : ℕ}
    (E : BinarySymbolEnum A) (M : TreeAutomaton A) (eQ : M.State ≃ Fin Q) (t : RTree A) :
    (ofTreeAutomaton E M eQ t).wordBound ≤
      12 + 5 * t.size + E.numSym0 + 2 * (E.numSym1 * Q) + 2 * (E.numSym2 * Q ^ 2) + 2 * Q := by
  have h := wordBound_le (valid_ofTreeAutomaton hmax E M eQ t)
  rwa [numNodes_ofTreeAutomaton hmax, numStates_ofTreeAutomaton, numSym0_ofTreeAutomaton,
    numSym1_ofTreeAutomaton, numSym2_ofTreeAutomaton] at h

end BinaryDFTAInstance

attribute [scoped grind =]
  BinaryTreeNode.length_encode
  BinarySymbolEnum.symIdx_of_rank_zero
  BinarySymbolEnum.symIdx_of_rank_one
  BinarySymbolEnum.symIdx_of_rank_two
  BinaryDFTAInstance.numNodes
  BinaryDFTAInstance.length_encode
  BinaryDFTAInstance.length_evalPrefix
  BinaryDFTAInstance.length_evalStates
  BinaryDFTAInstance.wordBound
  BinaryDFTAInstance.stepBound
  BinaryDFTAInstance.numStates_ofTreeAutomaton
  BinaryDFTAInstance.numSym0_ofTreeAutomaton
  BinaryDFTAInstance.numSym1_ofTreeAutomaton
  BinaryDFTAInstance.numSym2_ofTreeAutomaton
scoped grind_pattern BinaryTreeNode.Valid.arity_le_two => node.Valid n0 n1 n2 idx
scoped grind_pattern BinaryDFTAInstance.Valid.numStates_pos => inst.Valid
scoped grind_pattern BinaryDFTAInstance.result_le_one => inst.result

end Cslib.Algorithms.WordRAM.TreeDecomposition
