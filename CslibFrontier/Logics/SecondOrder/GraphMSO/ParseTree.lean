/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Basic
public import CslibFrontier.Computability.Automata.Tree.Position
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.EdgeNice
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
import Mathlib.Tactic.Ring

/-!
# Boundaried Parse Trees for Edge-Nice Tree Decompositions

This module builds the finite ranked alphabet `ParseAlpha w` of `w`-boundaried graph operations,
a computable conversion from `SimpleGraph.RootedTreeDecomposition` to
`Cslib.SimpleGraph.EdgeNiceTreeDecomposition` with a linear node bound
`(4 * R.width + 5) * (|V| + 1)`, and a computable top-down slot assignment turning any width-`≤ w`
edge-nice tree decomposition into a ranked parse tree `RTree (ParseAlpha w)` without rename
symbols [CourcelleEngelfriet2012, Section 6.3.5], [CyganEtAl2015, Section 7.2],
[Kreutzer2011, Section 3.3].

Assigning slots in `Fin (w + 1)` top-down from the empty root bag (`bag = ∅`) by picking the least
unused slot at each `forget` node and passing identical slot tables into both branches of every
`join` node eliminates `rename` operations completely:

* Every vertex `v : V` corresponds bijectively (`ParseTreeCert.vertexPosEquiv`) to a unique
  `forget`-labeled position `p_v` in the ranked tree.
* Every edge `e : G.edgeSet` corresponds bijectively (`ParseTreeCert.edgePosEquiv`) to a unique
  `introEdge`-labeled position `p_e` in the ranked tree.
* Vertex-edge incidence `v ∈ (e : Sym2 V)` holds if and only if `p_v` is the lowest strict tree
  prefix of `p_e` labeled `forget a` or `forget b`, where `p_e` carries label `introEdge a b`
  (`ParseTreeCert.mem_edge_iff`).

## Main definitions

* `Cslib.Logic.GraphMSO.ParseSym`, `Cslib.Logic.GraphMSO.ParseAlpha`: the 5-constructor binary
  ranked alphabet (`maxRank = 2`, cardinality `2 + 2 * (w + 1) + (w + 1) ^ 2`).
* `Cslib.Logic.GraphMSO.toEdgeNiceTree`: computable conversion from a finite
  `SimpleGraph.RootedTreeDecomposition` (on `[LinearOrder V]`) to a
  `Cslib.SimpleGraph.EdgeNiceTreeDecomposition` via `RootedTreeDecomposition.toNiceTreePruned` and
  deterministic lexicographic edge insertion.
* `Cslib.Logic.GraphMSO.toParseTree`: computable top-down slot assignment mapping an
  `EdgeNiceTree V` to `RTree (ParseAlpha w)`.
* `Cslib.Logic.GraphMSO.IsLowestStrictPrefixForget`: lowest strict prefix predicate characterizing
  slot-based vertex-edge incidence in a parse tree.
* `Cslib.Logic.GraphMSO.ParseTreeCert`: bundled parse-tree certificate with `vertexPosEquiv`,
  `edgePosEquiv`, and `mem_edge_iff`, constructed by `toParseTreeCert` and
  `toParseTreeCertOfRooted`.

## Main results

* `Cslib.Logic.GraphMSO.card_parseSym`, `Cslib.Logic.GraphMSO.maxRank_parseAlpha`: exact symbol
  count and maximal rank `2` of `ParseAlpha w`.
* `Cslib.Logic.GraphMSO.card_edgeFinset_le_width_mul_card`: sharp edge-count bound
  `G.edgeFinset.card ≤ R.width * Fintype.card V`.
* `Cslib.Logic.GraphMSO.toEdgeNiceTree_width_le`, `Cslib.Logic.GraphMSO.toEdgeNiceTree_size_le`:
  width preservation and linear node bound `≤ (4 * R.width + 5) * (Fintype.card V + 1)`.
* `Cslib.Logic.GraphMSO.size_toParseTree`: `toParseTree` preserves node count exactly.
* `Cslib.Logic.GraphMSO.ParseTreeCert.mem_edge_iff_of_label`,
  `Cslib.Logic.GraphMSO.ParseTreeCert.vertexPos_ne_edgePos`: explicit label-based incidence and
  disjointness of vertex and edge positions.

## References

* [B. Courcelle, J. Engelfriet, *Graph Structure and Monadic Second-Order Logic: A
  Language-Theoretic Approach*, Section 6.3.5][CourcelleEngelfriet2012]
* [M. Cygan et al., *Parameterized Algorithms*, Sections 7.2 and 7.3.3][CyganEtAl2015]
* [S. Kreutzer, *Algorithmic Meta-Theorems*, Section 3.3][Kreutzer2011]
* Builds directly on in-repo modules by Edward Lockhart
  (`CslibFrontier/Computability/Automata/Tree/Basic.lean`,
  `CslibFrontier/Foundations/Combinatorics/SimpleGraph/TreeDecomposition/EdgeNice.lean`) and
  Christian Reitwiessner (`CslibFrontier/Computability/Automata/Tree/Position.lean`); in
  particular, `wrapEdgePairs` and `insertEdgePairs` adapt Edward Lockhart's `wrapEdges` and
  `insertEdges` from `EdgeNice.lean` into a computable `List (V × V)` form.
-/

public section

namespace Cslib.Logic.GraphMSO

open Cslib.Automata.Tree Cslib.SimpleGraph

/-! ### Finite ranked alphabet `ParseAlpha w` -/

/-- Symbols of the width-`w` boundaried graph parse-tree alphabet (`Fin (w + 1)` slots):
`leaf` (rank 0), `introVertex a` / `introEdge a b` / `forget a` (rank 1), and `join` (rank 2). -/
inductive ParseSym (w : ℕ) : Type where
  /-- Empty leaf bag (rank 0). -/
  | leaf : ParseSym w
  /-- Introduce the vertex currently occupying slot `a` (rank 1). -/
  | introVertex (a : Fin (w + 1)) : ParseSym w
  /-- Introduce the undirected edge between slots `a` and `b` (rank 1). -/
  | introEdge (a b : Fin (w + 1)) : ParseSym w
  /-- Forget a vertex by allocating slot `a` top-down (rank 1). -/
  | forget (a : Fin (w + 1)) : ParseSym w
  /-- Join two subtrees sharing the same boundary slot table (rank 2). -/
  | join : ParseSym w
  deriving DecidableEq, Repr

namespace ParseSym

variable {w : ℕ}

/-- Arity (number of ordered children) of each parse-tree symbol. -/
abbrev rank : ParseSym w → ℕ
  | .leaf => 0
  | .introVertex _ => 1
  | .introEdge _ _ => 1
  | .forget _ => 1
  | .join => 2

/-- Boolean indicator for `forget` symbols (which biject with graph vertices). -/
@[expose] def isForget : ParseSym w → Bool
  | .forget _ => true
  | _ => false

/-- Boolean indicator for `introEdge` symbols (which biject with graph edges). -/
@[expose] def isIntroEdge : ParseSym w → Bool
  | .introEdge _ _ => true
  | _ => false

@[simp, scoped grind =] theorem isForget_leaf : (leaf : ParseSym w).isForget = false := rfl
@[simp, scoped grind =] theorem isForget_introVertex (a : Fin (w + 1)) :
    (introVertex a).isForget = false := rfl
@[simp, scoped grind =] theorem isForget_introEdge (a b : Fin (w + 1)) :
    (introEdge a b).isForget = false := rfl
@[simp, scoped grind =] theorem isForget_forget (a : Fin (w + 1)) :
    (forget a).isForget = true := rfl
@[simp, scoped grind =] theorem isForget_join : (join : ParseSym w).isForget = false := rfl

@[simp, scoped grind =] theorem isIntroEdge_leaf : (leaf : ParseSym w).isIntroEdge = false := rfl
@[simp, scoped grind =] theorem isIntroEdge_introVertex (a : Fin (w + 1)) :
    (introVertex a).isIntroEdge = false := rfl
@[simp, scoped grind =] theorem isIntroEdge_introEdge (a b : Fin (w + 1)) :
    (introEdge a b).isIntroEdge = true := rfl
@[simp, scoped grind =] theorem isIntroEdge_forget (a : Fin (w + 1)) :
    (forget a).isIntroEdge = false := rfl
@[simp, scoped grind =] theorem isIntroEdge_join : (join : ParseSym w).isIntroEdge = false := rfl

/-- Characterization of `isForget = true`. -/
theorem isForget_eq_true_iff (s : ParseSym w) : s.isForget = true ↔ ∃ a, s = .forget a := by
  cases s <;> simp

/-- Characterization of `isIntroEdge = true`. -/
theorem isIntroEdge_eq_true_iff (s : ParseSym w) :
    s.isIntroEdge = true ↔ ∃ a b, s = .introEdge a b := by
  cases s <;> simp

/-- No symbol is simultaneously a `forget` symbol and an `introEdge` symbol. -/
theorem not_isForget_and_isIntroEdge (s : ParseSym w) :
    ¬ (s.isForget = true ∧ s.isIntroEdge = true) := by
  cases s <;> simp

end ParseSym

/-- Explicit computable equivalence witnessing finiteness and exact cardinality of `ParseSym w`. -/
@[expose] def parseSymEquiv (w : ℕ) :
    ParseSym w ≃ Unit ⊕ Fin (w + 1) ⊕ (Fin (w + 1) × Fin (w + 1)) ⊕ Fin (w + 1) ⊕ Unit where
  toFun
    | .leaf => .inl ()
    | .introVertex a => .inr (.inl a)
    | .introEdge a b => .inr (.inr (.inl (a, b)))
    | .forget a => .inr (.inr (.inr (.inl a)))
    | .join => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl () => .leaf
    | .inr (.inl a) => .introVertex a
    | .inr (.inr (.inl (a, b))) => .introEdge a b
    | .inr (.inr (.inr (.inl a))) => .forget a
    | .inr (.inr (.inr (.inr ()))) => .join
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with ⟨⟩ | a | ⟨a, b⟩ | a | ⟨⟩ <;> rfl

instance (w : ℕ) : Fintype (ParseSym w) :=
  Fintype.ofEquiv _ (parseSymEquiv w).symm

/-- Exact symbol cardinality of `ParseSym w`: `2 + 2 * (w + 1) + (w + 1) ^ 2`. -/
@[simp, scoped grind =] theorem card_parseSym (w : ℕ) :
    Fintype.card (ParseSym w) = 2 + 2 * (w + 1) + (w + 1) ^ 2 := by
  rw [Fintype.card_congr (parseSymEquiv w)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod]
  ring

/-- The finite binary ranked alphabet for width-`w` boundaried graph parse trees. -/
abbrev ParseAlpha (w : ℕ) : RankedAlphabet.{0} where
  Symbol := ParseSym w
  rank := ParseSym.rank

/-- Every `ParseAlpha w` has maximal rank `2` (attained by `ParseSym.join`). -/
@[simp, scoped grind =] theorem maxRank_parseAlpha (w : ℕ) : (ParseAlpha w).maxRank = 2 := by
  refine le_antisymm ?_ ((ParseAlpha w).rank_le_maxRank .join)
  refine Finset.sup_le fun s _ => ?_
  cases s <;> simp [ParseSym.rank]

/-! ### Sharp edge bound and computable `toEdgeNiceTree` -/

/-- A graph admitting a rooted tree decomposition `R` has at most `R.width * |V|` edges. -/
theorem card_edgeFinset_le_width_mul_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (R : G.RootedTreeDecomposition n) :
    G.edgeFinset.card ≤ R.width * Fintype.card V := by
  classical
  have hsub : ∀ (k : ℕ) (S : Finset V), S.card = k →
      (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card ≤ R.width * k := by
    intro k
    induction k with
    | zero =>
      intro S hS
      have hemp : S = ∅ := Finset.card_eq_zero.mp hS
      subst hemp
      have hflt : G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ (∅ : Finset V)) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
        have hall := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ a b => exact Finset.notMem_empty a (hall a (Sym2.mem_mk_left _ _))
      rw [hflt]
      simp
    | succ k ih =>
      intro S hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, huS, hu_deg⟩ := R.exists_card_filter_adj_le_width hne
      let E := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S
      let E_in := E.filter fun e => u ∈ e
      let E_out := E.filter fun e => u ∉ e
      have hsplit : E.card = E_in.card + E_out.card :=
        (Finset.card_filter_add_card_filter_not (s := E) (p := fun e => u ∈ e)).symm
      have hin_sub : E_in ⊆ (S.filter (G.Adj u)).image fun v => s(u, v) := by
        intro e he
        obtain ⟨heE, hue⟩ := Finset.mem_filter.mp he
        obtain ⟨heG, hall⟩ := Finset.mem_filter.mp heE
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hue
        exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
          ⟨hall w (Sym2.mem_mk_right _ _), SimpleGraph.mem_edgeFinset.mp heG⟩, rfl⟩
      have hin_le : E_in.card ≤ R.width :=
        ((Finset.card_le_card hin_sub).trans Finset.card_image_le).trans hu_deg
      have hout_sub : E_out ⊆ G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S.erase u := by
        intro e he
        obtain ⟨heE, hnu⟩ := Finset.mem_filter.mp he
        obtain ⟨heG, hall⟩ := Finset.mem_filter.mp heE
        exact Finset.mem_filter.mpr ⟨heG, fun v hv =>
          Finset.mem_erase.mpr ⟨fun hvu => hnu (hvu ▸ hv), hall v hv⟩⟩
      have hcard_er : (S.erase u).card = k := by
        rw [Finset.card_erase_of_mem huS, hS, Nat.add_sub_cancel]
      have hout_le : E_out.card ≤ R.width * k :=
        (Finset.card_le_card hout_sub).trans (ih (S.erase u) hcard_er)
      calc E.card = E_in.card + E_out.card := hsplit
        _ ≤ R.width + R.width * k := Nat.add_le_add hin_le hout_le
        _ = R.width * (k + 1) := by ring
  have hall := hsub (Fintype.card V) Finset.univ Finset.card_univ
  simpa [Finset.filter_true_of_mem] using hall

section ComputableEdgeNice

variable {V : Type*}

/-- Deterministic sorted list of strictly ordered edge pairs `(u, v)` (`u < v ∧ G.Adj u v`). -/
private def orderedEdges [LinearOrder V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List (V × V) :=
  let vs := (Finset.univ : Finset V).sort (· ≤ ·)
  vs.flatMap fun u => (vs.filter fun v => decide (u < v ∧ G.Adj u v)).map fun v => (u, v)

private theorem mem_orderedEdges [LinearOrder V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    (u, v) ∈ orderedEdges G ↔ u < v ∧ G.Adj u v := by
  simp [orderedEdges]

private theorem nodup_map_sym2_orderedEdges [LinearOrder V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ((orderedEdges G).map fun p => s(p.1, p.2)).Nodup := by
  have hnd : (orderedEdges G).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
    · exact (((Finset.univ : Finset V).sort_nodup (· ≤ ·)).filter _).map
        fun _ _ h => (Prod.mk.inj h).2
    · refine ((Finset.univ : Finset V).sort_nodup (· ≤ ·)).imp fun {a b} hab p hp₁ hp₂ => ?_
      simp only [List.mem_map] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, heq⟩ := hp₂
      exact hab (Prod.mk.inj heq).1.symm
  refine hnd.map_on fun p₁ hp₁ p₂ hp₂ heq => ?_
  have h1 := ((mem_orderedEdges G p₁.1 p₁.2).mp hp₁).1
  have h2 := ((mem_orderedEdges G p₂.1 p₂.2).mp hp₂).1
  rcases Sym2.eq_iff.mp heq with ⟨h11, h22⟩ | ⟨h12, h21⟩
  · exact Prod.ext h11 h22
  · exfalso
    exact lt_asymm h1 (h12 ▸ h21 ▸ h2)

private theorem mem_map_sym2_orderedEdges [LinearOrder V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) :
    e ∈ (orderedEdges G).map (fun p => s(p.1, p.2)) ↔ e ∈ G.edgeFinset := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [List.mem_map, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨⟨u, v⟩, huv, heq⟩
      have hadj := ((mem_orderedEdges G u v).mp huv).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · intro hadj
      rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
      · exact ⟨(a, b), (mem_orderedEdges G a b).mpr ⟨hlt, hadj⟩, rfl⟩
      · exact ⟨(b, a), (mem_orderedEdges G b a).mpr ⟨hgt, hadj.symm⟩, Sym2.eq_swap⟩

private theorem length_orderedEdges [LinearOrder V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (orderedEdges G).length = G.edgeFinset.card := by
  rw [← List.length_map (f := fun p : V × V => s(p.1, p.2)),
    ← List.toFinset_card_of_nodup (nodup_map_sym2_orderedEdges G)]
  congr 1
  ext e
  simp only [List.mem_toFinset, mem_map_sym2_orderedEdges]

/-- Wrap an `EdgeNiceTree` with `introduceEdge` nodes for an explicit list of endpoint pairs. -/
private def wrapEdgePairs : List (V × V) → EdgeNiceTree V → EdgeNiceTree V
  | [], T => T
  | (u, v) :: rest, T => .introduceEdge u v (wrapEdgePairs rest T)

private theorem wrapEdgePairs_bag [DecidableEq V] :
    ∀ (es : List (V × V)) (T : EdgeNiceTree V), (wrapEdgePairs es T).bag = T.bag
  | [], _ => rfl
  | _ :: rest, T => wrapEdgePairs_bag rest T

private theorem wrapEdgePairs_subtreeVerts [DecidableEq V] :
    ∀ (es : List (V × V)) (T : EdgeNiceTree V), (wrapEdgePairs es T).subtreeVerts = T.subtreeVerts
  | [], _ => rfl
  | _ :: rest, T => wrapEdgePairs_subtreeVerts rest T

private theorem wrapEdgePairs_maxBagCard [DecidableEq V] :
    ∀ (es : List (V × V)) (T : EdgeNiceTree V), (wrapEdgePairs es T).maxBagCard = T.maxBagCard
  | [], _ => rfl
  | _ :: rest, T => wrapEdgePairs_maxBagCard rest T

private theorem wrapEdgePairs_size (es : List (V × V)) (T : EdgeNiceTree V) :
    (wrapEdgePairs es T).size = T.size + es.length := by
  induction es with
  | nil => simp [wrapEdgePairs]
  | cons _ _ ih => simp [wrapEdgePairs, EdgeNiceTree.size, ih, Nat.add_assoc]

private theorem wrapEdgePairs_subtreeEdges (es : List (V × V)) (T : EdgeNiceTree V) :
    (wrapEdgePairs es T).subtreeEdges = (es.map fun p => s(p.1, p.2)) ++ T.subtreeEdges := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp [wrapEdgePairs, EdgeNiceTree.subtreeEdges, ih]

private theorem wrapEdgePairs_localValid [DecidableEq V] {G : SimpleGraph V} (es : List (V × V))
    (T : EdgeNiceTree V) (hT : T.LocalValid G)
    (hnd : (es.map fun p => s(p.1, p.2)).Nodup)
    (hdisj : List.Disjoint (es.map fun p => s(p.1, p.2)) T.subtreeEdges)
    (hG : ∀ p ∈ es, G.Adj p.1 p.2 ∧ p.1 ∈ T.bag ∧ p.2 ∈ T.bag) :
    (wrapEdgePairs es T).LocalValid G := by
  induction es with
  | nil => exact hT
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hadj, hu, hv⟩ := hG (u, v) List.mem_cons_self
    refine ⟨hadj, wrapEdgePairs_bag rest T ▸ hu, wrapEdgePairs_bag rest T ▸ hv, ?_,
      ih hnd.2 (fun e he => hdisj (List.mem_cons_of_mem _ he))
        (fun q hq => hG q (List.mem_cons_of_mem _ hq))⟩
    rw [wrapEdgePairs_subtreeEdges]
    exact fun hmem => (List.mem_append.mp hmem).elim hnd.1 (hdisj List.mem_cons_self)

/-- Computable bottom-up insertion of ordered edge pairs into a `SimpleGraph.NiceTree V`. -/
private def insertEdgePairs [DecidableEq V] :
    SimpleGraph.NiceTree V → List (V × V) → EdgeNiceTree V × List (V × V)
  | .leaf, avail => (.leaf, avail)
  | .introduce v c, avail =>
    let res := insertEdgePairs c avail
    let B := insert v c.bag
    let ready := res.2.filter fun p => decide (p.1 ∈ B ∧ p.2 ∈ B)
    let rem := res.2.filter fun p => !decide (p.1 ∈ B ∧ p.2 ∈ B)
    (wrapEdgePairs ready (.introduceVertex v res.1), rem)
  | .forget v c, avail =>
    let res := insertEdgePairs c avail
    (.forget v res.1, res.2)
  | .join l r, avail =>
    let resL := insertEdgePairs l avail
    let resR := insertEdgePairs r resL.2
    (.join resL.1 resR.1, resR.2)

private theorem insertEdgePairs_shape [DecidableEq V] (T : SimpleGraph.NiceTree V)
    (avail : List (V × V)) :
    let res := insertEdgePairs T avail
    res.1.bag = T.bag ∧
    res.1.subtreeVerts = T.subtreeVerts ∧
    res.1.maxBagCard = T.maxBagCard ∧
    res.1.size + res.2.length = T.size + avail.length ∧
    res.2.Sublist avail ∧
    (res.1.subtreeEdges ++ res.2.map fun p => s(p.1, p.2)).Perm
      (avail.map fun p => s(p.1, p.2)) := by
  induction T generalizing avail with
  | leaf =>
    exact ⟨rfl, rfl, rfl, rfl, List.Sublist.refl _,
      by simp [insertEdgePairs, EdgeNiceTree.subtreeEdges]⟩
  | introduce v c ih =>
    obtain ⟨hbag, hverts, hmax, hsz, hsub, hperm⟩ := ih avail
    dsimp only [insertEdgePairs]
    set res := insertEdgePairs c avail
    let pred : V × V → Bool := fun p => decide (p.1 ∈ insert v c.bag ∧ p.2 ∈ insert v c.bag)
    have hsplit : (res.2.filter pred ++ res.2.filter fun p => !pred p).Perm res.2 :=
      List.filter_append_perm pred res.2
    have hlen : (res.2.filter pred).length + (res.2.filter fun p => !pred p).length =
        res.2.length := by
      simpa [List.length_append] using hsplit.length_eq
    refine ⟨by simp [wrapEdgePairs_bag, EdgeNiceTree.bag, SimpleGraph.NiceTree.bag, hbag],
      by simp [wrapEdgePairs_subtreeVerts, EdgeNiceTree.subtreeVerts,
        SimpleGraph.NiceTree.subtreeVerts, hverts],
      by simp [wrapEdgePairs_maxBagCard, EdgeNiceTree.maxBagCard,
        SimpleGraph.NiceTree.maxBagCard, hbag, hmax],
      by simp only [wrapEdgePairs_size, EdgeNiceTree.size, SimpleGraph.NiceTree.size_introduce]
         change res.1.size + 1 + (res.2.filter pred).length +
           (res.2.filter fun p => !pred p).length = c.size + 1 + avail.length
         omega,
      (List.filter_sublist).trans hsub, ?_⟩
    rw [wrapEdgePairs_subtreeEdges, EdgeNiceTree.subtreeEdges]
    have h1 : ((res.2.filter pred).map (fun p => s(p.1, p.2)) ++ res.1.subtreeEdges ++
        (res.2.filter fun p => !pred p).map fun p => s(p.1, p.2)).Perm
        (res.1.subtreeEdges ++ (res.2.filter pred ++ res.2.filter fun p => !pred p).map
          fun p => s(p.1, p.2)) := by
      rw [List.map_append, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    exact h1.trans ((List.Perm.append_left _ (hsplit.map _)).trans hperm)
  | forget v c ih =>
    obtain ⟨hbag, hverts, hmax, hsz, hsub, hperm⟩ := ih avail
    exact ⟨by simp [insertEdgePairs, EdgeNiceTree.bag, SimpleGraph.NiceTree.bag, hbag], hverts,
      by simp [insertEdgePairs, EdgeNiceTree.maxBagCard, SimpleGraph.NiceTree.maxBagCard,
        hbag, hmax],
      by simp only [insertEdgePairs, EdgeNiceTree.size, SimpleGraph.NiceTree.size_forget]
         omega,
      hsub, hperm⟩
  | join l r ihL ihR =>
    obtain ⟨hbagL, hvertsL, hmaxL, hszL, hsubL, hpermL⟩ := ihL avail
    obtain ⟨hbagR, hvertsR, hmaxR, hszR, hsubR, hpermR⟩ := ihR (insertEdgePairs l avail).2
    refine ⟨hbagL, by simp [insertEdgePairs, EdgeNiceTree.subtreeVerts,
        SimpleGraph.NiceTree.subtreeVerts, hvertsL, hvertsR],
      by simp [insertEdgePairs, EdgeNiceTree.maxBagCard, SimpleGraph.NiceTree.maxBagCard,
        hbagL, hmaxL, hmaxR],
      by simp only [insertEdgePairs, EdgeNiceTree.size, SimpleGraph.NiceTree.size_join]
         omega,
      hsubR.trans hsubL, ?_⟩
    simp only [insertEdgePairs, EdgeNiceTree.subtreeEdges, List.append_assoc]
    exact (List.Perm.append_left _ hpermR).trans hpermL

private theorem insertEdgePairs_localValid [DecidableEq V] {G : SimpleGraph V}
    (T : SimpleGraph.NiceTree V) (hvalid : T.LocalValid)
    (avail : List (V × V)) (hnd : (avail.map fun p => s(p.1, p.2)).Nodup)
    (hadj : ∀ p ∈ avail, G.Adj p.1 p.2) :
    (insertEdgePairs T avail).1.LocalValid G := by
  induction T generalizing avail with
  | leaf => trivial
  | introduce v c ih =>
    obtain ⟨hbag, hverts, _, _, hsub, hperm⟩ := insertEdgePairs_shape c avail
    have hlv := ih hvalid.2 avail hnd hadj
    dsimp only [insertEdgePairs]
    set res := insertEdgePairs c avail
    let pred : V × V → Bool := fun p => decide (p.1 ∈ insert v c.bag ∧ p.2 ∈ insert v c.bag)
    have hnd_app : (res.1.subtreeEdges ++ res.2.map fun p => s(p.1, p.2)).Nodup :=
      hperm.nodup_iff.mpr hnd
    have hnd_res2 : (res.2.map fun p => s(p.1, p.2)).Nodup := (List.nodup_append.mp hnd_app).2.1
    have hdisj_res : List.Disjoint (res.2.map fun p => s(p.1, p.2)) res.1.subtreeEdges :=
      fun e h1 h2 => (List.nodup_append.mp hnd_app).2.2 e h2 e h1 rfl
    have hsub_ready : (res.2.filter pred).Sublist res.2 := List.filter_sublist
    refine wrapEdgePairs_localValid _ (.introduceVertex v res.1) ⟨hverts ▸ hvalid.1, hlv⟩
      (hnd_res2.sublist (hsub_ready.map _))
      (fun e he => hdisj_res ((hsub_ready.map _).subset he)) fun p hp => ?_
    obtain ⟨hp2, hpred⟩ := List.mem_filter.mp hp
    obtain ⟨hu, hv⟩ := of_decide_eq_true hpred
    exact ⟨hadj p (hsub.subset hp2), by rwa [EdgeNiceTree.bag, hbag],
      by rwa [EdgeNiceTree.bag, hbag]⟩
  | forget v c ih =>
    obtain ⟨hbag, _, _, _, _, _⟩ := insertEdgePairs_shape c avail
    exact ⟨hbag ▸ hvalid.1, ih hvalid.2 avail hnd hadj⟩
  | join l r ihL ihR =>
    obtain ⟨hbagL, hvertsL, _, _, hsubL, hpermL⟩ := insertEdgePairs_shape l avail
    obtain ⟨hbagR, hvertsR, _, _, hsubR, hpermR⟩ :=
      insertEdgePairs_shape r (insertEdgePairs l avail).2
    have hnd_appL : ((insertEdgePairs l avail).1.subtreeEdges ++
        (insertEdgePairs l avail).2.map fun p => s(p.1, p.2)).Nodup :=
      hpermL.nodup_iff.mpr hnd
    have hnd_resL2 : ((insertEdgePairs l avail).2.map fun p => s(p.1, p.2)).Nodup :=
      (List.nodup_append.mp hnd_appL).2.1
    refine ⟨hbagL.trans (hvalid.1.trans hbagR.symm),
      by simpa only [hvertsL, hbagL, hvertsR] using hvalid.2.1, fun e hL hR => ?_,
      ihL hvalid.2.2.1 avail hnd hadj,
      ihR hvalid.2.2.2 (insertEdgePairs l avail).2 hnd_resL2 fun p hp => hadj p (hsubL.subset hp)⟩
    have hR2 : e ∈ (insertEdgePairs l avail).2.map fun p => s(p.1, p.2) :=
      hpermR.subset (List.mem_append_left _ hR)
    exact (List.nodup_append.mp hnd_appL).2.2 e hL e hR2 rfl

private theorem insertEdgePairs_covers [DecidableEq V] (T : SimpleGraph.NiceTree V)
    (avail : List (V × V)) (p : V × V) (hcov : T.CoversFinset {p.1, p.2}) :
    p ∉ (insertEdgePairs T avail).2 := by
  induction T generalizing avail with
  | leaf =>
    exact absurd (hcov (Finset.mem_insert_self p.1 _)) (Finset.notMem_empty p.1)
  | introduce v c ih =>
    dsimp only [insertEdgePairs]
    intro hmem
    obtain ⟨hm2, hnot⟩ := List.mem_filter.mp hmem
    rcases hcov with hbag | hc
    · have h1 : p.1 ∈ insert v c.bag := hbag (Finset.mem_insert_self _ _)
      have h2 : p.2 ∈ insert v c.bag :=
        hbag (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp [h1, h2] at hnot
    · exact ih avail hc hm2
  | forget v c ih =>
    exact ih avail (hcov.elim (fun h => SimpleGraph.NiceTree.coversFinset_of_subset_bag
      (h.trans (Finset.erase_subset v _))) id)
  | join l r ihL ihR =>
    obtain ⟨_, _, _, _, hsubR, _⟩ := insertEdgePairs_shape r (insertEdgePairs l avail).2
    intro hmem
    have hmemL : p ∈ (insertEdgePairs l avail).2 := hsubR.subset hmem
    rcases hcov with hbag | hL | hR
    · exact ihL avail (SimpleGraph.NiceTree.coversFinset_of_subset_bag hbag) hmemL
    · exact ihL avail hL hmemL
    · exact ihR (insertEdgePairs l avail).2 hR hmem

/-- Computable conversion of a rooted tree decomposition (on a linearly ordered finite vertex type)
into an `EdgeNiceTreeDecomposition` of width `≤ R.width` and size
`≤ (4 * R.width + 5) * (Fintype.card V + 1)`. -/
def toEdgeNiceTree [LinearOrder V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (R : G.RootedTreeDecomposition n) : EdgeNiceTreeDecomposition G :=
  let N := R.toNiceTreePruned
  let avail := orderedEdges G
  let res := insertEdgePairs N.tree avail
  have hshape := insertEdgePairs_shape N.tree avail
  have hrem : res.2 = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp =>
    insertEdgePairs_covers N.tree avail p
      (N.exists_adj_mem_bag ((mem_orderedEdges G p.1 p.2).mp (hshape.2.2.2.2.1.subset hp)).2) hp
  { tree := res.1
    localValid := insertEdgePairs_localValid N.tree N.localValid avail
      (nodup_map_sym2_orderedEdges G) fun p hp => ((mem_orderedEdges G p.1 p.2).mp hp).2
    bag_root := hshape.1.trans N.bag_root
    verts_eq := Finset.eq_univ_iff_forall.mpr fun v => hshape.2.1 ▸ N.exists_mem_bag v
    edges_cover := fun e => by
      have hperm := hshape.2.2.2.2.2
      rw [hrem, List.map_nil, List.append_nil] at hperm
      exact hperm.mem_iff.trans (mem_map_sym2_orderedEdges G e) }

/-- `toEdgeNiceTree` does not increase treewidth. -/
theorem toEdgeNiceTree_width_le [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (R : G.RootedTreeDecomposition n) :
    (toEdgeNiceTree R).width ≤ R.width := by
  have hshape := insertEdgePairs_shape R.toNiceTreePruned.tree (orderedEdges G)
  have hw := R.toNiceTreePruned_width_le
  simpa only [toEdgeNiceTree, EdgeNiceTreeDecomposition.width, EdgeNiceTree.width,
    SimpleGraph.NiceTreeDecomposition.width, SimpleGraph.NiceTree.width, hshape.2.2.1] using hw

/-- `toEdgeNiceTree` produces at most `(4 * R.width + 5) * (|V| + 1)` nodes. -/
theorem toEdgeNiceTree_size_le [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (R : G.RootedTreeDecomposition n) :
    (toEdgeNiceTree R).size ≤ (4 * R.width + 5) * (Fintype.card V + 1) := by
  have hshape := insertEdgePairs_shape R.toNiceTreePruned.tree (orderedEdges G)
  have hnice : R.toNiceTreePruned.tree.size ≤ (3 * R.width + 5) * (Fintype.card V + 1) :=
    R.toNiceTreePruned_size_le
  have hedges : (orderedEdges G).length ≤ R.width * Fintype.card V :=
    (length_orderedEdges G).trans_le (card_edgeFinset_le_width_mul_card R)
  have hsz : (toEdgeNiceTree R).size ≤ R.toNiceTreePruned.tree.size + (orderedEdges G).length := by
    have := hshape.2.2.2.1
    change (insertEdgePairs R.toNiceTreePruned.tree (orderedEdges G)).1.size ≤ _
    omega
  have hstep : R.width * Fintype.card V ≤ R.width * (Fintype.card V + 1) :=
    Nat.mul_le_mul_left R.width (Nat.le_succ _)
  have hmul : (3 * R.width + 5) * (Fintype.card V + 1) + R.width * (Fintype.card V + 1) =
      (4 * R.width + 5) * (Fintype.card V + 1) := by
    ring
  omega

end ComputableEdgeNice

/-! ### Top-down slot assignment `toParseTree` and `ParseTreeCert` -/

section SlotAssignment

variable {V : Type*}

/-- Least slot index `a : Fin (w + 1)` currently unoccupied in `env`, defaulting to `0`. -/
@[expose] def firstFreeSlot {w : ℕ} (env : Fin (w + 1) → Option V) : Fin (w + 1) :=
  ((List.finRange (w + 1)).find? fun a => (env a).isNone).getD ⟨0, Nat.zero_lt_succ w⟩

/-- Least slot index `a : Fin (w + 1)` currently holding `v` in `env`, defaulting to `0`. -/
@[expose] def findSlot [DecidableEq V] {w : ℕ} (env : Fin (w + 1) → Option V) (v : V) :
    Fin (w + 1) :=
  ((List.finRange (w + 1)).find? fun a => decide (env a = some v)).getD ⟨0, Nat.zero_lt_succ w⟩

private theorem apply_firstFreeSlot_eq_none {w : ℕ} {env : Fin (w + 1) → Option V}
    (hex : ∃ a, env a = none) : env (firstFreeSlot env) = none := by
  unfold firstFreeSlot
  cases h : (List.finRange (w + 1)).find? (fun a => (env a).isNone) with
  | none =>
    obtain ⟨a, ha⟩ := hex
    exact absurd (by simp [ha]) (List.find?_eq_none.mp h a (List.mem_finRange a))
  | some a =>
    simpa only [Option.getD_some] using
      Option.isNone_iff_eq_none.mp (List.find?_some (p := fun a => (env a).isNone) h)

private theorem apply_findSlot_eq_some [DecidableEq V] {w : ℕ} {env : Fin (w + 1) → Option V}
    {v : V} (hex : ∃ a, env a = some v) : env (findSlot env v) = some v := by
  unfold findSlot
  cases h : (List.finRange (w + 1)).find? (fun a => decide (env a = some v)) with
  | none =>
    obtain ⟨a, ha⟩ := hex
    exact absurd (by simp [ha]) (List.find?_eq_none.mp h a (List.mem_finRange a))
  | some a =>
    simpa only [Option.getD_some] using
      of_decide_eq_true (List.find?_some (p := fun a => decide (env a = some v)) h)

/-- Top-down slot assignment invariant: `env` maps distinct occupied slots to distinct vertices,
and its occupied values form exactly the current bag `B`. -/
private def SlotMapValid {w : ℕ} (B : Finset V) (env : Fin (w + 1) → Option V) : Prop :=
  (∀ a b v, env a = some v → env b = some v → a = b) ∧
  (∀ v, (∃ a, env a = some v) ↔ v ∈ B)

private theorem exists_none_of_slotMapValid {w : ℕ} {B : Finset V}
    {env : Fin (w + 1) → Option V} (hvalid : SlotMapValid B env) (hcard : B.card < w + 1) :
    ∃ a : Fin (w + 1), env a = none := by
  by_contra hall
  push Not at hall
  have hsome : ∀ a : Fin (w + 1), ∃ v, env a = some v :=
    fun a => Option.ne_none_iff_exists'.mp (hall a)
  let f : Fin (w + 1) → {v // v ∈ B} := fun a =>
    ⟨(hsome a).choose, (hvalid.2 _).mp ⟨a, (hsome a).choose_spec⟩⟩
  have hinj : Function.Injective f := fun a b hab => by
    have hval : (hsome a).choose = (hsome b).choose := congrArg Subtype.val hab
    exact hvalid.1 a b _ (hsome a).choose_spec (hval ▸ (hsome b).choose_spec)
  have hle := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  omega

private theorem slotMapValid_update_forget [DecidableEq V] {w : ℕ} {B : Finset V}
    {env : Fin (w + 1) → Option V} {v : V} {a : Fin (w + 1)}
    (hvalid : SlotMapValid B env) (hv : v ∉ B) (ha : env a = none) :
    SlotMapValid (insert v B) (Function.update env a (some v)) := by
  refine ⟨fun x y u hx hy => ?_, fun u => ?_⟩
  · by_cases hxa : x = a <;> by_cases hya : y = a
    · exact hxa.trans hya.symm
    · rw [hxa, Function.update_self] at hx
      rw [Function.update_of_ne hya] at hy
      have huv : v = u := Option.some.inj hx
      exact absurd ((hvalid.2 v).mp ⟨y, huv ▸ hy⟩) hv
    · rw [Function.update_of_ne hxa] at hx
      rw [hya, Function.update_self] at hy
      have huv : v = u := Option.some.inj hy
      exact absurd ((hvalid.2 v).mp ⟨x, huv ▸ hx⟩) hv
    · rw [Function.update_of_ne hxa] at hx
      rw [Function.update_of_ne hya] at hy
      exact hvalid.1 x y u hx hy
  · simp only [Finset.mem_insert]
    constructor
    · rintro ⟨x, hx⟩
      by_cases hxa : x = a
      · rw [hxa, Function.update_self] at hx
        exact Or.inl (Option.some.inj hx).symm
      · rw [Function.update_of_ne hxa] at hx
        exact Or.inr ((hvalid.2 u).mp ⟨x, hx⟩)
    · rintro (rfl | huB)
      · exact ⟨a, Function.update_self a (some u) env⟩
      · obtain ⟨x, hx⟩ := (hvalid.2 u).mpr huB
        have hxa : x ≠ a := fun h => by simp [h, ha] at hx
        exact ⟨x, by rwa [Function.update_of_ne hxa]⟩

private theorem slotMapValid_update_intro [DecidableEq V] {w : ℕ} {B : Finset V}
    {env : Fin (w + 1) → Option V} {v : V} {a : Fin (w + 1)}
    (hvalid : SlotMapValid B env) (ha : env a = some v) :
    SlotMapValid (B.erase v) (Function.update env a none) := by
  refine ⟨fun x y u hx hy => ?_, fun u => ?_⟩
  · have hxa : x ≠ a := fun h => by simp [h] at hx
    have hya : y ≠ a := fun h => by simp [h] at hy
    rw [Function.update_of_ne hxa] at hx
    rw [Function.update_of_ne hya] at hy
    exact hvalid.1 x y u hx hy
  · simp only [Finset.mem_erase]
    constructor
    · rintro ⟨x, hx⟩
      have hxa : x ≠ a := fun h => by simp [h] at hx
      rw [Function.update_of_ne hxa] at hx
      exact ⟨fun huv => hxa (hvalid.1 x a v (huv ▸ hx) ha), (hvalid.2 u).mp ⟨x, hx⟩⟩
    · rintro ⟨huv, huB⟩
      obtain ⟨x, hx⟩ := (hvalid.2 u).mpr huB
      have hxa : x ≠ a := fun h => huv (Option.some.inj (hx.symm.trans (h ▸ ha)))
      exact ⟨x, by rwa [Function.update_of_ne hxa]⟩

private theorem slotMapValid_intro_child [DecidableEq V] {G : SimpleGraph V} {w : ℕ}
    {u : V} {c : EdgeNiceTree V} (hvalid : (EdgeNiceTree.introduceVertex u c).LocalValid G)
    {env : Fin (w + 1) → Option V}
    (henv : SlotMapValid (EdgeNiceTree.introduceVertex u c).bag env) :
    SlotMapValid c.bag (Function.update env (findSlot env u) none) := by
  have hua : env (findSlot env u) = some u :=
    apply_findSlot_eq_some ((henv.2 u).mpr (Finset.mem_insert_self u c.bag))
  have hnot : u ∉ c.bag := fun hx => hvalid.1 (c.bag_subset_subtreeVerts hx)
  simpa [EdgeNiceTree.bag, Finset.erase_insert hnot] using slotMapValid_update_intro henv hua

private theorem slotMapValid_forget_child [DecidableEq V] {G : SimpleGraph V} {w : ℕ}
    {u : V} {c : EdgeNiceTree V} (hvalid : (EdgeNiceTree.forget u c).LocalValid G)
    (hmax : (EdgeNiceTree.forget u c).maxBagCard ≤ w + 1)
    {env : Fin (w + 1) → Option V} (henv : SlotMapValid (EdgeNiceTree.forget u c).bag env) :
    SlotMapValid c.bag (Function.update env (firstFreeSlot env) (some u)) := by
  have hcard : (c.bag.erase u).card < w + 1 := by
    have hc := c.card_bag_le_maxBagCard.trans ((le_max_right _ _).trans hmax)
    have hpos : 0 < c.bag.card := Finset.card_pos.mpr ⟨u, hvalid.1⟩
    rw [Finset.card_erase_of_mem hvalid.1]
    omega
  have hfree := apply_firstFreeSlot_eq_none (exists_none_of_slotMapValid henv hcard)
  simpa [EdgeNiceTree.bag, Finset.insert_erase hvalid.1] using
    slotMapValid_update_forget henv (Finset.notMem_erase u c.bag) hfree

/-- Computable top-down conversion of an `EdgeNiceTree` into a ranked parse tree over
`ParseAlpha w` under a current boundary slot table `env`. -/
@[expose] def toParseTreeAux [DecidableEq V] (w : ℕ) :
    EdgeNiceTree V → (Fin (w + 1) → Option V) → RTree (ParseAlpha w)
  | .leaf, _ => .node .leaf Fin.elim0
  | .introduceVertex v c, env =>
    let a := findSlot env v
    .node (.introVertex a) fun _ => toParseTreeAux w c (Function.update env a none)
  | .introduceEdge u v c, env =>
    .node (.introEdge (findSlot env u) (findSlot env v)) fun _ => toParseTreeAux w c env
  | .forget v c, env =>
    let a := firstFreeSlot env
    .node (.forget a) fun _ => toParseTreeAux w c (Function.update env a (some v))
  | .join l r, env =>
    .node .join fun i => if i.val = 0 then toParseTreeAux w l env else toParseTreeAux w r env

/-- Computable top-down conversion of an `EdgeNiceTree` into a ranked parse tree over
`ParseAlpha w`, starting from an empty root slot table. -/
@[expose] def toParseTree [DecidableEq V] (w : ℕ) (T : EdgeNiceTree V) : RTree (ParseAlpha w) :=
  toParseTreeAux w T (fun _ => none)

/-- `toParseTreeAux` preserves node count identically. -/
@[simp, scoped grind =] theorem size_toParseTreeAux [DecidableEq V] (w : ℕ) (T : EdgeNiceTree V)
    (env : Fin (w + 1) → Option V) :
    (toParseTreeAux w T env).size = T.size := by
  induction T generalizing env with
  | leaf => rfl
  | introduceVertex _ _ ih | introduceEdge _ _ _ ih | forget _ _ ih =>
    simp only [toParseTreeAux, RTree.size_node, EdgeNiceTree.size, ParseAlpha, ParseSym.rank,
      Fin.sum_univ_one, ih]
    omega
  | join _ _ ihL ihR =>
    simp only [toParseTreeAux, RTree.size_node, EdgeNiceTree.size, ParseAlpha, ParseSym.rank,
      Fin.sum_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, ihL, ihR]
    omega

/-- `toParseTree` preserves node count identically. -/
@[simp, scoped grind =] theorem size_toParseTree [DecidableEq V] (w : ℕ) (T : EdgeNiceTree V) :
    (toParseTree w T).size = T.size :=
  size_toParseTreeAux w T _

/-! ### Lowest-strict-prefix incidence predicate and `ParseTreeCert` -/

/-- Position `p` is the **lowest strict prefix** of position `q` in `t` carrying symbol
`ParseSym.forget c`. -/
def IsLowestStrictPrefixForget {w : ℕ} (t : RTree (ParseAlpha w))
    (c : Fin (w + 1)) (p q : t.Pos) : Prop :=
  t.label p = .forget c ∧ p.val <+: q.val ∧ p ≠ q ∧
    ∀ r : t.Pos, p.val <+: r.val → r.val <+: q.val → r ≠ p → r ≠ q →
      t.label r ≠ .forget c

/-- Unfolding characterization of `IsLowestStrictPrefixForget`. -/
theorem isLowestStrictPrefixForget_iff {w : ℕ} {t : RTree (ParseAlpha w)}
    {c : Fin (w + 1)} {p q : t.Pos} :
    IsLowestStrictPrefixForget t c p q ↔
      t.label p = .forget c ∧ p.val <+: q.val ∧ p ≠ q ∧
        ∀ r : t.Pos, p.val <+: r.val → r.val <+: q.val → r ≠ p → r ≠ q →
          t.label r ≠ .forget c :=
  Iff.rfl

/-- At most one position `p` can be the lowest strict prefix of `q` labeled `forget c`. -/
theorem IsLowestStrictPrefixForget.unique {w : ℕ} {t : RTree (ParseAlpha w)}
    {c : Fin (w + 1)} {p₁ p₂ q : t.Pos}
    (h₁ : IsLowestStrictPrefixForget t c p₁ q)
    (h₂ : IsLowestStrictPrefixForget t c p₂ q) : p₁ = p₂ := by
  by_contra hne
  rcases le_total p₁.val.length p₂.val.length with hle | hle
  · exact h₁.2.2.2 p₂ (List.prefix_of_prefix_length_le h₁.2.1 h₂.2.1 hle)
      h₂.2.1 (Ne.symm hne) h₂.2.2.1 h₂.1
  · exact h₂.2.2.2 p₁ (List.prefix_of_prefix_length_le h₂.2.1 h₁.2.1 hle)
      h₁.2.1 hne h₁.2.2.1 h₁.1

/-- Bundled width-`w` boundaried parse-tree certificate for a simple graph `G`, pairing a ranked
parse tree `tree : RTree (ParseAlpha w)` with canonical bijections from vertices to `forget`
positions and from edges to `introEdge` positions, and the lowest-strict-prefix incidence
characterization [CourcelleEngelfriet2012, Section 6.3.5]. -/
structure ParseTreeCert {V : Type*} (G : SimpleGraph V) (w : ℕ) where
  /-- The ranked parse tree over `ParseAlpha w`. -/
  tree : RTree (ParseAlpha w)
  /-- Canonical bijection between vertices of `G` and `forget`-labeled positions of `tree`. -/
  vertexPosEquiv : V ≃ {p : tree.Pos // (tree.label p).isForget = true}
  /-- Canonical bijection between edges of `G` and `introEdge`-labeled positions of `tree`. -/
  edgePosEquiv : G.edgeSet ≃ {p : tree.Pos // (tree.label p).isIntroEdge = true}
  /-- Incidence `v ∈ (e : Sym2 V)` holds iff the vertex position of `v` is the lowest strict
  `forget` ancestor of the edge position of `e` matching one of its endpoint slots. -/
  mem_edge_iff (v : V) (e : G.edgeSet) :
    v ∈ (e : Sym2 V) ↔
      ∃ a b : Fin (w + 1),
        tree.label (edgePosEquiv e).val = .introEdge a b ∧
        (IsLowestStrictPrefixForget tree a (vertexPosEquiv v).val (edgePosEquiv e).val ∨
          IsLowestStrictPrefixForget tree b (vertexPosEquiv v).val (edgePosEquiv e).val)

namespace ParseTreeCert

/-- Vertex and edge positions in a `ParseTreeCert` are always disjoint. -/
theorem vertexPos_ne_edgePos {V : Type*} {G : SimpleGraph V} {w : ℕ} (C : ParseTreeCert G w)
    (v : V) (e : G.edgeSet) :
    (C.vertexPosEquiv v).val ≠ (C.edgePosEquiv e).val := fun h =>
  ParseSym.not_isForget_and_isIntroEdge _
    ⟨(C.vertexPosEquiv v).property, h ▸ (C.edgePosEquiv e).property⟩

/-- Explicit label form of `ParseTreeCert.mem_edge_iff` given `label (vertexPos v) = forget c`
and `label (edgePos e) = introEdge a b`. -/
theorem mem_edge_iff_of_label {V : Type*} {G : SimpleGraph V} {w : ℕ} (C : ParseTreeCert G w)
    {v : V} {e : G.edgeSet} {a b c : Fin (w + 1)}
    (hv : C.tree.label (C.vertexPosEquiv v).val = .forget c)
    (he : C.tree.label (C.edgePosEquiv e).val = .introEdge a b) :
    v ∈ (e : Sym2 V) ↔
      (c = a ∨ c = b) ∧
      IsLowestStrictPrefixForget C.tree c (C.vertexPosEquiv v).val (C.edgePosEquiv e).val := by
  rw [C.mem_edge_iff]
  constructor
  · rintro ⟨a', b', he', hlow | hlow⟩
    · rcases ParseSym.introEdge.inj (he.symm.trans he') with ⟨rfl, rfl⟩
      have hca : c = a := ParseSym.forget.inj (hv.symm.trans hlow.1)
      exact ⟨Or.inl hca, hca ▸ hlow⟩
    · rcases ParseSym.introEdge.inj (he.symm.trans he') with ⟨rfl, rfl⟩
      have hcb : c = b := ParseSym.forget.inj (hv.symm.trans hlow.1)
      exact ⟨Or.inr hcb, hcb ▸ hlow⟩
  · rintro ⟨rfl | rfl, hlow⟩
    · exact ⟨c, b, he, Or.inl hlow⟩
    · exact ⟨a, c, he, Or.inr hlow⟩

end ParseTreeCert

/-! ### Position bijections and lowest-strict-prefix proof -/

section ParseTreeProof

variable [DecidableEq V]

/-- Address of the unique `forget` node for `v` in an `EdgeNiceTree`. -/
private def posV : EdgeNiceTree V → V → List ℕ
  | .leaf, _ => []
  | .introduceVertex _ c, v => 0 :: posV c v
  | .introduceEdge _ _ c, v => 0 :: posV c v
  | .forget u c, v => if v = u then [] else 0 :: posV c v
  | .join l r, v => if v ∈ l.subtreeVerts then 0 :: posV l v else 1 :: posV r v

/-- Vertex forgotten at address `p` in an `EdgeNiceTree`, if `p` points to a `forget` node. -/
private def vertexAtPos : EdgeNiceTree V → List ℕ → Option V
  | .forget u _, [] => some u
  | .introduceVertex _ c, 0 :: p => vertexAtPos c p
  | .introduceEdge _ _ c, 0 :: p => vertexAtPos c p
  | .forget _ c, 0 :: p => vertexAtPos c p
  | .join l _, 0 :: p => vertexAtPos l p
  | .join _ r, 1 :: p => vertexAtPos r p
  | _, _ => none

/-- Address of the unique `introduceEdge` node for `e` in an `EdgeNiceTree`. -/
private def posE : EdgeNiceTree V → Sym2 V → List ℕ
  | .leaf, _ => []
  | .introduceVertex _ c, e => 0 :: posE c e
  | .forget _ c, e => 0 :: posE c e
  | .introduceEdge u v c, e => if e = s(u, v) then [] else 0 :: posE c e
  | .join l r, e => if e ∈ l.subtreeEdges then 0 :: posE l e else 1 :: posE r e

/-- Edge introduced at address `p`, if `p` points to an `introduceEdge` node. -/
private def edgeAtPos : EdgeNiceTree V → List ℕ → Option (Sym2 V)
  | .introduceEdge u v _, [] => some s(u, v)
  | .introduceVertex _ c, 0 :: p => edgeAtPos c p
  | .introduceEdge _ _ c, 0 :: p => edgeAtPos c p
  | .forget _ c, 0 :: p => edgeAtPos c p
  | .join l _, 0 :: p => edgeAtPos l p
  | .join _ r, 1 :: p => edgeAtPos r p
  | _, _ => none

/-- Slot table active at address `p` during top-down `toParseTreeAux`. -/
private def envAt {w : ℕ} : EdgeNiceTree V → (Fin (w + 1) → Option V) → List ℕ →
    Fin (w + 1) → Option V
  | _, env, [] => env
  | .introduceVertex v c, env, 0 :: p => envAt c (Function.update env (findSlot env v) none) p
  | .introduceEdge _ _ c, env, 0 :: p => envAt c env p
  | .forget v c, env, 0 :: p => envAt c (Function.update env (firstFreeSlot env) (some v)) p
  | .join l _, env, 0 :: p => envAt l env p
  | .join _ r, env, 1 :: p => envAt r env p
  | _, env, _ => env

/-- Helper for lifting `IsLowestStrictPrefixForget` across a single `childShift`. -/
private theorem isLowestStrictPrefixForget_childShift {w : ℕ} {f : (ParseAlpha w).Symbol}
    {children : Fin ((ParseAlpha w).rank f) → RTree (ParseAlpha w)}
    {i : Fin ((ParseAlpha w).rank f)} {c : Fin (w + 1)} {p q : (children i).Pos}
    (h : IsLowestStrictPrefixForget (children i) c p q) :
    IsLowestStrictPrefixForget (RTree.node f children) c
      (RTree.childShift i p) (RTree.childShift i q) := by
  refine ⟨by simpa using h.1, List.cons_prefix_cons.mpr ⟨rfl, h.2.1⟩,
    fun heq => h.2.2.1 (Subtype.ext (List.cons.inj (congrArg Subtype.val heq)).2), ?_⟩
  intro r hpr hrq hrp hrq_ne
  rcases RTree.pos_cases_node r with rfl | ⟨j, r', rfl⟩
  · exact absurd (List.prefix_nil.mp hpr) (List.cons_ne_nil _ _)
  · have hij : i = j := Fin.ext (List.cons_prefix_cons.mp hpr).1
    subst hij
    rw [RTree.label_childShift]
    exact h.2.2.2 r' (List.cons_prefix_cons.mp hpr).2 (List.cons_prefix_cons.mp hrq).2
      (fun h' => hrp (h' ▸ rfl)) (fun h' => hrq_ne (h' ▸ rfl))

/-- Lift a "no `forget c` strictly above `p'`" invariant across a single `childShift`. -/
private theorem no_forget_childShift {w : ℕ} {f : (ParseAlpha w).Symbol}
    {children : Fin ((ParseAlpha w).rank f) → RTree (ParseAlpha w)}
    {i : Fin ((ParseAlpha w).rank f)} {c : Fin (w + 1)} {p' : (children i).Pos}
    (hroot : f ≠ .forget c)
    (hno : ∀ q : (children i).Pos, q.val <+: p'.val → q ≠ p' → (children i).label q ≠ .forget c) :
    ∀ q : (RTree.node f children).Pos,
      q.val <+: (RTree.childShift i p').val → q ≠ RTree.childShift i p' →
      (RTree.node f children).label q ≠ .forget c := by
  intro q hqp hne
  rcases RTree.pos_cases_node q with rfl | ⟨j, q', rfl⟩
  · simpa only [RTree.label_rootPos, RTree.rootSym_node] using hroot
  · have hij : j = i := Fin.ext (List.cons_prefix_cons.mp hqp).1
    subst hij
    simpa only [RTree.label_childShift] using
      hno q' (List.cons_prefix_cons.mp hqp).2 (fun h => hne (h ▸ rfl))

private theorem label_cons_unary {w : ℕ} {f : ParseSym w}
    {t : RTree (ParseAlpha w)} {p : List ℕ} (hp : (t.subtree? p).isSome)
    (hp' : ((RTree.node (A := ParseAlpha w) f fun _ => t).subtree? (0 :: p)).isSome)
    (hf : f.rank = 1 := by rfl) :
    (RTree.node (A := ParseAlpha w) f fun _ => t).label ⟨0 :: p, hp'⟩ = t.label ⟨p, hp⟩ :=
  @RTree.label_childShift (ParseAlpha w) f (fun _ => t)
    ⟨0, by simp [hf]⟩ ⟨p, hp⟩

private theorem label_cons_join {w : ℕ} {tL tR : RTree (ParseAlpha w)} (k : Fin 2)
    {p : List ℕ} (hp : ((if k.val = 0 then tL else tR).subtree? p).isSome)
    (hp' : ((RTree.node (A := ParseAlpha w) ParseSym.join
      fun i => if i.val = 0 then tL else tR).subtree? (k.val :: p)).isSome) :
    (RTree.node (A := ParseAlpha w) ParseSym.join
        fun i => if i.val = 0 then tL else tR).label ⟨k.val :: p, hp'⟩ =
      (if k.val = 0 then tL else tR).label ⟨p, hp⟩ :=
  @RTree.label_childShift (ParseAlpha w) ParseSym.join (fun i => if i.val = 0 then tL else tR)
    k ⟨p, hp⟩

private theorem envAt_inr_unary {w : ℕ} {f : ParseSym w} (hf : f.rank = 1)
    {t : RTree (ParseAlpha w)} {c : Fin (w + 1)} {pv : List ℕ} {p' : t.Pos}
    (hpv : (t.subtree? pv).isSome) (hlow : IsLowestStrictPrefixForget t c ⟨pv, hpv⟩ p') :
    ∃ hpv' : ((RTree.node (A := ParseAlpha w) f fun _ => t).subtree? (0 :: pv)).isSome,
      IsLowestStrictPrefixForget (RTree.node (A := ParseAlpha w) f fun _ => t) c ⟨0 :: pv, hpv'⟩
        (@RTree.childShift (ParseAlpha w) f (fun _ => t) ⟨0, by simp [hf]⟩ p') :=
  ⟨by simpa [RTree.subtree?_cons, hf] using hpv,
    @isLowestStrictPrefixForget_childShift w f (fun _ => t) ⟨0, by simp [hf]⟩ c ⟨pv, hpv⟩ p' hlow⟩

private theorem envAt_inr_join {w : ℕ} {tL tR : RTree (ParseAlpha w)} (k : Fin 2)
    {c : Fin (w + 1)} {pv : List ℕ} {p' : (if k.val = 0 then tL else tR).Pos}
    (hpv : ((if k.val = 0 then tL else tR).subtree? pv).isSome)
    (hlow : IsLowestStrictPrefixForget (if k.val = 0 then tL else tR) c ⟨pv, hpv⟩ p') :
    ∃ hpv' : ((RTree.node (A := ParseAlpha w) ParseSym.join
        fun i => if i.val = 0 then tL else tR).subtree? (k.val :: pv)).isSome,
      IsLowestStrictPrefixForget (RTree.node (A := ParseAlpha w) ParseSym.join
          fun i => if i.val = 0 then tL else tR) c ⟨k.val :: pv, hpv'⟩
        (@RTree.childShift (ParseAlpha w) ParseSym.join
          (fun i => if i.val = 0 then tL else tR) k p') :=
  ⟨by simpa [RTree.subtree?_cons, k.isLt] using hpv,
    @isLowestStrictPrefixForget_childShift w ParseSym.join
      (fun i => if i.val = 0 then tL else tR) k c ⟨pv, hpv⟩ p' hlow⟩

private theorem isLowestStrictPrefixForget_root_forget {w : ℕ} {c : Fin (w + 1)}
    {t : RTree (ParseAlpha w)} {p' : t.Pos}
    (hno : ∀ q : t.Pos, q.val <+: p'.val → q ≠ p' → t.label q ≠ .forget c) :
    ∃ hp0 : ((RTree.node (A := ParseAlpha w) (.forget c) fun _ => t).subtree? []).isSome,
      IsLowestStrictPrefixForget (RTree.node (A := ParseAlpha w) (.forget c) fun _ => t) c
        ⟨[], hp0⟩
        (@RTree.childShift (ParseAlpha w) (.forget c) (fun _ => t) ⟨0, Nat.zero_lt_one⟩ p') := by
  refine ⟨rfl, rfl, List.nil_prefix, fun h => List.cons_ne_nil _ _ (congrArg Subtype.val h).symm,
    fun r _ hrp hr0 hrp_ne => ?_⟩
  rcases RTree.pos_cases_node r with rfl | ⟨j, r', rfl⟩
  · exact absurd rfl hr0
  · obtain rfl : j = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    exact hno r' (List.cons_prefix_cons.mp hrp).2 (fun h => hrp_ne (h ▸ rfl))

private theorem posV_spec {G : SimpleGraph V} {w : ℕ} (T : EdgeNiceTree V) (hvalid : T.LocalValid G)
    (env : Fin (w + 1) → Option V) {v : V} (hv : v ∈ T.subtreeVerts \ T.bag) :
    ∃ hp : ((toParseTreeAux w T env).subtree? (posV T v)).isSome,
      ((toParseTreeAux w T env).label ⟨posV T v, hp⟩).isForget = true ∧
      vertexAtPos T (posV T v) = some v := by
  induction T generalizing env with
  | leaf => simp [EdgeNiceTree.subtreeVerts] at hv
  | introduceVertex u c ih =>
    have hv' : v ∈ c.subtreeVerts \ c.bag := by
      simp only [EdgeNiceTree.subtreeVerts, EdgeNiceTree.bag, Finset.mem_sdiff,
        Finset.mem_insert, not_or] at hv ⊢
      exact ⟨hv.1.resolve_left hv.2.1, hv.2.2⟩
    obtain ⟨hp, hf, hve⟩ := ih hvalid.2 _ hv'
    refine ⟨by simpa [posV, toParseTreeAux] using hp, ?_, hve⟩
    simp only [posV, toParseTreeAux]
    exact (congrArg ParseSym.isForget (label_cons_unary hp _ rfl)).trans hf
  | introduceEdge u x c ih =>
    obtain ⟨hp, hf, hve⟩ := ih hvalid.2.2.2.2 env hv
    refine ⟨by simpa [posV, toParseTreeAux] using hp, ?_, hve⟩
    simp only [posV, toParseTreeAux]
    exact (congrArg ParseSym.isForget (label_cons_unary hp _ rfl)).trans hf
  | forget u c ih =>
    by_cases hvu : v = u
    · subst hvu
      refine ⟨by simp [posV], ?_, by simp [posV, vertexAtPos]⟩
      simp only [posV, ↓reduceIte, toParseTreeAux]
      exact rfl
    · have hv' : v ∈ c.subtreeVerts \ c.bag := by
        simp only [EdgeNiceTree.subtreeVerts, EdgeNiceTree.bag, Finset.mem_sdiff,
          Finset.mem_erase, not_and] at hv ⊢
        exact ⟨hv.1, fun h => hv.2 hvu h⟩
      obtain ⟨hp, hf, hve⟩ := ih hvalid.2 _ hv'
      refine ⟨by simpa [posV, hvu, toParseTreeAux] using hp, ?_,
        by simpa [posV, hvu, vertexAtPos] using hve⟩
      simp only [posV, hvu, ↓reduceIte, toParseTreeAux]
      exact (congrArg ParseSym.isForget (label_cons_unary hp _ rfl)).trans hf
  | join l r ihL ihR =>
    simp only [EdgeNiceTree.subtreeVerts, EdgeNiceTree.bag, Finset.mem_sdiff,
      Finset.mem_union] at hv
    by_cases hvL : v ∈ l.subtreeVerts
    · obtain ⟨hp, hf, hve⟩ := ihL hvalid.2.2.2.1 env (Finset.mem_sdiff.mpr ⟨hvL, hv.2⟩)
      refine ⟨by simpa [posV, hvL, toParseTreeAux] using hp, ?_,
        by simpa [posV, hvL, vertexAtPos] using hve⟩
      simp only [posV, hvL, ↓reduceIte, toParseTreeAux]
      exact (congrArg ParseSym.isForget (label_cons_join ⟨0, Nat.zero_lt_two⟩ hp _)).trans hf
    · have hvR : v ∈ r.subtreeVerts \ r.bag :=
        Finset.mem_sdiff.mpr ⟨hv.1.resolve_left hvL, hvalid.1 ▸ hv.2⟩
      obtain ⟨hp, hf, hve⟩ := ihR hvalid.2.2.2.2 env hvR
      refine ⟨by simpa [posV, hvL, toParseTreeAux] using hp, ?_,
        by simpa [posV, hvL, vertexAtPos] using hve⟩
      simp only [posV, hvL, ↓reduceIte, toParseTreeAux]
      exact (congrArg ParseSym.isForget (label_cons_join ⟨1, Nat.one_lt_two⟩ hp _)).trans hf

private theorem mem_sdiff_introVertex {G : SimpleGraph V} {u v : V} {c : EdgeNiceTree V}
    (hvalid : (EdgeNiceTree.introduceVertex u c).LocalValid G) (hv : v ∈ c.subtreeVerts \ c.bag) :
    v ∈ (EdgeNiceTree.introduceVertex u c).subtreeVerts \ (EdgeNiceTree.introduceVertex u c).bag :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hv).1, by
    have hvu : v ≠ u := fun h => hvalid.1 (h ▸ (Finset.mem_sdiff.mp hv).1)
    simp [EdgeNiceTree.bag, hvu, (Finset.mem_sdiff.mp hv).2]⟩

private theorem mem_sdiff_forget {G : SimpleGraph V} {u v : V} {c : EdgeNiceTree V}
    (hvalid : (EdgeNiceTree.forget u c).LocalValid G) (hv : v ∈ c.subtreeVerts \ c.bag) :
    v ∈ (EdgeNiceTree.forget u c).subtreeVerts \ (EdgeNiceTree.forget u c).bag ∧ v ≠ u :=
  ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1,
    fun h => (Finset.mem_sdiff.mp hv).2 (Finset.erase_subset u _ h)⟩,
    fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hvalid.1)⟩

private theorem mem_sdiff_join_left {v : V} {l r : EdgeNiceTree V}
    (hv : v ∈ l.subtreeVerts \ l.bag) :
    v ∈ (l.join r).subtreeVerts \ (l.join r).bag ∧ v ∈ l.subtreeVerts :=
  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hv).1,
    (Finset.mem_sdiff.mp hv).2⟩, (Finset.mem_sdiff.mp hv).1⟩

private theorem mem_sdiff_join_right {G : SimpleGraph V} {v : V} {l r : EdgeNiceTree V}
    (hvalid : (l.join r).LocalValid G) (hv : v ∈ r.subtreeVerts \ r.bag) :
    v ∈ (l.join r).subtreeVerts \ (l.join r).bag ∧ v ∉ l.subtreeVerts := by
  obtain ⟨hvR, hvnb⟩ := Finset.mem_sdiff.mp hv
  exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hvR, hvalid.1.symm ▸ hvnb⟩,
    fun hvL => Finset.disjoint_left.mp hvalid.2.1
      (Finset.mem_sdiff.mpr ⟨hvL, hvalid.1.symm ▸ hvnb⟩) hvR⟩

private theorem vertexAtPos_spec {G : SimpleGraph V} {w : ℕ} (T : EdgeNiceTree V)
    (hvalid : T.LocalValid G) (env : Fin (w + 1) → Option V)
    (p : (toParseTreeAux w T env).Pos)
    (hf : ((toParseTreeAux w T env).label p).isForget = true) :
    ∃ v ∈ T.subtreeVerts \ T.bag, vertexAtPos T p.val = some v ∧ posV T v = p.val := by
  induction T generalizing env with
  | leaf =>
    rcases RTree.pos_cases_node p with rfl | ⟨i, _, _⟩
    · simp [toParseTreeAux] at hf
    · exact i.elim0
  | introduceVertex u c ih =>
    rcases RTree.pos_cases_node p with rfl | ⟨i, p', rfl⟩
    · simp [toParseTreeAux] at hf
    · obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      obtain ⟨v, hv, hve, hpos⟩ := ih hvalid.2 _ p' (by simpa [toParseTreeAux] using hf)
      exact ⟨v, mem_sdiff_introVertex hvalid hv, hve, by simp [posV, hpos]⟩
  | introduceEdge u x c ih =>
    rcases RTree.pos_cases_node p with rfl | ⟨i, p', rfl⟩
    · simp [toParseTreeAux] at hf
    · obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      obtain ⟨v, hv, hve, hpos⟩ := ih hvalid.2.2.2.2 env p' (by simpa [toParseTreeAux] using hf)
      exact ⟨v, hv, hve, by simp [posV, hpos]⟩
  | forget u c ih =>
    rcases RTree.pos_cases_node p with rfl | ⟨i, p', rfl⟩
    · exact ⟨u, Finset.mem_sdiff.mpr ⟨c.bag_subset_subtreeVerts hvalid.1,
        Finset.notMem_erase u c.bag⟩, rfl, by simp [posV]⟩
    · obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      obtain ⟨v, hv, hve, hpos⟩ := ih hvalid.2 _ p' (by simpa [toParseTreeAux] using hf)
      obtain ⟨hv', hvu⟩ := mem_sdiff_forget hvalid hv
      exact ⟨v, hv', hve, by simp [posV, hvu, hpos]⟩
  | join l r ihL ihR =>
    rcases RTree.pos_cases_node p with rfl | ⟨i, p', rfl⟩
    · simp [toParseTreeAux] at hf
    · fin_cases i
      · obtain ⟨v, hv, hve, hpos⟩ := ihL hvalid.2.2.2.1 env p' (by simpa [toParseTreeAux] using hf)
        obtain ⟨hv', hvL⟩ := mem_sdiff_join_left hv
        exact ⟨v, hv', hve, by simp [posV, hvL, hpos]⟩
      · obtain ⟨v, hv, hve, hpos⟩ := ihR hvalid.2.2.2.2 env p' (by simpa [toParseTreeAux] using hf)
        obtain ⟨hv', hv_notL⟩ := mem_sdiff_join_right hvalid hv
        exact ⟨v, hv', hve, by simp [posV, hv_notL, hpos]⟩

private theorem posE_spec {G : SimpleGraph V} {w : ℕ} (T : EdgeNiceTree V) (hvalid : T.LocalValid G)
    (env : Fin (w + 1) → Option V) {e : Sym2 V} (he : e ∈ T.subtreeEdges) :
    ∃ hp : ((toParseTreeAux w T env).subtree? (posE T e)).isSome,
      ((toParseTreeAux w T env).label ⟨posE T e, hp⟩).isIntroEdge = true ∧
      edgeAtPos T (posE T e) = some e := by
  induction T generalizing env with
  | leaf => cases he
  | introduceVertex u c ih =>
    obtain ⟨hp, hf, hee⟩ := ih hvalid.2 _ he
    refine ⟨by simpa [posE, toParseTreeAux] using hp, ?_, hee⟩
    simp only [posE, toParseTreeAux]
    exact (congrArg ParseSym.isIntroEdge (label_cons_unary hp _ rfl)).trans hf
  | forget u c ih =>
    obtain ⟨hp, hf, hee⟩ := ih hvalid.2 _ he
    refine ⟨by simpa [posE, toParseTreeAux] using hp, ?_, hee⟩
    simp only [posE, toParseTreeAux]
    exact (congrArg ParseSym.isIntroEdge (label_cons_unary hp _ rfl)).trans hf
  | introduceEdge u v c ih =>
    by_cases heq : e = s(u, v)
    · subst heq
      refine ⟨by simp [posE], ?_, by simp [posE, edgeAtPos]⟩
      simp only [posE, ↓reduceIte, toParseTreeAux]
      exact rfl
    · have he' : e ∈ c.subtreeEdges := (List.mem_cons.mp he).resolve_left heq
      obtain ⟨hp, hf, hee⟩ := ih hvalid.2.2.2.2 env he'
      refine ⟨by simpa [posE, heq, toParseTreeAux] using hp, ?_,
        by simpa [posE, heq, edgeAtPos] using hee⟩
      simp only [posE, heq, ↓reduceIte, toParseTreeAux]
      exact (congrArg ParseSym.isIntroEdge (label_cons_unary hp _ rfl)).trans hf
  | join l r ihL ihR =>
    by_cases heL : e ∈ l.subtreeEdges
    · obtain ⟨hp, hf, hee⟩ := ihL hvalid.2.2.2.1 env heL
      refine ⟨by simpa [posE, heL, toParseTreeAux] using hp, ?_,
        by simpa [posE, heL, edgeAtPos] using hee⟩
      simp only [posE, heL, ↓reduceIte, toParseTreeAux]
      exact (congrArg ParseSym.isIntroEdge (label_cons_join ⟨0, Nat.zero_lt_two⟩ hp _)).trans hf
    · have heR : e ∈ r.subtreeEdges := (List.mem_append.mp he).resolve_left heL
      obtain ⟨hp, hf, hee⟩ := ihR hvalid.2.2.2.2 env heR
      refine ⟨by simpa [posE, heL, toParseTreeAux] using hp, ?_,
        by simpa [posE, heL, edgeAtPos] using hee⟩
      simp only [posE, heL, ↓reduceIte, toParseTreeAux]
      exact (congrArg ParseSym.isIntroEdge (label_cons_join ⟨1, Nat.one_lt_two⟩ hp _)).trans hf

private theorem edgeAtPos_spec {G : SimpleGraph V} {w : ℕ} (T : EdgeNiceTree V)
    (hvalid : T.LocalValid G) (hmax : T.maxBagCard ≤ w + 1)
    (env : Fin (w + 1) → Option V) (henv : SlotMapValid T.bag env)
    (p : (toParseTreeAux w T env).Pos)
    (hf : ((toParseTreeAux w T env).label p).isIntroEdge = true) :
    ∃ (u v : V) (a b : Fin (w + 1)),
      s(u, v) ∈ T.subtreeEdges ∧
      edgeAtPos T p.val = some s(u, v) ∧
      posE T s(u, v) = p.val ∧
      (toParseTreeAux w T env).label p = .introEdge a b ∧
      envAt T env p.val a = some u ∧
      envAt T env p.val b = some v := by
  induction T generalizing env with
  | leaf =>
    rcases RTree.pos_cases_node p with rfl | ⟨i, _, _⟩
    · simp [toParseTreeAux] at hf
    · exact i.elim0
  | introduceVertex x c ih =>
    rcases RTree.pos_cases_node p with rfl | ⟨i, p', rfl⟩
    · simp [toParseTreeAux] at hf
    · obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      obtain ⟨u, v, a, b, hmem, hedge, hpos, hlab, hau, hbv⟩ :=
        ih hvalid.2 ((le_max_right _ _).trans hmax) _
          (slotMapValid_intro_child hvalid henv) p' (by simpa [toParseTreeAux] using hf)
      exact ⟨u, v, a, b, hmem, hedge, by simp [posE, hpos],
        by simpa [toParseTreeAux] using hlab, hau, hbv⟩
  | introduceEdge u v c ih =>
    rcases RTree.pos_cases_node p with rfl | ⟨i, p', rfl⟩
    · refine ⟨u, v, findSlot env u, findSlot env v, List.mem_cons_self, rfl, by simp [posE], rfl,
        apply_findSlot_eq_some ((henv.2 u).mpr hvalid.2.1),
        apply_findSlot_eq_some ((henv.2 v).mpr hvalid.2.2.1)⟩
    · obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      obtain ⟨u', v', a, b, hmem, hedge, hpos, hlab, hau, hbv⟩ :=
        ih hvalid.2.2.2.2 hmax env henv p' (by simpa [toParseTreeAux] using hf)
      have hne : s(u', v') ≠ s(u, v) := fun h => hvalid.2.2.2.1 (h ▸ hmem)
      exact ⟨u', v', a, b, List.mem_cons_of_mem _ hmem, hedge, by simp [posE, hne, hpos],
        by simpa [toParseTreeAux] using hlab, hau, hbv⟩
  | forget x c ih =>
    rcases RTree.pos_cases_node p with rfl | ⟨i, p', rfl⟩
    · simp [toParseTreeAux] at hf
    · obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      obtain ⟨u, v, a, b, hmem, hedge, hpos, hlab, hau, hbv⟩ :=
        ih hvalid.2 ((le_max_right _ _).trans hmax) _
          (slotMapValid_forget_child hvalid hmax henv) p' (by simpa [toParseTreeAux] using hf)
      exact ⟨u, v, a, b, hmem, hedge, by simp [posE, hpos],
        by simpa [toParseTreeAux] using hlab, hau, hbv⟩
  | join l r ihL ihR =>
    rcases RTree.pos_cases_node p with rfl | ⟨i, p', rfl⟩
    · simp [toParseTreeAux] at hf
    · have hmaxL : l.maxBagCard ≤ w + 1 :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hmax
      have hmaxR : r.maxBagCard ≤ w + 1 :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hmax
      fin_cases i
      · obtain ⟨u, v, a, b, hmem, hedge, hpos, hlab, hau, hbv⟩ :=
          ihL hvalid.2.2.2.1 hmaxL env henv p' (by simpa [toParseTreeAux] using hf)
        exact ⟨u, v, a, b, List.mem_append_left _ hmem, hedge, by simp [posE, hmem, hpos],
          by simpa [toParseTreeAux] using hlab, hau, hbv⟩
      · obtain ⟨u, v, a, b, hmem, hedge, hpos, hlab, hau, hbv⟩ :=
          ihR hvalid.2.2.2.2 hmaxR env (hvalid.1 ▸ henv) p' (by simpa [toParseTreeAux] using hf)
        have hnotL : s(u, v) ∉ l.subtreeEdges := fun hL => hvalid.2.2.1 hL hmem
        exact ⟨u, v, a, b, List.mem_append_right _ hmem, hedge, by simp [posE, hnotL, hpos],
          by simpa [toParseTreeAux] using hlab, hau, hbv⟩

private theorem envAt_root_case {w : ℕ} {T : EdgeNiceTree V} {env : Fin (w + 1) → Option V}
    (henv : SlotMapValid T.bag env) {c : Fin (w + 1)} {v : V} (hslot : env c = some v) :
    v ∈ T.bag ∧ env c = some v ∧
      ∀ q : (toParseTreeAux w T env).Pos, q.val <+: (toParseTreeAux w T env).rootPos.val →
        q ≠ (toParseTreeAux w T env).rootPos → (toParseTreeAux w T env).label q ≠ .forget c :=
  ⟨(henv.2 v).mp ⟨c, hslot⟩, hslot,
    fun _ hqp hne => absurd (Subtype.ext (List.prefix_nil.mp hqp)) hne⟩

/-- Core top-down invariant: if slot `c` holds vertex `v` at position `p` in `toParseTreeAux`, then
either `v` is already active in slot `c` at the root bag (with no `forget c` strictly above `p`),
or `v` is forgotten inside `T` at `posV T v`, which is the lowest strict prefix of `p` labeled
`forget c`. -/
private theorem envAt_eq_some_cases {G : SimpleGraph V} {w : ℕ} (T : EdgeNiceTree V)
    (hvalid : T.LocalValid G) (hmax : T.maxBagCard ≤ w + 1)
    (env : Fin (w + 1) → Option V) (henv : SlotMapValid T.bag env)
    (p : (toParseTreeAux w T env).Pos) (c : Fin (w + 1)) (v : V)
    (hslot : envAt T env p.val c = some v) :
    (v ∈ T.bag ∧ env c = some v ∧
      ∀ q : (toParseTreeAux w T env).Pos, q.val <+: p.val → q ≠ p →
        (toParseTreeAux w T env).label q ≠ .forget c) ∨
    (v ∈ T.subtreeVerts \ T.bag ∧
      ∃ hpv : ((toParseTreeAux w T env).subtree? (posV T v)).isSome,
        IsLowestStrictPrefixForget (toParseTreeAux w T env) c ⟨posV T v, hpv⟩ p) := by
  induction T generalizing env with
  | leaf =>
    exact (RTree.pos_cases_node p).elim
      (fun h => h.symm ▸ Or.inl (envAt_root_case henv (by rwa [h] at hslot))) fun ⟨i, _⟩ => i.elim0
  | introduceVertex u child ih =>
    rcases RTree.pos_cases_node p with rfl | ⟨i, p', rfl⟩
    · exact Or.inl (envAt_root_case henv hslot)
    · obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      rcases ih hvalid.2 ((le_max_right _ _).trans hmax) _
          (slotMapValid_intro_child hvalid henv) p' hslot with ⟨hvB, hce, hno⟩ | ⟨hvf, hpv, hlow⟩
      · have hca : c ≠ findSlot env u := fun h => by simp [h] at hce
        exact Or.inl ⟨Finset.mem_insert_of_mem hvB, by rwa [Function.update_of_ne hca] at hce,
          no_forget_childShift (by simp) hno⟩
      · exact Or.inr ⟨mem_sdiff_introVertex hvalid hvf, envAt_inr_unary rfl hpv hlow⟩
  | introduceEdge u x child ih =>
    rcases RTree.pos_cases_node p with rfl | ⟨i, p', rfl⟩
    · exact Or.inl (envAt_root_case henv hslot)
    · obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      rcases ih hvalid.2.2.2.2 hmax env henv p' hslot with ⟨hvB, hce, hno⟩ | ⟨hvf, hpv, hlow⟩
      · exact Or.inl ⟨hvB, hce, no_forget_childShift (by simp) hno⟩
      · exact Or.inr ⟨hvf, envAt_inr_unary rfl hpv hlow⟩
  | forget u child ih =>
    rcases RTree.pos_cases_node p with rfl | ⟨i, p', rfl⟩
    · exact Or.inl (envAt_root_case henv hslot)
    · obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      have henv' := slotMapValid_forget_child hvalid hmax henv
      rcases ih hvalid.2 ((le_max_right _ _).trans hmax) _ henv' p' hslot with
        ⟨hvB, hce, hno⟩ | ⟨hvf, hpv, hlow⟩
      · by_cases hca : c = firstFreeSlot env
        · obtain ⟨rfl, rfl⟩ : c = firstFreeSlot env ∧ u = v :=
            ⟨hca, Option.some.inj (by simpa [hca] using hce)⟩
          refine Or.inr ⟨Finset.mem_sdiff.mpr ⟨child.bag_subset_subtreeVerts hvalid.1,
            Finset.notMem_erase _ _⟩, ?_⟩
          simpa only [posV, ↓reduceIte, toParseTreeAux] using
            isLowestStrictPrefixForget_root_forget hno
        · rw [Function.update_of_ne hca] at hce
          exact Or.inl ⟨Finset.mem_erase.mpr ⟨fun h => hca (henv'.1 c _ u
            (by rw [Function.update_of_ne hca, hce, h]) (Function.update_self _ _ _)), hvB⟩, hce,
            no_forget_childShift (by simp [Ne.symm hca]) hno⟩
      · obtain ⟨hvf', hvu⟩ := mem_sdiff_forget hvalid hvf
        exact Or.inr ⟨hvf', by
          simpa only [posV, hvu, ↓reduceIte, toParseTreeAux] using envAt_inr_unary rfl hpv hlow⟩
  | join l r ihL ihR =>
    rcases RTree.pos_cases_node p with rfl | ⟨i, p', rfl⟩
    · exact Or.inl (envAt_root_case henv hslot)
    · fin_cases i
      · rcases ihL hvalid.2.2.2.1 (((le_max_left _ _).trans (le_max_right _ _)).trans hmax)
            env henv p' hslot with ⟨hvB, hce, hno⟩ | ⟨hvf, hpv, hlow⟩
        · exact Or.inl ⟨hvB, hce, no_forget_childShift (by simp) hno⟩
        · obtain ⟨hvf', hvL⟩ := mem_sdiff_join_left hvf
          exact Or.inr ⟨hvf', by
            simpa only [posV, hvL, ↓reduceIte, toParseTreeAux] using
              envAt_inr_join ⟨0, Nat.zero_lt_two⟩ hpv hlow⟩
      · rcases ihR hvalid.2.2.2.2 (((le_max_right _ _).trans (le_max_right _ _)).trans hmax)
            env (hvalid.1 ▸ henv) p' hslot with ⟨hvB, hce, hno⟩ | ⟨hvf, hpv, hlow⟩
        · exact Or.inl ⟨hvalid.1.symm ▸ hvB, hce, no_forget_childShift (by simp) hno⟩
        · obtain ⟨hvf', hv_notL⟩ := mem_sdiff_join_right hvalid hvf
          exact Or.inr ⟨hvf', by
            simpa only [posV, hv_notL, ↓reduceIte, toParseTreeAux] using
              envAt_inr_join ⟨1, Nat.one_lt_two⟩ hpv hlow⟩

private theorem slotMapValid_root_none [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (E : EdgeNiceTreeDecomposition G) (w : ℕ) :
    SlotMapValid E.tree.bag (fun _ : Fin (w + 1) => (none : Option V)) :=
  ⟨(fun _ _ _ h _ => by cases h), fun v => by simp [E.bag_root]⟩

private def parseTreeVertexEquiv [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (E : EdgeNiceTreeDecomposition G) (w : ℕ) :
    V ≃ {p : (toParseTree w E.tree).Pos // ((toParseTree w E.tree).label p).isForget = true} :=
  have hposV := fun v : V =>
    posV_spec (w := w) E.tree E.localValid (fun _ => none) (by simp [E.verts_eq, E.bag_root] :
      v ∈ E.tree.subtreeVerts \ E.tree.bag)
  have hvis := fun p : {p : (toParseTree w E.tree).Pos //
      ((toParseTree w E.tree).label p).isForget = true} =>
    Option.isSome_iff_exists.mpr (by
      obtain ⟨v, _, hv, _⟩ := vertexAtPos_spec E.tree E.localValid _ p.val p.property
      exact ⟨v, hv⟩)
  { toFun := fun v => ⟨⟨posV E.tree v, (hposV v).1⟩, (hposV v).2.1⟩
    invFun := fun p => (vertexAtPos E.tree p.val.val).get (hvis p)
    left_inv := fun v => Option.some.inj ((Option.some_get _).trans (hposV v).2.2)
    right_inv := fun p =>
      let ⟨_, _, hv, hpos⟩ := vertexAtPos_spec E.tree E.localValid _ p.val p.property
      Subtype.ext (Subtype.ext ((congrArg (posV E.tree)
        (Option.some.inj ((Option.some_get (hvis p)).trans hv))).trans hpos)) }

private theorem edgeAtPos_of_introEdge [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (E : EdgeNiceTreeDecomposition G) (w : ℕ) (hw : E.width ≤ w)
    (p : {p : (toParseTree w E.tree).Pos // ((toParseTree w E.tree).label p).isIntroEdge = true}) :
    ∃ e : G.edgeSet, edgeAtPos E.tree p.val.val = some e.val ∧ posE E.tree e.val = p.val.val := by
  obtain ⟨u, v, _, _, hmem, he, hpos, -⟩ := edgeAtPos_spec E.tree E.localValid
    (Nat.sub_le_iff_le_add.mp hw) _ (slotMapValid_root_none E w) p.val p.property
  exact ⟨⟨s(u, v), SimpleGraph.mem_edgeFinset.mp ((E.edges_cover _).mp hmem)⟩, he, hpos⟩

private def parseTreeEdgeEquiv [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (E : EdgeNiceTreeDecomposition G) (w : ℕ) (hw : E.width ≤ w) :
    G.edgeSet ≃
      {p : (toParseTree w E.tree).Pos // ((toParseTree w E.tree).label p).isIntroEdge = true} :=
  have hposE := fun e : G.edgeSet => posE_spec (w := w) E.tree E.localValid (fun _ => none)
    ((E.edges_cover e.val).mpr (SimpleGraph.mem_edgeFinset.mpr e.property))
  have heis := fun p : {p : (toParseTree w E.tree).Pos //
      ((toParseTree w E.tree).label p).isIntroEdge = true} =>
    Option.isSome_iff_exists.mpr (by
      obtain ⟨e, he, _⟩ := edgeAtPos_of_introEdge E w hw p
      exact ⟨e.val, he⟩)
  { toFun := fun e => ⟨⟨posE E.tree e.val, (hposE e).1⟩, (hposE e).2.1⟩
    invFun := fun p => ⟨(edgeAtPos E.tree p.val.val).get (heis p), by
      obtain ⟨e, he, _⟩ := edgeAtPos_of_introEdge E w hw p
      exact (Option.some.inj ((Option.some_get (heis p)).trans he)).symm ▸ e.property⟩
    left_inv := fun e => Subtype.ext (Option.some.inj ((Option.some_get _).trans (hposE e).2.2))
    right_inv := fun p =>
      let ⟨_, he, hpos⟩ := edgeAtPos_of_introEdge E w hw p
      Subtype.ext (Subtype.ext ((congrArg (posE E.tree)
        (Option.some.inj ((Option.some_get (heis p)).trans he))).trans hpos)) }

private theorem parseTreeCert_mem_edge_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (E : EdgeNiceTreeDecomposition G) (w : ℕ) (hw : E.width ≤ w) (v : V) (e : G.edgeSet) :
    v ∈ (e : Sym2 V) ↔
      ∃ a b : Fin (w + 1),
        (toParseTree w E.tree).label (parseTreeEdgeEquiv E w hw e).val = .introEdge a b ∧
        (IsLowestStrictPrefixForget (toParseTree w E.tree) a
            (parseTreeVertexEquiv E w v).val (parseTreeEdgeEquiv E w hw e).val ∨
          IsLowestStrictPrefixForget (toParseTree w E.tree) b
            (parseTreeVertexEquiv E w v).val (parseTreeEdgeEquiv E w hw e).val) := by
  have hmax : E.tree.maxBagCard ≤ w + 1 := Nat.sub_le_iff_le_add.mp hw
  have hposE := posE_spec (w := w) E.tree E.localValid (fun _ => none)
    ((E.edges_cover e.val).mpr (SimpleGraph.mem_edgeFinset.mpr e.property))
  obtain ⟨u, u', a, b, _, hedge, _, hlab, hau, hbu'⟩ :=
    edgeAtPos_spec E.tree E.localValid hmax _ (slotMapValid_root_none E w)
      (parseTreeEdgeEquiv E w hw e).val (parseTreeEdgeEquiv E w hw e).property
  have he_eq : e.val = s(u, u') := Option.some.inj (hposE.2.2.symm.trans hedge)
  have hlow_of : ∀ {c : Fin (w + 1)} {x : V},
      envAt E.tree (fun _ => none) (parseTreeEdgeEquiv E w hw e).val.val c = some x →
      IsLowestStrictPrefixForget (toParseTree w E.tree) c
        (parseTreeVertexEquiv E w x).val (parseTreeEdgeEquiv E w hw e).val := fun hslot => by
    rcases envAt_eq_some_cases E.tree E.localValid hmax _ (slotMapValid_root_none E w)
        (parseTreeEdgeEquiv E w hw e).val _ _ hslot with ⟨hxB, -⟩ | ⟨_, _, hlow⟩
    · exact absurd hxB (E.bag_root ▸ Finset.notMem_empty _)
    · dsimp only [parseTreeVertexEquiv, toParseTree]
      exact hlow
  have hlow_u := hlow_of hau
  have hlow_u' := hlow_of hbu'
  rw [he_eq, Sym2.mem_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨a, b, hlab, Or.inl hlow_u⟩
    · exact ⟨a, b, hlab, Or.inr hlow_u'⟩
  · rintro ⟨a', b', hlab', hlow | hlow⟩
    · rcases ParseSym.introEdge.inj (hlab.symm.trans hlab') with ⟨rfl, rfl⟩
      exact Or.inl ((parseTreeVertexEquiv E w).injective (Subtype.ext (hlow.unique hlow_u)))
    · rcases ParseSym.introEdge.inj (hlab.symm.trans hlab') with ⟨rfl, rfl⟩
      exact Or.inr ((parseTreeVertexEquiv E w).injective (Subtype.ext (hlow.unique hlow_u')))

/-- Build a bundled `ParseTreeCert G w` from any `EdgeNiceTreeDecomposition G` of width `≤ w`. -/
def toParseTreeCert [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (E : EdgeNiceTreeDecomposition G) (w : ℕ) (hw : E.width ≤ w) : ParseTreeCert G w where
  tree := toParseTree w E.tree
  vertexPosEquiv := parseTreeVertexEquiv E w
  edgePosEquiv := parseTreeEdgeEquiv E w hw
  mem_edge_iff := parseTreeCert_mem_edge_iff E w hw

/-- The underlying ranked tree of `toParseTreeCert E w hw` is `toParseTree w E.tree`. -/
@[simp, scoped grind =] theorem toParseTreeCert_tree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (E : EdgeNiceTreeDecomposition G) (w : ℕ) (hw : E.width ≤ w) :
    (toParseTreeCert E w hw).tree = toParseTree w E.tree := by rfl

end ParseTreeProof

/-- Computable parse-tree certificate directly from a `SimpleGraph.RootedTreeDecomposition`
on `[LinearOrder V]`. -/
@[expose] def toParseTreeCertOfRooted [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (R : G.RootedTreeDecomposition n) (w : ℕ) (hw : R.width ≤ w) :
    ParseTreeCert G w :=
  toParseTreeCert (toEdgeNiceTree R) w ((toEdgeNiceTree_width_le R).trans hw)

/-- The underlying ranked tree of `toParseTreeCertOfRooted R w hw` is
`toParseTree w (toEdgeNiceTree R).tree`. -/
@[simp, scoped grind =] theorem toParseTreeCertOfRooted_tree [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (R : G.RootedTreeDecomposition n)
    (w : ℕ) (hw : R.width ≤ w) :
    (toParseTreeCertOfRooted R w hw).tree = toParseTree w (toEdgeNiceTree R).tree := by rfl

/-- Linear tree-size bound for `toParseTreeCertOfRooted`: at most `(4 * R.width + 5) * (|V| + 1)`
nodes. -/
theorem size_toParseTreeCertOfRooted_le [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (R : G.RootedTreeDecomposition n) (w : ℕ) (hw : R.width ≤ w) :
    (toParseTreeCertOfRooted R w hw).tree.size ≤ (4 * R.width + 5) * (Fintype.card V + 1) := by
  simpa only [toParseTreeCertOfRooted_tree, size_toParseTree, EdgeNiceTreeDecomposition.size]
    using toEdgeNiceTree_size_le R

end SlotAssignment

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

private example : Fintype.card (ParseSym 0) = 5 := by decide

private example : Fintype.card (ParseSym 2) = 17 := by decide

private example : (toParseTree 0 (.leaf : EdgeNiceTree Empty)).size = 1 := rfl

private example :
    let T : EdgeNiceTree (Fin 2) :=
      .forget 0 (.forget 1 (.introduceEdge 0 1 (.introduceVertex 1 (.introduceVertex 0 .leaf))))
    (toParseTree 1 T).size = 6 := rfl

private example :
    let G : SimpleGraph (Fin 2) := ⊤
    let T : EdgeNiceTree (Fin 2) :=
      .forget 0 (.forget 1 (.introduceEdge 0 1 (.introduceVertex 1 (.introduceVertex 0 .leaf))))
    let E : EdgeNiceTreeDecomposition G :=
      { tree := T
        localValid := by
          simp [T, G, EdgeNiceTree.LocalValid, EdgeNiceTree.bag, EdgeNiceTree.subtreeVerts,
            EdgeNiceTree.subtreeEdges]
        bag_root := by decide
        verts_eq := by decide
        edges_cover := by
          intro e
          induction e using Sym2.ind with
          | _ a b =>
            fin_cases a <;> fin_cases b <;>
              simp [T, G, EdgeNiceTree.subtreeEdges] }
    (toParseTreeCert E 1 (by decide)).tree.size = 6 := by
  simp only [toParseTreeCert_tree, size_toParseTree]
  rfl

end Witnesses

end Cslib.Logic.GraphMSO
