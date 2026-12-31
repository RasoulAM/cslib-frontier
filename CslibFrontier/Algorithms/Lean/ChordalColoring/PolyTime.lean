/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.ChordalColoring.Basic
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Algorithms.Lean.LexBFS.Chordal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.AllDistinctPairs
public import CslibFrontier.Computability.Complexity.Problems.ChromaticNumber
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Problems.Graph.FastAdj
import CslibFrontier.Foundations.Data.Array.SetGrow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.Enum

/-!
# Polynomial-time chordal recognition and coloring

Original multi-tape Turing-machine certificates for LexBFS, greedy coloring, and their deciders,
using `encGraph` and `encChromaticNumber` with binary vertex identifiers and color bounds.
For compiled execution, unconditional `@[csimp]` implementations (`lexBFSGraphImpl`,
`chordalColorsGraphImpl`, `isChordalDecideImpl`, and `chordalKColoringDecideImpl`) share a single
hash-indexed, strictly decreasing deduplicated adjacency representation built in expected
`O(|V| + |E|)` time, then run array-backed ordered-tree partition-refinement LexBFS,
earliest-later-neighbor PEO verification, and timestamped greedy coloring in deterministic
`O(|V| + |E|)` time while preserving exact output equality on every input.
Graphs are induced on declared vertices: duplicates and loops are ignored, edges are undirected,
and empty graphs and zero color bounds are allowed.

## Main definitions

* `Cslib.Algorithms.Lean.ChordalColoring.lexBFSGraph`, `.lexBFSGraphImpl`: LexBFS on declared
  vertices and its expected `O(|V| + |E|)` partition-refinement compiler implementation.
* `Cslib.Algorithms.Lean.ChordalColoring.chordalColorsGraph`, `.chordalColorsGraphImpl`:
  LexBFS greedy coloring and its expected `O(|V| + |E|)` timestamped compiler implementation.
* `Cslib.Algorithms.Lean.ChordalColoring.isChordalDecide`, `.isChordalDecideImpl`: chordal
  recognition decider and its expected `O(|V| + |E|)` compiler implementation.
* `Cslib.Algorithms.Lean.ChordalColoring.chordalKColoringDecide`,
  `.chordalKColoringDecideImpl`: chordal `k`-colorability decider and its expected `O(|V| + |E|)`
  compiler implementation.

## Main results

* `Cslib.Algorithms.Lean.ChordalColoring.chordalGraphs_mem_P`: chordal recognition is in `P`.
* `Cslib.Algorithms.Lean.ChordalColoring.chordalKColoring_mem_P`: chordal `k`-colorability
  is in `P`.
* `Cslib.Algorithms.Lean.ChordalColoring.lexBFSGraph_eq_lexBFSGraphImpl`,
  `.chordalColorsGraph_eq_chordalColorsGraphImpl`,
  `.isChordalDecide_eq_isChordalDecideImpl`,
  `.chordalKColoringDecide_eq_chordalKColoringDecideImpl`: unconditional `@[csimp]` theorems
  replacing the Turing-machine list algorithms with the expected `O(|V| + |E|)` compiled
  implementations (deterministic `O(|V| + |E|)` after hash-based vertex indexing).
-/

public section

namespace Cslib.Algorithms.Lean.ChordalColoring

open SimpleGraph Cslib.ForMathlib.SimpleGraph Cslib.Complexity
  Cslib.Algorithms.Lean.LexBFS Turing.MultiTapeTM
open Cslib.ForMathlib.Finset (firstMissing firstMissing_lt firstMissing_notMem
  mem_of_lt_firstMissing)

attribute [local instance 2000] LinearOrder.toDecidableLT

/-- The graphs whose declared vertices induce a chordal graph. -/
@[expose] def ChordalGraphs : Set Graph :=
  {G | IsChordal G.induced}

/-- Chordal instances of `ChromaticNumber`. -/
@[expose] def ChordalKColoring : Set ChromaticNumberInstance :=
  {x | x.graph ∈ ChordalGraphs ∧ x ∈ ChromaticNumber}

private def pickStep (p : Graph × List ℕ) (b u : ℕ) : ℕ :=
  if Cslib.BitString.binaryValue (label p.1.adjBool p.2 b) <
    Cslib.BitString.binaryValue (label p.1.adjBool p.2 u) then u else b

private def pick (G : Graph) (vis rem : List ℕ) : ℕ :=
  rem.tail.foldl (pickStep (G, vis)) (rem.headD 0)

private theorem pick_cons (G : Graph) (vis : List ℕ) (r : ℕ) (rs : List ℕ) :
    pick G vis (r :: rs) = select G.adjBool vis r rs := by
  have hfold : ∀ (rs : List ℕ) (b : ℕ),
      rs.foldl (List.argAux (fun u b => label G.adjBool vis b < label G.adjBool vis u))
        (some b) = some (rs.foldl (pickStep (G, vis)) b) := by
    intro rs
    induction rs with
    | nil =>
      intro b
      rfl
    | cons u rs ih =>
      intro b
      simp only [List.foldl_cons, List.argAux, pickStep]
      have hlt := Cslib.BitString.binaryValue_lt_iff_lt
        (x := label G.adjBool vis b) (y := label G.adjBool vis u)
        (by simp only [label, List.length_map])
      simp only [hlt]
      split_ifs <;> exact ih _
  have harg : (r :: rs).argmax (label G.adjBool vis) = some (pick G vis (r :: rs)) := by
    simpa only [List.argmax, List.foldl_cons, List.argAux, pick, List.tail_cons,
      List.headD_cons] using hfold rs r
  have hsel : select G.adjBool vis r rs ∈ (r :: rs).argmax (label G.adjBool vis) :=
    Option.get_mem _
  rw [harg] at hsel
  exact Option.mem_some_iff.mp hsel

/-- LexBFS state. -/
private structure SearchState where
  /-- Selected vertices, in visiting order. -/
  visited : List ℕ
  /-- Unselected vertices, in input order. -/
  remaining : List ℕ

/-- Framed visited and remaining lists of binary vertex identifiers, in that order. -/
private enc_structure encSearchState : SearchState where
  visited : (encList encNat),
  remaining : (encList encNat)

attribute [local fun_prop] encSearchState_visited_polyTime encSearchState_remaining_polyTime
  encSearchState_mk_polyTime

private def lexStep (G : Graph) (s : SearchState) : SearchState :=
  if s.remaining.isEmpty then s else
    let v := pick G s.visited s.remaining
    ⟨s.visited ++ [v], s.remaining.filter fun w => w != v⟩

/-- LexBFS on the distinct declared vertices of an encoded graph. -/
def lexBFSGraph (G : Graph) : List ℕ :=
  ((lexStep G)^[G.distinctVertices.length] ⟨[], G.distinctVertices⟩).visited

/-- Agreement with the existing LexBFS implementation. -/
theorem lexBFSGraph_eq (G : Graph) :
    lexBFSGraph G = lexBFS G.adjBool G.distinctVertices := by
  have h := iterate_eq_lexBFS G.adjBool SearchState.mk (lexStep G)
    (fun vis r rs hnd => by
      rw [hnd.erase_eq_filter]
      simp [lexStep, pick_cons]) (Graph.nodup_distinctVertices G)
  exact congrArg SearchState.visited h

private def unusedColor (l : List ℕ) : ℕ :=
  firstMissing l.length l.toFinset

private theorem unusedColor_eq (l : List ℕ) :
    unusedColor l = firstMissing l.toFinset.card l.toFinset := by
  unfold unusedColor
  have h₁ := firstMissing_notMem l.toFinset_card_le
  have h₂ := firstMissing_notMem (le_refl l.toFinset.card)
  apply Nat.le_antisymm
  · by_contra h
    exact h₂ (mem_of_lt_firstMissing (Nat.lt_of_not_ge h))
  · by_contra h
    exact h₁ (mem_of_lt_firstMissing (Nat.lt_of_not_ge h))

private theorem unusedColor_le_length (l : List ℕ) : unusedColor l ≤ l.length :=
  Nat.le_of_lt_succ (firstMissing_lt _ _)

private def colorStep (G : Graph) (acc : List (ℕ × ℕ)) (v : ℕ) : List (ℕ × ℕ) :=
  (v, unusedColor ((acc.filter fun e => G.adjBool v e.1).map Prod.snd)) :: acc

private theorem foldl_colorStep (G : Graph) {σ : List ℕ} (hnd : σ.Nodup) :
    σ.reverse.foldl (colorStep G) [] = σ.map fun w => (w, GreedyColoring.greedy G.adjBool σ w) := by
  induction σ with
  | nil => rfl
  | cons v rest ih =>
    obtain ⟨hv, hnd⟩ := List.nodup_cons.mp hnd
    rw [List.reverse_cons, List.foldl_append, ih hnd, List.foldl_cons, List.foldl_nil, colorStep,
      List.map_cons, GreedyColoring.greedy_cons, Function.update_self, List.filter_map,
      List.map_map]
    have hset : ((rest.filter (G.adjBool v)).map
        (GreedyColoring.greedy G.adjBool rest)).toFinset =
        (rest.toFinset.filter fun w => G.adjBool v w).image
          (GreedyColoring.greedy G.adjBool rest) := by
      ext c
      simp
    simp only [Function.comp_def]
    rw [unusedColor_eq, hset]
    congr 1
    apply List.map_congr_left
    intro w hw
    simp only [Function.update_of_ne (show w ≠ v from fun h => hv (h ▸ hw))]

private def colorsOfOrder (G : Graph) (order : List ℕ) : List (ℕ × ℕ) :=
  order.foldl (colorStep G) []

/-- Vertex-color pairs in reverse LexBFS order, colored in visiting order. -/
def chordalColorsGraph (G : Graph) : List (ℕ × ℕ) :=
  colorsOfOrder G (lexBFSGraph G)

/-- Agreement with the existing chordal coloring. -/
theorem chordalColorsGraph_eq (G : Graph) :
    chordalColorsGraph G = (lexBFS G.adjBool G.distinctVertices).reverse.map
      fun w => (w, chordalColoring G.adjBool G.distinctVertices w) := by
  have h := foldl_colorStep G (σ := (lexBFS G.adjBool G.distinctVertices).reverse)
    (List.nodup_reverse.mpr (nodup_lexBFS (Graph.nodup_distinctVertices G)))
  rw [List.reverse_reverse] at h
  rw [chordalColorsGraph, colorsOfOrder, lexBFSGraph_eq, h]
  rfl

private def laterNeighbors (G : Graph) (σ : List ℕ) (p : ℕ × ℕ) : List ℕ :=
  (σ.drop (p.2 + 1)).filter (G.adjBool p.1)

private def peoCheck (G : Graph) (σ : List ℕ) : Bool :=
  σ.zipIdx.all fun p => (laterNeighbors G σ p).allDistinctPairs G.adjBool

private theorem mem_drop_succ {σ : List ℕ} {i : ℕ} {a : ℕ} :
    a ∈ σ.drop (i + 1) ↔ ∃ j, ∃ hj : j < σ.length, i < j ∧ σ[j] = a := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨i + 1 + m, by omega, by omega, rfl⟩
  · rintro ⟨j, hj, hij, rfl⟩
    exact ⟨j - (i + 1), by omega, by
      congr 1
      omega⟩

private theorem peoCheck_eq_true_iff (G : Graph) {σ : List ℕ} (hnd : σ.Nodup) :
    peoCheck G σ = true ↔ IsPerfectEliminationOrder G.toSimpleGraph σ := by
  have hset (i : Fin σ.length) :
      {v | v ∈ laterNeighbors G σ (σ[i], i)} =
        {v | ∃ j : Fin σ.length, i < j ∧ σ[j] = v ∧ G.toSimpleGraph.Adj σ[i] v} := by
    ext v
    simp only [laterNeighbors, List.mem_filter, Graph.adjBool_eq_true_iff, mem_drop_succ]
    constructor
    · rintro ⟨⟨j, hj, hij, hjv⟩, hadj⟩
      exact ⟨⟨j, hj⟩, hij, hjv, hadj⟩
    · rintro ⟨j, hij, hjv, hadj⟩
      exact ⟨⟨j, j.isLt, hij, hjv⟩, hadj⟩
  simp only [peoCheck, List.all_eq_true, List.forall_mem_zipIdx',
    List.allDistinctPairs_eq_true_iff]
  constructor
  · intro h
    refine ⟨hnd, fun i => ?_⟩
    rw [← hset i]
    simpa only [Fin.getElem_fin, Graph.adjBool_eq_true_iff] using h i i.isLt
  · intro h i hi
    have hs := hset ⟨i, hi⟩
    simp only [Fin.getElem_fin] at hs
    rw [hs]
    simpa only [Fin.getElem_fin, Graph.adjBool_eq_true_iff] using h.clique ⟨i, hi⟩

/-- Recognize chordality by checking the reversed LexBFS order. -/
def isChordalDecide (G : Graph) : Bool :=
  peoCheck G (lexBFSGraph G).reverse

/-- Decide chordality and colorability within the given bound. -/
def chordalKColoringDecide (x : ChromaticNumberInstance) : Bool :=
  let order := lexBFSGraph x.graph
  peoCheck x.graph order.reverse &&
    (colorsOfOrder x.graph order).all fun e => decide (e.2 < x.colors)

private theorem setOf_mem_distinctVertices (G : Graph) :
    {v | v ∈ G.distinctVertices} = {v | v ∈ G.vertices} :=
  Set.ext fun _ => Graph.mem_distinctVertices

theorem mem_chordalGraphs_iff (G : Graph) : G ∈ ChordalGraphs ↔ isChordalDecide G = true := by
  rw [isChordalDecide, lexBFSGraph_eq, peoCheck_eq_true_iff G
    (List.nodup_reverse.mpr (nodup_lexBFS (Graph.nodup_distinctVertices G))),
    ← isChordal_induce_iff (fun u _ v _ => Graph.adjBool_eq_true_iff G u v)
      (Graph.nodup_distinctVertices G),
    setOf_mem_distinctVertices]
  rfl

theorem mem_chordalKColoring_iff (x : ChromaticNumberInstance) :
    x ∈ ChordalKColoring ↔ chordalKColoringDecide x = true := by
  obtain ⟨G, k⟩ := x
  change _ ↔ (isChordalDecide G &&
    (chordalColorsGraph G).all fun e => decide (e.2 < k)) = true
  rw [Bool.and_eq_true, ← mem_chordalGraphs_iff]
  simp only [ChordalKColoring, Set.mem_ofPred_eq, mem_ChromaticNumber_iff]
  refine and_congr_right fun hG => ?_
  have hG' : IsChordal (G.toSimpleGraph.induce {v | v ∈ G.distinctVertices}) := by
    rw [setOf_mem_distinctVertices]
    exact hG
  simp only [chordalColorsGraph_eq, List.all_eq_true, List.mem_map, List.mem_reverse, mem_lexBFS,
    Graph.mem_distinctVertices, decide_eq_true_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  rw [mem_KColoring_iff]
  constructor
  · rintro ⟨c, hck, hc⟩ w hw
    let c' : (G.toSimpleGraph.induce {v | v ∈ G.distinctVertices}).Coloring (Fin k) :=
      SimpleGraph.Coloring.mk (fun v => ⟨c v, hck v (Graph.mem_distinctVertices.mp v.property)⟩)
        (fun {u v} huv he => hc u (Graph.mem_distinctVertices.mp u.property)
          v (Graph.mem_distinctVertices.mp v.property) huv (congrArg Fin.val he))
    exact lt_of_coloring (fun u _ v _ => Graph.adjBool_eq_true_iff G u v) hG' c'
      (Graph.mem_distinctVertices.mpr hw)
  · intro h
    let c := coloring G.distinctVertices
      (fun u _ v _ => Graph.adjBool_eq_true_iff G u v)
    exact ⟨chordalColoring G.adjBool G.distinctVertices, h,
      fun u hu v hv huv => c.valid (v := ⟨u, Graph.mem_distinctVertices.mpr hu⟩)
        (w := ⟨v, Graph.mem_distinctVertices.mpr hv⟩) huv⟩

/-- A framed `encGraph` followed by a framed list of binary vertex identifiers. -/
private abbrev encGraphWithVertices : Graph × List ℕ ↪ List Bool :=
  encProd encGraph (encList encNat)

/-- Framed pairs of a framed binary vertex identifier followed by a binary color. -/
abbrev encVertexColors : List (ℕ × ℕ) ↪ List Bool := encList (encProd encNat encNat)

private theorem computableInPolyTime_pickStep :
    ComputableInPolyTime (fun | ((p, b), u) => pickStep p b u)
      (encProd (encProd encGraphWithVertices encNat) encNat) encNat := by
  unfold pickStep label
  fun_prop

private theorem computableInPolyTime_pick :
    ComputableInPolyTime (fun | ((G, vis), rem) => pick G vis rem)
      (encProd encGraphWithVertices (encList encNat)) encNat := by
  unfold pick
  have hpar : ComputableInPolyTime (Prod.fst : (Graph × List ℕ) × List ℕ → Graph × List ℕ)
      (encProd encGraphWithVertices (encList encNat))
      (encProd encGraph (encList encNat)) := by fun_prop
  have hlist : ComputableInPolyTime (fun x : (Graph × List ℕ) × List ℕ => x.2.tail)
      (encProd encGraphWithVertices (encList encNat)) (encList encNat) := by
    fun_prop
  have hinit : ComputableInPolyTime (fun x : (Graph × List ℕ) × List ℕ => x.2.headD 0)
      (encProd encGraphWithVertices (encList encNat)) encNat := by fun_prop
  refine ComputableInPolyTime.foldlWith_of_bounded_growth (step := pickStep)
    hpar hlist hinit computableInPolyTime_pickStep PolyBounded.self ?_
  intro x b u hu
  have hu' := (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
    x.2 _ (List.mem_of_mem_tail hu))
  have hx := length_encProd (enc₁ := encGraphWithVertices) (enc₂ := encList encNat) x
  unfold pickStep
  split_ifs <;> omega

@[local fun_prop]
private theorem computableInPolyTime_pick_comp {γ : Type} {enc : γ ↪ List Bool} {G : γ → Graph}
    {vis rem : γ → List ℕ} (hG : ComputableInPolyTime G enc encGraph)
    (hvis : ComputableInPolyTime vis enc (encList encNat))
    (hrem : ComputableInPolyTime rem enc (encList encNat)) :
    ComputableInPolyTime (fun x => pick (G x) (vis x) (rem x)) enc encNat := by
  exact computableInPolyTime_pick.comp ((hG.prod hvis).prod hrem)

private theorem computableInPolyTime_lexStep :
    ComputableInPolyTime (fun p : Graph × SearchState => lexStep p.1 p.2)
      (encProd encGraph encSearchState) encSearchState := by
  unfold lexStep
  fun_prop

private theorem lexStep_invariant (G : Graph) {s : SearchState}
    (h : (s.visited ++ s.remaining).Perm G.distinctVertices ∧ s.remaining.Nodup) :
    ((lexStep G s).visited ++ (lexStep G s).remaining).Perm G.distinctVertices ∧
      (lexStep G s).remaining.Nodup := by
  obtain ⟨vis, rem⟩ := s
  obtain ⟨hperm, hnd⟩ := h
  obtain _ | ⟨r, rs⟩ := rem
  · exact ⟨hperm, hnd⟩
  have hmem : pick G vis (r :: rs) ∈ r :: rs := by
    rw [pick_cons]
    exact select_mem _ _ _ _
  have hfilter : (r :: rs).filter (fun v => v != pick G vis (r :: rs)) =
      (r :: rs).erase (pick G vis (r :: rs)) := by
    rw [hnd.erase_eq_filter]
  simp only [lexStep, List.isEmpty_cons, Bool.false_eq_true, ite_false, hfilter]
  refine ⟨?_, hnd.erase _⟩
  refine List.Perm.trans ?_ hperm
  rw [List.append_assoc]
  exact List.Perm.append_left _ (List.perm_cons_erase hmem).symm

/-- LexBFS is polynomial time. -/
theorem computableInPolyTime_lexBFSGraph :
    ComputableInPolyTime lexBFSGraph encGraph (encList encNat) := by
  have hcount : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph
      encUnary := by
    have := Graph.computableInPolyTime_distinctVertices
    fun_prop
  have hinit : ComputableInPolyTime (fun G : Graph => (⟨[], G.distinctVertices⟩ : SearchState))
      encGraph encSearchState := by
    have := Graph.computableInPolyTime_distinctVertices
    fun_prop
  have hE := ComputableInPolyTime.polyBounded_length Graph.computableInPolyTime_distinctVertices
  obtain ⟨hloop, -⟩ := ComputableInPolyTime.iterateWith_spec (par := id) (step := lexStep)
    ComputableInPolyTime.id' hcount hinit computableInPolyTime_lexStep
    (fun G _ s => (s.visited ++ s.remaining).Perm G.distinctVertices ∧ s.remaining.Nodup)
    (fun G => ⟨List.Perm.refl _, Graph.nodup_distinctVertices G⟩)
    (fun G _ _ _ h => lexStep_invariant G h)
    (size := fun G => 2 * (encList encNat G.distinctVertices).length + 1)
    (by growth_poly)
    (fun G _ s _ h => by
      have hlen := (h.1.map (fun v => 2 * (encNat v).length + 1)).sum_eq
      rw [encSearchState_apply, length_encProd]
      dsimp only
      simp only [length_encList, List.map_append, List.sum_append] at hlen ⊢
      omega)
  exact encSearchState_visited_polyTime hloop

@[local fun_prop]
private theorem computableInPolyTime_lexBFSGraph_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Graph}
    (hG : ComputableInPolyTime G enc encGraph) :
    ComputableInPolyTime (fun x => lexBFSGraph (G x)) enc (encList encNat) :=
  computableInPolyTime_lexBFSGraph.comp hG

private theorem computableInPolyTime_unusedColor :
    ComputableInPolyTime unusedColor (encList encNat) encNat := by
  unfold unusedColor firstMissing
  simp only [List.mem_toFinset]
  have hr : ComputableInPolyTime (fun l : List ℕ => List.range (l.length + 1)) (encList encNat)
      (encList encUnary) := by fun_prop
  have hc : ComputableInPolyTime (fun l : List ℕ => l.map fun i => i) (encList encUnary)
      (encList encNat) := by fun_prop
  have hb : ComputableInPolyTime (fun l : List ℕ => List.range (l.length + 1)) (encList encNat)
      (encList encNat) := by
    simpa only [Function.comp_def, List.map_id'] using hc.comp hr
  have ht : ComputableInPolyTime (fun p : List ℕ × ℕ => decide (p.2 ∉ p.1))
      (encProd (encList encNat) encNat) encBool := by fun_prop
  have hf := ComputableInPolyTime.findWithInput (test := fun l n => decide (n ∉ l)) hb ht
  exact ComputableInPolyTime.optionGetDWithInput hf (by fun_prop)

@[local fun_prop]
private theorem computableInPolyTime_unusedColor_comp {γ : Type} {enc : γ ↪ List Bool}
    {l : γ → List ℕ}
    (hl : ComputableInPolyTime l enc (encList encNat)) :
    ComputableInPolyTime (fun x => unusedColor (l x)) enc encNat :=
  computableInPolyTime_unusedColor.comp hl

private theorem computableInPolyTime_colorStep :
    ComputableInPolyTime
      (fun | ((G, acc), v) => colorStep G acc v)
      (encProd (encProd encGraph encVertexColors) encNat)
      encVertexColors := by
  unfold colorStep
  fun_prop

private theorem computableInPolyTime_colorsOfOrder :
    ComputableInPolyTime (fun p : Graph × List ℕ => colorsOfOrder p.1 p.2)
      encGraphWithVertices encVertexColors := by
  unfold colorsOfOrder
  have hinit : ComputableInPolyTime (fun _ : Graph × List ℕ => ([] : List (ℕ × ℕ)))
      encGraphWithVertices encVertexColors := by fun_prop
  have hE := ComputableInPolyTime.polyBounded_length
    (ComputableInPolyTime.snd encGraph (encList encNat))
  obtain ⟨hfold, -⟩ := ComputableInPolyTime.foldlWith_spec
    (par := Prod.fst) (list := Prod.snd) (step := colorStep)
    (by fun_prop) (by fun_prop) hinit
    computableInPolyTime_colorStep
    (fun _ consumed state => state.length = consumed.length ∧
      ∀ e ∈ state, e.1 ∈ consumed ∧ e.2 ≤ consumed.length)
    (fun _ => ⟨rfl, by simp⟩)
    (fun G consumed state v _ ⟨hlen, hst⟩ => by
      refine ⟨by simp [colorStep, hlen], fun e he => ?_⟩
      simp only [colorStep, List.mem_cons] at he
      rcases he with rfl | he
      · refine ⟨by simp, ?_⟩
        have := unusedColor_le_length ((state.filter fun e => G.1.adjBool v e.1).map Prod.snd)
        have := List.length_filter_le (fun e => G.1.adjBool v e.1) state
        simp only [List.length_map, List.length_append, List.length_singleton] at *
        omega
      · obtain ⟨h₁, h₂⟩ := hst e he
        exact ⟨List.mem_append_left _ h₁, by
          simp
          omega⟩)
    (size := fun G => (encList encNat G.2).length *
      (2 * (3 * (encList encNat G.2).length + 1) + 1))
    (by growth_poly)
    (fun G consumed state hpre ⟨hlen, hst⟩ => by
      have hsub : consumed.length ≤ G.2.length := hpre.length_le
      have hvs := length_le_length_encList encNat G.2
      refine (length_encList_le _ state (b := 3 * (encList encNat G.2).length + 1)
        fun e he => ?_).trans (Nat.mul_le_mul_right _ (by omega))
      obtain ⟨h₁, h₂⟩ := hst e he
      have h₁' := (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
        G.2 _ (hpre.subset h₁))
      have h₂' := length_encNat_le_self e.2
      rw [length_encProd]
      omega)
  exact hfold

@[local fun_prop]
private theorem computableInPolyTime_colorsOfOrder_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Graph} {order : γ → List ℕ} (hG : ComputableInPolyTime G enc encGraph)
    (horder : ComputableInPolyTime order enc (encList encNat)) :
    ComputableInPolyTime (fun x => colorsOfOrder (G x) (order x)) enc encVertexColors :=
  computableInPolyTime_colorsOfOrder.comp (g := fun x => (G x, order x)) (hG.prod horder)

/-- The greedy coloring is polynomial time. -/
theorem computableInPolyTime_chordalColorsGraph :
    ComputableInPolyTime chordalColorsGraph encGraph encVertexColors := by
  unfold chordalColorsGraph
  fun_prop

private theorem computableInPolyTime_laterNeighbors :
    ComputableInPolyTime
      (fun | ((G, order), p) => laterNeighbors G order p)
      (encProd encGraphWithVertices (encProd encNat encUnary)) (encList encNat) := by
  unfold laterNeighbors
  fun_prop

private theorem computableInPolyTime_peoCheck :
    ComputableInPolyTime (fun p : Graph × List ℕ => peoCheck p.1 p.2)
      encGraphWithVertices encBool := by
  have hl : ComputableInPolyTime (fun p : Graph × List ℕ => p.2.zipIdx)
      encGraphWithVertices (encList (encProd encNat encUnary)) := by fun_prop
  apply ComputableInPolyTime.allWithInput hl
  exact ComputableInPolyTime.allDistinctPairsWithInput
    computableInPolyTime_laterNeighbors (by fun_prop)

@[local fun_prop]
private theorem computableInPolyTime_peoCheck_comp {γ : Type} {enc : γ ↪ List Bool} {G : γ → Graph}
    {σ : γ → List ℕ} (hG : ComputableInPolyTime G enc encGraph)
    (hσ : ComputableInPolyTime σ enc (encList encNat)) :
    ComputableInPolyTime (fun x => peoCheck (G x) (σ x)) enc encBool :=
  computableInPolyTime_peoCheck.comp (hG.prod hσ)

theorem computableInPolyTime_isChordalDecide :
    ComputableInPolyTime isChordalDecide encGraph encBool := by
  unfold isChordalDecide
  fun_prop

theorem computableInPolyTime_chordalKColoringDecide :
    ComputableInPolyTime chordalKColoringDecide encChromaticNumber encBool := by
  have hinput := ComputableInPolyTime.fst encChromaticNumber (encList encNat)
  have hgraph := encChromaticNumber_graph_polyTime hinput
  have hbound := encChromaticNumber_colors_polyTime hinput
  have horder := ComputableInPolyTime.snd encChromaticNumber (encList encNat)
  have hchecks : ComputableInPolyTime (fun p : ChromaticNumberInstance × List ℕ =>
      peoCheck p.1.graph p.2.reverse &&
        (colorsOfOrder p.1.graph p.2).all fun e => decide (e.2 < p.1.colors))
      (encProd encChromaticNumber (encList encNat)) encBool := by
    apply ComputableInPolyTime.bool_and'
    · exact computableInPolyTime_peoCheck_comp hgraph (by fun_prop)
    · apply ComputableInPolyTime.allWithInput
        (computableInPolyTime_colorsOfOrder_comp hgraph horder)
      exact ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd _ _).snd'
        (hbound.comp (ComputableInPolyTime.fst _ _))
  have hprepare : ComputableInPolyTime (fun x : ChromaticNumberInstance =>
      (x, lexBFSGraph x.graph)) encChromaticNumber
      (encProd encChromaticNumber (encList encNat)) :=
    ComputableInPolyTime.id'.prod (computableInPolyTime_lexBFSGraph.comp
      (encChromaticNumber_graph_polyTime ComputableInPolyTime.id'))
  have h := hchecks.comp hprepare
  unfold chordalKColoringDecide
  simpa only [Function.comp_def] using h

/-- Chordal recognition is in `P`. -/
theorem chordalGraphs_mem_P : ChordalGraphs ∈ P encGraph :=
  mem_P.mpr ⟨isChordalDecide, computableInPolyTime_isChordalDecide, mem_chordalGraphs_iff⟩

/-- Chordal colorability with a binary color bound is in `P`. -/
theorem chordalKColoring_mem_P : ChordalKColoring ∈ P encChromaticNumber :=
  mem_P.mpr ⟨chordalKColoringDecide, computableInPolyTime_chordalKColoringDecide,
    mem_chordalKColoring_iff⟩

private def fan : Graph :=
  ⟨[0, 1, 2, 3, 4], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4)]⟩

private def square : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]⟩

private example : lexBFSGraph fan = [0, 1, 2, 3, 4] := by decide

private example : chordalColorsGraph fan = [(4, 2), (3, 1), (2, 2), (1, 1), (0, 0)] := by decide

private example : isChordalDecide fan = true ∧
    chordalKColoringDecide ⟨fan, 3⟩ = true ∧
    chordalKColoringDecide ⟨fan, 2⟩ = false := by decide

-- Colorability does not imply chordality.
private example : isChordalDecide square = false ∧
    chordalKColoringDecide ⟨square, 4⟩ = false := by decide

private example : chordalKColoringDecide ⟨⟨[], []⟩, 0⟩ = true ∧
    chordalKColoringDecide ⟨⟨[7], []⟩, 0⟩ = false ∧
    chordalKColoringDecide ⟨⟨[7], []⟩, 1⟩ = true := by decide

-- Duplicate vertices, loops, and reversed edges.
private example : chordalKColoringDecide ⟨⟨[0, 1, 0], [(0, 0), (1, 0)]⟩, 2⟩ = true ∧
    chordalKColoringDecide ⟨⟨[0, 1, 0], [(0, 0), (1, 0)]⟩, 1⟩ = false := by decide

-- Undeclared endpoints are ignored.
private example : chordalKColoringDecide ⟨⟨[0, 1], [(0, 8), (8, 1)]⟩, 1⟩ = true := by decide

-- Binary color bounds are not enumerated.
private example : chordalKColoringDecide ⟨fan, 2 ^ 80⟩ = true := by decide

-- Binary vertex identifiers are not enumerated.
private example : chordalKColoringDecide ⟨⟨[0, 2 ^ 80], [(0, 2 ^ 80)]⟩, 2⟩ = true := by decide

/-! ### Expected `O(|V| + |E|)` array-backed compiler implementations (`@[csimp]`) -/

section Compiled

open Cslib.ForMathlib.Array (setGrow getD_setGrow)

/-! #### 1. Indexed deduplicated adjacency lists (expected `O(|V| + |E|)`) -/

private structure FastGraph where
  verts : Array ℕ
  adj : Array (List ℕ)

private def fillVerts (idx : Std.HashMap ℕ ℕ) (vs : List ℕ) (a : Array ℕ) : Array ℕ :=
  vs.foldl (init := a) fun acc v =>
    match idx[v]? with
    | some i => acc.set! i v
    | none => acc

private def consIfNew (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | h :: t => if h == i then h :: t else i :: h :: t

private def insertAdjDesc (i : ℕ) (acc : Array (List ℕ)) (ws : List ℕ) : Array (List ℕ) :=
  ws.foldl (init := acc) fun a w => a.modify w (consIfNew i)

private def buildAdjDescLoop (n : ℕ) (raw : Array (List ℕ)) (i : ℕ) (acc : Array (List ℕ)) :
    Array (List ℕ) :=
  if _ : i < n then
    buildAdjDescLoop n raw (i + 1) (insertAdjDesc i acc (raw.getD i []))
  else acc
termination_by n - i

private def buildFastGraph (G : Graph) : FastGraph :=
  let idx := Graph.indexVerts G.vertices
  let n := idx.size
  let verts := fillVerts idx G.vertices (Array.replicate n 0)
  let raw := Graph.collectAdj idx G.edges (Array.replicate n [])
  let adj := buildAdjDescLoop n raw 0 (Array.replicate n [])
  ⟨verts, adj⟩

private theorem getD_set!_eq {α : Type*} (a : Array α) (i j : ℕ) (d x : α) (hi : i < a.size) :
    (a.set! i x).getD j d = if j = i then x else a.getD j d := by
  simpa [setGrow, hi, Array.set!_eq_setIfInBounds] using getD_setGrow a i j d x

private theorem getD_push_eq {α : Type*} (a : Array α) (j : ℕ) (d x : α) :
    (a.push x).getD j d = if j = a.size then x else a.getD j d := by
  simpa [setGrow] using getD_setGrow a a.size j d x

private theorem getD_modify_eq {α : Type*} (a : Array α) (k j : ℕ) (d : α) (f : α → α)
    (hk : k < a.size) :
    (a.modify k f).getD j d = if j = k then f (a.getD k d) else a.getD j d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_modify]
  by_cases hjk : j = k
  · subst hjk
    simp [Array.getElem?_eq_getElem hk]
  · simp [hjk, Ne.symm hjk]

private theorem fillVerts_spec (idx : Std.HashMap ℕ ℕ) (dv : List ℕ)
    (hidx : ∀ (v i : ℕ), idx[v]? = some i ↔ dv[i]? = some v) :
    ∀ (vs : List ℕ) (a : Array ℕ), a.size = dv.length →
      (fillVerts idx vs a).size = dv.length ∧
      ∀ i (hi : i < dv.length),
        ((∃ v ∈ vs, idx[v]? = some i) → (fillVerts idx vs a).getD i 0 = dv[i]) ∧
        ((¬∃ v ∈ vs, idx[v]? = some i) → (fillVerts idx vs a).getD i 0 = a.getD i 0)
  | [], a, ha => ⟨ha, fun _ _ => ⟨(fun ⟨_, hv, _⟩ => nomatch hv), fun _ => rfl⟩⟩
  | v :: vs, a, ha => by
    have hstep : fillVerts idx (v :: vs) a =
        fillVerts idx vs (match idx[v]? with | some i => a.set! i v | none => a) := rfl
    rw [hstep]
    cases hv : idx[v]? with
    | none =>
      obtain ⟨hsz, hget⟩ := fillVerts_spec idx dv hidx vs a ha
      refine ⟨hsz, fun i hi => ⟨fun ⟨w, hw, hwi⟩ => ?_, fun hno => ?_⟩⟩
      · rcases List.mem_cons.mp hw with rfl | hmem
        · simp [hv] at hwi
        · exact (hget i hi).1 ⟨w, hmem, hwi⟩
      · exact (hget i hi).2 fun ⟨w, hmem, hwi⟩ => hno ⟨w, List.mem_cons_of_mem _ hmem, hwi⟩
    | some k =>
      have hdv : dv[k]? = some v := (hidx v k).mp hv
      have hk : k < dv.length := (List.getElem?_eq_some_iff.mp hdv).1
      have ha' : (a.set! k v).size = dv.length := by simpa using ha
      obtain ⟨hsz, hget⟩ := fillVerts_spec idx dv hidx vs (a.set! k v) ha'
      refine ⟨hsz, fun i hi => ⟨fun ⟨w, hw, hwi⟩ => ?_, fun hno => ?_⟩⟩
      · by_cases hin : ∃ u ∈ vs, idx[u]? = some i
        · exact (hget i hi).1 hin
        · rw [(hget i hi).2 hin, getD_set!_eq a k i 0 v (ha ▸ hk)]
          rcases List.mem_cons.mp hw with rfl | hmem
          · have hik : i = k := Option.some.inj (hwi.symm.trans hv)
            subst hik
            simp only [↓reduceIte]
            exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hdv).symm
          · exact (hin ⟨w, hmem, hwi⟩).elim
      · have hne : i ≠ k := fun h => hno ⟨v, List.mem_cons_self, h ▸ hv⟩
        rw [(hget i hi).2 (fun ⟨u, hu, hui⟩ => hno ⟨u, List.mem_cons_of_mem _ hu, hui⟩),
          getD_set!_eq a k i 0 v (ha ▸ hk)]
        simp only [hne, ↓reduceIte]

private theorem consIfNew_spec (i : ℕ) {l : List ℕ} (hp : l.Pairwise (· > ·))
    (hle : ∀ x ∈ l, x ≤ i) :
    (consIfNew i l).Pairwise (· > ·) ∧ (∀ x ∈ consIfNew i l, x ≤ i) ∧
      ∀ x, x ∈ consIfNew i l ↔ x = i ∨ x ∈ l := by
  cases l with
  | nil => simp [consIfNew]
  | cons h t =>
    simp only [consIfNew]
    by_cases hhi : h = i
    · subst hhi
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨hp, hle, fun x => ⟨Or.inr, fun hx => hx.elim (· ▸ List.mem_cons_self) id⟩⟩
    · simp only [beq_eq_false_iff_ne.mpr hhi, Bool.false_eq_true, ↓reduceIte]
      have hlt : h < i := Nat.lt_of_le_of_ne (hle h List.mem_cons_self) hhi
      have hall : ∀ y ∈ h :: t, i > y := fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hlt
        · exact Nat.lt_trans ((List.pairwise_cons.mp hp).1 y hy) hlt
      exact ⟨List.pairwise_cons.mpr ⟨hall, hp⟩,
        fun x hx => (List.mem_cons.mp hx).elim (· ▸ le_rfl) (hle x), fun _ => List.mem_cons⟩

private theorem insertAdjDesc_spec (i : ℕ) :
    ∀ (ws : List ℕ) (acc : Array (List ℕ)),
      (∀ w < acc.size, (acc.getD w []).Pairwise (· > ·) ∧ ∀ x ∈ acc.getD w [], x ≤ i) →
      (insertAdjDesc i acc ws).size = acc.size ∧
      ∀ w < acc.size,
        ((insertAdjDesc i acc ws).getD w []).Pairwise (· > ·) ∧
        (∀ x ∈ (insertAdjDesc i acc ws).getD w [], x ≤ i) ∧
        ∀ x, x ∈ (insertAdjDesc i acc ws).getD w [] ↔ x ∈ acc.getD w [] ∨ (x = i ∧ w ∈ ws)
  | [], acc, hinv => ⟨rfl, fun w hw => ⟨(hinv w hw).1, (hinv w hw).2, by simp [insertAdjDesc]⟩⟩
  | w₀ :: ws, acc, hinv => by
    let acc1 := acc.modify w₀ (consIfNew i)
    have hrec : insertAdjDesc i acc (w₀ :: ws) = insertAdjDesc i acc1 ws := rfl
    have hsz1 : acc1.size = acc.size := Array.size_modify
    have hget1 : ∀ w < acc.size,
        acc1.getD w [] = if w = w₀ then consIfNew i (acc.getD w []) else acc.getD w [] := by
      intro w hw
      by_cases hw0 : w₀ < acc.size
      · rw [show acc1 = acc.modify w₀ (consIfNew i) from rfl, getD_modify_eq acc w₀ w [] _ hw0]
        split_ifs with hww
        · subst hww
          rfl
        · rfl
      · have hne : w ≠ w₀ := by omega
        simp only [acc1, hne, ↓reduceIte, Array.getD_eq_getD_getElem?, Array.getElem?_modify,
          Ne.symm hne]
    have hinv1 : ∀ w < acc1.size, (acc1.getD w []).Pairwise (· > ·) ∧
        ∀ x ∈ acc1.getD w [], x ≤ i := by
      intro w hw
      have hw' : w < acc.size := hsz1 ▸ hw
      rw [hget1 w hw']
      by_cases hww : w = w₀
      · subst hww
        simp only [↓reduceIte]
        exact ⟨(consIfNew_spec i (hinv w hw').1 (hinv w hw').2).1,
          (consIfNew_spec i (hinv w hw').1 (hinv w hw').2).2.1⟩
      · simp only [hww, ↓reduceIte]
        exact hinv w hw'
    obtain ⟨hsz, hres⟩ := insertAdjDesc_spec i ws acc1 hinv1
    rw [hrec]
    refine ⟨hsz.trans hsz1, fun w hw => ?_⟩
    obtain ⟨hp, hle, hmem⟩ := hres w (hsz1 ▸ hw)
    refine ⟨hp, hle, fun x => ?_⟩
    rw [hmem x, hget1 w hw]
    by_cases hww : w = w₀
    · subst hww
      simp only [↓reduceIte, (consIfNew_spec i (hinv w hw).1 (hinv w hw).2).2.2, List.mem_cons]
      tauto
    · simp only [hww, ↓reduceIte, List.mem_cons, false_or]

private theorem buildAdjDescLoop_spec (n : ℕ) (raw : Array (List ℕ)) (i : ℕ)
    (acc : Array (List ℕ)) (hi : i ≤ n) (hsz : acc.size = n)
    (hinv : ∀ w < n, (acc.getD w []).Pairwise (· > ·) ∧ (∀ x ∈ acc.getD w [], x < i) ∧
      ∀ x, x ∈ acc.getD w [] ↔ x < i ∧ w ∈ raw.getD x []) :
    (buildAdjDescLoop n raw i acc).size = n ∧
    ∀ w < n, ((buildAdjDescLoop n raw i acc).getD w []).Pairwise (· > ·) ∧
      ∀ x, x ∈ (buildAdjDescLoop n raw i acc).getD w [] ↔ x < n ∧ w ∈ raw.getD x [] := by
  unfold buildAdjDescLoop
  split_ifs with hlt
  · obtain ⟨hsz1, hres1⟩ := insertAdjDesc_spec i (raw.getD i []) acc fun w hw =>
      ⟨(hinv w (hsz ▸ hw)).1, fun x hx => Nat.le_of_lt ((hinv w (hsz ▸ hw)).2.1 x hx)⟩
    refine buildAdjDescLoop_spec n raw (i + 1) _ (by omega) (hsz1.trans hsz) fun w hw => ?_
    obtain ⟨hp, hle, hmem⟩ := hres1 w (hsz ▸ hw)
    refine ⟨hp, fun x hx => Nat.lt_succ_of_le (hle x hx), fun x => ?_⟩
    rw [hmem x, (hinv w hw).2.2 x]
    constructor
    · rintro (⟨hxi, hr⟩ | ⟨rfl, hr⟩)
      · exact ⟨Nat.lt_succ_of_lt hxi, hr⟩
      · exact ⟨Nat.lt_succ_self _, hr⟩
    · rintro ⟨hxi, hr⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hxi) with h | rfl
      · exact Or.inl ⟨h, hr⟩
      · exact Or.inr ⟨rfl, hr⟩
  · have heq : i = n := by omega
    subst heq
    exact ⟨hsz, fun w hw => ⟨(hinv w hw).1, (hinv w hw).2.2⟩⟩
termination_by n - i

private structure FastGraphSpec (G : Graph) (fg : FastGraph) : Prop where
  verts_toList : fg.verts.toList = G.distinctVertices
  adj_size : fg.adj.size = fg.verts.size
  adj_desc : ∀ u < fg.verts.size, (fg.adj.getD u []).Pairwise (· > ·)
  mem_adj_iff : ∀ u < fg.verts.size, ∀ v,
    v ∈ fg.adj.getD u [] ↔
      v < fg.verts.size ∧ G.toSimpleGraph.Adj (fg.verts.getD u 0) (fg.verts.getD v 0)

private theorem buildFastGraph_spec (G : Graph) : FastGraphSpec G (buildFastGraph G) := by
  dsimp only [buildFastGraph]
  let idx := Graph.indexVerts G.vertices
  let n := idx.size
  have hn : n = G.distinctVertices.length := Graph.size_indexVerts_distinctVertices G
  have hidx : ∀ (v i : ℕ), idx[v]? = some i ↔ G.distinctVertices[i]? = some v :=
    Graph.indexVerts_distinctVertices_getElem?_eq_some_iff G
  let verts := fillVerts idx G.vertices (Array.replicate n 0)
  obtain ⟨hvsz, hvget⟩ := fillVerts_spec idx G.distinctVertices hidx G.vertices
    (Array.replicate n 0) (by simp [hn])
  have hvlist : verts.toList = G.distinctVertices := by
    refine List.ext_getElem (by simpa using hvsz) fun i hi1 hi2 => ?_
    have hmem : G.distinctVertices[i] ∈ G.vertices :=
      Graph.mem_distinctVertices.mp (List.getElem_mem hi2)
    have hget := (hvget i hi2).1 ⟨G.distinctVertices[i], hmem,
      (hidx _ i).mpr (List.getElem?_eq_getElem hi2)⟩
    have hi1' : i < verts.size := hvsz.symm ▸ hi2
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi1', Option.getD_some] at hget
    simpa [Array.getElem_toList] using hget
  let raw := Graph.collectAdj idx G.edges (Array.replicate n [])
  obtain ⟨hasz, hares⟩ := buildAdjDescLoop_spec n raw 0 (Array.replicate n []) (Nat.zero_le _)
    (by simp) (fun w hw => by simp [Array.getD_eq_getD_getElem?, hw])
  have hvsz' : verts.size = n := by rw [← Array.length_toList, hvlist, hn]
  refine ⟨hvlist, hasz.trans hvsz'.symm, fun u hu => (hares u (hvsz' ▸ hu)).1, fun u hu v => ?_⟩
  rw [(hares u (hvsz' ▸ hu)).2 v]
  have hraw : ∀ x (hx : x < n), u ∈ raw.getD x [] ↔
      G.toSimpleGraph.Adj (G.distinctVertices[x]'(hn ▸ hx))
        (G.distinctVertices[u]'(hn ▸ hvsz' ▸ hu)) := fun x hx => by
    have := Graph.mem_collectAdj_replicate_iff hidx hn x u
    rw [Array.getD_eq_getD_getElem?]
    simp only [raw, this, List.getElem?_eq_getElem (hn ▸ hx),
      List.getElem?_eq_getElem (hn ▸ hvsz' ▸ hu), Option.some.injEq]
    constructor
    · rintro ⟨_, _, rfl, rfl, hadj⟩
      exact hadj
    · intro hadj
      exact ⟨_, _, rfl, rfl, hadj⟩
  have hv_at : ∀ k (hk : k < n),
      verts.getD k 0 = G.distinctVertices[k]'(hn ▸ hk) := fun k hk => by
    have hk' : k < verts.size := hvsz' ▸ hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk', Option.getD_some,
      ← Array.getElem_toList]
    simp [hvlist]
  constructor
  · rintro ⟨hv, hm⟩
    exact ⟨hvsz'.symm ▸ hv, by
      rw [hv_at u (hvsz' ▸ hu), hv_at v hv]
      exact ((hraw v hv).mp hm).symm⟩
  · rintro ⟨hv, hadj⟩
    refine ⟨hvsz' ▸ hv, (hraw v (hvsz' ▸ hv)).mpr ?_⟩
    rw [hv_at u (hvsz' ▸ hu), hv_at v (hvsz' ▸ hv)] at hadj
    exact hadj.symm

private theorem FastGraphSpec.adj_lt {G : Graph} {fg : FastGraph} (hfg : FastGraphSpec G fg)
    (u w : ℕ) (hw : w ∈ fg.adj.getD u []) : w < fg.adj.size := by
  by_cases hu : u < fg.verts.size
  · exact hfg.adj_size.symm ▸ ((hfg.mem_adj_iff u hu w).mp hw).1
  · rw [Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by
        have := hfg.adj_size
        omega)] at hw
    cases hw

private theorem FastGraphSpec.nodup_map_verts {G : Graph} {fg : FastGraph}
    (hfg : FastGraphSpec G fg) {ord : List ℕ} (hnd : ord.Nodup)
    (hlt : ∀ v ∈ ord, v < fg.verts.size) : (ord.map (fg.verts.getD · 0)).Nodup := by
  refine (List.nodup_map_iff_inj_on hnd).mpr fun a ha b hb hab => ?_
  have hdv : fg.verts.toList.Nodup := hfg.verts_toList ▸ G.nodup_distinctVertices
  have hget (k : ℕ) (hk : k < fg.verts.size) :
      fg.verts.getD k 0 = fg.verts.toList[k]'(by simpa using hk) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some,
      ← Array.getElem_toList]
  rw [hget a (hlt a ha), hget b (hlt b hb)] at hab
  exact hdv.getElem_inj_iff.mp hab

/-! #### 1b. Ordered split-tree class invariant (`treeOrder`, `clsOrder`) -/

private theorem getD_push_set!_eq {α : Type*} (a : Array α) (c j : ℕ) (d x y : α)
    (hc : c < a.size) :
    ((a.push x).set! c y).getD j d =
      if j = c then y else if j = a.size then x else a.getD j d := by
  rw [getD_set!_eq (a.push x) c j d y (by simp [Nat.lt_succ_of_lt hc]), getD_push_eq]

private def treeOrder (kids : Array (List ℕ)) (c : ℕ) : List ℕ :=
  if _ : c < kids.size then
    ((kids.getD c []).reverse.flatMap fun ch => if _ : c < ch then treeOrder kids ch else []) ++ [c]
  else []
termination_by kids.size - c

private def clsOrder (kids : Array (List ℕ)) (stack : List ℕ) : List ℕ :=
  stack.flatMap (treeOrder kids)

private def TreeWF (kids : Array (List ℕ)) : Prop :=
  ∀ d < kids.size, ∀ ch ∈ kids.getD d [], d < ch ∧ ch < kids.size

private theorem treeOrder_mem {kids : Array (List ℕ)} (hwf : TreeWF kids) (c : ℕ)
    (hc : c < kids.size) :
    c ∈ treeOrder kids c ∧ ∀ x ∈ treeOrder kids c, c ≤ x ∧ x < kids.size := by
  unfold treeOrder
  simp only [hc, ↓reduceDIte, List.mem_append, List.mem_singleton, or_true, true_and]
  intro x hx
  rcases hx with hx | rfl
  · obtain ⟨ch, hch, hxm⟩ := List.mem_flatMap.mp hx
    obtain ⟨hclt, hchlt⟩ := hwf c hc ch (List.mem_reverse.mp hch)
    simp only [hclt, ↓reduceDIte] at hxm
    have ih := (treeOrder_mem hwf ch hchlt).2 x hxm
    exact ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le hclt ih.1), ih.2⟩
  · exact ⟨le_rfl, hc⟩
termination_by kids.size - c

private theorem clsOrder_bounds {kids : Array (List ℕ)} {stack : List ℕ} (hwf : TreeWF kids)
    (hst : ∀ r ∈ stack, 0 < r ∧ r < kids.size) {x : ℕ} (hx : x ∈ clsOrder kids stack) :
    0 < x ∧ x < kids.size := by
  obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.mp hx
  obtain ⟨hr0, hrlt⟩ := hst r hr
  obtain ⟨hrx, hxlt⟩ := (treeOrder_mem hwf r hrlt).2 x hxr
  exact ⟨Nat.lt_of_lt_of_le hr0 hrx, hxlt⟩

private theorem treeWF_set!_nil {kids : Array (List ℕ)} (hwf : TreeWF kids) {c : ℕ}
    (hc : c < kids.size) : TreeWF (kids.set! c []) := fun k hk ch hch => by
  rw [Array.size_set!] at hk ⊢
  rw [getD_set!_eq kids c k [] [] hc] at hch
  by_cases hkc : k = c
  · rw [ite_eq_left hkc] at hch
    cases hch
  · rw [ite_eq_right hkc] at hch
    exact hwf k hk ch hch

private theorem treeOrder_set!_notMem {kids : Array (List ℕ)} (hwf : TreeWF kids) {c : ℕ}
    (hc : c < kids.size) (d : ℕ) (hd : d < kids.size) (hnot : c ∉ treeOrder kids d) :
    treeOrder (kids.set! c []) d = treeOrder kids d := by
  have hdc : d ≠ c := fun e => hnot (e ▸ (treeOrder_mem hwf d hd).1)
  unfold treeOrder
  simp only [Array.size_set!, hd, ↓reduceDIte, getD_set!_eq kids c d [] [] hc, ite_eq_right hdc]
  refine congrArg (· ++ [d]) (List.flatMap_congr fun ch hch => ?_)
  obtain ⟨hdch, hchlt⟩ := hwf d hd ch (List.mem_reverse.mp hch)
  simp only [hdch, ↓reduceDIte]
  refine treeOrder_set!_notMem hwf hc ch hchlt fun hm => hnot ?_
  unfold treeOrder
  simp only [hd, ↓reduceDIte, List.mem_append, List.mem_flatMap]
  exact Or.inl ⟨ch, hch, by
    simp only [hdch, ↓reduceDIte]
    exact hm⟩
termination_by kids.size - d

private theorem treeWF_insert {kids : Array (List ℕ)} (hwf : TreeWF kids) {c : ℕ}
    (hc : c < kids.size) : TreeWF ((kids.push []).modify c (kids.size :: ·)) := by
  intro k hk ch hch
  simp only [Array.size_modify, Array.size_push] at hk ⊢
  rw [getD_modify_eq (kids.push []) c k [] _ (by simp [Nat.lt_succ_of_lt hc]),
    getD_push_eq, getD_push_eq, ite_eq_right (Nat.ne_of_lt hc)] at hch
  by_cases h1 : k = c
  · rw [ite_eq_left h1] at hch
    exact (List.mem_cons.mp hch).elim (fun e => ⟨e ▸ h1 ▸ hc, e ▸ Nat.lt_succ_self _⟩)
      (fun h => ⟨h1 ▸ (hwf c hc ch h).1, Nat.lt_succ_of_lt (hwf c hc ch h).2⟩)
  · rw [ite_eq_right h1] at hch
    by_cases h2 : k = kids.size
    · rw [ite_eq_left h2] at hch
      cases hch
    · rw [ite_eq_right h2] at hch
      exact ⟨(hwf k (by omega) ch hch).1, Nat.lt_succ_of_lt (hwf k (by omega) ch hch).2⟩

private theorem treeOrder_insert {kids : Array (List ℕ)} (hwf : TreeWF kids) {c : ℕ}
    (hc : c < kids.size) (d : ℕ) (hd : d < kids.size) :
    treeOrder ((kids.push []).modify c (kids.size :: ·)) d =
      (treeOrder kids d).flatMap fun x => if x = c then [kids.size, c] else [x] := by
  set kids' := (kids.push []).modify c (kids.size :: ·)
  have hsz' : kids'.size = kids.size + 1 := by simp [kids']
  have hget (k : ℕ) : kids'.getD k [] =
      if k = c then kids.size :: kids.getD c []
      else if k = kids.size then [] else kids.getD k [] := by
    rw [getD_modify_eq (kids.push []) c k [] _ (by simp [Nat.lt_succ_of_lt hc]),
      getD_push_eq, getD_push_eq, ite_eq_right (Nat.ne_of_lt hc)]
  have hsc : treeOrder kids' kids.size = [kids.size] := by
    unfold treeOrder
    simp [hsz', hget kids.size, Nat.ne_of_gt hc]
  unfold treeOrder
  simp only [hsz', hd, Nat.lt_succ_of_lt hd, ↓reduceDIte,
    List.flatMap_append, List.flatMap_singleton, List.flatMap_assoc]
  have hcongr : ∀ ch ∈ (kids.getD d []).reverse,
      (if _ : d < ch then treeOrder kids' ch else []) =
        (if _ : d < ch then treeOrder kids ch else []).flatMap
          (fun x => if x = c then [kids.size, c] else [x]) := fun ch hch => by
    obtain ⟨hdch, hchlt⟩ := hwf d hd ch (List.mem_reverse.mp hch)
    simp only [hdch, ↓reduceDIte]
    exact treeOrder_insert hwf hc ch hchlt
  rw [hget d]
  by_cases hdc : d = c
  · subst d
    simp only [↓reduceIte, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      hc, ↓reduceDIte, hsc, List.append_assoc, List.cons_append, List.nil_append]
    exact congrArg (· ++ [kids.size, c]) (List.flatMap_congr hcongr)
  · rw [ite_eq_right hdc, ite_eq_right (Nat.ne_of_lt hd), ite_eq_right hdc]
    exact congrArg (· ++ [d]) (List.flatMap_congr hcongr)
termination_by kids.size - d

private theorem clsOrder_insert {kids : Array (List ℕ)} {stack : List ℕ} (hwf : TreeWF kids)
    {c : ℕ} (hc : c < kids.size) (hst : ∀ r ∈ stack, r < kids.size) :
    clsOrder ((kids.push []).modify c (kids.size :: ·)) stack =
      (clsOrder kids stack).flatMap fun x => if x = c then [kids.size, c] else [x] := by
  simp only [clsOrder, List.flatMap_assoc]
  exact List.flatMap_congr fun r hr => treeOrder_insert hwf hc r (hst r hr)

private theorem nodup_flatMap_insert {xs : List ℕ} {c sc : ℕ} (hnd : xs.Nodup) (hsc : sc ∉ xs) :
    (xs.flatMap fun x => if x = c then [sc, c] else [x]).Nodup :=
  List.nodup_flatMap.mpr ⟨fun x hx => by
    split_ifs with hxc
    · simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
      exact ⟨fun (e : sc = c) => hsc (e.trans hxc.symm ▸ hx), List.not_mem_nil⟩
    · exact List.nodup_singleton x,
    hnd.imp_of_mem fun _ _ _ y hya hyb => by
      dsimp only at hya hyb
      split_ifs at hya hyb <;> simp_all⟩

private theorem clsOrder_expand {kids : Array (List ℕ)} (hwf : TreeWF kids) {c : ℕ}
    {rest : List ℕ} (hc : c < kids.size) (hnd : (clsOrder kids (c :: rest)).Nodup)
    (hrest_lt : ∀ r ∈ rest, r < kids.size) :
    clsOrder (kids.set! c []) ((kids.getD c []).reverse ++ c :: rest) =
      clsOrder kids (c :: rest) := by
  simp only [clsOrder, List.flatMap_append, List.flatMap_cons, List.cons_append, List.nil_append,
    show treeOrder (kids.set! c []) c = [c] by
      rw [treeOrder]
      simp [hc]]
  conv_rhs => unfold treeOrder
  simp only [hc, ↓reduceDIte, List.append_assoc, List.cons_append, List.nil_append]
  refine congrArg₂ (· ++ c :: ·) (List.flatMap_congr fun ch hch => by
    obtain ⟨hclt, hchlt⟩ := hwf c hc ch (List.mem_reverse.mp hch)
    simpa only [hclt, ↓reduceDIte] using treeOrder_set!_notMem hwf hc ch hchlt fun hm =>
      Nat.not_lt_of_ge ((treeOrder_mem hwf ch hchlt).2 c hm).1 hclt)
    (List.flatMap_congr fun r hr => treeOrder_set!_notMem hwf hc r (hrest_lt r hr) fun hm =>
      (List.nodup_append.mp (show (treeOrder kids c ++ clsOrder kids rest).Nodup from hnd)).2.2
        c (treeOrder_mem hwf c hc).1 c (List.mem_flatMap.mpr ⟨r, hr, hm⟩) rfl)

/-! #### 2. Array-backed lazy-deletion partition-refinement LexBFS (`O(|V| + |E|)`) -/

private structure PartState where
  stack : List ℕ
  vCls : Array ℕ
  cElems : Array (List ℕ)
  kids : Array (List ℕ)
  cStamp : Array ℕ
  cSplit : Array ℕ

private def initPartState (n : ℕ) : PartState where
  stack := [1]
  vCls := Array.replicate n 1
  cElems := #[ [], List.range n ]
  kids := #[ [], [] ]
  cStamp := #[0, 0]
  cSplit := #[0, 0]

private def popLive (vCls : Array ℕ) (c : ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | u :: rest => if vCls.getD u 0 == c then some (u, rest) else popLive vCls c rest

private def popFirstLoop (st : PartState) : ℕ → ℕ × PartState
  | 0 => (0, st)
  | fuel + 1 =>
    let ⟨stack, vCls, cElems, kids, cStamp, cSplit⟩ := st
    match stack with
    | [] => (0, ⟨[], vCls, cElems, kids, cStamp, cSplit⟩)
    | c :: rest =>
      let ks := kids.getD c []
      if ks.isEmpty then
        match popLive vCls c (cElems.getD c []) with
        | some (v, rem) =>
          (v, ⟨c :: rest, vCls.set! v 0, cElems.set! c rem, kids, cStamp, cSplit⟩)
        | none =>
          popFirstLoop ⟨rest, vCls, cElems, kids, cStamp, cSplit⟩ fuel
      else
        popFirstLoop ⟨ks.reverse ++ c :: rest, vCls, cElems, kids.set! c [], cStamp, cSplit⟩ fuel

private def allocSplitNbr (round : ℕ) (st : PartState) (u : ℕ) : PartState :=
  let c := st.vCls.getD u 0
  if c == 0 || st.cStamp.getD c 0 == round then st
  else
    let sc := st.cElems.size
    ⟨st.stack, st.vCls, st.cElems.push [], (st.kids.push []).modify c (sc :: ·),
      (st.cStamp.push 0).set! c round, (st.cSplit.push 0).set! c sc⟩

private def moveNbr (st : PartState) (u : ℕ) : PartState :=
  let c := st.vCls.getD u 0
  if c == 0 then st
  else
    let sc := st.cSplit.getD c 0
    ⟨st.stack, st.vCls.set! u sc, st.cElems.modify sc (u :: ·),
      st.kids, st.cStamp, st.cSplit⟩

private def lexBFSLoop (adj : Array (List ℕ)) (round : ℕ) (st : PartState)
    (revOut : List ℕ) : ℕ → List ℕ
  | 0 => revOut.reverse
  | rem + 1 =>
    let (v, st1) := popFirstLoop st (2 * st.cElems.size)
    let nbrs := adj.getD v []
    let st2 := nbrs.foldl moveNbr (nbrs.foldl (allocSplitNbr round) st1)
    lexBFSLoop adj (round + 1) st2 (v :: revOut) rem

private def lexBFSIdx (fg : FastGraph) : List ℕ :=
  let n := fg.verts.size
  if n == 0 then []
  else lexBFSLoop fg.adj 1 (initPartState n) [] n

/-! ##### 2a. Pure functional partition refinement matches `lexStep` -/

private def splitClass (p : ℕ → Bool) (C : List ℕ) : List (List ℕ) :=
  let t := C.filter p
  let f := C.filter fun u => !p u
  (if t.isEmpty then [] else [t]) ++ (if f.isEmpty then [] else [f])

private def refinePart (p : ℕ → Bool) (P : List (List ℕ)) : List (List ℕ) :=
  P.flatMap (splitClass p)

private def partLexLoop (adj : ℕ → ℕ → Bool) (vis : List ℕ) (P : List (List ℕ)) : ℕ → List ℕ
  | 0 => vis
  | rem + 1 =>
    match P with
    | (v :: restC) :: restP =>
      partLexLoop adj (vis ++ [v]) (refinePart (adj v) (restC :: restP)) rem
    | _ => vis

private theorem splitClass_flatten_perm (p : ℕ → Bool) (C : List ℕ) :
    (splitClass p C).flatten.Perm C := by
  have hf (l : List ℕ) : (if l.isEmpty then ([] : List (List ℕ)) else [l]).flatten = l := by
    cases l <;> simp
  simp only [splitClass, List.flatten_append, hf]
  exact List.filter_append_perm p C

private theorem refinePart_flatten_perm (p : ℕ → Bool) :
    ∀ P : List (List ℕ), (refinePart p P).flatten.Perm P.flatten
  | [] => List.Perm.refl []
  | C :: P => by
    simp only [refinePart, List.flatMap_cons, List.flatten_append, List.flatten_cons]
    exact (splitClass_flatten_perm p C).append (refinePart_flatten_perm p P)

private theorem argmax_append_cons {α β : Type*} [LinearOrder β] (f : α → β)
    (A : List α) (x : α) (B : List α)
    (hA : ∀ a ∈ A, f a < f x) (hB : ∀ b ∈ B, f b ≤ f x) :
    (A ++ x :: B).argmax f = some x := by
  classical
  refine List.mem_argmax_iff.mpr ⟨by simp, fun y hy => ?_, fun y hy hxy => ?_⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact le_of_lt (hA y hy)
    · exact (List.mem_cons.mp hy).elim (· ▸ le_rfl) (hB y)
  · rw [List.idxOf_append_of_notMem fun h => lt_irrefl _ (hA x h),
      List.idxOf_append_of_notMem fun h => not_lt_of_ge hxy (hA y h)]
    simp

private theorem lex_append_of_lt :
    ∀ {x y : List Bool}, x.length = y.length → x < y → ∀ b₁ b₂ : Bool, x ++ [b₁] < y ++ [b₂]
  | [], [], _, h, _, _ => (lt_irrefl [] h).elim
  | _ :: _, _ :: _, hlen, h, b₁, b₂ => by
    cases h with
    | rel hlt => exact List.Lex.rel hlt
    | cons htail => exact List.Lex.cons (lex_append_of_lt (Nat.succ.inj hlen) htail b₁ b₂)

private theorem splitClass_mem_iff {p : ℕ → Bool} {C D : List ℕ} (hD : D ∈ splitClass p C) :
    (D = C.filter p ∨ D = C.filter fun u => !p u) ∧ D ≠ [] ∧ ∀ x ∈ D, x ∈ C := by
  simp only [splitClass, List.mem_append] at hD
  rcases hD with hD | hD
  · cases he : (C.filter p).isEmpty <;> simp only [he, Bool.false_eq_true, ↓reduceIte,
      List.not_mem_nil, List.mem_singleton] at hD
    exact ⟨Or.inl hD, List.isEmpty_eq_false_iff.mp (hD ▸ he),
      fun _ hx => (List.mem_filter.mp (hD ▸ hx)).1⟩
  · cases he : (C.filter fun u => !p u).isEmpty <;> simp only [he, Bool.false_eq_true, ↓reduceIte,
      List.not_mem_nil, List.mem_singleton] at hD
    exact ⟨Or.inr hD, List.isEmpty_eq_false_iff.mp (hD ▸ he),
      fun _ hx => (List.mem_filter.mp (hD ▸ hx)).1⟩

private def PartOrdered (f : ℕ → List Bool) (P : List (List ℕ)) : Prop :=
  (∀ C ∈ P, ∀ a ∈ C, ∀ b ∈ C, f a = f b) ∧
  P.Pairwise fun C₁ C₂ => ∀ a ∈ C₁, ∀ b ∈ C₂, f b < f a

private theorem PartOrdered.congr_on {f g : ℕ → List Bool} {P : List (List ℕ)}
    (h : PartOrdered f P) (heq : ∀ C ∈ P, ∀ u ∈ C, g u = f u) : PartOrdered g P :=
  ⟨fun C hC a ha b hb => (heq C hC a ha).trans ((h.1 C hC a ha b hb).trans (heq C hC b hb).symm),
    h.2.imp_of_mem fun h₁ h₂ hlt a ha b hb =>
      (heq _ h₂ b hb).symm ▸ (heq _ h₁ a ha).symm ▸ hlt a ha b hb⟩

private theorem refinePart_ordered {f : ℕ → List Bool} {k : ℕ} (hlen : ∀ u, (f u).length = k)
    (p : ℕ → Bool) {P : List (List ℕ)} (hord : PartOrdered f P) :
    PartOrdered (fun u => f u ++ [p u]) (refinePart p P) :=
  ⟨fun D hD a ha b hb => by
    obtain ⟨C, hC, hDC⟩ := List.mem_flatMap.mp hD
    have := hord.1 C hC a ((splitClass_mem_iff hDC).2.2 _ ha) b ((splitClass_mem_iff hDC).2.2 _ hb)
    rcases (splitClass_mem_iff hDC).1 with rfl | rfl <;>
      grind [List.mem_filter.mp ha, List.mem_filter.mp hb],
  List.pairwise_flatMap.mpr ⟨fun C hC => List.pairwise_append.mpr ⟨by split_ifs <;> simp,
    by split_ifs <;> simp, fun _ h₁ _ h₂ a ha b hb => by
      have h1 := List.mem_filter.mp (by split_ifs at h₁ <;> simp_all : a ∈ C.filter p)
      have h2 := List.mem_filter.mp (by split_ifs at h₂ <;> simp_all : b ∈ C.filter (!p ·))
      simpa [hord.1 C hC b h2.1 a h1.1, h1.2, show p b = false by simpa using h2.2] using
        List.Lex.append_left (· < ·) (List.Lex.rel (by decide : false < true)) (f a)⟩,
    hord.2.imp_of_mem fun _ _ hlt _ h₁ _ h₂ a ha b hb => lex_append_of_lt ((hlen _).trans
      (hlen _).symm) (hlt a ((splitClass_mem_iff h₁).2.2 _ ha) b ((splitClass_mem_iff h₂).2.2 _ hb))
      _ _⟩⟩

private structure PartLexInv (G : Graph) (fg : FastGraph) (vis : List ℕ)
    (P : List (List ℕ)) : Prop where
  flat_nodup : P.flatten.Nodup
  classes_valid : ∀ C ∈ P, C ≠ [] ∧ C.Pairwise (· < ·)
  mem_flat : ∀ u, u ∈ P.flatten ↔ u < fg.verts.size ∧ u ∉ vis
  ordered : PartOrdered
    (fun u => label G.adjBool (vis.map (fg.verts.getD · 0)) (fg.verts.getD u 0)) P

private theorem partLex_argmax {G : Graph} {fg : FastGraph} {vis : List ℕ}
    {v : ℕ} {restC : List ℕ} {restP : List (List ℕ)}
    (hinv : PartLexInv G fg vis ((v :: restC) :: restP)) :
    (((List.range fg.verts.size).filter (· ∉ vis)).map (fg.verts.getD · 0)).argmax
      (label G.adjBool (vis.map (fg.verts.getD · 0))) = some (fg.verts.getD v 0) := by
  obtain ⟨A, B, hrem⟩ := List.append_of_mem
    (by simpa using (hinv.mem_flat v).mp (by simp) : v ∈ (List.range _).filter (· ∉ vis))
  have hcl x (hx : x ∈ A ++ v :: B) :=
    let ⟨C, hC, hxC⟩ := List.mem_flatten.mp ((hinv.mem_flat x).mpr (by simpa [← hrem] using hx))
    (List.mem_cons.mp hC).imp (fun (e : C = v :: restC) => e ▸ hxC) fun hC' =>
      (List.pairwise_cons.mp hinv.ordered.2).1 C hC' v List.mem_cons_self x hxC
  rw [hrem, List.map_append, List.map_cons]
  refine argmax_append_cons _ _ _ _ (fun _ hx => let ⟨a, ha, he⟩ := List.mem_map.mp hx
    he ▸ (hcl a (by simp [ha])).resolve_left fun haC => by
      have := (List.pairwise_cons.mp (hinv.classes_valid _ (.head _)).2).1 a
      grind [List.pairwise_append.mp (hrem ▸ List.pairwise_lt_range.filter _)])
    fun _ hx => let ⟨b, hb, he⟩ := List.mem_map.mp hx
      he ▸ (hcl b (by simp [hb])).elim (fun h => le_of_eq (hinv.ordered.1 _ List.mem_cons_self b h
        v List.mem_cons_self)) le_of_lt

private theorem partLex_step {G : Graph} {fg : FastGraph} (hfg : FastGraphSpec G fg)
    {vis : List ℕ} {v : ℕ} {restC : List ℕ} {restP : List (List ℕ)}
    (hinv : PartLexInv G fg vis ((v :: restC) :: restP)) :
    lexStep G ⟨vis.map (fg.verts.getD · 0),
        ((List.range fg.verts.size).filter (· ∉ vis)).map (fg.verts.getD · 0)⟩ =
      ⟨(vis ++ [v]).map (fg.verts.getD · 0),
        ((List.range fg.verts.size).filter (· ∉ vis ++ [v])).map (fg.verts.getD · 0)⟩ := by
  have hv : v ∈ (List.range fg.verts.size).filter (· ∉ vis) := by
    simpa using (hinv.mem_flat v).mp (by simp)
  obtain ⟨r, rs, hrm⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hv)
  simp only [lexStep, hrm, List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    pick_cons, select, show _ = some (fg.verts.getD v 0) by
      simpa only [hrm, List.map_cons] using partLex_argmax hinv, Option.get_some, List.map_append]
  rw [← List.map_cons (f := (fg.verts.getD · 0)), ← hrm, List.filter_map]
  exact congrArg (SearchState.mk _ ∘ List.map _) (List.filter_filter.trans
    (List.filter_congr fun w hw => Bool.eq_iff_iff.mpr (by
      simp only [Function.comp_apply, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
        List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun ⟨h2, h1⟩ => ⟨h1, fun e => h2 (e ▸ rfl)⟩, fun ⟨h1, h2⟩ => ⟨fun e =>
        h2 ((List.nodup_map_iff_inj_on List.nodup_range).mp (hfg.nodup_map_verts List.nodup_range
          fun _ => List.mem_range.mp) w hw v (List.mem_filter.mp hv).1 e), h1⟩⟩)))

private theorem partLexLoop_spec {G : Graph} {fg : FastGraph} (hfg : FastGraphSpec G fg) :
    ∀ (rem : ℕ) (vis : List ℕ) (P : List (List ℕ)),
      PartLexInv G fg vis P → P.flatten.length = rem → vis.Nodup →
      (∀ u ∈ vis, u < fg.verts.size) →
      let out := partLexLoop (fun v u => decide (u ∈ fg.adj.getD v [])) vis P rem
      out.map (fg.verts.getD · 0) =
        ((lexStep G)^[rem] ⟨vis.map (fg.verts.getD · 0),
          ((List.range fg.verts.size).filter (· ∉ vis)).map (fg.verts.getD · 0)⟩).visited ∧
      out.Perm (List.range fg.verts.size)
  | 0, vis, P, hinv, hrem, hnd_vis, hvis_lt => by
    refine ⟨rfl, (List.perm_ext_iff_of_nodup hnd_vis List.nodup_range).mpr fun u => ?_⟩
    rw [List.mem_range]
    exact ⟨hvis_lt u, fun hu => by_contra fun hnot =>
      List.not_mem_nil (List.eq_nil_of_length_eq_zero hrem ▸ (hinv.mem_flat u).mpr ⟨hu, hnot⟩)⟩
  | rem + 1, _, [], _, hrem, _, _ => by simp at hrem
  | rem + 1, _, [] :: _, hinv, _, _, _ => absurd rfl (hinv.classes_valid [] List.mem_cons_self).1
  | rem + 1, vis, (v :: restC) :: restP, hinv, hrem, hnd_vis, hvis_lt => by
    set p := fun u => decide (u ∈ fg.adj.getD v [])
    have hv : v < fg.verts.size ∧ v ∉ vis := (hinv.mem_flat v).mp (by simp)
    have hnd1 := List.nodup_cons.mp (by simpa using hinv.flat_nodup :
      (v :: (restC :: restP).flatten).Nodup)
    have hmem1 (u : ℕ) : u ∈ (restC :: restP).flatten ↔ u < fg.verts.size ∧ u ∉ vis ++ [v] := by
      have hm := hinv.mem_flat u
      grind [List.flatten_cons, List.mem_singleton, hnd1.1]
    have hperm := refinePart_flatten_perm p (restC :: restP)
    have hord' := refinePart_ordered (k := vis.length) (fun _ => by simp [label]) p
      ⟨fun C hC => (List.mem_cons.mp hC).elim (fun e => e ▸ fun a ha b hb =>
          hinv.ordered.1 _ List.mem_cons_self a (List.mem_cons_of_mem _ ha) b
            (List.mem_cons_of_mem _ hb)) (fun hC' => hinv.ordered.1 C (List.mem_cons_of_mem _ hC')),
        List.pairwise_cons.mpr ⟨fun C hC a ha b hb => (List.pairwise_cons.mp hinv.ordered.2).1
          C hC a (List.mem_cons_of_mem _ ha) b hb, (List.pairwise_cons.mp hinv.ordered.2).2⟩⟩
    have hinv' : PartLexInv G fg (vis ++ [v]) (refinePart p (restC :: restP)) :=
      ⟨hperm.nodup_iff.mpr hnd1.2, fun D hD => by
        obtain ⟨C, hC, hDC⟩ := List.mem_flatMap.mp hD
        have hpw : C.Pairwise (· < ·) := (List.mem_cons.mp hC).elim
          (· ▸ (List.pairwise_cons.mp (hinv.classes_valid _ List.mem_cons_self).2).2)
          (fun hC' => (hinv.classes_valid C (List.mem_cons_of_mem _ hC')).2)
        exact ⟨(splitClass_mem_iff hDC).2.1,
          (splitClass_mem_iff hDC).1.elim (· ▸ hpw.filter _) (· ▸ hpw.filter _)⟩,
      fun u => hperm.mem_iff.trans (hmem1 u),
      hord'.congr_on fun D hD u hu => by
        have hult := ((hmem1 u).mp (hperm.subset (List.mem_flatten.mpr ⟨D, hD, hu⟩))).1
        simp only [label, List.map_append, List.map_cons, List.map_nil]
        refine congrArg (_ ++ [·]) (Bool.eq_iff_iff.mpr ?_)
        simp only [p, decide_eq_true_eq, Graph.adjBool_eq_true_iff, hfg.mem_adj_iff v hv.1 u]
        exact ⟨fun h => ⟨hult, h⟩, And.right⟩⟩
    simpa only [partLexLoop, Function.iterate_succ_apply, partLex_step hfg hinv] using
      partLexLoop_spec hfg rem (vis ++ [v]) (refinePart p (restC :: restP)) hinv'
        (by simpa [hperm.length_eq] using Nat.succ.inj (by simpa using hrem))
        (List.nodup_append.mpr ⟨hnd_vis, List.nodup_singleton v, fun a ha b hb e =>
          hv.2 (List.mem_singleton.mp hb ▸ e ▸ ha)⟩)
        (fun u hu => (List.mem_append.mp hu).elim (hvis_lt u) fun e =>
          List.mem_singleton.mp e ▸ hv.1)

/-! ##### 2b. Lazy-deletion `PartState` matches `partLexLoop` -/

private def liveOf (st : PartState) (c : ℕ) : List ℕ :=
  (st.cElems.getD c []).filter fun u => st.vCls.getD u 0 == c

private def partOf (st : PartState) (clsList : List ℕ) : List (List ℕ) :=
  (clsList.map (liveOf st)).filter fun C => !C.isEmpty

private def nonEmptyKids (kids : Array (List ℕ)) : ℕ :=
  ((Finset.range kids.size).filter fun d => !(kids.getD d []).isEmpty).card

private theorem nonEmptyKids_set!_lt {kids : Array (List ℕ)} {c : ℕ} (hc : c < kids.size)
    (hne : (kids.getD c []).isEmpty = false) :
    nonEmptyKids (kids.set! c []) < nonEmptyKids kids :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun d hd => by
    simp only [Finset.mem_filter, Finset.mem_range, Array.size_set!,
      getD_set!_eq kids c d [] [] hc] at hd ⊢
    split_ifs at hd <;> grind, fun heq => absurd (heq ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hc, by simp only [hne, Bool.not_false]⟩) (by simp)⟩)

private structure PartInv (n round : ℕ) (st : PartState) : Prop where
  vCls_sz : st.vCls.size = n
  c_sz : st.kids.size = st.cElems.size ∧ st.cStamp.size = st.cElems.size ∧
    st.cSplit.size = st.cElems.size
  c_pos : 0 < st.cElems.size
  tree_wf : TreeWF st.kids
  stack_lt : ∀ c ∈ st.stack, 0 < c ∧ c < st.cElems.size
  cls_nd : (clsOrder st.kids st.stack).Nodup
  elems_pw : ∀ c ∈ clsOrder st.kids st.stack,
    (st.cElems.getD c []).Pairwise (· < ·) ∧ ∀ u ∈ st.cElems.getD c [], u < n
  vCls_mem : ∀ u < n, st.vCls.getD u 0 ≠ 0 →
    st.vCls.getD u 0 ∈ clsOrder st.kids st.stack ∧ u ∈ st.cElems.getD (st.vCls.getD u 0) []
  stamps_lt : ∀ c < st.cElems.size, st.cStamp.getD c 0 < round

private theorem PartInv.cls_bounds {n round : ℕ} {st : PartState} (h : PartInv n round st)
    {c : ℕ} (hc : c ∈ clsOrder st.kids st.stack) : 0 < c ∧ c < st.cElems.size := by
  have hb := clsOrder_bounds h.tree_wf
    (fun r hr => ⟨(h.stack_lt r hr).1, h.c_sz.1.symm ▸ (h.stack_lt r hr).2⟩) hc
  exact ⟨hb.1, h.c_sz.1 ▸ hb.2⟩

private theorem filter_set!_zero_of_notMem {vCls : Array ℕ} {v d : ℕ} {xs : List ℕ}
    (hv : v < vCls.size) (hd : 0 < d) (hnot : v ∉ xs.filter fun x => vCls.getD x 0 == d) :
    (xs.filter fun x => (vCls.set! v 0).getD x 0 == d) =
      xs.filter fun x => vCls.getD x 0 == d := by
  refine List.filter_congr fun x hx => ?_
  rw [getD_set!_eq vCls v x 0 0 hv]
  by_cases hxv : x = v
  · subst hxv
    simp only [↓reduceIte, beq_false_of_ne (Nat.ne_of_gt hd).symm]
    exact (Bool.eq_false_iff.mpr fun h => hnot (List.mem_filter.mpr ⟨hx, h⟩)).symm
  · rw [ite_eq_right hxv]

private theorem popLive_spec (vCls : Array ℕ) (c : ℕ) :
    ∀ xs : List ℕ, xs.Pairwise (· < ·) →
      match xs.filter fun u => vCls.getD u 0 == c with
      | [] => popLive vCls c xs = none
      | v :: restLive =>
        ∃ rest, popLive vCls c xs = some (v, rest) ∧
          rest.Pairwise (· < ·) ∧ (∀ x ∈ rest, x ∈ xs) ∧ v ∉ rest ∧
          (rest.filter fun u => vCls.getD u 0 == c) = restLive
  | [], _ => rfl
  | u :: xs, hpw => by
    obtain ⟨hu_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    have ih := popLive_spec vCls c xs hpw'
    unfold popLive
    cases h : (vCls.getD u 0 == c)
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      cases hf : xs.filter (fun w => vCls.getD w 0 == c) with
      | nil =>
        rw [hf] at ih
        exact ih
      | cons v rl =>
        rw [hf] at ih
        obtain ⟨rest, h1, h2, h3, h4, h5⟩ := ih
        exact ⟨rest, h1, h2, fun x hx => List.mem_cons_of_mem _ (h3 x hx), h4, h5⟩
    · simp only [List.filter_cons, h, ↓reduceIte]
      exact ⟨xs, rfl, hpw', fun _ hx => List.mem_cons_of_mem _ hx,
        fun hu => Nat.lt_irrefl u (hu_lt u hu), rfl⟩

private theorem popFirst_expand_inv {n round c : ℕ} {rest : List ℕ}
    {vCls cStamp cSplit : Array ℕ} {cElems kids : Array (List ℕ)}
    (hinv : PartInv n round ⟨c :: rest, vCls, cElems, kids, cStamp, cSplit⟩) :
    let st1 : PartState :=
      ⟨(kids.getD c []).reverse ++ c :: rest, vCls, cElems, kids.set! c [], cStamp, cSplit⟩
    clsOrder st1.kids st1.stack = clsOrder kids (c :: rest) ∧ PartInv n round st1 :=
  let hc_lt : c < kids.size := hinv.c_sz.1.symm ▸ (hinv.stack_lt c List.mem_cons_self).2
  let hord := clsOrder_expand hinv.tree_wf hc_lt hinv.cls_nd fun r hr =>
    hinv.c_sz.1.symm ▸ (hinv.stack_lt r (List.mem_cons_of_mem _ hr)).2
  ⟨hord, ⟨hinv.vCls_sz, by simp [hinv.c_sz], hinv.c_pos, treeWF_set!_nil hinv.tree_wf hc_lt,
    fun d hd => (List.mem_append.mp hd).elim (fun h1 => ⟨Nat.lt_trans (hinv.stack_lt c
      List.mem_cons_self).1 (hinv.tree_wf c hc_lt d (List.mem_reverse.mp h1)).1, hinv.c_sz.1 ▸
      (hinv.tree_wf c hc_lt d (List.mem_reverse.mp h1)).2⟩) (hinv.stack_lt d), hord ▸ hinv.cls_nd,
    hord ▸ hinv.elems_pw, hord ▸ hinv.vCls_mem, hinv.stamps_lt⟩⟩

private theorem popFirst_take_inv {n round c v : ℕ} {rest rem restC : List ℕ}
    {vCls cStamp cSplit : Array ℕ} {cElems kids : Array (List ℕ)}
    (h : PartInv n round ⟨c :: rest, vCls, cElems, kids, cStamp, cSplit⟩)
    (hlc : (cElems.getD c []).filter (fun u => vCls.getD u 0 == c) = v :: restC)
    (hr_pw : rem.Pairwise (· < ·)) (hr_sub : ∀ x ∈ rem, x ∈ cElems.getD c [])
    (hr_live : (rem.filter fun u => vCls.getD u 0 == c) = restC) :
    PartInv n round ⟨c :: rest, vCls.set! v 0, cElems.set! c rem, kids, cStamp, cSplit⟩ :=
  let hc := (h.stack_lt c (.head _)).2
  let hm := List.mem_flatMap.mpr ⟨c, .head _, (treeOrder_mem h.tree_wf c (h.c_sz.1.symm ▸ hc)).1⟩
  ⟨by simpa using h.vCls_sz, by simp [h.c_sz], by simpa using h.c_pos, h.tree_wf,
    by simpa using h.stack_lt, h.cls_nd, fun d hd => (getD_set!_eq cElems c d [] rem hc).symm ▸
      by split_ifs <;> grind [(h.elems_pw c hm).2, h.elems_pw d hd],
    fun u hu hne => by
      rw [getD_set!_eq vCls v u 0 0 (h.vCls_sz.symm ▸ (h.elems_pw c hm).2 v
        (List.mem_filter.mp (hlc ▸ List.mem_cons_self)).1)] at hne ⊢
      have ⟨huv, hm'⟩ : u ≠ v ∧ _ := ⟨fun e => hne (by simp [e]), h.vCls_mem u hu (by grind)⟩
      rw [ite_eq_right huv, getD_set!_eq cElems c _ [] rem hc]
      exact (eq_or_ne (vCls.getD u 0) c).elim (fun e => ⟨hm'.1, by simpa only [ite_eq_left e] using
        (List.mem_filter.mp (hr_live.symm ▸ (List.mem_cons.mp (show u ∈ v :: restC by simpa only
          [← hlc, List.mem_filter, beq_iff_eq] using ⟨e ▸ hm'.2, e⟩)).resolve_left huv)).1⟩)
        fun e => by simpa only [ite_eq_right e] using hm', by simpa using h.stamps_lt⟩

private theorem popFirstLoop_spec {n round : ℕ} :
    ∀ (fuel : ℕ) (st : PartState) (v : ℕ) (restC : List ℕ) (restP : List (List ℕ)),
      (clsOrder st.kids st.stack).length + nonEmptyKids st.kids ≤ fuel →
      PartInv n round st →
      partOf st (clsOrder st.kids st.stack) = (v :: restC) :: restP →
      let res := popFirstLoop st fuel
      res.1 = v ∧ PartInv n round res.2 ∧
        partOf res.2 (clsOrder res.2.kids res.2.stack) =
          if restC.isEmpty then restP else restC :: restP
  | 0, _, _, _, _, hfuel, _, hpart => by simp_all [partOf]
  | fuel + 1, ⟨[], _, _, _, _, _⟩, _, _, _, _, _, hpart => by simp [clsOrder, partOf] at hpart
  | fuel + 1, ⟨c :: rest, vCls, cElems, kids, cStamp, cSplit⟩, v, restC, restP,
      hfuel, hinv, hpart => by
    have hc_lt : c < kids.size := hinv.c_sz.1.symm ▸ (hinv.stack_lt c List.mem_cons_self).2
    dsimp only [popFirstLoop]
    cases hks : (kids.getD c []).isEmpty
    · obtain ⟨hord, hinv1⟩ := popFirst_expand_inv hinv
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact popFirstLoop_spec fuel _ v restC restP
        (Nat.le_of_lt_succ ((Nat.add_lt_add_left (nonEmptyKids_set!_lt hc_lt hks) _).trans_le
          (hord ▸ hfuel))) hinv1 (hord.symm ▸ hpart)
    · have hord_c : clsOrder kids (c :: rest) = c :: clsOrder kids rest := by
        rw [clsOrder, List.flatMap_cons, treeOrder]
        simp [clsOrder, hc_lt, List.isEmpty_iff.mp hks]
      have hnd_c := List.nodup_cons.mp (hord_c ▸ hinv.cls_nd)
      have hpl := popLive_spec vCls c (cElems.getD c []) (hinv.elems_pw c (hord_c ▸
        List.mem_cons_self)).1
      rw [hord_c, partOf, List.map_cons, List.filter_cons] at hpart
      cases hlc : (cElems.getD c []).filter fun u => vCls.getD u 0 == c with
      | nil =>
        simp only [hlc ▸ hpl, liveOf, hlc, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hpart ⊢
        exact popFirstLoop_spec fuel _ v restC restP (Nat.le_of_succ_le_succ (by simpa [hord_c,
          Nat.succ_add] using hfuel)) ⟨hinv.vCls_sz, hinv.c_sz, hinv.c_pos, hinv.tree_wf,
          fun _ hd => hinv.stack_lt _ (.tail _ hd), hnd_c.2, fun _ hd =>
          hinv.elems_pw _ (hord_c ▸ .tail _ hd), fun u hu hne =>
            ⟨(List.mem_cons.mp (hord_c ▸ (hinv.vCls_mem u hu hne).1)).resolve_left
              fun (e : vCls.getD u 0 = c) => List.not_mem_nil (Eq.mp (congrArg (u ∈ ·) hlc)
                ((List.mem_filter (p := (vCls.getD · 0 == c))).mpr
                  ⟨e ▸ (hinv.vCls_mem u hu hne).2, beq_iff_eq.mpr e⟩)),
            (hinv.vCls_mem u hu hne).2⟩, hinv.stamps_lt⟩ hpart
      | cons v0 rl =>
        obtain ⟨⟨rfl, rfl⟩, hrestP⟩ : (v0 :: rl = v :: restC) ∧ _ := by simpa only [liveOf, hlc,
          List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.cons.injEq] using hpart
        obtain ⟨rem, hpop, hr_pw, hr_sub, hv_notr, hr_live⟩ := hlc ▸ hpl
        obtain ⟨hv_in, hv_c⟩ := List.mem_filter.mp (hlc ▸ List.mem_cons_self : v ∈ _)
        have hv_sz := hinv.vCls_sz.symm ▸ (hinv.elems_pw c (hord_c ▸ List.mem_cons_self)).2 v hv_in
        let st' : PartState := ⟨c :: rest, vCls.set! v 0, cElems.set! c rem, kids, cStamp, cSplit⟩
        simp only [↓reduceIte, hpop]
        refine ⟨trivial, popFirst_take_inv hinv hlc hr_pw hr_sub hr_live, ?_⟩
        rw [hord_c, partOf, List.map_cons, List.filter_cons, show liveOf st' c = restC from by
          simpa only [st', liveOf, getD_set!_eq cElems c c [] rem (hinv.c_sz.1 ▸ hc_lt), ↓reduceIte]
            using (filter_set!_zero_of_notMem hv_sz (hinv.cls_bounds (hord_c ▸
            List.mem_cons_self)).1 fun h => hv_notr (List.mem_filter.mp h).1).trans hr_live,
          show ((clsOrder kids rest).map (liveOf st')).filter (!·.isEmpty) = restP from
            (congrArg (List.filter _) (List.map_congr_left fun d hd => by
              simpa only [st', liveOf, getD_set!_eq cElems c d [] rem (hinv.c_sz.1 ▸ hc_lt),
                ite_eq_right (fun (e : d = c) => hnd_c.1 (e ▸ hd))] using filter_set!_zero_of_notMem
                hv_sz (hinv.cls_bounds (hord_c ▸ .tail _ hd)).1 fun h => hnd_c.1 ((beq_iff_eq.mp
                  (List.mem_filter.mp h).2).symm.trans (beq_iff_eq.mp hv_c) ▸ hd))).trans hrestP]
        cases restC.isEmpty <;> rfl

private def expandCls (cSplit : Array ℕ) (C0 : ℕ → List ℕ) (done : List ℕ) (cls0 : List ℕ) :
    List ℕ :=
  cls0.flatMap fun c =>
    if ((C0 c).filter fun x => decide (x ∈ done)).isEmpty then [c] else [cSplit.getD c 0, c]

private theorem expandCls_mem_orig {cSplit : Array ℕ} {C0 : ℕ → List ℕ} {done cls0 : List ℕ}
    {c : ℕ} (hc : c ∈ cls0) : c ∈ expandCls cSplit C0 done cls0 :=
  List.mem_flatMap.mpr ⟨c, hc, by split_ifs <;> simp⟩

private theorem expandCls_mem_split {cSplit : Array ℕ} {C0 : ℕ → List ℕ} {done cls0 : List ℕ}
    {c : ℕ} (hc : c ∈ cls0) (hS : ((C0 c).filter fun x => decide (x ∈ done)) ≠ []) :
    cSplit.getD c 0 ∈ expandCls cSplit C0 done cls0 :=
  List.mem_flatMap.mpr ⟨c, hc, by
    rw [List.isEmpty_eq_false_iff.mpr hS]
    simp⟩

private theorem expandCls_nodup_split {cSplit : Array ℕ} {C0 : ℕ → List ℕ} {done cls0 : List ℕ}
    (hnd : (expandCls cSplit C0 done cls0).Nodup) {c : ℕ} (hc : c ∈ cls0)
    (hS : ((C0 c).filter fun x => decide (x ∈ done)) ≠ []) :
    (∀ d ∈ cls0, cSplit.getD c 0 ≠ d) ∧
    (∀ d ∈ cls0, d ≠ c → ((C0 d).filter fun x => decide (x ∈ done)) ≠ [] →
      cSplit.getD c 0 ≠ cSplit.getD d 0) := by
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hc
  have hSe : ((C0 c).filter fun x => decide (x ∈ done)).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr hS
  have hexp : expandCls cSplit C0 done (L ++ c :: R) =
      expandCls cSplit C0 done L ++ cSplit.getD c 0 :: c :: expandCls cSplit C0 done R := by
    simp only [expandCls, List.flatMap_append, List.flatMap_cons, hSe, Bool.false_eq_true,
      ↓reduceIte, List.cons_append, List.nil_append]
  rw [hexp, List.nodup_append, List.nodup_cons] at hnd
  have hLR : ∀ x ∈ expandCls cSplit C0 done L ++ expandCls cSplit C0 done R,
      cSplit.getD c 0 ≠ x := fun x hx e =>
    (List.mem_append.mp hx).elim (fun hL => hnd.2.2 x hL _ List.mem_cons_self e.symm)
      (fun hR => hnd.2.1.1 (List.mem_cons_of_mem _ (e ▸ hR)))
  refine ⟨fun d hd => ?_, fun d hd hdc hdS => ?_⟩
  · rcases List.mem_append.mp hd with hL | hCR
    · exact hLR d (List.mem_append_left _ (expandCls_mem_orig hL))
    · exact (List.mem_cons.mp hCR).elim
        (fun e he => by
          subst e
          rw [he] at hnd
          exact hnd.2.1.1 List.mem_cons_self)
        (fun hR => hLR d (List.mem_append_right _ (expandCls_mem_orig hR)))
  · have hdLR : d ∈ L ++ R := by simpa [hdc] using hd
    exact (List.mem_append.mp hdLR).elim
      (fun hL => hLR _ (List.mem_append_left _ (expandCls_mem_split hL hdS)))
      (fun hR => hLR _ (List.mem_append_right _ (expandCls_mem_split hR hdS)))

private theorem liveOf_filter_append_ne {st0 : PartState} {done : List ℕ} {u d : ℕ}
    (hdu : st0.vCls.getD u 0 ≠ d) :
    (liveOf st0 d).filter (fun x => decide (x ∈ done ++ [u])) =
      (liveOf st0 d).filter (fun x => decide (x ∈ done)) :=
  List.filter_congr fun x hx => by
    have hxu : x ≠ u := fun e => hdu (e ▸ beq_iff_eq.mp (List.mem_filter.mp hx).2)
    simp [hxu]

private theorem liveOf_filter_ne_nil {st0 : PartState} {xs : List ℕ} {u : ℕ}
    (hu_in : u ∈ st0.cElems.getD (st0.vCls.getD u 0) []) (hux : u ∈ xs) :
    ((liveOf st0 (st0.vCls.getD u 0)).filter fun x => decide (x ∈ xs)) ≠ [] :=
  List.ne_nil_of_mem (List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨hu_in, beq_self_eq_true _⟩, decide_eq_true hux⟩)

private theorem expandCls_insert {cSplit cSplit' : Array ℕ} {C0 : ℕ → List ℕ}
    {done cls0 : List ℕ} {c u sc : ℕ}
    (hc : c ∈ cls0) (hnd : (expandCls cSplit C0 done cls0).Nodup)
    (hS : (C0 c).filter (fun x => decide (x ∈ done)) = [])
    (hSc : ((C0 c).filter fun x => decide (x ∈ done ++ [u])) ≠ [])
    (hnot : ∀ d ∈ cls0, d ≠ c → (C0 d).filter (fun x => decide (x ∈ done ++ [u])) =
      (C0 d).filter (fun x => decide (x ∈ done)))
    (hsp : ∀ d ∈ cls0, cSplit'.getD d 0 = if d = c then sc else cSplit.getD d 0) :
    (expandCls cSplit C0 done cls0).flatMap (fun x => if x = c then [sc, c] else [x]) =
      expandCls cSplit' C0 (done ++ [u]) cls0 := by
  simp only [expandCls, List.flatMap_assoc]
  refine List.flatMap_congr fun d hd => ?_
  by_cases hdc : d = c
  · subst d
    rw [hS, List.isEmpty_eq_false_iff.mpr hSc, hsp c hc, ite_eq_left rfl]
    simp
  · rw [hnot d hd hdc, hsp d hd, ite_eq_right hdc]
    split_ifs with hde
    · simp [hdc]
    · have hsc_ne := (expandCls_nodup_split hnd hd
        (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hde))).1 c hc
      rw [List.flatMap_cons, List.flatMap_singleton, ite_eq_right hsc_ne, ite_eq_right hdc]
      rfl

private theorem filter_cons_of_lt {C done : List ℕ} {u : ℕ}
    (hpw : C.Pairwise (· < ·)) (hu : u ∈ C) (hlt : ∀ x ∈ done, u < x) :
    C.filter (fun x => decide (x ∈ done ++ [u])) =
      u :: C.filter (fun x => decide (x ∈ done)) := by
  induction C with
  | nil => cases hu
  | cons a C ih =>
    obtain ⟨ha, hpw'⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hu with rfl | hu'
    · simp only [List.filter_cons, List.mem_append, List.mem_singleton, or_true, decide_true,
        ↓reduceIte, show u ∉ done from fun h => Nat.lt_irrefl u (hlt u h), decide_false,
        Bool.false_eq_true]
      exact congrArg (u :: ·) (List.filter_congr fun b hb => by simp [Nat.ne_of_gt (ha b hb)])
    · have ha_nd : a ∉ done := fun h => Nat.lt_asymm (ha u hu') (hlt a h)
      have ha_nd' : a ∉ done ++ [u] := by simp [ha_nd, Nat.ne_of_lt (ha u hu')]
      rw [List.filter_cons, List.filter_cons, decide_eq_false ha_nd', decide_eq_false ha_nd]
      exact ih hpw' hu'

private structure AllocInv (n round : ℕ) (st0 : PartState) (done : List ℕ)
    (st : PartState) : Prop where
  stack_eq : st.stack = st0.stack
  vCls_eq : st.vCls = st0.vCls
  c_ge : st0.cElems.size ≤ st.cElems.size
  c_sz : st.kids.size = st.cElems.size ∧ st.cStamp.size = st.cElems.size ∧
    st.cSplit.size = st.cElems.size
  tree_wf : TreeWF st.kids
  cls_eq : clsOrder st.kids st.stack =
    expandCls st.cSplit (liveOf st0) done (clsOrder st0.kids st0.stack)
  cls_nd : (clsOrder st.kids st.stack).Nodup
  elems_eq : ∀ d < st.cElems.size,
    st.cElems.getD d [] = if d < st0.cElems.size then st0.cElems.getD d [] else []
  split_ge : ∀ c ∈ clsOrder st0.kids st0.stack,
    ((liveOf st0 c).filter fun x => decide (x ∈ done)) ≠ [] →
    st0.cElems.size ≤ st.cSplit.getD c 0
  stamps_le : ∀ d < st.cElems.size, st.cStamp.getD d 0 ≤ round
  stamp_iff : ∀ c ∈ clsOrder st0.kids st0.stack,
    st.cStamp.getD c 0 = round ↔ ((liveOf st0 c).filter fun x => decide (x ∈ done)) ≠ []

private theorem AllocInv.cls_bounds {n round : ℕ} {st0 st : PartState} {done : List ℕ}
    (h0 : PartInv n round st0) (h : AllocInv n round st0 done st)
    {c : ℕ} (hc : c ∈ clsOrder st.kids st.stack) : 0 < c ∧ c < st.cElems.size := by
  have hb := clsOrder_bounds h.tree_wf (fun r hr =>
    let hs := h0.stack_lt r (h.stack_eq ▸ hr)
    ⟨hs.1, h.c_sz.1.symm ▸ Nat.lt_of_lt_of_le hs.2 h.c_ge⟩) hc
  exact ⟨hb.1, h.c_sz.1 ▸ hb.2⟩

private theorem allocSplits_foldl_inv {n round : ℕ} {st0 : PartState}
    (hinv0 : PartInv n round st0) :
    ∀ (rem done : List ℕ) (st : PartState), (∀ x ∈ rem, x < n) →
      AllocInv n round st0 done st →
      AllocInv n round st0 (done ++ rem) (rem.foldl (allocSplitNbr round) st)
  | [], _, _, _, ha => by simpa using ha
  | u :: rem, done, st, hlt, ha => by
    have hu_lt : u < n := hlt u List.mem_cons_self
    rw [List.foldl_cons, show done ++ u :: rem = (done ++ [u]) ++ rem by simp]
    refine allocSplits_foldl_inv hinv0 rem (done ++ [u]) _ (fun x hx => hlt x (.tail _ hx)) ?_
    simp only [allocSplitNbr, ha.vCls_eq]
    by_cases hskip : st0.vCls.getD u 0 = 0 ∨
        ((liveOf st0 (st0.vCls.getD u 0)).filter fun x => decide (x ∈ done)) ≠ []
    · have hne_iff d (hd : d ∈ clsOrder st0.kids st0.stack) :
          ((liveOf st0 d).filter fun x => decide (x ∈ done ++ [u])) ≠ [] ↔
            ((liveOf st0 d).filter fun x => decide (x ∈ done)) ≠ [] :=
        if hdc : d = st0.vCls.getD u 0 then let hc0 := Nat.ne_of_gt (hinv0.cls_bounds hd).1
          hdc ▸ ⟨fun _ => hskip.resolve_left (hdc ▸ hc0), fun _ => liveOf_filter_ne_nil
            (hinv0.vCls_mem u hu_lt (hdc ▸ hc0)).2 (by simp)⟩
        else by rw [liveOf_filter_append_ne (Ne.symm hdc)]
      rw [show (st0.vCls.getD u 0 == 0 ||
          st.cStamp.getD (st0.vCls.getD u 0) 0 == round) = true from
        hskip.elim (fun h => by simp [h]) fun hS => (eq_or_ne (st0.vCls.getD u 0) 0).elim
          (fun h => by simp [h]) fun hc0 => by rw [beq_iff_eq.mpr ((ha.stamp_iff _
            (hinv0.vCls_mem u hu_lt hc0).1).mpr hS), Bool.or_true], ite_eq_left rfl]
      exact ⟨ha.stack_eq, ha.vCls_eq, ha.c_ge, ha.c_sz, ha.tree_wf, ha.cls_eq.trans
        (List.flatMap_congr fun d hd => congrArg (if · then [d] else [st.cSplit.getD d 0, d])
          (Bool.eq_iff_iff.mpr (by
            simpa only [List.isEmpty_iff] using not_iff_not.mp (hne_iff d hd)))).symm,
        ha.cls_nd, ha.elems_eq, fun d hd hne => ha.split_ge d hd ((hne_iff d hd).mp hne),
        ha.stamps_le, fun d hd => (ha.stamp_iff d hd).trans (hne_iff d hd).symm⟩
    · obtain ⟨hc0, hS⟩ := (not_or.mp hskip).imp_right not_not.mp
      obtain ⟨hc_mem, hu_in⟩ := hinv0.vCls_mem u hu_lt hc0
      have hSc := liveOf_filter_ne_nil hu_in (xs := done ++ [u]) (by simp)
      have hd_lt d (hd : d ∈ _) := (ha.cls_bounds hinv0 (ha.cls_eq.symm ▸ expandCls_mem_orig hd)).2
      have hc_lt : st0.vCls.getD u 0 < st.kids.size := ha.c_sz.1.symm ▸ hd_lt _ hc_mem
      have hord' := ha.c_sz.1 ▸ clsOrder_insert ha.tree_wf hc_lt fun r hr =>
        ha.c_sz.1.symm ▸ Nat.lt_of_lt_of_le (hinv0.stack_lt r (ha.stack_eq ▸ hr)).2 ha.c_ge
      have hsp d (hd : d ∈ clsOrder st0.kids st0.stack) :=
        (getD_push_set!_eq st.cSplit _ d 0 0 st.cElems.size (ha.c_sz.2.2.symm ▸
          hd_lt _ hc_mem)).trans (by rw [ha.c_sz.2.2, ite_eq_right (Nat.ne_of_lt (hd_lt d hd))])
      have hst d := (getD_push_set!_eq st.cStamp _ d 0 0 round
        (ha.c_sz.2.1.symm ▸ hd_lt _ hc_mem)).trans (by rw [ha.c_sz.2.1])
      rw [beq_false_of_ne hc0, Bool.false_or, beq_false_of_ne fun e =>
        ((ha.stamp_iff _ hc_mem).mp e) hS, ite_eq_right Bool.false_ne_true]
      refine ⟨ha.stack_eq, rfl, Nat.le_trans ha.c_ge (by simp), by simp [ha.c_sz],
        by simpa only [ha.c_sz.1] using treeWF_insert ha.tree_wf hc_lt, hord'.trans
          (ha.cls_eq ▸ expandCls_insert hc_mem (ha.cls_eq ▸ ha.cls_nd) hS hSc
            (fun _ _ hdc => liveOf_filter_append_ne (Ne.symm hdc)) hsp),
        hord' ▸ nodup_flatMap_insert ha.cls_nd fun hm => Nat.lt_irrefl _ (ha.cls_bounds hinv0 hm).2,
        fun d hd => (getD_push_eq _ _ _ _).symm ▸ by
          split_ifs <;> grind [ha.c_ge, ha.elems_eq d, Array.size_push],
        fun d hd hne => if hdc : d = st0.vCls.getD u 0 then
            (by simpa only [hsp d hd, ite_eq_left hdc] using ha.c_ge)
          else by simpa only [hsp d hd, ite_eq_right hdc] using
            ha.split_ge d hd (liveOf_filter_append_ne (Ne.symm hdc) ▸ hne),
        fun d hd => (hst d).symm ▸ (eq_or_ne d (st0.vCls.getD u 0)).elim (fun h => by simp [h])
          fun h1 => (eq_or_ne d st.cElems.size).elim
            (fun h2 => by simpa only [ite_eq_right h1, ite_eq_left h2] using Nat.zero_le round)
            fun h2 => by simpa only [ite_eq_right h1, ite_eq_right h2] using
              ha.stamps_le d (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (by simpa using hd)) h2),
        fun d hd => if h : d = st0.vCls.getD u 0 then
            (by simpa only [h, hst _, ↓reduceIte] using iff_of_true (rfl : round = round) hSc)
          else by simpa only [hst d, ite_eq_right h, ite_eq_right (Nat.ne_of_lt (hd_lt d hd))] using
            (liveOf_filter_append_ne (Ne.symm h)).symm ▸ ha.stamp_iff d hd⟩

private structure MoveInv (n : ℕ) (st0 st1 : PartState) (nbrs done : List ℕ)
    (st : PartState) : Prop where
  same : st.stack = st1.stack ∧ st.kids = st1.kids ∧ st.cStamp = st1.cStamp ∧
    st.cSplit = st1.cSplit ∧ st.cElems.size = st1.cElems.size ∧ st.vCls.size = n
  elems_orig : ∀ c ∈ clsOrder st0.kids st0.stack, st.cElems.getD c [] = st0.cElems.getD c []
  elems_split : ∀ c ∈ clsOrder st0.kids st0.stack,
    ((liveOf st0 c).filter fun x => decide (x ∈ nbrs)) ≠ [] →
    st.cElems.getD (st1.cSplit.getD c 0) [] = (liveOf st0 c).filter fun x => decide (x ∈ done)
  vCls_eq : ∀ u < n, st.vCls.getD u 0 =
    if u ∈ done ∧ st0.vCls.getD u 0 ≠ 0 then st1.cSplit.getD (st0.vCls.getD u 0) 0
    else st0.vCls.getD u 0

private theorem moveNbrs_foldl_inv {n round : ℕ} {st0 st1 : PartState} {nbrs : List ℕ}
    (hinv0 : PartInv n round st0) (ha : AllocInv n round st0 nbrs st1) :
    ∀ (rem done : List ℕ) (st : PartState),
      rem.Pairwise (· > ·) → (∀ x ∈ rem, x < n) → (∀ x ∈ rem, x ∈ nbrs) →
      (∀ x ∈ done, ∀ y ∈ rem, y < x) → MoveInv n st0 st1 nbrs done st →
      MoveInv n st0 st1 nbrs (done ++ rem) (rem.foldl moveNbr st)
  | [], _, _, _, _, _, _, hm => by simpa using hm
  | u :: rem, done, st, hpw, hlt, hsub, hgt, hm => by
    obtain ⟨hu_rem, hpw'⟩ := List.pairwise_cons.mp hpw
    have hu_lt : u < n := hlt u List.mem_cons_self
    have hu_done : ∀ x ∈ done, u < x := fun x hx => hgt x hx u List.mem_cons_self
    have hstep : MoveInv n st0 st1 nbrs (done ++ [u]) (moveNbr st u) := by
      have hvc : st.vCls.getD u 0 = st0.vCls.getD u 0 := by
        simpa [show u ∉ done from fun h => Nat.lt_irrefl u (hu_done u h)] using hm.vCls_eq u hu_lt
      dsimp only [moveNbr]
      rw [hvc, hm.same.2.2.2.1]
      by_cases hc0 : st0.vCls.getD u 0 = 0
      · rw [hc0, beq_self_eq_true, ite_eq_left rfl]
        exact ⟨hm.same, hm.elems_orig, fun d hd hS =>
          (hm.elems_split d hd hS).trans (liveOf_filter_append_ne fun e =>
            Nat.ne_of_gt (hinv0.cls_bounds hd).1 (e.symm.trans hc0)).symm,
          fun x hx => by
            rw [hm.vCls_eq x hx]
            by_cases hxu : x = u <;> simp [hxu, hc0]⟩
      · obtain ⟨hc_mem, hu_in⟩ := hinv0.vCls_mem u hu_lt hc0
        have hSn := liveOf_filter_ne_nil hu_in (hsub u List.mem_cons_self)
        have hS_cons : (liveOf st0 (st0.vCls.getD u 0)).filter (fun x => decide (x ∈ done ++ [u])) =
            u :: (liveOf st0 (st0.vCls.getD u 0)).filter fun x => decide (x ∈ done) :=
          filter_cons_of_lt ((hinv0.elems_pw _ hc_mem).1.filter _)
            (List.mem_filter.mpr ⟨hu_in, beq_self_eq_true _⟩) hu_done
        have hsc_lt : st1.cSplit.getD (st0.vCls.getD u 0) 0 < st.cElems.size :=
          hm.same.2.2.2.2.1.symm ▸
            (ha.cls_bounds hinv0 (ha.cls_eq.symm ▸ expandCls_mem_split hc_mem hSn)).2
        obtain ⟨h1, h2⟩ := expandCls_nodup_split (ha.cls_eq ▸ ha.cls_nd) hc_mem hSn
        have hmod (d : ℕ) :=
          getD_modify_eq st.cElems (st1.cSplit.getD (st0.vCls.getD u 0) 0) d [] (u :: ·) hsc_lt
        rw [beq_false_of_ne hc0, ite_eq_right Bool.false_ne_true]
        refine ⟨by simp [hm.same],
          fun d hd => by rw [hmod d, ite_eq_right (h1 d hd).symm, hm.elems_orig d hd],
          fun d hd hS => by
            by_cases hdc : d = st0.vCls.getD u 0
            · subst d
              rw [hmod _, ite_eq_left rfl, hS_cons, hm.elems_split _ hc_mem hSn]
            · rw [hmod _, ite_eq_right (h2 d hd hdc hS).symm, liveOf_filter_append_ne (Ne.symm hdc),
                hm.elems_split d hd hS],
          fun x hx => by
            rw [getD_set!_eq st.vCls u x 0 _ (hm.same.2.2.2.2.2.symm ▸ hu_lt)]
            by_cases hxu : x = u
            · subst x
              rw [ite_eq_left rfl, ite_eq_left ⟨by simp, hc0⟩]
            · rw [ite_eq_right hxu, hm.vCls_eq x hx]
              simp [hxu]⟩
    simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using
      moveNbrs_foldl_inv hinv0 ha rem (done ++ [u]) (moveNbr st u) hpw'
        (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy => (List.mem_append.mp hx).elim
          (fun h => hgt x h y (List.mem_cons_of_mem _ hy))
          (fun h => List.mem_singleton.mp h ▸ hu_rem y hy)) hstep

private structure MidInv (n round : ℕ) (st0 : PartState) (done : List ℕ)
    (st : PartState) : Prop where
  stack_eq : st.stack = st0.stack
  vCls_sz : st.vCls.size = n
  c_ge : st0.cElems.size ≤ st.cElems.size
  c_sz : st.kids.size = st.cElems.size ∧ st.cStamp.size = st.cElems.size ∧
    st.cSplit.size = st.cElems.size
  tree_wf : TreeWF st.kids
  cls_eq : clsOrder st.kids st.stack =
    expandCls st.cSplit (liveOf st0) done (clsOrder st0.kids st0.stack)
  cls_nd : (clsOrder st.kids st.stack).Nodup
  elems_orig : ∀ c ∈ clsOrder st0.kids st0.stack, st.cElems.getD c [] = st0.cElems.getD c []
  elems_split : ∀ c ∈ clsOrder st0.kids st0.stack,
    ((liveOf st0 c).filter fun x => decide (x ∈ done)) ≠ [] →
    st.cElems.getD (st.cSplit.getD c 0) [] = (liveOf st0 c).filter fun x => decide (x ∈ done)
  vCls_eq : ∀ u < n, st.vCls.getD u 0 =
    if u ∈ done ∧ st0.vCls.getD u 0 ≠ 0 then st.cSplit.getD (st0.vCls.getD u 0) 0
    else st0.vCls.getD u 0
  stamps_le : ∀ d < st.cElems.size, st.cStamp.getD d 0 ≤ round

private theorem MidInv.liveOf_orig {n round : ℕ} {st0 st : PartState} {done : List ℕ}
    (h0 : PartInv n round st0) (h : MidInv n round st0 done st)
    {c : ℕ} (hc : c ∈ clsOrder st0.kids st0.stack) :
    liveOf st c = (liveOf st0 c).filter fun x => !decide (x ∈ done) := by
  simp only [liveOf, h.elems_orig c hc, List.filter_filter]
  refine List.filter_congr fun x hx => ?_
  rw [h.vCls_eq x ((h0.elems_pw c hc).2 x hx)]
  by_cases hxn : x ∈ done
  · by_cases hx0 : st0.vCls.getD x 0 = 0
    · simp [hxn, hx0, (Nat.ne_of_gt (h0.cls_bounds hc).1).symm]
    · obtain ⟨hd, hx_in⟩ := h0.vCls_mem x ((h0.elems_pw c hc).2 x hx) hx0
      rw [ite_eq_left ⟨hxn, hx0⟩, beq_false_of_ne ((expandCls_nodup_split (h.cls_eq ▸ h.cls_nd) hd
        (liveOf_filter_ne_nil hx_in hxn)).1 c hc), decide_eq_true hxn]
      rfl
  · simp [hxn]

private theorem MidInv.liveOf_split {n round : ℕ} {st0 st : PartState} {done : List ℕ}
    (h0 : PartInv n round st0) (h : MidInv n round st0 done st)
    {c : ℕ} (hc : c ∈ clsOrder st0.kids st0.stack)
    (hS : ((liveOf st0 c).filter fun x => decide (x ∈ done)) ≠ []) :
    liveOf st (st.cSplit.getD c 0) = (liveOf st0 c).filter fun x => decide (x ∈ done) := by
  simp only [liveOf, h.elems_split c hc hS]
  refine List.filter_eq_self.mpr fun x hx => ?_
  obtain ⟨hx1, hxn⟩ := List.mem_filter.mp hx
  obtain ⟨hxe, hxv⟩ := List.mem_filter.mp hx1
  rw [h.vCls_eq x ((h0.elems_pw c hc).2 x hxe),
    ite_eq_left ⟨of_decide_eq_true hxn, beq_iff_eq.mp hxv ▸ Nat.ne_of_gt (h0.cls_bounds hc).1⟩,
    beq_iff_eq.mp hxv, beq_self_eq_true]

private theorem MidInv.elems_pw_of {n round : ℕ} {st0 st : PartState} {done : List ℕ}
    (h0 : PartInv n round st0) (h : MidInv n round st0 done st)
    {d : ℕ} (hd : d ∈ clsOrder st.kids st.stack) :
    (st.cElems.getD d []).Pairwise (· < ·) ∧ ∀ u ∈ st.cElems.getD d [], u < n := by
  obtain ⟨c, hc, hdm⟩ := List.mem_flatMap.mp (h.cls_eq ▸ hd)
  split_ifs at hdm with hSe
  · rw [List.mem_singleton.mp hdm, h.elems_orig c hc]
    exact h0.elems_pw c hc
  · rcases List.mem_cons.mp hdm with rfl | hdm
    · rw [h.elems_split c hc (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hSe))]
      exact ⟨((h0.elems_pw c hc).1.filter _).filter _, fun x hx =>
        (h0.elems_pw c hc).2 x (List.mem_filter.mp (List.mem_filter.mp hx).1).1⟩
    · rw [List.mem_singleton.mp hdm, h.elems_orig c hc]
      exact h0.elems_pw c hc

private theorem MidInv.vCls_mem_of {n round : ℕ} {st0 st : PartState} {done : List ℕ}
    (h0 : PartInv n round st0) (h : MidInv n round st0 done st)
    {u : ℕ} (hu : u < n) (hne : st.vCls.getD u 0 ≠ 0) :
    st.vCls.getD u 0 ∈ clsOrder st.kids st.stack ∧
      u ∈ st.cElems.getD (st.vCls.getD u 0) [] := by
  rw [h.vCls_eq u hu] at hne ⊢
  have hu0 : st0.vCls.getD u 0 ≠ 0 := fun e => hne (by simp [e])
  obtain ⟨hc, hu_in⟩ := h0.vCls_mem u hu hu0
  by_cases hun : u ∈ done
  · have hS := liveOf_filter_ne_nil hu_in hun
    simp only [hun, hu0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    exact ⟨h.cls_eq.symm ▸ expandCls_mem_split hc hS, h.elems_split _ hc hS ▸
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hu_in, beq_self_eq_true _⟩, decide_eq_true hun⟩⟩
  · simp only [hun, false_and, ↓reduceIte]
    exact ⟨h.cls_eq.symm ▸ expandCls_mem_orig hc, h.elems_orig _ hc ▸ hu_in⟩

private theorem refinePart_filter_nonempty (p : ℕ → Bool) :
    ∀ l : List (List ℕ),
      (l.filter fun C => !C.isEmpty).flatMap (splitClass p) = l.flatMap (splitClass p)
  | [] => rfl
  | a :: t => by
    simp only [List.filter_cons, List.flatMap_cons]
    cases ha : a.isEmpty
    · simp [refinePart_filter_nonempty p t]
    · simp [List.isEmpty_iff.mp ha, splitClass, refinePart_filter_nonempty p t]

private theorem MidInv.partOf_eq {n round : ℕ} {st0 st : PartState} {done : List ℕ}
    (h0 : PartInv n round st0) (h : MidInv n round st0 done st) :
    partOf st (clsOrder st.kids st.stack) =
      refinePart (fun u => decide (u ∈ done)) (partOf st0 (clsOrder st0.kids st0.stack)) := by
  rw [h.cls_eq]
  simp only [partOf, expandCls, refinePart, List.map_flatMap, List.filter_flatMap,
    refinePart_filter_nonempty, List.flatMap_map]
  refine List.flatMap_congr fun c hc => ?_
  cases hs : ((liveOf st0 c).filter fun x => decide (x ∈ done)).isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.filter_cons,
      List.filter_nil, h.liveOf_split h0 hc (List.isEmpty_eq_false_iff.mp hs),
      h.liveOf_orig h0 hc, splitClass, hs]
    cases ((liveOf st0 c).filter fun x => !decide (x ∈ done)).isEmpty <;> rfl
  · simp only [↓reduceIte, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
      h.liveOf_orig h0 hc, splitClass, hs]
    cases ((liveOf st0 c).filter fun x => !decide (x ∈ done)).isEmpty <;> rfl

private theorem allocSplits_spec {n round : ℕ} {st1 : PartState} {nbrs : List ℕ}
    (hinv1 : PartInv n round st1) (hlt : ∀ x ∈ nbrs, x < n) :
    AllocInv n round st1 nbrs (nbrs.foldl (allocSplitNbr round) st1) := by
  simpa using allocSplits_foldl_inv hinv1 nbrs [] st1 hlt
    ⟨rfl, rfl, le_rfl, hinv1.c_sz, hinv1.tree_wf, by simp [expandCls], hinv1.cls_nd,
      fun _ hd => (ite_eq_left hd).symm, fun _ _ hne => absurd (by simp) hne,
      fun d hd => Nat.le_of_lt (hinv1.stamps_lt d hd), fun c hc => by
        rw [List.filter_eq_nil_iff.mpr (by simp)]
        simp only [ne_eq, not_true_eq_false, iff_false]
        exact Nat.ne_of_lt (hinv1.stamps_lt c (hinv1.cls_bounds hc).2)⟩

private theorem moveNbrs_to_midInv {n round : ℕ} {st1 st1' : PartState} {nbrs : List ℕ}
    (hinv1 : PartInv n round st1) (ha : AllocInv n round st1 nbrs st1')
    (hpw : nbrs.Pairwise (· > ·)) (hlt : ∀ x ∈ nbrs, x < n) :
    MidInv n round st1 nbrs (nbrs.foldl moveNbr st1') := by
  have hm : MoveInv n st1 st1' nbrs nbrs (nbrs.foldl moveNbr st1') := by
    simpa using moveNbrs_foldl_inv hinv1 ha nbrs [] st1' hpw hlt (fun _ h => h)
      (fun _ h => nomatch h) ⟨⟨rfl, rfl, rfl, rfl, rfl, ha.vCls_eq ▸ hinv1.vCls_sz⟩,
        fun c hc => (ha.elems_eq c (Nat.lt_of_lt_of_le (hinv1.cls_bounds hc).2 ha.c_ge)).trans
          (ite_eq_left (hinv1.cls_bounds hc).2),
        fun c hc hS => (ha.elems_eq _ (ha.cls_bounds hinv1
          (ha.cls_eq.symm ▸ expandCls_mem_split hc hS)).2).trans
          ((ite_eq_right (Nat.not_lt_of_ge (ha.split_ge c hc hS))).trans (by simp)),
        fun _ _ => by simp [ha.vCls_eq]⟩
  exact ⟨hm.same.1.trans ha.stack_eq, hm.same.2.2.2.2.2, hm.same.2.2.2.2.1.symm ▸ ha.c_ge,
    by simp [hm.same, ha.c_sz], hm.same.2.1.symm ▸ ha.tree_wf,
    hm.same.1.symm ▸ hm.same.2.1.symm ▸ hm.same.2.2.2.1.symm ▸ ha.cls_eq,
    hm.same.1.symm ▸ hm.same.2.1.symm ▸ ha.cls_nd, hm.elems_orig,
    hm.same.2.2.2.1.symm ▸ hm.elems_split, hm.same.2.2.2.1.symm ▸ hm.vCls_eq,
    fun d hd => hm.same.2.2.1.symm ▸ ha.stamps_le d (hm.same.2.2.2.2.1 ▸ hd)⟩

private theorem lexBFSLoop_eq_partLexLoop {G : Graph} {fg : FastGraph} (hfg : FastGraphSpec G fg) :
    ∀ (rem round : ℕ) (st : PartState) (vis : List ℕ),
      PartInv fg.verts.size round st →
      (partOf st (clsOrder st.kids st.stack)).flatten.length = rem →
      lexBFSLoop fg.adj round st vis.reverse rem =
        partLexLoop (fun v u => decide (u ∈ fg.adj.getD v [])) vis
          (partOf st (clsOrder st.kids st.stack)) rem
  | 0, _, _, vis, _, _ => by simp [lexBFSLoop, partLexLoop]
  | rem + 1, round, st, vis, hinv, hrem => by
    cases hpart : partOf st (clsOrder st.kids st.stack) with
    | nil => simp [hpart] at hrem
    | cons C restP =>
      cases C with
      | nil => exact absurd (List.mem_filter.mp (hpart ▸ List.mem_cons_self)).2 (by simp)
      | cons v restC =>
        have hfuel : (clsOrder st.kids st.stack).length + nonEmptyKids st.kids ≤
            2 * st.cElems.size := Nat.two_mul _ ▸ Nat.add_le_add
          ((List.toFinset_card_of_nodup hinv.cls_nd).symm.trans_le ((Finset.card_le_card fun c hc =>
            Finset.mem_range.mpr (hinv.cls_bounds (List.mem_toFinset.mp hc)).2).trans_eq
            (Finset.card_range _)))
          (hinv.c_sz.1 ▸ (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
        obtain ⟨hv_eq, hinv1, hpart1⟩ :=
          popFirstLoop_spec (2 * st.cElems.size) st v restC restP hfuel hinv hpart
        have hv_lt : v < fg.verts.size := by
          obtain ⟨D, hD, hvD⟩ := List.mem_flatten.mp (hpart ▸ List.mem_flatten.mpr
            ⟨v :: restC, List.mem_cons_self, List.mem_cons_self⟩)
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hD).1
          exact (hinv.elems_pw c hc).2 v (List.mem_filter.mp hvD).1
        have hnl : ∀ x ∈ fg.adj.getD v [], x < fg.verts.size := fun x hx =>
          hfg.adj_size ▸ hfg.adj_lt v x hx
        have hmid2 := moveNbrs_to_midInv hinv1 (allocSplits_spec hinv1 hnl) (hfg.adj_desc v hv_lt)
          hnl
        have href : refinePart (fun u => decide (u ∈ fg.adj.getD v []))
            (partOf (popFirstLoop st (2 * st.cElems.size)).2
              (clsOrder (popFirstLoop st (2 * st.cElems.size)).2.kids
                (popFirstLoop st (2 * st.cElems.size)).2.stack)) =
            refinePart (fun u => decide (u ∈ fg.adj.getD v [])) (restC :: restP) := by
          rw [hpart1]
          cases restC <;> simp [refinePart, splitClass]
        simpa only [lexBFSLoop, hv_eq, partLexLoop, List.reverse_append, List.reverse_singleton,
          List.singleton_append, hmid2.partOf_eq hinv1, href] using lexBFSLoop_eq_partLexLoop hfg
          rem (round + 1) _ (vis ++ [v]) ⟨hmid2.vCls_sz, hmid2.c_sz,
            Nat.lt_of_lt_of_le hinv1.c_pos hmid2.c_ge, hmid2.tree_wf,
            fun r hr => ⟨(hinv1.stack_lt r (hmid2.stack_eq ▸ hr)).1,
              Nat.lt_of_lt_of_le (hinv1.stack_lt r (hmid2.stack_eq ▸ hr)).2 hmid2.c_ge⟩,
            hmid2.cls_nd, fun _ hd => hmid2.elems_pw_of hinv1 hd,
            fun _ hu hne => hmid2.vCls_mem_of hinv1 hu hne,
            fun d hd => Nat.lt_succ_of_le (hmid2.stamps_le d hd)⟩ (by
              rw [hmid2.partOf_eq hinv1, href, (refinePart_flatten_perm _ _).length_eq]
              simpa [hpart] using Nat.succ.inj (by simpa [hpart] using hrem))

private theorem initPartState_inv {n : ℕ} (hn : 0 < n) :
    PartInv n 1 (initPartState n) ∧
      partOf (initPartState n) (clsOrder (initPartState n).kids (initPartState n).stack) =
        [List.range n] := by
  have hcls : clsOrder (initPartState n).kids (initPartState n).stack = [1] := by
    simp only [clsOrder, initPartState, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [treeOrder]
    simp
  have hlive : liveOf (initPartState n) 1 = List.range n := List.filter_eq_self.mpr fun u hu => by
    simp [initPartState, Array.getD_eq_getD_getElem?, List.mem_range.mp hu]
  have h01 {k : ℕ} (hk : k < 2) : k = 0 ∨ k = 1 := by omega
  refine ⟨⟨by simp [initPartState], ⟨rfl, rfl, rfl⟩, by simp [initPartState],
    fun d hd _ hch => by rcases h01 hd with rfl | rfl <;> simp [initPartState] at hch,
    by simp [initPartState], hcls ▸ List.nodup_singleton 1,
    fun c hc => List.mem_singleton.mp (hcls ▸ hc) ▸
      ⟨by simpa [initPartState] using List.pairwise_lt_range,
        fun u hu => List.mem_range.mp (by simpa [initPartState] using hu)⟩,
    fun u hu _ => hcls.symm ▸ by simp [initPartState, Array.getD_eq_getD_getElem?, hu],
    fun c hc => by rcases h01 hc with rfl | rfl <;> simp [initPartState]⟩,
    by simp [hcls, partOf, hlive, List.isEmpty_eq_false_iff.mpr
      (List.ne_nil_of_length_pos (List.length_range (n := n) ▸ hn))]⟩

private theorem lexBFSIdx_spec (G : Graph) {fg : FastGraph} (hfg : FastGraphSpec G fg) :
    (lexBFSIdx fg).map (fg.verts.getD · 0) = lexBFSGraph G ∧
    (lexBFSIdx fg).Perm (List.range fg.verts.size) := by
  set n := fg.verts.size
  have hdv : (List.range n).map (fg.verts.getD · 0) = G.distinctVertices := by
    rw [← hfg.verts_toList]
    refine List.ext_getElem (by simp [n]) fun i _ hi2 => ?_
    simp only [List.getElem_map, List.getElem_range, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by simpa [n] using hi2), Option.getD_some, Array.getElem_toList]
  have hlen : n = G.distinctVertices.length := by rw [← hfg.verts_toList, Array.length_toList]
  cases hn : n with
  | zero =>
    have hd0 : G.distinctVertices = [] := List.eq_nil_of_length_eq_zero (hlen.symm.trans hn)
    have hidx0 : lexBFSIdx fg = [] := by
      unfold lexBFSIdx
      dsimp only
      rw [show fg.verts.size = 0 from hn]
      rfl
    simp [hidx0, lexBFSGraph, hd0]
  | succ m =>
    obtain ⟨hinv0, hpart0⟩ := initPartState_inv (n := n) (by omega)
    have hlex0 : PartLexInv G fg [] [List.range n] :=
      ⟨by simpa using List.nodup_range,
        fun C hC => by
          obtain rfl := List.mem_singleton.mp hC
          exact ⟨by simp [hn], List.pairwise_lt_range⟩,
        fun u => by simp [n], ⟨fun _ _ _ _ _ _ => rfl, List.pairwise_singleton _ _⟩⟩
    have hloop := lexBFSLoop_eq_partLexLoop hfg n 1 (initPartState n) [] hinv0 (by simp [hpart0])
    have hpure := partLexLoop_spec hfg n [] [List.range n] hlex0 (by simp) List.nodup_nil
      (fun _ h => nomatch h)
    have hidx_eq : lexBFSIdx fg = lexBFSLoop fg.adj 1 (initPartState n) [] n := by
      unfold lexBFSIdx
      dsimp only
      change (if n == 0 then [] else lexBFSLoop fg.adj 1 (initPartState n) [] n) = _
      rw [hn]
      rfl
    have hfilt : ((List.range n).filter (· ∉ ([] : List ℕ))).map (fg.verts.getD · 0) =
        G.distinctVertices := by simpa using hdv
    rw [List.reverse_nil] at hloop
    rw [hidx_eq, hloop, hpart0, lexBFSGraph, ← hlen, ← hfilt]
    simpa only [List.map_nil, ← hn] using hpure

/-! #### 3. Earliest-later-neighbor PEO check (`O(|V| + |E|)`) -/

private def buildPos (n : ℕ) (ord : List ℕ) : Array ℕ :=
  (ord.foldl (init := (Array.replicate n n, 0)) fun (pos, i) v =>
    (pos.set! v i, i + 1)).1

private def earliestStep (pos : Array ℕ) (i : ℕ) (best : Option (ℕ × ℕ)) (w : ℕ) :
    Option (ℕ × ℕ) :=
  let pw := pos.getD w 0
  if i < pw then
    match best with
    | none => some (w, pw)
    | some (_, pb) => if pw < pb then some (w, pw) else best
  else best

private def findEarliestLater (pos : Array ℕ) (i : ℕ) (nbrs : List ℕ) : Option (ℕ × ℕ) :=
  nbrs.foldl (earliestStep pos i) none

private def pushQueries (pos : Array ℕ) (i p : ℕ) (queries : Array (List ℕ))
    (nbrs : List ℕ) : Array (List ℕ) :=
  nbrs.foldl (init := queries) fun q w =>
    if i < pos.getD w 0 && w != p then q.modify p (w :: ·) else q

private def buildPeoQueries (adj : Array (List ℕ)) (pos : Array ℕ) (ord : List ℕ) :
    Array (List ℕ) :=
  (ord.foldl (init := (Array.replicate adj.size [], 0)) fun (q, i) u =>
    let nbrs := adj.getD u []
    let q' := match findEarliestLater pos i nbrs with
      | none => q
      | some (p, _) => pushQueries pos i p q nbrs
    (q', i + 1)).1

private def markNbrs (stamp : ℕ) (mark : Array ℕ) (nbrs : List ℕ) : Array ℕ :=
  nbrs.foldl (init := mark) fun m w => m.set! w stamp

private def checkQueriesLoop (n : ℕ) (adj queries : Array (List ℕ)) (mark : Array ℕ)
    (p : ℕ) : Bool :=
  if _ : p < n then
    let qs := queries.getD p []
    if qs.isEmpty then
      checkQueriesLoop n adj queries mark (p + 1)
    else
      let stamp := p + 1
      let mark' := markNbrs stamp mark (adj.getD p [])
      if qs.all fun w => mark'.getD w 0 == stamp then
        checkQueriesLoop n adj queries mark' (p + 1)
      else false
  else true
termination_by n - p

private def peoCheckFast (n : ℕ) (adj : Array (List ℕ)) (ord : List ℕ) : Bool :=
  let pos := buildPos n ord
  let queries := buildPeoQueries adj pos ord
  checkQueriesLoop n adj queries (Array.replicate n 0) 0

open Classical in
private theorem isPEO_iff_earliest (G : SimpleGraph ℕ) {σ : List ℕ} (hnd : σ.Nodup) :
    IsPerfectEliminationOrder G σ ↔
      ∀ i (hi : i < σ.length) j (hj : j < σ.length), i < j → G.Adj σ[i] σ[j] →
        (∀ m (hm : m < σ.length), i < m → G.Adj σ[i] σ[m] → j ≤ m) →
        ∀ k (hk : k < σ.length), j < k → G.Adj σ[i] σ[k] → G.Adj σ[j] σ[k] :=
  ⟨fun h i _ j hj hij hij' _ k hk hjk =>
    h.adj i j k hj hk hij (hij.trans hjk) (Nat.ne_of_lt hjk) hij', fun h =>
    have hstep d : ∀ i (hi : i < σ.length), σ.length - i = d → ∀ j (hj : j < σ.length) k
        (hk : k < σ.length), i < j → j < k → G.Adj σ[i] σ[j] → G.Adj σ[i] σ[k] → G.Adj σ[j] σ[k] :=
      Nat.strong_induction_on d fun _ ih i hi hd j hj k hk hij hjk hij' hik' => by
        have hex : ∃ m, ∃ _ : m < σ.length, i < m ∧ G.Adj σ[i] σ[m] := ⟨j, hj, hij, hij'⟩
        obtain ⟨hp, hip, hap⟩ := Nat.find_spec hex
        have h' := h i hi _ hp hip hap fun m h1 h2 h3 => Nat.find_min' hex ⟨h1, h2, h3⟩
        exact (Nat.eq_or_lt_of_le (Nat.find_min' hex ⟨hj, hij, hij'⟩)).elim
          (fun e => e ▸ h' k hk (e.symm ▸ hjk) hik') fun lt => ih _ (hd ▸ Nat.sub_lt_sub_left hi
            hip) _ hp rfl j hj k hk lt hjk (h' j hj lt hij') (h' k hk (lt.trans hjk) hik')
    isPerfectEliminationOrder_iff_fin.mpr ⟨hnd, fun i j k hij hik hjk => (Nat.lt_or_gt_of_ne
      (Fin.val_ne_of_ne hjk)).elim (hstep _ i i.isLt rfl j j.isLt k k.isLt hij)
      (fun gt a b => (hstep _ i i.isLt rfl k k.isLt j j.isLt hik gt b a).symm)⟩⟩

private theorem buildPos_foldl_spec (n : ℕ) :
    ∀ (ord : List ℕ) (pos : Array ℕ) (base : ℕ),
      pos.size = n → ord.Nodup → (∀ v ∈ ord, v < n) →
      let res := (ord.foldl (init := (pos, base)) fun (p, i) v => (p.set! v i, i + 1)).1
      res.size = n ∧
      (∀ k (hk : k < ord.length), res.getD ord[k] 0 = base + k) ∧
      (∀ v, v ∉ ord → res.getD v 0 = pos.getD v 0)
  | [], pos, _, hsz, _, _ => ⟨hsz, fun _ hk => by simp at hk, fun _ _ => rfl⟩
  | v :: ord, pos, base, hsz, hnd, hlt => by
    obtain ⟨hv, hnd'⟩ := List.nodup_cons.mp hnd
    have hvlt : v < n := hlt v List.mem_cons_self
    have hlt' : ∀ w ∈ ord, w < n := fun w hw => hlt w (List.mem_cons_of_mem _ hw)
    obtain ⟨hsz', hget, hout⟩ :=
      buildPos_foldl_spec n ord (pos.set! v base) (base + 1) (by simpa using hsz) hnd' hlt'
    simp only [List.foldl_cons]
    refine ⟨hsz', fun k hk => ?_, fun w hw => ?_⟩
    · cases k with
      | zero =>
        rw [List.getElem_cons_zero, hout v hv, getD_set!_eq pos v v 0 base (hsz.symm ▸ hvlt)]
        simp
      | succ k =>
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hget k (Nat.lt_of_succ_lt_succ hk)
    · rw [List.mem_cons, not_or] at hw
      rw [hout w hw.2, getD_set!_eq pos v w 0 base (hsz.symm ▸ hvlt)]
      simp only [hw.1, ↓reduceIte]

private theorem earliestStep_spec (pos : Array ℕ) (i w : ℕ) (best : Option (ℕ × ℕ))
    (hb : ∀ p pp, best = some (p, pp) → pp = pos.getD p 0 ∧ i < pp) :
    (earliestStep pos i best w = none ↔ best = none ∧ ¬(i < pos.getD w 0)) ∧
    (∀ p pp, earliestStep pos i best w = some (p, pp) →
      pp = pos.getD p 0 ∧ i < pp ∧ (best = some (p, pp) ∨ p = w) ∧
      (∀ q pq, best = some (q, pq) → pp ≤ pq) ∧ (i < pos.getD w 0 → pp ≤ pos.getD w 0)) := by
  unfold earliestStep
  dsimp only
  by_cases hw : i < pos.getD w 0
  · simp only [hw, ↓reduceIte]
    cases best with
    | none =>
      refine ⟨by simp, fun p pp h => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, hw, Or.inr rfl, by simp, fun _ => le_rfl⟩
    | some b =>
      rcases b with ⟨q0, pb⟩
      obtain ⟨hq0, hpb⟩ := hb q0 pb rfl
      by_cases hlt : pos.getD w 0 < pb
      · simp only [hlt, ↓reduceIte]
        refine ⟨by simp, fun p pp h => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨rfl, hw, Or.inr rfl, fun q pq hq =>
          (Prod.mk.inj (Option.some.inj hq)).2 ▸ Nat.le_of_lt hlt, fun _ => le_rfl⟩
      · simp only [hlt, ↓reduceIte]
        refine ⟨by simp, fun p pp h => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨hq0, hpb, Or.inl rfl, fun q pq hq =>
          (Prod.mk.inj (Option.some.inj hq)).2 ▸ le_rfl, fun _ => Nat.le_of_not_lt hlt⟩
  · simp only [hw, ↓reduceIte]
    refine ⟨by simp, fun p pp h => ?_⟩
    obtain ⟨h1, h2⟩ := hb p pp h
    exact ⟨h1, h2, Or.inl h, fun q pq hq =>
      (Prod.mk.inj (Option.some.inj (hq.symm.trans h))).2 ▸ le_rfl, fun h' => False.elim h'⟩

private theorem findEarliestLater_foldl_spec (pos : Array ℕ) (i : ℕ) :
    ∀ (nbrs : List ℕ) (best : Option (ℕ × ℕ)),
      (∀ p pp, best = some (p, pp) → pp = pos.getD p 0 ∧ i < pp) →
      (nbrs.foldl (earliestStep pos i) best = none ↔
        best = none ∧ ∀ w ∈ nbrs, ¬(i < pos.getD w 0)) ∧
      ∀ p pp, nbrs.foldl (earliestStep pos i) best = some (p, pp) →
        pp = pos.getD p 0 ∧ i < pp ∧ (best = some (p, pp) ∨ p ∈ nbrs) ∧
        (∀ q pq, best = some (q, pq) → pp ≤ pq) ∧
        (∀ w ∈ nbrs, i < pos.getD w 0 → pp ≤ pos.getD w 0)
  | [], best, hb => by
    refine ⟨by simp, fun p pp h => ?_⟩
    obtain ⟨h1, h2⟩ := hb p pp h
    exact ⟨h1, h2, Or.inl h, fun q pq hq =>
      (Prod.mk.inj (Option.some.inj (hq.symm.trans h))).2 ▸ le_rfl, fun _ hw => nomatch hw⟩
  | w :: nbrs, best, hb => by
    obtain ⟨hstep_none, hstep_some⟩ := earliestStep_spec pos i w best hb
    obtain ⟨hnone, hsome⟩ := findEarliestLater_foldl_spec pos i nbrs (earliestStep pos i best w)
      fun p pp hn => ⟨(hstep_some p pp hn).1, (hstep_some p pp hn).2.1⟩
    simp only [List.foldl_cons]
    refine ⟨by simp [hnone, hstep_none, and_assoc], fun p pp hres => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsome p pp hres
    refine ⟨h1, h2, ?_, fun q pq hq => ?_, fun u hu hui => ?_⟩
    · rcases h3 with h3 | h3
      · exact (hstep_some p pp h3).2.2.1.imp_right fun (h : p = w) => h ▸ List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h3)
    · cases hn : earliestStep pos i best w with
      | none => exact absurd (hstep_none.mp hn).1 (by simp [hq])
      | some pr => exact (h4 pr.1 pr.2 hn).trans ((hstep_some pr.1 pr.2 hn).2.2.2.1 q pq hq)
    · rcases List.mem_cons.mp hu with rfl | hu'
      · cases hn : earliestStep pos i best u with
        | none => exact absurd hui (hstep_none.mp hn).2
        | some pr => exact (h4 pr.1 pr.2 hn).trans ((hstep_some pr.1 pr.2 hn).2.2.2.2 hui)
      · exact h5 u hu' hui

private theorem pushQueries_spec (pos : Array ℕ) (i p : ℕ) :
    ∀ (nbrs : List ℕ) (q : Array (List ℕ)), p < q.size →
      (pushQueries pos i p q nbrs).size = q.size ∧
      ∀ r < q.size, ∀ w,
        w ∈ (pushQueries pos i p q nbrs).getD r [] ↔
          w ∈ q.getD r [] ∨ (r = p ∧ w ∈ nbrs ∧ i < pos.getD w 0 ∧ w ≠ p)
  | [], q, _ => ⟨rfl, fun _ _ _ => by simp [pushQueries]⟩
  | u :: nbrs, q, hp => by
    let q1 := if i < pos.getD u 0 && u != p then q.modify p (u :: ·) else q
    have hrec : pushQueries pos i p q (u :: nbrs) = pushQueries pos i p q1 nbrs := rfl
    have hsz1 : q1.size = q.size := by
      dsimp only [q1]
      split_ifs <;> simp
    have hget1 : ∀ r < q.size, ∀ w, w ∈ q1.getD r [] ↔
        w ∈ q.getD r [] ∨ (r = p ∧ w = u ∧ i < pos.getD u 0 ∧ u ≠ p) := by
      intro r hr w
      dsimp only [q1]
      by_cases hc : i < pos.getD u 0 ∧ u ≠ p
      · have hcb : (decide (i < pos.getD u 0) && (u != p)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
          exact hc
        rw [hcb]
        simp only [↓reduceIte]
        rw [getD_modify_eq q p r [] _ hp]
        by_cases hrp : r = p
        · subst hrp
          simp only [↓reduceIte, List.mem_cons, hc.1, true_and, eq_true hc.2, and_true, or_comm]
        · simp only [hrp, ↓reduceIte, false_and, or_false]
      · have hcb : (decide (i < pos.getD u 0) && (u != p)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
          tauto
        rw [hcb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨Or.inl, fun h => ?_⟩
        rcases h with h | ⟨-, rfl, h1, h2⟩
        · exact h
        · exact absurd ⟨h1, h2⟩ hc
    obtain ⟨hsz, hmem⟩ := pushQueries_spec pos i p nbrs q1 (hsz1.symm ▸ hp)
    rw [hrec]
    refine ⟨hsz.trans hsz1, fun r hr w => ?_⟩
    rw [hmem r (hsz1.symm ▸ hr) w, hget1 r hr w]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | ⟨rfl, rfl, h1, h2⟩) | ⟨rfl, h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, Or.inl rfl, h1, h2⟩
      · exact Or.inr ⟨rfl, Or.inr h1, h2, h3⟩
    · rintro (h | ⟨rfl, rfl | h1, h2, h3⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨rfl, rfl, h2, h3⟩)
      · exact Or.inr ⟨rfl, h1, h2, h3⟩

private def peoQueryStep (adj : Array (List ℕ)) (pos : Array ℕ)
    (st : Array (List ℕ) × ℕ) (u : ℕ) : Array (List ℕ) × ℕ :=
  let nbrs := adj.getD u []
  let acc' := match findEarliestLater pos st.2 nbrs with
    | none => st.1
    | some (p, _) => pushQueries pos st.2 p st.1 nbrs
  (acc', st.2 + 1)

private theorem buildPeoQueries_foldl_spec (adj : Array (List ℕ)) (pos : Array ℕ)
    (hadj_lt : ∀ u w, w ∈ adj.getD u [] → w < adj.size) :
    ∀ (ord : List ℕ) (q : Array (List ℕ)) (base : ℕ), q.size = adj.size →
      let res := (ord.foldl (peoQueryStep adj pos) (q, base)).1
      res.size = adj.size ∧
      ∀ p < adj.size, ∀ w,
        w ∈ res.getD p [] ↔
          w ∈ q.getD p [] ∨
            ∃ (k : ℕ) (hk : k < ord.length),
              findEarliestLater pos (base + k) (adj.getD ord[k] []) = some (p, pos.getD p 0) ∧
              w ∈ adj.getD ord[k] [] ∧ base + k < pos.getD w 0 ∧ w ≠ p
  | [], q, _, hsz => ⟨hsz, fun _ _ _ => by simp⟩
  | u :: ord, q, base, hsz => by
    let nbrs := adj.getD u []
    let q1 := (peoQueryStep adj pos (q, base) u).1
    have hq1 : q1.size = adj.size ∧ ∀ r < adj.size, ∀ w,
        w ∈ q1.getD r [] ↔ w ∈ q.getD r [] ∨
          (findEarliestLater pos base nbrs = some (r, pos.getD r 0) ∧
            w ∈ nbrs ∧ base < pos.getD w 0 ∧ w ≠ r) := by
      dsimp only [q1, peoQueryStep, nbrs]
      cases hf : findEarliestLater pos base (adj.getD u []) with
      | none => exact ⟨hsz, fun _ _ _ => by simp⟩
      | some pr =>
        rcases pr with ⟨p, pp⟩
        obtain ⟨hpp, -, hmem, -, -⟩ :=
          (findEarliestLater_foldl_spec pos base (adj.getD u []) none (by simp)).2 p pp hf
        have hp_lt : p < q.size := hsz.symm ▸ hadj_lt u p (hmem.resolve_left (by simp))
        obtain ⟨hsz1, hpm⟩ := pushQueries_spec pos base p (adj.getD u []) q hp_lt
        refine ⟨hsz1.trans hsz, fun r hr w => ?_⟩
        rw [hpm r (hsz.symm ▸ hr) w]
        by_cases hrp : r = p
        · subst hrp
          simp only [true_and, hpp]
        · simp only [hrp, false_and, or_false, Option.some.injEq, Prod.mk.injEq, Ne.symm hrp]
    obtain ⟨hsz', hmem'⟩ := buildPeoQueries_foldl_spec adj pos hadj_lt ord q1 (base + 1) hq1.1
    have hfold : List.foldl (peoQueryStep adj pos) (peoQueryStep adj pos (q, base) u) ord =
        List.foldl (peoQueryStep adj pos) (q1, base + 1) ord := rfl
    simp only [List.foldl_cons]
    refine ⟨hsz', fun p hp w => ?_⟩
    rw [hfold, hmem' p hp w, hq1.2 p hp w]
    constructor
    · rintro ((h | h0) | ⟨k, hk, h1, h2, h3, h4⟩)
      · exact Or.inl h
      · exact Or.inr ⟨0, Nat.zero_lt_succ _,
          by simpa only [Nat.add_zero, List.getElem_cons_zero] using h0⟩
      · exact Or.inr ⟨k + 1, Nat.succ_lt_succ hk,
          by simpa only [Nat.add_assoc, Nat.add_comm 1 k, List.getElem_cons_succ] using h1, h2,
          by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using h3, h4⟩
    · rintro (h | ⟨k, hk, h1, h2, h3, h4⟩)
      · exact Or.inl (Or.inl h)
      · cases k with
        | zero =>
          exact Or.inl (Or.inr ⟨by simpa only [Nat.add_zero, List.getElem_cons_zero] using h1, h2,
            by simpa only [Nat.add_zero] using h3, h4⟩)
        | succ k =>
          exact Or.inr ⟨k, Nat.lt_of_succ_lt_succ hk,
            by simpa only [Nat.add_assoc, Nat.add_comm 1 k, List.getElem_cons_succ] using h1, h2,
            by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using h3, h4⟩

private theorem markNbrs_spec (stamp : ℕ) :
    ∀ (nbrs : List ℕ) (mark : Array ℕ),
      (markNbrs stamp mark nbrs).size = mark.size ∧
      ∀ w < mark.size,
        (markNbrs stamp mark nbrs).getD w 0 = if w ∈ nbrs then stamp else mark.getD w 0
  | [], mark => ⟨rfl, fun _ _ => by simp [markNbrs]⟩
  | u :: nbrs, mark => by
    have hrec : markNbrs stamp mark (u :: nbrs) = markNbrs stamp (mark.set! u stamp) nbrs := rfl
    obtain ⟨hsz, hget⟩ := markNbrs_spec stamp nbrs (mark.set! u stamp)
    rw [hrec]
    refine ⟨hsz.trans (by simp), fun w hw => ?_⟩
    rw [hget w (by simpa using hw)]
    by_cases hwin : w ∈ nbrs
    · simp [hwin]
    · by_cases hwu : w = u
      · subst hwu
        simp only [hwin, ↓reduceIte, List.mem_cons_self]
        rw [getD_set!_eq mark w w 0 stamp hw]
        simp only [↓reduceIte]
      · simp only [hwin, ↓reduceIte, List.mem_cons, hwu, or_self]
        by_cases hu : u < mark.size
        · rw [getD_set!_eq mark u w 0 stamp hu]
          simp only [hwu, ↓reduceIte]
        · simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hu]

private theorem checkQueriesLoop_spec (n : ℕ) (adj queries : Array (List ℕ))
    (hq_lt : ∀ q < n, ∀ w ∈ queries.getD q [], w < n) (p : ℕ) (mark : Array ℕ)
    (hp : p ≤ n) (hsz : mark.size = n) (hmk : ∀ w < n, mark.getD w 0 ≤ p) :
    checkQueriesLoop n adj queries mark p = true ↔
      ∀ q < n, p ≤ q → ∀ w ∈ queries.getD q [], w ∈ adj.getD q [] := by
  unfold checkQueriesLoop
  split_ifs with hlt
  · dsimp only
    cases hemp : (queries.getD p []).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hsz', hget'⟩ := markNbrs_spec (p + 1) (adj.getD p []) mark
      have hmk' : ∀ w < n, (markNbrs (p + 1) mark (adj.getD p [])).getD w 0 ≤ p + 1 := by
        intro w hw
        rw [hget' w (hsz.symm ▸ hw)]
        split_ifs
        · exact le_rfl
        · exact Nat.le_succ_of_le (hmk w hw)
      have hall_iff : (queries.getD p []).all
            (fun w => (markNbrs (p + 1) mark (adj.getD p [])).getD w 0 == p + 1) = true ↔
          ∀ w ∈ queries.getD p [], w ∈ adj.getD p [] := by
        rw [List.all_eq_true]
        refine forall_congr' fun w => imp_congr_right fun hw => ?_
        rw [beq_iff_eq, hget' w (hsz.symm ▸ hq_lt p hlt w hw)]
        by_cases hm : w ∈ adj.getD p []
        · simp only [hm, ↓reduceIte]
        · have hle := hmk w (hq_lt p hlt w hw)
          simp only [hm, ↓reduceIte, iff_false]
          omega
      cases hall : (queries.getD p []).all
          (fun w => (markNbrs (p + 1) mark (adj.getD p [])).getD w 0 == p + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
        intro h
        have : true = false := (hall_iff.mpr (h p hlt le_rfl)).symm.trans hall
        cases this
      · simp only [↓reduceIte]
        rw [checkQueriesLoop_spec n adj queries hq_lt (p + 1) _ (by omega) (hsz'.trans hsz) hmk']
        have hp_ok := hall_iff.mp hall
        exact ⟨fun h q hqn hpq w hw =>
            (Nat.eq_or_lt_of_le hpq).elim (fun e => e ▸ hp_ok w (e ▸ hw))
              (fun gt => h q hqn gt w hw),
          fun h q hqn hpq w hw => h q hqn (Nat.le_of_succ_le hpq) w hw⟩
    · simp only [↓reduceIte]
      rw [checkQueriesLoop_spec n adj queries hq_lt (p + 1) mark (by omega) hsz
        (fun w hw => Nat.le_succ_of_le (hmk w hw))]
      have hnil : queries.getD p [] = [] := List.isEmpty_iff.mp hemp
      exact ⟨fun h q hqn hpq w hw =>
          (Nat.eq_or_lt_of_le hpq).elim (fun e => (List.not_mem_nil (hnil ▸ e ▸ hw)).elim)
            (fun gt => h q hqn gt w hw),
        fun h q hqn hpq w hw => h q hqn (Nat.le_of_succ_le hpq) w hw⟩
  · simp only [true_iff]
    intro q hqn hpq
    omega
termination_by n - p

private theorem peoCheckFast_eq_peoCheck (G : Graph) {fg : FastGraph}
    (hfg : FastGraphSpec G fg) {ord : List ℕ} (hperm : ord.Perm (List.range fg.verts.size)) :
    peoCheckFast fg.verts.size fg.adj ord = peoCheck G (ord.map (fg.verts.getD · 0)) := by
  have hnd : ord.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hlt : ∀ v ∈ ord, v < fg.verts.size := fun v hv => List.mem_range.mp (hperm.subset hv)
  have hnd_v := hfg.nodup_map_verts hnd hlt
  let pos := buildPos fg.verts.size ord
  have hpos k (hk : k < ord.length) : pos.getD ord[k] 0 = k := by
    simpa [pos, buildPos] using (buildPos_foldl_spec fg.verts.size ord
      (Array.replicate fg.verts.size fg.verts.size) 0 (by simp) hnd hlt).2.1 k hk
  have hq_nil q (hq : q < fg.verts.size) w : w ∈ (buildPeoQueries fg.adj pos ord).getD q [] ↔
      ∃ k, ∃ _ : k < ord.length, findEarliestLater pos k (fg.adj.getD ord[k] []) =
        some (q, pos.getD q 0) ∧ w ∈ fg.adj.getD ord[k] [] ∧ k < pos.getD w 0 ∧ w ≠ q := by
    rw [show buildPeoQueries fg.adj pos ord = (ord.foldl (peoQueryStep fg.adj pos)
      (Array.replicate fg.adj.size [], 0)).1 from rfl, (buildPeoQueries_foldl_spec fg.adj pos
        hfg.adj_lt ord (Array.replicate fg.adj.size []) 0 (by simp)).2 q (hfg.adj_size.symm ▸ hq) w]
    simp [Array.getD_eq_getD_getElem?, hfg.adj_size.symm ▸ hq]
  have hadj {a b : ℕ} (ha : a < ord.length) (hb : b < ord.length) : ord[b] ∈ fg.adj.getD ord[a] [] ↔
      G.toSimpleGraph.Adj (fg.verts.getD ord[a] 0) (fg.verts.getD ord[b] 0) :=
    (hfg.mem_adj_iff ord[a] (hlt _ (List.getElem_mem ha)) ord[b]).trans
      ⟨And.right, fun h => ⟨hlt _ (List.getElem_mem hb), h⟩⟩
  have hord w (hw : w < fg.verts.size) :=
    List.getElem_of_mem (hperm.symm.subset (List.mem_range.mpr hw))
  apply Bool.eq_iff_iff.mpr
  rw [peoCheckFast, checkQueriesLoop_spec fg.verts.size fg.adj (buildPeoQueries fg.adj pos ord)
    (fun q hq w hw => hfg.adj_size ▸ hfg.adj_lt _ w ((hq_nil q hq w).mp hw).choose_spec.2.2.1)
    0 (Array.replicate fg.verts.size 0) (Nat.zero_le _) (by simp)
    (fun w hw => by simp [Array.getD_eq_getD_getElem?, hw]),
    peoCheck_eq_true_iff G hnd_v, isPEO_iff_earliest G.toSimpleGraph hnd_v]
  refine ⟨fun h i hi j hj hij hij' hmin k hk hjk hik' => ?_, fun h p hp _ w hw => ?_⟩
  · simp only [List.length_map, List.getElem_map] at hi hj hk hij' hik' ⊢
    cases hf : findEarliestLater pos i (fg.adj.getD ord[i] []) with
    | none => exact absurd hij (hpos j hj ▸ ((findEarliestLater_foldl_spec pos i _ none
        (by simp)).1.mp hf).2 ord[j] ((hadj hi hj).mpr hij'))
    | some pr =>
      rcases pr with ⟨p, pp⟩
      obtain ⟨hpp, hip, hpm, -, hple⟩ :=
        (findEarliestLater_foldl_spec pos i _ none (by simp)).2 p pp hf
      obtain ⟨jp, hjp, rfl⟩ :=
        hord p (hfg.adj_size ▸ hfg.adj_lt _ _ (hpm.resolve_left (by simp)))
      rw [hpp.trans (hpos jp hjp)] at hip hple hf
      obtain rfl : jp = j := Nat.le_antisymm
        (hpos j hj ▸ hple ord[j] ((hadj hi hj).mpr hij') (hpos j hj ▸ hij))
        (hmin jp (by simpa using hjp) hip
          (by simpa using (hadj hi hjp).mp (hpm.resolve_left (by simp))))
      exact (hadj hjp hk).mp (h ord[jp] (hlt _ (List.getElem_mem hjp)) (Nat.zero_le _) ord[k]
        ((hq_nil ord[jp] (hlt _ (List.getElem_mem hjp)) ord[k]).mpr ⟨i, hi, by rwa [hpos jp hjp],
          (hadj hi hk).mpr hik', hpos k hk ▸ hij.trans hjk,
          fun he => (Nat.ne_of_lt hjk).symm (hnd.getElem_inj_iff.mp he)⟩))
  · obtain ⟨i, hi, hf, hw_nbr, hiw, hwp⟩ := (hq_nil p hp w).mp hw
    obtain ⟨j, hj, rfl⟩ := hord p hp
    obtain ⟨k, hk, rfl⟩ := hord w (hfg.adj_size ▸ hfg.adj_lt _ w hw_nbr)
    obtain ⟨-, hij, hpm, -, hple⟩ :=
      (findEarliestLater_foldl_spec pos i _ none (by simp)).2 ord[j] (pos.getD ord[j] 0) hf
    have hjk : j < k := Nat.lt_of_le_of_ne (by
      simpa [hpos j hj, hpos k hk] using hple ord[k] hw_nbr hiw) fun he => hwp (by simp [he])
    have hres := h i (by simpa using hi) j (by simpa using hj) (hpos j hj ▸ hij)
      (by simpa only [List.getElem_map] using (hadj hi hj).mp (hpm.resolve_left (by simp)))
      (fun m hm him ham => by
        simp only [List.length_map, List.getElem_map] at hm ham
        simpa [hpos j hj, hpos m hm] using hple ord[m] ((hadj hi hm).mpr ham) (hpos m hm ▸ him))
      k (by simpa using hk) hjk (by simpa only [List.getElem_map] using (hadj hi hk).mp hw_nbr)
    exact (hadj hj hk).mpr (by simpa only [List.getElem_map] using hres)

/-! #### 4. Timestamped greedy coloring (`O(|V| + |E|)`) -/

private def markUsedColors (n stamp : ℕ) (color seen : Array ℕ) (nbrs : List ℕ) : Array ℕ :=
  nbrs.foldl (init := seen) fun s w =>
    let cw := color.getD w n
    if cw < n then s.set! cw stamp else s

private def firstUnmarked (stamp : ℕ) (seen : Array ℕ) (c : ℕ) : ℕ → ℕ
  | 0 => c
  | fuel + 1 =>
    if seen.getD c 0 == stamp then firstUnmarked stamp seen (c + 1) fuel
    else c

private def colorsFastLoop (n : ℕ) (verts : Array ℕ) (adj : Array (List ℕ)) :
    ℕ → Array ℕ → Array ℕ → List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ)
  | _, _, _, acc, [] => acc
  | step, color, seen, acc, v :: rest =>
    let stamp := step + 1
    let nbrs := adj.getD v []
    let seen' := markUsedColors n stamp color seen nbrs
    let c := firstUnmarked stamp seen' 0 (nbrs.length + 1)
    colorsFastLoop n verts adj stamp (color.set! v c) seen' ((verts.getD v 0, c) :: acc) rest

private def colorsFast (fg : FastGraph) (ordIdx : List ℕ) : List (ℕ × ℕ) :=
  let n := fg.verts.size
  colorsFastLoop n fg.verts fg.adj 0 (Array.replicate n n) (Array.replicate n 0) [] ordIdx

private theorem markUsedColors_spec (n stamp : ℕ) (color : Array ℕ) :
    ∀ (nbrs : List ℕ) (seen : Array ℕ), seen.size = n →
      (markUsedColors n stamp color seen nbrs).size = n ∧
      ∀ c < n,
        (markUsedColors n stamp color seen nbrs).getD c 0 =
          if ∃ w ∈ nbrs, color.getD w n = c then stamp else seen.getD c 0
  | [], seen, hsz => ⟨hsz, fun _ _ => by simp [markUsedColors]⟩
  | u :: nbrs, seen, hsz => by
    let seen1 := if color.getD u n < n then seen.set! (color.getD u n) stamp else seen
    have hrec : markUsedColors n stamp color seen (u :: nbrs) =
        markUsedColors n stamp color seen1 nbrs := rfl
    have hsz1 : seen1.size = n := by
      dsimp only [seen1]
      split_ifs <;> simp [hsz]
    obtain ⟨hsz', hget'⟩ := markUsedColors_spec n stamp color nbrs seen1 hsz1
    rw [hrec]
    refine ⟨hsz', fun c hc => ?_⟩
    rw [hget' c hc]
    by_cases hin : ∃ w ∈ nbrs, color.getD w n = c
    · have hin' : ∃ w ∈ u :: nbrs, color.getD w n = c := by
        obtain ⟨w, hw, hwc⟩ := hin
        exact ⟨w, List.mem_cons_of_mem _ hw, hwc⟩
      simp only [hin, hin', ↓reduceIte]
    · simp only [hin, ↓reduceIte]
      by_cases hu : color.getD u n = c
      · have hin' : ∃ w ∈ u :: nbrs, color.getD w n = c := ⟨u, List.mem_cons_self, hu⟩
        simp only [hin', ↓reduceIte, seen1, hu, hc]
        rw [getD_set!_eq seen c c 0 stamp (hsz.symm ▸ hc)]
        simp only [↓reduceIte]
      · have hno : ¬∃ w ∈ u :: nbrs, color.getD w n = c := fun ⟨w, hw, hwc⟩ =>
          (List.mem_cons.mp hw).elim (fun h => hu (h ▸ hwc)) (fun h => hin ⟨w, h, hwc⟩)
        simp only [hno, ↓reduceIte, seen1]
        split_ifs with hlt
        · rw [getD_set!_eq seen (color.getD u n) c 0 stamp (hsz.symm ▸ hlt)]
          simp only [Ne.symm hu, ↓reduceIte]
        · rfl

private theorem firstUnmarked_spec (stamp : ℕ) (seen : Array ℕ) (used : Finset ℕ) :
    ∀ (fuel c : ℕ),
      (∀ k < fuel, seen.getD (c + k) 0 = stamp ↔ c + k ∈ used) →
      (∃ k < fuel, c + k ∉ used) →
      firstUnmarked stamp seen c fuel ∉ used ∧
      ∀ m, c ≤ m → m < firstUnmarked stamp seen c fuel → m ∈ used
  | 0, _, _, ⟨_, hk, _⟩ => nomatch hk
  | fuel + 1, c, hiff, ⟨k, hk, hkn⟩ => by
    unfold firstUnmarked
    cases hc : (seen.getD c 0 == stamp)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => ?_, fun _ _ _ => by omega⟩
      have := beq_iff_eq.mpr ((hiff 0 (Nat.zero_lt_succ _)).mpr
        (by simpa only [Nat.add_zero] using h))
      rw [Nat.add_zero, hc] at this
      cases this
    · simp only [↓reduceIte]
      have hcin : c ∈ used := (hiff 0 (Nat.zero_lt_succ _)).mp (by simpa using beq_iff_eq.mp hc)
      have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 => hkn (by simpa [h0] using hcin)
      obtain ⟨hnot, hlt⟩ := firstUnmarked_spec stamp seen used fuel (c + 1)
        (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hiff (j + 1) (Nat.succ_lt_succ hj))
        ⟨k - 1, by omega, by simpa [Nat.add_assoc, show 1 + (k - 1) = k by omega] using hkn⟩
      exact ⟨hnot, fun m hcm hmf =>
        (Nat.eq_or_lt_of_le hcm).elim (· ▸ hcin) (fun gt => hlt m gt hmf)⟩

private theorem firstUnmarked_eq_unusedColor {stamp m : ℕ} {seen : Array ℕ}
    {usedList : List ℕ} (hcard : usedList.toFinset.card ≤ m)
    (hiff : ∀ k < m + 1, seen.getD k 0 = stamp ↔ k ∈ usedList.toFinset) :
    firstUnmarked stamp seen 0 (m + 1) = unusedColor usedList := by
  obtain ⟨hnot, hmin⟩ := firstUnmarked_spec stamp seen usedList.toFinset (m + 1) 0
    (fun k hk => by simpa using hiff k hk)
    ⟨firstMissing usedList.toFinset.card usedList.toFinset,
      Nat.lt_of_lt_of_le (firstMissing_lt _ _) (Nat.add_le_add_right hcard 1),
      by simpa using firstMissing_notMem (le_refl usedList.toFinset.card)⟩
  rw [unusedColor_eq]
  exact Nat.le_antisymm
    (le_of_not_gt fun h => firstMissing_notMem le_rfl (hmin _ (Nat.zero_le _) h))
    (le_of_not_gt fun h => hnot (mem_of_lt_firstMissing h))

private theorem colorsFast_used_props {G : Graph} {fg : FastGraph} (hfg : FastGraphSpec G fg)
    {pref : List ℕ} {v : ℕ} {color : Array ℕ} {acc : List (ℕ × ℕ)} (hvlt : v < fg.verts.size)
    (hlt : ∀ u ∈ pref, u < fg.verts.size)
    (hout : ∀ w < fg.verts.size, w ∉ pref → color.getD w fg.verts.size = fg.verts.size)
    (hacc : ∀ e, e ∈ acc ↔ ∃ w ∈ pref, e = (fg.verts.getD w 0, color.getD w fg.verts.size)) :
    let usedList := (acc.filter fun e => G.adjBool (fg.verts.getD v 0) e.1).map Prod.snd
    (∀ c < fg.verts.size,
      c ∈ usedList.toFinset ↔ ∃ w ∈ fg.adj.getD v [], color.getD w fg.verts.size = c) ∧
    usedList.toFinset.card ≤ (fg.adj.getD v []).length := by
  have hfwd c (hc : c ∈ ((acc.filter fun e => G.adjBool (fg.verts.getD v 0) e.1).map
      Prod.snd).toFinset) : ∃ w ∈ fg.adj.getD v [], color.getD w fg.verts.size = c := by
    obtain ⟨_, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨w, hwp, rfl⟩ := (hacc _).mp (List.mem_filter.mp he).1
    exact ⟨w, (hfg.mem_adj_iff v hvlt w).mpr ⟨hlt w hwp,
      (Graph.adjBool_eq_true_iff G _ _).mp (List.mem_filter.mp he).2⟩, rfl⟩
  exact ⟨fun c hc => ⟨hfwd c, fun ⟨w, hw, hwc⟩ => let hw' := (hfg.mem_adj_iff v hvlt w).mp hw
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨(fg.verts.getD w 0, c), List.mem_filter.mpr
      ⟨(hacc _).mpr ⟨w, by_contra fun hnp => Nat.ne_of_lt hc (hwc.symm.trans (hout w hw'.1 hnp)),
        hwc ▸ rfl⟩, (Graph.adjBool_eq_true_iff G _ _).mpr hw'.2⟩, rfl⟩)⟩,
    (Finset.card_le_card fun c hc => List.mem_toFinset.mpr (List.mem_map.mpr (hfwd c hc))).trans
      ((List.toFinset_card_le _).trans_eq (List.length_map _))⟩

private theorem colorsFastLoop_spec (G : Graph) {fg : FastGraph} (hfg : FastGraphSpec G fg) :
    ∀ (rest pref : List ℕ) (step : ℕ) (color seen : Array ℕ) (acc : List (ℕ × ℕ)),
      (pref ++ rest).Nodup → (∀ u ∈ pref ++ rest, u < fg.verts.size) →
      color.size = fg.verts.size → seen.size = fg.verts.size →
      (∀ c < fg.verts.size, seen.getD c 0 ≤ step) →
      acc = (pref.map (fg.verts.getD · 0)).foldl (colorStep G) [] →
      (∀ w < fg.verts.size, w ∉ pref → color.getD w fg.verts.size = fg.verts.size) →
      (∀ e, e ∈ acc ↔ ∃ w ∈ pref, e = (fg.verts.getD w 0, color.getD w fg.verts.size)) →
      colorsFastLoop fg.verts.size fg.verts fg.adj step color seen acc rest =
        ((pref ++ rest).map (fg.verts.getD · 0)).foldl (colorStep G) []
  | [], pref, _, _, _, acc, _, _, _, _, _, hacc, _, _ => by simpa [colorsFastLoop] using hacc
  | v :: rest, pref, step, color, seen, acc, hnd, hlt, hcsz, hssz, hsle, hacc, hout,
      hacc_mem => by
    let n := fg.verts.size
    have hvlt : v < n := hlt v (by simp)
    have hvnot : v ∉ pref := fun h => (List.nodup_append.mp hnd).2.2 v h v List.mem_cons_self rfl
    let nbrs := fg.adj.getD v []
    obtain ⟨hssz', hseen'⟩ := markUsedColors_spec n (step + 1) color nbrs seen hssz
    obtain ⟨hmem_used, hcard_le⟩ := colorsFast_used_props hfg hvlt
      (fun u hu => hlt u (List.mem_append_left _ hu)) hout hacc_mem
    have hnbrs_lt : nbrs.length < n := Nat.lt_of_le_of_lt
      ((List.toFinset_card_of_nodup ((hfg.adj_desc v hvlt).imp fun h =>
        Nat.ne_of_gt h)).symm.trans_le
        ((Finset.card_le_card (s := nbrs.toFinset) (t := (Finset.range n).erase v) fun w hw =>
          let hw' := (hfg.mem_adj_iff v hvlt w).mp (List.mem_toFinset.mp hw)
          Finset.mem_erase.mpr ⟨fun h => hw'.2.ne (h ▸ rfl), Finset.mem_range.mpr hw'.1⟩).trans_eq
          (by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hvlt), Finset.card_range])))
      (Nat.sub_lt (Nat.zero_lt_of_lt hvlt) Nat.zero_lt_one)
    let c := firstUnmarked (step + 1) (markUsedColors n (step + 1) color seen nbrs) 0
      (nbrs.length + 1)
    have hc_eq : c = unusedColor ((acc.filter fun e => G.adjBool (fg.verts.getD v 0) e.1).map
        Prod.snd) := firstUnmarked_eq_unusedColor hcard_le fun k hk => by
      rw [hseen' k (by omega), hmem_used k (by omega)]
      split_ifs with hex
      · exact ⟨fun _ => hex, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (Nat.ne_of_lt (Nat.lt_succ_of_le (hsle k (by omega)))),
          fun h => absurd h hex⟩
    have hcol w := getD_set!_eq color v w n c (hcsz.symm ▸ hvlt)
    have hcw w (hw : w ∈ pref) : (color.set! v c).getD w n = color.getD w n :=
      (hcol w).trans (ite_eq_right fun (h : w = v) => hvnot (h ▸ hw))
    simpa only [colorsFastLoop, List.append_assoc, List.cons_append, List.nil_append] using
      colorsFastLoop_spec G hfg rest (pref ++ [v]) (step + 1) (color.set! v c) _
        ((fg.verts.getD v 0, c) :: acc) (by simpa [List.append_assoc] using hnd)
        (by simpa [List.append_assoc] using hlt) (by simpa using hcsz) hssz'
        (fun k hk => by
          rw [hseen' k hk]
          split_ifs
          · exact le_rfl
          · exact Nat.le_succ_of_le (hsle k hk))
        (by rw [List.map_append, List.foldl_append, ← hacc, List.map_singleton, List.foldl_cons,
          List.foldl_nil, colorStep, hc_eq])
        (fun w hwn hnp => (hcol w).trans ((ite_eq_right fun h => hnp (by simp [h])).trans
          (hout w hwn fun h => hnp (List.mem_append_left _ h))))
        (fun e => (List.mem_cons.trans (or_congr_right (hacc_mem e))).trans
          ⟨fun h => h.elim (fun he => ⟨v, by simp, he.trans (by rw [hcol v, ite_eq_left rfl])⟩)
            (fun ⟨w, hw, he⟩ => ⟨w, List.mem_append_left _ hw, he.trans (by rw [hcw w hw])⟩),
          fun ⟨w, hw, he⟩ => (List.mem_append.mp hw).elim
            (fun hw => Or.inr ⟨w, hw, he.trans (by rw [hcw w hw])⟩)
            (fun hw => Or.inl (he.trans (by
              rw [List.mem_singleton.mp hw, hcol v, ite_eq_left rfl])))⟩)

private theorem colorsFast_eq_colorsOfOrder (G : Graph) {fg : FastGraph}
    (hfg : FastGraphSpec G fg) {ord : List ℕ} (hperm : ord.Perm (List.range fg.verts.size)) :
    colorsFast fg ord = colorsOfOrder G (ord.map (fg.verts.getD · 0)) := by
  exact colorsFastLoop_spec G hfg ord [] 0 (Array.replicate fg.verts.size fg.verts.size)
    (Array.replicate fg.verts.size 0) [] (hperm.nodup_iff.mpr List.nodup_range)
    (fun u hu => List.mem_range.mp (hperm.subset hu)) (by simp) (by simp)
    (fun c hc => by simp [Array.getD_eq_getD_getElem?, hc]) rfl
    (fun w hw _ => by simp [Array.getD_eq_getD_getElem?, hw]) (fun _ => by simp)

/-! #### 5. Public compiled entry points -/

/-- Expected `O(|V| + |E|)` array-backed partition-refinement compiler implementation of
`lexBFSGraph` (deterministic `O(|V| + |E|)` after hash-based vertex indexing). -/
def lexBFSGraphImpl (G : Graph) : List ℕ :=
  let fg := buildFastGraph G
  (lexBFSIdx fg).map (fg.verts.getD · 0)

/-- Expected `O(|V| + |E|)` array-backed compiler implementation of `chordalColorsGraph`
(deterministic `O(|V| + |E|)` after hash-based vertex indexing). -/
def chordalColorsGraphImpl (G : Graph) : List (ℕ × ℕ) :=
  let fg := buildFastGraph G
  colorsFast fg (lexBFSIdx fg)

/-- Expected `O(|V| + |E|)` array-backed compiler implementation of `isChordalDecide` using
ordered-tree partition-refinement LexBFS and earliest-later-neighbor PEO verification
(deterministic `O(|V| + |E|)` after hash-based vertex indexing). -/
def isChordalDecideImpl (G : Graph) : Bool :=
  let fg := buildFastGraph G
  peoCheckFast fg.verts.size fg.adj (lexBFSIdx fg).reverse

/-- Expected `O(|V| + |E|)` array-backed compiler implementation of `chordalKColoringDecide`
sharing one graph index and LexBFS pass across PEO checking and greedy coloring
(deterministic `O(|V| + |E|)` after hash-based vertex indexing). -/
def chordalKColoringDecideImpl (x : ChromaticNumberInstance) : Bool :=
  let fg := buildFastGraph x.graph
  let ord := lexBFSIdx fg
  peoCheckFast fg.verts.size fg.adj ord.reverse &&
    (colorsFast fg ord).all fun e => decide (e.2 < x.colors)

@[csimp] theorem lexBFSGraph_eq_lexBFSGraphImpl : lexBFSGraph = lexBFSGraphImpl := by
  funext G
  exact (lexBFSIdx_spec G (buildFastGraph_spec G)).1.symm

@[csimp] theorem chordalColorsGraph_eq_chordalColorsGraphImpl :
    chordalColorsGraph = chordalColorsGraphImpl := by
  funext G
  obtain ⟨heq, hperm⟩ := lexBFSIdx_spec G (buildFastGraph_spec G)
  rw [chordalColorsGraph, chordalColorsGraphImpl, ← heq]
  exact (colorsFast_eq_colorsOfOrder G (buildFastGraph_spec G) hperm).symm

@[csimp] theorem isChordalDecide_eq_isChordalDecideImpl :
    isChordalDecide = isChordalDecideImpl := by
  funext G
  obtain ⟨heq, hperm⟩ := lexBFSIdx_spec G (buildFastGraph_spec G)
  rw [isChordalDecide, isChordalDecideImpl, ← heq, ← List.map_reverse]
  exact (peoCheckFast_eq_peoCheck G (buildFastGraph_spec G)
    ((List.reverse_perm _).trans hperm)).symm

@[csimp] theorem chordalKColoringDecide_eq_chordalKColoringDecideImpl :
    chordalKColoringDecide = chordalKColoringDecideImpl := by
  funext ⟨G, k⟩
  obtain ⟨heq, hperm⟩ := lexBFSIdx_spec G (buildFastGraph_spec G)
  simp only [chordalKColoringDecide, chordalKColoringDecideImpl]
  rw [← heq, ← List.map_reverse,
    peoCheckFast_eq_peoCheck G (buildFastGraph_spec G) ((List.reverse_perm _).trans hperm),
    colorsFast_eq_colorsOfOrder G (buildFastGraph_spec G) hperm]

end Compiled

end Cslib.Algorithms.Lean.ChordalColoring
