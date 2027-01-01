/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Separator
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
import CslibFrontier.Algorithms.Lean.MaxFlow.VertexSeparator
import CslibFrontier.Foundations.Combinatorics.HypergraphMultiCut
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.GetD

/-!
# Balanced Treewidth Separators and Bounded-Round Minimum Vertex Separators

Provides the graph-separator and flow-augmentation subroutines underlying
`CslibFrontier.Algorithms.Lean.TreeDecomposition.Approx`:

1. **Balanced bag separators (`exists_balanced_bag_separator`,
   `exists_balanced_bipartition_separator`):** embeds `G` as a 2-uniform hypergraph on `G.Dart`
   and invokes `Cslib.HypergraphMultiCut.exists_balanced_treewidth_separator` to obtain a
   `1/3`-`2/3` balanced separator of size at most `G.treewidth + 1` and its `|W| ≤ 3 * k + 4`
   bipartition corollary ([CyganEtAl2015], Section 7.6.1; [FlumGrohe2006], Section 11.2).
2. **Flat bitmasks and bounded-round minimum vertex separator (`boundedMinSeparator`):** runs
   `bound + 1` rounds of residual BFS (`bfsReach`) and unit-flow path augmentation (`tracePath`,
   `augmentMat`) on the flat `(2n + 2)`-vertex indexing of
   `Cslib.Algorithms.Lean.MaxFlow.vertexSplitNetwork`, certifying `boundedMinSeparator_sound` and
   `boundedMinSeparator_complete` via `MaxFlow.Network.Flow.value_le_cutCapacity` and
   `separatorOfCut_isSeparator`.

## Main definitions and results

* `Cslib.Algorithms.Lean.TreeDecomposition.adjAt`, `graphAdjBits`, `AdjEncodes`, `finsetOfBits`,
  `indicesOfBits`, `BoundedSepResult`, `SepLoopState`, `bfsReach`, `tracePath`, `augmentMat`,
  `boundedMinSeparator`.
* `Cslib.Algorithms.Lean.TreeDecomposition.exists_balanced_bag_separator`,
  `exists_balanced_bipartition_separator`, `BfsInv`, `bfsReach_spec`, `tracePath_spec`,
  `augmentMat_getD`, `boundedMinSeparator_sound`, `boundedMinSeparator_complete`.

## References

* [N. Robertson and P. D. Seymour, *Graph Minors. II*][RobertsonSeymour1986];
  [J. Flum and M. Grohe, *Parameterized Complexity Theory*, Section 11.2][FlumGrohe2006]
  (*Computing Tree Decompositions*; full Chapter 11 is publisher-paywalled, with TOC and preview
  inspected only, so internal theorem numbers are omitted);
  [M. Cygan et al., *Parameterized Algorithms*, Section 7.6.1][CyganEtAl2015]
  (*Balanced separators and separations*; full Chapter 7 is publisher-paywalled, with TOC and
  preview inspected only, so internal theorem and lemma numbers are omitted);
  [L. R. Ford, Jr. and D. R. Fulkerson, *Flows in Networks*][FordFulkerson1962].
* Direct in-repo imports with collaborator authorship:
  Christian Reitwiessner (`CslibFrontier.Foundations.Data.List.Lookup`,
  `CslibFrontier.Foundations.Data.List.RowMajor`) and Erik Demaine
  (`CslibFrontier.Foundations.Data.List.RowMajor`), alongside Samuel Schlesinger across these and
  all remaining direct imports.
-/

public section

namespace Cslib.Algorithms.Lean.TreeDecomposition

open SimpleGraph Cslib.ForMathlib.SimpleGraph Cslib.Algorithms.Lean.MaxFlow

/-! ### Section 1: Balanced bag separators and `(3k + 4)` bipartition lemma -/

section BalancedSeparator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Weighted `1/3`-`2/3` balanced bag separator for simple graphs:** every finite simple graph
`G` and vertex weight `w : V → ℕ` admits a separator `S` of cardinality at most `G.treewidth + 1`
splitting `V \ S` into disjoint sets `A` and `B`, each of weight at most `2 / 3` of the total
weight. -/
theorem exists_balanced_bag_separator (G : SimpleGraph V) (w : V → ℕ) :
    ∃ (S A B : Finset V),
      S.card ≤ G.treewidth + 1 ∧
      Disjoint A S ∧ Disjoint B S ∧ Disjoint A B ∧
      A ∪ B = Finset.univ \ S ∧
      3 * (∑ v ∈ A, w v) ≤ 2 * (∑ v : V, w v) ∧
      3 * (∑ v ∈ B, w v) ≤ 2 * (∑ v : V, w v) ∧
      IsSeparator G (A : Set V) (B : Set V) (S : Set V) := by
  let H : Cslib.HypergraphMultiCut.Hypergraph V G.Dart := ⟨fun d => {d.fst, d.snd}⟩
  have hprimal : H.primalGraph = G := by
    ext u v
    constructor
    · rintro ⟨hne, d, hu, hv⟩
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · exact d.adj
      · exact d.adj.symm
      · exact absurd rfl hne
    · intro huv
      exact ⟨huv.ne, ⟨(u, v), huv⟩, by simp [H], by simp [H]⟩
  obtain ⟨S, A, B, hScard, hAS, hBS, hAB, hunion, hAw, hBw, hedge⟩ :=
    Cslib.HypergraphMultiCut.exists_balanced_treewidth_separator H w
  have htw : H.treewidth = G.treewidth := by
    rw [Cslib.HypergraphMultiCut.Hypergraph.treewidth, hprimal]
  refine ⟨S, A, B, htw ▸ hScard, hAS, hBS, hAB, hunion, hAw, hBw, ?_⟩
  refine isSeparator_of_forall_adj (fun v => decide (v ∈ A)) (fun u v huv huS hvS => ?_)
    (fun a ha _ => by simpa using ha)
    (fun b hb _ => by simpa using Finset.disjoint_right.mp hAB hb)
  rcases hedge ⟨(u, v), huv⟩ with hA | hB
  · have huA : u ∈ A := (Finset.mem_union.mp (hA (by simp [H]))).resolve_right huS
    have hvA : v ∈ A := (Finset.mem_union.mp (hA (by simp [H]))).resolve_right hvS
    simp [huA, hvA]
  · have huA : u ∉ A :=
      Finset.disjoint_right.mp hAB ((Finset.mem_union.mp (hB (by simp [H]))).resolve_right huS)
    have hvA : v ∉ A :=
      Finset.disjoint_right.mp hAB ((Finset.mem_union.mp (hB (by simp [H]))).resolve_right hvS)
    simp [huA, hvA]

/-- **Balanced bipartition separator for `|W| ≤ 3 * k + 4`:** if `G.treewidth ≤ k` and `W` has
cardinality at most `3 * k + 4`, then `W` admits a bipartition `(W₁, W₂)` with `|W₁| ≤ 2 * k + 2`
and `|W₂| ≤ 2 * k + 2`, together with a vertex separator `S` of cardinality at most `k + 1`
separating `W₁` from `W₂` in `G`. -/
theorem exists_balanced_bipartition_separator {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (htw : G.treewidth ≤ k)
    {W : Finset V} (hW : W.card ≤ 3 * k + 4) :
    ∃ (S W₁ W₂ : Finset V),
      S.card ≤ k + 1 ∧
      Disjoint W₁ W₂ ∧ W₁ ∪ W₂ = W ∧
      W₁.card ≤ 2 * k + 2 ∧ W₂.card ≤ 2 * k + 2 ∧
      IsSeparator G (W₁ : Set V) (W₂ : Set V) (S : Set V) := by
  have := Fintype.ofFinite V
  obtain ⟨S, A, B, hScard, hAS, hBS, hAB, hunion, hAw, hBw, hsep⟩ :=
    exists_balanced_bag_separator G (fun v => if v ∈ W then 1 else 0)
  have hsumW (T : Finset V) : (∑ v ∈ T, if v ∈ W then 1 else 0) = (T ∩ W).card := by
    rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
    congr 1
  rw [hsumW, hsumW, Finset.univ_inter] at hAw hBw
  have hmemAB (x : V) (hxS : x ∉ S) : x ∈ A ∨ x ∈ B :=
    Finset.mem_union.mp (hunion.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩)
  have hpart : (A ∩ W) ∪ (B ∩ W) ∪ (S ∩ W) = W := by
    ext v
    have := fun h => hmemAB v h
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  have hdisjAB : Disjoint (A ∩ W) (B ∩ W) :=
    hAB.mono Finset.inter_subset_left Finset.inter_subset_left
  have hdisjAS : Disjoint (A ∩ W) (S ∩ W) :=
    hAS.mono Finset.inter_subset_left Finset.inter_subset_left
  have hdisjBS : Disjoint (B ∩ W) (S ∩ W) :=
    hBS.mono Finset.inter_subset_left Finset.inter_subset_left
  have hcardSum : (A ∩ W).card + (B ∩ W).card + (S ∩ W).card = W.card := by
    rw [← Finset.card_union_of_disjoint hdisjAB,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjAS, hdisjBS⟩),
      hpart]
  obtain ⟨T, hTS, hTcard⟩ :
      ∃ T ⊆ S ∩ W, T.card = min (S ∩ W).card (2 * k + 2 - (A ∩ W).card) :=
    Finset.exists_subset_card_eq (Nat.min_le_left _ _)
  let W₁ := (A ∩ W) ∪ T
  let W₂ := (B ∩ W) ∪ ((S ∩ W) \ T)
  refine ⟨S, W₁, W₂, by omega,
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hdisjAB, hdisjAS.mono_right Finset.sdiff_subset⟩,
       Finset.disjoint_union_right.mpr ⟨hdisjBS.symm.mono_left hTS, Finset.disjoint_sdiff⟩⟩,
    by
      rw [← hpart]
      ext v
      have : v ∈ T → v ∈ S ∩ W := fun h => hTS h
      simp only [W₁, W₂, Finset.mem_union, Finset.mem_sdiff]
      tauto,
    by rw [Finset.card_union_of_disjoint (hdisjAS.mono_right hTS), hTcard]
       omega,
    by rw [Finset.card_union_of_disjoint (hdisjBS.mono_right Finset.sdiff_subset),
         Finset.card_sdiff_of_subset hTS, hTcard]
       omega,
    isSeparator_of_forall_adj (fun v => decide (v ∈ A)) (fun u v huv huS hvS => by
      have hno (x y : V) (hxy : G.Adj x y) (hxA : x ∈ A) (hyB : y ∈ B)
          (hxS : x ∉ S) (hyS : y ∉ S) : False := by
        obtain ⟨z, hz, hzS⟩ := hsep.exists_mem_support hxA hyB (.cons hxy .nil)
        grind [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
      rcases hmemAB u huS with hu | hu <;> rcases hmemAB v hvS with hv | hv
      · simp [hu, hv]
      · exact (hno u v huv hu hv huS hvS).elim
      · exact (hno v u huv.symm hv hu hvS huS).elim
      · simp [Finset.disjoint_right.mp hAB hu, Finset.disjoint_right.mp hAB hv])
      (fun u hu huS => decide_eq_true <| (Finset.mem_union.mp hu).elim
        (fun h => (Finset.mem_inter.mp h).1) fun h => absurd (Finset.mem_inter.mp (hTS h)).1 huS)
      (fun v hv hvS => decide_eq_false <| Finset.disjoint_right.mp hAB <|
        (Finset.mem_union.mp hv).elim (fun h => (Finset.mem_inter.mp h).1)
          fun h => absurd (Finset.mem_inter.mp (Finset.sdiff_subset h)).1 hvS)⟩

end BalancedSeparator

/-! ### Section 2: Bitmask helpers and flat adjacency representation -/

/-- Read entry `(u, v)` from a flat `n * n` row-major Boolean adjacency list. -/
@[expose] def adjAt (n : ℕ) (adj : List Bool) (u v : ℕ) : Bool :=
  adj.getD (u * n + v) false

/-- Flat `n * n` row-major Boolean adjacency list of a `SimpleGraph (Fin n)`. -/
@[expose] def graphAdjBits {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List Bool :=
  (List.range n).flatMap fun u =>
    (List.range n).map fun v =>
      if hu : u < n then
        if hv : v < n then decide (G.Adj ⟨u, hu⟩ ⟨v, hv⟩) else false
      else false

/-- `adj` accurately encodes the adjacency relation of `G : SimpleGraph (Fin n)`. -/
@[expose] def AdjEncodes {n : ℕ} (G : SimpleGraph (Fin n)) (adj : List Bool) : Prop :=
  ∀ u v : Fin n, adjAt n adj u.val v.val = true ↔ G.Adj u v

@[simp, scoped grind =]
theorem length_graphAdjBits {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (graphAdjBits G).length = n * n := by
  simp [graphAdjBits, List.length_flatMap, List.sum_replicate]

theorem adjEncodes_graphAdjBits {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    AdjEncodes G (graphAdjBits G) := by
  intro u v
  have hpos := List.getElem?_flatMap_mul_add (List.range n)
    (fun i => (List.range n).map fun j =>
      if hi : i < n then if hj : j < n then decide (G.Adj ⟨i, hi⟩ ⟨j, hj⟩) else false else false)
    n (fun _ _ => by simp) (i := u.val) (j := v.val) (by simp) v.isLt
  simp only [adjAt, graphAdjBits, List.getD_eq_getElem?_getD, hpos, List.getElem_range,
    List.getElem?_map, List.getElem?_range v.isLt, Option.map_some, u.isLt, v.isLt, ↓reduceDIte,
    Option.getD_some, decide_eq_true_eq]

/-- View a `List Bool` as a `Finset (Fin n)` of indices where the bit is `true`. -/
@[expose] def finsetOfBits (n : ℕ) (bs : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => bs.getD v.val false = true

@[simp, scoped grind =]
theorem mem_finsetOfBits {n : ℕ} {bs : List Bool} {v : Fin n} :
    v ∈ finsetOfBits n bs ↔ bs.getD v.val false = true := by
  simp [finsetOfBits]

/-- Indices `< n` where `bs` is `true`, in increasing order. -/
@[expose] def indicesOfBits (n : ℕ) (bs : List Bool) : List ℕ :=
  (List.range n).filter fun v => bs.getD v false

@[simp, scoped grind =]
theorem mem_indicesOfBits {n : ℕ} {bs : List Bool} {v : ℕ} :
    v ∈ indicesOfBits n bs ↔ v < n ∧ bs.getD v false = true := by
  simp [indicesOfBits]

theorem nodup_indicesOfBits (n : ℕ) (bs : List Bool) : (indicesOfBits n bs).Nodup :=
  (List.nodup_range (n := n)).filter _

theorem length_indicesOfBits_eq_card (n : ℕ) (bs : List Bool) :
    (indicesOfBits n bs).length = (finsetOfBits n bs).card := by
  rw [← List.toFinset_card_of_nodup (nodup_indicesOfBits n bs)]
  exact Finset.card_bij (fun x hx => ⟨x, (mem_indicesOfBits.mp (List.mem_toFinset.mp hx)).1⟩)
    (fun x hx => mem_finsetOfBits.mpr (mem_indicesOfBits.mp (List.mem_toFinset.mp hx)).2)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun v hv => ⟨v.val,
      List.mem_toFinset.mpr (mem_indicesOfBits.mpr ⟨v.isLt, mem_finsetOfBits.mp hv⟩), rfl⟩)

theorem count_true_eq_card_finsetOfBits {n : ℕ} {bs : List Bool} (hlen : bs.length ≤ n) :
    bs.count true = (finsetOfBits n bs).card := by
  rw [← length_indicesOfBits_eq_card, indicesOfBits]
  have hsplit : List.range n = List.range bs.length ++
      (List.range (n - bs.length)).map (bs.length + ·) := by
    conv_lhs => rw [← Nat.add_sub_of_le hlen, List.range_add]
  have hfilt : ((List.range (n - bs.length)).map (bs.length + ·)).filter
      (fun v => bs.getD v false) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    simp [List.getD_eq_getElem?_getD]
  rw [hsplit, List.filter_append, hfilt, List.append_nil]
  have hmap : bs = (List.range bs.length).map (fun i => bs.getD i false) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  conv_lhs => rw [hmap]
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rfl

/-! ### Section 3: Bounded-round unit-capacity residual-BFS minimum separator -/

/-- Output of `boundedMinSeparator`: bitmasks of the separator and side labelling on `0..n-1`. -/
structure BoundedSepResult where
  /-- Length-`n` bitmask of separator vertices (all outside `Z`, cardinality `≤ bound`). -/
  sep : List Bool
  /-- Length-`n` bitmask of side labelling (`true` on `A \ (Z ∪ sep)`, `false` on `B`). -/
  side : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- State of the bounded augmenting-path loop in `boundedMinSeparator`. -/
structure SepLoopState where
  /-- Flat `(2n + 2) × (2n + 2)` flow matrix (`flow[u * m + v] = f(u, v)`). -/
  flow : List ℕ
  /-- Certified minimum separator and side labelling once no augmenting path remains. -/
  found : Option BoundedSepResult
  deriving DecidableEq, Repr, Inhabited

/-- Flat capacity function on `0, ..., 2n + 1` matching `vertexSplitNetwork.reindex equivFin`:
`0 = src`, `1 = snk`, `v + 2 = inV v`, `v + n + 2 = outV v`. -/
@[expose] def splitCap (n : ℕ) (adj Z A B : List Bool) (x y : ℕ) : ℕ :=
  if x == 0 && 2 ≤ y && y < n + 2 then
    if A.getD (y - 2) false then n + 1 else 0
  else if n + 2 ≤ x && x < n + n + 2 && y == 1 then
    if B.getD (x - n - 2) false then n + 1 else 0
  else if 2 ≤ x && x < n + 2 && y == x + n then
    if !(Z.getD (x - 2) false) then 1 else 0
  else if n + 2 ≤ x && x < n + n + 2 && 2 ≤ y && y < n + 2 then
    if adjAt n adj (x - n - 2) (y - 2) then n + 1 else 0
  else 0

/-- Residual arc positivity test on the flat flow matrix `flow` of size `(2n + 2) × (2n + 2)`. -/
@[expose] def splitResPos (n : ℕ) (adj Z A B : List Bool) (flow : List ℕ) (x y : ℕ) : Bool :=
  let m := n + n + 2
  let cap := splitCap n adj Z A B x y
  let fxy := flow.getD (x * m + y) 0
  let fyx := flow.getD (y * m + x) 0
  decide (0 < (cap - fxy) + fyx)

/-- Initial BFS parent array on `m` nodes (`0` is the source with parent `0`). -/
@[expose] def bfsInit (m : ℕ) : List (Option ℕ) :=
  (List.replicate m none).set 0 (some 0)

/-- One relaxation round of parent-pointer BFS on `0, ..., m - 1`. -/
@[expose] def bfsRound (m : ℕ) (resPos : ℕ → ℕ → Bool) (par : List (Option ℕ)) :
    List (Option ℕ) :=
  (List.range m).map fun v =>
    match par.getD v none with
    | some p => some p
    | none => (List.range m).find? fun u => (par.getD u none).isSome && resPos u v

/-- Full `m`-round BFS reachability and parent-pointer table from source `0`. -/
@[expose] def bfsReach (m : ℕ) (resPos : ℕ → ℕ → Bool) : List (Option ℕ) :=
  (List.range m).foldl (fun par _ => bfsRound m resPos par) (bfsInit m)

/-- One backward step reconstructing a path from sink `1` to source `0` via parent pointers. -/
@[expose] def traceStep (par : List (Option ℕ)) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  if st.1 == 0 then st
  else match par.getD st.1 none with
    | none => st
    | some prev => (prev, prev :: st.2)

/-- Reconstruct a simple residual `0`-to-`1` path from a BFS parent array `par`. -/
@[expose] def tracePath (m : ℕ) (par : List (Option ℕ)) : List ℕ :=
  ((List.range m).foldl (fun st _ => traceStep par st) (1, [1])).2

/-- Push 1 unit of flow along a single directed arc `(a, b)` in a flat `m × m` flow matrix. -/
@[expose] def augmentMatStep (m : ℕ) (flow : List ℕ) (e : ℕ × ℕ) : List ℕ :=
  let fba := flow.getD (e.2 * m + e.1) 0
  if 0 < fba then
    flow.set (e.2 * m + e.1) (fba - 1)
  else
    let fab := flow.getD (e.1 * m + e.2) 0
    flow.set (e.1 * m + e.2) (fab + 1)

/-- Push 1 unit of flow along every consecutive arc of `p`. -/
@[expose] def augmentMat (m : ℕ) (flow : List ℕ) (p : List ℕ) : List ℕ :=
  p.consecutivePairs.foldl (augmentMatStep m) flow

/-- Extract `(sep, side)` bitmasks from a certifying BFS parent array `par` where sink `1` is
unreachable. -/
@[expose] def extractSepResult (n : ℕ) (Z : List Bool) (par : List (Option ℕ)) :
    BoundedSepResult where
  sep := (List.range n).map fun v =>
    !(Z.getD v false) && (par.getD (v + 2) none).isSome && !((par.getD (v + n + 2) none).isSome)
  side := (List.range n).map fun v => (par.getD (v + n + 2) none).isSome

/-- One round of the bounded augmenting-path loop: find an augmenting path or certify a min-cut. -/
@[expose] def sepLoopStep (n : ℕ) (adj Z A B : List Bool) (st : SepLoopState) : SepLoopState :=
  match st.found with
  | some _ => st
  | none =>
    let m := n + n + 2
    let par := bfsReach m (splitResPos n adj Z A B st.flow)
    if (par.getD 1 none).isNone then
      { st with found := some (extractSepResult n Z par) }
    else
      let p := tracePath m par
      { st with flow := augmentMat m st.flow p }

/-- Initial state of `boundedMinSeparator`: zero flow on `(2n + 2) × (2n + 2)`, no cut yet. -/
@[expose] def sepLoopInit (n : ℕ) : SepLoopState :=
  let m := n + n + 2
  { flow := List.replicate (m * m) 0, found := none }

/-- Bounded-round minimum vertex separator finder: returns `some res` (with `|sep| ≤ bound`
avoiding `Z` and separating `A` from `B` outside `Z`, plus side labelling) if and only if a
separator of size at most `bound` exists. -/
@[expose] def boundedMinSeparator (n : ℕ) (adj Z A B : List Bool) (bound : ℕ) :
    Option BoundedSepResult :=
  ((List.range (bound + 1)).foldl (fun st _ => sepLoopStep n adj Z A B st) (sepLoopInit n)).found

@[simp, scoped grind =]
theorem length_extractSepResult_sep (n : ℕ) (Z : List Bool) (par : List (Option ℕ)) :
    (extractSepResult n Z par).sep.length = n := by
  simp [extractSepResult]

@[simp, scoped grind =]
theorem length_extractSepResult_side (n : ℕ) (Z : List Bool) (par : List (Option ℕ)) :
    (extractSepResult n Z par).side.length = n := by
  simp [extractSepResult]

@[simp, scoped grind =]
theorem length_bfsRound (m : ℕ) (resPos : ℕ → ℕ → Bool) (par : List (Option ℕ)) :
    (bfsRound m resPos par).length = m := by
  simp [bfsRound]

@[simp, scoped grind =]
theorem length_augmentMatStep (m : ℕ) (flow : List ℕ) (e : ℕ × ℕ) :
    (augmentMatStep m flow e).length = flow.length := by
  simp only [augmentMatStep]
  split_ifs <;> simp

@[simp, scoped grind =]
theorem length_augmentMat (m : ℕ) (flow : List ℕ) (p : List ℕ) :
    (augmentMat m flow p).length = flow.length := by
  unfold augmentMat
  generalize p.consecutivePairs = es
  induction es generalizing flow with
  | nil => rfl
  | cons e es ih => simp [ih]

theorem length_tracePath_le (m : ℕ) (par : List (Option ℕ)) :
    (tracePath m par).length ≤ m + 1 := by
  unfold tracePath
  suffices ∀ t, ((List.range t).foldl (fun st _ => traceStep par st) (1, [1])).2.length ≤ t + 1 from
    this m
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range t).foldl (fun st _ => traceStep par st) (1, [1])
    unfold traceStep
    split_ifs
    · exact ih.trans (Nat.le_succ _)
    · cases par.getD st.1 none <;> simp [Nat.succ_le_succ ih, ih.trans (Nat.le_succ _)]

theorem mem_augmentMat_le {m M : ℕ} {flow : List ℕ} (hM : ∀ x ∈ flow, x ≤ M) (p : List ℕ) :
    ∀ x ∈ augmentMat m flow p, x ≤ M + p.consecutivePairs.length := by
  unfold augmentMat
  generalize p.consecutivePairs = es
  induction es generalizing flow M with
  | nil => simpa using hM
  | cons e es ih =>
    intro x hx
    have hstep : ∀ y ∈ augmentMatStep m flow e, y ≤ M + 1 := by
      intro y hy
      unfold augmentMatStep at hy
      dsimp only at hy
      split_ifs at hy with hpos <;>
        rcases List.mem_or_eq_of_mem_set hy with hy | rfl
      · exact (hM y hy).trans (Nat.le_succ _)
      · have := List.getD_le_of_forall_le hM (e.2 * m + e.1)
        omega
      · exact (hM y hy).trans (Nat.le_succ _)
      · have := List.getD_le_of_forall_le hM (e.1 * m + e.2)
        omega
    have := ih hstep x hx
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using this

@[simp, scoped grind =]
theorem length_sepLoopStep_flow (n : ℕ) (adj Z A B : List Bool) (st : SepLoopState) :
    (sepLoopStep n adj Z A B st).flow.length = st.flow.length := by
  unfold sepLoopStep
  cases st.found with
  | some _ => rfl
  | none =>
    dsimp only
    split_ifs
    · rfl
    · exact length_augmentMat _ _ _

theorem mem_sepLoopStep_flow_le {n M : ℕ} {adj Z A B : List Bool} {st : SepLoopState}
    (hM : ∀ x ∈ st.flow, x ≤ M) :
    ∀ x ∈ (sepLoopStep n adj Z A B st).flow, x ≤ M + (n + n + 3) := by
  intro x hx
  unfold sepLoopStep at hx
  cases hfd : st.found with
  | some _ =>
    rw [hfd] at hx
    exact (hM x hx).trans (Nat.le_add_right _ _)
  | none =>
    rw [hfd] at hx
    dsimp only at hx
    split_ifs at hx
    · exact (hM x hx).trans (Nat.le_add_right _ _)
    · have h1 := mem_augmentMat_le hM _ x hx
      have h2 := List.length_consecutivePairs (tracePath (n + n + 2)
        (bfsReach (n + n + 2) (splitResPos n adj Z A B st.flow)))
      have h3 := length_tracePath_le (n + n + 2)
        (bfsReach (n + n + 2) (splitResPos n adj Z A B st.flow))
      omega

theorem length_sepLoopStep_found {n : ℕ} {adj Z A B : List Bool} {st : SepLoopState}
    (hfound : ∀ res, st.found = some res → res.sep.length = n ∧ res.side.length = n) :
    ∀ res, (sepLoopStep n adj Z A B st).found = some res →
      res.sep.length = n ∧ res.side.length = n := by
  intro res hres
  unfold sepLoopStep at hres
  cases hfd : st.found with
  | some r =>
    rw [hfd] at hres
    exact hfound res hres
  | none =>
    rw [hfd] at hres
    dsimp only at hres
    split_ifs at hres
    obtain rfl := Option.some.inj hres
    exact ⟨length_extractSepResult_sep n Z _, length_extractSepResult_side n Z _⟩

/-! #### Specifications of `bfsReach`, `tracePath`, and `augmentMat` -/

/-- Discovery-rank invariant maintained across `d` rounds of `bfsRound`. -/
structure BfsInv (m : ℕ) (resPos : ℕ → ℕ → Bool) (d : ℕ) (par : List (Option ℕ)) : Prop where
  /-- Length equals `m`. -/
  len : par.length = m
  /-- Source `0` has parent `some 0`. -/
  src : par.getD 0 none = some 0
  /-- Witness rank function bounding discovery depth and certifying parent edges. -/
  exists_rk : ∃ rk : ℕ → ℕ,
    rk 0 = 0 ∧
    (∀ v < m, ∀ p, par.getD v none = some p →
      p < m ∧ rk v ≤ d ∧
        (v ≠ 0 → (par.getD p none).isSome = true ∧ rk p < rk v ∧ resPos p v = true))

private theorem bfsRound_preserve {m : ℕ} (hm : 0 < m) {resPos : ℕ → ℕ → Bool} {d : ℕ}
    {par : List (Option ℕ)} (h : BfsInv m resPos d par) :
    BfsInv m resPos (d + 1) (bfsRound m resPos par) ∧
      (∀ v < m, ∀ p, par.getD v none = some p →
        (bfsRound m resPos par).getD v none = some p) ∧
      (∀ u < m, (par.getD u none).isSome = true → ∀ v < m, resPos u v = true →
        ((bfsRound m resPos par).getD v none).isSome = true) := by
  obtain ⟨rk, hrk0, hrk⟩ := h.exists_rk
  let rk' : ℕ → ℕ := fun v => if (par.getD v none).isSome then rk v else d + 1
  have hmono : ∀ v < m, ∀ p, par.getD v none = some p →
      (bfsRound m resPos par).getD v none = some p := fun v hv p hp => by
    rw [bfsRound, List.getD_map_range _ none hv, hp]
  have hstep : ∀ u < m, (par.getD u none).isSome = true → ∀ v < m, resPos u v = true →
      ((bfsRound m resPos par).getD v none).isSome = true := fun u hu huS v hv huv => by
    rw [bfsRound, List.getD_map_range _ none hv]
    cases par.getD v none
    · exact List.find?_isSome.mpr ⟨u, List.mem_range.mpr hu, by simp only [huS, huv, Bool.and_self]⟩
    · rfl
  refine ⟨⟨length_bfsRound m resPos par, hmono 0 hm 0 h.src, rk',
    by simp only [rk', h.src, Option.isSome_some, ↓reduceIte, hrk0],
    fun v hv p hp => ?_⟩, hmono, hstep⟩
  rw [bfsRound, List.getD_map_range _ none hv] at hp
  cases hpv : par.getD v none with
  | some q =>
    obtain rfl := Option.some.inj (hpv ▸ hp)
    obtain ⟨hqm, hrkv, hne⟩ := hrk v hv q hpv
    refine ⟨hqm, by
        simp only [rk', hpv, Option.isSome_some, ↓reduceIte]
        omega, fun hv0 => ?_⟩
    obtain ⟨hqS, hlt, hres⟩ := hne hv0
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hqS
    exact ⟨by simp only [hmono q hqm r hr, Option.isSome_some],
      by simpa only [rk', hpv, hqS, Option.isSome_some, ↓reduceIte] using hlt, hres⟩
  | none =>
    rw [hpv] at hp
    dsimp only at hp
    have hp_mem := List.mem_range.mp (List.mem_of_find?_eq_some hp)
    have hp_pred := List.find?_some hp
    simp only [Bool.and_eq_true] at hp_pred
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hp_pred.1
    obtain ⟨_, hrkp, _⟩ := hrk p hp_mem r hr
    refine ⟨hp_mem, by simp only [rk', hpv, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      le_refl], fun _ => ⟨by simp only [hmono p hp_mem r hr, Option.isSome_some], ?_, hp_pred.2⟩⟩
    simp only [rk', hpv, hp_pred.1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem bfsRound_eq_self_of_card_eq {m : ℕ} {resPos : ℕ → ℕ → Bool}
    {par : List (Option ℕ)} (hlen : par.length = m)
    (hmono : ∀ v < m, ∀ p, par.getD v none = some p →
      (bfsRound m resPos par).getD v none = some p)
    (hcard : (Finset.univ.filter fun v : Fin m => (par.getD v.val none).isSome = true).card =
      (Finset.univ.filter fun v : Fin m =>
        ((bfsRound m resPos par).getD v.val none).isSome = true).card) :
    bfsRound m resPos par = par := by
  have heq := Finset.eq_of_subset_of_card_le (fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hv
    simp only [hmono v.val v.isLt p hp, Option.isSome_some]) hcard.ge
  apply List.ext_getElem (by simp [hlen])
  intro v hv₁ hv₂
  simp only [← List.getD_eq_getElem _ none hv₁, ← List.getD_eq_getElem _ none hv₂]
  cases hpv : par.getD v none with
  | some p => exact hmono v (hlen ▸ hv₂) p hpv
  | none =>
    have hnot : (⟨v, hlen ▸ hv₂⟩ : Fin m) ∉ Finset.univ.filter fun w : Fin m =>
        ((bfsRound m resPos par).getD w.val none).isSome = true := by
      rw [← heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpv, Option.isSome_none,
        Bool.false_eq_true, not_false_eq_true]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists,
      not_exists] at hnot
    exact Option.eq_none_iff_forall_ne_some.mpr fun p hp => hnot p hp

/-- **Specification of `bfsReach`:** after `m` rounds of label propagation, the parent array
satisfies `BfsInv` at some depth `d < m` and is closed under positive-residual arcs. -/
theorem bfsReach_spec {m : ℕ} (hm : 0 < m) (resPos : ℕ → ℕ → Bool) :
    ∃ d < m, BfsInv m resPos d (bfsReach m resPos) ∧
      ∀ u < m, ((bfsReach m resPos).getD u none).isSome = true →
        ∀ v < m, resPos u v = true → ((bfsReach m resPos).getD v none).isSome = true := by
  let iter (t : ℕ) : List (Option ℕ) := (bfsRound m resPos)^[t] (bfsInit m)
  have hfold (t : ℕ) :
      (List.range t).foldl (fun par _ => bfsRound m resPos par) (bfsInit m) = iter t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      exact (Function.iterate_succ_apply' _ t _).symm
  have hinit : BfsInv m resPos 0 (bfsInit m) := by
    have h0 : (bfsInit m).getD 0 none = some 0 := by
      rw [bfsInit, List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp [hm])]
      rfl
    refine ⟨by simp [bfsInit], h0, fun _ => 0, rfl, fun v hv p hp => ?_⟩
    by_cases hv0 : v = 0
    · subst hv0
      exact ⟨(Option.some.inj (h0 ▸ hp)) ▸ hm, le_rfl, fun h => absurd rfl h⟩
    · rw [bfsInit, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hv0),
        List.getElem?_replicate, ite_eq_left hv] at hp
      simp at hp
  have hinv (t : ℕ) : BfsInv m resPos t (iter t) := by
    induction t with
    | zero => exact hinit
    | succ t ih =>
      rw [show iter (t + 1) = bfsRound m resPos (iter t) from Function.iterate_succ_apply' _ t _]
      exact (bfsRound_preserve hm ih).1
  let sz (t : ℕ) : ℕ :=
    (Finset.univ.filter fun v : Fin m => ((iter t).getD v.val none).isSome = true).card
  have hex : ∃ d < m, sz d = sz (d + 1) := by
    by_contra! hlt
    have hgrow : ∀ t ≤ m, 1 + t ≤ sz t := fun t ht => by
      induction t with
      | zero =>
        exact Finset.one_le_card.mpr ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [iter, Function.iterate_zero, id_eq, hinit.src, Option.isSome_some]⟩⟩
      | succ t ih =>
        have hmono : sz t ≤ sz (t + 1) := Finset.card_le_card fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hv
          rw [show iter (t + 1) = bfsRound m resPos (iter t) from
            Function.iterate_succ_apply' _ t _]
          simp only [(bfsRound_preserve hm (hinv t)).2.1 v.val v.isLt p hp, Option.isSome_some]
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.le_of_succ_le ht))
          (Nat.lt_of_le_of_ne hmono (hlt t (Nat.lt_of_succ_le ht))))
    have := (hgrow m le_rfl).trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
    omega
  obtain ⟨d, hdm, hszEq⟩ := hex
  have hfix : bfsRound m resPos (iter d) = iter d :=
    bfsRound_eq_self_of_card_eq (hinv d).len (bfsRound_preserve hm (hinv d)).2.1 hszEq
  have hreach_eq : bfsReach m resPos = iter d := by
    rw [bfsReach, hfold m]
    dsimp only [iter]
    rw [congrArg (fun k => (bfsRound m resPos)^[k] (bfsInit m)) (Nat.sub_add_cancel hdm.le).symm,
      Function.iterate_add_apply, Function.iterate_fixed hfix]
  refine ⟨d, hdm, hreach_eq ▸ hinv d, fun u hu huS v hv huv => ?_⟩
  rw [hreach_eq, ← hfix]
  exact (bfsRound_preserve hm (hinv d)).2.2 u hu (hreach_eq ▸ huS) v hv huv

/-- **Specification of `tracePath`:** whenever `par` satisfies `BfsInv` and sink `1` is reached,
`tracePath m par` is a simple `0`-to-`1` path of positive-residual arcs. -/
theorem tracePath_spec {m d : ℕ} {resPos : ℕ → ℕ → Bool} {par : List (Option ℕ)}
    (hinv : BfsInv m resPos d par) (h1 : (par.getD 1 none).isSome = true) :
    let p := tracePath m par
    p.Nodup ∧ p.head? = some 0 ∧ p.getLast? = some 1 ∧
      (∀ x ∈ p, x < m) ∧ ∀ e ∈ p.consecutivePairs, resPos e.1 e.2 = true := by
  have hm1 : 1 < m := by
    by_contra hle
    have hnone : par[1]? = none := List.getElem?_eq_none (hinv.len.symm ▸ Nat.not_lt.mp hle)
    simp [List.getD_eq_getElem?_getD, hnone] at h1
  obtain ⟨rk, _, hrk⟩ := hinv.exists_rk
  let Inv (t : ℕ) (st : ℕ × List ℕ) : Prop :=
    st.1 < m ∧ (par.getD st.1 none).isSome = true ∧
    st.2.head? = some st.1 ∧ st.2.getLast? = some 1 ∧
    (∀ x ∈ st.2, x < m) ∧ (∀ x ∈ st.2, rk st.1 ≤ rk x) ∧
    (st.2.Pairwise fun a b => rk a < rk b) ∧
    (∀ e ∈ st.2.consecutivePairs, resPos e.1 e.2 = true) ∧
    (st.1 = 0 ∨ st.2.length = t + 1)
  have hfold : ∀ t, Inv t ((List.range t).foldl (fun st _ => traceStep par st) (1, [1])) := by
    intro t
    induction t with
    | zero =>
      simp only [Inv, List.range_zero, List.foldl_nil]
      exact ⟨hm1, h1, rfl, rfl, fun _ hx => List.mem_singleton.mp hx ▸ hm1,
        fun _ hx => List.mem_singleton.mp hx ▸ le_rfl, List.pairwise_singleton _ _,
        by simp, Or.inr rfl⟩
    | succ t ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases hst : (List.range t).foldl (fun st _ => traceStep par st) (1, [1]) with ⟨cur, acc⟩
      rw [hst] at ih
      obtain ⟨hcur, hcurS, hhd, hlast, hlt, hrkle, hpw, harcs, hprog⟩ := ih
      dsimp only at hcur hcurS hhd hlast hlt hrkle hpw harcs hprog
      unfold traceStep
      dsimp only
      by_cases h0 : cur = 0
      · subst h0
        simpa only [beq_self_eq_true, ↓reduceIte] using
          ⟨hcur, hcurS, hhd, hlast, hlt, hrkle, hpw, harcs, Or.inl rfl⟩
      · simp only [beq_iff_eq, h0, ↓reduceIte]
        obtain ⟨prev, hprev⟩ := Option.isSome_iff_exists.mp hcurS
        rw [hprev]
        dsimp only
        obtain ⟨hpm, _, hne⟩ := hrk cur hcur prev hprev
        obtain ⟨hprevS, hrklt, hres⟩ := hne h0
        rcases acc with _ | ⟨x, xs⟩
        · simp at hhd
        · obtain rfl := Option.some.inj hhd
          refine ⟨hpm, hprevS, rfl, by simpa using hlast,
            fun y hy => (List.mem_cons.mp hy).elim (· ▸ hpm) (hlt y),
            fun y hy => (List.mem_cons.mp hy).elim (· ▸ le_rfl) fun hy' =>
              (Nat.le_of_lt hrklt).trans (hrkle y hy'),
            List.pairwise_cons.mpr ⟨fun y hy => Nat.lt_of_lt_of_le hrklt (hrkle y hy), hpw⟩,
            fun e he => (List.mem_cons.mp he).elim (· ▸ hres) (harcs e),
            Or.inr (congrArg Nat.succ (hprog.resolve_left h0))⟩
  obtain ⟨_, _, hhd, hlast, hlt, _, hpw, harcs, hprog⟩ := hfold m
  have hpnd : ((List.range m).foldl (fun st _ => traceStep par st) (1, [1])).2.Nodup :=
    List.nodup_iff_pairwise_ne.mpr (hpw.imp fun {a b} (hab : rk a < rk b) (h : a = b) =>
      Nat.lt_irrefl _ (h ▸ hab))
  have hcur0 : ((List.range m).foldl (fun st _ => traceStep par st) (1, [1])).1 = 0 :=
    hprog.resolve_right fun hlen =>
      Nat.not_succ_le_self m <| hlen.ge.trans
        ((List.toFinset_card_of_nodup hpnd).symm.trans_le
          ((Finset.card_le_card fun x hx => Finset.mem_range.mpr
            (hlt x (List.mem_toFinset.mp hx))).trans_eq (Finset.card_range m)))
  exact ⟨hpnd, hcur0 ▸ hhd, hlast, hlt, harcs⟩

private theorem set_getD_flat {m : ℕ} {l : List ℕ} (hl : m * m ≤ l.length)
    {x y x' y' val : ℕ} (hx : x < m) (hy : y < m) (hx' : x' < m) (hy' : y' < m) :
    (l.set (x * m + y) val).getD (x' * m + y') 0 =
      if x = x' ∧ y = y' then val else l.getD (x' * m + y') 0 := by
  by_cases hxy : x = x' ∧ y = y'
  · obtain ⟨rfl, rfl⟩ := hxy
    rw [ite_eq_left ⟨rfl, rfl⟩,
      Cslib.ForMathlib.List.getD_set_self ((List.mul_add_lt_sq hx hy).trans_le hl)]
  · have hne : x * m + y ≠ x' * m + y' := fun heq => hxy <| by
      have h := (List.fin_mul_add_inj (x₁ := (⟨x, hx⟩ : Fin m)) (x₂ := (⟨x', hx'⟩ : Fin m))
        (y₁ := (⟨y, hy⟩ : Fin m)) (y₂ := (⟨y', hy'⟩ : Fin m))).mp heq
      exact ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩
    rw [ite_eq_right hxy, Cslib.ForMathlib.List.getD_set_ne hne]

/-- **Specification of `augmentMat`:** entry `(u, v)` of the updated flow matrix equals the
exact unit-augmentation formula along a simple anti-symmetric arc list `es`. -/
theorem augmentMat_getD {m : ℕ} {es : List (ℕ × ℕ)} (hnd : es.Nodup)
    (hnoswap : ∀ a b, (a, b) ∈ es → (b, a) ∉ es)
    (hlt : ∀ e ∈ es, e.1 < m ∧ e.2 < m) (flow : List ℕ) (hflen : m * m ≤ flow.length)
    {u v : ℕ} (hu : u < m) (hv : v < m) :
    (es.foldl (augmentMatStep m) flow).getD (u * m + v) 0 =
      if (u, v) ∈ es then flow.getD (u * m + v) 0 + (1 - min 1 (flow.getD (v * m + u) 0))
      else if (v, u) ∈ es then flow.getD (u * m + v) 0 - min 1 (flow.getD (u * m + v) 0)
      else flow.getD (u * m + v) 0 := by
  induction es generalizing flow with
  | nil => simp
  | cons e es' ih =>
    rcases e with ⟨a, b⟩
    obtain ⟨hab_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hba_not : (b, a) ∉ es' := fun h =>
      hnoswap a b List.mem_cons_self (List.mem_cons_of_mem _ h)
    have hne_ab : a ≠ b := fun h => hnoswap a b List.mem_cons_self (h ▸ List.mem_cons_self)
    obtain ⟨ha, hb⟩ := hlt (a, b) List.mem_cons_self
    rw [List.foldl_cons, ih hnd'
      (fun x y h₁ h₂ => hnoswap x y (List.mem_cons_of_mem _ h₁) (List.mem_cons_of_mem _ h₂))
      (fun _ h => hlt _ (List.mem_cons_of_mem _ h)) _
      ((length_augmentMatStep m flow (a, b)).symm ▸ hflen)]
    simp only [augmentMatStep]
    rcases eq_or_ne (a, b) (u, v) with heq | hne1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hmem1 : (a, b) ∈ (a, b) :: es' := List.mem_cons_self
      simp only [hmem1, hab_not, hba_not, ↓reduceIte]
      by_cases hpos : 0 < flow.getD (b * m + a) 0
      · simp only [hpos, ↓reduceIte, set_getD_flat hflen hb ha ha hb, hne_ab.symm, false_and]
        omega
      · simp only [hpos, ↓reduceIte, set_getD_flat hflen ha hb ha hb, and_self]
        omega
    · rcases eq_or_ne (b, a) (u, v) with heq | hne2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hmem1 : (b, a) ∉ (a, b) :: es' := by simp [hne_ab.symm, hba_not]
        have hmem2 : (a, b) ∈ (a, b) :: es' := List.mem_cons_self
        simp only [hmem1, hmem2, hab_not, hba_not, ↓reduceIte]
        by_cases hpos : 0 < flow.getD (b * m + a) 0
        · simp only [hpos, ↓reduceIte, set_getD_flat hflen hb ha hb ha, and_self]
          omega
        · simp only [hpos, ↓reduceIte, set_getD_flat hflen ha hb hb ha, hne_ab, false_and]
          omega
      · have hne1' : ¬ (a = u ∧ b = v) := fun h => hne1 (Prod.ext h.1 h.2)
        have hne2' : ¬ (b = u ∧ a = v) := fun h => hne2 (Prod.ext h.1 h.2)
        have hne3' : ¬ (a = v ∧ b = u) := fun h => hne2 (Prod.ext h.2 h.1)
        have hne4' : ¬ (b = v ∧ a = u) := fun h => hne1 (Prod.ext h.2 h.1)
        have hmem1 : ((u, v) ∈ (a, b) :: es') ↔ (u, v) ∈ es' := by simp [hne1.symm]
        have hmem2 : ((v, u) ∈ (a, b) :: es') ↔ (v, u) ∈ es' := by
          simp [show (v, u) ≠ (a, b) from fun h =>
            hne2 (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm)]
        simp only [hmem1, hmem2]
        by_cases hpos : 0 < flow.getD (b * m + a) 0 <;>
          simp only [hpos, ↓reduceIte, set_getD_flat hflen hb ha hu hv,
            set_getD_flat hflen ha hb hu hv, set_getD_flat hflen hb ha hv hu,
            set_getD_flat hflen ha hb hv hu, hne1', hne2', hne3', hne4']

/-! #### Correctness of `boundedMinSeparator` -/

section BoundedSepCorrectness

/-- View a `List Bool` as a length-`n` `Vector Bool n` (private bridge to `VertexSeparator`). -/
private def vecOfBits (n : ℕ) (bs : List Bool) : Vector Bool n :=
  Vector.ofFn fun v : Fin n => bs.getD v.val false

private theorem vget_vecOfBits (n : ℕ) (bs : List Bool) (v : Fin n) :
    vget (vecOfBits n bs) v = bs.getD v.val false := by
  simp [vecOfBits, vget]

private theorem splitCap_eq_reindex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {adj Z A B : List Bool} (hadj : AdjEncodes G adj) (x y : Fin (n + n + 2)) :
    splitCap n adj Z A B x.val y.val =
      ((vertexSplitNetwork G (vecOfBits n Z) (vecOfBits n A) (vecOfBits n B)).reindex
        (SplitNode.equivFin n)).cap x y := by
  obtain ⟨a, rfl⟩ := (SplitNode.equivFin n).surjective x
  obtain ⟨b, rfl⟩ := (SplitNode.equivFin n).surjective y
  simp only [Network.reindex, vertexSplitNetwork, Equiv.symm_apply_apply]
  cases a <;> cases b <;> dsimp only [SplitNode.equivFin, Equiv.coe_fn_mk, SplitNode.toFin]
  all_goals simp only [splitCap, vertexSplitCap, vget_vecOfBits, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  case inV.outV u v =>
    have hiff : v.val + n + 2 = u.val + 2 + n ↔ u = v :=
      ⟨fun h => Fin.ext (by omega), fun h => by rw [h, Nat.add_right_comm]⟩
    grind [Fin.isLt]
  case outV.inV u v =>
    have hadj' := hadj u v
    grind [Fin.isLt]
  all_goals grind [Fin.isLt]

/-- Invariant of `SepLoopState` after `t` rounds of `sepLoopStep`. -/
private def SepLoopInv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : List Bool) (t : ℕ) (st : SepLoopState) : Prop :=
  let N := vertexSplitNetwork G (vecOfBits n Z) (vecOfBits n A) (vecOfBits n B)
  let NFin := N.reindex (SplitNode.equivFin n)
  let m := n + n + 2
  st.flow.length = m * m ∧
  match st.found with
  | none =>
    ∃ f : NFin.Flow, f.value = (t : ℤ) ∧
      ∀ x y : Fin m, st.flow.getD (x.val * m + y.val) 0 = f x y
  | some res =>
    ∃ S : Finset (SplitNode n), N.IsMinCut S ∧ N.cutCapacity S < t ∧
      res.sep.length = n ∧ res.side.length = n ∧
      (∀ v : Fin n, res.sep.getD v.val false = true ↔ v ∈ (separatorOfCut (vecOfBits n Z) S).sep) ∧
      (∀ v : Fin n, res.side.getD v.val false = vget (separatorOfCut (vecOfBits n Z) S).side v)

private theorem sepLoopInv_step_cut {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj Z A B : List Bool} {t : ℕ} {flow : List ℕ}
    (hflen : flow.length = (n + n + 2) * (n + n + 2))
    {f : ((vertexSplitNetwork G (vecOfBits n Z) (vecOfBits n A) (vecOfBits n B)).reindex
      (SplitNode.equivFin n)).Flow}
    (hval : f.value = (t : ℤ))
    (hres_iff : ∀ x y : Fin (n + n + 2),
      splitResPos n adj Z A B flow x.val y.val = true ↔ 0 < f.resCap x y)
    {d : ℕ} {par : List (Option ℕ)}
    (hbfsInv : BfsInv (n + n + 2) (splitResPos n adj Z A B flow) d par)
    (hbfsClosed : ∀ u < n + n + 2, (par.getD u none).isSome = true →
      ∀ v < n + n + 2, splitResPos n adj Z A B flow u v = true →
        (par.getD v none).isSome = true)
    (hnone : (par.getD 1 none).isNone = true) :
    SepLoopInv G Z A B (t + 1) { flow := flow, found := some (extractSepResult n Z par) } := by
  let N := vertexSplitNetwork G (vecOfBits n Z) (vecOfBits n A) (vecOfBits n B)
  let SFin : Finset (Fin (n + n + 2)) :=
    Finset.univ.filter fun v => (par.getD v.val none).isSome = true
  have hSFin_cut : (N.reindex (SplitNode.equivFin n)).IsCut SFin :=
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (par.getD 0 none).isSome = true by
      simp only [hbfsInv.src, Option.isSome_some]⟩, fun h => Bool.false_ne_true <| by
        simpa only [Option.isNone_iff_eq_none.mp hnone, Option.isSome_none] using
          show (par.getD 1 none).isSome = true from (Finset.mem_filter.mp h).2⟩
  have hvalEq : f.value = ((N.reindex (SplitNode.equivFin n)).cutCapacity SFin : ℤ) :=
    f.value_eq_cutCapacity_of_resCap_eq_zero hSFin_cut fun u hu v hv =>
      Classical.byContradiction fun hpos => (Finset.mem_sdiff.mp hv).2 <|
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbfsClosed u.val u.isLt
          (Finset.mem_filter.mp hu).2 v.val v.isLt ((hres_iff u v).mpr (Nat.pos_of_ne_zero hpos))⟩
  let S := Network.cutOfReindex (SplitNode.equivFin n) SFin
  have hS (u : SplitNode n) : u ∈ S ↔ (par.getD u.toFin.val none).isSome = true := by
    simp [S, Network.cutOfReindex, SFin, SplitNode.equivFin]
  refine ⟨hflen, S, Network.isMinCut_cutOfReindex (SplitNode.equivFin n)
      (f.isMinCut_of_value_eq_cutCapacity hSFin_cut hvalEq),
    (Int.ofNat.inj <| (congrArg Int.ofNat
      (Network.cutCapacity_cutOfReindex (SplitNode.equivFin n) N SFin)).trans
        (hvalEq.symm.trans hval)) ▸ Nat.lt_succ_self t,
    length_extractSepResult_sep n Z par, length_extractSepResult_side n Z par,
    fun v => by
      simp only [extractSepResult, List.getD_map_range _ false v.isLt, separatorOfCut,
        vget_vecOfBits, hS, SplitNode.toFin, List.mem_filter, List.mem_finRange]
      grind,
    fun v => by
      simp only [extractSepResult, List.getD_map_range _ false v.isLt, separatorOfCut, vget,
        Vector.getElem_ofFn, hS, SplitNode.toFin]
      cases (par.getD (v.val + n + 2) none).isSome <;> rfl⟩

private theorem sepLoopInv_step_aug {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj Z A B : List Bool} {t : ℕ} {flow : List ℕ}
    (hflen : flow.length = (n + n + 2) * (n + n + 2))
    {f : ((vertexSplitNetwork G (vecOfBits n Z) (vecOfBits n A) (vecOfBits n B)).reindex
      (SplitNode.equivFin n)).Flow}
    (hval : f.value = (t : ℤ))
    (hfmat : ∀ x y : Fin (n + n + 2), flow.getD (x.val * (n + n + 2) + y.val) 0 = f x y)
    (hres_iff : ∀ x y : Fin (n + n + 2),
      splitResPos n adj Z A B flow x.val y.val = true ↔ 0 < f.resCap x y)
    {d : ℕ} {par : List (Option ℕ)}
    (hbfsInv : BfsInv (n + n + 2) (splitResPos n adj Z A B flow) d par)
    (h1some : (par.getD 1 none).isSome = true) :
    SepLoopInv G Z A B (t + 1)
      { flow := augmentMat (n + n + 2) flow (tracePath (n + n + 2) par), found := none } := by
  obtain ⟨hpnd, hphd, hplast, hplt, hparcs⟩ := tracePath_spec hbfsInv h1some
  let pFin : List (Fin (n + n + 2)) := (tracePath (n + n + 2) par).pmap (fun x hx => ⟨x, hx⟩) hplt
  have hmap : pFin.map Fin.val = tracePath (n + n + 2) par := by simp [pFin, List.map_pmap]
  have hpFin_nd : pFin.Nodup := List.Nodup.of_map Fin.val (hmap ▸ hpnd)
  have hpFin_hd : pFin.head? = some ⟨0, by omega⟩ :=
    Option.map_injective Fin.val_injective
      ((List.head?_map.symm.trans (congrArg List.head? hmap)).trans hphd)
  have hpFin_last : pFin.getLast? = some ⟨1, by omega⟩ :=
    Option.map_injective Fin.val_injective
      ((List.getLast?_map.symm.trans (congrArg List.getLast? hmap)).trans hplast)
  have hcp_iff (x y : Fin (n + n + 2)) :
      (x.val, y.val) ∈ (tracePath (n + n + 2) par).consecutivePairs ↔
        (x, y) ∈ pFin.consecutivePairs := by
    simp only [← hmap, List.consecutivePairs_map, List.mem_map, Prod.mk.injEq, Fin.val_inj,
      Prod.exists, exists_eq_right_right, exists_eq_right]
  have hpFin_arcs : ∀ e ∈ pFin.consecutivePairs, 1 ≤ f.resCap e.1 e.2 := fun e he =>
    (hres_iff e.1 e.2).mp (hparcs (e.1.val, e.2.val) ((hcp_iff e.1 e.2).mpr he))
  refine ⟨(length_augmentMat _ flow _).trans hflen,
    f.augment pFin hpFin_nd hpFin_hd hpFin_last 1 hpFin_arcs,
    (f.value_augment ((SplitNode.equivFin n).injective.ne (by simp [vertexSplitNetwork]))
      hpFin_nd hpFin_hd hpFin_last 1 hpFin_arcs).trans (hval ▸ rfl), fun x y => ?_⟩
  rw [augmentMat, augmentMat_getD hpnd.consecutivePairs
    (fun _ _ => List.not_swap_mem_consecutivePairs hpnd)
    (fun e he => ⟨hplt e.1 (List.fst_mem_of_mem_consecutivePairs he),
      hplt e.2 (List.snd_mem_of_mem_consecutivePairs he)⟩) flow hflen.ge x.isLt y.isLt]
  simp only [Network.Flow.augment, Network.Flow.augmentFun, hfmat x y, hfmat y x,
    hcp_iff x y, hcp_iff y x]

private theorem sepLoopInv_fold {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj Z A B : List Bool} (hadj : AdjEncodes G adj) (r : ℕ) :
    SepLoopInv G Z A B r
      ((List.range r).foldl (fun st _ => sepLoopStep n adj Z A B st) (sepLoopInit n)) := by
  induction r with
  | zero =>
    refine ⟨by simp [sepLoopInit], Network.Flow.zero _, Network.Flow.value_zero, fun _ _ => by
      simp [sepLoopInit, List.getD_eq_getElem?_getD]⟩
  | succ r ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range r).foldl (fun st _ => sepLoopStep n adj Z A B st) (sepLoopInit n)
    obtain ⟨hflen, hbody⟩ := ih
    unfold sepLoopStep
    cases hfd : st.found with
    | some _ =>
      obtain ⟨S, hmin, hcap, h1, h2, h3, h4⟩ := hfd ▸ hbody
      exact ⟨hflen, by simpa [hfd] using ⟨S, hmin, Nat.le_of_lt hcap, h1, h2, h3, h4⟩⟩
    | none =>
      obtain ⟨f, hval, hfmat⟩ := hfd ▸ hbody
      have hres (x y : Fin (n + n + 2)) :
          splitResPos n adj Z A B st.flow x.val y.val = true ↔ 0 < f.resCap x y := by
        simp only [splitResPos, decide_eq_true_eq, Network.Flow.resCap,
          splitCap_eq_reindex G hadj x y, hfmat x y, hfmat y x]
      obtain ⟨d, _, hbfsInv, hbfsClosed⟩ :=
        bfsReach_spec (m := n + n + 2) (by omega) (splitResPos n adj Z A B st.flow)
      dsimp only
      split_ifs with hnone
      · exact sepLoopInv_step_cut hflen hval hres hbfsInv hbfsClosed hnone
      · exact sepLoopInv_step_aug hflen hval hfmat hres hbfsInv
          (Option.isNone_eq_false_iff.mp (Bool.eq_false_iff.mpr hnone))

/-- **Soundness of `boundedMinSeparator`:** whenever `boundedMinSeparator n adj Z A B bound`
returns `some res`, `res.sep` has cardinality at most `bound`, avoids `Z`, separates `A` from `B`
outside `Z`, and `res.side` is a valid side labelling certificate. -/
theorem boundedMinSeparator_sound {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj Z A B : List Bool} (hadj : AdjEncodes G adj) {bound : ℕ} {res : BoundedSepResult}
    (hres : boundedMinSeparator n adj Z A B bound = some res) :
    res.sep.length = n ∧ res.side.length = n ∧
    (finsetOfBits n res.sep).card ≤ bound ∧
    (∀ v : Fin n, res.sep.getD v.val false = true → Z.getD v.val false = false) ∧
    (∀ u v : Fin n, G.Adj u v →
      Z.getD u.val false = false → Z.getD v.val false = false →
      res.sep.getD u.val false = false → res.sep.getD v.val false = false →
      res.side.getD u.val false = res.side.getD v.val false) ∧
    (∀ v : Fin n, A.getD v.val false = true → Z.getD v.val false = false →
      res.sep.getD v.val false = false → res.side.getD v.val false = true) ∧
    (∀ v : Fin n, B.getD v.val false = true → res.side.getD v.val false = false) ∧
    IsSeparator G {v : Fin n | A.getD v.val false = true} {v : Fin n | B.getD v.val false = true}
      ({v : Fin n | Z.getD v.val false = true} ∪
        {v : Fin n | res.sep.getD v.val false = true}) := by
  classical
  obtain ⟨_, hbody⟩ := sepLoopInv_fold hadj (bound + 1)
  unfold boundedMinSeparator at hres
  rw [hres] at hbody
  obtain ⟨S, hmin, hcap, hseplen, hsidelen, hsep_iff, hside_eq⟩ := hbody
  have hnotSep (v : Fin n) (hvS : res.sep.getD v.val false = false) :
      v ∉ (separatorOfCut (vecOfBits n Z) S).sep := fun h =>
    Bool.false_ne_true (hvS ▸ (hsep_iff v).mpr h)
  have hcard : (finsetOfBits n res.sep).card ≤ bound := by
    have hEq : finsetOfBits n res.sep = (separatorOfCut (vecOfBits n Z) S).sep.toFinset := by
      ext v
      simp only [mem_finsetOfBits, List.mem_toFinset, hsep_iff v]
    rw [hEq, List.toFinset_card_of_nodup (separatorOfCut_nodup_sep _ S),
      separatorOfCut_length_sep_eq_cutCapacity hmin]
    omega
  refine ⟨hseplen, hsidelen, hcard,
    fun v hv => by
      simpa only [vget_vecOfBits] using
        separatorOfCut_vget_eq_false_of_mem_sep ((hsep_iff v).mp hv),
    fun u v huv huZ hvZ huS hvS => by
      rw [hside_eq u, hside_eq v]
      exact separatorOfCut_side_eq_of_adj hmin huv (by simpa only [vget_vecOfBits] using huZ)
        (by simpa only [vget_vecOfBits] using hvZ) (hnotSep u huS) (hnotSep v hvS),
    fun v hvA hvZ hvS => by
      rw [hside_eq v]
      exact separatorOfCut_side_eq_true hmin (by simpa only [vget_vecOfBits] using hvA)
        (by simpa only [vget_vecOfBits] using hvZ) (hnotSep v hvS),
    fun v hvB => by
      rw [hside_eq v]
      exact separatorOfCut_side_eq_false hmin (by simpa only [vget_vecOfBits] using hvB),
    ?_⟩
  have hset : ({v : Fin n | Z.getD v.val false = true} ∪
      {v : Fin n | v ∈ (separatorOfCut (vecOfBits n Z) S).sep}) =
      ({v : Fin n | Z.getD v.val false = true} ∪
      {v : Fin n | res.sep.getD v.val false = true}) := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, hsep_iff v]
  have hsep := separatorOfCut_isSeparator hmin
  simp only [vget_vecOfBits] at hsep
  rwa [← hset]

/-- **Completeness of `boundedMinSeparator`:** if there exists a set `Y : Finset (Fin n)` of
cardinality at most `bound` such that `Z ∪ Y` separates `A` from `B` in `G`, then
`boundedMinSeparator n adj Z A B bound` succeeds (`isSome = true`). -/
theorem boundedMinSeparator_complete {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj Z A B : List Bool} (hadj : AdjEncodes G adj) {bound : ℕ} {Y : Finset (Fin n)}
    (hYcard : Y.card ≤ bound)
    (hYsep : IsSeparator G {v : Fin n | A.getD v.val false = true}
      {v : Fin n | B.getD v.val false = true}
      ({v : Fin n | Z.getD v.val false = true} ∪ (Y : Set (Fin n)))) :
    (boundedMinSeparator n adj Z A B bound).isSome = true := by
  classical
  unfold boundedMinSeparator
  cases hres : ((List.range (bound + 1)).foldl (fun st _ => sepLoopStep n adj Z A B st)
      (sepLoopInit n)).found with
  | some _ => rfl
  | none =>
    obtain ⟨_, hbody⟩ := sepLoopInv_fold hadj (bound + 1)
    rw [hres] at hbody
    obtain ⟨f, hval, -⟩ := hbody
    let N := vertexSplitNetwork G (vecOfBits n Z) (vecOfBits n A) (vecOfBits n B)
    have hst : N.s ≠ N.t := by simp [N, vertexSplitNetwork]
    obtain ⟨_, Smin, -, hmin, -⟩ := N.exists_maxFlow_eq_minCut hst
    have hle1 : f.value ≤ (N.cutCapacity Smin : ℤ) := by
      have hpull : (f.ofReindex (SplitNode.equivFin n)).value ≤ (N.cutCapacity Smin : ℤ) :=
        (f.ofReindex (SplitNode.equivFin n)).value_le_cutCapacity hmin.1
      simpa using hpull
    have hle2 : N.cutCapacity Smin ≤ Y.card := by
      rw [← separatorOfCut_length_sep_eq_cutCapacity hmin]
      exact separatorOfCut_length_sep_le hmin (by simpa [vget_vecOfBits] using hYsep)
    omega

end BoundedSepCorrectness

end Cslib.Algorithms.Lean.TreeDecomposition
