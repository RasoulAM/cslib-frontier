/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Complexity.Classes.Space.GeneralizedGeography
import CslibFrontier.Computability.Complexity.Problems.CliqueCover
import CslibFrontier.Computability.Complexity.Problems.FeedbackArcSetGap
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.AnyEndpoints
import CslibFrontier.Computability.Complexity.Problems.SetCover.IncidenceDual
import CslibFrontier.Computability.Complexity.Problems.XORSAT.Assignment
import CslibFrontier.Computability.PCP.Approximation.GapLin
import CslibFrontier.Computability.PCP.Approximation.IndependentSet

/-!
# Tests: inapproximability of graph problems, and Generalized Geography

Minimization gap problems on a concrete objective; the values of small graphs; yes- and
no-instances of the gap problems of MAX-E3SAT, maximum independent set, maximum clique, minimum
vertex cover, hitting set, set cover, and feedback vertex and arc sets at the constants of the
hardness theorems. Small instances of Generalized Geography won and lost by the first player,
including undeclared targets and revisits. The fixtures also cover members and non-members of
`TQBFCNF`, including a formula with a free variable, and their images under the reduction to
Generalized Geography.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GapGraphsGeography

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Minimization gap problems -/

/-- The gap problem of the identity objective on natural numbers, between `1` and `3`. -/
private noncomputable def gapNat : PromiseProblem ℕ :=
  PromiseProblem.gapMin (fun n => (n : ℝ)) (fun _ => 1) (fun _ => 3)

/-- Yes-, no-, and out-of-promise instances of `gapNat` and threshold-equality boundary. -/
example :
    (0 : ℕ) ∈ gapNat.yes ∧
    (5 : ℕ) ∈ gapNat.no ∧
    (2 : ℕ) ∉ gapNat.yes ∧
    (2 : ℕ) ∉ gapNat.no ∧
    (0 : ℕ) ∉ (PromiseProblem.gapMin (fun _ => (7 : ℝ)) (fun n : ℕ => (n : ℝ))
      (fun n : ℕ => 2 * (n : ℝ))).no := by
  norm_num [gapNat]

/-! ### Values of graphs -/

/-- Independence number, vertex cover number, and complement clique number on small graphs. -/
example :
    1 ≤ Graph.indepNum ⟨[0], []⟩ ∧
    Graph.indepNum ⟨[], []⟩ = 0 ∧
    Graph.vertexCoverNum ⟨[], []⟩ = 0 ∧
    (Graph.compl ⟨[0], []⟩).cliqueNum = Graph.indepNum ⟨[0], []⟩ := by
  have h := Graph.indepNum_le_card ⟨[], []⟩
  simp only [List.toFinset_nil, Finset.card_empty, Nat.le_zero] at h
  exact ⟨Graph.le_indepNum_iff.2 ⟨{⟨0, by simp⟩}, by simp, rfl⟩,
    h, by rw [Graph.vertexCoverNum_eq_card_sub_indepNum, h]; rfl,
    Graph.cliqueNum_compl ⟨[0], []⟩⟩

/-! ### Yes- and no-instances at the constants of the hardness theorems -/

private noncomputable abbrev s₀ : ℝ := 1 - 1 / (3 * 2 ^ 77)

/-- A satisfiable formula with three literals in its clause. -/
private def satFormula : CNF ℕ := [[(0, true), (0, true), (0, true)]]

private theorem satFormula_mem_yes : satFormula ∈ (GapExactThreeSAT s₀).yes := by
  rw [yes_GapExactThreeSAT]
  refine ⟨fun c hc => by simp [satFormula] at hc; simp [hc], fun _ => true, ?_⟩
  simp [satFormula]

private theorem contradiction_mem_no :
    GapExactThreeSAT.contradiction ∈ (GapExactThreeSAT s₀).no := by
  rw [mem_no_GapExactThreeSAT (by norm_num), GapExactThreeSAT.unsatVal_contradiction]
  refine ⟨fun c hc => ?_, by norm_num⟩
  simp only [GapExactThreeSAT.contradiction, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

/-- A reduction of promise problems carries yes- and no-instances. -/
private theorem nonempty_of_polyTimeReducible {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {X : PromiseProblem α} {Y : PromiseProblem β}
    (h : PromiseProblem.PolyTimeReducible encA encB X Y) {a b : α} (ha : a ∈ X.yes)
    (hb : b ∈ X.no) : (∃ y, y ∈ Y.yes) ∧ ∃ y, y ∈ Y.no :=
  let ⟨f, _, hyes, hno⟩ := h
  ⟨⟨f a, hyes ha⟩, ⟨f b, hno hb⟩⟩

-- Both sides of the sharper Independent Set and Clique promises at ε = 1/16 are inhabited.
example :
    ((∃ x, x ∈ (GapIndependentSet (15 / 16)).yes) ∧
      ∃ x, x ∈ (GapIndependentSet (15 / 16)).no) ∧
    ((∃ x, x ∈ (GapClique (15 / 16)).yes) ∧
      ∃ x, x ∈ (GapClique (15 / 16)).no) := by
  have hy : satFormula ∈ (GapThreeSAT (15 / 16)).yes := by
    simpa only [yes_GapThreeSAT] using satFormula_mem_yes.1
  have hn : GapExactThreeSAT.contradiction ∈ (GapThreeSAT (15 / 16)).no := by
    obtain ⟨hw, _⟩ := (mem_no_GapThreeSAT (by norm_num [s₀])).mp contradiction_mem_no.1
    exact (mem_no_GapThreeSAT (by norm_num)).mpr
      ⟨hw, by norm_num [GapExactThreeSAT.unsatVal_contradiction]⟩
  have h := polyTimeReducible_GapThreeSAT_GapIndependentSet (s := 15 / 16) (by norm_num)
  exact ⟨nonempty_of_polyTimeReducible h hy hn,
    nonempty_of_polyTimeReducible (h.trans polyTimeReducible_GapIndependentSet_GapClique) hy hn⟩

/-- Width-three GapLin has both promised sides at the upper soundness endpoint. Empty formulas
still emit equations. -/
example :
    let Q := (GapLin (4 / 7) (4 / 7)).restrict {F | ∀ e ∈ F, e.vars.length ≤ 3}
    (∃ x, x ∈ Q.yes) ∧ (∃ x, x ∈ Q.no) ∧ (GapLin.reduce []).length = 7 := by
  obtain ⟨hyes, hno⟩ := GapLin.mapsTo_reduce (s₀ := s₀)
    (s := 4 / 7) (by norm_num [s₀]) le_rfl
  refine ⟨⟨_, hyes satFormula_mem_yes, fun _ he => GapLin.width_reduce satFormula he⟩,
    ⟨_, hno contradiction_mem_no, fun _ he => GapLin.width_reduce _ he⟩, ?_⟩
  rw [GapLin.length_reduce]
  decide

/-- Yes- and no-instances for the SAT and graph gaps, and for the two incidence-system gaps. -/
example :
    satFormula ∈ (GapThreeSAT s₀).yes ∧
    GapExactThreeSAT.contradiction ∈ (GapThreeSAT s₀).no ∧
    ((∃ x, x ∈ (GapIndependentSet s₀).yes) ∧ ∃ x, x ∈ (GapIndependentSet s₀).no) ∧
    ((∃ x, x ∈ (GapClique s₀).yes) ∧ ∃ x, x ∈ (GapClique s₀).no) ∧
    ((∃ x, x ∈ (GapVertexCover (1 + 1 / (3 * 2 ^ 78))).yes) ∧
      ∃ x, x ∈ (GapVertexCover (1 + 1 / (3 * 2 ^ 78))).no) ∧
    ((∃ x, x ∈ (GapHittingSet (1 + 1 / (3 * 2 ^ 78))).yes) ∧
      ∃ x, x ∈ (GapHittingSet (1 + 1 / (3 * 2 ^ 78))).no) ∧
    ((∃ x, x ∈ (GapSetCover (1 + 1 / (3 * 2 ^ 78))).yes) ∧
      ∃ x, x ∈ (GapSetCover (1 + 1 / (3 * 2 ^ 78))).no) := by
  refine ⟨satFormula_mem_yes.1, contradiction_mem_no.1,
    nonempty_of_polyTimeReducible (polyTimeReducible_GapThreeSAT_GapIndependentSet (by norm_num))
      satFormula_mem_yes.1 contradiction_mem_no.1,
    nonempty_of_polyTimeReducible ((polyTimeReducible_GapThreeSAT_GapIndependentSet
      (by norm_num)).trans polyTimeReducible_GapIndependentSet_GapClique)
      satFormula_mem_yes.1 contradiction_mem_no.1, ?_⟩
  have h := polyTimeReducible_GapExactThreeSAT_GapVertexCover (s := s₀) (by norm_num)
  rw [show (1 + (1 - s₀) / 2 : ℝ) = 1 + 1 / (3 * 2 ^ 78) by norm_num] at h
  obtain ⟨⟨yesCover, hyes⟩, ⟨noCover, hno⟩⟩ :=
    nonempty_of_polyTimeReducible h satFormula_mem_yes contradiction_mem_no
  obtain ⟨hy, hn⟩ := VertexCover.mapsTo_toGapHittingSet (1 + 1 / (3 * 2 ^ 78))
  obtain ⟨hcy, hcn⟩ := VertexCover.mapsTo_toSetCover_gap (1 + 1 / (3 * 2 ^ 78))
  exact ⟨⟨⟨yesCover, hyes⟩, ⟨noCover, hno⟩⟩, ⟨⟨_, hy hyes⟩, ⟨_, hn hno⟩⟩,
    ⟨_, hcy hyes⟩, ⟨_, hcn hno⟩⟩

-- The sharper transfer has both promise sides at ε = 1/16. At ε = 1/8 the ratio reaches one.
example :
    let Q := (GapHittingSet (33 / 32)).restrict {x | x.system.IsTwoUniform}
    let R := (GapSetCover (33 / 32)).restrict {x | x.system.IsFrequencyTwo}
    ((∃ x, x ∈ (GapVertexCover (33 / 32)).yes) ∧
      ∃ x, x ∈ (GapVertexCover (33 / 32)).no) ∧
    ((∃ x, x ∈ Q.yes) ∧ ∃ x, x ∈ Q.no) ∧
    ((∃ x, x ∈ R.yes) ∧ ∃ x, x ∈ R.no) ∧
    ((∃ x, x ∈ (GapFeedbackVertexSet (33 / 32)).yes) ∧
      ∃ x, x ∈ (GapFeedbackVertexSet (33 / 32)).no) ∧
    ((∃ x, x ∈ (GapFeedbackArcSet (33 / 32)).yes) ∧
      ∃ x, x ∈ (GapFeedbackArcSet (33 / 32)).no) ∧
    (GapVertexCover 1).no = ∅ := by
  have h := SAT.mapsTo_toVertexCover_gap (s := 15 / 16) (by norm_num)
  rw [show (1 + (1 - 15 / 16) / 2 : ℝ) = 33 / 32 by norm_num] at h
  have hy : satFormula ∈ (GapExactThreeSAT (15 / 16)).yes := by
    simpa only [yes_GapExactThreeSAT] using satFormula_mem_yes
  have hn : GapExactThreeSAT.contradiction ∈ (GapExactThreeSAT (15 / 16)).no := by
    obtain ⟨hw, _⟩ := (mem_no_GapExactThreeSAT (by norm_num [s₀])).mp contradiction_mem_no
    exact (mem_no_GapExactThreeSAT (by norm_num)).mpr
      ⟨hw, by norm_num [GapExactThreeSAT.unsatVal_contradiction]⟩
  let yesCover := IndependentSet.toVertexCover (SAT.toIndependentSet satFormula)
  let noCover := IndependentSet.toVertexCover (SAT.toIndependentSet GapExactThreeSAT.contradiction)
  have hyes : yesCover ∈ (GapVertexCover (33 / 32)).yes := h.1 hy
  have hno : noCover ∈ (GapVertexCover (33 / 32)).no := h.2 hn
  obtain ⟨hsy, hsn⟩ := VertexCover.mapsTo_toGapHittingSet (33 / 32)
  obtain ⟨hcy, hcn⟩ := VertexCover.mapsTo_toSetCover_gap (33 / 32)
  have hfreq (x : VertexCoverInstance) (hnd : x.graph.vertices.Nodup) :
      (HittingSet.toSetCover (VertexCover.toGapHittingSet x)).system.IsFrequencyTwo :=
    (VertexCover.isTwoUniform_edgeSetSystem x.graph).isFrequencyTwo_incidenceDual hnd
  obtain ⟨hfy, hfn⟩ := VertexCover.mapsTo_toGapFeedbackVertexSet (33 / 32)
  obtain ⟨hay, han⟩ := FeedbackVertexSet.mapsTo_toFeedbackArcSet_gap (33 / 32)
  refine ⟨⟨⟨yesCover, hyes⟩, ⟨noCover, hno⟩⟩,
    ⟨⟨_, hsy hyes, VertexCover.isTwoUniform_edgeSetSystem yesCover.graph⟩,
      ⟨_, hsn hno, VertexCover.isTwoUniform_edgeSetSystem noCover.graph⟩⟩,
    ⟨⟨_, hcy hyes, hfreq yesCover (by decide)⟩, ⟨_, hcn hno, hfreq noCover (by decide)⟩⟩,
    ⟨⟨_, hfy hyes⟩, ⟨_, hfn hno⟩⟩, ⟨⟨_, hay (hfy hyes)⟩, ⟨_, han (hfn hno)⟩⟩, ?_⟩
  ext x
  simp [GapVertexCover, PromiseProblem.mem_no_gapMin]

-- A graph with no arcs has feasible budget zero.
example : (⟨[0], []⟩ : Graph).feedbackArcSetNum = 0 := by
  refine Nat.eq_zero_of_le_zero (mem_FeedbackArcSet_iff_num_le.1 ?_)
  refine mem_FeedbackArcSet_iff.2 ⟨∅, by simp, by simp, ?_⟩
  refine Graph.isDirAcyclic_of_rank (f := fun _ => 0) fun u v h => ?_
  have he : (u, v) ∈ ([] : List (ℕ × ℕ)) := (Graph.dirAdj_deleteArcs.1 h).1.2.2
  exact (List.not_mem_nil he).elim

-- Both arcs of a split self-loop decode to the same vertex, with both list entries retained.
example :
    let G : Graph := ⟨[3], [(3, 3)]⟩
    let S : List (ℕ × ℕ) := [(6, 7), (7, 6)]
    let R := FeedbackVertexSet.verticesOfSplitArcs S
    R = [3, 3] ∧ (G.deleteVerts R.toFinset).IsDirAcyclic ∧ R ⊆ G.vertices := by
  let G : Graph := ⟨[3], [(3, 3)]⟩
  let S : List (ℕ × ℕ) := [(6, 7), (7, 6)]
  refine ⟨rfl, FeedbackVertexSet.verticesOfSplitArcs_spec (G := G) (S := S) ?_ ?_⟩
  · intro e he
    have hm : e = (6, 7) ∨ e = (7, 6) := by simpa [S] using he
    rcases hm with rfl | rfl <;> simp [Graph.DirAdj, FeedbackVertexSet.splitVertices, G]
  · refine Graph.isDirAcyclic_of_rank (f := fun _ => 0) fun u v h => ?_
    have hnil : ((FeedbackVertexSet.splitVertices G).deleteArcs S.toFinset).edges = [] := by decide
    exact (List.not_mem_nil (hnil ▸ h.2.2)).elim

-- A color equal to the bound and a monochromatic edge each make the check reject.
example :
    let x : ChromaticNumberInstance := ⟨⟨[0, 1], [(0, 1)]⟩, 3⟩
    ChromaticNumber.checkColoring (x, [0, 2]) = true ∧
      ChromaticNumber.checkColoring (x, [0, 3]) = false ∧
      ChromaticNumber.checkColoring (x, [1, 1]) = false := by decide

-- The entire edge fits in one clique. The complement's two vertices can share a color.
example : (⟨[0, 1], [(0, 1)]⟩ : Graph).cliqueCoverNum = 1 := by
  let G : Graph := ⟨[0, 1], [(0, 1)]⟩
  change G.cliqueCoverNum = 1
  have hy : G.cliqueCoverNum ≤ 1 := by
    apply mem_CliqueCover_iff_num_le.1
    apply Graph.mem_CliqueCover_iff_compl.2
    have hcheck : ChromaticNumber.checkColoring (⟨G.compl, 1⟩, [0, 0]) = true := by decide
    exact mem_KColoring_iff.2 ⟨_, (ChromaticNumber.checkColoring_iff _).1 hcheck⟩
  have hn : ¬ G.cliqueCoverNum ≤ 0 := by
    intro h
    have hcolor := Graph.mem_CliqueCover_iff_compl.1 (mem_CliqueCover_iff_num_le.2 h)
    obtain ⟨c, hb, _⟩ := mem_KColoring_iff.1 hcolor
    exact Nat.not_lt_zero (c 0) (hb 0 (by decide))
  omega

-- Repeated declarations do not increase mask cardinality, and adjacent selections fail.
example :
    let G : Graph := ⟨[0, 0, 1], [(0, 1)]⟩
    IndependentSet.verifier (⟨G, 1⟩, [true, true, false]) = true ∧
      IndependentSet.verifier (⟨G, 2⟩, [true, true, true]) = false ∧
      Clique.verifier (⟨G.compl, 1⟩, [true, true, false]) = true ∧
      Clique.verifier (⟨G.compl, 2⟩, [true, true, true]) = false := by decide

-- Deleting the shared endpoint breaks both bidirected edges. Deleting only a leaf leaves a cycle.
example :
    let G : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
    ((VertexCover.bidirect G).deleteVerts ([1] : List ℕ).toFinset).IsDirAcyclic ∧
      ¬ ((VertexCover.bidirect G).deleteVerts ([0] : List ℕ).toFinset).IsDirAcyclic := by
  intro G
  simpa only [VertexCover.isDirAcyclic_deleteVerts_bidirect_iff, List.mem_toFinset,
    ← VertexCover.isCover_eq_true_iff] using
      (by decide : VertexCover.isCover G [1] = true ∧ ¬ VertexCover.isCover G [0] = true)

-- Repeated candidate values and repeated subsets keep separate incidence indices.
example : (⟨[7, 7, 8], [[7], [8], [7]]⟩ : SetSystem).incidenceDual =
    ⟨[0, 1, 2], [[0, 2], [0, 2], [1]]⟩ := rfl

-- The binary-index checker permits duplicate valid indices but rejects an out-of-range
-- index even if the rest of the list already covers the ground.
example : (⟨[7], [[7]]⟩ : SetSystem).isCoverList [0, 0] = true ∧
    (⟨[7], [[7]]⟩ : SetSystem).isCoverList [0, 2 ^ 128] = false := by decide

-- An empty subset makes every budget infeasible, but a zero budget gives no separation.
example : (⟨⟨[], [[]]⟩, 1⟩ : HittingSetInstance) ∈ (GapHittingSet 2).no ∧
    (⟨⟨[], [[]]⟩, 0⟩ : HittingSetInstance) ∉ (GapHittingSet 2).no := by
  constructor
  · refine ⟨by norm_num, fun b hb => ?_⟩
    obtain ⟨H, _, _, hhit⟩ := (mem_HittingSet_iff _).1 hb
    obtain ⟨u, _, hu⟩ := hhit [] List.mem_cons_self
    exact (List.not_mem_nil hu).elim
  · norm_num [GapHittingSet]

-- Repeated ground entries and subsets do not change the minimum hitting-list length.
example :
    let S : SetSystem := ⟨[7, 7, 8], [[7, 8], [7, 8]]⟩
    IsLeast {k | (⟨S, k⟩ : HittingSetInstance) ∈ HittingSet} 1 ∧
      HittingSet.isHitting S.sets [7] = true := by
  let S : SetSystem := ⟨[7, 7, 8], [[7, 8], [7, 8]]⟩
  change IsLeast {k | (⟨S, k⟩ : HittingSetInstance) ∈ HittingSet} 1 ∧
    HittingSet.isHitting S.sets [7] = true
  refine ⟨⟨?_, ?_⟩, by decide⟩
  · exact (mem_HittingSet_iff _).2 ⟨{7}, by simp [S], by simp, by simp [S]⟩
  · intro k hk
    by_contra! hzero
    obtain ⟨H, _, hcard, hhit⟩ := (mem_HittingSet_iff _).1 hk
    change H.card ≤ k at hcard
    have hempty : H = ∅ := Finset.card_eq_zero.1 (by omega)
    simpa [hempty] using hhit [7, 8] (by simp [S])

-- A budget exceeding the vertex count is legal for the gap yes-case.
example :
    let x : VertexCoverInstance := ⟨⟨[], []⟩, 1⟩
    x ∈ (GapVertexCover 2).yes ∧ x ∉ VertexCover ∧
      (VertexCover.toGapFeedbackVertexSet x).bound = x.k ∧
      VertexCover.toGapFeedbackVertexSet x ∈ (GapFeedbackVertexSet 2).yes := by
  intro x
  have hx : x ∈ (GapVertexCover 2).yes := by
    rw [mem_yes_GapVertexCover_iff, mem_VertexCover_iff_mk]
    exact ⟨∅, by simp, by simp, by simp⟩
  refine ⟨hx, ?_, rfl, (VertexCover.mapsTo_toGapFeedbackVertexSet 2).1 hx⟩
  intro h
  have := (mem_VertexCover_iff_exists_card_le_mk.mp h).1
  simp at this

-- A positive optimum at budget zero is neither yes nor no.
example : (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : VertexCoverInstance) ∉ (GapVertexCover 2).yes ∧
    (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : VertexCoverInstance) ∉ (GapVertexCover 2).no := by
  constructor
  · intro h
    rw [mem_yes_GapVertexCover_iff, mem_VertexCover_iff_mk] at h
    obtain ⟨S, _, hcover, hsize⟩ := h
    have hzero : S = ∅ := Finset.card_eq_zero.mp (by simpa using hsize)
    have := hcover 0 (by simp) 1 (by simp) (Graph.toSimpleGraph_adj.mpr (by simp))
    simp [hzero] at this
  · norm_num [GapVertexCover, PromiseProblem.mem_no_gapMin]

/-! ### Generalized Geography -/

/-- With one arc from the start, the first player moves and the second player is stuck. -/
example : (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : GeneralizedGeographyInstance) ∈ GeneralizedGeography := by
  rw [mem_GeneralizedGeography, Graph.geographyWins_iff]
  refine ⟨1, by simp, by simp, by simp, ?_⟩
  rw [Graph.geographyWins_iff]
  simp

-- Declaring an omitted start preserves a winning game.
example : (⟨⟨[1], [(0, 1)]⟩, 0⟩ : GeneralizedGeographyInstance) ∈ GeneralizedGeography := by
  rw [mem_GeneralizedGeography, Graph.geographyWins_cons_visited _ 0 (vis := [0]) (by simp),
    Graph.geographyWins_iff]
  refine ⟨1, by simp, by simp, by simp, ?_⟩
  rw [Graph.geographyWins_iff]
  simp

/-- On a path of two arcs, the second player makes the last move. -/
example :
    (⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, 0⟩ : GeneralizedGeographyInstance) ∉
      GeneralizedGeography := by
  rw [mem_GeneralizedGeography, Graph.not_geographyWins_iff]
  intro w hw _ _
  obtain rfl : w = 1 := by simpa using hw
  rw [Graph.geographyWins_iff]
  refine ⟨2, by simp, by simp, by simp, ?_⟩
  rw [Graph.geographyWins_iff]
  simp

/-- An arc to an undeclared vertex is not a move. -/
example : (⟨⟨[0], [(0, 1)]⟩, 0⟩ : GeneralizedGeographyInstance) ∉ GeneralizedGeography := by
  rw [mem_GeneralizedGeography, Graph.geographyWins_iff]
  simp

/-- On a cycle of two arcs, the second player cannot return to the visited start. -/
example :
    (⟨⟨[0, 1], [(0, 1), (1, 0)]⟩, 0⟩ : GeneralizedGeographyInstance) ∈ GeneralizedGeography := by
  rw [mem_GeneralizedGeography, Graph.geographyWins_iff]
  refine ⟨1, by simp, by simp, by simp, ?_⟩
  rw [Graph.geographyWins_iff]
  simp

-- `encPrenexCNF` preserves the exact encoded words of the former pair encoding.
example (ps : List (ℕ × ℕ)) (ψ : CNF ℕ) :
    encPrenexCNF ⟨ps, ψ⟩ = encProd (encList (encProd encNat encNat)) encCNF (ps, ψ) :=
  rfl

-- `encPrenexCNF` exposes scoped `fun_prop` rules for projections and constructor.
example :
    ComputableInPolyTime (fun x : PrenexCNF => (⟨x.rounds, x.matrix⟩ : PrenexCNF))
      encPrenexCNF encPrenexCNF := by
  fun_prop

/-- `∃ x₀, ∀ x₁, x₀` is true. -/
private theorem mem_TQBFCNF_ex :
    (⟨[(0, 1)], [[(0, true)]]⟩ : PrenexCNF) ∈ TQBFCNF := by
  rw [mk_mem_TQBFCNF, mem_TQBF]
  decide

/-- `∃ x₀, ∀ x₁, x₁` is false. -/
private theorem notMem_TQBFCNF_all :
    (⟨[(0, 1)], [[(1, true)]]⟩ : PrenexCNF) ∉ TQBFCNF := by
  rw [mk_mem_TQBFCNF, mem_TQBF]
  decide

/-- `∃ x₀, ∀ x₁, x₂` has a free variable. -/
private theorem notMem_TQBFCNF_free :
    (⟨[(0, 1)], [[(2, false)]]⟩ : PrenexCNF) ∉ TQBFCNF := by
  rw [mk_mem_TQBFCNF, mem_TQBF]
  decide

example :
    GeneralizedGeography.reduce ⟨[(0, 1)], [[(0, true)]]⟩ ∈ GeneralizedGeography ∧
    GeneralizedGeography.reduce ⟨[(0, 1)], [[(1, true)]]⟩ ∉ GeneralizedGeography ∧
    GeneralizedGeography.reduce ⟨[(0, 1)], [[(2, false)]]⟩ ∉ GeneralizedGeography :=
  ⟨(GeneralizedGeography.reduce_mem_iff _).2 mem_TQBFCNF_ex,
    fun h => notMem_TQBFCNF_all ((GeneralizedGeography.reduce_mem_iff _).1 h),
    fun h => notMem_TQBFCNF_free ((GeneralizedGeography.reduce_mem_iff _).1 h)⟩

/-- `encGeneralizedGeography` exposes global `fun_prop` lemmas for projections and constructor. -/
example : ComputableInPolyTime (fun x : GeneralizedGeographyInstance => x.graph)
    encGeneralizedGeography encGraph := by
  fun_prop

example : ComputableInPolyTime (fun x : GeneralizedGeographyInstance => x.start)
    encGeneralizedGeography encNat := by
  fun_prop

example : ComputableInPolyTime
    (fun p : Graph × ℕ => (⟨p.1, p.2⟩ : GeneralizedGeographyInstance))
    (encProd encGraph encNat) encGeneralizedGeography := by
  fun_prop

example : (default : GeneralizedGeographyInstance) = ⟨default, default⟩ := rfl

-- `encPlay` preserves the exact encoded words of the former tuple encoding.
example (st : GeneralizedGeography.Play) :
    GeneralizedGeography.encPlay st =
      encProd (encSilentOption encBool) (encProd encBool (encProd (encList encNat) encNat))
        (st.outcome, st.first, st.visited, st.current) :=
  rfl

end CslibFrontierTests.GapGraphsGeography

/-! ### GapLin, GapTwoCSP, GapVertexCoverFraction, and HamPathAny witnesses -/

namespace CslibFrontierTests.GapLin

open Cslib.Complexity Cslib.Logic.PL

/-- The two occurrences of the large label cancel in the first equation. A short assignment
defaults the second coordinate to false. -/
example :
    let F : XORSAT.System := [⟨[2 ^ 128, 2 ^ 128, 7], true⟩, ⟨[2 ^ 128], true⟩]
    (∀ e ∈ F, e.vars.length ≤ 3) ∧
      F.countSat (XORSAT.assignment F [true, true]) = 2 ∧
      F.countSat (XORSAT.assignment F [true]) = 1 := by
  refine ⟨fun e he => ?_, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> decide

/-- The clause `x₀ ∨ ¬x₀ ∨ x₁` is satisfied by every assignment, so four of its seven equations
hold, even though a variable repeats. -/
example (σ : ℕ → Bool) :
    (GapLin.clauseEquations [(0, true), (0, false), (1, true)]).countSat σ = 4 := by
  rw [GapLin.countSat_clauseEquations]
  cases h : σ 0 <;> simp [Clause.eval, Literal.eval, h]

/-- The all-false assignment falsifies `x₀ ∨ x₁ ∨ x₂`, and none of its seven equations hold. -/
example :
    (GapLin.clauseEquations [(0, true), (1, true), (2, true)]).countSat (fun _ => false) = 0 := by
  rw [GapLin.countSat_clauseEquations]
  simp [Clause.eval, Literal.eval]

end CslibFrontierTests.GapLin

namespace CslibFrontierTests.GapTwoCSPUpperBounds

open Cslib Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded

/-- A well-formed loop forbidding every pair of labels: every labelling violates it. -/
private def unsatGraph (α : Type) : Graph (α → α → Bool) := ⟨1, [⟨0, 0, fun _ _ => false⟩]⟩

/-- The rejecting loop is a no-instance for every soundness in `[0, 1)`. -/
private theorem unsatGraph_mem_no (α : Type) {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s < 1) :
    unsatGraph α ∈ ((GapTwoCSP α s).restrict {g | g.WellFormed}).no := by
  refine ⟨(mem_no_GapTwoCSP h₁).2 ?_, (Graph.isWellFormed_eq_true _).1 rfl⟩
  have h := ((unsatGraph α).toGraph id).inv_card_le_unsatVal fun ⟨σ, hσ⟩ => by
    simpa [ConstraintGraph.Satisfies, Graph.toGraph, unsatGraph] using
      hσ ⟨0, by simp [unsatGraph]⟩
  have hgap : (1 : ℝ) ≤ ((unsatGraph α).toGraph id).unsatVal := by simpa [unsatGraph] using h
  linarith

example : unsatGraph Bool ∈ ((GapTwoCSP Bool (1 - 1 / 2)).restrict {g | g.WellFormed}).no :=
  unsatGraph_mem_no Bool (by norm_num) (by norm_num)

example : unsatGraph (Fin 3 → Bool) ∈
    ((GapTwoCSP (Fin 3 → Bool) (1 - 1 / (9 * 2 ^ 77))).restrict {g | g.WellFormed}).no :=
  unsatGraph_mem_no (Fin 3 → Bool) (by norm_num) (by norm_num)

example : (⟨1, [⟨0, 0, fun a b => a == b⟩]⟩ : Graph (Bool → Bool → Bool)) ∈
    ((GapTwoCSP Bool (1 - 1 / 2)).restrict {g | g.WellFormed}).yes :=
  ⟨mem_yes_GapTwoCSP.2 ⟨fun _ => true, fun i => by
    simp [ConstraintGraph.Satisfies, Graph.toGraph]⟩, (Graph.isWellFormed_eq_true _).1 rfl⟩

example : (⟨1, [⟨0, 0, fun a _ => a 0⟩]⟩ : Graph ((Fin 3 → Bool) → (Fin 3 → Bool) → Bool)) ∈
    ((GapTwoCSP (Fin 3 → Bool) (1 - 1 / (9 * 2 ^ 77))).restrict {g | g.WellFormed}).yes :=
  ⟨mem_yes_GapTwoCSP.2 ⟨fun _ _ => true, fun i => by
    simp [ConstraintGraph.Satisfies, Graph.toGraph]⟩, (Graph.isWellFormed_eq_true _).1 rfl⟩

end CslibFrontierTests.GapTwoCSPUpperBounds

namespace CslibFrontierTests.GapVertexCoverFraction

open Cslib.Complexity

-- A yes-instance: a cover of no vertices suffices without edges.
example : (⟨[0], []⟩ : Graph) ∈ (GapVertexCoverFraction (2 / 3) (3 / 4)).yes := by
  have h := Graph.vertexCoverNum_le_of_mem_VertexCover (G := ⟨[0], []⟩) (k := 0)
    (mem_VertexCover_iff.2 ⟨∅, by simp, by simp [Graph.toSimpleGraph_adj], by simp⟩)
  change ((Graph.vertexCoverNum ⟨[0], []⟩ : ℕ) : ℝ) ≤ _
  rw [Nat.le_zero.1 h]
  norm_num

end CslibFrontierTests.GapVertexCoverFraction

namespace CslibFrontierTests.HamPathAny

open Cslib.Complexity

/-- The path `0 - 1 - 2` is a Hamiltonian path, although its edges are listed as `(1, 0)` and
`(2, 1)`: the problem is undirected. -/
example : (⟨[0, 1, 2], [(1, 0), (2, 1)]⟩ : Graph) ∈ HamPathAny :=
  mem_HamPathAny_iff.2
    ⟨[0, 1, 2], by decide, by simp, by simp, by simp [Graph.toSimpleGraph_adj]⟩

/-- Empty-graph convention: a graph without declared vertices has no Hamiltonian path. -/
example : (⟨[], []⟩ : Graph) ∉ HamPathAny :=
  HamPathAny.notMem_of_vertices_eq_nil rfl

/-- A single vertex has a Hamiltonian path of length zero. -/
example : (⟨[7], []⟩ : Graph) ∈ HamPathAny :=
  HamPathAny.mem_of_vertices_eq_singleton rfl

/-- Two vertices without edges have no Hamiltonian path. A self-loop does not help: simple graphs
have no loops. -/
example : (⟨[0, 1], [(0, 0)]⟩ : Graph) ∉ HamPathAny := by
  rw [mem_HamPathAny_iff]
  rintro ⟨p, hnd, hcov, -, hch⟩
  match p, hnd, hcov, hch with
  | [], _, hcov, _ => simpa using (hcov 0).2 (by simp)
  | [a], _, hcov, _ =>
    have h0 := (hcov 0).2 (by simp)
    have h1 := (hcov 1).2 (by simp)
    simp only [List.mem_singleton] at h0 h1
    omega
  | _ :: _ :: _, _, _, hch =>
    simp only [List.isChain_cons_cons, Graph.toSimpleGraph_adj] at hch
    simp at hch
    omega

end CslibFrontierTests.HamPathAny
