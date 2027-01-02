/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.FeedbackVertexSet
public import CslibFrontier.Computability.Complexity.Problems.Graph.VertexColors
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Feedback arc sets

`FeedbackArcSet` is Karp's problem FEEDBACK ARC SET [Karp1972], problem GT8 of
[Garey and Johnson][GareyJohnson1979]: given a directed graph `G` and a number `k`, removing some
set of at most `k` arcs of `G` leaves no directed cycle (`Cslib.Complexity.Graph.IsDirAcyclic`).
Graphs are read as directed graphs on their declared vertices, so a self-loop is a cycle of length
one, and instances are encoded with the graph (`encGraph`) and `k` in binary (`encNat`)
(`Cslib.Complexity.FeedbackArcSetInstance`, encoded by `Cslib.Complexity.encFeedbackArcSet`).

`NP` membership uses a list of numbers as the witness, read along the vertex list
(`Cslib.Complexity.colorOf`): the arcs between declared vertices that do not increase the number
(`FeedbackArcSet.backArcs`) are removed, and there must be at most `k` distinct ones. Removing them
leaves an acyclic graph, numbered by the witness; conversely, a topological numbering of the graph
left by a feedback arc set (`Cslib.Complexity.Graph.isDirAcyclic_iff_exists_rank`) has all its
back arcs in that set, and it can be taken below the number of declared vertices.

Hardness is a vertex-splitting reduction from `FeedbackVertexSet`
(`FeedbackVertexSet.toFeedbackArcSet`): every vertex `v` becomes an arc `2v → 2v + 1`, and every
arc `u → v` becomes an arc `2u + 1 → 2v` (`FeedbackVertexSet.splitVertices`), with the same `k`.
Every walk passes through the arcs of the vertices it visits, so removing the arcs of a feedback
vertex set leaves an acyclic graph; conversely, removing an arc `2v → 2v + 1` or `2v + 1 → 2w`
can be replaced by removing the vertex `v`.

Attribution: in Karp's reduction tree [Karp1972], FEEDBACK NODE SET and FEEDBACK ARC SET are both
reduced from NODE COVER. The reduction to FEEDBACK ARC SET on p. 98, credited to Lawler and Karp
on p. 100, splits the vertices of the node-cover instance. It uses an arc `⟨u, 0⟩ → ⟨u, 1⟩` for
every vertex `u` and arcs `⟨u, 1⟩ → ⟨v, 0⟩` and `⟨v, 1⟩ → ⟨u, 0⟩` for every edge `{u, v}`.
For a loopless graph `G` with budget at most the number of distinct declared vertices,
`VertexCover.toFeedbackVertexSet` keeps the budget and returns the intermediate
`VertexCover.bidirect G`. Splitting this intermediate gives Karp's graph with `⟨u, i⟩` numbered
`2u + i`. Above this budget range the first reduction returns a fixed self-loop with budget
zero, which vertex splitting maps to a directed two-cycle with budget zero.

## Main definitions

* `Cslib.Complexity.FeedbackArcSetInstance`, `Cslib.Complexity.encFeedbackArcSet`.
* `Cslib.Complexity.FeedbackArcSet`.
* `Cslib.Complexity.FeedbackVertexSet.splitVertices`,
  `Cslib.Complexity.FeedbackVertexSet.toFeedbackArcSet`.

## Main results

* `Cslib.Complexity.FeedbackArcSet.mem_NP`: `FeedbackArcSet ∈ NP encFeedbackArcSet`.
* `Cslib.Complexity.FeedbackVertexSet.toFeedbackArcSet_mem_iff`,
  `Cslib.Complexity.FeedbackVertexSet.computableInPolyTime_toFeedbackArcSet`,
  `Cslib.Complexity.polyTimeReducible_FeedbackVertexSet_FeedbackArcSet`: the reduction.
* `Cslib.Complexity.FeedbackArcSet_npHard`, `Cslib.Complexity.FeedbackArcSet_npComplete`:
  `FeedbackArcSet` is `NP`-complete.

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability*][GareyJohnson1979]
* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime Graph

/-- An instance `(graph, bound)` of **Feedback Arc Set**. -/
@[ext]
structure FeedbackArcSetInstance where
  /-- The directed graph whose directed cycles must be hit. -/
  graph : Graph
  /-- The maximum number of arcs to remove. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `FeedbackArcSetInstance` as a pair `(graph, bound)`. -/
enc_structure encFeedbackArcSet : FeedbackArcSetInstance where
  graph : encGraph,
  bound : encNat

attribute [fun_prop] encFeedbackArcSet_graph_polyTime encFeedbackArcSet_bound_polyTime
  encFeedbackArcSet_mk_polyTime

/-- **Feedback arc set** [Karp1972] [Garey and Johnson, Problem GT8][GareyJohnson1979]: the
directed graphs with a number `k` such that removing some set of at most `k` arcs leaves no
directed cycle. -/
@[expose]
def FeedbackArcSet : Set FeedbackArcSetInstance :=
  {x | ∃ S : Finset (ℕ × ℕ), (∀ e ∈ S, e ∈ x.graph.edges) ∧ S.card ≤ x.bound ∧
    (x.graph.deleteArcs S).IsDirAcyclic}

theorem mem_FeedbackArcSet_iff {G : Graph} {k : ℕ} :
    (⟨G, k⟩ : FeedbackArcSetInstance) ∈ FeedbackArcSet ↔
      ∃ S : Finset (ℕ × ℕ), (∀ e ∈ S, e ∈ G.edges) ∧ S.card ≤ k ∧ (G.deleteArcs S).IsDirAcyclic :=
  Iff.rfl

namespace FeedbackArcSet

/-! ### Membership in `NP` -/

/-- The arcs between declared vertices that the listed numbering `ρ` does not increase. -/
@[expose]
def backArcs (G : Graph) (ρ : List ℕ) : List (ℕ × ℕ) :=
  G.edges.filter fun e =>
    decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) &&
      decide (colorOf G ρ e.2 ≤ colorOf G ρ e.1)

theorem mem_backArcs {G : Graph} {ρ : List ℕ} {e : ℕ × ℕ} :
    e ∈ backArcs G ρ ↔ e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧
      colorOf G ρ e.2 ≤ colorOf G ρ e.1 := by
  simp only [backArcs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- The check of a listed numbering: at most `k` distinct arcs are back arcs. -/
private def check (x : FeedbackArcSetInstance × List ℕ) : Bool :=
  decide ((selectDistinct (backArcs x.1.graph x.2)
    (List.replicate (backArcs x.1.graph x.2).length true)).length ≤ x.1.bound)

private theorem computableInPolyTime_backArcs :
    ComputableInPolyTime (fun x : FeedbackArcSetInstance × List ℕ => backArcs x.1.graph x.2)
      (encProd encFeedbackArcSet (encList encNat)) (encList (encProd encNat encNat)) := by
  fun_prop [backArcs]

private theorem computableInPolyTime_check :
    ComputableInPolyTime check (encProd encFeedbackArcSet (encList encNat)) encBool := by
  have _ := computableInPolyTime_backArcs
  have _ := computableInPolyTime_selectDistinct (encProd encNat encNat)
  polytime [check]

private theorem check_iff (x : FeedbackArcSetInstance × List ℕ) :
    check x = true ↔ (backArcs x.1.graph x.2).toFinset.card ≤ x.1.bound := by
  rw [check, decide_eq_true_eq, length_selectDistinct_replicate]

/-- The witness relation: at most `k` distinct arcs are back arcs. -/
private def Certifies (x : FeedbackArcSetInstance) (ρ : List ℕ) : Prop :=
  (backArcs x.graph ρ).toFinset.card ≤ x.bound

/-- Removing the back arcs of a numbering leaves an acyclic graph, so a numbering with at most `k`
distinct back arcs shows membership. -/
private theorem mem_of_certifies {G : Graph} {k : ℕ} {ρ : List ℕ} (h : Certifies ⟨G, k⟩ ρ) :
    (⟨G, k⟩ : FeedbackArcSetInstance) ∈ FeedbackArcSet := by
  classical
  refine ⟨(backArcs G ρ).toFinset, fun e he => (mem_backArcs.1 (List.mem_toFinset.1 he)).1, h,
    isDirAcyclic_of_rank (f := colorOf G ρ) fun u v huv => ?_⟩
  obtain ⟨⟨hu, hv, huv⟩, hback⟩ := by
    rwa [dirAdj_deleteArcs, List.mem_toFinset, mem_backArcs] at huv
  exact Nat.lt_of_not_ge fun hle => hback ⟨huv, hu, hv, hle⟩

/-- A member has a numbering, at most the number of distinct declared vertices, listed along the
vertex list, whose back arcs lie in a feedback arc set. -/
private theorem exists_certifies {G : Graph} {k : ℕ}
    (h : (⟨G, k⟩ : FeedbackArcSetInstance) ∈ FeedbackArcSet) :
    ∃ g : ℕ → ℕ, (∀ v ∈ G.vertices, g v ≤ G.vertices.toFinset.card) ∧
      Certifies ⟨G, k⟩ (G.vertices.map g) := by
  classical
  obtain ⟨S, -, hcard, hacyc⟩ := h
  obtain ⟨f, hflt, hf⟩ := exists_rank_of_isDirAcyclic hacyc
  refine ⟨f, fun v hv => (hflt v hv).le, (Finset.card_le_card fun e he => ?_).trans hcard⟩
  obtain ⟨he, h1, h2, hle⟩ := mem_backArcs.1 (List.mem_toFinset.1 he)
  rw [colorOf_map h1, colorOf_map h2] at hle
  by_contra hS
  exact not_lt_of_ge hle (hf e.1 e.2 (dirAdj_deleteArcs.2 ⟨⟨h1, h2, he⟩, hS⟩))

/-- `FeedbackArcSet` belongs to `NP`, with a listed numbering as the witness. -/
theorem mem_NP : FeedbackArcSet ∈ NP encFeedbackArcSet := by
  refine mem_NP_of_colorOf FeedbackArcSetInstance.graph computableInPolyTime_check
    (fun ⟨G, k⟩ => by
      rw [encFeedbackArcSet_apply]
      exact G.length_vertices_le_encGraph.trans (length_le_encProd_left _ _ (G, k)))
    (fun ⟨G, k⟩ ρ h => mem_of_certifies ((check_iff (⟨G, k⟩, ρ)).1 h)) fun ⟨G, k⟩ h => ?_
  obtain ⟨g, hgle, hg⟩ := exists_certifies h
  exact ⟨g, fun v hv => (hgle v hv).trans G.vertices.toFinset_card_le,
    (check_iff (⟨G, k⟩, _)).2 hg⟩

end FeedbackArcSet

/-! ### Reduction from feedback vertex sets -/

namespace FeedbackVertexSet

/-- **Vertex splitting**: every vertex `v` becomes the arc `2v → 2v + 1`, and every arc `u → v`
becomes the arc `2u + 1 → 2v`. -/
@[expose]
def splitVertices (G : Graph) : Graph :=
  ⟨G.vertices.map (2 * ·) ++ G.vertices.map (2 * · + 1),
    G.vertices.map (fun v => (2 * v, 2 * v + 1)) ++ G.edges.map fun e => (2 * e.1 + 1, 2 * e.2)⟩

/-- Vertex splitting doubles the number of declared vertex entries. -/
theorem length_vertices_splitVertices (G : Graph) :
    (splitVertices G).vertices.length = 2 * G.vertices.length := by
  simp only [splitVertices, List.length_append, List.length_map, two_mul]

/-- The arcs of the split graph: the arc `2v → 2v + 1` of a declared vertex `v`, and the arc
`2u + 1 → 2v` of an arc `u → v` between declared vertices. -/
theorem dirAdj_splitVertices {G : Graph} {a b : ℕ} :
    (splitVertices G).DirAdj a b ↔
      (∃ v ∈ G.vertices, a = 2 * v ∧ b = 2 * v + 1) ∨
        ∃ u v, G.DirAdj u v ∧ a = 2 * u + 1 ∧ b = 2 * v := by
  simp only [DirAdj, splitVertices, List.mem_append, List.mem_map, Prod.mk.injEq, Prod.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨ha, hb, ⟨v, hv, rfl, rfl⟩ | ⟨u, v, he, rfl, rfl⟩⟩
    · exact Or.inl ⟨v, hv, rfl, rfl⟩
    · refine Or.inr ⟨u, v, ⟨?_, ?_, he⟩, rfl, rfl⟩
      · rcases ha with ⟨w, _, h⟩ | ⟨w, hw, h⟩
        · omega
        · exact (by omega : w = u) ▸ hw
      · rcases hb with ⟨w, hw, h⟩ | ⟨w, _, h⟩
        · exact (by omega : w = v) ▸ hw
        · omega
  · rintro (⟨v, hv, rfl, rfl⟩ | ⟨u, v, ⟨hu, hv, he⟩, rfl, rfl⟩)
    · exact ⟨Or.inl ⟨v, hv, rfl⟩, Or.inr ⟨v, hv, rfl⟩, Or.inl ⟨v, hv, rfl, rfl⟩⟩
    · exact ⟨Or.inr ⟨u, hu, rfl⟩, Or.inl ⟨v, hv, rfl⟩, Or.inr ⟨u, v, he, rfl, rfl⟩⟩

/-- A numbering of the split graph after removing the arcs of the vertices of `R`, from a
numbering `f` of the graph after removing `R` bounded by `M`: the arc `2v → 2v + 1` of a remaining
vertex gets `2 f(v) + 1 → 2 f(v) + 2`, and a removed vertex `v` gets `2M + 1` at `2v` and `0` at
`2v + 1`. -/
private def splitRank (R : Finset ℕ) (f : ℕ → ℕ) (M w : ℕ) : ℕ :=
  if w / 2 ∈ R then (if w % 2 = 0 then 2 * M + 1 else 0)
  else (if w % 2 = 0 then 2 * f (w / 2) + 1 else 2 * f (w / 2) + 2)

private theorem splitRank_even (R : Finset ℕ) (f : ℕ → ℕ) (M v : ℕ) :
    splitRank R f M (2 * v) = if v ∈ R then 2 * M + 1 else 2 * f v + 1 := by
  simp only [splitRank, show 2 * v / 2 = v by omega, show 2 * v % 2 = 0 by omega, ↓reduceIte]

private theorem splitRank_odd (R : Finset ℕ) (f : ℕ → ℕ) (M v : ℕ) :
    splitRank R f M (2 * v + 1) = if v ∈ R then 0 else 2 * f v + 2 := by
  simp only [splitRank, show (2 * v + 1) / 2 = v by omega,
    show ¬(2 * v + 1) % 2 = 0 by omega, ↓reduceIte]

/-- The vertex-splitting reduction: the split graph with the same `k`. -/
@[expose]
def toFeedbackArcSet (x : FeedbackVertexSetInstance) : FeedbackArcSetInstance :=
  ⟨splitVertices x.graph, x.bound⟩

/-- Map each deleted arc back to its source vertex before splitting and discard undeclared
vertices. If the remaining split graph is acyclic, so is the remaining original graph. -/
theorem isDirAcyclic_deleteVerts_of_splitVertices {G : Graph} {S : Finset (ℕ × ℕ)}
    (hacyclic : ((splitVertices G).deleteArcs S).IsDirAcyclic) :
    (G.deleteVerts ((S.image fun e => e.1 / 2).filter (· ∈ G.vertices))).IsDirAcyclic := by
  obtain ⟨g, -, hg⟩ := exists_rank_of_isDirAcyclic hacyclic
  refine isDirAcyclic_of_rank (f := fun v => g (2 * v + 1)) fun u v huv => ?_
  obtain ⟨hadj, huR, hvR⟩ := dirAdj_deleteVerts.1 huv
  have hu := hadj.1
  have hv := hadj.2.1
  have hkeep {e : ℕ × ℕ} {v : ℕ} (hev : e.1 / 2 = v) (hv : v ∈ G.vertices)
      (hnot : v ∉ (S.image fun e => e.1 / 2).filter (· ∈ G.vertices)) : e ∉ S :=
    fun h => hnot (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨e, h, hev⟩, hv⟩)
  have hcross : (2 * u + 1, 2 * v) ∉ S := hkeep (by omega) hu huR
  have hwithin : (2 * v, 2 * v + 1) ∉ S := hkeep (by omega) hv hvR
  exact (hg _ _ (dirAdj_deleteArcs.2
    ⟨dirAdj_splitVertices.2 (Or.inr ⟨u, v, hadj, rfl, rfl⟩), hcross⟩)).trans
    (hg _ _ (dirAdj_deleteArcs.2 ⟨dirAdj_splitVertices.2 (Or.inl ⟨v, hv, rfl, rfl⟩), hwithin⟩))

/-- Decode the source vertex of each listed split arc. Repeated entries are retained. -/
@[expose] def verticesOfSplitArcs (S : List (ℕ × ℕ)) : List ℕ :=
  S.map fun e => e.1 / 2

/-- Decoding the source vertices of a list of split arcs takes polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_verticesOfSplitArcs :
    ComputableInPolyTime verticesOfSplitArcs encEdgeList (encList encNat) := by
  have hshift : ComputableInPolyTime (fun e : ℕ × ℕ => e.1 >>> 1)
      (encProd encNat encNat) encNat := binary_shiftRight' (fst encNat encNat) (const 1)
  have hdecode : ComputableInPolyTime (fun e : ℕ × ℕ => e.1 / 2)
      (encProd encNat encNat) encNat := by
    simpa only [Nat.shiftRight_eq_div_pow, pow_one] using hshift
  exact mapWith (hdecode.comp (snd encBool (encProd encNat encNat))) (const false) id'

/-- A list of actual arcs whose deletion makes the split graph acyclic decodes to a list of
declared vertices whose deletion makes the original graph acyclic. -/
theorem verticesOfSplitArcs_spec {G : Graph} {S : List (ℕ × ℕ)}
    (hS : ∀ e ∈ S, (splitVertices G).DirAdj e.1 e.2)
    (hacyclic : ((splitVertices G).deleteArcs S.toFinset).IsDirAcyclic) :
    (G.deleteVerts (verticesOfSplitArcs S).toFinset).IsDirAcyclic ∧
      verticesOfSplitArcs S ⊆ G.vertices := by
  have hsub : verticesOfSplitArcs S ⊆ G.vertices := by
    intro v hv
    obtain ⟨⟨u, w⟩, he, rfl⟩ := List.mem_map.1 hv
    rcases dirAdj_splitVertices.1 (hS (u, w) he) with ⟨a, ha, rfl, _⟩ | ⟨a, _, ha, rfl, _⟩
    · simpa only [show 2 * a / 2 = a by omega] using ha
    · simpa only [show (2 * a + 1) / 2 = a by omega] using ha.1
  refine ⟨?_, hsub⟩
  have hset : (verticesOfSplitArcs S).toFinset =
      (S.toFinset.image fun e => e.1 / 2).filter (· ∈ G.vertices) := by
    ext v
    simp only [List.mem_toFinset, verticesOfSplitArcs, List.mem_map, Finset.mem_filter,
      Finset.mem_image]
    exact ⟨fun h => ⟨h, hsub (List.mem_map.2 h)⟩, And.left⟩
  rw [hset]
  exact isDirAcyclic_deleteVerts_of_splitVertices hacyclic

/-- **Feedback vertex sets are feedback arc sets of the split graph.** -/
theorem toFeedbackArcSet_mem_iff (x : FeedbackVertexSetInstance) :
    toFeedbackArcSet x ∈ FeedbackArcSet ↔ x ∈ FeedbackVertexSet := by
  obtain ⟨G, k⟩ := x
  rw [toFeedbackArcSet, mem_FeedbackArcSet_iff, mem_FeedbackVertexSet_iff]
  constructor
  · rintro ⟨S, -, hcard, hacyc⟩
    change ((splitVertices G).deleteArcs S).IsDirAcyclic at hacyc
    refine ⟨(S.image fun e => e.1 / 2).filter (· ∈ G.vertices),
      fun v hv => (Finset.mem_filter.1 hv).2,
      (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hcard), ?_⟩
    exact isDirAcyclic_deleteVerts_of_splitVertices hacyc
  · rintro ⟨R, hRV, hcard, hacyc⟩
    obtain ⟨f, hflt, hf⟩ := exists_rank_of_isDirAcyclic hacyc
    -- Remove the arcs `2v → 2v + 1` of the removed vertices.
    refine ⟨R.image fun v => (2 * v, 2 * v + 1), fun e he => ?_,
      Finset.card_image_le.trans hcard, isDirAcyclic_of_rank
        (f := splitRank R f (G.deleteVerts R).vertices.toFinset.card) fun a b hab => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
      exact List.mem_append_left _ (List.mem_map.2 ⟨v, hRV v hv, rfl⟩)
    · obtain ⟨⟨v, hv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩, hS⟩ := by
        rwa [dirAdj_deleteArcs, dirAdj_splitVertices] at hab
      · simp only [splitRank_even, splitRank_odd,
          show v ∉ R from fun h => hS (Finset.mem_image.2 ⟨v, h, rfl⟩), ↓reduceIte]
        omega
      · rw [splitRank_even, splitRank_odd]
        by_cases huR : u ∈ R
        · simp only [huR, ↓reduceIte]
          split <;> omega
        · have := hflt u (mem_deleteVerts_vertices.2 ⟨huv.1, huR⟩)
          by_cases hvR : v ∈ R
          · simp only [huR, hvR, ↓reduceIte]; omega
          · have := hf u v (dirAdj_deleteVerts.2 ⟨huv, huR, hvR⟩)
            simp only [huR, hvR, ↓reduceIte]; omega

/-- Splitting the vertices of a directed graph is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_splitVertices :
    ComputableInPolyTime splitVertices encGraph encGraph := by
  fun_prop [splitVertices]

/-- The vertex-splitting reduction is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_toFeedbackArcSet :
    ComputableInPolyTime toFeedbackArcSet encFeedbackVertexSet encFeedbackArcSet := by
  fun_prop [toFeedbackArcSet]

end FeedbackVertexSet

/-- `FeedbackVertexSet` reduces to `FeedbackArcSet` in polynomial time, by vertex splitting.
This extends Lawler and Karp's vertex splitting [Karp1972, pp. 98 and 100][Karp1972] to arbitrary
directed graphs. For loopless Vertex Cover inputs with budget at most the number of distinct
declared vertices, composing with `polyTimeReducible_VertexCover_FeedbackVertexSet` splits the
bidirected intermediate and keeps the budget. Above that budget range the composition splits
the fixed self-loop no-instance with budget zero. -/
theorem polyTimeReducible_FeedbackVertexSet_FeedbackArcSet :
    PolyTimeReducible encFeedbackVertexSet encFeedbackArcSet FeedbackVertexSet FeedbackArcSet :=
  ⟨FeedbackVertexSet.toFeedbackArcSet, FeedbackVertexSet.computableInPolyTime_toFeedbackArcSet,
    fun x => (FeedbackVertexSet.toFeedbackArcSet_mem_iff x).symm⟩

/-- `FeedbackArcSet` is `NP`-hard. -/
theorem FeedbackArcSet_npHard : NPHard encFeedbackArcSet FeedbackArcSet :=
  FeedbackVertexSet_npHard.trans polyTimeReducible_FeedbackVertexSet_FeedbackArcSet

/-- **Feedback arc set is NP-complete**, for directed graphs with the target in binary
[Karp1972]. -/
theorem FeedbackArcSet_npComplete : NPComplete encFeedbackArcSet FeedbackArcSet :=
  ⟨FeedbackArcSet.mem_NP, FeedbackArcSet_npHard⟩

end Cslib.Complexity
