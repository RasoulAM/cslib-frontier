/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Matching
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Perfect matchings across a tight cut

Contracting a shore identifies its vertices and deletes the resulting loops. Each surviving
edge retains its original unordered pair as its identity, so parallel edges remain distinct.
A perfect matching projects to the intersection of its edge set with the contraction's edge set
when it selects exactly one crossing edge for a nonempty shore. An empty shore only relabels
the vertices.
For a tight cut, a crossing edge belongs to an original perfect matching exactly when both
shore contractions have perfect matchings selecting that same edge. The union gives the
original matching and keeps all selected edge identities. For finite graphs this bijection
gives a product formula for the number of perfect matchings selecting a fixed crossing edge.
Projection and gluing also equate edge coverage of the original graph with edge coverage of
both contractions.
When the original graph is connected and edge-covered, both contractions are connected on
their actual vertex sets and edge-covered.

## Main definitions

* `contractShore` contracts a shore in a simple graph, producing a multigraph.
* `IsContractedPerfectMatching` requires the selected surviving edges to cover each vertex once.
* `IsTightCut` requires every original perfect matching to use exactly one crossing edge.

## Main results

* `contractShore_mem_edgeSet_iff` characterizes the original edges that survive.
* `contractShore_crossing_link` identifies the contracted endpoints of a crossing edge.
* `contractShore_inc_none_iff_mem_both` identifies incidence at the contracted vertex with
  survival in both contractions.
* `exists_edgePerfectMatching_contractShore_iff_residual` characterizes perfect matchings
  of one contraction that select a specified crossing edge.
* `isContractedPerfectMatching_inter_edgeSet` shows that the surviving matching edges form
  a perfect matching of the contraction under the conditional unique crossing hypothesis.
* `exists_perfectMatching_edgeSet_union_of_contractShore` glues two selected edge sets
  that share a crossing edge.
* `nonempty_perfectMatchingAdjEquiv_of_isTightCut` gives the fixed-edge correspondence
  between original perfect matchings and pairs of contracted perfect matchings.
* `exists_perfectMatching_adj_iff_of_isTightCut` characterizes which crossing edges belong
  to an original perfect matching.
* `edge_coverage_iff_of_isTightCut` relates coverage of every original edge by a perfect
  matching to coverage of every surviving edge on each side.
* `connected_edge_covered_contractShore_of_isTightCut` gives connectedness and edge coverage
  of both contractions from those properties of the original graph.

## References

Chapter 37 of [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003],
Vol. A (Springer, 2003), provides the background. The author's contents list the chapter at
p. 610 and the brick decomposition in §37.3 at p. 613. The chapter text was unavailable
during the fixed-edge development. The fixed-edge result is an independent proof for simple
input graphs and applies without a matching-covered hypothesis. The projection is independently
derived using the edge retention convention of §37.1 (printed pp. 609–610), as is the
edge-coverage equivalence for simple input graphs. The preservation of connectivity and
edge coverage corresponds to the observation in the proof of Corollary 37.2a (printed p. 611)
for a finite connected matching-covered graph and a nontrivial tight cut.

The fixed-edge bijection uses the projection and gluing correspondence in the proof
of Proposition 1.8 of [Beckenbach, Hatzel, and Wiederrecht][BeckenbachHatzelWiederrecht2019]
(arXiv:1812.05461v3, §1.2, printed pp. 6–7). It specializes the edge model to simple graphs
and extends the ambient setting to arbitrary vertex types without a matching-covered hypothesis.
-/

public section

open SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}

private theorem map_verts_eq {T : Set V} {N : (G.induce T).Subgraph}
    (hN : N.IsSpanning) : (N.map (Hom.comap Subtype.val G)).verts = T := by
  change Set.image Subtype.val N.verts = T
  rw [hN.verts_eq_univ, Set.image_univ, Subtype.range_coe]

open Classical in
private noncomputable abbrev collapse (S : Set V) (x : V) : Option {x // x ∉ S} :=
  if hx : x ∉ S then some ⟨x, hx⟩ else none

/-- Collapse the shore `S` to `none`, retaining each vertex outside `S` as `some x`.
Delete loops and keep the original edge identities of all surviving edges. The collapsed
vertex is present exactly when the shore is nonempty. -/
noncomputable def contractShore (G : SimpleGraph V) (S : Set V) :
    Graph (Option {x // x ∉ S}) (Sym2 V) :=
  ((Graph.ofSimpleGraph G).map (collapse S)).restrict {e | ¬ (Sym2.map (collapse S) e).IsDiag}

/-- The selected original edges survive the shore contraction and cover each contracted
vertex by exactly one edge. -/
@[expose] def IsContractedPerfectMatching
    (G : SimpleGraph V) (S : Set V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ (contractShore G S).edgeSet ∧
    ∀ x ∈ (contractShore G S).vertexSet, ∃! e, e ∈ F ∧ (contractShore G S).Inc e x

/-- Every perfect matching of `G` uses exactly one edge crossing the shore `S`.
This condition holds vacuously when `G` has no perfect matching. When one exists, both
shores are nonempty. Singleton shores are allowed. -/
@[expose] def IsTightCut (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ M : G.Subgraph, M.IsPerfectMatching →
    ∃! e : Sym2 V, ∃ x ∈ S, ∃ y ∉ S, M.Adj x y ∧ e = s(x, y)

/-- An original edge survives contraction exactly when at least one endpoint is outside
the contracted shore. -/
theorem contractShore_mem_edgeSet_iff (a b : V) :
    s(a, b) ∈ (contractShore G S).edgeSet ↔ G.Adj a b ∧ (a ∉ S ∨ b ∉ S) := by
  change (s(a, b) ∈ G.edgeSet ∧ ¬ (Sym2.map (collapse S) s(a, b)).IsDiag) ↔ _
  rw [SimpleGraph.mem_edgeSet, Sym2.map_mk, Sym2.mk_isDiag_iff]
  refine and_congr_right fun hab => ?_
  by_cases ha : a ∉ S <;> by_cases hb : b ∉ S
  · simp [collapse, ha, hb, hab.ne]
  · simp [collapse, ha, hb]
  · simp [collapse, ha, hb]
  · simp [collapse, ha, hb]

private theorem contractShore_inc_mk (w : Option {x // x ∉ S}) (a b : V) :
    (contractShore G S).Inc s(a, b) w ↔
      G.Adj a b ∧ collapse S a ≠ collapse S b ∧
        (w = collapse S a ∨ w = collapse S b) := by
  have hinc (z : V) : (Graph.ofSimpleGraph G).Inc s(a, b) z ↔
      (z = a ∨ z = b) ∧ G.Adj a b := by
    rw [← Sym2.mem_iff, Sym2.mem_iff_exists]
    simp only [Graph.Inc, Graph.ofSimpleGraph_isLink, SimpleGraph.mem_edgeSet, exists_and_right]
  change (((Graph.ofSimpleGraph G).map (collapse S)).restrict
    {e | ¬ (Sym2.map (collapse S) e).IsDiag}).Inc s(a, b) w ↔ _
  simp only [Graph.restrict_inc, Graph.map_inc, hinc, Sym2.map_mk, Set.mem_ofPred_eq,
    Sym2.mk_isDiag_iff, or_and_right, exists_or, and_assoc, exists_eq_left]
  tauto

/-- Incidence at an exterior vertex is exactly original incidence with the same edge identity. -/
private theorem contractShore_inc_some (x : {x // x ∉ S}) (e : Sym2 V) :
    (contractShore G S).Inc e (some x) ↔ ∃ y, G.Adj x.val y ∧ e = s(x.val, y) := by
  have hcollapse (a : V) : some x = collapse S a ↔ x.val = a := by
    by_cases ha : a ∉ S
    · simp [collapse, ha, Subtype.ext_iff]
    · simp [collapse, ha, show x.val ≠ a from fun h => ha (h ▸ x.property)]
  induction e using Sym2.ind with
  | _ a b =>
    constructor
    · intro hi
      rw [contractShore_inc_mk, hcollapse, hcollapse] at hi
      rcases hi with ⟨hab, _, h | h⟩
      · exact ⟨b, h ▸ hab, by rw [h]⟩
      · exact ⟨a, h ▸ hab.symm, by rw [h, Sym2.eq_swap]⟩
    · rintro ⟨y, hadj, he⟩
      rw [he, contractShore_inc_mk]
      have hx := (hcollapse _).mpr rfl
      exact ⟨hadj, fun h => hadj.ne ((hcollapse y).mp (hx.trans h)), Or.inl hx⟩

private theorem contractShore_isLink_of_collapse_ne (huv : G.Adj u v)
    (hne : collapse S u ≠ collapse S v) :
    (contractShore G S).IsLink s(u, v) (collapse S u) (collapse S v) := by
  have hlink : (Graph.ofSimpleGraph G).IsLink s(u, v) u v :=
    ⟨rfl, (SimpleGraph.mem_edgeSet (G := G)).mpr huv⟩
  refine ⟨?_, hlink.map (collapse S)⟩
  change ¬ (Sym2.map (collapse S) s(u, v)).IsDiag
  rwa [Sym2.map_mk, Sym2.mk_isDiag_iff]

/-- A crossing edge keeps its original identity and links the collapsed vertex to its
original exterior endpoint. -/
theorem contractShore_crossing_link (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v) :
    (contractShore G S).IsLink s(u, v) none (some ⟨v, hv⟩) := by
  have hu' : collapse S u = none := by simp [collapse, hu]
  have hv' : collapse S v = some ⟨v, hv⟩ := by simp [collapse, hv]
  have hne : collapse S u ≠ collapse S v := by
    rw [hu', hv']
    intro h
    cases h
  simpa only [hu', hv'] using contractShore_isLink_of_collapse_ne huv hne

/-- Every exterior vertex is present in the contraction. -/
private theorem contractShore_some_mem (x : {x // x ∉ S}) :
    some x ∈ (contractShore G S).vertexSet := by
  change some x ∈ collapse S '' Set.univ
  exact ⟨x.val, Set.mem_univ _, by simp [collapse, x.property]⟩

/-- The contracted vertex is present exactly when the shore contains a vertex. -/
theorem contractShore_none_mem_iff : none ∈ (contractShore G S).vertexSet ↔ S.Nonempty := by
  change none ∈ collapse S '' Set.univ ↔ S.Nonempty
  constructor
  · rintro ⟨x, -, hx⟩
    refine ⟨x, ?_⟩
    by_contra h
    simp [collapse, h] at hx
  · rintro ⟨x, hx⟩
    exact ⟨x, Set.mem_univ _, by simp [collapse, hx]⟩

/-- The edges incident to the collapsed vertex are precisely the original crossing edges. -/
theorem contractShore_inc_none (e : Sym2 V) :
    (contractShore G S).Inc e none ↔
      ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ e = s(x, y) := by
  constructor
  · induction e using Sym2.ind with
    | _ a b =>
      intro hi
      obtain ⟨hab, hne, ha | hb⟩ := (contractShore_inc_mk none a b).mp hi
      · by_cases haS : a ∈ S
        · refine ⟨a, haS, b, fun hbS => hne ?_, hab, rfl⟩
          simp [collapse, haS, hbS]
        · simp [collapse, haS] at ha
      · by_cases hbS : b ∈ S
        · refine ⟨b, hbS, a, fun haS => hne ?_, hab.symm, Sym2.eq_swap⟩
          simp [collapse, haS, hbS]
        · simp [collapse, hbS] at hb
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact (contractShore_crossing_link hx hy hxy).inc_left

/-- An edge is incident to the contracted vertex exactly when it survives both shore
contractions. -/
theorem contractShore_inc_none_iff_mem_both {e : Sym2 V} :
    (contractShore G S).Inc e none ↔
      e ∈ (contractShore G S).edgeSet ∧ e ∈ (contractShore G Sᶜ).edgeSet := by
  rw [contractShore_inc_none]
  constructor
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨(contractShore_mem_edgeSet_iff a b).mpr ⟨hab, Or.inr hb⟩,
      (contractShore_mem_edgeSet_iff a b).mpr ⟨hab, Or.inl (not_not.mpr ha)⟩⟩
  · induction e using Sym2.ind with
    | _ a b =>
      rintro ⟨he, he'⟩
      have ⟨hab, hout⟩ := (contractShore_mem_edgeSet_iff a b).mp he
      have hin := ((contractShore_mem_edgeSet_iff a b).mp he').2
      by_cases ha : a ∈ S
      · exact ⟨a, ha, b, hout.resolve_left (not_not.mpr ha), hab, rfl⟩
      · exact ⟨b, not_not.mp (hin.resolve_left (not_not.mpr ha)), a, ha, hab.symm, Sym2.eq_swap⟩

/-- The surviving edges of a perfect matching form a perfect matching of the shore contraction
if the matching selects exactly one crossing edge whenever the shore is nonempty.
An empty shore only relabels vertices by `some`. For a nonempty full shore the crossing
hypothesis is impossible. -/
theorem isContractedPerfectMatching_inter_edgeSet {M : G.Subgraph}
    (hM : M.IsPerfectMatching)
    (hcross : S.Nonempty → ∃! e : Sym2 V, ∃ x ∈ S, ∃ y ∉ S, M.Adj x y ∧ e = s(x, y)) :
    IsContractedPerfectMatching G S (M.edgeSet ∩ (contractShore G S).edgeSet) := by
  refine ⟨Set.inter_subset_right, fun w hw => ?_⟩
  cases w with
  | none =>
    obtain ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, huniq⟩ := hcross (contractShore_none_mem_iff.mp hw)
    have hi := (contractShore_crossing_link hx hy (M.adj_sub hxy)).inc_left
    refine ⟨s(x, y), ⟨⟨Subgraph.mem_edgeSet.mpr hxy, hi.edge_mem⟩, hi⟩, ?_⟩
    intro e he
    obtain ⟨a, ha, b, hb, _, rfl⟩ := (contractShore_inc_none e).mp he.2
    exact huniq _ ⟨a, ha, b, hb, Subgraph.mem_edgeSet.mp he.1.1, rfl⟩
  | some x =>
    obtain ⟨y, hxy, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM x.val
    have hi := (contractShore_inc_some x _).mpr ⟨y, M.adj_sub hxy, rfl⟩
    refine ⟨s(x.val, y), ⟨⟨Subgraph.mem_edgeSet.mpr hxy, hi.edge_mem⟩, hi⟩, ?_⟩
    intro e he
    obtain ⟨z, _, rfl⟩ := (contractShore_inc_some x e).mp he.2
    rw [huniq z (Subgraph.mem_edgeSet.mp he.1.1)]

private theorem existsUnique_partner_of_contractShore {F : Set (Sym2 V)}
    (hF : IsContractedPerfectMatching G S F) {x : V} (hx : x ∉ S) :
    ∃! y, G.Adj x y ∧ s(x, y) ∈ F := by
  obtain ⟨e, hsel, huniq⟩ := hF.2 _ (contractShore_some_mem ⟨x, hx⟩)
  obtain ⟨y, hxy, rfl⟩ := (contractShore_inc_some ⟨x, hx⟩ _).mp hsel.2
  exact ⟨y, ⟨hxy, hsel.1⟩, fun z hz => Sym2.congr_right.mp
    (huniq _ ⟨hz.2, (contractShore_inc_some ⟨x, hx⟩ _).mpr ⟨z, hz.1, rfl⟩⟩)⟩

private theorem exists_residual_of_contractShore
    (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v) {F : Set (Sym2 V)}
    (hF : IsContractedPerfectMatching G S F) (he : s(u, v) ∈ F) :
    ∃ N : (G.induce (Sᶜ \ {v})).Subgraph, N.IsPerfectMatching := by
  let T := Sᶜ \ {v}
  have hlink := contractShore_crossing_link hu hv huv
  let N : (G.induce T).Subgraph :=
    (G.induce T).toSubgraph (G.induce T ⊓ (fromEdgeSet F).comap Subtype.val) inf_le_left
  have hNadj (x y : T) : N.Adj x y ↔ G.Adj x.val y.val ∧ s(x.val, y.val) ∈ F := by
    change (G.Adj x.val y.val ∧ (fromEdgeSet F).Adj x.val y.val) ↔ _
    rw [fromEdgeSet_adj]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1.ne⟩⟩
  refine ⟨N, Subgraph.isPerfectMatching_iff.mpr fun x => ?_⟩
  obtain ⟨y, ⟨hxy, hsel⟩, huniq⟩ := existsUnique_partner_of_contractShore hF x.property.1
  have hne : s(x.val, y) ≠ s(u, v) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact x.property.1 (hx ▸ hu)
    · exact x.property.2 hx
  have hy : y ∉ S := by
    intro hy
    have hi : (contractShore G S).Inc s(x.val, y) none :=
      (contractShore_crossing_link hy x.property.1 hxy.symm).inc_left |> (Sym2.eq_swap ▸ ·)
    have h := (hF.2 _ hlink.left_mem).unique ⟨hsel, hi⟩ ⟨he, hlink.inc_left⟩
    exact hne h
  have hyv : y ≠ v := by
    intro hyv
    have hi : (contractShore G S).Inc s(x.val, y) (some ⟨v, hv⟩) :=
      (contractShore_inc_some _ _).mpr ⟨x.val, (hyv ▸ hxy).symm, by rw [hyv, Sym2.eq_swap]⟩
    have h := (hF.2 _ hlink.right_mem).unique ⟨hsel, hi⟩ ⟨he, hlink.inc_right⟩
    exact hne h
  exact ⟨⟨y, hy, hyv⟩, (hNadj _ _).mpr ⟨hxy, hsel⟩,
    fun z hz => Subtype.ext (huniq z.val ((hNadj _ _).mp hz))⟩

private theorem exists_contractShore_of_residual
    (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v)
    (N : (G.induce (Sᶜ \ {v})).Subgraph) (hN : N.IsPerfectMatching) :
    ∃ F, IsContractedPerfectMatching G S F ∧ s(u, v) ∈ F := by
  let T := Sᶜ \ {v}
  have hlink := contractShore_crossing_link hu hv huv
  let N' := N.map (Hom.comap Subtype.val G)
  have hverts : N'.verts = T := map_verts_eq hN.2
  have hadj {a b : V} (hab : N'.Adj a b) : a ∈ T ∧ b ∈ T :=
    ⟨hverts ▸ hab.fst_mem, hverts ▸ hab.snd_mem⟩
  refine ⟨insert s(u, v) N'.edgeSet, ⟨?_, ?_⟩, Set.mem_insert_self _ _⟩
  · intro e he'
    rcases Set.mem_insert_iff.mp he' with rfl | he'
    · exact hlink.edge_mem
    induction e using Sym2.ind with
    | _ a b =>
      have hab := Subgraph.mem_edgeSet.mp he'
      exact ((contractShore_inc_some (S := S) ⟨a, (hadj hab).1.1⟩ _).mpr
        ⟨b, N'.adj_sub hab, rfl⟩).edge_mem
  · intro w _
    cases w with
    | none =>
      refine ⟨s(u, v), ⟨Set.mem_insert_self _ _, hlink.inc_left⟩, ?_⟩
      intro e h
      rcases Set.mem_insert_iff.mp h.1 with he' | he'
      · exact he'
      induction e using Sym2.ind with
      | _ a b =>
        have ⟨ha, hb⟩ := hadj (Subgraph.mem_edgeSet.mp he')
        have hi := ((contractShore_inc_mk _ _ _).mp h.2).2.2
        have ha' : a ∉ S := ha.1
        have hb' : b ∉ S := hb.1
        simp [collapse, ha', hb'] at hi
    | some x =>
      by_cases hx : x.val = v
      · have heq : x = ⟨v, hv⟩ := Subtype.ext hx
        subst x
        refine ⟨s(u, v), ⟨Set.mem_insert_self _ _, hlink.inc_right⟩, ?_⟩
        intro e h
        rcases Set.mem_insert_iff.mp h.1 with he' | he'
        · exact he'
        obtain ⟨y, _, rfl⟩ := (contractShore_inc_some _ _).mp h.2
        exact ((hadj (Subgraph.mem_edgeSet.mp he')).1.2 rfl).elim
      · have hxT : x.val ∈ T := ⟨x.property, hx⟩
        have hmatch := hN.1.map (Hom.comap Subtype.val G) Subtype.val_injective
        obtain ⟨y, hy, huniq⟩ := hmatch (hverts ▸ hxT)
        refine ⟨s(x.val, y), ⟨Set.mem_insert_of_mem _ (Subgraph.mem_edgeSet.mpr hy),
          (contractShore_inc_some _ _).mpr ⟨y, N'.adj_sub hy, rfl⟩⟩, ?_⟩
        intro e h
        obtain ⟨z, _, rfl⟩ := (contractShore_inc_some _ _).mp h.2
        rcases Set.mem_insert_iff.mp h.1 with he' | he'
        · rcases Sym2.eq_iff.mp he' with ⟨he', _⟩ | ⟨he', _⟩
          · exact (x.property (he' ▸ hu)).elim
          · exact (hx he').elim
        · rw [huniq z (Subgraph.mem_edgeSet.mp he')]

/-- A perfect matching of the contraction selecting `s(u, v)` exists exactly when the
exterior induced graph with `v` removed has a perfect matching. -/
theorem exists_edgePerfectMatching_contractShore_iff_residual
    (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v) :
    (∃ F, IsContractedPerfectMatching G S F ∧ s(u, v) ∈ F) ↔
    (∃ N : (G.induce (Sᶜ \ {v})).Subgraph, N.IsPerfectMatching) :=
  ⟨fun ⟨_, hF, he⟩ => exists_residual_of_contractShore hu hv huv hF he,
    fun ⟨N, hN⟩ => exists_contractShore_of_residual hu hv huv N hN⟩

/-- Every surviving edge ID belongs to the original graph. -/
theorem contractShore_edgeSet_subset : (contractShore G S).edgeSet ⊆ G.edgeSet :=
  fun _ he => (show _ ∈ G.edgeSet ∧ _ from he).1

/-- The two complementary shore contractions together retain every original edge ID. -/
theorem union_contractShore_edgeSet_compl :
    (contractShore G S).edgeSet ∪ (contractShore G Sᶜ).edgeSet = G.edgeSet := by
  refine le_antisymm (Set.union_subset contractShore_edgeSet_subset contractShore_edgeSet_subset) ?_
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    by_cases ha : a ∈ S
    · exact Or.inr ((contractShore_mem_edgeSet_iff a b).mpr ⟨he, Or.inl (not_not.mpr ha)⟩)
    · exact Or.inl ((contractShore_mem_edgeSet_iff a b).mpr ⟨he, Or.inl ha⟩)

/-- A set of graph edges forms a perfect matching if every vertex has exactly one
partner along an edge of the set. -/
theorem exists_perfectMatching_of_edgeSet {F : Set (Sym2 V)}
    (hF : F ⊆ G.edgeSet) (hpartner : ∀ x, ∃! y, s(x, y) ∈ F) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.edgeSet = F := by
  have hle : fromEdgeSet F ≤ G := (fromEdgeSet_le (G := G)).mpr (Set.sdiff_subset.trans hF)
  refine ⟨G.toSubgraph (fromEdgeSet F) hle, Subgraph.isPerfectMatching_iff.mpr fun x => ?_, ?_⟩
  · refine (existsUnique_congr fun y => ?_).mp (hpartner x)
    change s(x, y) ∈ F ↔ (fromEdgeSet F).Adj x y
    rw [fromEdgeSet_adj]
    exact (and_iff_left_of_imp fun h => ((SimpleGraph.mem_edgeSet (G := G)).mp (hF h)).ne).symm
  · change (fromEdgeSet F).edgeSet = F
    exact (edgeSet_fromEdgeSet F).trans (G.disjoint_edgeSet_diagSet.mono_left hF).sdiff_eq_left

private theorem existsUnique_partner_of_union {L R : Set (Sym2 V)} {p : Sym2 V}
    (hL : IsContractedPerfectMatching G Sᶜ L) (hR : IsContractedPerfectMatching G S R)
    (hpL : (contractShore G Sᶜ).Inc p none) (hpR : p ∈ R) (hp : p ∈ L)
    {x : V} (hx : x ∉ S) :
    ∃! y, G.Adj x y ∧ s(x, y) ∈ L ∪ R := by
  refine (existsUnique_congr fun y => and_congr_right fun hxy => ?_).mp
    (existsUnique_partner_of_contractShore hR hx)
  refine ⟨Or.inr, fun h => h.elim (fun hxyL => ?_) id⟩
  have hsurvives : s(x, y) ∈ (contractShore G S).edgeSet :=
    (contractShore_mem_edgeSet_iff x y).mpr ⟨hxy, Or.inl hx⟩
  have hi := (contractShore_inc_none_iff_mem_both (S := Sᶜ)).mpr
    ⟨hL.1 hxyL, by rwa [compl_compl]⟩
  have he := (hL.2 none hpL.vertex_mem).unique ⟨hxyL, hi⟩ ⟨hp, hpL⟩
  exact he.symm ▸ hpR

/-- Perfect matchings of the two shore contractions sharing an original edge glue to an
original perfect matching with their union as its edge set. The common edge crosses the cut
because it survives both contractions. -/
theorem exists_perfectMatching_edgeSet_union_of_contractShore {L R : Set (Sym2 V)}
    (hL : IsContractedPerfectMatching G Sᶜ L) (hR : IsContractedPerfectMatching G S R)
    {p : Sym2 V} (hpL : p ∈ L) (hpR : p ∈ R) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.edgeSet = L ∪ R := by
  have hsub : L ∪ R ⊆ G.edgeSet := Set.union_subset
    (hL.1.trans contractShore_edgeSet_subset) (hR.1.trans contractShore_edgeSet_subset)
  apply exists_perfectMatching_of_edgeSet hsub
  intro x
  refine (existsUnique_congr fun y => and_iff_right_of_imp fun he =>
    (SimpleGraph.mem_edgeSet (G := G)).mp (hsub he)).mp ?_
  have hR' : IsContractedPerfectMatching G Sᶜᶜ R := by rwa [compl_compl]
  by_cases hx : x ∈ S
  · have hinc : (contractShore G S).Inc p none :=
      contractShore_inc_none_iff_mem_both.mpr ⟨hR.1 hpR, hL.1 hpL⟩
    have hi : (contractShore G Sᶜᶜ).Inc p none := by rwa [compl_compl]
    rw [Set.union_comm]
    exact existsUnique_partner_of_union hR' hL hi hpL hpR (not_not.mpr hx)
  · exact existsUnique_partner_of_union hL hR
      (contractShore_inc_none_iff_mem_both.mpr ⟨hL.1 hpL, hR'.1 hpR⟩)
      hpR hpL hx

/-- The complement of a tight shore is tight. -/
theorem isTightCut_compl (hS : IsTightCut G S) : IsTightCut G Sᶜ := by
  intro M hM
  refine (existsUnique_congr fun e => ?_).mp (hS M hM)
  simp only [Set.mem_compl_iff, not_not]
  constructor <;> rintro ⟨x, hx, y, hy, hxy, rfl⟩ <;>
    exact ⟨y, hy, x, hx, hxy.symm, Sym2.eq_swap⟩

/-- If a set of surviving edges shares an edge with a perfect matching on the opposite
contraction, restricting their union to this contraction recovers the given set. -/
theorem union_inter_contractShore_edgeSet {F H : Set (Sym2 V)}
    (hF : F ⊆ (contractShore G S).edgeSet) (hH : IsContractedPerfectMatching G Sᶜ H)
    {p : Sym2 V} (hpF : p ∈ F) (hpH : p ∈ H) :
    (F ∪ H) ∩ (contractShore G S).edgeSet = F := by
  -- An edge of the other matching that survives here uses its contracted vertex.
  have hInc {e : Sym2 V} (heH : e ∈ H) (he : e ∈ (contractShore G S).edgeSet) :=
    (contractShore_inc_none_iff_mem_both (S := Sᶜ)).mpr ⟨hH.1 heH, by rwa [compl_compl]⟩
  have hpInc := hInc hpH (hF hpF)
  refine le_antisymm (fun e he => ?_) (fun e he => ⟨Or.inl he, hF he⟩)
  rcases he.1 with heF | heH
  · exact heF
  · have heq := (hH.2 none hpInc.vertex_mem).unique ⟨heH, hInc heH he.2⟩ ⟨hpH, hpInc⟩
    exact heq.symm ▸ hpF

/-- For a fixed crossing pair of a tight cut, original perfect matchings containing the pair
are equivalent to pairs of contracted perfect matchings selecting the same original edge ID.
This uses the projection and gluing correspondence in the proof of Proposition 1.8 of
[Beckenbach, Hatzel, and Wiederrecht][BeckenbachHatzelWiederrecht2019]. It specializes the edge
model to simple graphs and extends the ambient setting to arbitrary vertex types without a
matching-covered hypothesis. -/
theorem nonempty_perfectMatchingAdjEquiv_of_isTightCut
    (hS : IsTightCut G S) (hu : u ∈ S) (hv : v ∉ S) :
    Nonempty ({M : G.Subgraph // M.IsPerfectMatching ∧ M.Adj u v} ≃
      {L : Set (Sym2 V) // IsContractedPerfectMatching G Sᶜ L ∧ s(u, v) ∈ L} ×
      {R : Set (Sym2 V) // IsContractedPerfectMatching G S R ∧ s(u, v) ∈ R}) := by
  let project {T : Set V} (ht : IsTightCut G T) (h : u ∉ T ∨ v ∉ T)
      (M : {M : G.Subgraph // M.IsPerfectMatching ∧ M.Adj u v}) :
      {F : Set (Sym2 V) // IsContractedPerfectMatching G T F ∧ s(u, v) ∈ F} :=
    ⟨M.val.edgeSet ∩ (contractShore G T).edgeSet,
      isContractedPerfectMatching_inter_edgeSet M.property.1 (fun _ => ht _ M.property.1),
      Subgraph.mem_edgeSet.mpr M.property.2,
      (contractShore_mem_edgeSet_iff u v).mpr ⟨M.val.adj_sub M.property.2, h⟩⟩
  have glue (L : {L : Set (Sym2 V) // IsContractedPerfectMatching G Sᶜ L ∧ s(u, v) ∈ L})
      (R : {R : Set (Sym2 V) // IsContractedPerfectMatching G S R ∧ s(u, v) ∈ R}) :
      ∃ M : {M : G.Subgraph // M.IsPerfectMatching ∧ M.Adj u v},
        M.val.edgeSet = L.val ∪ R.val := by
    obtain ⟨M, hM, hMe⟩ := exists_perfectMatching_edgeSet_union_of_contractShore
      L.property.1 R.property.1 L.property.2 R.property.2
    exact ⟨⟨M, hM, Subgraph.mem_edgeSet.mp (hMe.symm ▸ Or.inl L.property.2)⟩, hMe⟩
  refine ⟨⟨fun M => ⟨project (isTightCut_compl hS) (Or.inl (not_not.mpr hu)) M,
    project hS (Or.inr hv) M⟩, fun ⟨L, R⟩ => (glue L R).choose, ?_, ?_⟩⟩
  · intro M
    let L := project (isTightCut_compl hS) (Or.inl (not_not.mpr hu)) M
    let R := project hS (Or.inr hv) M
    apply Subtype.ext
    refine Subgraph.IsMatching.injOn_edgeSet (glue L R).choose.property.1.1 M.property.1.1 ?_
    change (glue L R).choose.val.edgeSet = M.val.edgeSet
    rw [(glue L R).choose_spec, Set.union_comm, ← Set.inter_union_distrib_left,
      union_contractShore_edgeSet_compl, Set.inter_eq_left.mpr M.val.edgeSet_subset]
  · rintro ⟨L, R⟩
    apply Prod.ext <;> apply Subtype.ext
    · change (glue L R).choose.val.edgeSet ∩ (contractShore G Sᶜ).edgeSet = L.val
      have hR : IsContractedPerfectMatching G Sᶜᶜ R.val := by
        simpa only [compl_compl] using R.property.1
      rw [(glue L R).choose_spec]
      exact union_inter_contractShore_edgeSet L.property.1.1 hR L.property.2 R.property.2
    · change (glue L R).choose.val.edgeSet ∩ (contractShore G S).edgeSet = R.val
      rw [(glue L R).choose_spec, Set.union_comm]
      exact union_inter_contractShore_edgeSet R.property.1.1 L.property.1 R.property.2 L.property.2

/-- Across a tight cut, a crossing pair belongs to some original perfect matching exactly
when each shore contraction admits a perfect matching selecting the same original edge.
The endpoint memberships ensure both shores are nonempty. Either side implies adjacency
of the pair in `G` and existence of a perfect matching of `G`. -/
theorem exists_perfectMatching_adj_iff_of_isTightCut
    (hS : IsTightCut G S) (hu : u ∈ S) (hv : v ∉ S) :
    (∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.Adj u v) ↔
      (∃ L, IsContractedPerfectMatching G Sᶜ L ∧ s(u, v) ∈ L) ∧
      (∃ R, IsContractedPerfectMatching G S R ∧ s(u, v) ∈ R) := by
  obtain ⟨e⟩ := nonempty_perfectMatchingAdjEquiv_of_isTightCut hS hu hv
  simpa only [nonempty_subtype, nonempty_prod] using e.nonempty_congr

/-- The fixed-edge count is the product of the counts on the two shore contractions,
with the same original crossing edge selected in both factors. This is a derived consequence
of the projection and gluing bijection. For finite vertex types, all three subtypes are finite.
The identity also holds with the usual totalized `Nat.card` on arbitrary vertex types. -/
private theorem card_perfectMatching_adj_of_isTightCut
    (hS : IsTightCut G S) (hu : u ∈ S) (hv : v ∉ S) :
    Nat.card {M : G.Subgraph // M.IsPerfectMatching ∧ M.Adj u v} =
      Nat.card {L : Set (Sym2 V) // IsContractedPerfectMatching G Sᶜ L ∧ s(u, v) ∈ L} *
      Nat.card {R : Set (Sym2 V) // IsContractedPerfectMatching G S R ∧ s(u, v) ∈ R} := by
  obtain ⟨e⟩ := nonempty_perfectMatchingAdjEquiv_of_isTightCut hS hu hv
  rw [Nat.card_congr e, Nat.card_prod]

private theorem exists_perfectMatching_of_empty_shore {F : Set (Sym2 V)}
    (hF : IsContractedPerfectMatching G ∅ F) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.edgeSet = F := by
  have hsub : F ⊆ G.edgeSet := hF.1.trans contractShore_edgeSet_subset
  apply exists_perfectMatching_of_edgeSet hsub
  intro x
  exact (existsUnique_congr fun y => and_iff_right_of_imp fun he =>
    (SimpleGraph.mem_edgeSet (G := G)).mp (hsub he)).mp
    (existsUnique_partner_of_contractShore hF (Set.notMem_empty x))

private theorem exists_perfectMatching_of_surviving_edge {R : Set (Sym2 V)} {e : Sym2 V}
    (hR : IsContractedPerfectMatching G S R) (heR : e ∈ R)
    (hcover : ∀ p ∈ (contractShore G Sᶜ).edgeSet,
      ∃ L, IsContractedPerfectMatching G Sᶜ L ∧ p ∈ L) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · obtain ⟨M, hM, hMe⟩ := exists_perfectMatching_of_empty_shore hR
    exact ⟨M, hM, hMe.symm ▸ heR⟩
  obtain ⟨p, ⟨hpR, hpInc⟩, _⟩ := hR.2 none (contractShore_none_mem_iff.mpr hS)
  obtain ⟨L, hL, hpL⟩ := hcover p (contractShore_inc_none_iff_mem_both.mp hpInc).2
  obtain ⟨M, hM, hMe⟩ := exists_perfectMatching_edgeSet_union_of_contractShore hL hR hpL hpR
  exact ⟨M, hM, hMe.symm ▸ Or.inr heR⟩

/-- For a tight cut, every original edge belongs to some perfect matching if and only if,
in each shore contraction, every surviving edge belongs to some contracted perfect matching.
For an empty shore, its contraction relabels the original graph and the opposite contraction
has no surviving edges. This equivalence is derived using the edge convention in [Schrijver2003],
§37.1 (pp. 609–610). -/
theorem edge_coverage_iff_of_isTightCut (hS : IsTightCut G S) :
    (∀ e ∈ G.edgeSet, ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet) ↔
      (∀ e ∈ (contractShore G S).edgeSet,
        ∃ F, IsContractedPerfectMatching G S F ∧ e ∈ F) ∧
      (∀ e ∈ (contractShore G Sᶜ).edgeSet,
        ∃ F, IsContractedPerfectMatching G Sᶜ F ∧ e ∈ F) := by
  constructor
  · intro hcover
    have project {T : Set V} (ht : IsTightCut G T) (e) (he : e ∈ (contractShore G T).edgeSet) :
        ∃ F, IsContractedPerfectMatching G T F ∧ e ∈ F := by
      obtain ⟨M, hM, heM⟩ := hcover e (contractShore_edgeSet_subset he)
      exact ⟨_, isContractedPerfectMatching_inter_edgeSet hM (fun _ => ht M hM), heM, he⟩
    exact ⟨project hS, project (isTightCut_compl hS)⟩
  · rintro ⟨hcover, hcover'⟩ e he
    rw [← union_contractShore_edgeSet_compl (S := S)] at he
    rcases he with he | he
    · obtain ⟨F, hF, heF⟩ := hcover e he
      exact exists_perfectMatching_of_surviving_edge hF heF hcover'
    · obtain ⟨F, hF, heF⟩ := hcover' e he
      have hcover'' : ∀ p ∈ (contractShore G Sᶜᶜ).edgeSet,
          ∃ L, IsContractedPerfectMatching G Sᶜᶜ L ∧ p ∈ L :=
        Eq.mp (congrArg (fun T : Set V => ∀ p ∈ (contractShore G T).edgeSet,
          ∃ L, IsContractedPerfectMatching G T L ∧ p ∈ L) (compl_compl S).symm) hcover
      exact exists_perfectMatching_of_surviving_edge (S := Sᶜ) hF heF hcover''

private theorem connected_contractShore (hG : G.Connected) :
    (contractShore G S).toSimpleGraph.Connected := by
  let f : V → (contractShore G S).vertexSet := fun x => ⟨collapse S x, ⟨x, Set.mem_univ _, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, x, _, rfl⟩
    exact ⟨x, rfl⟩
  refine { preconnected := ?_, nonempty := hG.nonempty.map f }
  intro a b
  obtain ⟨a, rfl⟩ := hf a
  obtain ⟨b, rfl⟩ := hf b
  refine (hG a b).map_of_adj_reachable f ?_
  intro x y hxy
  by_cases h : collapse S x = collapse S y
  · have hfxy : f x = f y := Subtype.ext h
    exact hfxy ▸ .rfl
  · exact SimpleGraph.Adj.reachable (G := (contractShore G S).toSimpleGraph)
      ⟨fun hxy' => h (congrArg Subtype.val hxy'), s(x, y),
        contractShore_isLink_of_collapse_ne hxy h⟩

/-- Both contractions of a tight cut in a connected graph with every edge in a perfect
matching are connected on their actual vertex sets, and each surviving edge belongs to
a contracted perfect matching. This is the preservation observation in the proof of
[Schrijver2003], Corollary 37.2a (printed p. 611), for simple input. The multigraph
contractions keep parallel edge identities. For a connected edgeless graph each
contraction has one vertex and edge coverage is vacuous. -/
theorem connected_edge_covered_contractShore_of_isTightCut (hG : G.Connected)
    (hcover : ∀ e ∈ G.edgeSet, ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet)
    (hS : IsTightCut G S) :
    ((contractShore G S).toSimpleGraph.Connected ∧
      (∀ e ∈ (contractShore G S).edgeSet,
        ∃ F, IsContractedPerfectMatching G S F ∧ e ∈ F)) ∧
    ((contractShore G Sᶜ).toSimpleGraph.Connected ∧
      (∀ e ∈ (contractShore G Sᶜ).edgeSet,
        ∃ F, IsContractedPerfectMatching G Sᶜ F ∧ e ∈ F)) := by
  obtain ⟨hleft, hright⟩ := (edge_coverage_iff_of_isTightCut hS).mp hcover
  exact ⟨⟨connected_contractShore hG, hleft⟩, ⟨connected_contractShore hG, hright⟩⟩

/-- Every perfect matching crosses a singleton shore at the unique edge incident to its vertex. -/
theorem singleton_isTightCut (G : SimpleGraph V) (x : V) :
    IsTightCut G {x} := by
  intro M hM
  obtain ⟨y, hxy, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM x
  refine ⟨s(x, y), ⟨x, rfl, y, (M.adj_sub hxy).ne.symm, hxy, rfl⟩, ?_⟩
  rintro e ⟨a, ha, b, _, hab, rfl⟩
  have ha' : a = x := ha
  subst a
  rw [huniq b hab]

private theorem exists_perfectMatching_of_finset (F : Finset (Sym2 V))
    (hF : ∀ a b, s(a, b) ∈ F → G.Adj a b)
    (hpartner : ∀ a, ∃ b, s(a, b) ∈ F ∧ ∀ c, s(a, c) ∈ F → c = b) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.edgeSet = ↑F :=
  exists_perfectMatching_of_edgeSet
    (Sym2.forall.mpr fun a b he => (SimpleGraph.mem_edgeSet (G := G)).mpr (hF a b he)) hpartner

-- The two crossing edges of a singleton shore in a 4-cycle survive as distinct parallel edges.
private example :
    let G := cycleGraph 4
    let S : Set (Fin 4) := {1}
    let T := contractShore G Sᶜ
    let x : {v // v ∉ Sᶜ} := ⟨1, not_not.mpr rfl⟩
    T.vertexSet = {none, some x} ∧ T.toSimpleGraph.Connected ∧
      s(0, 1) ≠ s(2, 1) ∧ T.IsLink s(0, 1) none (some x) ∧
      T.IsLink s(2, 1) none (some x) ∧
      ∀ e ∈ T.edgeSet, ∃ F, IsContractedPerfectMatching G Sᶜ F ∧ e ∈ F := by
  intro G S T x
  let F₀ : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
  let F₁ : Finset (Sym2 (Fin 4)) := {s(1, 2), s(3, 0)}
  have hcover : ∀ e ∈ G.edgeSet, ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hor : ∀ a b, G.Adj a b → s(a, b) ∈ F₀ ∨ s(a, b) ∈ F₁ := by decide
      rcases hor a b ((SimpleGraph.mem_edgeSet (G := G)).mp he) with h | h
      · obtain ⟨M, hM, hMF⟩ := exists_perfectMatching_of_finset (G := G) F₀ (by decide) (by decide)
        exact ⟨M, hM, hMF.symm ▸ h⟩
      · obtain ⟨M, hM, hMF⟩ := exists_perfectMatching_of_finset (G := G) F₁ (by decide) (by decide)
        exact ⟨M, hM, hMF.symm ▸ h⟩
  obtain ⟨_, hconn, hcov⟩ := connected_edge_covered_contractShore_of_isTightCut
    (connected_cycleGraph_add_one (n := 3)) hcover (singleton_isTightCut G 1)
  refine ⟨?_, hconn, by decide, ?_, ?_, hcov⟩
  · change collapse Sᶜ '' Set.univ = _
    ext w
    constructor
    · rintro ⟨v, _, rfl⟩
      by_cases hv : v = 1
      · subst v
        simp [collapse, S, x]
      · simp [collapse, S, hv]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨0, Set.mem_univ _, by simp [collapse, S]⟩
      · exact contractShore_some_mem (G := G) x
  · exact contractShore_crossing_link (S := Sᶜ) (by decide) x.property (by decide)
  · exact contractShore_crossing_link (S := Sᶜ) (by decide) x.property (by decide)

-- On the connected edgeless graph the empty shore creates no vertex and coverage is vacuous.
private example :
    let G : SimpleGraph Unit := ⊥
    let S : Set Unit := ∅
    let L := contractShore G S
    let R := contractShore G Sᶜ
    L.vertexSet = {some ⟨(), Set.notMem_empty _⟩} ∧ R.vertexSet = {none} ∧
      L.toSimpleGraph.Connected ∧ R.toSimpleGraph.Connected ∧
      L.edgeSet = ∅ ∧ R.edgeSet = ∅ ∧ ¬ ∃ F, IsContractedPerfectMatching G S F := by
  intro G S L R
  have hG : G.Connected := connected_bot_iff.mpr ⟨inferInstance, inferInstance⟩
  have hcover : ∀ e ∈ G.edgeSet, ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∈ M.edgeSet := by
    simp [G]
  have htight : IsTightCut G S := by
    intro M hM
    obtain ⟨y, hy, _⟩ := Subgraph.isPerfectMatching_iff.mp hM ()
    exact ((M.adj_sub hy).ne (Subsingleton.elim _ _)).elim
  obtain ⟨⟨hL, _⟩, ⟨hR, _⟩⟩ :=
    connected_edge_covered_contractShore_of_isTightCut hG hcover htight
  have hLv : L.vertexSet = {some ⟨(), Set.notMem_empty _⟩} := by
    change collapse S '' Set.univ = _
    rw [Set.image_univ]
    exact Set.range_eq_singleton (fun ⟨⟩ => by simp [collapse, S])
  have hRv : R.vertexSet = {none} := by
    change collapse Sᶜ '' Set.univ = _
    rw [Set.image_univ]
    exact Set.range_eq_singleton (fun ⟨⟩ => by simp [collapse, S])
  have edgeSet_eq_empty (T : Set Unit) : (contractShore G T).edgeSet = ∅ :=
    Set.eq_empty_of_subset_empty (contractShore_edgeSet_subset.trans (by simp [G]))
  refine ⟨hLv, hRv, hL, hR, edgeSet_eq_empty S, edgeSet_eq_empty Sᶜ, ?_⟩
  rintro ⟨F, hF, huniq⟩
  obtain ⟨e, ⟨he, _⟩, _⟩ := huniq _ (hLv.symm ▸ Set.mem_singleton_self _)
  exact Set.notMem_empty e (edgeSet_eq_empty S ▸ hF he)

private theorem path_four_leaf_residual :
    ∃ R : ((pathGraph 4).induce (({1} : Set (Fin 4))ᶜ \ {0})).Subgraph,
      R.IsPerfectMatching := by
  let a : (({1} : Set (Fin 4))ᶜ \ {0} : Set (Fin 4)) := ⟨2, by decide, by decide⟩
  let b : (({1} : Set (Fin 4))ᶜ \ {0} : Set (Fin 4)) := ⟨3, by decide, by decide⟩
  have hab : ((pathGraph 4).induce _).Adj a b := pathGraph_adj.mpr (Or.inl rfl)
  refine ⟨_, Subgraph.IsMatching.subgraphOfAdj hab, ?_⟩
  intro x
  rw [subgraphOfAdj_verts]
  have hx0 : x.val.val ≠ 0 := fun h => x.property.2 (Fin.ext h)
  have hx1 : x.val.val ≠ 1 := fun h => x.property.1 (Fin.ext h)
  rcases (show x.val.val = 2 ∨ x.val.val = 3 by omega) with hx | hx
  · exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext (Fin.ext hx)))
  · exact Set.mem_insert_iff.mpr (Or.inr (Subtype.ext (Fin.ext hx)))

private theorem path_four_internal_residual :
    ¬ ∃ R : ((pathGraph 4).induce (({1} : Set (Fin 4))ᶜ \ {2})).Subgraph,
      R.IsPerfectMatching := by
  rintro ⟨R, hR⟩
  let a : (({1} : Set (Fin 4))ᶜ \ {2} : Set (Fin 4)) := ⟨0, by decide, by decide⟩
  obtain ⟨b, hab, _⟩ := Subgraph.isPerfectMatching_iff.mp hR a
  rcases pathGraph_adj.mp (show (pathGraph 4).Adj a.val b.val from R.adj_sub hab) with h | h
  · exact b.property.1 (Fin.ext h.symm)
  · change b.val.val + 1 = 0 at h
    omega

private theorem path_four_leaf_matching :
    ∃ M : (pathGraph 4).Subgraph, M.IsPerfectMatching ∧ M.Adj 1 0 := by
  let S : Set (Fin 4) := {1}
  have hleaf : (pathGraph 4).Adj 1 0 := pathGraph_adj.mpr (Or.inr rfl)
  have htight : IsTightCut (pathGraph 4) S := singleton_isTightCut _ 1
  have hleft := exists_edgePerfectMatching_contractShore_iff_residual
    (S := Sᶜ) (u := 0) (v := 1) (by decide) (not_not.mpr rfl) hleaf.symm
  rw [compl_compl, (Sym2.eq_swap : s((0 : Fin 4), 1) = s(1, 0))] at hleft
  refine (exists_perfectMatching_adj_iff_of_isTightCut htight rfl (by decide)).mpr
    ⟨hleft.mpr ⟨⊥, Subgraph.isPerfectMatching_iff.mpr ?_⟩,
      (exists_edgePerfectMatching_contractShore_iff_residual rfl (by decide) hleaf).mpr
        path_four_leaf_residual⟩
  exact fun x => (x.property.2 x.property.1).elim

-- On the four-vertex path, both original crossing edges become parallel. The leaf edge
-- lifts to a perfect matching, while the middle edge leaves vertex 0 without a partner.
-- The edge from 2 to 3 becomes a loop and is deleted. The shore {0, 1} is not tight
-- because the matching lifted across {1} uses no edge crossing {0, 1}.
private example :
    let S : Set (Fin 4) := {1}
    let x : {x : Fin 4 // x ∉ Sᶜ} := ⟨1, not_not.mpr rfl⟩
    (contractShore (pathGraph 4) Sᶜ).IsLink s(1, 0) none (some x) ∧
    (contractShore (pathGraph 4) Sᶜ).IsLink s(1, 2) none (some x) ∧
    s((1 : Fin 4), 0) ≠ s(1, 2) ∧
    s(2, 3) ∉ (contractShore (pathGraph 4) Sᶜ).edgeSet ∧
    (∃ M : (pathGraph 4).Subgraph, M.IsPerfectMatching ∧ M.Adj 1 0) ∧
    (¬ ∃ M : (pathGraph 4).Subgraph, M.IsPerfectMatching ∧ M.Adj 1 2) ∧
    (¬ IsTightCut (pathGraph 4) {0, 1}) ∧
    0 < Nat.card {M : (pathGraph 4).Subgraph // M.IsPerfectMatching ∧ M.Adj 1 0} ∧
    Nat.card {M : (pathGraph 4).Subgraph // M.IsPerfectMatching ∧ M.Adj 1 2} = 0 := by
  dsimp only
  let S : Set (Fin 4) := {1}
  have hleaf : (pathGraph 4).Adj 1 0 := pathGraph_adj.mpr (Or.inr rfl)
  have hmiddle : (pathGraph 4).Adj 1 2 := pathGraph_adj.mpr (Or.inl rfl)
  have htight : IsTightCut (pathGraph 4) S := singleton_isTightCut _ 1
  have hlift := path_four_leaf_matching
  have hno : ¬ ∃ M : (pathGraph 4).Subgraph, M.IsPerfectMatching ∧ M.Adj 1 2 := by
    intro h
    exact path_four_internal_residual
      ((exists_edgePerfectMatching_contractShore_iff_residual (S := S) rfl
        (by decide) hmiddle).mp
          ((exists_perfectMatching_adj_iff_of_isTightCut htight rfl (by decide)).mp h).2)
  refine ⟨?_, ?_, by decide, ?_, hlift, hno, ?_, Nat.card_pos_iff.mpr
    ⟨nonempty_subtype.mpr hlift, inferInstance⟩, ?_⟩
  · rw [Sym2.eq_swap]
    exact contractShore_crossing_link (S := Sᶜ) (by decide) (not_not.mpr rfl) hleaf.symm
  · rw [Sym2.eq_swap]
    exact contractShore_crossing_link (S := Sᶜ) (by decide) (not_not.mpr rfl) hmiddle.symm
  · intro he
    have h2 : (2 : Fin 4) ∈ Sᶜ := by decide
    have h3 : (3 : Fin 4) ∈ Sᶜ := by decide
    exact ((contractShore_mem_edgeSet_iff 2 3).mp he).2.elim (fun h => h h2) (fun h => h h3)
  · intro h
    obtain ⟨M, hM, hm10⟩ := hlift
    obtain ⟨_, ⟨a, ha, b, hb, hab, _⟩, _⟩ := h M hM
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · have hb1 : b = 1 := hM.1.eq_of_adj_left hab hm10.symm
      subst b
      exact hb (by decide)
    · have hb0 : b = 0 := hM.1.eq_of_adj_left hab hm10
      subst b
      exact hb (by decide)
  · have : IsEmpty {M : (pathGraph 4).Subgraph // M.IsPerfectMatching ∧ M.Adj 1 2} :=
      ⟨fun M => hno ⟨M.val, M.property⟩⟩
    exact Nat.card_of_isEmpty

-- The pair 1, 3 crosses the singleton cut but is absent from the four-vertex path.
private example :
    let G := pathGraph 4
    let S : Set (Fin 4) := {1}
    Nat.card {M : G.Subgraph // M.IsPerfectMatching ∧ M.Adj 1 3} = 0 ∧
      Nat.card {L : Set (Sym2 (Fin 4)) // IsContractedPerfectMatching G Sᶜ L ∧ s(1, 3) ∈ L} = 0 ∧
      Nat.card {R : Set (Sym2 (Fin 4)) // IsContractedPerfectMatching G S R ∧ s(1, 3) ∈ R} = 0 := by
  intro G S
  have habsent : ¬ G.Adj 1 3 := by decide
  have empty_count (T : Set (Fin 4)) :
      Nat.card {F : Set (Sym2 (Fin 4)) // IsContractedPerfectMatching G T F ∧ s(1, 3) ∈ F} = 0 := by
    have : IsEmpty {F : Set (Sym2 (Fin 4)) //
        IsContractedPerfectMatching G T F ∧ s(1, 3) ∈ F} :=
      ⟨fun F => habsent ((contractShore_mem_edgeSet_iff 1 3).mp (F.property.1.1 F.property.2)).1⟩
    exact Nat.card_of_isEmpty
  rw [card_perfectMatching_adj_of_isTightCut (singleton_isTightCut G 1)
    (S := S) (u := 1) (v := 3) rfl (by decide), empty_count Sᶜ, empty_count S]
  simp

-- The component 0--1 forces the selected crossing edge. The other component is a square
-- and contributes two choices, so the product counts two original matchings.
private example :
    let edges : Finset (Sym2 (Fin 6)) := {s(0, 1), s(2, 3), s(3, 4), s(4, 5), s(5, 2)}
    let G := fromEdgeSet (edges : Set (Sym2 (Fin 6)))
    let S : Set (Fin 6) := {0}
    Nat.card {L : Set (Sym2 (Fin 6)) // IsContractedPerfectMatching G Sᶜ L ∧ s(0, 1) ∈ L} *
      Nat.card {R : Set (Sym2 (Fin 6)) // IsContractedPerfectMatching G S R ∧ s(0, 1) ∈ R} = 2 := by
  intro edges G S
  rw [← card_perfectMatching_adj_of_isTightCut (singleton_isTightCut G 0)
    (S := S) (u := 0) (v := 1) rfl (by decide)]
  apply Nat.card_eq_two_iff.mpr
  let F₀ : Finset (Sym2 (Fin 6)) := {s(0, 1), s(2, 3), s(4, 5)}
  let F₁ : Finset (Sym2 (Fin 6)) := {s(0, 1), s(2, 5), s(3, 4)}
  have build (F : Finset (Sym2 (Fin 6))) (hfixed : s(0, 1) ∈ F)
      (hF : ∀ a b, s(a, b) ∈ F → G.Adj a b)
      (hpartner : ∀ a, ∃ b, s(a, b) ∈ F ∧ ∀ c, s(a, c) ∈ F → c = b) :
      ∃ M : {M : G.Subgraph // M.IsPerfectMatching ∧ M.Adj 0 1}, M.val.edgeSet = ↑F := by
    obtain ⟨M, hM, hMe⟩ := exists_perfectMatching_of_finset F hF hpartner
    exact ⟨⟨M, hM, Subgraph.mem_edgeSet.mp (hMe.symm ▸ hfixed)⟩, hMe⟩
  obtain ⟨M₀, hM₀⟩ := build F₀ (by decide) (by decide) (by decide)
  obtain ⟨M₁, hM₁⟩ := build F₁ (by decide) (by decide) (by decide)
  refine ⟨M₀, M₁, ?_, Set.eq_univ_of_forall fun M => ?_⟩
  · intro heq
    have he : s((2 : Fin 6), 3) ∈ M₁.val.edgeSet := heq ▸ (hM₀.symm ▸ (by decide : _ ∈ F₀))
    rw [hM₁] at he
    exact (by decide : s((2 : Fin 6), 3) ∉ F₁) he
  have eq_of_subset (N : {M : G.Subgraph // M.IsPerfectMatching ∧ M.Adj 0 1})
      (h : N.val.edgeSet ⊆ M.val.edgeSet) : M = N := by
    apply Subtype.ext
    refine Subgraph.IsMatching.injOn_edgeSet M.property.1.1 N.property.1.1 (le_antisymm ?_ h)
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab := Subgraph.mem_edgeSet.mp he
      obtain ⟨c, hac, _⟩ := Subgraph.isPerfectMatching_iff.mp N.property.1 a
      have hbc := M.property.1.1.eq_of_adj_left hab
        (Subgraph.mem_edgeSet.mp (h (Subgraph.mem_edgeSet.mpr hac)))
      exact Subgraph.mem_edgeSet.mpr (hbc.symm ▸ hac)
  have choices₂ : ∀ b, G.Adj 2 b → b = 3 ∨ b = 5 := by decide
  have choices₄ : ∀ b, G.Adj 4 b → b = 3 ∨ b = 5 := by decide
  obtain ⟨a, h₂a, _⟩ := Subgraph.isPerfectMatching_iff.mp M.property.1 2
  obtain ⟨b, h₄b, _⟩ := Subgraph.isPerfectMatching_iff.mp M.property.1 4
  have hab : b ≠ a := fun he => (by decide : (4 : Fin 6) ≠ 2)
    (M.property.1.1.eq_of_adj_right (he ▸ h₄b) h₂a)
  have he₀₁ := Subgraph.mem_edgeSet.mpr M.property.2
  rcases choices₂ a (M.val.adj_sub h₂a) with rfl | rfl
  · have hb : b = 5 := (choices₄ b (M.val.adj_sub h₄b)).resolve_left hab
    subst b
    have he₂₃ := Subgraph.mem_edgeSet.mpr h₂a
    have he₄₅ := Subgraph.mem_edgeSet.mpr h₄b
    refine Set.mem_insert_iff.mpr (Or.inl (eq_of_subset M₀ ?_))
    rw [hM₀]
    intro e he
    simp only [Finset.mem_coe, F₀, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact he₀₁
    · exact he₂₃
    · exact he₄₅
  · have hb : b = 3 := (choices₄ b (M.val.adj_sub h₄b)).resolve_right hab
    subst b
    have he₂₅ := Subgraph.mem_edgeSet.mpr h₂a
    have he₃₄ := Subgraph.mem_edgeSet.mpr h₄b.symm
    refine Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (eq_of_subset M₁ ?_)))
    rw [hM₁]
    intro e he
    simp only [Finset.mem_coe, F₁, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact he₀₁
    · exact he₂₅
    · exact he₃₄

-- The empty shore preserves the leaf edge under relabeling in both directions.
-- Its complementary contraction has no surviving edges.
private example :
    (contractShore (pathGraph 4) (∅ : Set (Fin 4))ᶜ).edgeSet = ∅ ∧
      ∃ M : (pathGraph 4).Subgraph, M.IsPerfectMatching ∧
        let F := M.edgeSet ∩ (contractShore (pathGraph 4) ∅).edgeSet
        IsContractedPerfectMatching (pathGraph 4) ∅ F ∧ s(1, 0) ∈ F ∧
          ∃ N : (pathGraph 4).Subgraph, N.IsPerfectMatching ∧ N.edgeSet = F := by
  have hfull : (contractShore (pathGraph 4) (∅ : Set (Fin 4))ᶜ).edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e
    induction e using Sym2.ind with
    | _ a b => simp [contractShore_mem_edgeSet_iff]
  obtain ⟨M, hM, hm10⟩ := path_four_leaf_matching
  have hF := isContractedPerfectMatching_inter_edgeSet (S := ∅) hM (fun ⟨_, hx⟩ => hx.elim)
  have he := M.edgeSet_subset (Subgraph.mem_edgeSet.mpr hm10)
  rw [← union_contractShore_edgeSet_compl (S := ∅), hfull, Set.union_empty] at he
  exact ⟨hfull, M, hM, hF, ⟨Subgraph.mem_edgeSet.mpr hm10, he⟩,
    exists_perfectMatching_of_empty_shore hF⟩

-- The two outer edges form a disconnected graph. Contracting its leaf shore
-- preserves the matching edge between 2 and 3 inside the uncontracted shore.
private example :
    ∃ M : (pathGraph 4).Subgraph, M.IsPerfectMatching ∧ M.Adj 1 0 ∧
      let F := (⊤ : M.spanningCoe.Subgraph).edgeSet ∩ (contractShore M.spanningCoe {0}).edgeSet
      IsContractedPerfectMatching M.spanningCoe {0} F ∧ s(2, 3) ∈ F ∧
        ∃ N : M.spanningCoe.Subgraph, N.IsPerfectMatching ∧ s(2, 3) ∈ N.edgeSet := by
  obtain ⟨M, hM, hm10⟩ := path_four_leaf_matching
  have htop : (⊤ : M.spanningCoe.Subgraph).IsPerfectMatching := by
    simpa only [Subgraph.isPerfectMatching_iff, Subgraph.top_adj, Subgraph.spanningCoe_adj] using hM
  obtain ⟨y, hy, _⟩ := Subgraph.isPerfectMatching_iff.mp hM (3 : Fin 4)
  have hy2 : y = 2 := by
    rcases pathGraph_adj.mp (M.adj_sub hy) with h | h
    · have hylt := y.isLt
      change 3 + 1 = y.val at h
      omega
    · apply Fin.ext
      change y.val + 1 = 3 at h
      omega
  subst y
  have h23 : M.spanningCoe.Adj 2 3 := hy.symm
  have he := (contractShore_mem_edgeSet_iff (S := {0}) 2 3).mpr ⟨h23, Or.inl (by decide)⟩
  have htight := singleton_isTightCut M.spanningCoe 0
  have hcover := (edge_coverage_iff_of_isTightCut htight).mp
    (fun e he => ⟨⊤, htop, Subgraph.edgeSet_top.symm ▸ he⟩)
  have hF := isContractedPerfectMatching_inter_edgeSet htop (fun _ => htight ⊤ htop)
  have heF := And.intro (Subgraph.mem_edgeSet.mpr (Subgraph.top_adj.mpr h23)) he
  exact ⟨M, hM, hm10, hF, heF, exists_perfectMatching_of_surviving_edge hF heF hcover.2⟩

-- A single edge on Bool. Deleting its endpoints leaves both residual shores empty.
private example :
    ∃ M : (⊤ : SimpleGraph Bool).Subgraph, M.IsPerfectMatching ∧ M.Adj false true := by
  let S : Set Bool := {false}
  have htight : IsTightCut (⊤ : SimpleGraph Bool) S := singleton_isTightCut _ false
  have huv : (⊤ : SimpleGraph Bool).Adj false true := by decide
  have hleft := exists_edgePerfectMatching_contractShore_iff_residual
    (S := Sᶜ) (u := true) (v := false) (by decide) (not_not.mpr rfl) huv.symm
  rw [compl_compl, (Sym2.eq_swap : s(true, false) = s(false, true))] at hleft
  apply (exists_perfectMatching_adj_iff_of_isTightCut htight rfl (by decide)).mpr
  refine ⟨hleft.mpr ⟨⊥, Subgraph.isPerfectMatching_iff.mpr ?_⟩,
    (exists_edgePerfectMatching_contractShore_iff_residual (S := S) rfl (by decide) huv).mpr
      ⟨⊥, Subgraph.isPerfectMatching_iff.mpr ?_⟩⟩
  · exact fun x => (x.property.2 x.property.1).elim
  · rintro ⟨x, hx, hx'⟩
    cases x
    · exact (hx rfl).elim
    · exact (hx' rfl).elim

end Cslib.ForMathlib.SimpleGraph
