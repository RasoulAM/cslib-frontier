/-
Copyright (c) 2026 Samuel Schlesinger, Xuyang Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Xuyang Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.NCL.Instance.Incidence
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing
public import CslibFrontier.Computability.Complexity.Problems.NCL.Diagram.Word.PlanarDrawing
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Polygonal
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence

/-!
# Planarity of explicit AND/OR multigraphs

Extract the listed incidence multigraph from the numbered NCL ports. Edge enumeration is bounded
by the explicit port list, and malformed data failing `AndOrGraph.Valid` map fail-closed to the
non-planar complete graph `K₅`. Planarity requires structural validity (`AndOrGraph.Valid`)
together with a continuous polygonal embedding, with self-loops and parallel edges admitted.

## Main definitions

* `AndOrGraph.incidenceGraph` extracts the numbered incidence multigraph.
* `AndOrGraph.IsPlanar` states validity and existence of a polygonal embedding.

## Main results

* `AndOrGraph.isPlanar_iff` characterizes `IsPlanar` via `Valid` and polygonal embeddability.
* `AndOrGraph.incidenceGraph_endpoints` shows that all incident endpoints are declared.
* `AndOrGraph.incidenceGraph_eq_drawing` identifies `incidenceGraph` with any closed drawing's
  incidence graph on valid inputs.
* `Word.isPlanar_compile` proves planarity of closed well-typed plane-word compilations.

## References

* [Hearn and Demaine][HearnDemaine2005, Theorem 9]
-/

public section

namespace Cslib.Complexity.NCL

namespace AndOrGraph

/-- The first vertex carrying a specified port, with zero as the default vertex index. -/
@[expose] def portVertex (g : AndOrGraph) (e : ℕ) (d : Bool) : ℕ :=
  ((g.vertices.zipIdx.find? fun v =>
    v.1.ports.any fun p => decide (p.port = ⟨e, d⟩)).map Prod.snd).getD 0

/-- The incidence multigraph, with vertex-list indices and one occurrence per declared edge.
Malformed inputs failing `AndOrGraph.Valid` map fail-closed to the non-planar complete graph
`K₅` so that `IsPlanar` rejects every invalid graph. -/
@[expose] def incidenceGraph (g : AndOrGraph) : Cslib.Complexity.Graph :=
  if g.checkValid then
    let ps := g.vertices.flatMap Vertex.ports
    let m := min ps.length g.edgeCount
    { vertices := List.range g.vertices.length
      edges := ((List.range ps.length).take m).map fun e =>
        (g.portVertex e false, g.portVertex e true) }
  else
    { vertices := [0, 1, 2, 3, 4]
      edges := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2),
                (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] }

/-- The valid AND/OR multigraph admits a continuous real-plane polygonal embedding.
Malformed inputs failing `AndOrGraph.Valid` map to `K₅` and are never planar. -/
@[expose] def IsPlanar (g : AndOrGraph) : Prop :=
  ∃ D : Cslib.Complexity.Graph.PolygonalDrawing g.incidenceGraph, D.IsEmbedding

open Cslib.Complexity.Graph RotationCertificate in
private theorem not_isEmbedding_k5 :
    let K5 : Cslib.Complexity.Graph :=
      ⟨[0, 1, 2, 3, 4],
        [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]⟩
    ¬ ∃ D : PolygonalDrawing K5, D.IsEmbedding := by
  classical
  intro K5 hD
  obtain ⟨r, hr⟩ :=
    (RotationSystem.exists_numericalGenusZero_iff_exists_polygonalDrawing (by decide)).mpr hD
  have heuler := hr 0 (by decide)
  rw [ite_eq_left (⟨(⟨0, by decide⟩, false), rfl⟩ : ∃ d : Dart K5, d.vertex = 0)] at heuler
  have hV := List.countP_le_length (l := K5.distinctVertices)
    (p := fun v => decide (SameComponent K5 0 v)) |>.trans (by decide : _ ≤ 5)
  have hE : K5.edges.countP (fun e => decide (SameComponent K5 0 e.1)) = 10 :=
    (List.countP_eq_length.mpr fun e he => decide_eq_true
      ((componentBool_eq_true_iff (by decide)).mp
        ((by decide : ∀ e ∈ K5.edges, componentBool K5 0 e.1 = true) e he))).trans rfl
  let reps : Finset (Dart K5) := Finset.univ.filter r.IsFaceRepresentative
  have hF_le : ((List.finRange (2 * K5.edges.length)).countP fun i =>
      decide (SameComponent K5 0 ((Dart.indexEquiv K5).symm i).vertex ∧
        r.IsFaceRepresentative ((Dart.indexEquiv K5).symm i))) ≤ reps.card := by
    refine (List.countP_mono_left fun i _ h => decide_eq_true (of_decide_eq_true h).2).trans ?_
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    exact Finset.card_le_card_of_injOn (Dart.indexEquiv K5).symm (fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2⟩)
      fun _ _ _ _ h => (Dart.indexEquiv K5).symm.injective h
  have hstep1 : ∀ d : Dart K5, r.faceNext d ≠ d := fun d h =>
    (by decide : ∀ d : Dart K5, d.reverse.vertex ≠ d.vertex) d <|
      (r.vertex_rotate_symm d.reverse).symm.trans (congrArg Dart.vertex h)
  have hstep2 : ∀ d : Dart K5, r.faceNext (r.faceNext d) ≠ d := by
    intro d h
    have he : r.faceNext d = d.reverse :=
      (by decide : ∀ d e : Dart K5,
        e.vertex = d.reverse.vertex → e.reverse.vertex = d.vertex → e = d.reverse) d (r.faceNext d)
        (r.vertex_rotate_symm d.reverse)
        ((r.vertex_rotate_symm (r.faceNext d).reverse).symm.trans (congrArg Dart.vertex h))
    obtain ⟨y, hyv, hyne⟩ :=
      (by decide : ∀ x : Dart K5, ∃ y : Dart K5, y.vertex = x.vertex ∧ y ≠ x) d.reverse
    obtain ⟨k, rfl⟩ := (r.sameCycle_iff d.reverse y).mpr hyv.symm
    exact hyne (Function.IsFixedPt.perm_zpow (r.rotate.symm_apply_eq.mp he).symm k)
  let f : {d // d ∈ reps} × Fin 3 → Dart K5 := fun p => (r.faceNext ^ p.2.val) p.1.val
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨d₁, hd₁⟩, k₁⟩ ⟨⟨d₂, hd₂⟩, k₂⟩ heq
    have hd : d₁ = d₂ := (r.existsUnique_faceRepresentative d₁).unique
      ⟨.rfl, (Finset.mem_filter.mp hd₁).2⟩
      ⟨(show r.faceNext.SameCycle d₁ (f (⟨d₁, hd₁⟩, k₁)) from ⟨(k₁.val : ℤ), by simp [f]⟩).trans
        (heq ▸ (show r.faceNext.SameCycle d₂ (f (⟨d₂, hd₂⟩, k₂)) from
          ⟨(k₂.val : ℤ), by simp [f]⟩).symm), (Finset.mem_filter.mp hd₂).2⟩
    subst hd
    fin_cases k₁ <;> fin_cases k₂ <;> simp only [f, pow_zero, pow_one, pow_two, Equiv.Perm.coe_one,
      Equiv.Perm.coe_mul, id_eq, Function.comp_apply] at heq <;>
      first | rfl | exact (hstep1 _ heq).elim | exact (hstep1 _ heq.symm).elim |
        exact (hstep2 _ heq).elim | exact (hstep2 _ heq.symm).elim
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Dart, Fintype.card_bool, K5,
    List.length_cons, List.length_nil] at hcard
  omega

/-- A graph is planar if and only if it is valid and its extracted incidence multigraph admits a
continuous real-plane polygonal embedding. -/
theorem isPlanar_iff (g : AndOrGraph) :
    g.IsPlanar ↔
      g.Valid ∧ ∃ D : Cslib.Complexity.Graph.PolygonalDrawing g.incidenceGraph, D.IsEmbedding := by
  refine ⟨fun hD => ⟨?_, hD⟩, fun ⟨_, hD⟩ => hD⟩
  by_contra hnot
  rw [IsPlanar, incidenceGraph,
    ite_eq_right fun ht => hnot ((checkValid_eq_true_iff g).mp ht)] at hD
  exact not_isEmbedding_k5 hD

private theorem portVertex_lt (g : AndOrGraph) (hn : 0 < g.vertices.length) (e : ℕ)
    (d : Bool) : g.portVertex e d < g.vertices.length := by
  unfold portVertex
  cases h : g.vertices.zipIdx.find? (fun v =>
      v.1.ports.any fun p => decide (p.port = ⟨e, d⟩)) with
  | none => simpa only [Option.map_none, Option.getD_none] using hn
  | some v =>
    simpa only [Option.map_some, Option.getD_some, Nat.add_zero] using
      List.snd_lt_of_mem_zipIdx (List.mem_of_find?_eq_some h)

/-- All endpoints of the extracted incidence multigraph are declared, even for raw data. -/
theorem incidenceGraph_endpoints (g : AndOrGraph) :
    ∀ v ∈ g.incidenceGraph.incidenceVertices, v ∈ g.incidenceGraph.vertices := by
  intro v hv
  by_cases hval : g.checkValid = true
  · rw [incidenceGraph, ite_eq_left hval] at hv ⊢
    by_cases hn : 0 < g.vertices.length
    · simp only [Cslib.Complexity.Graph.incidenceVertices, List.mem_flatMap, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      obtain ⟨_, ⟨e, _, rfl⟩, rfl | rfl⟩ := hv
      · exact List.mem_range.mpr (portVertex_lt g hn e false)
      · exact List.mem_range.mpr (portVertex_lt g hn e true)
    · simp [Cslib.Complexity.Graph.incidenceVertices,
        List.length_eq_zero_iff.mp (by omega : g.vertices.length = 0)] at hv
  · rw [incidenceGraph, ite_eq_right hval] at hv ⊢
    exact (by decide : ∀ v ∈ (Cslib.Complexity.Graph.mk [0, 1, 2, 3, 4]
      [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4),
        (3, 4)]).incidenceVertices, v ∈ [0, 1, 2, 3, 4]) v hv

private theorem raw_hasPort_iff (g : AndOrGraph) (hb : g.Bounded)
    (v : Fin g.vertices.length) (e : Fin g.edgeCount) (d : Bool) :
    (∃ w, (⟨⟨e.val, d⟩, w⟩ : WeightedPort ℕ) ∈ (g.vertices.get v).ports) ↔
      GridDrawing.HasPort g.graph v e d := by
  have h := g.graph_map_val hb ▸ GridDrawing.hasPort_map_iff g.graph Fin.val v e.val d
  change GridDrawing.HasPort (fun i : Fin g.vertices.length => g.vertices.get i) v e.val d ↔ _
  rw [h]
  exact ⟨fun ⟨_, hf, he⟩ => Fin.ext he ▸ hf, fun hp => ⟨e, hp, rfl⟩⟩

private theorem portVertex_eq_of_drawing (g : AndOrGraph) (hb : g.Bounded)
    (D : GridDrawing.Closed g.graph) (e : Fin g.edgeCount) (d : Bool) :
    g.portVertex e.val d = (if d then D.target e else D.source e).val := by
  let v := if d then D.target e else D.source e
  have hp : GridDrawing.HasPort g.graph v e d := by
    cases d
    exacts [D.source_port e, D.target_port e]
  obtain ⟨w, hw⟩ := (raw_hasPort_iff g hb v e d).mpr hp
  have hex : (g.vertices.zipIdx.find? fun v =>
      v.1.ports.any fun p => decide (p.port = ⟨e.val, d⟩)).isSome :=
    List.find?_isSome.mpr ⟨(g.vertices.get v, v.val),
      by simp [List.mk_mem_zipIdx_iff_getElem?, v.isLt],
      List.any_eq_true.mpr ⟨_, hw, by simp⟩⟩
  cases hf : g.vertices.zipIdx.find? (fun v =>
      v.1.ports.any fun p => decide (p.port = ⟨e.val, d⟩)) with
  | none => simp [hf] at hex
  | some u =>
    obtain ⟨hu', huget⟩ := List.mem_zipIdx' (List.mem_of_find?_eq_some hf)
    have hup := List.find?_some hf
    obtain ⟨⟨_, weight⟩, hpu, hpe⟩ := List.any_eq_true.mp hup
    obtain rfl : _ = (⟨e.val, d⟩ : Port ℕ) := of_decide_eq_true hpe
    have hr : GridDrawing.HasPort g.graph ⟨u.2, hu'⟩ e d :=
      (raw_hasPort_iff g hb _ e d).mp ⟨weight, by simpa [← huget] using hpu⟩
    have heq : (⟨u.2, hu'⟩ : Fin g.vertices.length) = v := by
      cases d
      exacts [(D.source_eq _ _ hr).symm, (D.target_eq _ _ hr).symm]
    simpa only [portVertex, hf, Option.map_some, Option.getD_some] using congrArg Fin.val heq

/-- The graph extracted from valid ports is the graph of any complete incidence drawing. -/
theorem incidenceGraph_eq_drawing (g : AndOrGraph) (hg : g.Valid)
    (D : GridDrawing.Closed g.graph) : g.incidenceGraph = D.incidenceGraph := by
  have hm : g.edgeCount ≤ (g.vertices.flatMap Vertex.ports).length := by
    have := portCount_eq_two_mul g hg.1 hg.2.2
    omega
  have hv : g.checkValid = true := (checkValid_eq_true_iff g).mpr hg
  refine Cslib.Complexity.Graph.ext ?_ ?_
  · rw [incidenceGraph, ite_eq_left hv]
    rfl
  simp only [incidenceGraph, ite_eq_left hv, Nat.min_eq_right hm, List.take_range,
    Nat.min_eq_left hm]
  rw [← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map]
  congr 1
  funext e
  simp only [Function.comp_apply, portVertex_eq_of_drawing g hg.1 D e false,
    portVertex_eq_of_drawing g hg.1 D e true, Bool.false_eq_true, ↓reduceIte]

end AndOrGraph

/-- Every valid graph compiled from a closed well-typed plane word is planar. -/
theorem Word.isPlanar_compile {w : Word} (hP : w.checkPlane = true)
    (hT : w.WellTyped [] []) (hV : w.compile.Valid) : w.compile.IsPlanar := by
  obtain ⟨D, hD⟩ := Word.planarOrthogonalDrawing_compile hP hT
  rw [AndOrGraph.isPlanar_iff, AndOrGraph.incidenceGraph_eq_drawing _ hV D]
  exact ⟨hV, hD.polygonalDrawing, hD.isEmbedding_polygonalDrawing⟩

-- Malformed inputs with oversized `edgeCount`, shadowed ports, or out-of-bounds edge indices
-- map to `K₅` under `AndOrGraph.incidenceGraph` and are rejected by `AndOrGraph.IsPlanar`.
example :
    let g : AndOrGraph :=
      ⟨[.or ⟨0, false⟩ ⟨1, false⟩ ⟨2, false⟩, .or ⟨3, false⟩ ⟨4, false⟩ ⟨5, false⟩,
        .or ⟨6, false⟩ ⟨7, false⟩ ⟨8, false⟩, .or ⟨0, true⟩ ⟨3, true⟩ ⟨6, true⟩,
        .or ⟨1, true⟩ ⟨4, true⟩ ⟨7, true⟩, .or ⟨2, true⟩ ⟨5, true⟩ ⟨8, true⟩], 19⟩
    ¬ g.IsPlanar := by
  intro g h
  have hv := (AndOrGraph.checkValid_eq_true_iff g).mpr ((AndOrGraph.isPlanar_iff g).mp h).1
  exact Bool.false_ne_true ((by decide +kernel : g.checkValid = false).symm.trans hv)

example :
    let g : AndOrGraph :=
      ⟨[.or ⟨0, false⟩ ⟨3, false⟩ ⟨6, false⟩, .or ⟨1, false⟩ ⟨4, false⟩ ⟨7, false⟩,
        .or ⟨2, false⟩ ⟨5, false⟩ ⟨8, false⟩, .or ⟨0, false⟩ ⟨1, false⟩ ⟨2, false⟩,
        .or ⟨3, false⟩ ⟨4, false⟩ ⟨5, false⟩, .or ⟨6, false⟩ ⟨7, false⟩ ⟨8, false⟩,
        .or ⟨0, true⟩ ⟨3, true⟩ ⟨6, true⟩, .or ⟨1, true⟩ ⟨4, true⟩ ⟨7, true⟩,
        .or ⟨2, true⟩ ⟨5, true⟩ ⟨8, true⟩], 9⟩
    ¬ g.IsPlanar := by
  intro g h
  have hv := (AndOrGraph.checkValid_eq_true_iff g).mpr ((AndOrGraph.isPlanar_iff g).mp h).1
  exact Bool.false_ne_true ((by decide +kernel : g.checkValid = false).symm.trans hv)

example : ¬ (⟨[.or ⟨5, false⟩ ⟨5, true⟩ ⟨0, false⟩], 1⟩ : AndOrGraph).IsPlanar := by
  intro h
  have hv := (AndOrGraph.checkValid_eq_true_iff _).mpr ((AndOrGraph.isPlanar_iff _).mp h).1
  exact Bool.false_ne_true ((by decide +kernel : _ = false).symm.trans hv)

end Cslib.Complexity.NCL
