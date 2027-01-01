/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.ReferenceSpokes
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.SubdivisionEmbedding
import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath

/-!
# Installing reference directions in the recognition subdivision

For a polygonal embedding realizing the prescribed word at each fixed vertex, sufficiently
small disjoint cut disks yield a subdivision embedding placing original vertices and cut ports
at their exact coordinates, preserving outgoing directions at free vertices, and aligning
outgoing germs at fixed vertices with positive multiples of the reference spokes.
This is original geometry.
-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

open Cslib.Polygonal

private abbrev SubEdge (I : FixedRotationInput) := Fin (subdivisionGraph I).edges.length

private def endDart (I : FixedRotationInput) (e : SubEdge I) : Dart I.graph :=
  ((subdivisionEdgeIndex I e).original, decide ((subdivisionEdgeIndex I e).piece = 2))

private theorem endDart_subdivisionDart (I : FixedRotationInput) (d : Dart I.graph) :
    endDart I (subdivisionDart I d).1 = d := by
  rcases d with ⟨e, b⟩
  rw [endDart, subdivisionEdgeIndex_subdivisionDart]
  cases b <;> rfl

private theorem subdivisionDart_endDart (I : FixedRotationInput) (e : SubEdge I)
    (h : (subdivisionEdgeIndex I e).piece ≠ 1) : (subdivisionDart I (endDart I e)).1 = e := by
  apply Fin.ext
  have he := subdivisionEdgeIndex_val I e
  change 3 * (subdivisionEdgeIndex I e).original.val +
    (if decide ((subdivisionEdgeIndex I e).piece = 2) then 2 else 0) = e.val
  rw [he]
  rcases hk : (subdivisionEdgeIndex I e).piece with ⟨_ | _ | _ | n, hn⟩
  · rfl
  · exact (h (Fin.ext (congrArg Fin.val hk))).elim
  · rfl
  · omega

private def orientSpoke (p : Route) (b : Bool) : Route := if b then p.reverse else p

private theorem orientSpoke_ends (p : Route) (b : Bool) :
    (orientSpoke p b).endpoint b = p.start ∧
      (orientSpoke p b).endpoint (!b) = p.finish := by
  cases b <;> first | exact ⟨rfl, rfl⟩ | exact ⟨p.endpoint_reverse true, p.endpoint_reverse false⟩

/-- Install the reference germs at every prescribed vertex of the actual twice subdivision.
The resulting subdivision embedding places original vertices and cut ports at their exact
coordinates, preserves outgoing directions at free vertices, and aligns outgoing germs at fixed
vertices with positive multiples of the reference spokes. -/
theorem exists_subdivision_embedding_with_reference_spokes {I : FixedRotationInput} (hI : Valid I)
    {D : PolygonalDrawing I.graph} (hD : D.IsEmbedding)
    {r : RotationSystem I.graph} (hReal : D.Realizes r) (hfixed : Realizes I r) :
    ∃ ε > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 ε,
      ∃ F : PolygonalDrawing (subdivisionGraph I), F.IsEmbedding ∧
        (∀ v ∈ I.graph.vertices, F.vertex v = D.vertex v) ∧
        (∀ d : Dart I.graph, F.vertex (subdivisionDart I d).reverse.vertex = D.cutPort ρ d) ∧
        (∀ d : Dart I.graph, I.orders.getD d.vertex none = none →
          F.direction (subdivisionDart I d) = D.direction d) ∧
        ∀ d : Dart I.graph, (I.orders.getD d.vertex none).isSome →
          ∃ a > (0 : ℝ), F.germ (subdivisionDart I d) =
            a • (referenceDrawing I).germ (subdivisionDart I d) := by
  obtain ⟨ε, hε, hsub⟩ := exists_subdivision_embedding_in_disjoint_disks hI D hD
  refine ⟨ε, hε, fun ρ hρ => ?_⟩
  obtain ⟨hdisj, E, hE, hcenter, hdir, hport, hendSupport, hmiddle⟩ := hsub ρ hρ
  let fixed (v : ℕ) : Prop := (I.orders.getD v none).isSome
  have hf (v : ℕ) : ∃ T : {d : Dart I.graph // d.vertex = v} → Route, fixed v →
      (∀ d, (T d).start = D.vertex v ∧ (T d).finish = D.cutPort ρ d.val ∧
        (∃ a > (0 : ℝ), (T d).germ false =
          a • (referenceDrawing I).germ (subdivisionDart I d.val)) ∧
        (T d).IsSimple ∧ (T d).support \ Metric.ball (D.vertex v) ρ = {D.cutPort ρ d.val}) ∧
      Pairwise (fun d e => (T d).support ∩ (T e).support = {D.vertex v}) := by
    cases hw : I.orders.getD v none with
    | none =>
      exact ⟨fun _ => Route.line 0 0, fun h => (Option.not_isSome_iff_eq_none.mpr hw h).elim⟩
    | some word =>
      obtain ⟨T, hT, hpair⟩ := exists_reference_spokes_at_cutPorts hI hD hReal hfixed hρ.1 hw
      exact ⟨T, fun _ => ⟨hT, hpair⟩⟩
  choose T hT using hf
  let spoke (d : Dart I.graph) := T d.vertex ⟨d, rfl⟩
  have hspoke (d : Dart I.graph) (hd : fixed d.vertex) := (hT d.vertex hd).1 ⟨d, rfl⟩
  have horig (d : Dart I.graph) : d.vertex ∈ I.graph.vertices :=
    I.graph.edgeEndpoint_mem (fun _ he => by
      rw [hI.1]
      simpa only [List.mem_range] using hI.edge_endpoints_lt he) d.1.isLt d.2
  let changed (e : SubEdge I) : Prop :=
    (subdivisionEdgeIndex I e).piece ≠ 1 ∧ fixed (endDart I e).vertex
  have hchange (d : Dart I.graph) : changed (subdivisionDart I d).1 ↔ fixed d.vertex := by
    rcases d with ⟨e, _ | _⟩ <;>
      simp [changed, endDart_subdivisionDart, subdivisionEdgeIndex_subdivisionDart]
  let route (e : SubEdge I) :=
    if changed e then orientSpoke (spoke (endDart I e)) (endDart I e).2 else E.route e
  have hkeep {e : SubEdge I} (he : ¬ changed e) : route e = E.route e := ite_eq_right he
  have hreplace (d : Dart I.graph) (hd : fixed d.vertex) :
      route (subdivisionDart I d).1 = orientSpoke (spoke d) d.2 := by
    simp only [route, ite_eq_left ((hchange d).mpr hd), endDart_subdivisionDart]
  let F : PolygonalDrawing (subdivisionGraph I) := {
    vertex := E.vertex
    route := route
    endpoint_eq := fun e b => by
      by_cases he : changed e
      · let d := endDart I e
        rw [← subdivisionDart_endDart I e he.1, hreplace d he.2]
        obtain ⟨hs, ht, _, _, _⟩ := hspoke d he.2
        by_cases hb : b = d.2
        · rw [hb, (orientSpoke_ends (spoke d) d.2).1, hs]
          exact (hcenter _ (horig d)).symm.trans
            (congrArg E.vertex (subdivisionDart_endpoints I d).1.symm)
        · rw [Bool.eq_not.mpr hb, (orientSpoke_ends (spoke d) d.2).2, ht]
          exact (hport d).symm
      · rw [hkeep he, E.endpoint_eq] }
  have hdecl (e : SubEdge I) (b : Bool) : Dart.vertex (e, b) ∈ (subdivisionGraph I).vertices :=
    ((referenceOrder_enumerates hI).2 _).mp ((subdivision_endpoint_spec hI e).1 b)
  have hnames (v : ℕ) (hv : v ∈ (subdivisionGraph I).vertices) :
      v ∈ I.graph.vertices ∨ ∃ d, v = (subdivisionDart I d).reverse.vertex := by
    by_cases hsmall : v < I.graph.vertices.length
    · exact Or.inl (hI.1.symm ▸ List.mem_range.mpr hsmall)
    · have hbound : v < I.graph.vertices.length + 2 * I.graph.edges.length := by
        simpa only [subdivisionGraph, subdivisionSize, List.mem_range] using hv
      let d := (Dart.indexEquiv I.graph).symm ⟨v - I.graph.vertices.length, by omega⟩
      have hi : d.index = v - I.graph.vertices.length :=
        congrArg Fin.val ((Dart.indexEquiv I.graph).apply_symm_apply ⟨_, by omega⟩)
      exact Or.inr ⟨d, by
        rw [(subdivisionDart_endpoints I d).2, hi]
        omega⟩
  have hchanged_supp {e : SubEdge I} (he : changed e) :
      (F.route e).support = (spoke (endDart I e)).support := by
    simp only [F, route, ite_eq_left he, orientSpoke]
    split <;> simp [Route.support_reverse]
  have hbound (d : Dart I.graph) (hd : fixed d.vertex) {x : ℂ}
      (hx : x ∈ (spoke d).support) (ho : x ∉ Metric.ball (D.vertex d.vertex) ρ) :
      x = D.cutPort ρ d :=
    let ⟨_, _, _, _, hb⟩ := hspoke d hd
    Set.mem_singleton_iff.mp (hb ▸ (show x ∈ _ \ _ from ⟨hx, ho⟩))
  have hportClosed (d : Dart I.graph) : D.cutPort ρ d ∈ Metric.closedBall (D.vertex d.vertex) ρ :=
    Metric.mem_closedBall.mpr (hD.dist_cutPort hρ.1.le d).le
  have hportOutside (d : Dart I.graph) : D.cutPort ρ d ∉ Metric.ball (D.vertex d.vertex) ρ := by
    simp [Metric.mem_ball, hD.dist_cutPort hρ.1.le d]
  have hclosed (d : Dart I.graph) (hd : fixed d.vertex) :
      (spoke d).support ⊆ Metric.closedBall (D.vertex d.vertex) ρ := fun x hx =>
    (em (x ∈ Metric.ball (D.vertex d.vertex) ρ)).elim (fun he => Metric.ball_subset_closedBall he)
      fun he => hbound d hd hx he ▸ hportClosed d
  have sameDisk {u v : ℕ} (hu : u ∈ I.graph.vertices) (hv : v ∈ I.graph.vertices) {x : ℂ}
      (hxu : x ∈ Metric.closedBall (D.vertex u) ρ) (hxv : x ∈ Metric.closedBall (D.vertex v) ρ) :
      u = v :=
    by_contra fun hne => Set.disjoint_left.mp (hdisj u hu v hv hne) hxu hxv
  have hsimple (e : SubEdge I) : (F.route e).IsSimple := by
    by_cases he : changed e
    · obtain ⟨_, _, _, hs, _⟩ := hspoke (endDart I e) he.2
      simp only [F, route, ite_eq_left he, orientSpoke]
      split <;> first | exact hs.reverse | exact hs
    · exact (show F.route e = E.route e from hkeep he).symm ▸ hE.simple e
  have hvertex : ∀ e (k : Fin (F.route e).segments) (t : ℝ), t ∈ Set.Icc 0 1 →
      ∀ v ∈ (subdivisionGraph I).vertices, (F.route e).eval k t = F.vertex v →
      ∃ b, (F.route e).AtEnd k t b ∧ Dart.vertex (e, b) = v := by
    intro e k t ht v hv heq
    by_cases he : changed e
    · let d := endDart I e
      have hx : E.vertex v ∈ (spoke d).support :=
        hchanged_supp he ▸ heq ▸ (F.route e).at_mem_support k ht
      have hxball := hclosed d he.2 hx
      have hb : ∃ b, Dart.vertex (e, b) = v := by
        rw [← subdivisionDart_endDart I e he.1]
        rcases hnames v hv with hvOld | ⟨a, ha⟩
        · exact ⟨d.2, (subdivisionDart_endpoints I d).1.trans <|
            sameDisk (horig d) hvOld hxball (hcenter v hvOld ▸ Metric.mem_closedBall_self hρ.1.le)⟩
        · rw [ha, hport a] at hx hxball
          have hsame := sameDisk (horig a) (horig d) (hportClosed a) hxball
          have had := hD.cutPort_injective hρ.1 a d hsame
            (hbound d he.2 hx (hsame ▸ hportOutside a))
          exact ⟨!d.2, (congrArg (fun x => (subdivisionDart I x).reverse.vertex) had.symm).trans
            ha.symm⟩
      obtain ⟨b, hb⟩ := hb
      have hopen : (F.route e).start ≠ (F.route e).finish := by
        change (F.route e).endpoint false ≠ (F.route e).endpoint true
        rw [F.endpoint_eq, F.endpoint_eq]
        exact hE.vertex_ne (hdecl e false) (hdecl e true) (subdivision_endpoint_spec hI e).2
      exact ⟨b, (hsimple e).atEnd_of_eval_eq_endpoint hopen k ht b
        (heq.trans (hb ▸ (F.endpoint_eq e b).symm)), hb⟩
    · have hEq : F.route e = E.route e := hkeep he
      revert k
      rw [hEq]
      exact fun k heq => hE.vertex_contacts e k t ht v hv heq
  have hmeetChanged (e f : SubEdge I) (hne : e ≠ f) (he : changed e) {x : ℂ}
      (hx : x ∈ (F.route e).support) (hy : x ∈ (F.route f).support) :
      ∃ v ∈ (subdivisionGraph I).vertices, x = F.vertex v := by
    let d := endDart I e
    rw [hchanged_supp he] at hx
    by_cases hf : changed f
    · let a := endDart I f
      rw [hchanged_supp hf] at hy
      have hda : d ≠ a := fun heq => hne <|
        (subdivisionDart_endDart I e he.1).symm.trans <|
          (congrArg (fun x => (subdivisionDart I x).1) heq).trans
            (subdivisionDart_endDart I f hf.1)
      have hsame := sameDisk (horig a) (horig d) (hclosed a hf.2 hy) (hclosed d he.2 hx)
      have hcoh : ∀ {v} (hv : a.vertex = v), spoke a = T v ⟨a, hv⟩
        | _, rfl => rfl
      have hne' : (⟨d, rfl⟩ : {b : Dart I.graph // b.vertex = d.vertex}) ≠ ⟨a, hsame⟩ :=
        fun hh => hda (congrArg Subtype.val hh)
      have hpt : x = D.vertex d.vertex := Set.mem_singleton_iff.mp <|
        (hT d.vertex he.2).2 hne' ▸ Set.mem_inter hx (hcoh hsame ▸ hy)
      exact ⟨d.vertex, (subdivisionDart_endpoints I d).1 ▸ hdecl _ _,
        hpt.trans (hcenter _ (horig d)).symm⟩
    · rw [show F.route f = E.route f from hkeep hf] at hy
      have hpt : x = D.cutPort ρ d := by
        by_cases hm : (subdivisionEdgeIndex I f).piece = 1
        · obtain ⟨b, hb, hval⟩ := hmiddle f hm _ (horig d) x hy (hclosed d he.2 hx)
          exact hbound d he.2 hx
            (hval.symm ▸ hb ▸ hportOutside ((subdivisionEdgeIndex I f).original, b))
        · let a := endDart I f
          have hdne : d.vertex ≠ a.vertex := fun h => hf ⟨hm, h ▸ he.2⟩
          rw [← subdivisionDart_endDart I f hm] at hy
          exact (hdne (sameDisk (horig d) (horig a) (hclosed d he.2 hx) (hendSupport a hy))).elim
      exact ⟨(subdivisionDart I d).reverse.vertex, hdecl _ _, hpt.trans (hport d).symm⟩
  have hEmbed : F.IsEmbedding := ⟨hE.vertices_injective, hsimple, hvertex,
    fun e f hne i j s t hs ht heq => by
      by_cases hboth : ¬ changed e ∧ ¬ changed f
      · have heEq : F.route e = E.route e := hkeep hboth.1
        have hfEq : F.route f = E.route f := hkeep hboth.2
        revert i j
        rw [heEq, hfEq]
        exact fun i j heq => hE.edge_contacts e f hne i j s t hs ht heq
      · obtain ⟨v, hv, hvx⟩ : ∃ v ∈ (subdivisionGraph I).vertices,
            (F.route e).eval i s = F.vertex v := by
          by_cases he : changed e
          · exact hmeetChanged e f hne he ((F.route e).at_mem_support i hs)
              (heq.symm ▸ (F.route f).at_mem_support j ht)
          · have hf : changed f := by_contra fun hnf => hboth ⟨he, hnf⟩
            obtain ⟨v, hv, hvx⟩ := hmeetChanged f e hne.symm hf ((F.route f).at_mem_support j ht)
              (heq ▸ (F.route e).at_mem_support i hs)
            exact ⟨v, hv, heq.trans hvx⟩
        obtain ⟨b, hb, hbv⟩ := hvertex e i s hs v hv hvx
        obtain ⟨c, hc, hcv⟩ := hvertex f j t ht v hv (heq.symm.trans hvx)
        exact ⟨b, c, hb, hc, hbv.trans hcv.symm⟩⟩
  refine ⟨F, hEmbed, hcenter, hport, fun d hd => ?_, fun d hd => ?_⟩
  · have hne : ¬ changed (subdivisionDart I d).1 :=
      fun he => Option.not_isSome_iff_eq_none.mpr hd ((hchange d).mp he)
    simpa only [PolygonalDrawing.direction, PolygonalDrawing.germ, F, hkeep hne] using hdir d
  · obtain ⟨_, _, ⟨a, ha, hg⟩, _, _⟩ := hspoke d hd
    refine ⟨a, ha, ?_⟩
    change (route (subdivisionDart I d).1).germ d.2 = _
    rw [hreplace d hd]
    cases d.2 <;> simpa [orientSpoke] using hg

end Cslib.Complexity.Graph.RotationRecognition
