/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SubdivisionFaces
public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexSectors
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SectorChains
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Subdivision
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SubdivisionCuts
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexStars
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity

/-!
# Access to the two sides of a marked edge interior

Subdividing every edge at a marked point preserves the support. The two directed
pieces of an original dart lie on the same original face. Their complementary
accesses therefore assign both the original corner and the marked side to that
face's component of the original complement.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Metric Set
open RotationCertificate

variable {G : Graph} {D : ContinuousDrawing G}

private theorem sameComponent_subdivision_first {H : Graph}
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hH : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices)
    (vertex : ({v // v ∈ G.vertices} ⊕ Fin G.edges.length) ↪ ℕ)
    (edge : (Fin G.edges.length × Bool) ≃ Fin H.edges.length)
    (hends : ∀ (e : Fin G.edges.length) (b c : Bool),
      H.edgeEndpoint (edge (e, b)) c =
        vertex (if b = c then .inl ⟨G.edgeEndpoint e c,
          RotationSystem.vertex_mem hG (e, c)⟩ else .inr e))
    {d e : G.Dart} (h : SameComponent G d.vertex e.vertex) :
    SameComponent H (subdivisionFaceDartEquiv edge (d, false)).vertex
      (subdivisionFaceDartEquiv edge (e, false)).vertex := by
  let first (a : G.Dart) := subdivisionFaceDartEquiv edge (a, false)
  have hmid (a : G.Dart) : (first a).reverse.vertex = vertex (.inr a.1) := by
    change (subdivisionFaceDartEquiv edge (a, false)).reverse.vertex = _
    rw [subdivisionFaceDartEquiv_reverse_first]
    exact subdivisionFaceDartEquiv_vertex hG vertex edge hends a.reverse true
  have hreverse (a : G.Dart) : SameComponent H (first a).vertex (first a.reverse).vertex := by
    have hleft := RotationSystem.sameComponent_reverse hH (first a)
    have hright := RotationSystem.sameComponent_reverse hH (first a.reverse)
    rw [hmid] at hleft hright
    exact hleft.trans hright.symm
  let reach (a : G.Dart) := SameComponent H (first d).vertex (first a).vertex
  have hver (a b : G.Dart) (hab : a.vertex = b.vertex) : reach a = reach b := by
    have he : (first a).vertex = (first b).vertex := by
      change (subdivisionFaceDartEquiv edge (a, false)).vertex =
        (subdivisionFaceDartEquiv edge (b, false)).vertex
      rw [subdivisionFaceDartEquiv_vertex hG vertex edge hends,
        subdivisionFaceDartEquiv_vertex hG vertex edge hends]
      exact congrArg (fun v : {v // v ∈ G.vertices} => vertex (.inl v)) (Subtype.ext hab)
    simp only [reach, he]
  have hrev (a : G.Dart) : reach a = reach a.reverse :=
    propext ⟨fun ha => ha.trans (hreverse a), fun ha => ha.trans (hreverse a).symm⟩
  change reach e
  rw [← Dart.eq_of_sameComponent reach hver hrev h]
  exact SameComponent.refl (RotationSystem.vertex_mem hH (first d))

/-- Simultaneously realize the sectors at the original corners and at the
marked interior points of a continuous embedding. Every subdivided edge endpoint
is a declared vertex of the subdivided graph. For each directed edge,
both access paths reach the original complement component of its face.
The side at the mark is specified by the clockwise sector of the second
directed piece in the subdivided drawing. The face map separates face orbits
within each original graph component, and the original rotation is stable
for all sufficiently small cuts. -/
theorem IsEmbedding.exists_face_map_with_edge_side_accesses (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hE : G.edges ≠ [])
    (m : Fin G.edges.length → unitInterval) (hm : ∀ e, m e ∈ Ioo 0 1) :
    ∃ (H : Graph) (P : ContinuousDrawing H) (Q : D.DiskCuts) (R : P.DiskCuts)
      (r : RotationSystem G) (s : RotationSystem H)
      (edge : (Fin G.edges.length × Bool) ≃ Fin H.edges.length)
      (f : r.Face → {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C})
      (ε : ℝ),
      P.IsEmbedding ∧ (∀ v ∈ H.incidenceVertices, v ∈ H.vertices) ∧
      P.support = D.support ∧ r.NumericalGenusZero ∧
      (∀ e (b : Bool) (t : unitInterval), P.route (edge (e, b)) t =
        D.route e (Icc.convexComb (if b then m e else 0) (if b then 1 else m e) t)) ∧
      R.ClockwiseOrder s ∧ 0 < ε ∧ (∀ v ∈ G.vertices, Q.radius v < ε) ∧
      (∀ Q' : D.DiskCuts, (∀ v ∈ G.vertices, Q'.radius v < ε) → Q'.ClockwiseOrder r) ∧
      Function.Semiconj (subdivisionFaceDartEquiv edge)
        (Equiv.Perm.doubled r.faceNext) s.faceNext ∧ Function.Surjective f ∧
      (∀ d e, SameComponent G d.vertex e.vertex →
        (f (Quotient.mk _ d) = f (Quotient.mk _ e) ↔ r.faceNext.SameCycle d e)) ∧
      ∀ d : G.Dart,
        Q.AccessesFace r d (f (Quotient.mk _ d)).val ∧
        let a := subdivisionFaceDartEquiv edge (d, true)
        P.vertex a.vertex = D.route d.1 (m d.1) ∧ R.AccessesFace s a (f (Quotient.mk _ d)).val := by
  obtain ⟨H, P, vi, ei, hP, hH, hverts, hends, hpoint, hmark, hroute, hsupport⟩ :=
    h.exists_subdivide_edges hG m hm
  have hHE : H.edges ≠ [] := by
    intro he
    let e : Fin G.edges.length := ⟨0, List.length_pos_iff.mpr hE⟩
    exact Nat.not_lt_zero _ ((ei (e, false)).isLt.trans_eq (congrArg List.length he))
  obtain ⟨_, s, δ, g, x, p, hδ, _, hs, _, hsurj, hsep, hfree, hsector, hface⟩ :=
    hP.exists_face_map_with_sector_accesses hH hHE
  obtain ⟨ε, r, hε, hgenus, _, hr⟩ := h.exists_stable_diskCuts_rotation hG
  obtain ⟨Q, R, hrad, hsmall, hcontact⟩ :=
    hP.exists_compatible_subdivision_cuts hG hH m hm vi ei hverts hends hpoint hroute
      (lt_min hε hδ)
  have hR : ∀ v ∈ H.vertices, R.radius v < δ :=
    fun v hv => (hsmall v hv).trans_le (min_le_right _ _)
  have hQ : ∀ v ∈ G.vertices, Q.radius v < ε := by
    intro v hv
    have hvi := mem_range_self (f := vi) (.inl ⟨v, hv⟩)
    rw [hverts] at hvi
    rw [hrad ⟨v, hv⟩]
    exact (hsmall _ hvi).trans_le (min_le_left _ _)
  let E := subdivisionFaceDartEquiv ei
  obtain ⟨hwalk, hsectors⟩ := DiskCuts.faceNext_and_vertexSector_subdivision (hr Q hQ) (hs R hR)
    hG vi ei hends hpoint hcontact
  have horbit (a b : G.Dart × Bool) : s.faceNext.SameCycle (E a) (E b) ↔
      r.faceNext.SameCycle a.1 b.1 :=
    (Equiv.Perm.sameCycle_equiv_iff E _ _ hwalk a b).trans
      (Equiv.Perm.sameCycle_doubled _ a b)
  let liftFace : r.Face → s.Face :=
    Quotient.map (fun d => E (d, false)) (fun a b hab => (horbit (a, false) (b, false)).mpr hab)
  have hlift : Function.Surjective liftFace := by
    intro F
    obtain ⟨a, rfl⟩ := Quotient.exists_rep F
    obtain ⟨⟨d, b⟩, rfl⟩ := E.surjective a
    exact ⟨Quotient.mk _ d, Quotient.sound ((horbit (d, false) (d, b)).mpr .rfl)⟩
  let transport :
      {C : Set ℂ | ∃ z ∉ P.support, connectedComponentIn P.supportᶜ z = C} ≃
      {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} :=
    Equiv.subtypeEquivRight (fun _ => by rw [hsupport])
  let f := transport ∘ g ∘ liftFace
  have htarget (d : G.Dart) (b : Bool) :
      (f (Quotient.mk _ d)).val = connectedComponentIn P.supportᶜ (x (E (d, b))) := by
    change (g (Quotient.mk _ (E (d, false)))).val = _
    have he : (Quotient.mk _ (E (d, false)) : s.Face) = Quotient.mk _ (E (d, b)) :=
      Quotient.sound ((horbit (d, false) (d, b)).mpr .rfl)
    rw [he, hface]
  refine ⟨H, P, Q, R, r, s, ei, f, ε, hP, hH, hsupport, hgenus, hroute,
    hs R hR, hε, hQ, hr, hwalk, transport.surjective.comp (hsurj.comp hlift), ?_, ?_⟩
  · intro d e hde
    change transport (g (Quotient.mk _ (E (d, false)))) =
      transport (g (Quotient.mk _ (E (e, false)))) ↔ _
    exact transport.injective.eq_iff.trans
      ((hsep _ _ (sameComponent_subdivision_first hG hH vi ei hends hde)).trans
        (horbit (d, false) (e, false)))
  · intro d
    let a := E (d, false)
    have hvert : a.vertex = vi (.inl ⟨d.vertex, RotationSystem.vertex_mem hG d⟩) :=
      subdivisionFaceDartEquiv_vertex hG vi ei hends d false
    have hsource : P.vertex a.vertex = D.vertex d.vertex :=
      (congrArg P.vertex hvert).trans (hpoint _)
    have hradius : R.radius a.vertex = Q.radius d.vertex :=
      (congrArg R.radius hvert).trans (hrad _).symm
    constructor
    · refine ⟨x a, (p a).cast hsource.symm rfl, ?_, ?_, ?_⟩
      · simpa only [hsupport, Path.cast_coe] using hfree a
      · obtain ⟨t, ht, hafter, hangle⟩ := hsector R hR a
        refine ⟨t, ?_, ?_, (hsectors d _).mp ?_⟩
        · simpa only [hsource, hradius, Path.cast_coe] using ht
        · simpa only [hsource, hradius, Path.cast_coe] using hafter
        · simpa only [hsource, Path.cast_coe] using hangle
      · simpa only [hsupport] using htarget d false
    · change P.vertex (E (d, true)).vertex = _ ∧ _
      have hsource' : P.vertex (E (d, true)).vertex = D.route d.1 (m d.1) :=
        (congrArg P.vertex (subdivisionFaceDartEquiv_vertex hG vi ei hends d true)).trans (hmark _)
      exact ⟨hsource', x _, p _, hfree _, hsector R hR _, htarget d true⟩

end Cslib.Complexity.Graph.ContinuousDrawing
