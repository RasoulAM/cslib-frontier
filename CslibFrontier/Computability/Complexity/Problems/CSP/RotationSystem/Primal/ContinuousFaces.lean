/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Primal.GeneralFaces
public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SubdivisionFaces
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.EdgeSideAccess
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Reflection
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Equality

/-!
# Scope-face walks in continuous embeddings

Geometric turns use only the contact rays of a continuous embedding and the
incident darts. The direction of every designated boundary is read from these
turns. Continuous and polygonal witnesses describe the same ordered instances.
In a connected witness, the designated corners and the marked sides along each
scope give access to one component of the complement, distinct from those of
other scopes. This is an original geometric construction.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL
open Set

variable {Rel V : Type}

/-- Designated oriented face walks in a continuous drawing with vertex-disk contacts.
A nullary constraint has no argument positions. A repeated variable retains each
of its oriented boundary occurrences. -/
structure ContinuousScopeFaceWalks (F : CSP Rel V) {G : Graph}
    {D : G.ContinuousDrawing} (cuts : D.DiskCuts) where
  /-- The directed edge at each actual argument position. -/
  darts : F.Occurrence ↪ G.Dart
  /-- The indices at a vertex are exactly the positions of one variable. -/
  vertex_eq_iff : ∀ o p, (darts o).vertex = (darts p).vertex ↔ o.var = p.var
  /-- The reversed incoming and outgoing rays bound the empty corner of the face. -/
  turn : ∀ o, cuts.IsCounterclockwiseTurn (darts o) (darts (argumentPermutation F o))

/-- The original complement regions reached through the designated scope corners. -/
structure ContinuousScopeFaceWalks.ComplementFaces {F : CSP Rel V} {G : Graph}
    {D : G.ContinuousDrawing} {cuts : D.DiskCuts}
    (walks : ContinuousScopeFaceWalks F cuts) where
  /-- The rotation read from the original disk contacts. -/
  rotation : G.RotationSystem
  /-- The rotation agrees with the order of the original contact rays. -/
  clockwise : cuts.ClockwiseOrder rotation
  /-- Different positive-arity rows have different complement components. -/
  faces : PositiveConstraint F ↪ {C : Set ℂ | ∃ z ∉ D.support,
    connectedComponentIn D.supportᶜ z = C}
  /-- The sector at each indexed argument reaches its own row's region. -/
  corner : ∀ o : F.Occurrence,
    cuts.AccessesFace rotation (walks.darts o)
      (faces ⟨o.constraint, Nat.zero_lt_of_lt o.pos.isLt⟩).val

/-- Access at prescribed marks on the boundary edges of existing complement regions.
The subdivision uses the two literal pieces of each original route. -/
structure ContinuousScopeFaceWalks.MarkedBoundarySides {F : CSP Rel V} {G : Graph}
    {D : G.ContinuousDrawing} {cuts : D.DiskCuts} (walks : ContinuousScopeFaceWalks F cuts)
    (regions : walks.ComplementFaces) (mark : Fin G.edges.length → unitInterval) where
  /-- The graph obtained by subdividing each edge at its mark. -/
  graph : Graph
  /-- The subdivided continuous drawing. -/
  drawing : graph.ContinuousDrawing
  /-- The subdivided drawing is an embedding. -/
  embedding : drawing.IsEmbedding
  /-- Every subdivided edge endpoint is a declared vertex. -/
  endpoints_declared : ∀ v ∈ graph.incidenceVertices, v ∈ graph.vertices
  /-- The original and subdivided drawings have identical support. -/
  support_eq : drawing.support = D.support
  /-- The two indexed pieces of each original edge. -/
  edge : (Fin G.edges.length × Bool) ≃ Fin graph.edges.length
  /-- Each piece follows the corresponding interval of the original route. -/
  route_eq : ∀ e b (t : unitInterval), drawing.route (edge (e, b)) t =
    D.route e (Icc.convexComb (if b then mark e else 0) (if b then 1 else mark e) t)
  /-- Disjoint disk cuts through the subdivision vertices and the old vertices. -/
  diskCuts : drawing.DiskCuts
  /-- The rotation of the subdivided drawing. -/
  rotation : graph.RotationSystem
  /-- The subdivided rotation is given by the order of the contact rays. -/
  clockwise : diskCuts.ClockwiseOrder rotation
  /-- Each oriented face step splits into two steps with the same direction of traversal. -/
  faceNext : Function.Semiconj (Graph.subdivisionFaceDartEquiv edge)
    (Equiv.Perm.doubled regions.rotation.faceNext) rotation.faceNext
  /-- The sector of the second piece at an argument's marked edge reaches the same region
  as the argument's original corner. -/
  side : ∀ o : F.Occurrence, let d := walks.darts o
    let a := Graph.subdivisionFaceDartEquiv edge (d, true)
    drawing.vertex a.vertex = D.route d.1 (mark d.1) ∧
    diskCuts.AccessesFace rotation a
      (regions.faces ⟨o.constraint, Nat.zero_lt_of_lt o.pos.isLt⟩).val

/-- A continuous embedding realizes every nonempty scope as an oriented face walk.
The cuts and the walks are witnesses for the bare instance. -/
@[expose] def AdmitsContinuousScopeFaceDrawing (F : CSP Rel V) : Prop :=
  ∃ (G : Graph) (D : G.ContinuousDrawing) (_ : D.IsEmbedding),
    (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧
    ∃ cuts : D.DiskCuts, Nonempty (ContinuousScopeFaceWalks F cuts)

private def ScopeFaceWalks.continuous {F : CSP Rel V} {G : Graph} {D : G.ContinuousDrawing}
    {r : G.RotationSystem} (walks : ScopeFaceWalks F r) {cuts : D.DiskCuts}
    (hclock : cuts.ClockwiseOrder r) : ContinuousScopeFaceWalks F cuts :=
  ⟨walks.darts, walks.vertex_eq_iff, fun o =>
    (cuts.faceNext_eq_iff_counterclockwiseTurn hclock _ _).mp (walks.successor o)⟩

private theorem ScopeFaceWalks.exists_continuous {F : CSP Rel V} {G : Graph}
    {P : G.PolygonalDrawing} {hP : P.IsEmbedding} (walks : ScopeFaceWalks F hP.rotation)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {ε : ℝ} (hε : 0 < ε) :
    ∃ (cuts : P.toContinuousDrawing.DiskCuts) (w : ContinuousScopeFaceWalks F cuts),
      (∀ v ∈ G.vertices, cuts.radius v < ε) ∧ cuts.ClockwiseOrder hP.rotation ∧
      w.darts = walks.darts := by
  obtain ⟨cuts, hsmall, hcontact, _⟩ := hP.exists_diskCuts_along_germs hG hε
  have hclock : cuts.ClockwiseOrder hP.rotation := by
    simpa only [Graph.ContinuousDrawing.DiskCuts.ClockwiseOrder,
      cuts.direction_eq_of_contact_eq hcontact] using hP.realizes_rotation.clockwise
  exact ⟨cuts, walks.continuous hclock, hsmall, hclock, rfl⟩

/-- On a fixed continuous embedding, scope walks for its stable contact rotation have access
paths from their corners and from any marked interior edge points to the same regions.
The supplied rotation can be compared with the stable rotation using arbitrarily small cuts. -/
theorem ScopeFaceWalks.exists_marked_complement_faces {F : CSP Rel V} {G : Graph}
    {D : G.ContinuousDrawing} {r : G.RotationSystem} (walks : ScopeFaceWalks F r)
    (hD : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hconn : G.induced.Preconnected)
    (hreal : ∀ ε > (0 : ℝ), ∃ cuts : D.DiskCuts,
      (∀ v ∈ G.vertices, cuts.radius v < ε) ∧ cuts.ClockwiseOrder r)
    (hE : G.edges ≠ []) (mark : Fin G.edges.length → unitInterval)
    (hmark : ∀ e, mark e ∈ Ioo 0 1) :
    ∃ (cuts : D.DiskCuts) (w : ContinuousScopeFaceWalks F cuts),
      w.darts = walks.darts ∧
        ∃ regions : w.ComplementFaces,
          regions.rotation = r ∧ Nonempty (w.MarkedBoundarySides regions mark) := by
  obtain ⟨H, B, Q, R, r', s, edge, f, ε, hB, hH, hsupport, _, hroute, hclock, hε, hsmall, hstable,
    hwalk, _, hsep, haccess⟩ :=
    hD.exists_face_map_with_edge_side_accesses hG hE mark hmark
  obtain ⟨A, hA, hAclock⟩ := hreal ε hε
  have hr : r' = r :=
    Graph.RotationSystem.ext_rotate (Equiv.ext ((hstable A hA).rotate_eq hAclock))
  subst r'
  have hQ := hstable Q hsmall
  let w := walks.continuous hQ
  have hinj := r.injective_faceMap_of_preconnected hG hconn
    (fun d e h => (hsep d e h).mp)
  let regions : w.ComplementFaces :=
    ⟨r, hQ, walks.faceEmbedding.trans ⟨f, hinj⟩, fun o => by
      change Q.AccessesFace r (walks.darts o) (f (walks.faceEmbedding _)).val
      rw [walks.faceEmbedding_eq_of_occurrence]
      exact (haccess (walks.darts o)).1⟩
  refine ⟨Q, w, rfl, regions, rfl,
    ⟨⟨H, B, hB, hH, hsupport, edge, hroute, R, s, hclock, hwalk, ?_⟩⟩⟩
  intro o
  let d := walks.darts o
  let a := Graph.subdivisionFaceDartEquiv edge (d, true)
  change B.vertex a.vertex = _ ∧ R.AccessesFace s a (f (walks.faceEmbedding _)).val
  rw [walks.faceEmbedding_eq_of_occurrence]
  exact (haccess d).2

private theorem ScopeFaceWalks.exists_continuous_with_complement_faces {F : CSP Rel V} {G : Graph}
    {P : G.PolygonalDrawing} {hP : P.IsEmbedding} (walks : ScopeFaceWalks F hP.rotation)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hconn : G.induced.Preconnected) :
    ∃ (cuts : P.toContinuousDrawing.DiskCuts) (w : ContinuousScopeFaceWalks F cuts),
      w.darts = walks.darts ∧ ∃ regions : w.ComplementFaces,
        G.edges ≠ [] → ∃ mark : Fin G.edges.length → unitInterval, (∀ e, mark e ∈ Ioo 0 1) ∧
          Nonempty (w.MarkedBoundarySides regions mark) := by
  by_cases hE : G.edges = []
  · obtain ⟨cuts, w, _, hclock, hw⟩ := walks.exists_continuous hG zero_lt_one
    have noOccurrence (o : F.Occurrence) : False := by
      simpa only [hE, List.length_nil, Nat.not_lt_zero] using (walks.darts o).1.isLt
    let _ : IsEmpty (PositiveConstraint F) := ⟨fun i => noOccurrence ⟨i.val, ⟨0, i.property⟩⟩⟩
    exact ⟨cuts, w, hw, ⟨hP.rotation, hclock, Function.Embedding.ofIsEmpty,
      fun o => (noOccurrence o).elim⟩, fun he => (he hE).elim⟩
  · let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hhalf : half ∈ Ioo (0 : unitInterval) 1 :=
      ⟨(by norm_num : (0 : ℝ) < 1 / 2), (by norm_num : (1 / 2 : ℝ) < 1)⟩
    have hreal (ε : ℝ) (hε : 0 < ε) :
        ∃ cuts : P.toContinuousDrawing.DiskCuts,
          (∀ v ∈ G.vertices, cuts.radius v < ε) ∧ cuts.ClockwiseOrder hP.rotation := by
      obtain ⟨cuts, _, hsmall, hclock, _⟩ := walks.exists_continuous hG hε
      exact ⟨cuts, hsmall, hclock⟩
    obtain ⟨cuts, w, hw, regions, _, sides⟩ :=
      walks.exists_marked_complement_faces hP.toContinuousDrawing hG hconn hreal hE
        (fun _ => half) (fun _ => hhalf)
    exact ⟨cuts, w, hw, regions, fun _ => ⟨fun _ => half, fun _ => hhalf, sides⟩⟩

/-- Reading the geometric turns of a continuous drawing or using a polygonal drawing
gives the same planar restriction, with the same indexed occurrences. -/
theorem admitsContinuousScopeFaceDrawing_iff (F : CSP Rel V) :
    AdmitsContinuousScopeFaceDrawing F ↔ AdmitsScopeFaceDrawing F := by
  classical
  constructor
  · rintro ⟨G, D, hD, hG, cuts, ⟨walks⟩⟩
    obtain ⟨r, hz, hr⟩ := cuts.exists_rotation hD hG
    let w : ScopeFaceWalks F r :=
      ⟨walks.darts, walks.vertex_eq_iff, fun o =>
        (cuts.faceNext_eq_iff_counterclockwiseTurn hr _ _).mpr (walks.turn o)⟩
    exact (admitsScopeFaceDrawing_iff_ordered_incidence F).mpr
      (w.exists_ordered_incidence_rotation hG hz)
  · rintro ⟨G, P, hP, hG, ⟨walks⟩⟩
    obtain ⟨cuts, w, _⟩ := walks.exists_continuous hG zero_lt_one
    exact ⟨G, P.toContinuousDrawing, hP.toContinuousDrawing, hG, cuts, ⟨w⟩⟩

/-- Reflecting the drawing permits the other facial orientation with the same indexed
cyclic scope order. The opposite turn is the counterclockwise turn read in reverse. -/
theorem admitsContinuousScopeFaceDrawing_iff_reverse_turns (F : CSP Rel V) :
    AdmitsContinuousScopeFaceDrawing F ↔
      ∃ (G : Graph) (D : G.ContinuousDrawing) (_ : D.IsEmbedding),
        (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧
        ∃ (cuts : D.DiskCuts) (darts : F.Occurrence ↪ G.Dart),
          (∀ o p, (darts o).vertex = (darts p).vertex ↔ o.var = p.var) ∧
          ∀ o, cuts.IsCounterclockwiseTurn (darts (argumentPermutation F o)).reverse
            (darts o).reverse := by
  constructor
  · rintro ⟨G, D, hD, hG, cuts, ⟨w⟩⟩
    exact ⟨G, D.reflect, hD.reflect, hG, cuts.reflect, w.darts, w.vertex_eq_iff, fun o =>
      (cuts.reflect_turn_reverse_iff _ _).mpr (w.turn o)⟩
  · rintro ⟨G, D, hD, hG, cuts, darts, hvars, hturn⟩
    refine ⟨G, D.reflect, hD.reflect, hG, cuts.reflect, ⟨⟨darts, hvars, fun o => ?_⟩⟩⟩
    simpa only [Graph.Dart.reverse_reverse] using (cuts.reflect_turn_reverse_iff _ _).mpr (hturn o)

/-- A continuous scope-face witness using exactly the declared variables.
The preconnected graph is allowed to be empty when there are no declarations.
Nonempty scopes have distinct complement regions and their own marked boundary sides. -/
structure DeclaredContinuousScopeFaceDrawing (F : CSP Rel V) (declared : Finset V) where
  /-- The graph of the scope boundaries. -/
  graph : Graph
  /-- Its continuous plane drawing. -/
  drawing : graph.ContinuousDrawing
  /-- The drawing embeds its indexed edges. -/
  embedding : drawing.IsEmbedding
  /-- Every edge endpoint is a declared vertex. -/
  endpoints_declared : ∀ v ∈ graph.incidenceVertices, v ∈ graph.vertices
  /-- All declared vertices are in one component when the graph is nonempty. -/
  preconnected : graph.induced.Preconnected
  /-- The declaration contains all occurring variables. -/
  cover : ∀ v ∈ F.vars, v ∈ declared
  /-- The variable names biject with the declared graph vertices, including unused variables. -/
  names : declared ≃ graph.vertices.toFinset
  /-- The vertex disks determining the original turns. -/
  cuts : drawing.DiskCuts
  /-- The ordered facial boundary walks. -/
  walks : ContinuousScopeFaceWalks F cuts
  /-- Each argument starts at the vertex named by its variable. -/
  name_eq_vertex : ∀ o, (names ⟨o.var, cover _ o.var_mem⟩).val = (walks.darts o).vertex
  /-- The complement components assigned to the nonempty scopes. -/
  regions : walks.ComplementFaces
  /-- If there are edges, one choice of interior marks identifies the sides along the walks. -/
  markedSides : graph.edges ≠ [] →
    ∃ mark : Fin graph.edges.length → unitInterval, (∀ e, mark e ∈ Ioo 0 1) ∧
      Nonempty (walks.MarkedBoundarySides regions mark)

/-- Any witness on a nonempty declaration has a connected graph. -/
theorem DeclaredContinuousScopeFaceDrawing.connected {F : CSP Rel V} {declared : Finset V}
    (w : DeclaredContinuousScopeFaceDrawing F declared) (hne : declared.Nonempty) :
    w.graph.induced.Connected := by
  obtain ⟨v, hv⟩ := hne
  let a := w.names ⟨v, hv⟩
  exact
    { preconnected := w.preconnected
      nonempty := ⟨⟨a.val, List.mem_toFinset.mp a.property⟩⟩ }

/-- The geometric planarity restriction can use any exact variable declaration covering the
instance. If the declaration is empty, all scopes are nullary and there are no face marks. -/
theorem admitsContinuousScopeFaceDrawing_iff_declared (F : CSP Rel V) {declared : Finset V}
    (cover : ∀ v ∈ F.vars, v ∈ declared) :
    AdmitsContinuousScopeFaceDrawing F ↔
      Nonempty (DeclaredContinuousScopeFaceDrawing F declared) := by
  constructor
  · intro h
    obtain ⟨G, P, hP, hconn, hG, names, walks, hnames⟩ :=
      ((admitsContinuousScopeFaceDrawing_iff F).mp h).exists_on_declaredVars cover
    obtain ⟨cuts, w, hw, regions, marked⟩ :=
      walks.exists_continuous_with_complement_faces hG hconn
    exact ⟨⟨G, P.toContinuousDrawing, hP.toContinuousDrawing, hG, hconn, cover, names, cuts, w,
      fun o => hw.symm ▸ hnames o, regions, marked⟩⟩
  · rintro ⟨w⟩
    exact ⟨w.graph, w.drawing, w.embedding, w.endpoints_declared, w.cuts, ⟨w.walks⟩⟩

end Cslib.Complexity.CSP
