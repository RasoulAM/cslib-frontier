/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT.GeometryData
public import CslibFrontier.Foundations.Geometry.Orthogonal.Separation
public import CslibFrontier.Foundations.Geometry.Orthogonal
import Mathlib.Data.List.GetD

/-!
# Local incidence drawing certificates

`LocalGeometry.Check` certifies finite endpoints, simplicity, contacts and access isolation,
combining per-incidence `LocalGeometry.RowCheck` certificates with `LocalGeometry.AccessCheck`.
`LocalGeometry.check_of_labelled` transports the crossover checks from the original variable
labels into the indexed drawing.
The continuous consequences apply to both ordinary CNF and exact-one gadget drawings.
These arithmetic and continuous certificates are original and assert no clause semantics.
-/

@[expose] public section

namespace Cslib.Complexity.SAT

open Orthogonal

namespace LocalGeometry

/-- Common listed endpoints of two segments are the permitted self-contacts. -/
def segmentEndpoints (a b : Point × Point) : List Point :=
  ([a.1, a.2].filter fun p => p = b.1 ∨ p = b.2)

/-- A decidable finite simplicity certificate for an individual polygonal route. -/
def SimpleCheck (r : Route) : Prop :=
  r.Nodup ∧ ∀ a ∈ r.consecutivePairs, ∀ b ∈ r.consecutivePairs, a ≠ b →
    segmentContactCheck (segmentEndpoints a b) a.1 a.2 b.1 b.2 = true

instance (r : Route) : Decidable (SimpleCheck r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A route that passes the consecutive-bend check also passes the shared endpoint check. -/
private theorem simpleCheck_of_consecutiveContact {r : Route} (hnodup : r.Nodup)
    (h : ∀ a ∈ r.consecutivePairs, ∀ b ∈ r.consecutivePairs, a ≠ b →
      segmentContactCheck (consecutiveContact a b) a.1 a.2 b.1 b.2 = true) : SimpleCheck r := by
  refine ⟨hnodup, fun a ha b hb hne => ?_⟩
  have hcheck := h a ha b hb hne
  unfold segmentContactCheck at hcheck ⊢
  simp only [decide_eq_true_eq] at hcheck ⊢
  rcases hcheck with hd | hd | ⟨hx, hy, hp⟩
  · exact Or.inl hd
  · exact Or.inr (Or.inl hd)
  · refine Or.inr (Or.inr ⟨hx, hy, ?_⟩)
    unfold consecutiveContact at hp
    split_ifs at hp with hab hba
    · rw [List.mem_singleton] at hp
      rw [hp]
      simp [segmentEndpoints, hab]
    · rw [List.mem_singleton] at hp
      rw [hp]
      simp [segmentEndpoints, hba]
    · simp at hp

/-- Endpoint, simplicity, perimeter, and isolation checks for the exterior access routes. -/
structure AccessCheck (g : LocalGeometry) : Prop where
  /-- Each access route has a corresponding terminal variable. -/
  terminals_length : g.accessRoutes.length = g.terminalVariables.length
  /-- Each access route has a corresponding boundary port. -/
  ports_length : g.accessRoutes.length = g.boundaryPorts.length
  /-- Every boundary port lies on the perimeter of `[0, g.size]²`. -/
  ports_perimeter : ∀ p ∈ g.boundaryPorts,
    p.1 = 0 ∨ p.1 = (g.size : ℤ) ∨ p.2 = 0 ∨ p.2 = (g.size : ℤ)
  /-- Every terminal variable index is within `g.variablePositions`. -/
  terminal_lt : ∀ i : Fin g.accessRoutes.length,
    g.terminalVariables.getD i 0 < g.variablePositions.length
  /-- Every access route begins at its designated boundary port. -/
  head : ∀ i : Fin g.accessRoutes.length,
    (g.accessRoutes.getD i []).head? = some (g.boundaryPorts.getD i (0, 0))
  /-- Every access route ends at its designated terminal variable position. -/
  getLast : ∀ i : Fin g.accessRoutes.length,
    (g.accessRoutes.getD i []).getLast? =
      some (g.variablePosition (g.terminalVariables.getD i 0))
  /-- Every access route has proper axis-aligned segments. -/
  orthogonal : ∀ i : Fin g.accessRoutes.length, IsOrthogonal (g.accessRoutes.getD i [])
  /-- Every access route passes the finite simplicity check. -/
  simple : ∀ i : Fin g.accessRoutes.length, SimpleCheck (g.accessRoutes.getD i [])
  /-- Every access route stays inside `[0, g.size]²`. -/
  bounds : ∀ i : Fin g.accessRoutes.length, ∀ p ∈ g.accessRoutes.getD i [],
    0 ≤ p.1 ∧ p.1 ≤ g.size ∧ 0 ≤ p.2 ∧ p.2 ≤ g.size
  /-- Every vertex after the boundary port stays strictly inside `(0, g.size)²`. -/
  tail_bounds : ∀ i : Fin g.accessRoutes.length, ∀ p ∈ (g.accessRoutes.getD i []).tail,
    0 < p.1 ∧ p.1 < g.size ∧ 0 < p.2 ∧ p.2 < g.size
  /-- Every access route meets incidence routes only at its terminal variable. -/
  contact_check : ∀ i : Fin g.accessRoutes.length, ∀ e ∈ g.incidenceRoutes,
    routeContactCheck
      (if e.variableIndex = g.terminalVariables.getD i 0 then
        [g.variablePosition (g.terminalVariables.getD i 0)] else [])
      (g.accessRoutes.getD i []) e.route = true
  /-- Distinct access routes have disjoint supports. -/
  disjoint_check : ∀ i : Fin g.accessRoutes.length, ∀ j : Fin g.accessRoutes.length, i ≠ j →
    routeContactCheck [] (g.accessRoutes.getD i []) (g.accessRoutes.getD j []) = true
  /-- Every access route avoids all non-terminal variable vertices. -/
  variable_avoidance_check : ∀ i : Fin g.accessRoutes.length,
    ∀ w : Fin g.variablePositions.length, w.val ≠ g.terminalVariables.getD i 0 →
      routeContactCheck [] (g.accessRoutes.getD i []) [g.variablePosition w] = true
  /-- Every access route avoids all clause vertices. -/
  clause_avoidance_check : ∀ i : Fin g.accessRoutes.length, ∀ p ∈ g.clausePositions,
    routeContactCheck [] (g.accessRoutes.getD i []) [p] = true

instance (g : LocalGeometry) : Decidable (AccessCheck g) :=
  decidable_of_iff
    (g.accessRoutes.length = g.terminalVariables.length ∧
      g.accessRoutes.length = g.boundaryPorts.length ∧
      (∀ p ∈ g.boundaryPorts,
        p.1 = 0 ∨ p.1 = (g.size : ℤ) ∨ p.2 = 0 ∨ p.2 = (g.size : ℤ)) ∧
      ∀ i : Fin g.accessRoutes.length,
        let r := g.accessRoutes.getD i []
        let v := g.terminalVariables.getD i 0
        v < g.variablePositions.length ∧
          r.head? = some (g.boundaryPorts.getD i (0, 0)) ∧
          r.getLast? = some (g.variablePosition v) ∧
          IsOrthogonal r ∧ SimpleCheck r ∧
          (∀ p ∈ r, 0 ≤ p.1 ∧ p.1 ≤ g.size ∧ 0 ≤ p.2 ∧ p.2 ≤ g.size) ∧
          (∀ p ∈ r.tail, 0 < p.1 ∧ p.1 < g.size ∧ 0 < p.2 ∧ p.2 < g.size) ∧
          (∀ e ∈ g.incidenceRoutes,
            routeContactCheck (if e.variableIndex = v then [g.variablePosition v] else [])
              r e.route = true) ∧
          (∀ j : Fin g.accessRoutes.length, i ≠ j →
            routeContactCheck [] r (g.accessRoutes.getD j []) = true) ∧
          (∀ w : Fin g.variablePositions.length, w.val ≠ v →
            routeContactCheck [] r [g.variablePosition w] = true) ∧
          ∀ p ∈ g.clausePositions, routeContactCheck [] r [p] = true)
    ⟨fun ⟨htl, hpl, hperim, h⟩ =>
      { terminals_length := htl
        ports_length := hpl
        ports_perimeter := hperim
        terminal_lt := fun i => let ⟨x, _⟩ := h i; x
        head := fun i => let ⟨_, x, _⟩ := h i; x
        getLast := fun i => let ⟨_, _, x, _⟩ := h i; x
        orthogonal := fun i => let ⟨_, _, _, x, _⟩ := h i; x
        simple := fun i => let ⟨_, _, _, _, x, _⟩ := h i; x
        bounds := fun i => let ⟨_, _, _, _, _, x, _⟩ := h i; x
        tail_bounds := fun i => let ⟨_, _, _, _, _, _, x, _⟩ := h i; x
        contact_check := fun i => let ⟨_, _, _, _, _, _, _, x, _⟩ := h i; x
        disjoint_check := fun i => let ⟨_, _, _, _, _, _, _, _, x, _⟩ := h i; x
        variable_avoidance_check := fun i => let ⟨_, _, _, _, _, _, _, _, _, x, _⟩ := h i; x
        clause_avoidance_check := fun i => let ⟨_, _, _, _, _, _, _, _, _, _, x⟩ := h i; x },
     fun h =>
      ⟨h.terminals_length, h.ports_length, h.ports_perimeter, fun i =>
        ⟨h.terminal_lt i, h.head i, h.getLast i, h.orthogonal i, h.simple i,
          h.bounds i, h.tail_bounds i, h.contact_check i, h.disjoint_check i,
          h.variable_avoidance_check i, h.clause_avoidance_check i⟩⟩⟩

/-- The checks belonging to one incidence row. Keeping these separate permits one
kernel certificate per route rather than reducing the whole drawing at once. -/
structure RowCheck (g : LocalGeometry) (e : LocalIncidence) : Prop where
  /-- The incident clause index is within `g.clausePositions`. -/
  clause_lt : e.clauseIndex < g.clausePositions.length
  /-- The incident variable index is within `g.variablePositions`. -/
  variable_lt : e.variableIndex < g.variablePositions.length
  /-- The route starts at its incident clause vertex. -/
  head : e.route.head? = some (g.clausePosition e.clauseIndex)
  /-- The route ends at its incident variable vertex. -/
  getLast : e.route.getLast? = some (g.variablePosition e.variableIndex)
  /-- The route has proper axis-aligned segments. -/
  orthogonal : IsOrthogonal e.route
  /-- The route passes the finite simplicity check. -/
  simple : SimpleCheck e.route
  /-- All route points stay inside `[20, g.size - 20]²`. -/
  bounds : ∀ p ∈ e.route, 20 ≤ p.1 ∧ p.1 ≤ (g.size : ℤ) - 20 ∧
    20 ≤ p.2 ∧ p.2 ≤ (g.size : ℤ) - 20
  /-- Distinct incidence routes meet only at shared endpoints. -/
  routes_contact_check : ∀ f ∈ g.incidenceRoutes, e ≠ f →
    routeContactCheck (g.commonEndpoints e f) e.route f.route = true
  /-- The route avoids every nonincident variable vertex. -/
  variable_avoidance_check : ∀ v : Fin g.variablePositions.length, v.val ≠ e.variableIndex →
    routeContactCheck [] e.route [g.variablePosition v] = true
  /-- The route avoids every nonincident clause vertex. -/
  clause_avoidance_check : ∀ i : Fin g.clausePositions.length, i.val ≠ e.clauseIndex →
    routeContactCheck [] e.route [g.clausePosition i] = true

instance (g : LocalGeometry) (e : LocalIncidence) : Decidable (RowCheck g e) :=
  decidable_of_iff
    (e.clauseIndex < g.clausePositions.length ∧ e.variableIndex < g.variablePositions.length ∧
      e.route.head? = some (g.clausePosition e.clauseIndex) ∧
      e.route.getLast? = some (g.variablePosition e.variableIndex) ∧
      IsOrthogonal e.route ∧ SimpleCheck e.route ∧
      (∀ p ∈ e.route, 20 ≤ p.1 ∧ p.1 ≤ (g.size : ℤ) - 20 ∧
        20 ≤ p.2 ∧ p.2 ≤ (g.size : ℤ) - 20) ∧
      (∀ f ∈ g.incidenceRoutes, e ≠ f →
        routeContactCheck (g.commonEndpoints e f) e.route f.route = true) ∧
      (∀ v : Fin g.variablePositions.length, v.val ≠ e.variableIndex →
        routeContactCheck [] e.route [g.variablePosition v] = true) ∧
      ∀ i : Fin g.clausePositions.length, i.val ≠ e.clauseIndex →
        routeContactCheck [] e.route [g.clausePosition i] = true)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
     fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-- The finite certificate refers to graph endpoints, complete routes, and all exterior
accesses. The core lies strictly inside the square cell of side `g.size`. -/
structure Check (g : LocalGeometry) : Prop where
  /-- Variable and clause positions are pairwise distinct. -/
  vertices_nodup : (g.variablePositions ++ g.clausePositions).Nodup
  /-- Every declared variable and clause vertex lies inside `[20, g.size - 20]²`. -/
  vertices_bounds : ∀ p ∈ g.variablePositions ++ g.clausePositions,
    20 ≤ p.1 ∧ p.1 ≤ (g.size : ℤ) - 20 ∧ 20 ≤ p.2 ∧ p.2 ≤ (g.size : ℤ) - 20
  /-- Incidence routes have distinct `(clause, variable)` endpoint pairs. -/
  incidences_nodup : (g.incidenceRoutes.map fun e => (e.clauseIndex, e.variableIndex)).Nodup
  /-- Every incidence route satisfies its per-row certificate. -/
  rows : ∀ e ∈ g.incidenceRoutes, RowCheck g e
  /-- Exterior access routes satisfy `AccessCheck`. -/
  access : AccessCheck g

instance (g : LocalGeometry) : Decidable (Check g) :=
  decidable_of_iff
    ((g.variablePositions ++ g.clausePositions).Nodup ∧
      (∀ p ∈ g.variablePositions ++ g.clausePositions,
        20 ≤ p.1 ∧ p.1 ≤ (g.size : ℤ) - 20 ∧ 20 ≤ p.2 ∧ p.2 ≤ (g.size : ℤ) - 20) ∧
      (g.incidenceRoutes.map fun e => (e.clauseIndex, e.variableIndex)).Nodup ∧
      (∀ e ∈ g.incidenceRoutes, RowCheck g e) ∧
      AccessCheck g)
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
     fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- Assemble an indexed drawing certificate from the corresponding checks on the original
route labels. The vertex index records each label's position in the exhaustive label list. -/
theorem check_of_labelled {ι α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    {g : LocalGeometry}
    {labels : List α} {position : α → Point} {routes : List ι}
    {clause : ι → ℕ} {label : ι → α} {route : ι → Route}
    (hmap : g.incidenceRoutes =
      routes.map fun e => ⟨clause e, labels.idxOf (label e), route e⟩)
    (hlabels : g.variablePositions = labels.map position) (hcomplete : ∀ v, v ∈ labels)
    (hvars : (labels.map position).Nodup) (hclauses : g.clausePositions.Nodup)
    (hdisjoint : ∀ v, position v ∉ g.clausePositions)
    (hvertexBounds : ∀ p ∈ g.variablePositions ++ g.clausePositions,
      20 ≤ p.1 ∧ p.1 ≤ (g.size : ℤ) - 20 ∧ 20 ≤ p.2 ∧ p.2 ≤ (g.size : ℤ) - 20)
    (hincidences : (routes.map fun e => (clause e, label e)).Nodup)
    (hlocal : ∀ e ∈ routes,
      (clause e < g.clausePositions.length ∧
        (route e).head? = some (g.clausePosition (clause e)) ∧
        (route e).getLast? = some (position (label e))) ∧
      IsOrthogonal (route e) ∧
      (∀ p ∈ route e, 20 ≤ p.1 ∧ p.1 ≤ (g.size : ℤ) - 20 ∧
        20 ≤ p.2 ∧ p.2 ≤ (g.size : ℤ) - 20) ∧
      (route e).Nodup ∧
      ∀ a ∈ (route e).consecutivePairs, ∀ b ∈ (route e).consecutivePairs, a ≠ b →
        segmentContactCheck (consecutiveContact a b) a.1 a.2 b.1 b.2 = true)
    (hcontact : ∀ e ∈ routes, ∀ f ∈ routes, e ≠ f →
      routeContactCheck ((if clause e = clause f then [g.clausePosition (clause e)] else []) ++
        (if label e = label f then [position (label e)] else [])) (route e) (route f) = true)
    (havoidVars : ∀ e ∈ routes,
      ∀ v, v ≠ label e → routeContactCheck [] (route e) [position v] = true)
    (havoidClauses : ∀ e ∈ routes,
      ∀ i : Fin g.clausePositions.length, i.val ≠ clause e →
        routeContactCheck [] (route e) [g.clausePosition i] = true)
    (haccesses : AccessCheck g) : Check g := by
  have hlen : g.variablePositions.length = labels.length := by rw [hlabels, List.length_map]
  have hpos (v : α) : g.variablePosition (labels.idxOf v) = position v := by
    have hi := List.idxOf_lt_length_of_mem (hcomplete v)
    rw [variablePosition, hlabels, List.getD_eq_getElem _ _ (List.length_map position ▸ hi),
      List.getElem_map, List.getElem_idxOf]
  have hinj : Function.Injective labels.idxOf :=
    fun _ _ h => (List.idxOf_inj (hcomplete _)).mp h
  refine
    { vertices_nodup := ?_
      vertices_bounds := hvertexBounds
      incidences_nodup := ?_
      rows := ?_
      access := haccesses }
  · rw [hlabels]
    refine hvars.append hclauses (List.disjoint_left.mpr ?_)
    intro p hp
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
    exact hdisjoint v
  · simpa only [hmap, List.map_map, Function.comp_def, Prod.map, id_eq] using
      List.Nodup.map (Function.injective_id.prodMap hinj) hincidences
  · intro e he
    rw [hmap] at he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨hclause, hhead, hlast⟩, horthogonal, hbounds, hnodup, hsimple⟩ := hlocal r hr
    have hindex := hlen.symm ▸ List.idxOf_lt_length_of_mem (hcomplete (label r))
    refine
      { clause_lt := hclause
        variable_lt := hindex
        head := hhead
        getLast := (hpos (label r)).symm ▸ hlast
        orthogonal := horthogonal
        simple := simpleCheck_of_consecutiveContact hnodup hsimple
        bounds := hbounds
        routes_contact_check := ?_
        variable_avoidance_check := ?_
        clause_avoidance_check := havoidClauses r hr }
    · intro f hf hne
      rw [hmap] at hf
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
      have hne' : r ≠ s := fun h => hne (congrArg (fun a =>
        (⟨clause a, labels.idxOf (label a), route a⟩ : LocalIncidence)) h)
      simpa only [commonEndpoints, hinj.eq_iff, hpos] using hcontact r hr s hs hne'
    · intro i hi
      have hil : i.val < labels.length := hlen ▸ i.isLt
      let v := labels[i.val]'hil
      have hvi : labels.idxOf v = i.val := (List.Nodup.of_map _ hvars).idxOf_getElem i.val hil
      have hne : v ≠ label r := fun h => hi (hvi.symm.trans (congrArg labels.idxOf h))
      rw [← hvi, hpos]
      exact havoidVars r hr v hne

/-- The finite simplicity certificate controls full real segment intersections. -/
theorem isSimple_of_check {r : Route} (h : SimpleCheck r) : IsSimple r := by
  refine ⟨h.1, ?_⟩
  intro a ha b hb hne p hp hq
  obtain ⟨q, hq, hpq⟩ := segmentContactCheck_sound (h.2 a ha b hb hne) hp hq
  have hq' := List.mem_filter.mp hq
  have hqa : q = a.1 ∨ q = a.2 := by simpa using hq'.1
  have hqb : q = b.1 ∨ q = b.2 := by simpa using hq'.2
  exact ⟨hqa.elim (fun h => Or.inl (h ▸ hpq)) (fun h => Or.inr (h ▸ hpq)),
    hqb.elim (fun h => Or.inl (h ▸ hpq)) (fun h => Or.inr (h ▸ hpq))⟩

/-- Every checked incidence has its prescribed clause and variable endpoints. -/
theorem incidence_endpoints {g : LocalGeometry} (h : Check g)
    {e : LocalIncidence} (he : e ∈ g.incidenceRoutes) :
    e.clauseIndex < g.clausePositions.length ∧ e.variableIndex < g.variablePositions.length ∧
      e.route.head? = some (g.clausePosition e.clauseIndex) ∧
      e.route.getLast? = some (g.variablePosition e.variableIndex) :=
  let r := h.rows e he
  ⟨r.clause_lt, r.variable_lt, r.head, r.getLast⟩

/-- Every checked incidence is properly orthogonal. -/
theorem incidence_orthogonal {g : LocalGeometry} (h : Check g)
    {e : LocalIncidence} (he : e ∈ g.incidenceRoutes) : IsOrthogonal e.route :=
  (h.rows e he).orthogonal

/-- Every checked incidence is simple over its full continuous support. -/
theorem incidence_isSimple {g : LocalGeometry} (h : Check g)
    {e : LocalIncidence} (he : e ∈ g.incidenceRoutes) : IsSimple e.route :=
  isSimple_of_check (h.rows e he).simple

/-- Checked incidence routes can meet only at a shared clause or variable vertex. -/
theorem routes_contact {g : LocalGeometry} (h : Check g)
    {e f : LocalIncidence} (he : e ∈ g.incidenceRoutes) (hf : f ∈ g.incidenceRoutes)
    (hne : e ≠ f) {p : ℝ × ℝ} (hp : p ∈ support e.route) (hq : p ∈ support f.route) :
    ∃ q ∈ g.commonEndpoints e f, p = realPoint q :=
  routeContactCheck_sound ((h.rows e he).routes_contact_check f hf hne) hp hq

/-- Checked incidences avoid every nonincident variable vertex. -/
theorem variable_not_mem_support {g : LocalGeometry} (h : Check g)
    {e : LocalIncidence} (he : e ∈ g.incidenceRoutes)
    {v : Fin g.variablePositions.length} (hv : v.val ≠ e.variableIndex) :
    realPoint (g.variablePosition v) ∉ support e.route :=
  not_mem_support_of_routeContactCheck ((h.rows e he).variable_avoidance_check v hv)

/-- Checked incidences avoid every nonincident clause vertex. -/
theorem clause_not_mem_support {g : LocalGeometry} (h : Check g)
    {e : LocalIncidence} (he : e ∈ g.incidenceRoutes)
    {i : Fin g.clausePositions.length} (hi : i.val ≠ e.clauseIndex) :
    realPoint (g.clausePosition i) ∉ support e.route :=
  not_mem_support_of_routeContactCheck ((h.rows e he).clause_avoidance_check i hi)

/-- Exterior access routes are simple over their full continuous support. -/
theorem access_isSimple {g : LocalGeometry} (h : Check g) (i : Fin g.accessRoutes.length) :
    IsSimple (g.accessRoutes.getD i []) :=
  isSimple_of_check (h.access.simple i)

/-- Distinct checked accesses have disjoint full real supports. -/
theorem access_disjoint {g : LocalGeometry} (h : Check g)
    {i j : Fin g.accessRoutes.length} (hne : i ≠ j) :
    Disjoint (support (g.accessRoutes.getD i [])) (support (g.accessRoutes.getD j [])) :=
  disjoint_support_of_routeContactCheck (h.access.disjoint_check i j hne)

/-- A checked access meets the core only at its corresponding terminal. -/
theorem access_contact {g : LocalGeometry} (h : Check g)
    {i : Fin g.accessRoutes.length} {e : LocalIncidence} (he : e ∈ g.incidenceRoutes)
    {p : ℝ × ℝ} (hp : p ∈ support (g.accessRoutes.getD i []))
    (hq : p ∈ support e.route) :
    e.variableIndex = g.terminalVariables.getD i 0 ∧
      p = realPoint (g.variablePosition (g.terminalVariables.getD i 0)) :=
  routeContactCheck_ite_sound (h.access.contact_check i e he) hp hq

-- A minimal core with a perimeter boundary port passes `Check`.
example :
    Check
      { size := 180
        variablePositions := [(40, 40)]
        clausePositions := [(40, 60)]
        incidenceRoutes := [⟨0, 0, [(40, 60), (40, 40)]⟩]
        terminalVariables := [0]
        boundaryPorts := [(0, 40)]
        accessRoutes := [[(0, 40), (40, 40)]] } := by
  decide +kernel

-- An interior boundary port is rejected by `Check`.
example :
    ¬ Check
      { size := 180
        variablePositions := [(40, 40)]
        clausePositions := [(40, 60)]
        incidenceRoutes := [⟨0, 0, [(40, 60), (40, 40)]⟩]
        terminalVariables := [0]
        boundaryPorts := [(40, 30)]
        accessRoutes := [[(40, 30), (40, 40)]] } := by
  decide +kernel

-- Isolated vertices outside the core square `[20, g.size - 20]²` are rejected by `Check`.
example :
    ¬ Check
      { size := 180
        variablePositions := [(40, 40), (-10, -10)]
        clausePositions := [(40, 60), (500, 500)]
        incidenceRoutes := [⟨0, 0, [(40, 60), (40, 40)]⟩]
        terminalVariables := [0]
        boundaryPorts := [(0, 40)]
        accessRoutes := [[(0, 40), (40, 40)]] } := by
  decide +kernel

-- Standalone `AccessCheck` rejects mismatched `terminalVariables` lengths.
example :
    ¬ AccessCheck
      { size := 180
        variablePositions := [(40, 40)]
        clausePositions := []
        incidenceRoutes := []
        terminalVariables := [0, 999]
        boundaryPorts := [(0, 40)]
        accessRoutes := [[(0, 40), (40, 40)]] } := by
  decide +kernel

example :
    ¬ AccessCheck
      { size := 180
        variablePositions := [(40, 40)]
        clausePositions := []
        incidenceRoutes := []
        terminalVariables := []
        boundaryPorts := [(0, 40)]
        accessRoutes := [[(0, 40), (40, 40)]] } := by
  decide +kernel

end LocalGeometry

end Cslib.Complexity.SAT
