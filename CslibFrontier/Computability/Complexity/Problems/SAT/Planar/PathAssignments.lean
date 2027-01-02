/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.Paths
public import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.PathPolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.Incidence.Degree
import CslibFrontier.Computability.Geometry.Orthogonal.PointPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Source labels on canonical paths

At an ordinary cell, all retained paths carry the same source label. At a crossing, the
horizontal and vertical paths can carry different labels, but each axis has only one source.
These facts let the paired compiler find the source of a wire value by a finite path scan.

## Main definitions

* `Cslib.Complexity.SAT.PlanarCompile.pathSource?`: find the source of an ordinary cell
  or crossing axis.

## Main results

* `Cslib.Complexity.SAT.PlanarCompile.occurrencePath_crossing_straight`.
* `Cslib.Complexity.SAT.PlanarCompile.source_center_not_crossing`.
* `Cslib.Complexity.SAT.PlanarCompile.ordinary_cell_source_eq`.
* `Cslib.Complexity.SAT.PlanarCompile.crossing_axis_occurrence_eq`.
* `Cslib.Complexity.SAT.PlanarCompile.pathSource?_ordinary`.
* `Cslib.Complexity.SAT.PlanarCompile.pathSource?_axis`.
* `Cslib.Complexity.SAT.PlanarCompile.computableInPolyTime_pathSource?`.

## References

These are the shared canonical incidence-path constructions and certificates.
-/

public section

namespace Cslib.Complexity.SAT.PlanarCompile

open Cslib.Logic.PL Cslib.Logic.PL.CNF Orthogonal
open Turing.MultiTapeTM

/-- The actual graph edge has the occurrence's original variable and clause labels. -/
theorem occurrence_edgeEndpoint {φ : CNF ℕ} {o : Occurrence ℕ}
    (ho : o ∈ Cslib.Logic.PL.occurrences φ) (side : Bool) :
    (SAT.incidenceGraph φ).edgeEndpoint ((Cslib.Logic.PL.occurrences φ).idxOf o) side =
      if side then φ.distinctVars.length + o.clause else φ.distinctVars.idxOf o.lit.1 := by
  unfold Graph.edgeEndpoint
  rw [List.getD_eq_getElem _ _ (occurrence_index_lt ho)]
  simp only [SAT.incidenceGraph, List.getElem_map,
    List.getElem_idxOf (List.idxOf_lt_length_of_mem ho)]

private theorem occurrence_index_lt_paths {φ : CNF ℕ} {o : Occurrence ℕ}
    (ho : o ∈ Cslib.Logic.PL.occurrences φ) :
    (Cslib.Logic.PL.occurrences φ).idxOf o < (paths φ).length := by
  simpa only [paths_eq_unitPaths, Graph.unitPaths_length] using occurrence_index_lt ho

/-- A selected crossing is traversed straight along one coordinate axis by each occupying path. -/
theorem occurrencePath_crossing_straight {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) (hv : ∀ v, φ.vars.count v ≤ 3)
    {o : Occurrence ℕ} (ho : o ∈ Cslib.Logic.PL.occurrences φ)
    {p : Point} (hp : p ∈ crossingSites φ) (hpi : p ∈ occurrencePath φ o) :
    StraightThrough (occurrencePath φ o) p (1, 0) ∨
      StraightThrough (occurrencePath φ o) p (0, 1) := by
  have hsite := (mem_crossingSites φ p).1 hp
  obtain ⟨j, hj, hji, hpj⟩ := List.exists_other_index_of_two_le_filter_contains (paths φ) p
    ((Cslib.Logic.PL.occurrences φ).idxOf o) hsite.2.2
  have hpj' : p ∈ (SAT.incidenceGraph φ).unitPath j := by
    rwa [Graph.unitPath, ← paths_eq_unitPaths, List.getD_eq_getElem _ _ hj]
  exact (Graph.unitPath_crossing_neighbors (SAT.incidenceGraph φ)
      (fun _ he => SAT.incidenceGraph_endpoints he) (fun _ he => SAT.incidenceGraph_loopless he)
      (SAT.incidenceGraph_degree_le hw hv) (occurrence_index_lt ho)
      (by simpa only [paths_eq_unitPaths, Graph.unitPaths_length] using hj) (Ne.symm hji)
      hsite.2.1 (occurrencePath_eq_unitPath φ o ▸ hpi) hpj').imp
    ((occurrencePath_eq_unitPath φ o).symm ▸ ·.1) ((occurrencePath_eq_unitPath φ o).symm ▸ ·.1)

private theorem source_center_mem_positions {φ : CNF ℕ} {o : Occurrence ℕ}
    (ho : o ∈ Cslib.Logic.PL.occurrences φ) :
    Layout.center (φ.distinctVars.idxOf o.lit.1) ∈ (SAT.incidenceGraph φ).orthogonalPositions := by
  have hvar := List.idxOf_lt_length_of_mem
    (CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences ho))
  refine List.mem_map.mpr ⟨_, List.mem_range.mpr ?_, rfl⟩
  simp only [SAT.incidenceGraph, List.length_range]
  omega

/-- The initial source center is excluded from the actual selected crossing list. -/
theorem source_center_not_crossing {φ : CNF ℕ} {o : Occurrence ℕ}
    (ho : o ∈ Cslib.Logic.PL.occurrences φ) :
    Layout.center (φ.distinctVars.idxOf o.lit.1) ∉ crossingSites φ :=
  fun hp => ((mem_crossingSites φ _).1 hp).2.1 (source_center_mem_positions ho)

/-- Dropping the clause endpoint leaves the source center on its occurrence path. -/
theorem source_center_mem_dropLast {φ : CNF ℕ} {o : Occurrence ℕ}
    (ho : o ∈ Cslib.Logic.PL.occurrences φ) :
    Layout.center (φ.distinctVars.idxOf o.lit.1) ∈ (occurrencePath φ o).dropLast := by
  have hlen := occurrencePath_length_ge_two ho
  have hhead := (occurrencePath_endpoints ho).1
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
  rw [← Option.some.inj hhead, ← List.getElem_dropLast (by simp only [List.length_dropLast]; omega)]
  exact List.getElem_mem _

private theorem path_mem_paths_get {φ : CNF ℕ} {o : Occurrence ℕ}
    (ho : o ∈ Cslib.Logic.PL.occurrences φ) {p : Point} (hp : p ∈ occurrencePath φ o) :
    p ∈ (paths φ)[(Cslib.Logic.PL.occurrences φ).idxOf o]'(occurrence_index_lt_paths ho) := by
  unfold occurrencePath at hp
  rwa [List.getD_eq_getElem _ _ (occurrence_index_lt_paths ho)] at hp

/-- Two different occurrence paths sharing an ordinary cell meet at a declared vertex center. -/
theorem shared_ordinary_cell_center {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) (hv : ∀ v, φ.vars.count v ≤ 3)
    {o t : Occurrence ℕ} (ho : o ∈ Cslib.Logic.PL.occurrences φ)
    (ht : t ∈ Cslib.Logic.PL.occurrences φ) (hot : o ≠ t) {p : Point}
    (hp : p ∉ crossingSites φ) (hpo : p ∈ occurrencePath φ o)
    (hpt : p ∈ occurrencePath φ t) : p ∈ (SAT.incidenceGraph φ).orthogonalPositions := by
  by_contra hc
  have hij : (Cslib.Logic.PL.occurrences φ).idxOf o ≠
      (Cslib.Logic.PL.occurrences φ).idxOf t := fun he => hot ((List.idxOf_inj ho).1 he)
  have hcandidate := Graph.unitPath_shared_mem_crossingCandidates (SAT.incidenceGraph φ)
    (fun _ he => SAT.incidenceGraph_endpoints he)
    (fun _ he => SAT.incidenceGraph_loopless he) (SAT.incidenceGraph_degree_le hw hv)
    (occurrence_index_lt ho) (occurrence_index_lt ht) hij hc
    (by simpa only [occurrencePath_eq_unitPath] using hpo)
    (by simpa only [occurrencePath_eq_unitPath] using hpt)
  exact hp ((mem_crossingSites φ p).2 ⟨hcandidate, hc,
    (List.two_le_filter_contains_iff (paths φ) p).2
      ⟨_, _, occurrence_index_lt_paths ho, occurrence_index_lt_paths ht,
        hij, path_mem_paths_get ho hpo, path_mem_paths_get ht hpt⟩⟩)

/-- No retained wire cell is the clause-center endpoint removed by `dropLast`. -/
theorem clause_center_not_mem_dropLast {φ : CNF ℕ} {o : Occurrence ℕ}
    (ho : o ∈ Cslib.Logic.PL.occurrences φ) :
    Layout.center (φ.distinctVars.length + o.clause) ∉ (occurrencePath φ o).dropLast := by
  intro hp
  obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hp
  have hlen := occurrencePath_length_ge_two ho
  have hklt : k < (occurrencePath φ o).length - 1 := by simpa only [List.length_dropLast] using hk
  have hlast := (occurrencePath_endpoints ho).2
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
  have hidx := (occurrencePath_nodup ho).getElem_inj_iff.1
    ((List.getElem_dropLast hk).symm.trans (heq.trans (Option.some.inj hlast).symm))
  omega

/-- A retained cell at a declared center is the source-variable center of its occurrence. -/
theorem dropLast_center_eq_source {φ : CNF ℕ} {o : Occurrence ℕ}
    (ho : o ∈ Cslib.Logic.PL.occurrences φ) {p : Point}
    (hp : p ∈ (occurrencePath φ o).dropLast)
    (hc : p ∈ (SAT.incidenceGraph φ).orthogonalPositions) :
    p = Layout.center (φ.distinctVars.idxOf o.lit.1) := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
  simp only [SAT.incidenceGraph, List.length_range] at hw
  have hidx : (SAT.incidenceGraph φ).vertices.idxOf w = w := by
    simpa only [SAT.incidenceGraph, List.getElem_range] using
      List.getElem_idxOf (List.idxOf_lt_length_of_mem hw)
  have h := (Graph.unitPath_declared_center_iff (SAT.incidenceGraph φ)
    (fun _ he => SAT.incidenceGraph_endpoints he)
    (fun _ he => SAT.incidenceGraph_loopless he) (occurrence_index_lt ho) hw).1
    (by rw [hidx]; simpa only [occurrencePath_eq_unitPath] using List.dropLast_subset _ hp)
  simp only [SAT.incidenceGraph, List.getElem_map,
    List.getElem_idxOf (List.idxOf_lt_length_of_mem ho)] at h
  exact congrArg Layout.center
    (h.resolve_right fun h => clause_center_not_mem_dropLast ho (h ▸ hp))

/-- All occurrences using an ordinary retained cell have the same original variable. -/
theorem ordinary_cell_source_eq {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) (hv : ∀ v, φ.vars.count v ≤ 3)
    {o t : Occurrence ℕ} (ho : o ∈ Cslib.Logic.PL.occurrences φ)
    (ht : t ∈ Cslib.Logic.PL.occurrences φ) {p : Point} (hp : p ∉ crossingSites φ)
    (hpo : p ∈ (occurrencePath φ o).dropLast)
    (hpt : p ∈ (occurrencePath φ t).dropLast) : o.lit.1 = t.lit.1 := by
  by_cases hot : o = t
  · rw [hot]
  have hc := shared_ordinary_cell_center hw hv ho ht hot hp
    (List.dropLast_subset _ hpo) (List.dropLast_subset _ hpt)
  have hx := congrArg Prod.fst ((dropLast_center_eq_source ho hpo hc).symm.trans
    (dropLast_center_eq_source ht hpt hc))
  simp only [Layout.center] at hx
  exact (List.idxOf_inj (CNF.mem_distinctVars.mpr
    (Cslib.Logic.PL.variable_mem_of_mem_occurrences ho))).1 (by omega)

/-- Two straight passages of a duplicate-free route through the same point are parallel. -/
private theorem straight_parallel {r : Route} (hn : r.Nodup) {p d e : Point} (hp : p ∈ r)
    (hd : StraightThrough r p d) (he : StraightThrough r p e) : d = e ∨ d = -e := by
  obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨_, _, hdn⟩ := hd.getD_neighbors hn hk heq
  obtain ⟨_, _, hen⟩ := he.getD_neighbors hn hk heq
  rcases hdn with ⟨hd', _⟩ | ⟨hd', _⟩ <;> rcases hen with ⟨he', _⟩ | ⟨he', _⟩
  all_goals
    have h := hd'.symm.trans he'
    simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.fst_neg, Prod.snd_neg] at h ⊢
    omega

/-- At a crossing, at most one occurrence path goes straight through in a given direction. -/
theorem crossing_axis_occurrence_eq {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) (hv : ∀ v, φ.vars.count v ≤ 3)
    {o t : Occurrence ℕ} (ho : o ∈ Cslib.Logic.PL.occurrences φ)
    (ht : t ∈ Cslib.Logic.PL.occurrences φ) {p d : Point}
    (hp : p ∈ crossingSites φ) (hpo : p ∈ occurrencePath φ o)
    (hpt : p ∈ occurrencePath φ t) (hs : StraightThrough (occurrencePath φ o) p d)
    (hts : StraightThrough (occurrencePath φ t) p d) : o = t := by
  by_contra hot
  have hij : (Cslib.Logic.PL.occurrences φ).idxOf o ≠
      (Cslib.Logic.PL.occurrences φ).idxOf t := fun he => hot ((List.idxOf_inj ho).1 he)
  have hn := Graph.unitPath_crossing_neighbors (SAT.incidenceGraph φ)
    (fun _ he => SAT.incidenceGraph_endpoints he)
    (fun _ he => SAT.incidenceGraph_loopless he) (SAT.incidenceGraph_degree_le hw hv)
    (occurrence_index_lt ho) (occurrence_index_lt ht) hij
    ((mem_crossingSites φ p).1 hp).2.1
    (by simpa only [occurrencePath_eq_unitPath] using hpo)
    (by simpa only [occurrencePath_eq_unitPath] using hpt)
  rw [← occurrencePath_eq_unitPath, ← occurrencePath_eq_unitPath] at hn
  rcases hn with ⟨hoa, hta⟩ | ⟨hoa, hta⟩
  all_goals
    have h1 := straight_parallel (occurrencePath_nodup ho) hpo hs hoa
    have h2 := straight_parallel (occurrencePath_nodup ht) hpt hts hta
    simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg] at h1 h2
    omega

private def hasTriple (r : Route) (a b c : Point) : Bool :=
  (List.range (r.length - 2)).any fun i =>
    (r[i]? == some a) && ((r[i + 1]? == some b) && (r[i + 2]? == some c))

private theorem hasTriple_eq_true {r : Route} {a b c : Point} :
    hasTriple r a b c = true ↔ [a, b, c] <:+: r := by
  rw [List.infix_iff_getElem?]
  simp only [hasTriple, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    List.length_cons, List.length_nil]
  constructor
  · rintro ⟨i, hi, ha, hb, hc⟩
    refine ⟨i, by omega, ?_⟩
    intro j hj
    change j < 3 at hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · simpa using ha
    · simpa [Nat.add_comm] using hb
    · simpa [Nat.add_comm] using hc
  · rintro ⟨i, hi, h⟩
    have ha := h 0 (by decide)
    have hb := h 1 (by decide)
    have hc := h 2 (by decide)
    change r[0 + i]? = some a at ha
    change r[1 + i]? = some b at hb
    change r[2 + i]? = some c at hc
    exact ⟨i, by omega, by simpa only [Nat.zero_add] using ha,
      by simpa only [Nat.add_comm] using hb, by simpa only [Nat.add_comm] using hc⟩

private def straightThroughB (r : Route) (p d : Point) : Bool :=
  hasTriple r (p - d) p (p + d) || hasTriple r (p + d) p (p - d)

private theorem straightThroughB_eq_true {r : Route} {p d : Point} :
    straightThroughB r p d = true ↔ StraightThrough r p d := by
  simp only [straightThroughB, Bool.or_eq_true, hasTriple_eq_true, StraightThrough]

private def pathMatches (φ : CNF ℕ) (p : Point) (axis : Option Point) (o : Occurrence ℕ) : Bool :=
  let r := occurrencePath φ o
  axis.elim (decide (p ∈ r.dropLast)) (straightThroughB r p)

/-- Find the source label of the first matching occurrence path. With no axis, look among the
retained points; with an axis, require the path to pass straight through the point on that axis. -/
def pathSource? (φ : CNF ℕ) (p : Point) (axis : Option Point) : Option ℕ :=
  ((Cslib.Logic.PL.occurrences φ).find? (pathMatches φ p axis)).map fun o => o.lit.1

private theorem pathSource?_eq {φ : CNF ℕ} {p : Point} {d : Option Point}
    {o : Occurrence ℕ} (ho : o ∈ Cslib.Logic.PL.occurrences φ)
    (hm : pathMatches φ p d o = true)
    (heq : ∀ t ∈ Cslib.Logic.PL.occurrences φ, pathMatches φ p d t = true → t.lit.1 = o.lit.1) :
    pathSource? φ p d = some o.lit.1 := by
  unfold pathSource?
  cases hfind : (Cslib.Logic.PL.occurrences φ).find? (pathMatches φ p d) with
  | none => exact False.elim ((List.find?_eq_none.mp hfind o ho) hm)
  | some t =>
    exact congrArg some (heq t (List.mem_of_find?_eq_some hfind) (List.find?_some hfind))

/-- The path lookup at a declared source center reads that variable, without degree bounds. -/
theorem pathSource?_source_center {φ : CNF ℕ} {o : Occurrence ℕ}
    (ho : o ∈ Cslib.Logic.PL.occurrences φ) :
    pathSource? φ (Layout.center (φ.distinctVars.idxOf o.lit.1)) none = some o.lit.1 := by
  refine pathSource?_eq ho (decide_eq_true (source_center_mem_dropLast ho)) fun t ht hm => ?_
  have he := dropLast_center_eq_source ht (of_decide_eq_true hm) (source_center_mem_positions ho)
  have hx := congrArg Prod.fst he
  simp only [Layout.center] at hx
  exact ((List.idxOf_inj (CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences ho))).1
    (show φ.distinctVars.idxOf o.lit.1 = φ.distinctVars.idxOf t.lit.1 by omega)).symm

/-- The first path through a retained ordinary cell has the same source as every path there. -/
theorem pathSource?_ordinary {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) (hv : ∀ v, φ.vars.count v ≤ 3)
    {o : Occurrence ℕ} (ho : o ∈ Cslib.Logic.PL.occurrences φ) {p : Point}
    (hp : p ∉ crossingSites φ) (hpo : p ∈ (occurrencePath φ o).dropLast) :
    pathSource? φ p none = some o.lit.1 := by
  refine pathSource?_eq ho (decide_eq_true hpo) fun t ht hm => ?_
  exact ordinary_cell_source_eq hw hv ht ho hp (of_decide_eq_true hm) hpo

/-- At a selected crossing the first path straight through an axis has that axis's source. -/
theorem pathSource?_axis {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) (hv : ∀ v, φ.vars.count v ≤ 3)
    {o : Occurrence ℕ} (ho : o ∈ Cslib.Logic.PL.occurrences φ) {p d : Point}
    (hp : p ∈ crossingSites φ) (hs : StraightThrough (occurrencePath φ o) p d) :
    pathSource? φ p (some d) = some o.lit.1 := by
  refine pathSource?_eq ho (straightThroughB_eq_true.mpr hs) fun t ht hm => ?_
  have hmiddle {r : Route} (h : StraightThrough r p d) : p ∈ r := by
    rcases h with h | h <;> exact h.sublist.subset (by simp)
  have ht' := straightThroughB_eq_true.mp hm
  exact congrArg (fun x => x.lit.1)
    (crossing_axis_occurrence_eq hw hv ht ho hp (hmiddle ht') (hmiddle hs) ht' hs)

private theorem computable_hasTriple {A : Type} {input : A ↪ List Bool}
    {r : A → Route} {a b c : A → Point} (hr : ComputableInPolyTime r input encRoute)
    (ha : ComputableInPolyTime a input encPoint) (hb : ComputableInPolyTime b input encPoint)
    (hc : ComputableInPolyTime c input encPoint) :
    ComputableInPolyTime (fun x => hasTriple (r x) (a x) (b x) (c x)) input encBool := by
  unfold hasTriple
  have hr' : ComputableInPolyTime (fun x : A × ℕ => r x.1)
      (encProd input encUnary) (encList encPoint) :=
    hr.comp (.fst _ _)
  have hi := ComputableInPolyTime.snd input encUnary
  refine ComputableInPolyTime.anyWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp (.unary_sub' hr.length_list' (.const 2))) ?_
  have h₀ := ComputableInPolyTime.getElem? (encA := encPoint) hr' hi
  have h₁ := ComputableInPolyTime.getElem? (encA := encPoint) hr' (by fun_prop :
    ComputableInPolyTime (fun x : A × ℕ => x.2 + 1) (encProd input encUnary) encUnary)
  have h₂ := ComputableInPolyTime.getElem? (encA := encPoint) hr' (by fun_prop :
    ComputableInPolyTime (fun x : A × ℕ => x.2 + 2) (encProd input encUnary) encUnary)
  fun_prop

private theorem computable_pathMatches {A : Type} {input : A ↪ List Bool}
    {φ : A → CNF ℕ} {p : A → Point} {d : A → Option Point} {o : A → Occurrence ℕ}
    (hφ : ComputableInPolyTime φ input encCNF) (hp : ComputableInPolyTime p input encPoint)
    (hd : ComputableInPolyTime d input (encSilentOption encPoint))
    (ho : ComputableInPolyTime o input (encOccurrence encNat)) :
    ComputableInPolyTime (fun x => pathMatches (φ x) (p x) (d x) (o x)) input encBool := by
  have hr := computableInPolyTime_occurrencePath.comp (hφ.prod ho)
  have hdrop : ComputableInPolyTime (fun x => (occurrencePath (φ x) (o x)).dropLast)
      input (encList encPoint) := by
    simp only [List.dropLast_eq_take]
    have hr' : ComputableInPolyTime (fun x => occurrencePath (φ x) (o x))
        input (encList encPoint) := hr
    fun_prop
  unfold pathMatches
  refine ComputableInPolyTime.optionElimWithInput hd (.decide_mem hdrop hp) ?_
  have hf := ComputableInPolyTime.fst input encPoint
  have hq := hp.comp hf
  have ha : ComputableInPolyTime (fun x : A × Point => p x.1 - x.2)
      (encProd input encPoint) encPoint := by
    have hsub : ComputableInPolyTime (fun q : Point × Point =>
        (q.1.1 - q.2.1, q.1.2 - q.2.2)) (encProd encPoint encPoint) encPoint := by
      unfold encPoint
      fun_prop
    exact hsub.comp (hq.prod (.snd _ _))
  have hb := computableInPolyTime_pointAdd.comp (hq.prod (.snd _ _))
  have h₁ := computable_hasTriple (hr.comp hf) ha hq hb
  have h₂ := computable_hasTriple (hr.comp hf) hb hq ha
  unfold straightThroughB
  fun_prop

/-- Path lookup runs in native polynomial time; the search is over syntactic occurrences and
route positions, not over the domain of binary variable labels or coordinates. -/
theorem computableInPolyTime_pathSource? {A : Type} {input : A ↪ List Bool}
    {φ : A → CNF ℕ} {p : A → Point} {d : A → Option Point}
    (hφ : ComputableInPolyTime φ input encCNF) (hp : ComputableInPolyTime p input encPoint)
    (hd : ComputableInPolyTime d input (encSilentOption encPoint)) :
    ComputableInPolyTime (fun x => pathSource? (φ x) (p x) (d x))
      input (encSilentOption encNat) := by
  unfold pathSource?
  have hf := ComputableInPolyTime.fst input (encOccurrence encNat)
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun x o => pathMatches (φ x) (p x) (d x) o)
    ((Cslib.Logic.PL.computableInPolyTime_occurrences encNat).comp hφ)
    (computable_pathMatches (hφ.comp hf) (hp.comp hf) (hd.comp hf) (.snd _ _))
  fun_prop

end Cslib.Complexity.SAT.PlanarCompile
