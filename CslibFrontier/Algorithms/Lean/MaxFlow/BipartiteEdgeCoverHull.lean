/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteDegreeCoverHull
import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteEdges
import CslibFrontier.Foundations.Analysis.Convex.GeneratorOptimum
import Mathlib.Data.Matrix.Basic

/-!
# The unit-box bipartite edge-cover polytope

This independent formulation describes the convex hull of bipartite edge-cover indicators
by support constraints, bounds in `[0, 1]`, and lower bounds on the row and column sums.
The unit-demand specialization of the degree-cover region gives both the convex hull and
the exact extreme points. Every real linear objective on a nonempty region attains its
minimum at an edge-cover indicator that is an extreme point.

## Main definitions

* `IsEdgeCover` says that a finite set of graph edges covers every vertex on both sides.
* `edgeCoverPolytope` is the fractional edge-cover region inside the unit box.

## Main results

* `matchingIndicator_mem_edgeCoverPolytope_iff` characterizes feasible indicators.
* `edgeCoverPolytope_eq_convexHull` identifies the region with the hull of edge-cover indicators.
* `extremePoints_edgeCoverPolytope` identifies the extreme points with edge-cover indicators.
* `edgeCoverPolytope_nonempty_iff` characterizes feasibility by the absence of isolated vertices.
* `exists_edgeCover_extremePoint_isLeast` gives an extreme-point minimizer for a signed objective.
* `exists_edgeCover_isLeast_iff` characterizes integral attainment for signed linear objectives.

## References

* `degreeCoverPolytope_eq_convexHull`, `extremePoints_degreeCoverPolytope` and
  `matchingIndicator_mem_degreeCoverPolytope_iff` in `BipartiteDegreeCoverHull.lean`.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset Matrix
open Cslib.Algorithms.Lean.Matroid (bipartiteEdges mem_bipartiteEdges)

variable {L R : Type*}

/-- An edge cover uses only graph edges and meets every vertex on both sides. -/
@[expose] def IsEdgeCover (G : L × R → Bool) (M : Finset (L × R)) : Prop :=
  (∀ e ∈ M, G e = true) ∧ (∀ i, ∃ j, (i, j) ∈ M) ∧ ∀ j, ∃ i, (i, j) ∈ M

/-- The fractional bipartite edge covers with every entry in the unit interval. -/
@[expose] def edgeCoverPolytope [Fintype L] [Fintype R]
    (G : L × R → Bool) : Set (Matrix L R ℝ) :=
  degreeCoverPolytope G (fun _ => 1) (fun _ => 1)

private theorem isDegreeCover_one_iff [DecidableEq L] [DecidableEq R]
    (G : L × R → Bool) (M : Finset (L × R)) :
    IsDegreeCover G (fun _ => 1) (fun _ => 1) M ↔ IsEdgeCover G M := by
  simp only [IsDegreeCover, IsEdgeCover, one_le_card, filter_nonempty_iff]
  constructor
  · rintro ⟨hs, hl, hr⟩
    refine ⟨hs, fun i => ?_, fun j => ?_⟩
    · obtain ⟨⟨i', j⟩, he, rfl⟩ := hl i
      exact ⟨j, he⟩
    · obtain ⟨⟨i, j'⟩, he, rfl⟩ := hr j
      exact ⟨i, he⟩
  · rintro ⟨hs, hl, hr⟩
    refine ⟨hs, fun i => ?_, fun j => ?_⟩
    · obtain ⟨j, he⟩ := hl i
      exact ⟨(i, j), he, rfl⟩
    · obtain ⟨i, he⟩ := hr j
      exact ⟨(i, j), he, rfl⟩

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- An indicator satisfies the unit-box edge-cover constraints exactly when its edge set
covers the graph. -/
theorem matchingIndicator_mem_edgeCoverPolytope_iff (G : L × R → Bool) (M : Finset (L × R)) :
    matchingIndicator M ∈ edgeCoverPolytope G ↔ IsEdgeCover G M := by
  rw [edgeCoverPolytope, matchingIndicator_mem_degreeCoverPolytope_iff, isDegreeCover_one_iff]

/-- The unit-box bipartite edge-cover polytope is the convex hull of edge-cover indicators. -/
theorem edgeCoverPolytope_eq_convexHull (G : L × R → Bool) :
    edgeCoverPolytope G = convexHull ℝ (matchingIndicator '' {M | IsEdgeCover G M}) := by
  simpa only [edgeCoverPolytope, isDegreeCover_one_iff] using
    degreeCoverPolytope_eq_convexHull G (fun _ => 1) (fun _ => 1)

/-- The extreme points of the unit-box bipartite edge-cover polytope are exactly the
indicators of edge covers. -/
theorem extremePoints_edgeCoverPolytope (G : L × R → Bool) :
    (edgeCoverPolytope G).extremePoints ℝ = matchingIndicator '' {M | IsEdgeCover G M} := by
  simpa only [edgeCoverPolytope, isDegreeCover_one_iff] using
    extremePoints_degreeCoverPolytope G (fun _ => 1) (fun _ => 1)

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem exists_edgeCover_iff [Finite L] [Finite R] (G : L × R → Bool) :
    (∃ M, IsEdgeCover G M) ↔ (∀ i, ∃ j, G (i, j) = true) ∧ (∀ j, ∃ i, G (i, j) = true) := by
  constructor
  · rintro ⟨M, hs, hl, hr⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · obtain ⟨j, hj⟩ := hl i
      exact ⟨j, hs _ hj⟩
    · obtain ⟨i, hi⟩ := hr j
      exact ⟨i, hs _ hi⟩
  · rintro ⟨hl, hr⟩
    let _ := Fintype.ofFinite L
    let _ := Fintype.ofFinite R
    exact ⟨bipartiteEdges G, fun _ he => mem_bipartiteEdges.mp he,
      fun i => (hl i).imp fun _ => mem_bipartiteEdges.mpr,
      fun j => (hr j).imp fun _ => mem_bipartiteEdges.mpr⟩

omit [DecidableEq L] [DecidableEq R] in
/-- The unit-box edge-cover region is feasible exactly when every vertex has an incident edge. -/
theorem edgeCoverPolytope_nonempty_iff (G : L × R → Bool) :
    (edgeCoverPolytope G).Nonempty ↔
      (∀ i, ∃ j, G (i, j) = true) ∧ (∀ j, ∃ i, G (i, j) = true) := by
  classical
  rw [edgeCoverPolytope_eq_convexHull, convexHull_nonempty_iff, Set.image_nonempty]
  exact exists_edgeCover_iff G

/-- On a nonempty edge-cover region, a real linear objective attains its minimum at an
edge-cover indicator that is an extreme point. The coefficients may have any sign. -/
theorem exists_edgeCover_extremePoint_isLeast (G : L × R → Bool)
    (objective : Matrix L R ℝ →ₗ[ℝ] ℝ) (hne : (edgeCoverPolytope G).Nonempty) :
    ∃ M, IsEdgeCover G M ∧ matchingIndicator M ∈ (edgeCoverPolytope G).extremePoints ℝ ∧
      IsLeast (objective '' edgeCoverPolytope G) (objective (matchingIndicator M)) := by
  rw [edgeCoverPolytope_eq_convexHull, convexHull_nonempty_iff, Set.image_nonempty] at hne
  obtain ⟨M, hM, hmin⟩ := Cslib.ForMathlib.exists_minimizing_index_convexHull
    (Set.toFinite {M | IsEdgeCover G M}) hne matchingIndicator objective
  have hvertex : matchingIndicator M ∈ (edgeCoverPolytope G).extremePoints ℝ := by
    rw [extremePoints_edgeCoverPolytope]
    exact Set.mem_image_of_mem _ hM
  refine ⟨M, hM, hvertex, ⟨⟨_, extremePoints_subset hvertex, rfl⟩, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [edgeCoverPolytope_eq_convexHull] at hx
  exact hmin x hx

/-- Every real linear objective has a minimum on the unit-box region at an edge-cover indicator
exactly when the graph has no isolated vertices. The objective coefficients may have any sign. -/
theorem exists_edgeCover_isLeast_iff (G : L × R → Bool)
    (objective : Matrix L R ℝ →ₗ[ℝ] ℝ) :
    (∃ M, IsEdgeCover G M ∧
      IsLeast (objective '' edgeCoverPolytope G) (objective (matchingIndicator M))) ↔
      (∀ i, ∃ j, G (i, j) = true) ∧ (∀ j, ∃ i, G (i, j) = true) := by
  refine ⟨fun ⟨M, hM, _⟩ => (exists_edgeCover_iff G).mp ⟨M, hM⟩, ?_⟩
  intro h
  obtain ⟨M, hM, _, hmin⟩ :=
    exists_edgeCover_extremePoint_isLeast G objective ((edgeCoverPolytope_nonempty_iff G).mpr h)
  exact ⟨M, hM, hmin⟩

-- Both edges are forced by the two leaves of the star, and together share the center.
private example :
    let G : Unit × Bool → Bool := fun _ => true
    let M : Finset (Unit × Bool) := {((), false), ((), true)}
    (∀ x ∈ edgeCoverPolytope G, x = matchingIndicator M) ∧
      matchingIndicator M ∈ convexHull ℝ (matchingIndicator '' {N | IsEdgeCover G N}) ∧
      ¬ IsMatching G M := by
  intro G M
  refine ⟨?_, ?_, by decide⟩
  · intro x hx
    ext i j
    cases i
    have hlow : 1 ≤ x () j := by simpa only [Fintype.sum_unique, Nat.cast_one] using hx.2.2.2 j
    have hone := le_antisymm (hx.1 () j).2 hlow
    cases j <;> simpa [matchingIndicator, M] using hone
  · rw [← edgeCoverPolytope_eq_convexHull, matchingIndicator_mem_edgeCoverPolytope_iff]
    unfold IsEdgeCover
    decide

-- A sparse graph consists of a two-leaf star and a separate single edge.
private example :
    let G : Bool × Fin 3 → Bool := fun e => if e.1 then e.2 == 2 else e.2 != 2
    matchingIndicator ({(false, 0), (false, 1), (true, 2)} : Finset (Bool × Fin 3)) ∈
      (edgeCoverPolytope G).extremePoints ℝ := by
  intro G
  rw [extremePoints_edgeCoverPolytope]
  refine ⟨_, ?_, rfl⟩
  unfold IsEdgeCover
  decide

-- Two disconnected edges cover the graph. A positive entry between components is forbidden.
private example :
    let G : Bool × Bool → Bool := fun e => e.1 == e.2
    let H := convexHull ℝ (matchingIndicator '' {M | IsEdgeCover G M})
    matchingIndicator ({(false, false), (true, true)} : Finset (Bool × Bool)) ∈ H ∧
      (of fun (_ _ : Bool) => (1 : ℝ)) ∉ H := by
  intro G H
  dsimp only [H]
  rw [← edgeCoverPolytope_eq_convexHull]
  refine ⟨(matchingIndicator_mem_edgeCoverPolytope_iff _ _).mpr ?_, ?_⟩
  · unfold IsEdgeCover
    decide
  · intro h
    exact one_ne_zero (h.2.1 false true rfl)

-- The midpoint of the two perfect matching indicators in the complete two-by-two graph.
private example :
    let G : Bool × Bool → Bool := fun _ => true
    let x : Matrix Bool Bool ℝ := of fun _ _ => 1 / 2
    x ∈ edgeCoverPolytope G ∧ x ∉ (edgeCoverPolytope G).extremePoints ℝ := by
  intro G x
  refine ⟨by norm_num [edgeCoverPolytope, degreeCoverPolytope, G, x, Fintype.sum_bool], ?_⟩
  rw [extremePoints_edgeCoverPolytope]
  rintro ⟨M, _, hM⟩
  have hentry := congrArg (fun y : Matrix Bool Bool ℝ => y false false) hM
  by_cases he : (false, false) ∈ M <;> norm_num [matchingIndicator, x, he] at hentry

-- The complete two-by-two graph attains the signed minimum at a three-edge cover.
private example :
    let G : Bool × Bool → Bool := fun _ => true
    let M : Finset (Bool × Bool) := {(false, true), (true, false), (true, true)}
    let objective := entryLinearMap ℝ ℝ false false - entryLinearMap ℝ ℝ true true
    IsEdgeCover G M ∧ matchingIndicator M ∈ (edgeCoverPolytope G).extremePoints ℝ ∧
      objective (matchingIndicator M) = -1 ∧
      IsLeast (objective '' edgeCoverPolytope G) (-1) := by
  intro G M objective
  have hM : IsEdgeCover G M := by
    unfold IsEdgeCover
    decide
  have hval : objective (matchingIndicator M) = -1 := by
    change matchingIndicator M false false - matchingIndicator M true true = -1
    norm_num [matchingIndicator, M]
  have hvertex : matchingIndicator M ∈ (edgeCoverPolytope G).extremePoints ℝ := by
    rw [extremePoints_edgeCoverPolytope]
    exact ⟨M, hM, rfl⟩
  refine ⟨hM, hvertex, hval, ⟨⟨_, extremePoints_subset hvertex, hval⟩, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  change -1 ≤ x false false - x true true
  simpa only [zero_sub] using sub_le_sub (hx.1 false false).1 (hx.1 true true).2

-- The single left vertex is isolated when the right side is empty.
private example : edgeCoverPolytope (fun _ : Unit × Fin 0 => false) = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rw [edgeCoverPolytope_nonempty_iff]
  exact fun h => isEmptyElim (h.1 ()).choose

-- The right vertex `true` is isolated although every left vertex has a neighbor.
private example :
    let G : Bool × Bool → Bool := fun e => !e.2
    ¬ (edgeCoverPolytope G).Nonempty ∧ (edgeCoverPolytope G).extremePoints ℝ = ∅ := by
  intro G
  have h : ¬ (edgeCoverPolytope G).Nonempty := by
    rw [edgeCoverPolytope_nonempty_iff]
    rintro ⟨_, hr⟩
    obtain ⟨i, hi⟩ := hr true
    cases hi
  exact ⟨h, by rw [Set.not_nonempty_iff_eq_empty.mp h, extremePoints_empty]⟩

-- With neither side inhabited, the empty cover supplies the unique matrix.
private example :
    matchingIndicator (∅ : Finset (Fin 0 × Fin 0)) ∈
      (edgeCoverPolytope (fun _ => false)).extremePoints ℝ := by
  rw [extremePoints_edgeCoverPolytope]
  refine ⟨∅, ?_, rfl⟩
  unfold IsEdgeCover
  decide

end Cslib.Algorithms.Lean.MaxFlow
