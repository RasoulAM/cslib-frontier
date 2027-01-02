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
import CslibFrontier.Foundations.Analysis.Convex.TightGenerators
import Mathlib.Data.Matrix.Basic

/-!
# The unit-box bipartite edge-cover polytope

This independent formulation describes the convex hull of bipartite edge-cover indicators
by support constraints, bounds in `[0, 1]`, and lower bounds on the row and column sums.
The unit-demand specialization of the degree-cover region gives both the convex hull and
the exact extreme points. As an application of this hull description, the slice at a lower
bound for a real linear objective is the hull of the edge-cover indicators attaining that
bound. On a nonempty region, every such objective attains its minimum at an extreme point.

## Main definitions

* `IsEdgeCover` says that a finite set of graph edges covers every vertex on both sides.
* `edgeCoverPolytope` is the fractional edge-cover region inside the unit box.

## Main results

* `matchingIndicator_mem_edgeCoverPolytope_iff` characterizes feasible indicators.
* `edgeCoverPolytope_eq_convexHull` identifies the region with the hull of edge-cover indicators.
* `edgeCoverPolytope_objective_eq_convexHull` identifies a lower-bound slice with the hull of
  the edge-cover indicators attaining the bound.
* `extremePoints_edgeCoverPolytope` identifies the extreme points with edge-cover indicators.
* `edgeCoverPolytope_nonempty_iff` characterizes feasibility by the absence of isolated vertices.
* `exists_edgeCover_extremePoint_isLeast` gives an extreme-point minimizer for a signed objective.
* `exists_edgeCover_isLeast_iff` characterizes integral attainment for signed linear objectives.

## References

* `degreeCoverPolytope_eq_convexHull`, `extremePoints_degreeCoverPolytope` and
  `matchingIndicator_mem_degreeCoverPolytope_iff` in `BipartiteDegreeCoverHull.lean`.
* `exists_degreeCover_extremePoint_isLeast` for linear attainment in the degree-cover region.
* `Cslib.ForMathlib.convexHull_image_linearMap_eq` for restricting a hull to its tight generators.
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

/-- The slice at a lower bound on a real linear objective over edge-cover indicators
is the convex hull of the indicators attaining that bound. The bound need not be attained,
and the objective coefficients may have any sign. -/
theorem edgeCoverPolytope_objective_eq_convexHull (G : L × R → Bool)
    (objective : Matrix L R ℝ →ₗ[ℝ] ℝ) (c : ℝ)
    (hc : ∀ M, IsEdgeCover G M → c ≤ objective (matchingIndicator M)) :
    {x | x ∈ edgeCoverPolytope G ∧ objective x = c} =
      convexHull ℝ (matchingIndicator '' {M | IsEdgeCover G M ∧
        objective (matchingIndicator M) = c}) := by
  simpa only [← edgeCoverPolytope_eq_convexHull G, Set.mem_ofPred_eq, LinearMap.neg_apply, neg_inj]
    using Cslib.ForMathlib.convexHull_image_linearMap_eq
      (S := {M | IsEdgeCover G M}) (V := matchingIndicator) (C := -objective) (d := -c)
      (fun M hM => by simpa only [LinearMap.neg_apply, neg_le_neg_iff] using hc M hM)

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
  obtain ⟨M, hvertex, hmin⟩ :=
    exists_degreeCover_extremePoint_isLeast G (fun _ => 1) (fun _ => 1) objective hne
  exact ⟨M, (matchingIndicator_mem_edgeCoverPolytope_iff G M).mp (extremePoints_subset hvertex),
    hvertex, hmin⟩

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

-- Two distinct edge covers tie for the uniform minimum in the complete two-by-two graph.
-- Their midpoint is a fractional minimizer, and the strict lower bound 1 is unattained.
private example :
    let G : Bool × Bool → Bool := fun _ => true
    let x : Matrix Bool Bool ℝ := of fun _ _ => 1 / 2
    let A : Finset (Bool × Bool) := {(false, false), (true, true)}
    let B : Finset (Bool × Bool) := {(false, true), (true, false)}
    let objective := entryLinearMap ℝ ℝ false false + entryLinearMap ℝ ℝ false true +
      entryLinearMap ℝ ℝ true false + entryLinearMap ℝ ℝ true true
    let tight := {M | IsEdgeCover G M ∧ objective (matchingIndicator M) = 2}
    A ≠ B ∧ A ∈ tight ∧ B ∈ tight ∧
      x = (1 / 2 : ℝ) • matchingIndicator A + (1 / 2 : ℝ) • matchingIndicator B ∧
      x ∈ convexHull ℝ (matchingIndicator '' tight) ∧
      x ∈ edgeCoverPolytope G ∧ x ∉ (edgeCoverPolytope G).extremePoints ℝ ∧
      {y | y ∈ edgeCoverPolytope G ∧ objective y = 1} = ∅ := by
  intro G x A B objective tight
  have hbound (M) (hM : IsEdgeCover G M) : 2 ≤ objective (matchingIndicator M) := by
    have h := (matchingIndicator_mem_edgeCoverPolytope_iff G M).mpr hM
    have hrow (i : Bool) : 1 ≤ matchingIndicator M i true + matchingIndicator M i false := by
      simpa only [Fintype.sum_bool, Nat.cast_one] using h.2.2.1 i
    change 2 ≤ matchingIndicator M false false + matchingIndicator M false true +
      matchingIndicator M true false + matchingIndicator M true true
    calc
      (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ _ := add_le_add (hrow false) (hrow true)
      _ = _ := by ac_rfl
  have hA : A ∈ tight := by
    refine ⟨?_, ?_⟩
    · unfold IsEdgeCover
      decide
    · change matchingIndicator A false false + matchingIndicator A false true +
        matchingIndicator A true false + matchingIndicator A true true = 2
      norm_num [A, matchingIndicator]
  have hB : B ∈ tight := by
    refine ⟨?_, ?_⟩
    · unfold IsEdgeCover
      decide
    · change matchingIndicator B false false + matchingIndicator B false true +
        matchingIndicator B true false + matchingIndicator B true true = 2
      norm_num [B, matchingIndicator]
  have hmid : x = (1 / 2 : ℝ) • matchingIndicator A + (1 / 2 : ℝ) • matchingIndicator B := by
    ext i j
    cases i <;> cases j <;> norm_num [x, A, B, matchingIndicator, add_apply, smul_apply]
  have hslice := edgeCoverPolytope_objective_eq_convexHull G objective 2 hbound
  have hx : x ∈ convexHull ℝ (matchingIndicator '' tight) := by
    have hAh : matchingIndicator A ∈ convexHull ℝ (matchingIndicator '' tight) :=
      subset_convexHull ℝ _ ⟨A, hA, rfl⟩
    have hBh : matchingIndicator B ∈ convexHull ℝ (matchingIndicator '' tight) :=
      subset_convexHull ℝ _ ⟨B, hB, rfl⟩
    rw [hmid]
    exact convex_convexHull ℝ _ hAh hBh (by norm_num) (by norm_num) (by norm_num)
  have hxSlice : x ∈ {y | y ∈ edgeCoverPolytope G ∧ objective y = 2} := hslice.symm ▸ hx
  refine ⟨by decide, hA, hB, hmid, hx, hxSlice.1, ?_, ?_⟩
  · rw [extremePoints_edgeCoverPolytope]
    rintro ⟨M, _, hM⟩
    have hentry := congrArg (fun y : Matrix Bool Bool ℝ => y false false) hM
    by_cases he : (false, false) ∈ M <;> norm_num [matchingIndicator, x, he] at hentry
  · have hstrict (M) (hM : IsEdgeCover G M) : 1 < objective (matchingIndicator M) :=
      (by norm_num : (1 : ℝ) < 2).trans_le (hbound M hM)
    rw [edgeCoverPolytope_objective_eq_convexHull G objective 1
      (fun M hM => (hstrict M hM).le)]
    have hempty : {M | IsEdgeCover G M ∧ objective (matchingIndicator M) = 1} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun M ⟨hM, heq⟩ => (hstrict M hM).ne heq.symm
    rw [hempty, Set.image_empty, convexHull_empty]

-- The complete two-by-two graph attains the signed minimum at a three-edge cover.
private example :
    let G : Bool × Bool → Bool := fun _ => true
    let M : Finset (Bool × Bool) := {(false, true), (true, false), (true, true)}
    let objective := entryLinearMap ℝ ℝ false false - entryLinearMap ℝ ℝ true true
    IsEdgeCover G M ∧ matchingIndicator M ∈ (edgeCoverPolytope G).extremePoints ℝ ∧
      objective (matchingIndicator M) = -1 ∧
      IsLeast (objective '' edgeCoverPolytope G) (-1) ∧
      matchingIndicator M ∈ convexHull ℝ (matchingIndicator '' {N | IsEdgeCover G N ∧
        objective (matchingIndicator N) = -1}) := by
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
  have hbound (x) (hx : x ∈ edgeCoverPolytope G) : -1 ≤ objective x := by
    change -1 ≤ x false false - x true true
    simpa only [zero_sub] using sub_le_sub (hx.1 false false).1 (hx.1 true true).2
  refine ⟨hM, hvertex, hval, ⟨⟨_, extremePoints_subset hvertex, hval⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hbound x hx
  · rw [← edgeCoverPolytope_objective_eq_convexHull G objective (-1)
      (fun N hN => hbound _ ((matchingIndicator_mem_edgeCoverPolytope_iff G N).mpr hN))]
    exact ⟨extremePoints_subset hvertex, hval⟩

-- The single left vertex is isolated when the right side is empty.
private example : edgeCoverPolytope (fun _ : Unit × Fin 0 => false) = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rw [edgeCoverPolytope_nonempty_iff]
  exact fun h => isEmptyElim (h.1 ()).choose

-- The right vertex `true` is isolated, so even the zero objective has an empty tight hull.
private example :
    let G : Bool × Bool → Bool := fun e => !e.2
    let objective : Matrix Bool Bool ℝ →ₗ[ℝ] ℝ := 0
    ¬ (edgeCoverPolytope G).Nonempty ∧ (edgeCoverPolytope G).extremePoints ℝ = ∅ ∧
      convexHull ℝ (matchingIndicator '' {M | IsEdgeCover G M ∧
        objective (matchingIndicator M) = 0}) = ∅ := by
  intro G objective
  have h : ¬ (edgeCoverPolytope G).Nonempty := by
    rw [edgeCoverPolytope_nonempty_iff]
    rintro ⟨_, hr⟩
    obtain ⟨i, hi⟩ := hr true
    cases hi
  have hempty := Set.not_nonempty_iff_eq_empty.mp h
  refine ⟨h, by rw [hempty, extremePoints_empty], ?_⟩
  rw [← edgeCoverPolytope_objective_eq_convexHull G objective 0
    (fun _ _ => le_rfl), hempty]
  simp

-- With neither side inhabited, the empty cover supplies the unique matrix.
private example :
    let G : Fin 0 × Fin 0 → Bool := fun _ => false
    let objective : Matrix (Fin 0) (Fin 0) ℝ →ₗ[ℝ] ℝ := 0
    matchingIndicator ∅ ∈ (edgeCoverPolytope G).extremePoints ℝ ∧
      matchingIndicator ∅ ∈ convexHull ℝ (matchingIndicator '' {M | IsEdgeCover G M ∧
        objective (matchingIndicator M) = 0}) := by
  intro G objective
  have hcover : IsEdgeCover G ∅ := by
    unfold IsEdgeCover
    decide
  have hvertex : matchingIndicator ∅ ∈ (edgeCoverPolytope G).extremePoints ℝ := by
    rw [extremePoints_edgeCoverPolytope]
    exact ⟨∅, hcover, rfl⟩
  refine ⟨hvertex, ?_⟩
  rw [← edgeCoverPolytope_objective_eq_convexHull G objective 0 (fun _ _ => le_rfl)]
  exact ⟨extremePoints_subset hvertex, rfl⟩

end Cslib.Algorithms.Lean.MaxFlow
