/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatchingHull
public import CslibFrontier.Algorithms.Lean.MaxFlow.WeightedMatching
import CslibFrontier.Foundations.Analysis.Convex.TightGenerators

/-!
# Bipartite matching polytopes with prescribed coverage

In this independent formulation, requiring coverage of selected vertices amounts to saturating
the corresponding rows and columns of the fractional matching polytope. Its convex hull
description then uses only matching indicators that cover those vertices.

## Main definitions

* `matchingPolytopeWithCoverage` imposes unit row and column sums at prescribed vertices.

## Main results

* `matchingIndicator_mem_matchingPolytopeWithCoverage_iff` characterizes feasible indicators.
* `matchingPolytopeWithCoverage_eq_convexHull` gives the hull of indicators with prescribed
  coverage.
* `perfectMatchingPolytope_eq_convexHull` specializes this to coverage of every vertex.

## References

* `Cslib.ForMathlib.convexHull_inter_linearMap_eq` restricts a hull to its tight generators.
* `matchingIndicator_mem_matchingPolytope_iff` and `matchingPolytope_eq_convexHull` in
  `BipartiteMatchingHull.lean`.
* `mem_matchedLeft` and `mem_matchedRight` in `AugmentingPath.lean`, and
  `IsPerfectMatching` in `WeightedMatching.lean`.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset Matrix

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Fractional matchings of `G` with unit sums at the left vertices in `S` and the right
vertices in `T`. -/
@[expose] def matchingPolytopeWithCoverage (G : L × R → Bool) (S : Finset L) (T : Finset R) :
    Set (Matrix L R ℝ) :=
  {x | x ∈ matchingPolytope G ∧ (∀ i ∈ S, ∑ j, x i j = 1) ∧ ∀ j ∈ T, ∑ i, x i j = 1}

private theorem sum_indicator_eq_one_iff {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] (h : ∀ i j, p i → p j → i = j) :
    (∑ i, if p i then (1 : ℝ) else 0) = 1 ↔ ∃ i, p i := by
  simp only [sum_boole, Nat.cast_eq_one, card_eq_one_iff_existsUnique, mem_filter, mem_univ,
    true_and]
  exact ⟨ExistsUnique.exists, fun ⟨i, hi⟩ => ⟨i, hi, fun j hj => h j i hj hi⟩⟩

/-- The selected row and column sums, indexed by the two sets of prescribed vertices. -/
private def coverageSums (S : Finset L) (T : Finset R) :
    Matrix L R ℝ →ₗ[ℝ] (↥S ⊕ ↥T → ℝ) where
  toFun x := Sum.elim (fun i => ∑ j, x i.val j) (fun j => ∑ i, x i j.val)
  map_add' x y := by
    ext (i | j) <;> simp [sum_add_distrib]
  map_smul' a x := by
    ext (i | j) <;> simp [mul_sum]

private theorem mem_coverage_iff {G : L × R → Bool} {S : Finset L} {T : Finset R}
    {x : Matrix L R ℝ} :
    x ∈ matchingPolytopeWithCoverage G S T ↔ x ∈ matchingPolytope G ∧ coverageSums S T x = 1 := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨hr, hc⟩
    funext k
    cases k with
    | inl i => exact hr i i.property
    | inr j => exact hc j j.property
  · exact fun h => ⟨fun i hi => congrFun h (.inl ⟨i, hi⟩), fun j hj => congrFun h (.inr ⟨j, hj⟩)⟩

variable [DecidableEq L] [DecidableEq R]

/-- A matching indicator meets the coverage constraints exactly when the matching covers all
prescribed vertices. -/
theorem matchingIndicator_mem_matchingPolytopeWithCoverage_iff
    (G : L × R → Bool) (S : Finset L) (T : Finset R) (M : Finset (L × R)) :
    matchingIndicator M ∈ matchingPolytopeWithCoverage G S T ↔
      IsMatching G M ∧ S ⊆ matchedLeft M ∧ T ⊆ matchedRight M := by
  change (matchingIndicator M ∈ matchingPolytope G ∧
    (∀ i ∈ S, ∑ j, matchingIndicator M i j = 1) ∧
    ∀ j ∈ T, ∑ i, matchingIndicator M i j = 1) ↔ _
  rw [matchingIndicator_mem_matchingPolytope_iff]
  refine and_congr_right fun hM => and_congr ?_ ?_
  · exact forall₂_congr fun i _ => (sum_indicator_eq_one_iff _ (hM.2.1 i)).trans
      mem_matchedLeft.symm
  · exact forall₂_congr fun j _ => (sum_indicator_eq_one_iff _ (fun i k => hM.2.2 i k j)).trans
      mem_matchedRight.symm

/-- Fractional matchings with prescribed coverage form the convex hull of indicators of
matchings that cover those vertices. -/
theorem matchingPolytopeWithCoverage_eq_convexHull
    (G : L × R → Bool) (S : Finset L) (T : Finset R) :
    matchingPolytopeWithCoverage G S T =
      convexHull ℝ (matchingIndicator '' {M | IsMatching G M ∧
        S ⊆ matchedLeft M ∧ T ⊆ matchedRight M}) := by
  let V : {M // IsMatching G M} → Matrix L R ℝ := fun M => matchingIndicator M.val
  have hmem (M) : V M ∈ matchingPolytope G :=
    (matchingIndicator_mem_matchingPolytope_iff G _).mpr M.property
  have hle (M) : coverageSums S T (V M) ≤ 1 := by
    rintro (i | j)
    · exact (hmem M).2.2.1 i
    · exact (hmem M).2.2.2 j
  have hrange : matchingPolytope G = convexHull ℝ (Set.range V) := by
    rw [matchingPolytope_eq_convexHull, Set.image_eq_range]
    rfl
  have hface : matchingPolytopeWithCoverage G S T =
      matchingPolytope G ∩ {x | coverageSums S T x = 1} := Set.ext fun _ => mem_coverage_iff
  rw [hface, hrange, Cslib.ForMathlib.convexHull_inter_linearMap_eq hle]
  congr 1
  ext x
  constructor
  · rintro ⟨M, hm, rfl⟩
    exact ⟨M.val, (matchingIndicator_mem_matchingPolytopeWithCoverage_iff G S T _).mp
      (mem_coverage_iff.mpr ⟨hmem M, hm⟩), rfl⟩
  · rintro ⟨M, hm, rfl⟩
    exact ⟨⟨M, hm.1⟩, (mem_coverage_iff.mp
      ((matchingIndicator_mem_matchingPolytopeWithCoverage_iff G S T _).mpr hm)).2, rfl⟩

/-- Fractional matchings saturating every vertex form the convex hull of perfect matching
indicators. -/
theorem perfectMatchingPolytope_eq_convexHull (G : L × R → Bool) :
    matchingPolytopeWithCoverage G univ univ =
      convexHull ℝ (matchingIndicator '' {M | IsPerfectMatching G M}) := by
  rw [matchingPolytopeWithCoverage_eq_convexHull]
  simp only [Finset.univ_subset_iff, IsPerfectMatching]

-- A single edge can cover prescribed vertices on both sides while leaving other vertices free.
private example :
    let G : Bool × Fin 3 → Bool := fun _ => true
    let M : Finset (Bool × Fin 3) := {(false, 1)}
    matchingIndicator M ∈ matchingPolytopeWithCoverage G {false} {1} ∧
      matchingIndicator M ∉ matchingPolytopeWithCoverage G univ univ := by
  intro G M
  rw [matchingIndicator_mem_matchingPolytopeWithCoverage_iff,
    matchingIndicator_mem_matchingPolytopeWithCoverage_iff]
  constructor <;> decide

-- The only left vertex is isolated, so its row cannot be saturated.
private example :
    matchingPolytopeWithCoverage (fun _ : Unit × Unit => false) univ univ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hzero := hx.1.2.1 () () rfl
  have hone := hx.2.1 () (mem_univ ())
  simp [hzero] at hone

end Cslib.Algorithms.Lean.MaxFlow
