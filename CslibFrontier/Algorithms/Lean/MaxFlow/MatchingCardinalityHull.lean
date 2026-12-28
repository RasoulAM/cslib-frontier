/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatchingHull
import CslibFrontier.Algorithms.Lean.MaxFlow.PerfectMatchingHull
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bipartite matching polytopes at fixed cardinality

This independent formulation describes the slice of the bipartite matching polytope with
integer total weight. Universal dummy right vertices absorb the left row slack. Saturating
all left vertices and all dummy vertices fixes the total weight on the original edges.

## Main results

* `matchingPolytope_cardinality_eq_convexHull` describes the fixed-cardinality slice.
* `matchingPolytope_cardinality_nonempty_iff` gives the corresponding feasibility criterion.

## References

* `matchingPolytopeWithCoverage_eq_convexHull` in `PerfectMatchingHull.lean`.
* `matchingPolytope_eq_convexHull` in `BipartiteMatchingHull.lean`.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset Matrix

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

private theorem sum_matchingIndicator (M : Finset (L × R)) :
    (∑ i, ∑ j, matchingIndicator M i j) = (M.card : ℝ) := by
  rw [← Fintype.sum_prod_type' (fun i j => matchingIndicator M i j)]
  simp only [matchingIndicator, of_apply, sum_boole]
  change ((univ.filter fun e => e ∈ M).card : ℝ) = _
  rw [filter_mem_eq_inter, univ_inter]

omit [DecidableEq L] [DecidableEq R] in
private theorem extend_matchingPolytope {G : L × R → Bool} {x : Matrix L R ℝ}
    (hx : x ∈ matchingPolytope G) (m : ℕ)
    (hm : (∑ i, (1 - ∑ j, x i j)) = (m : ℝ)) :
    let G' : L × (R ⊕ Fin m) → Bool := fun e => Sum.elim (fun j => G (e.1, j)) (fun _ => true) e.2
    let y : Matrix L (R ⊕ Fin m) ℝ :=
      fun i => Sum.elim (x i) (fun _ => (1 - ∑ j, x i j) / (m : ℝ))
    y ∈ matchingPolytopeWithCoverage G' univ (univ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  intro G' y
  obtain ⟨hn, hz, hr, hc⟩ := hx
  have hslack (i : L) : 0 ≤ 1 - ∑ j, x i j := sub_nonneg.mpr (hr i)
  have hrow (i : L) : ∑ j, y i j = 1 := by
    rw [Fintype.sum_sum_type]
    change (∑ j, x i j) + (∑ _ : Fin m, (1 - ∑ j, x i j) / (m : ℝ)) = 1
    by_cases hm0 : m = 0
    · have hi := (sum_eq_zero_iff_of_nonneg (fun p _ => hslack p)).mp
        (hm.trans (by simp [hm0])) i (mem_univ i)
      simp only [hi, zero_div, sum_const_zero, add_zero]
      exact (sub_eq_zero.mp hi).symm
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
      rw [mul_comm, div_mul_cancel₀ _ hm', add_sub_cancel]
  have hdummy (j : Fin m) : ∑ i, y i (.inr j) = 1 := by
    change (∑ i, (1 - ∑ j, x i j) / (m : ℝ)) = 1
    rw [← sum_div, hm, div_self]
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
  refine ⟨⟨?_, ?_, fun i => (hrow i).le, ?_⟩, fun i _ => hrow i, ?_⟩
  · rintro i (j | j)
    · exact hn i j
    · exact div_nonneg (hslack i) (Nat.cast_nonneg m)
  · rintro i (j | j) h
    · exact hz i j h
    · cases h
  · rintro (j | j)
    · exact hc j
    · exact (hdummy j).le
  · intro j hj
    obtain ⟨d, _, rfl⟩ := mem_map.mp hj
    exact hdummy d

omit [DecidableEq L] [DecidableEq R] in
private theorem restrict_matchingPolytope {D : Type*} [Fintype D]
    {G : L × R → Bool} {y : Matrix L (R ⊕ D) ℝ}
    (hy : y ∈ matchingPolytopeWithCoverage
      (fun e => Sum.elim (fun j => G (e.1, j)) (fun _ => true) e.2)
      univ (univ.map ⟨Sum.inr, Sum.inr_injective⟩)) :
    (fun i j => y i (.inl j)) ∈ matchingPolytope G ∧
      (∑ i, ∑ j : R, y i (.inl j)) = (Fintype.card L : ℝ) - (Fintype.card D : ℝ) := by
  obtain ⟨⟨hn, hz, _, hc⟩, hleft, hright⟩ := hy
  have hrow (i : L) : (∑ j : R, y i (.inl j)) + (∑ j : D, y i (.inr j)) = 1 := by
    rw [← Fintype.sum_sum_type]
    exact hleft i (mem_univ i)
  refine ⟨⟨fun i j => hn i (.inl j), fun i j => hz i (.inl j), ?_,
    fun j => hc (.inl j)⟩, ?_⟩
  · intro i
    rw [← hrow i]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ => hn i (.inr j))
  have htotal := sum_congr (s₁ := (univ : Finset L)) rfl (fun i _ => hrow i)
  rw [sum_add_distrib] at htotal
  have hdummy (j : D) : ∑ i, y i (.inr j) = 1 :=
    hright (.inr j) (mem_map.mpr ⟨j, mem_univ j, rfl⟩)
  have hdummyTotal : (∑ i, ∑ j : D, y i (.inr j)) = (Fintype.card D : ℝ) := by
    rw [sum_comm]
    simp [hdummy]
  rw [hdummyTotal] at htotal
  exact eq_sub_of_add_eq (by simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one] using htotal)

/-- Fractional bipartite matchings of total weight `k` are the convex hull of indicators of
matchings with exactly `k` edges. -/
theorem matchingPolytope_cardinality_eq_convexHull (G : L × R → Bool) (k : ℕ) :
    {x | x ∈ matchingPolytope G ∧ (∑ i, ∑ j, x i j) = (k : ℝ)} =
      convexHull ℝ (matchingIndicator '' {M | IsMatching G M ∧ M.card = k}) := by
  let total : Matrix L R ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, ∑ j, x i j
      map_add' := fun x y => by simp only [Matrix.add_apply, sum_add_distrib]
      map_smul' := fun a x => by
        simp only [Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum] }
  have hslice : Convex ℝ {x | x ∈ matchingPolytope G ∧ (∑ i, ∑ j, x i j) = (k : ℝ)} := by
    exact (convex_matchingPolytope G).inter (convex_hyperplane total.isLinear (k : ℝ))
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ hslice)
  · rintro x ⟨hx, hk⟩
    have hle : k ≤ Fintype.card L := by
      have h := sum_le_sum (s := (univ : Finset L)) (fun i _ => hx.2.2.1 i)
      rw [hk] at h
      simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_le] using h
    let m := Fintype.card L - k
    have hm : (m : ℝ) = (Fintype.card L : ℝ) - k := Nat.cast_sub hle
    have hslack : (∑ i, (1 - ∑ j, x i j)) = (m : ℝ) := by
      rw [sum_sub_distrib, hk, hm]
      simp
    have hy := extend_matchingPolytope hx m hslack
    dsimp only at hy
    rw [matchingPolytopeWithCoverage_eq_convexHull] at hy
    let project : Matrix L (R ⊕ Fin m) ℝ →ₗ[ℝ] Matrix L R ℝ :=
      (LinearMap.funLeft ℝ ℝ Sum.inl).compLeft L
    have hx' := Set.mem_image_of_mem project hy
    rw [project.image_convexHull] at hx'
    refine convexHull_mono ?_ hx'
    rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    let N : Finset (L × R) := univ.filter fun e => (e.1, Sum.inl e.2) ∈ M
    have hN : project (matchingIndicator M) = matchingIndicator N := by
      ext i j
      change (if (i, Sum.inl j) ∈ M then (1 : ℝ) else 0) = if (i, j) ∈ N then 1 else 0
      simp [N]
    have hp := restrict_matchingPolytope
      ((matchingIndicator_mem_matchingPolytopeWithCoverage_iff _ _ _ M).mpr hM)
    change project (matchingIndicator M) ∈ matchingPolytope G ∧
      (∑ i, ∑ j, project (matchingIndicator M) i j) = _ at hp
    rw [hN, sum_matchingIndicator, Fintype.card_fin, hm] at hp
    refine ⟨N, ⟨(matchingIndicator_mem_matchingPolytope_iff G N).mp hp.1, ?_⟩, hN.symm⟩
    exact_mod_cast (hp.2.trans (sub_sub_cancel _ _))
  · rintro _ ⟨M, ⟨hM, hcard⟩, rfl⟩
    exact ⟨(matchingIndicator_mem_matchingPolytope_iff G M).mpr hM,
      (sum_matchingIndicator M).trans (congrArg (fun n : ℕ => (n : ℝ)) hcard)⟩

omit [DecidableEq L] [DecidableEq R] in
/-- The fixed-cardinality slice is feasible exactly when the graph has a matching of that
cardinality. -/
theorem matchingPolytope_cardinality_nonempty_iff (G : L × R → Bool) (k : ℕ) :
    {x | x ∈ matchingPolytope G ∧ (∑ i, ∑ j, x i j) = (k : ℝ)}.Nonempty ↔
      ∃ M, IsMatching G M ∧ M.card = k := by
  classical
  rw [matchingPolytope_cardinality_eq_convexHull, convexHull_nonempty_iff, Set.image_nonempty]
  rfl

-- Half the weight on each diagonal edge gives a fractional point in the size-one hull.
private example : (Matrix.of fun i j : Fin 2 => if i = j then (1 / 2 : ℝ) else 0) ∈
    convexHull ℝ (matchingIndicator '' {M |
      IsMatching (fun _ : Fin 2 × Fin 2 => true) M ∧ M.card = 1}) := by
  rw [← matchingPolytope_cardinality_eq_convexHull]
  norm_num [matchingPolytope, Fin.sum_univ_two, Fin.forall_fin_two]

-- Saturated left rows exercise the case with no dummy vertices.
private example : (Matrix.of fun _ _ => (1 / 2 : ℝ)) ∈
    convexHull ℝ (matchingIndicator '' {M |
      IsMatching (fun _ : Fin 2 × Fin 2 => true) M ∧ M.card = 2}) := by
  rw [← matchingPolytope_cardinality_eq_convexHull]
  norm_num [matchingPolytope, Fin.sum_univ_two]

end Cslib.Algorithms.Lean.MaxFlow
