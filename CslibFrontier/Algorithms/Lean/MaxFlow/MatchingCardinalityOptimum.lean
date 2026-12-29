/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.MatchingCardinalityHull
import CslibFrontier.Foundations.Analysis.Convex.GeneratorOptimum
import CslibFrontier.Foundations.Analysis.Convex.TightGenerators

/-!
# Linear optimization over sparse partial assignments

These independent formulations give the exact feasibility threshold for attaining a fractional
optimum by a size-`k` bipartite matching and describe the fractional points attaining a valid
objective bound as convex combinations of the matching indicators attaining that bound. They
serve the rectangular and sparse weighted matching direction in `roadmap/algorithms.md`
(Chapters 17–18, flows and matching).

## Main results

* `bipartiteMatching_card_ge_iff_exists_isGreatest` characterizes integral attainment.
* `matchingPolytope_cardinality_objective_eq_convexHull` describes the objective equality slice.

## References

* `bipartiteMatching_correct` in `BipartiteMatching.lean`.
* The fixed-cardinality hull and nonemptiness criterion in `MatchingCardinalityHull.lean`.
* `Cslib.ForMathlib.convexHull_inter_linearMap_eq` restricts a hull to its tight generators.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset

/-- The maximum matching has at least `k` edges exactly when some size-`k` matching
attains the greatest objective value on the fractional slice of total weight `k`. -/
theorem bipartiteMatching_card_ge_iff_exists_isGreatest {m n : ℕ}
    (G : Fin m × Fin n → Bool) (k : ℕ) (objective : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] ℝ) :
    k ≤ (bipartiteMatching G).matching.card ↔
      ∃ M, IsMatching G M ∧ M.card = k ∧
        IsGreatest (objective '' {x | x ∈ matchingPolytope G ∧ (∑ i, ∑ j, x i j) = (k : ℝ)})
          (objective (matchingIndicator M)) := by
  have hmax := (bipartiteMatching_correct G).1
  constructor
  · intro hk
    obtain ⟨N, hsub, hcard⟩ := exists_subset_card_eq hk
    obtain ⟨hedge, hleft, hright⟩ := hmax.1
    have hN : IsMatching G N :=
      ⟨fun e he => hedge e (hsub he),
        fun u v₁ v₂ h₁ h₂ => hleft u v₁ v₂ (hsub h₁) (hsub h₂),
        fun u₁ u₂ v h₁ h₂ => hright u₁ u₂ v (hsub h₁) (hsub h₂)⟩
    obtain ⟨M, ⟨hmatching, hsize⟩, hbest⟩ := Cslib.ForMathlib.exists_minimizing_index_convexHull
      (Set.toFinite {M | IsMatching G M ∧ M.card = k}) ⟨N, hN, hcard⟩
      matchingIndicator (-objective)
    have hvertex : matchingIndicator M ∈ matchingIndicator '' {N | IsMatching G N ∧ N.card = k} :=
      ⟨M, ⟨hmatching, hsize⟩, rfl⟩
    rw [matchingPolytope_cardinality_eq_convexHull]
    refine ⟨M, hmatching, hsize, ⟨_, subset_convexHull ℝ _ hvertex, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa only [LinearMap.neg_apply, neg_le_neg_iff] using hbest x hx
  · rintro ⟨M, _, _, hopt⟩
    obtain ⟨x, hx, _⟩ := hopt.1
    obtain ⟨N, hN, hsize⟩ := (matchingPolytope_cardinality_nonempty_iff G k).mp ⟨x, hx⟩
    exact hsize ▸ hmax.2 N hN

/-- The fixed-cardinality slice at a valid upper objective bound is the convex hull of the
size-`k` matching indicators attaining that bound. -/
theorem matchingPolytope_cardinality_objective_eq_convexHull
    {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : L × R → Bool) (k : ℕ) (objective : Matrix L R ℝ →ₗ[ℝ] ℝ)
    (c : ℝ) (hc : ∀ M, IsMatching G M → M.card = k → objective (matchingIndicator M) ≤ c) :
    {x | x ∈ matchingPolytope G ∧ (∑ i, ∑ j, x i j) = (k : ℝ) ∧ objective x = c} =
      convexHull ℝ (matchingIndicator '' {M | IsMatching G M ∧ M.card = k ∧
        objective (matchingIndicator M) = c}) := by
  let S := {M | IsMatching G M ∧ M.card = k}
  let V : S → Matrix L R ℝ := fun M => matchingIndicator M.val
  let C := LinearMap.pi (fun _ : Unit => objective)
  have hle (M : S) : C (V M) ≤ fun _ => c := fun _ => hc M.val M.property.1 M.property.2
  have htight (x) : C x = (fun _ => c) ↔ objective x = c :=
    ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
  have hslice : {x | x ∈ matchingPolytope G ∧ (∑ i, ∑ j, x i j) = (k : ℝ) ∧ objective x = c} =
      {x | x ∈ matchingPolytope G ∧ (∑ i, ∑ j, x i j) = (k : ℝ)} ∩ {x | C x = fun _ => c} :=
    Set.ext fun x => by simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, htight, and_assoc]
  rw [hslice, matchingPolytope_cardinality_eq_convexHull, Set.image_eq_range,
    Cslib.ForMathlib.convexHull_inter_linearMap_eq (V := V) hle]
  congr 1
  ext x
  constructor
  · rintro ⟨M, hM, rfl⟩
    exact ⟨M.val, ⟨M.property.1, M.property.2, (htight _).mp hM⟩, rfl⟩
  · rintro ⟨M, ⟨hM, hcard, hobj⟩, rfl⟩
    exact ⟨⟨M, hM, hcard⟩, (htight _).mpr hobj, rfl⟩

-- Two tied edges share the first row. The disconnected third edge is feasible but excluded.
private example :
    let G : Fin 2 × Fin 3 → Bool := fun e => decide (e.1 = 0 ↔ e.2 ≠ 2)
    let objective : Matrix (Fin 2) (Fin 3) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun x => x 0 0 + x 0 1
        map_add' := fun x y => by
          simp only [Matrix.add_apply]
          ac_rfl
        map_smul' := fun a x => by
          simp only [Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, mul_add] }
    let face := convexHull ℝ (matchingIndicator '' {M | IsMatching G M ∧ M.card = 1 ∧
      objective (matchingIndicator M) = 1})
    (Matrix.of fun i j => if i = 0 ∧ j ≠ 2 then (1 / 2 : ℝ) else 0) ∈ face ∧
      IsMatching G {(1, 2)} ∧ matchingIndicator {(1, 2)} ∉ face := by
  dsimp only
  rw [← matchingPolytope_cardinality_objective_eq_convexHull]
  · refine ⟨?_, by decide, ?_⟩
    · norm_num [matchingPolytope, Fin.sum_univ_succ, Fin.forall_fin_succ,
        LinearMap.coe_mk]
    · intro h
      have hobj : (0 : ℝ) + 0 = 1 := h.2.2
      norm_num at hobj
  · intro M hM _
    have hx := (matchingIndicator_mem_matchingPolytope_iff _ M).2 hM
    have hrow := hx.2.2.1 0
    rw [Fin.sum_univ_three] at hrow
    change matchingIndicator M 0 0 + matchingIndicator M 0 1 ≤ 1
    exact (le_add_of_nonneg_right (hx.1 0 2)).trans hrow

end Cslib.Algorithms.Lean.MaxFlow
