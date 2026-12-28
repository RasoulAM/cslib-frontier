/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteEdges
import Mathlib.Analysis.Convex.Birkhoff

/-!
# The bipartite matching polytope

This independent formulation identifies the fractional matching polytope with the convex hull
of matching indicators. The proof completes a feasible matrix to a doubly stochastic block
matrix, then projects permutation matrices to the allowed edges of the original graph.

## Main definitions

* `Cslib.Algorithms.Lean.MaxFlow.matchingIndicator`: the zero-one matrix of a finite edge set.
* `Cslib.Algorithms.Lean.MaxFlow.matchingPolytope`: nonnegative matrices supported on graph
  edges, with each row and column sum at most one.

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.matchingIndicator_mem_matchingPolytope_iff`: an indicator is
  feasible exactly when its edges form a matching.
* `Cslib.Algorithms.Lean.MaxFlow.convex_matchingPolytope`: the feasible fractional matchings
  form a convex set.
* `Cslib.Algorithms.Lean.MaxFlow.matchingPolytope_eq_convexHull`: feasible matrices are the
  convex hull of all matching indicators, for arbitrary finite left and right vertex types.

## References

* `Cslib.Algorithms.Lean.MaxFlow.IsMatching` in `BipartiteMatching.lean`.
* `mem_doublyStochastic_iff_sum` and `doublyStochastic_eq_convexHull_permMatrix` in
  Mathlib's doubly stochastic matrix and Birkhoff modules.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset Matrix
open Cslib.Algorithms.Lean.Matroid (bipartiteEdges mem_bipartiteEdges)

variable {L R : Type*}

/-- The matrix with entry one on an edge of `M` and zero elsewhere. -/
@[expose] def matchingIndicator [DecidableEq L] [DecidableEq R]
    (M : Finset (L × R)) : Matrix L R ℝ :=
  Matrix.of fun i j => if (i, j) ∈ M then 1 else 0

/-- The indicator of `M` vanishes on nonedges of `G` exactly when every pair in `M` is an edge. -/
theorem matchingIndicator_support_iff [DecidableEq L] [DecidableEq R]
    (G : L × R → Bool) (M : Finset (L × R)) :
    (∀ i j, G (i, j) = false → matchingIndicator M i j = 0) ↔
      (∀ e ∈ M, G e = true) := by
  constructor
  · intro hz ⟨i, j⟩ hm
    cases h : G (i, j)
    · simpa [matchingIndicator, hm] using hz i j h
    · rfl
  · intro he i j hz
    have hm : (i, j) ∉ M := fun hm => Bool.false_ne_true (hz.symm.trans (he _ hm))
    simp [matchingIndicator, hm]

/-- The feasible fractional matchings of `G`, with unit capacity at each vertex. -/
@[expose] def matchingPolytope [Fintype L] [Fintype R]
    (G : L × R → Bool) : Set (Matrix L R ℝ) :=
  {x | (∀ i j, 0 ≤ x i j) ∧ (∀ i j, G (i, j) = false → x i j = 0) ∧
    (∀ i, ∑ j, x i j ≤ 1) ∧ ∀ j, ∑ i, x i j ≤ 1}

private theorem sum_indicator_le_one_iff {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] :
    (∑ i, if p i then (1 : ℝ) else 0) ≤ 1 ↔ ∀ i j, p i → p j → i = j := by
  simp only [Finset.sum_boole, Nat.cast_le_one, Finset.card_le_one_iff,
    Finset.mem_filter, Finset.mem_univ, true_and]

variable [Fintype L] [Fintype R]

/-- An edge set gives a feasible indicator matrix exactly when it is a matching in `G`. -/
theorem matchingIndicator_mem_matchingPolytope_iff [DecidableEq L] [DecidableEq R]
    (G : L × R → Bool) (M : Finset (L × R)) :
    matchingIndicator M ∈ matchingPolytope G ↔ IsMatching G M := by
  have row (i : L) : (∑ j, matchingIndicator M i j) ≤ 1 ↔
      ∀ j k, (i, j) ∈ M → (i, k) ∈ M → j = k :=
    sum_indicator_le_one_iff _
  have col (j : R) : (∑ i, matchingIndicator M i j) ≤ 1 ↔
      ∀ i k, (i, j) ∈ M → (k, j) ∈ M → i = k :=
    sum_indicator_le_one_iff _
  constructor
  · intro ⟨_, hz, hr, hc⟩
    exact ⟨(matchingIndicator_support_iff G M).mp hz,
      fun i => (row i).1 (hr i), fun i k j => (col j).1 (hc j) i k⟩
  · intro ⟨he, hr, hc⟩
    refine ⟨?_, (matchingIndicator_support_iff G M).mpr he,
      fun i => (row i).2 (hr i), fun j => (col j).2 (fun i k => hc i k j)⟩
    intro i j
    exact ite_nonneg zero_le_one le_rfl

private theorem sum_convexCombination_le_one {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hf : ∑ i, f i ≤ 1) (hg : ∑ i, g i ≤ 1) :
    ∑ i, (a * f i + b * g i) ≤ 1 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hab]
  simpa only [mul_one] using
    add_le_add (mul_le_mul_of_nonneg_left hf ha) (mul_le_mul_of_nonneg_left hg hb)

/-- The fractional bipartite matching polytope is convex. -/
theorem convex_matchingPolytope (G : L × R → Bool) :
    Convex ℝ (matchingPolytope G) := by
  intro x ⟨hx, hzx, hrx, hcx⟩ y ⟨hy, hzy, hry, hcy⟩ a b ha hb hab
  refine ⟨fun i j => add_nonneg (mul_nonneg ha (hx i j)) (mul_nonneg hb (hy i j)),
    ?_, fun i => sum_convexCombination_le_one ha hb hab (hrx i) (hry i), ?_⟩
  · intro i j h
    change a * x i j + b * y i j = 0
    simp [hzx i j h, hzy i j h]
  · intro j
    exact sum_convexCombination_le_one ha hb hab
      (f := fun i => x i j) (g := fun i => y i j) (hcx j) (hcy j)

variable [DecidableEq L] [DecidableEq R]

private theorem completion_mem_doublyStochastic {G : L × R → Bool} {x : Matrix L R ℝ}
    (hx : x ∈ matchingPolytope G) :
    Matrix.fromBlocks (diagonal fun i => 1 - ∑ j, x i j) x x.transpose
      (diagonal fun j => 1 - ∑ i, x i j) ∈ doublyStochastic ℝ (L ⊕ R) := by
  obtain ⟨hn, _, hr, hc⟩ := hx
  refine mem_doublyStochastic_iff_sum.2 ⟨?_, ?_, ?_⟩
  · rintro (i | j) (k | l)
    · rw [fromBlocks_apply₁₁, diagonal_apply]
      exact ite_nonneg (sub_nonneg.2 (hr i)) le_rfl
    · exact hn i l
    · exact hn k j
    · rw [fromBlocks_apply₂₂, diagonal_apply]
      exact ite_nonneg (sub_nonneg.2 (hc j)) le_rfl
  all_goals
    rintro (i | j) <;>
      simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, diagonal_apply,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        sub_add_cancel, add_sub_cancel]

private def maskedProjection (G : L × R → Bool) :
    Matrix (L ⊕ R) (L ⊕ R) ℝ →ₗ[ℝ] Matrix L R ℝ where
  toFun A := Matrix.of fun i j => if G (i, j) = true then A (.inl i) (.inr j) else 0
  map_add' A B := by
    ext i j
    by_cases h : G (i, j) = true <;> simp [h]
  map_smul' c A := by
    ext i j
    by_cases h : G (i, j) = true <;> simp [h]

/-- The fractional bipartite matching polytope is the convex hull of matching indicators. -/
theorem matchingPolytope_eq_convexHull (G : L × R → Bool) :
    matchingPolytope G = convexHull ℝ (matchingIndicator '' {M | IsMatching G M}) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_matchingPolytope G))
  · intro x hx
    let A := Matrix.fromBlocks (diagonal fun i => 1 - ∑ j, x i j) x x.transpose
      (diagonal fun j => 1 - ∑ i, x i j)
    have hA : A ∈ (doublyStochastic ℝ (L ⊕ R) : Set _) := completion_mem_doublyStochastic hx
    rw [doublyStochastic_eq_convexHull_permMatrix] at hA
    have hproj : maskedProjection G A = x := by
      ext i j
      change (if G (i, j) = true then x i j else 0) = x i j
      cases h : G (i, j) <;> simp [h, hx.2.1 i j]
    have hx' := Set.mem_image_of_mem (maskedProjection G) hA
    rw [(maskedProjection G).image_convexHull, hproj] at hx'
    refine convexHull_mono ?_ hx'
    rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
    let M : Finset (L × R) :=
      (bipartiteEdges G).filter fun e => σ (.inl e.1) = .inr e.2
    have mem_M (i : L) (j : R) :
        (i, j) ∈ M ↔ G (i, j) = true ∧ σ (.inl i) = .inr j := by
      rw [mem_filter, mem_bipartiteEdges]
    refine ⟨M, ?_, ?_⟩
    · refine ⟨fun ⟨i, j⟩ h => ((mem_M i j).1 h).1, ?_, ?_⟩
      · intro i j k hj hk
        exact Sum.inr.inj (((mem_M i j).1 hj).2.symm.trans ((mem_M i k).1 hk).2)
      · intro i k j hi hk
        exact Sum.inl.inj (σ.injective (((mem_M i j).1 hi).2.trans ((mem_M k j).1 hk).2.symm))
    · ext i j
      change (if (i, j) ∈ M then (1 : ℝ) else 0) =
        if G (i, j) = true then σ.toPEquiv.toMatrix (.inl i) (.inr j) else 0
      simp only [PEquiv.toMatrix_apply, mem_M, Option.mem_def, Equiv.toPEquiv_apply,
        Option.some.injEq]
      by_cases h : G (i, j) = true <;> simp [h, eq_comm]
  · rintro _ ⟨M, hM, rfl⟩
    exact (matchingIndicator_mem_matchingPolytope_iff G M).2 hM

private example :
    matchingIndicator ({(false, true)} : Finset (Bool × Bool)) ∈
      matchingPolytope (fun _ => true) :=
  (matchingIndicator_mem_matchingPolytope_iff _ _).2 (by decide)

private example :
    matchingIndicator ({(false, false), (false, true)} : Finset (Bool × Bool)) ∉
      matchingPolytope (fun _ => true) :=
  fun h => (by decide : ¬ IsMatching (fun _ => true) {(false, false), (false, true)})
    ((matchingIndicator_mem_matchingPolytope_iff _ _).1 h)

-- On a four-cycle the two perfect matchings can share the weight equally.
private example : (Matrix.of fun _ _ => (1 / 2 : ℝ)) ∈
    convexHull ℝ (matchingIndicator '' {M | IsMatching (fun _ : Fin 2 × Fin 2 => true) M}) := by
  rw [← matchingPolytope_eq_convexHull]
  simp [matchingPolytope, Fin.sum_univ_two, add_halves, -one_div, one_half_pos.le]

-- The second column is isolated. Giving it positive weight respects the
-- degree bounds but loses membership in the hull.
private example :
    let G : Fin 1 × Fin 2 → Bool := fun e => decide (e.2 = 0)
    let H := convexHull ℝ (matchingIndicator '' {M | IsMatching G M})
    (Matrix.of fun _ j => if j = 0 then (1 / 2 : ℝ) else 0) ∈ H ∧
      (Matrix.of fun _ _ => (1 / 2 : ℝ)) ∉ H := by
  intro G H
  unfold H
  rw [← matchingPolytope_eq_convexHull]
  constructor
  · simp [matchingPolytope, G, Fin.sum_univ_two, -one_div, one_half_pos.le, one_half_lt_one.le]
  · intro h
    exact one_half_pos.ne' (h.2.1 0 1 (by decide))

end Cslib.Algorithms.Lean.MaxFlow
