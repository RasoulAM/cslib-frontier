/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, next to `mem_convexHull_iff_exists_fintype`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination

/-!
# Tight generators of a convex hull

Suppose a linear map sends every generator below a fixed vector in the coordinatewise order.
If a convex combination reaches that vector, every generator with positive weight must reach
it too. Each coordinate of the slack is nonnegative and their weighted average is zero.

## Main results

* `Cslib.ForMathlib.convexHull_inter_linearMap_eq` describes the equality slice using the
  generators that satisfy every equality. Neither index type has to be finite.
* `Cslib.ForMathlib.convexHull_image_linearMap_eq` specializes this to one scalar objective
  over a set of generator indices.

## References

This generalizes the matrix argument in
`CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Reduction` using
`mem_convexHull_iff_exists_fintype` from Mathlib.
-/

public section

namespace Cslib.ForMathlib

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ν ρ : Type*}

/-- Intersecting a convex hull with the equalities of a valid family of linear inequalities
gives the convex hull of exactly those generators where every inequality is tight. -/
theorem convexHull_inter_linearMap_eq {E : Type*} [AddCommGroup E] [Module K E]
    {V : ν → E} {C : E →ₗ[K] (ρ → K)} {d : ρ → K} (hV : ∀ j, C (V j) ≤ d) :
    convexHull K (Set.range V) ∩ {x | C x = d} = convexHull K (V '' {j | C (V j) = d}) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro x ⟨hx, hCx⟩
    rw [mem_convexHull_iff_exists_fintype] at hx
    obtain ⟨γ, _, w, z, hw0, hw1, hz, rfl⟩ := hx
    choose idx hidx using (hz : ∀ k, ∃ j, V j = z k)
    have hslack : ∀ i : ρ, ∑ k : γ, w k * (d i - C (V (idx k)) i) = 0 := fun i => by
      have hCxi := congrFun hCx i
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hCxi
      calc
        ∑ k : γ, w k * (d i - C (V (idx k)) i)
            = (∑ k : γ, w k) * d i - ∑ k : γ, w k * (C (z k) i) := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, hidx]
        _ = d i - d i := by rw [hw1, one_mul, hCxi]
        _ = 0 := sub_self _
    have htight : ∀ k, w k ≠ 0 → C (V (idx k)) = d := fun k hwk => by
      ext i
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ =>
        mul_nonneg (hw0 k') (sub_nonneg.2 (hV (idx k') i))).1 (hslack i) k (Finset.mem_univ k)
      exact (sub_eq_zero.1 ((mul_eq_zero.1 hterm).resolve_left hwk)).symm
    let S : Finset γ := Finset.univ.filter fun k => w k ≠ 0
    have hSw1 : ∑ k ∈ S, w k = 1 := (Finset.sum_filter_ne_zero _).trans hw1
    have hSx : S.centerMass w z = ∑ k : γ, w k • z k := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hSw1]
      exact Finset.sum_filter_of_ne fun k _ hnz hwk => hnz (by rw [hwk, zero_smul])
    rw [← hSx]
    exact S.centerMass_mem_convexHull (fun k _ => hw0 k) (hSw1 ▸ zero_lt_one)
      fun k hk => ⟨idx k, htight k (Finset.mem_filter.1 hk).2, hidx k⟩
  · refine convexHull_min ?_ ((convex_convexHull K _).inter ?_)
    · rintro _ ⟨j, hj, rfl⟩
      exact ⟨subset_convexHull K _ ⟨j, rfl⟩, hj⟩
    · intro x hx y hy a b _ _ hab
      simp only [Set.mem_ofPred_eq, map_add, map_smul] at hx hy ⊢
      rw [hx, hy, ← add_smul, hab, one_smul]

/-- The slice at an upper bound on a scalar-valued linear objective over a set of generators is
the convex hull of the generators attaining that bound. It suffices to bound the objective
on the generators. -/
theorem convexHull_image_linearMap_eq {E : Type*} [AddCommGroup E] [Module K E]
    {S : Set ν} {V : ν → E} {C : E →ₗ[K] K} {d : K} (hV : ∀ j ∈ S, C (V j) ≤ d) :
    {x ∈ convexHull K (V '' S) | C x = d} = convexHull K (V '' {j ∈ S | C (V j) = d}) := by
  let D := LinearMap.pi (fun _ : Unit => C)
  have hle (j : S) : D (V j) ≤ fun _ => d := fun _ => hV j j.property
  have htight (x) : D x = (fun _ => d) ↔ C x = d :=
    ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
  simp only [← htight]
  rw [← Set.inter_ofPred_eq_sep, Set.image_eq_range V S, convexHull_inter_linearMap_eq hle]
  congr 1
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.val, ⟨j.property, hj⟩, rfl⟩
  · rintro ⟨j, ⟨hj, ht⟩, rfl⟩
    exact ⟨⟨j, hj⟩, ht, rfl⟩

end Cslib.ForMathlib
