/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SignedIncidence
public import Mathlib.Algebra.Order.Field.Rat

import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.Families

/-!
# Integral transshipment

A rationally feasible transshipment with integral arc bounds and prescribed integral net
outflows admits an integral feasible transshipment. The arc indexing permits loops and parallel
arcs, and lower bounds may be signed. Only the arc type needs to be finite.

## Main results

* `Cslib.Matrix.TotalUnimodularity.exists_integral_transshipment` applies
  `digraphIncMatrix_tu` and the box feasibility conclusion of
  `hoffman_kruskal_integral_polyhedra_iff` with both row bounds set to the prescribed net outflows.
-/

public section

namespace Cslib.Matrix.TotalUnimodularity

open Cslib.ForMathlib.Matrix
open scoped _root_.Matrix

/-- Integral arc bounds and net outflows admit an integral transshipment whenever they admit
a rational one. -/
theorem exists_integral_transshipment {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (l u : E → ℤ) (b : V → ℤ) (x : E → ℚ)
    (hx : ∀ e, (l e : ℚ) ≤ x e ∧ x e ≤ (u e : ℚ))
    (hbalance : signedIncidence ℚ tail head *ᵥ x = fun v => (b v : ℚ)) :
    ∃ y : E → ℤ, (∀ e, l e ≤ y e ∧ y e ≤ u e) ∧ signedIncidence ℤ tail head *ᵥ y = b := by
  -- Only endpoints of arcs need rows in the finite box system.
  let S := Finset.univ.image tail ∪ Finset.univ.image head
  have memTail (e : E) : tail e ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem tail (Finset.mem_univ e))
  have memHead (e : E) : head e ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem head (Finset.mem_univ e))
  let idx := (Fintype.equivFin ↥S).symm
  let row := fun i => (idx i).val
  let arc := (Fintype.equivFin E).symm
  let arcs := fun j => (idx.symm ⟨tail (arc j), memTail _⟩, idx.symm ⟨head (arc j), memHead _⟩)
  let A := digraphIncMatrix arcs
  have hInt : A = (signedIncidence ℤ tail head).submatrix row arc := by
    ext i j
    simp only [A, digraphIncMatrix, arcs, signedIncidence, Matrix.of_apply, Matrix.submatrix_apply,
      idx.eq_symm_apply, Subtype.ext_iff, row]
  have hRat : A.map (Int.cast : ℤ → ℚ) = (signedIncidence ℚ tail head).submatrix row arc := by
    rw [hInt]
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply, signedIncidence, Matrix.of_apply,
      Int.cast_sub, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, Int.cast_one]
  have hfeas : inBoxPolyhedron A (l ∘ arc) (u ∘ arc) (b ∘ row) (b ∘ row) (x ∘ arc) := by
    refine ⟨fun j => hx (arc j), fun i => ?_⟩
    have hi : (A.map (Int.cast : ℤ → ℚ) *ᵥ (x ∘ arc)) i = (b (row i) : ℚ) := by
      have hx_reindex : (x ∘ arc) ∘ arc.symm = x :=
        funext fun e => by simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rw [hRat, Matrix.submatrix_mulVec_equiv, hx_reindex]
      exact congrFun hbalance (row i)
    exact ⟨hi.ge, hi.le⟩
  obtain ⟨z, hbounds, hz⟩ := (hoffman_kruskal_integral_polyhedra_iff A).2.2
    (digraphIncMatrix_tu arcs) (l ∘ arc) (u ∘ arc) (b ∘ row) (b ∘ row) ⟨x ∘ arc, hfeas⟩
  have hAz : A *ᵥ z = b ∘ row := by
    funext i
    apply Int.cast_injective (α := ℚ)
    exact ((Int.castRingHom ℚ).map_mulVec A z i).trans (le_antisymm (hz i).2 (hz i).1)
  refine ⟨z ∘ arc.symm, fun e => ?_, funext fun v => ?_⟩
  · have he := hbounds (arc.symm e)
    exact ⟨by simpa only [Function.comp_apply, Equiv.apply_symm_apply, Int.cast_le] using he.1,
      by simpa only [Function.comp_apply, Equiv.apply_symm_apply, Int.cast_le] using he.2⟩
  · by_cases hv : v ∈ S
    · simpa only [hInt, Matrix.submatrix_mulVec_equiv, Function.comp_apply, row,
        Equiv.apply_symm_apply] using congrFun hAz (idx.symm ⟨v, hv⟩)
    · have ht (e : E) : v ≠ tail e := fun h => hv (h ▸ memTail e)
      have hh (e : E) : v ≠ head e := fun h => hv (h ▸ memHead e)
      rw [signedIncidence_mulVec_eq_zero_of_ne tail head _ v ht hh]
      apply Int.cast_injective (α := ℚ)
      simpa only [Int.cast_zero] using
        (signedIncidence_mulVec_eq_zero_of_ne tail head x v ht hh).symm.trans (congrFun hbalance v)

-- Two parallel unit arcs can each carry one half of a unit.
private example :
    ∃ y : Fin 2 → ℤ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧
      signedIncidence ℤ (fun _ => (0 : Fin 2)) (fun _ => 1) *ᵥ y =
        fun v => if v = 0 then 1 else -1 := by
  refine exists_integral_transshipment (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1)
    (fun v => if v = 0 then 1 else -1) (fun _ => 1 / 2) (fun _ => by norm_num) ?_
  funext v
  fin_cases v <;> norm_num [signedIncidence_mulVec, Fin.sum_univ_two]

-- The same arcs cannot supply three units, even over the rationals.
private example :
    ¬ ∃ x : Fin 2 → ℚ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
      signedIncidence ℚ (fun _ => (0 : Fin 2)) (fun _ => 1) *ᵥ x =
        fun v => if v = 0 then 3 else -3 := by
  rintro ⟨x, hx, hbalance⟩
  have h := congrFun hbalance 0
  have hsum : x 0 + x 1 = 3 := by
    simpa [signedIncidence_mulVec, Fin.sum_univ_two] using h
  have hcap := add_le_add (hx 0).2 (hx 1).2
  rw [hsum] at hcap
  exact (by norm_num : ¬ (3 : ℚ) ≤ 1 + 1) hcap

-- A loop can have a fixed negative flow and still contribute zero net outflow.
private example :
    ∃ y : Unit → ℤ, (∀ e, -2 ≤ y e ∧ y e ≤ -2) ∧
      signedIncidence ℤ (fun _ => ()) (fun _ => ()) *ᵥ y = 0 := by
  refine exists_integral_transshipment (fun _ => ()) (fun _ => ()) (fun _ => -2) (fun _ => -2)
    (fun _ => 0) (fun _ => -2) (fun _ => by norm_num) ?_
  funext v
  simp [signedIncidence_mulVec]

private example :
    ∃ y : Fin 0 → ℤ, (∀ e, 1 ≤ y e ∧ y e ≤ 2) ∧
      signedIncidence ℤ (fun e => e) (fun e => e) *ᵥ y = 0 :=
  exists_integral_transshipment id id (fun _ => 1) (fun _ => 2) (fun _ => 0) (fun _ => 0)
    (fun e => Fin.elim0 e) (funext fun v => Fin.elim0 v)

end Cslib.Matrix.TotalUnimodularity
