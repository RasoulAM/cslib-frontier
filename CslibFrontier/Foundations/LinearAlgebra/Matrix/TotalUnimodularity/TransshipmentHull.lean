/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SignedIncidence
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.Families

/-!
# Convex hull of bounded integral transshipments

This is a signed-bound generalization of [Schrijver2003], §13.2c, Theorem 13.11,
printed pp. 207–208. Lean allows arbitrary ambient vertices and finitely many arc indices.
When balances away from the arc endpoints vanish, the balance equations reduce to the finite
subtype of endpoints. A nonzero balance elsewhere makes both feasible sets empty.
The printed theorem quantifies over integral bounds and balances. Specializing to the source's
finite vertex set and nonnegative bounds gives the feasible set in display (13.24) and expresses
its integrality as a convex hull equality.
The incidence matrix uses the source's net inflow convention by passing the head before the
tail to `signedIncidence`. Separate arc indices allow parallel arcs. A loop contributes a
zero column, as in the source.

## Main results

* `bounded_transshipment_eq_convexHull`: real transshipments with integral balances and signed
  integral arc bounds form the convex hull of the coordinatewise casts of integral
  transshipments with the same data.
-/

public section

namespace Cslib.Matrix.TotalUnimodularity

open Cslib.ForMathlib.Matrix Cslib.Polyhedra Set
open scoped _root_.Matrix

private theorem isHPolytope_box_mulVec_eq {V E : Type*} [Finite V] [Fintype E]
    (A : Matrix V E ℝ) (l u : E → ℤ) (b : V → ℤ) :
    IsHPolytope {x : E → ℝ | (∀ e, (l e : ℝ) ≤ x e ∧ x e ≤ (u e : ℝ)) ∧
      A *ᵥ x = fun v => (b v : ℝ)} := by
  let coord (e : E) : (E → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj e).toAffineMap
  let row (v : V) : (E → ℝ) →ᵃ[ℝ] ℝ :=
    ((LinearMap.proj v).comp A.mulVecLin).toAffineMap
  let constant (k : ℤ) : (E → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (k : ℝ)
  refine ⟨isCompact_Icc.isBounded.subset (fun x hx =>
    ⟨show (fun e => (l e : ℝ)) ≤ x from fun e => (hx.1 e).1,
      show x ≤ (fun e => (u e : ℝ)) from fun e => (hx.1 e).2⟩), ?_⟩
  refine ⟨(range (fun e => constant (l e) - coord e) ∪
      range (fun e => coord e - constant (u e))) ∪
      (range (fun v => constant (b v) - row v) ∪
        range (fun v => row v - constant (b v))),
    (finite_range _ |>.union (finite_range _)).union
      (finite_range _ |>.union (finite_range _)), ?_⟩
  ext x
  simp only [mem_ofPred_eq, forall_mem_union, forall_mem_range, coord, row, constant,
    FunLike.coe_sub, Pi.sub_apply, AffineMap.const_apply, LinearMap.coe_toAffineMap,
    LinearMap.proj_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply, sub_nonpos,
    forall_and, le_antisymm_iff, Pi.le_def]
  tauto

/-- The hull equality on a finite vertex type, used on the subtype of arc endpoints. -/
private theorem bounded_transshipment_eq_convexHull_finite_vertices {V E : Type*}
    [Finite V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (l u : E → ℤ) (b : V → ℤ) :
    {x : E → ℝ | (∀ e, (l e : ℝ) ≤ x e ∧ x e ≤ (u e : ℝ)) ∧
      signedIncidence ℝ head tail *ᵥ x = fun v => (b v : ℝ)} =
    convexHull ℝ ((fun y : E → ℤ => fun e => (y e : ℝ)) ''
      {y : E → ℤ | (∀ e, l e ≤ y e ∧ y e ≤ u e) ∧ signedIncidence ℤ head tail *ᵥ y = b}) := by
  classical
  let _ := Fintype.ofFinite V
  let A := signedIncidence ℤ head tail
  let vertex := Fintype.equivFin V
  let arc := Fintype.equivFin E
  let arcs := fun j => (vertex (head (arc.symm j)), vertex (tail (arc.symm j)))
  have hTU : _root_.Matrix.IsTotallyUnimodular A := by
    have hA : A.reindex vertex arc = digraphIncMatrix arcs := by
      ext i j
      simp only [A, arcs, digraphIncMatrix, signedIncidence, Matrix.of_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, vertex.symm_apply_eq]
    rw [← Matrix.reindex_isTotallyUnimodular A vertex arc, hA]
    exact (isTotallyUnimodular_iff_ordered_and_mathlib _).2.2.1.mp (digraphIncMatrix_tu arcs)
  have hcast : A.map (Int.cast : ℤ → ℝ) = signedIncidence ℝ head tail := by
    ext v e
    simp only [A, signedIncidence, Matrix.map_apply, Matrix.of_apply, Int.cast_sub,
      apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero, Int.cast_one]
  let P := {x : E → ℝ | (∀ e, (l e : ℝ) ≤ x e ∧ x e ≤ (u e : ℝ)) ∧
    signedIncidence ℝ head tail *ᵥ x = fun v => (b v : ℝ)}
  let I := {y : E → ℤ | (∀ e, l e ≤ y e ∧ y e ≤ u e) ∧ A *ᵥ y = b}
  change P = convexHull ℝ ((fun y : E → ℤ => fun e => (y e : ℝ)) '' I)
  have hbox (x : E → ℝ) : inBoxPolyhedron A l u b b x ↔ x ∈ P := by
    simp only [inBoxPolyhedron, hcast, P, mem_ofPred_eq, funext_iff]
    exact and_congr_right fun _ => forall_congr' fun _ => ⟨fun h => le_antisymm h.2 h.1,
      fun h => ⟨h.ge, h.le⟩⟩
  have hcast_mem (y : E → ℤ) : (fun e => (y e : ℝ)) ∈ P ↔ y ∈ I := by
    simp only [P, I, mem_ofPred_eq, Int.cast_le, ← hcast, funext_iff]
    exact and_congr_right fun _ => forall_congr' fun v => by
      change (A.map (Int.castRingHom ℝ) *ᵥ ((Int.castRingHom ℝ) ∘ y)) v = _ ↔ _
      rw [← (Int.castRingHom ℝ).map_mulVec]
      exact Int.cast_inj
  have hP : IsHPolytope P := isHPolytope_box_mulVec_eq _ l u b
  refine Subset.antisymm ?_ (convexHull_min ?_ hP.convex)
  · rw [hP.eq_convexHull_extremePoints]
    apply convexHull_mono
    intro x hx
    obtain ⟨z, hz⟩ := intCast_of_box_midpoint_extreme hTU ((hbox x).2 hx.1)
      fun y w hy hw hmid => ((mem_extremePoints.1 hx).2 y ((hbox y).1 hy)
        w ((hbox w).1 hw) (by
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          simpa only [smul_add] using hmid)).1
    exact ⟨z, (hcast_mem z).1 (hz ▸ hx.1), hz.symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hcast_mem y).2 hy

/-- Signed-bound generalization of [Schrijver2003], §13.2c, Theorem 13.11, printed pp. 207–208.
For arbitrary ambient vertices and finitely many arc indices, the real feasible set with integral
arc bounds and net inflows is the convex hull of its integral flows. A nonzero balance away from
the arc endpoints makes both feasible sets empty. Otherwise, the balance equations reduce to the
finite subtype of endpoints. With finitely many vertices and nonnegative bounds as in the source
setup, the equality asserts integrality of the polytope in (13.24).
Passing `head` before `tail` gives the source's net inflow convention. -/
theorem bounded_transshipment_eq_convexHull {V E : Type*}
    [Fintype E] [DecidableEq V]
    (tail head : E → V) (l u : E → ℤ) (b : V → ℤ) :
    {x : E → ℝ | (∀ e, (l e : ℝ) ≤ x e ∧ x e ≤ (u e : ℝ)) ∧
      signedIncidence ℝ head tail *ᵥ x = fun v => (b v : ℝ)} =
    convexHull ℝ ((fun y : E → ℤ => fun e => (y e : ℝ)) ''
      {y : E → ℤ | (∀ e, l e ≤ y e ∧ y e ≤ u e) ∧ signedIncidence ℤ head tail *ᵥ y = b}) := by
  let S := Finset.univ.image tail ∪ Finset.univ.image head
  let tail' (e : E) : ↥S :=
    ⟨tail e, Finset.mem_union_left _ (Finset.mem_image_of_mem tail (Finset.mem_univ e))⟩
  let head' (e : E) : ↥S :=
    ⟨head e, Finset.mem_union_right _ (Finset.mem_image_of_mem head (Finset.mem_univ e))⟩
  have hrow {R : Type} [Ring R] (f : E → R) (v : ↥S) :
      (signedIncidence R head' tail' *ᵥ f) v = (signedIncidence R head tail *ᵥ f) v := by
    simp only [signedIncidence_mulVec, Subtype.ext_iff, head', tail']
  have hrow_zero {R : Type} [Ring R] (f : E → R) {v : V} (hv : v ∉ S) :
      (signedIncidence R head tail *ᵥ f) v = 0 := by
    have ht (e : E) : v ≠ tail e := fun h => hv (h ▸ (tail' e).property)
    have hh (e : E) : v ≠ head e := fun h => hv (h ▸ (head' e).property)
    exact signedIncidence_mulVec_eq_zero_of_ne head tail f v hh ht
  have hbalance {R : Type} [Ring R] (f : E → R) (d : V → R) :
      signedIncidence R head tail *ᵥ f = d ↔
        (signedIncidence R head' tail' *ᵥ f = fun v : ↥S => d v) ∧
          ∀ v ∉ S, d v = 0 := by
    constructor
    · intro hf
      exact ⟨funext fun v => (hrow f v).trans (congrFun hf v),
        fun v hv => (congrFun hf v).symm.trans (hrow_zero f hv)⟩
    · rintro ⟨hf, hd⟩
      funext v
      by_cases hv : v ∈ S
      · exact (hrow f ⟨v, hv⟩).symm.trans (congrFun hf ⟨v, hv⟩)
      · exact (hrow_zero f hv).trans (hd v hv).symm
  by_cases hb : ∀ v ∉ S, b v = 0
  · simpa only [hbalance, Int.cast_eq_zero, eq_true hb, and_true] using
      bounded_transshipment_eq_convexHull_finite_vertices tail' head' l u (fun v => b v)
  · simp only [hbalance, Int.cast_eq_zero, hb, and_false, ofPred_false, image_empty,
      convexHull_empty]

-- Two parallel arcs carry different fractional flows in the hull.
private example :
    (fun e : Fin 2 => if e = 0 then (1 / 3 : ℝ) else 2 / 3) ∈
      convexHull ℝ ((fun y : Fin 2 → ℤ => fun e => (y e : ℝ)) ''
        {y : Fin 2 → ℤ | (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧
          signedIncidence ℤ (fun _ => (1 : Fin 2)) (fun _ => 0) *ᵥ y =
            fun v => if v = 0 then -1 else 1}) := by
  rw [← bounded_transshipment_eq_convexHull (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (fun _ => 1) (fun v => if v = 0 then -1 else 1)]
  refine ⟨fun e => ?_, funext fun v => ?_⟩
  · fin_cases e <;> norm_num
  · fin_cases v <;> norm_num [signedIncidence_mulVec, Fin.sum_univ_two]

-- A loop contributes zero balance even if its flow is negative and fractional.
private example :
    (fun _ : Unit => (-3 / 2 : ℝ)) ∈
      convexHull ℝ ((fun y : Unit → ℤ => fun e => (y e : ℝ)) ''
        {y : Unit → ℤ | (∀ e, -2 ≤ y e ∧ y e ≤ -1) ∧
          signedIncidence ℤ (fun _ => ()) (fun _ => ()) *ᵥ y = fun _ => 0}) := by
  rw [← bounded_transshipment_eq_convexHull (fun _ => ()) (fun _ => ()) (fun _ => -2)
    (fun _ => -1) (fun _ => 0)]
  refine ⟨fun _ => by norm_num, funext fun v => ?_⟩
  simp [signedIncidence_mulVec]

-- A single arc from 0 to 1 cannot serve a demand at the isolated vertex 2.
private example :
    let tail : Unit → ℕ := fun _ => 0
    let head : Unit → ℕ := fun _ => 1
    let b : ℕ → ℤ := fun v => if v = 2 then 1 else 0
    {x : Unit → ℝ | (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
      signedIncidence ℝ head tail *ᵥ x = fun v => (b v : ℝ)} = ∅ ∧
    convexHull ℝ ((fun y : Unit → ℤ => fun e => (y e : ℝ)) ''
      {y : Unit → ℤ | (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧
        signedIncidence ℤ head tail *ᵥ y = b}) = ∅ := by
  intro tail head b
  have hhull := bounded_transshipment_eq_convexHull tail head
    (fun _ => 0) (fun _ => 1) b
  simp only [Int.cast_zero, Int.cast_one] at hhull
  have hempty : {x : Unit → ℝ | (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
      signedIncidence ℝ head tail *ᵥ x = fun v => (b v : ℝ)} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro x ⟨_, hx⟩
    have hzero := signedIncidence_mulVec_eq_zero_of_ne head tail x 2
      (fun _ => by decide) (fun _ => by decide)
    have h := hzero.symm.trans (congrFun hx 2)
    norm_num [b] at h
  exact ⟨hempty, hhull.symm.trans hempty⟩

-- With no arcs and zero balances, the unique empty flow belongs to the hull.
private example :
    (Fin.elim0 : Fin 0 → ℝ) ∈
      convexHull ℝ ((fun y : Fin 0 → ℤ => fun e => (y e : ℝ)) ''
        {y : Fin 0 → ℤ | (∀ e, 0 ≤ y e ∧ y e ≤ 0) ∧
          signedIncidence ℤ (Fin.elim0 : Fin 0 → ℕ) Fin.elim0 *ᵥ y = fun _ => 0}) := by
  rw [← bounded_transshipment_eq_convexHull Fin.elim0
    (Fin.elim0 : Fin 0 → ℕ) (fun _ => 0) (fun _ => 0) (fun _ => 0)]
  exact ⟨fun e => e.elim0, funext fun _ => by simp [signedIncidence_mulVec]⟩

end Cslib.Matrix.TotalUnimodularity
