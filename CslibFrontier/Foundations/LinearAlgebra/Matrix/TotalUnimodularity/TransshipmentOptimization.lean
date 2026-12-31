/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SignedIncidence
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Foundations.Analysis.Convex.GeneratorOptimum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.TransshipmentHull
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Integral optima for bounded transshipments

This is a corollary of [Schrijver2003] Theorem 13.11 (§13.2c, (13.24)) and §5.15.
The source uses a finite vertex set and nonnegative bounds in (13.24). Lean uses the
signed-bound hull `bounded_transshipment_eq_convexHull` on the finite subtype of arc
endpoints. The real feasible flow forces zero balance at all other vertices. As in §5.15,
the hull description yields an integral minimizer for any real linear objective.

## Main results

* `exists_integral_minimizer_bounded_transshipment`: an integral feasible flow
  whose coordinatewise real cast is feasible and minimizes the real objective.
-/

public section

namespace Cslib.Matrix.TotalUnimodularity

open Cslib.ForMathlib.Matrix Set
open scoped _root_.Matrix

/-- A real feasible point for signed integral arc bounds and integral net inflows ensures an
integral feasible flow whose real cast attains the minimum of any real linear objective.
The arc indices are finite and allow parallel arcs. Taking the head before the tail in
`signedIncidence` gives net inflow with zero contribution from loops. The proof uses the
signed-bound version of [Schrijver2003] Theorem 13.11 and §5.15 on the finite subtype of
arc endpoints, allowing an arbitrary ambient vertex type. -/
theorem exists_integral_minimizer_bounded_transshipment {V E : Type*}
    [Fintype E] [DecidableEq V]
    (tail head : E → V) (l u : E → ℤ) (b : V → ℤ)
    (objective : (E → ℝ) →ₗ[ℝ] ℝ)
    {x : E → ℝ} (hx : ∀ e, (l e : ℝ) ≤ x e ∧ x e ≤ (u e : ℝ))
    (hbal : signedIncidence ℝ head tail *ᵥ x = fun v => (b v : ℝ)) :
    ∃ y : E → ℤ, (∀ e, l e ≤ y e ∧ y e ≤ u e) ∧
      signedIncidence ℤ head tail *ᵥ y = b ∧
      (∀ e, (l e : ℝ) ≤ (y e : ℝ) ∧ (y e : ℝ) ≤ (u e : ℝ)) ∧
      (signedIncidence ℝ head tail *ᵥ (fun e => (y e : ℝ)) = fun v => (b v : ℝ)) ∧
      ∀ z : E → ℝ, (∀ e, (l e : ℝ) ≤ z e ∧ z e ≤ (u e : ℝ)) →
        (signedIncidence ℝ head tail *ᵥ z = fun v => (b v : ℝ)) →
        objective (fun e => (y e : ℝ)) ≤ objective z := by
  classical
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
  have hb_zero {v : V} (hv : v ∉ S) : b v = 0 := by
    simpa only [Int.cast_eq_zero] using (congrFun hbal v).symm.trans (hrow_zero x hv)
  have extendBalance {R : Type} [Ring R] {f : E → R} {d : V → R}
      (hd : ∀ v ∉ S, d v = 0)
      (hf : signedIncidence R head' tail' *ᵥ f = fun v : ↥S => d v) :
      signedIncidence R head tail *ᵥ f = d := by
    funext v
    by_cases hv : v ∈ S
    · exact (hrow f ⟨v, hv⟩).symm.trans (congrFun hf ⟨v, hv⟩)
    · exact (hrow_zero f hv).trans (hd v hv).symm
  let b' (v : ↥S) := b v
  let I := {y : E → ℤ | (∀ e, l e ≤ y e ∧ y e ≤ u e) ∧
    signedIncidence ℤ head' tail' *ᵥ y = b'}
  let P := {z : E → ℝ | (∀ e, (l e : ℝ) ≤ z e ∧ z e ≤ (u e : ℝ)) ∧
    signedIncidence ℝ head' tail' *ᵥ z = fun v => (b' v : ℝ)}
  let toReal (y : E → ℤ) (e : E) : ℝ := y e
  have hhull : P = convexHull ℝ (toReal '' I) :=
    bounded_transshipment_eq_convexHull tail' head' l u b'
  have restrictFeasible (z : E → ℝ) (hz : ∀ e, (l e : ℝ) ≤ z e ∧ z e ≤ (u e : ℝ))
      (hzb : signedIncidence ℝ head tail *ᵥ z = fun v => (b v : ℝ)) : z ∈ P :=
    ⟨hz, funext fun v => (hrow z v).trans (congrFun hzb v)⟩
  have hne : I.Nonempty := by
    rw [← image_nonempty (f := toReal), ← convexHull_nonempty_iff (𝕜 := ℝ), ← hhull]
    exact ⟨x, restrictFeasible x hx hbal⟩
  have hfinite : I.Finite :=
    (finite_Icc l u).subset fun _ hy => ⟨fun e => (hy.1 e).1, fun e => (hy.1 e).2⟩
  obtain ⟨y, hy, hmin⟩ :=
    Cslib.ForMathlib.exists_minimizing_index_convexHull hfinite hne toReal objective
  have hcast : toReal y ∈ P := hhull ▸ subset_convexHull ℝ _ (mem_image_of_mem toReal hy)
  refine ⟨y, hy.1, extendBalance (fun _ hv => hb_zero hv) hy.2, hcast.1, ?_,
    fun z hz hzb => hmin z (hhull ▸ restrictFeasible z hz hzb)⟩
  exact extendBalance (fun _ hv => Int.cast_eq_zero.mpr (hb_zero hv)) hcast.2

-- On ℕ, two parallel arcs with costs 0 and 1 strictly improve on the split (1/3, 2/3).
private example :
    let x (e : Fin 2) : ℝ := if e = 0 then 1 / 3 else 2 / 3
    let b (v : ℕ) : ℤ := if v = 0 then -1 else if v = 1 then 1 else 0
    (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
    (signedIncidence ℝ (fun _ => (1 : ℕ)) (fun _ => 0) *ᵥ x =
      fun v => (b v : ℝ)) ∧
    ∃ y : Fin 2 → ℤ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧
      signedIncidence ℤ (fun _ => (1 : ℕ)) (fun _ => 0) *ᵥ y = b ∧
      y 1 = 0 ∧ (y 1 : ℝ) < x 1 := by
  intro x b
  have hx (e : Fin 2) : (0 : ℝ) ≤ x e ∧ x e ≤ 1 := by
    fin_cases e <;> norm_num [x]
  have hbal : signedIncidence ℝ (fun _ : Fin 2 => (1 : ℕ)) (fun _ => 0) *ᵥ x =
      fun v => (b v : ℝ) := by
    ext v
    rcases v with _ | (_ | v) <;> norm_num [signedIncidence_mulVec, Fin.sum_univ_two, x, b]
  obtain ⟨y, hy, hyb, _, _, hmin⟩ := exists_integral_minimizer_bounded_transshipment
    (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1) b (LinearMap.proj 1)
    (x := x) (by simpa only [Int.cast_zero, Int.cast_one] using hx) hbal
  let z (e : Fin 2) : ℝ := if e = 0 then 1 else 0
  have hz (e : Fin 2) : ((0 : ℤ) : ℝ) ≤ z e ∧ z e ≤ ((1 : ℤ) : ℝ) := by
    fin_cases e <;> norm_num [z]
  have hzb : signedIncidence ℝ (fun _ : Fin 2 => (1 : ℕ)) (fun _ => 0) *ᵥ z =
      fun v => (b v : ℝ) := by
    ext v
    rcases v with _ | (_ | v) <;> norm_num [signedIncidence_mulVec, Fin.sum_univ_two, z, b]
  have hycost : (y 1 : ℝ) ≤ 0 := hmin z hz hzb
  have hyval : y 1 = 0 := le_antisymm (by exact_mod_cast hycost) (hy 1).1
  exact ⟨hx, hbal, y, hy, hyb, hyval, hycost.trans_lt (by norm_num [x])⟩

-- A positive cost on a loop with bounds [-2, -1] attains its minimum at -2.
private example :
    ∃ y : Unit → ℤ, (∀ e, -2 ≤ y e ∧ y e ≤ -1) ∧
      signedIncidence ℤ (fun _ => ()) (fun _ => ()) *ᵥ y = (fun _ => 0) ∧ y () = -2 := by
  obtain ⟨y, hy, hyb, _, _, hmin⟩ := exists_integral_minimizer_bounded_transshipment
    (fun _ => ()) (fun _ => ()) (fun _ => -2) (fun _ => -1) (fun _ => 0) (LinearMap.proj ())
    (x := fun _ => -3 / 2) (fun _ => by norm_num)
    (funext fun _ => by simp [signedIncidence_mulVec])
  have hcost : (y () : ℝ) ≤ -2 :=
    hmin (fun _ => -2) (fun _ => by norm_num) (funext fun _ => by simp [signedIncidence_mulVec])
  exact ⟨y, hy, hyb, le_antisymm (by exact_mod_cast hcost) (hy ()).1⟩

-- With no arcs, an isolated vertex demanding one unit makes the relaxation infeasible.
private example :
    ¬ ∃ x : Fin 0 → ℝ,
      signedIncidence ℝ (fun _ => ()) (fun _ => ()) *ᵥ x = fun _ => 1 := by
  rintro ⟨x, hx⟩
  have h := congrFun hx ()
  simp [signedIncidence_mulVec] at h

end Cslib.Matrix.TotalUnimodularity
