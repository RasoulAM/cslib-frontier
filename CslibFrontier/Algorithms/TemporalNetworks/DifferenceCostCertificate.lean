/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCost
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SignedIncidence
import CslibFrontier.Foundations.Algebra.Order.WithTop
import CslibFrontier.Foundations.Analysis.Convex.IntegerDifferences
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.FinCases

/-!
# Balanced prices certify integer STN difference-cost optima

Real prices on the indexed integer duration penalties certify optimality if they conserve
price at each event and support every penalty over the corresponding hard upper bound.
Nondecreasing first differences reduce each support check to neighboring slopes. At a binding
upper bound only the backward slope constrains the price.

## Main results

* `differenceCost_le_of_balanced_slopes`: balanced real prices satisfying the neighboring
  slope bounds certify a global minimum of the difference cost.

## References

This independent STN formulation uses the difference-cost model of
[Murota, *Discrete Convex Analysis*][Murota2003] as background. It proves sufficiency of
a given certificate. Certificate existence and convex-flow duality are separate questions.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths Cslib.ForMathlib Cslib.ForMathlib.Matrix
open _root_.Matrix
open scoped BigOperators

variable {V ι : Type*} [DecidableEq V] [Fintype ι]
variable {D : V → V → WithTop ℤ} {src dst : ι → V} {penalty : ι → ℤ → ℝ}
variable {s : V → ℤ} {price : ι → ℝ}

/-- A feasible schedule minimizes difference cost if the signed prices have zero net outflow
at every event and each price gives an affine support over its arc's allowed durations.
The same indexed family may include parallel arcs, loops and zero penalties on hard-only arcs. -/
private theorem differenceCost_le_of_balanced_prices
    (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hbalance : signedIncidence ℝ src dst *ᵥ price = 0)
    (hsupport : ∀ i (z : ℤ), (z : WithTop ℤ) ≤ D (src i) (dst i) →
      penalty i (s (dst i) - s (src i)) +
        price i * ((z - (s (dst i) - s (src i)) : ℤ) : ℝ) ≤ penalty i z)
    (t : V → ℤ) :
    differenceCost D src dst penalty s ≤ differenceCost D src dst penalty t := by
  by_cases ht : (distanceGraph D).IsFeasiblePotential (fun _ => True) t
  · have hduration (i : ι) : (↑(t (dst i) - t (src i)) : WithTop ℤ) ≤ D (src i) (dst i) := by
      exact WithTop.coe_le_coe_add_iff.mp
        (isFeasiblePotential_distanceGraph_iff.mp ht (src i) (dst i))
    have hcancel :
        ∑ i, price i *
          (((t (dst i) - t (src i)) - (s (dst i) - s (src i)) : ℤ) : ℝ) = 0 := by
      calc
        _ = ∑ i, price i * (((t (dst i) - s (dst i) : ℤ) : ℝ) -
            ((t (src i) - s (src i) : ℤ) : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sub_sub_sub_comm (t (dst i)), Int.cast_sub]
        _ = 0 := sum_mul_sub_eq_zero_of_signedIncidence_mulVec_eq_zero hbalance
          (fun v => ((t v - s v : ℤ) : ℝ))
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      hsupport i (t (dst i) - t (src i)) (hduration i)
    rw [Finset.sum_add_distrib, hcancel, add_zero] at hsum
    rw [differenceCost_of_feasible src dst penalty hs,
      differenceCost_of_feasible src dst penalty ht]
    exact WithTop.coe_le_coe.mpr hsum
  · rw [differenceCost_of_not_feasible src dst penalty ht]
    exact le_top

/-- For penalties with nondecreasing first differences, balanced real prices certify optimality
if every price is at least the backward slope and at most the forward slope whenever the
next integer duration satisfies the hard upper bound. -/
theorem differenceCost_le_of_balanced_slopes
    (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hbalance : signedIncidence ℝ src dst *ᵥ price = 0)
    (hconvex : ∀ i, Monotone fun z => penalty i (z + 1) - penalty i z)
    (hback : ∀ i, penalty i (s (dst i) - s (src i)) -
      penalty i (s (dst i) - s (src i) - 1) ≤ price i)
    (hforward : ∀ i, (↑(s (dst i) - s (src i) + 1) : WithTop ℤ) ≤ D (src i) (dst i) →
      price i ≤ penalty i (s (dst i) - s (src i) + 1) -
        penalty i (s (dst i) - s (src i)))
    (t : V → ℤ) :
    differenceCost D src dst penalty s ≤ differenceCost D src dst penalty t := by
  refine differenceCost_le_of_balanced_prices hs hbalance (fun i z hz => ?_) t
  rw [mul_comm (price i), ← zsmul_eq_mul]
  exact affine_le_of_monotone_first_differences (hconvex i) (fun _ => hback i) fun h =>
    hforward i ((WithTop.coe_le_coe.mpr (by omega)).trans hz)

section BindingBound

private def bindingBounds (u v : Fin 2) : WithTop ℤ :=
  if u = 1 ∧ v = 0 then ⊤ else if u = 1 then 1 else 0

private def bindingSrc (i : Fin 5) : Fin 2 := if i = 2 ∨ i = 4 then 1 else 0

private def bindingDst (i : Fin 5) : Fin 2 := if i < 2 ∨ i = 4 then 1 else 0

private noncomputable def bindingPenalty (i : Fin 5) (z : ℤ) : ℝ :=
  if i = 2 then (1 / 2 : ℝ) * z else 0

private noncomputable def bindingPrice (i : Fin 5) : ℝ :=
  if i = 4 then 0 else if i = 2 then 1 / 2 else 1 / 4

private def bindingSchedule (z : ℤ) (i : Fin 2) : ℤ := if i = 0 then 0 else z

private theorem bindingSchedule_feasible {z : ℤ} (hz : z ≤ 0) :
    (distanceGraph bindingBounds).IsFeasiblePotential (fun _ => True) (bindingSchedule z) := by
  rw [isFeasiblePotential_distanceGraph_iff]
  intro u v
  have hloop : (z : WithTop ℤ) ≤ z + 1 := le_add_of_nonneg_right (by norm_num)
  fin_cases u <;> fin_cases v <;> simp [bindingBounds, bindingSchedule, hz, hloop]

-- The unbounded reverse arc requires price 1/2, its slope in both directions.
-- The two parallel forward arcs balance it with price 1/4 each.
-- The binding self-loop at vertex zero carries price 1/4 and contributes zero net outflow.
-- The loop at vertex one has one unit of forward slack and price zero.
private theorem bindingPriceCertificate (t : Fin 2 → ℤ) :
    differenceCost bindingBounds bindingSrc bindingDst bindingPenalty (bindingSchedule 0) ≤
      differenceCost bindingBounds bindingSrc bindingDst bindingPenalty t := by
  apply differenceCost_le_of_balanced_slopes (price := bindingPrice)
    (bindingSchedule_feasible le_rfl)
  · funext v
    fin_cases v <;>
      norm_num [signedIncidence_mulVec, Fin.sum_univ_succ, bindingSrc, bindingDst, bindingPrice]
  · intro i a b _
    fin_cases i <;> norm_num [bindingPenalty, Int.cast_add, mul_add, add_sub_cancel_right]
  · intro i
    fin_cases i <;> norm_num [bindingPenalty, bindingSchedule, bindingPrice, bindingSrc, bindingDst]
  · intro i hi
    fin_cases i <;> norm_num [bindingSchedule, bindingPrice, bindingPenalty, bindingSrc, bindingDst]
    all_goals
      have himpossible : ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := by
        simpa [bindingBounds, bindingSchedule, bindingSrc, bindingDst] using hi
      have := WithTop.coe_le_coe.mp himpossible
      omega

-- The zero-cost optimum is attained. A negative forward duration is feasible, and its
-- positive reverse duration lies on the unbounded arc. A positive forward duration costs top.
private example :
    (∀ t, differenceCost bindingBounds bindingSrc bindingDst bindingPenalty (bindingSchedule 0) ≤
      differenceCost bindingBounds bindingSrc bindingDst bindingPenalty t) ∧
    differenceCost bindingBounds bindingSrc bindingDst bindingPenalty (bindingSchedule 0) = 0 ∧
    differenceCost bindingBounds bindingSrc bindingDst bindingPenalty (bindingSchedule (-1)) =
      ↑(1 / 2 : ℝ) ∧
    differenceCost bindingBounds bindingSrc bindingDst bindingPenalty (bindingSchedule 1) = ⊤ := by
  refine ⟨bindingPriceCertificate, ?_, ?_, ?_⟩
  · rw [differenceCost_of_feasible _ _ _ (bindingSchedule_feasible le_rfl)]
    norm_num [Fin.sum_univ_succ, bindingPenalty, bindingSchedule, bindingSrc, bindingDst]
  · rw [differenceCost_of_feasible _ _ _ (bindingSchedule_feasible (by omega))]
    norm_num [Fin.sum_univ_succ, bindingPenalty, bindingSchedule, bindingSrc, bindingDst]
  · apply differenceCost_of_not_feasible
    rw [isFeasiblePotential_distanceGraph_iff]
    intro h
    have h01 := h 0 1
    have himpossible : ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := by
      simpa [bindingBounds, bindingSchedule, ← WithTop.coe_add] using h01
    have := WithTop.coe_le_coe.mp himpossible
    omega

end BindingBound

end Cslib.Algorithms.TemporalNetworks
