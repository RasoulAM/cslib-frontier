/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Analysis.Convex.IntegerDifferences
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int -- shake: keep (ordered additive monoid instance on ℤ)
meta import Mathlib.Tactic.Linarith

/-!
# L-convex difference costs on integer schedules

* `differenceCost` sums real penalties of oriented time differences on feasible schedules and
  takes the value `⊤` elsewhere. The equations `differenceCost_of_feasible` and
  `differenceCost_of_not_feasible` evaluate the two cases.
* `differenceCost_lConvex` proves properness, submodularity and uniform shift invariance.
* `anchoredMoveScore_eq_sub` identifies the executable crossing-arc score with the integer
  cost change of an anchored move.

## References

[Murota, *Discrete Convex Analysis*][Murota2003], §7.1, p. 177, and §7.3, equation (7.14),
p. 183. On a finite set of time-points this is the specialization to an integer STN with a
feasible schedule, real penalties finite everywhere on ℤ, and translation increment zero.
For finite penalties, the midpoint inequality in equation (3.68), p. 95, is equivalent to
nondecreasing first differences by subtracting adjacent values and chaining the inequalities.
In (7.14), the term for a source `u` and destination `v` uses the difference `z = s v - s u`.
For distinct endpoints, sum the soft penalties on that pair (zero for an empty sum) and add
the indicator of `z ≤ D u v`. This indicator is zero when the bound holds and `⊤` otherwise,
so it also represents hard bounds on pairs without soft penalties. An infinite bound gives
the zero indicator. Feasibility ensures that hard self-bounds hold at zero, and soft terms
with coincident endpoints contribute constants that can be set aside and added back.
Proposition 7.9(2) and Theorem 7.10(6), pp. 183–184, give the single-difference and sum
principles behind the construction.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths
open scoped BigOperators

variable {V ι : Type*} [Fintype ι]
/-- Sum the integer penalties of the oriented schedule differences. -/
@[expose] def integerDifferenceCost (src dst : ι → V) (penalty : ι → ℤ → ℤ)
    (s : V → ℤ) : ℤ :=
  ∑ i, penalty i (s (dst i) - s (src i))

/-- Add a common displacement at the selected free events of an anchored schedule.
The origin, represented by `none`, is fixed. -/
@[expose] def anchoredScheduleMove (selected : V → Bool) (q : ℤ)
    (s : Option V → ℤ) : Option V → ℤ
  | none => s none
  | some v => s (some v) + if selected v then q else 0

/-- Score a common displacement of selected free events by summing the penalty changes on
arcs with exactly one selected endpoint. The origin is fixed, and arcs whose endpoints move
together or stay fixed contribute zero without evaluating their penalties. -/
@[expose] def anchoredMoveScore (src dst : ι → Option V) (penalty : ι → ℤ → ℤ)
    (selected : V → Bool) (q : ℤ) (s : Option V → ℤ) : ℤ :=
  let moves (v : Option V) := v.elim false selected
  ∑ i,
    let u := src i
    let v := dst i
    let movesDst := moves v
    if moves u = movesDst then 0 else
      let z := s v - s u
      let shift := if movesDst then q else -q
      penalty i (z + shift) - penalty i z

/-- The crossing-arc score is the moved schedule's integer cost minus the incumbent cost. -/
theorem anchoredMoveScore_eq_sub (src dst : ι → Option V) (penalty : ι → ℤ → ℤ)
    (selected : V → Bool) (q : ℤ) (s : Option V → ℤ) :
    anchoredMoveScore src dst penalty selected q s =
      integerDifferenceCost src dst penalty (anchoredScheduleMove selected q s) -
        integerDifferenceCost src dst penalty s := by
  have hmove (v : Option V) :
      anchoredScheduleMove selected q s v = s v + if v.elim false selected then q else 0 := by
    cases v with
    | none => simp [anchoredScheduleMove]
    | some v => rfl
  rw [anchoredMoveScore, integerDifferenceCost, integerDifferenceCost, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hmove, add_sub_add_comm]
  rcases Bool.eq_false_or_eq_true ((src i).elim false selected) with hs | hs <;>
    rcases Bool.eq_false_or_eq_true ((dst i).elim false selected) with hd | hd <;> simp [hs, hd]

variable (D : V → V → WithTop ℤ) (src dst : ι → V) (penalty : ι → ℤ → ℝ)

/-- The sum of the indexed penalties of the signed durations from `src` to `dst` on feasible
integer schedules, extended by `⊤` on infeasible schedules. -/
noncomputable def differenceCost (s : V → ℤ) : WithTop ℝ :=
  open Classical in
  if (distanceGraph D).IsFeasiblePotential (fun _ => True) s then
    ↑(∑ i, penalty i (s (dst i) - s (src i)))
  else ⊤

variable {D} in
/-- A feasible schedule pays the sum of its duration penalties. -/
theorem differenceCost_of_feasible {s : V → ℤ}
    (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s) :
    differenceCost D src dst penalty s = ↑(∑ i, penalty i (s (dst i) - s (src i))) :=
  ite_eq_left hs

variable {D} in
/-- A schedule violating a hard difference bound has infinite cost. -/
theorem differenceCost_of_not_feasible {s : V → ℤ}
    (hs : ¬ (distanceGraph D).IsFeasiblePotential (fun _ => True) s) :
    differenceCost D src dst penalty s = ⊤ :=
  ite_eq_right hs

/-- Nondecreasing first differences give the global submodular inequality, including at
infeasible schedules. -/
private theorem differenceCost_submodular
    (hpenalty : ∀ i, Monotone fun z => penalty i (z + 1) - penalty i z) (s t : V → ℤ) :
    differenceCost D src dst penalty (s ⊓ t) + differenceCost D src dst penalty (s ⊔ t) ≤
      differenceCost D src dst penalty s + differenceCost D src dst penalty t := by
  by_cases hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s
  · by_cases ht : (distanceGraph D).IsFeasiblePotential (fun _ => True) t
    · have hinf : (distanceGraph D).IsFeasiblePotential (fun _ => True) (s ⊓ t) := hs.min ht
      have hsup : (distanceGraph D).IsFeasiblePotential (fun _ => True) (s ⊔ t) := hs.sup ht
      rw [differenceCost_of_feasible src dst penalty hinf,
        differenceCost_of_feasible src dst penalty hsup,
        differenceCost_of_feasible src dst penalty hs,
        differenceCost_of_feasible src dst penalty ht]
      simp only [← WithTop.coe_add, WithTop.coe_le_coe, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ =>
        Cslib.ForMathlib.min_max_sub_add_le_of_monotone_first_differences
          (hpenalty i) (s (src i)) (t (src i)) (s (dst i)) (t (dst i))
    · simp [differenceCost_of_not_feasible src dst penalty ht]
  · simp [differenceCost_of_not_feasible src dst penalty hs]

/-- Adding the same integer to all time-points leaves the cost unchanged. -/
private theorem differenceCost_add_const (s : V → ℤ) (c : ℤ) :
    differenceCost D src dst penalty (fun v => s v + c) = differenceCost D src dst penalty s := by
  have hshift :
      (distanceGraph D).IsFeasiblePotential (fun _ => True) (fun v => s v + c) ↔
        (distanceGraph D).IsFeasiblePotential (fun _ => True) s :=
    ArcGraph.isFeasiblePotential_add_const_iff c
  by_cases hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s
  · simp only [differenceCost_of_feasible src dst penalty (hshift.mpr hs),
      differenceCost_of_feasible src dst penalty hs, add_sub_add_right_eq_sub]
  · rw [differenceCost_of_not_feasible src dst penalty (mt hshift.mp hs),
      differenceCost_of_not_feasible src dst penalty hs]

/-- A feasible integer STN with nondecreasing first differences for every real penalty has a
proper, submodular cost invariant under uniform integer shifts. On a finite set of time-points,
this specializes Murota (2003), equation (7.14), to translation increment zero. -/
theorem differenceCost_lConvex
    (hfeasible : ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hpenalty : ∀ i, Monotone fun z => penalty i (z + 1) - penalty i z) :
    (∃ s, differenceCost D src dst penalty s ≠ ⊤) ∧
      (∀ s t,
        differenceCost D src dst penalty (s ⊓ t) + differenceCost D src dst penalty (s ⊔ t) ≤
          differenceCost D src dst penalty s + differenceCost D src dst penalty t) ∧
      (∀ (s : V → ℤ) (c : ℤ),
        differenceCost D src dst penalty (fun v => s v + c) = differenceCost D src dst penalty s) :=
  ⟨hfeasible.imp fun _ hs => by
      rw [differenceCost_of_feasible src dst penalty hs]
      exact WithTop.coe_ne_top,
    differenceCost_submodular D src dst penalty hpenalty,
    differenceCost_add_const D src dst penalty⟩

section Examples

private def lateness (target z : ℤ) : ℝ := max 0 ((z : ℝ) - target)

private theorem lateness_slope (target : ℤ) :
    Monotone fun z => lateness target (z + 1) - lateness target z := by
  have step (z : ℤ) : lateness target (z + 1) - lateness target z =
      if target ≤ z then 1 else 0 := by
    by_cases hz : target ≤ z
    · have h₀ : (target : ℝ) ≤ z := by exact_mod_cast hz
      have h₁ : (target : ℝ) ≤ (z + 1 : ℤ) := by exact_mod_cast (show target ≤ z + 1 by omega)
      rw [lateness, lateness, max_eq_right (sub_nonneg.mpr h₀), max_eq_right (sub_nonneg.mpr h₁),
        ite_eq_left hz, Int.cast_add, Int.cast_one]
      linarith
    · have h₁ : ((z + 1 : ℤ) : ℝ) ≤ target := by exact_mod_cast (show z + 1 ≤ target by omega)
      have h₀ : (z : ℝ) ≤ target := by exact_mod_cast (show z ≤ target by omega)
      simp only [lateness, max_eq_left (sub_nonpos.mpr h₀), max_eq_left (sub_nonpos.mpr h₁),
        ite_eq_right hz, sub_self]
  intro a b hab
  dsimp only
  rw [step a, step b]
  by_cases ha : target ≤ a
  · rw [ite_eq_left ha, ite_eq_left (ha.trans hab)]
  · rw [ite_eq_right ha]
    split
    · exact zero_le_one
    · exact le_rfl

private theorem absoluteDeviation_slope (target : ℤ) :
    Monotone fun z : ℤ => |((z + 1 : ℤ) : ℝ) - target| - |(z : ℝ) - target| := by
  have hval (z : ℤ) : |(z : ℝ) - target| = 2 * lateness target z - ((z : ℝ) - target) := by
    apply eq_sub_of_add_eq
    rw [add_comm, lateness, two_mul, max_comm]
    simpa only [posPart_def, two_nsmul] using
      add_abs_eq_two_nsmul_posPart ((z : ℝ) - target)
  intro a b hab
  have hs : lateness target (a + 1) - lateness target a ≤
      lateness target (b + 1) - lateness target b := lateness_slope target hab
  dsimp only
  rw [hval (a + 1), hval a, hval (b + 1), hval b]
  simp only [Int.cast_add, Int.cast_one]
  linarith

-- The finite hard bound is saturated, and `none` is disconnected.
private def exampleBounds : Option Bool → Option Bool → WithTop ℤ
  | some false, some true => (-2 : ℤ)
  | _, _ => ⊤

private def exampleSchedule : Option Bool → ℤ
  | some true => -2
  | _ => 0

private theorem exampleSchedule_feasible :
    (distanceGraph exampleBounds).IsFeasiblePotential (fun _ => True) exampleSchedule := by
  rw [isFeasiblePotential_distanceGraph_iff]
  rintro (_ | (_ | _)) (_ | (_ | _)) <;>
    norm_num [exampleBounds, exampleSchedule, ← WithTop.coe_add]

private example :
    (Monotone fun z : ℤ => |((z + 1 : ℤ) : ℝ) - 1| - |(z : ℝ) - 1|) ∧
    differenceCost exampleBounds (fun _ : Unit => some false) (fun _ => some true)
      (fun _ z => |(z : ℝ) - 1|) exampleSchedule = (3 : ℝ) := by
  constructor
  · simpa only [Int.cast_one] using absoluteDeviation_slope 1
  · rw [differenceCost_of_feasible _ _ _ exampleSchedule_feasible]
    norm_num [exampleSchedule]

private example :
    (Monotone fun z => lateness (-3) (z + 1) - lateness (-3) z) ∧
    differenceCost exampleBounds (fun _ : Unit => some false) (fun _ => some true)
      (fun _ => lateness (-3)) exampleSchedule = (1 : ℝ) := by
  refine ⟨lateness_slope (-3), ?_⟩
  rw [differenceCost_of_feasible _ _ _ exampleSchedule_feasible]
  norm_num [exampleSchedule, lateness, max_eq_right]

-- Parallel penalties contribute 3 and 1 at duration -2, and the self-loop contributes 5 at zero.
private example :
    differenceCost exampleBounds
      (fun i : Fin 3 => if i = 2 then none else some false)
      (fun i => if i = 2 then none else some true)
      (fun i z => if i = 0 then |(z : ℝ) - 1| else if i = 1 then lateness (-3) z else (z : ℝ) + 5)
      exampleSchedule = (9 : ℝ) := by
  rw [differenceCost_of_feasible _ _ _ exampleSchedule_feasible]
  norm_num [Fin.sum_univ_three, exampleSchedule, lateness, max_eq_right]

private example :
    differenceCost exampleBounds (fun _ : Unit => some false) (fun _ => some true)
      (fun _ => lateness (-3)) (fun _ => 0) = ⊤ := by
  apply differenceCost_of_not_feasible
  intro hs
  have h := isFeasiblePotential_distanceGraph_iff.mp hs (some false) (some true)
  change ((0 : ℤ) : WithTop ℤ) ≤ (↑(0 : ℤ) + ↑(-2 : ℤ)) at h
  rw [← WithTop.coe_add, WithTop.coe_le_coe] at h
  omega

private example :
    differenceCost exampleBounds (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) exampleSchedule = (0 : ℝ) := by
  simp [differenceCost_of_feasible _ _ _ exampleSchedule_feasible]

private example :
    differenceCost exampleBounds (fun _ : Unit => none) (fun _ => none)
      (fun _ _ => 0) exampleSchedule = (0 : ℝ) := by
  rw [differenceCost_of_feasible _ _ _ exampleSchedule_feasible, Finset.sum_const_zero]

-- A negative hard self-bound forbids even a singleton schedule with no penalties.
private example :
    differenceCost (fun _ _ : Unit => ((-1 : ℤ) : WithTop ℤ))
      (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun _ => 0) = ⊤ := by
  apply differenceCost_of_not_feasible
  intro hs
  have h := isFeasiblePotential_distanceGraph_iff.mp hs () ()
  change ((0 : ℤ) : WithTop ℤ) ≤ (↑(0 : ℤ) + ↑(-1 : ℤ)) at h
  rw [← WithTop.coe_add, WithTop.coe_le_coe] at h
  omega

end Examples

end Cslib.Algorithms.TemporalNetworks
