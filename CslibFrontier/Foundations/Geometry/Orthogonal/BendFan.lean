/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.StraightRay
import CslibFrontier.Foundations.Geometry.Orthogonal.Separation
import Mathlib.Tactic.Linarith

/-!
# Sign-preserving orthogonal connectors for two incident rays

Inserted bends can lie on a period seam. The two local routes respect every coordinate
half-plane shared by the original rays. On the same vertical side, their ports follow
the order of their outgoing heights.

## Main definitions

* `RayClass` records the coordinate signs of a ray.
* `Profile.ofRays` assigns the two rays to slots, and `Profile.route` joins each slot
  to a boundary port.

## Main results

* `Profile.ofRays_valid` gives a valid profile for two distinct rays.
* `Profile.port_height_order` compares the ports of two rays on the same vertical side.
* `Profile.route_preserves_halfPlanes` and `Profile.routes_contact` control the
  support of its connectors.

## References

Adapted from `OrthogonalBendFanTemplates` and `OrthogonalBendFanAssignment` in the
lean-trominoes companion at revision `96661a4d0aec857da619478f5f6ac0e3b4011f9c`.
-/

public section

namespace Cslib.Orthogonal.BendFan

/-- The coordinate signs of a nonzero planar ray. -/
inductive RayClass
  | north | eastUp | east | eastDown | south | westDown | west | westUp
  deriving DecidableEq

/-- The horizontal coordinate sign of a ray class. -/
@[expose] def RayClass.horizontalSign : RayClass → ℤ
  | .eastUp | .east | .eastDown => 1
  | .westUp | .west | .westDown => -1
  | .north | .south => 0

/-- The vertical coordinate sign of a ray class. -/
@[expose] def RayClass.verticalSign : RayClass → ℤ
  | .north | .eastUp | .westUp => 1
  | .south | .eastDown | .westDown => -1
  | .east | .west => 0

/-- Classify a rational ray by the signs of its coordinate displacements. -/
@[expose] def RayClass.ofRay : StraightRay → RayClass
  | .right m => if 0 < m then .eastUp else if m < 0 then .eastDown else .east
  | .left m => if m < 0 then .westUp else if 0 < m then .westDown else .west
  | .up => .north
  | .down => .south

/-- The two ray classes that determine a bend fan, in descending outward height order
when both rays leave through the same vertical side. -/
structure Profile where
  /-- Ray class in the first slot. -/
  first : RayClass
  /-- Ray class in the second slot. -/
  second : RayClass

namespace Profile

/-- Both rays leave through the same vertical side of the bend rectangle. -/
@[expose] def sameSide (P : Profile) : Prop :=
  P.first.horizontalSign = P.second.horizontalSign ∧ P.first.horizontalSign ≠ 0

instance (P : Profile) : Decidable P.sameSide := by
  unfold sameSide
  infer_instance

/-- The profile separates the two rays and orders them by height on a shared side. -/
@[expose] def Valid (P : Profile) : Prop :=
  if P.sameSide then
    P.second.verticalSign ≤ P.first.verticalSign ∧
      ¬(P.first.verticalSign = 0 ∧ P.second.verticalSign = 0)
  else P.first ≠ P.second

instance (P : Profile) : Decidable P.Valid := by
  unfold Valid
  infer_instance

/-- The signed height at unit outward horizontal displacement, or at the vertical unit step. -/
@[expose] def outwardHeight : StraightRay → ℚ
  | .right m => m
  | .left m => -m
  | .up => 1
  | .down => -1

/-- Sort two outgoing rays by their height at unit horizontal displacement. Vertical rays
use their signed unit step. -/
def ofRays (a b : StraightRay) : Profile :=
  if outwardHeight a < outwardHeight b then ⟨RayClass.ofRay b, RayClass.ofRay a⟩
  else ⟨RayClass.ofRay a, RayClass.ofRay b⟩

/-- Sorting the input rays by height does not change whether they share a vertical side. -/
theorem ofRays_sameSide_iff (a b : StraightRay) : (ofRays a b).sameSide ↔
    (RayClass.ofRay a).horizontalSign = (RayClass.ofRay b).horizontalSign ∧
      (RayClass.ofRay a).horizontalSign ≠ 0 := by
  unfold ofRays
  split
  · change (_ = _ ∧ _ ≠ 0) ↔ (_ = _ ∧ _ ≠ 0)
    constructor <;> rintro ⟨h, hn⟩ <;> exact ⟨h.symm, h ▸ hn⟩
  · rfl

/-- The slot for an input ray after assigning the bend profile. The flag is true for the
second input ray. -/
def slot (a b : StraightRay) (second : Bool) : Bool :=
  if outwardHeight a < outwardHeight b then !second else second

/-- The two input rays occupy opposite slots of the chosen profile. -/
theorem slot_true (a b : StraightRay) : slot a b true = !(slot a b false) := by
  unfold slot
  split <;> rfl

/-- Every distinct pair of rational rays gives a valid bend profile. -/
theorem ofRays_valid {a b : StraightRay} (hne : a ≠ b) : (ofRays a b).Valid := by
  unfold ofRays
  split_ifs with h
  all_goals
    cases a <;> cases b <;> simp only [RayClass.ofRay, outwardHeight] at * <;>
      (try split_ifs at *)
  all_goals
    first
    | decide +kernel
    | exact (hne rfl).elim
    | exfalso
      first
      | linarith
      | apply hne
        congr 1
        linarith

/-- The slot assignment recovers the ray class of the given input ray. -/
theorem ofRays_slot (a b : StraightRay) (second : Bool) :
    (if slot a b second then (ofRays a b).second else (ofRays a b).first) =
      RayClass.ofRay (if second then b else a) := by
  cases second <;> by_cases h : outwardHeight a < outwardHeight b <;> simp [slot, ofRays, h]

private def horizontalConnector (x y : ℤ) (verticalFirst : Bool) : Route :=
  if y = 0 then [(0, 0), (x, 0)]
  else if verticalFirst then [(0, 0), (0, y), (x, y)]
  else [(0, 0), (x, 0), (x, y)]

private def singleConnector (ray : RayClass) : Route :=
  if ray.horizontalSign = 0 then [(0, 0), (0, 10 * ray.verticalSign)]
  else horizontalConnector (5 * ray.horizontalSign) (2 * ray.verticalSign) false

/-- The bend connector in the first or second slot. -/
def route (P : Profile) (second : Bool) : Route :=
  if P.sameSide then
    let x := 5 * P.first.horizontalSign
    if P.first.verticalSign = P.second.verticalSign then
      if P.first.verticalSign = 1 then
        if second then horizontalConnector x 2 false else horizontalConnector x 4 true
      else if second then horizontalConnector x (-4) true else horizontalConnector x (-2) false
    else
      horizontalConnector x (2 * (if second then P.second.verticalSign else P.first.verticalSign))
        true
  else singleConnector (if second then P.second else P.first)

/-- The boundary port of a bend connector. -/
def port (P : Profile) (second : Bool) : Point := (P.route second).getLast?.getD 0

/-- Each bend route starts at the origin and reaches its designated boundary port. -/
theorem endpoints (P : Profile) (second : Bool) :
    (P.route second).head? = some 0 ∧ (P.route second).getLast? = some (P.port second) := by
  obtain ⟨a, b⟩ := P
  cases a <;> cases b <;> cases second <;> decide +kernel

/-- Each bend route consists of proper axis-aligned segments. -/
theorem route_orthogonal (P : Profile) (second : Bool) :
    IsOrthogonal (P.route second) := by
  obtain ⟨a, b⟩ := P
  cases a <;> cases b <;> cases second <;> decide +kernel

/-- Each bend route is continuously simple. -/
theorem route_simple (P : Profile) (second : Bool) : IsSimple (P.route second) := by
  apply isSimple_of_segmentContactCheck
  · obtain ⟨a, b⟩ := P
    cases a <;> cases b <;> cases second <;> decide +kernel
  · obtain ⟨a, b⟩ := P
    cases a <;> cases b <;> cases second <;> decide +kernel

/-- Every bend connector stays in the closed vertex rectangle. -/
theorem route_support_bounds {P : Profile} {second : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (P.route second)) : -5 ≤ p.1 ∧ p.1 ≤ 5 ∧ -10 ≤ p.2 ∧ p.2 ≤ 10 := by
  have hb : ∀ q ∈ P.route second, -5 ≤ q.1 ∧ q.1 ≤ 5 ∧ -10 ≤ q.2 ∧ q.2 ≤ 10 := by
    obtain ⟨a, b⟩ := P
    cases a <;> cases b <;> cases second <;> decide +kernel
  simpa using support_bounds_of_points hb hp

/-- A valid bend connector stays in each closed coordinate half-plane containing both rays. -/
theorem route_preserves_halfPlanes {P : Profile} (hP : P.Valid) {second : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (P.route second)) :
    ((0 ≤ P.first.horizontalSign ∧ 0 ≤ P.second.horizontalSign) → 0 ≤ p.1) ∧
      ((P.first.horizontalSign ≤ 0 ∧ P.second.horizontalSign ≤ 0) → p.1 ≤ 0) ∧
      ((0 ≤ P.first.verticalSign ∧ 0 ≤ P.second.verticalSign) → 0 ≤ p.2) ∧
      ((P.first.verticalSign ≤ 0 ∧ P.second.verticalSign ≤ 0) → p.2 ≤ 0) := by
  let lower (a b limit : ℤ) := if 0 ≤ a ∧ 0 ≤ b then 0 else -limit
  let upper (a b limit : ℤ) := if a ≤ 0 ∧ b ≤ 0 then 0 else limit
  have hb : ∀ q ∈ P.route second,
      lower P.first.horizontalSign P.second.horizontalSign 5 ≤ q.1 ∧
      q.1 ≤ upper P.first.horizontalSign P.second.horizontalSign 5 ∧
      lower P.first.verticalSign P.second.verticalSign 10 ≤ q.2 ∧
      q.2 ≤ upper P.first.verticalSign P.second.verticalSign 10 := by
    dsimp only [lower, upper]
    revert hP
    obtain ⟨a, b⟩ := P
    cases a <;> cases b <;> cases second <;> decide +kernel
  obtain ⟨hx, hx', hy, hy'⟩ := support_bounds_of_points hb hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    simpa only [lower, ite_eq_left h, Int.cast_zero] using hx
  · intro h
    simpa only [upper, ite_eq_left h, Int.cast_zero] using hx'
  · intro h
    simpa only [lower, ite_eq_left h, Int.cast_zero] using hy
  · intro h
    simpa only [upper, ite_eq_left h, Int.cast_zero] using hy'

/-- The two routes of a valid bend fan only meet at the center. -/
theorem routes_contact {P : Profile} (hP : P.Valid) {p : ℝ × ℝ}
    (h₀ : p ∈ support (P.route false)) (h₁ : p ∈ support (P.route true)) : p = realPoint 0 := by
  have hc : routeContactCheck [0] (P.route false) (P.route true) = true := by
    revert hP
    obtain ⟨a, b⟩ := P
    cases a <;> cases b <;> decide +kernel
  obtain ⟨q, hq, rfl⟩ := routeContactCheck_sound hc h₀ h₁
  exact congrArg realPoint (List.mem_singleton.mp hq)

/-- A bend port lies on the side selected by the ray's horizontal sign. For vertical rays it
lies at the top or bottom midpoint. -/
theorem port_boundary (P : Profile) (second : Bool) :
    let ray := if second then P.second else P.first
    (P.port second).1 = 5 * ray.horizontalSign ∧
      (ray.horizontalSign = 0 → (P.port second).2 = 10 * ray.verticalSign) := by
  obtain ⟨a, b⟩ := P
  cases a <;> cases b <;> cases second <;> decide +kernel

/-- The first port on a shared vertical side is at least two units above the second port. -/
theorem port_gap {P : Profile} (hP : P.Valid) (hs : P.sameSide) :
    (P.port true).2 + 2 ≤ (P.port false).2 := by
  revert hP hs
  obtain ⟨a, b⟩ := P
  cases a <;> cases b <;> decide +kernel

/-- Of two rays leaving through the same vertical side, the one with smaller outward height
gets a port at least two units below the other one. The flag selects the lower input ray. -/
theorem port_height_order {a b : StraightRay} (hs : (ofRays a b).sameSide) (lower : Bool)
    (hlt : (if lower then outwardHeight b else outwardHeight a) <
      (if lower then outwardHeight a else outwardHeight b)) :
    ((ofRays a b).port (slot a b lower)).2 + 2 ≤
      ((ofRays a b).port (slot a b (!lower))).2 := by
  have hne : a ≠ b := by
    rintro rfl
    cases lower <;> exact (lt_irrefl _) hlt
  have hgap := port_gap (ofRays_valid hne) hs
  cases lower
  · change outwardHeight a < outwardHeight b at hlt
    simpa only [slot, ite_eq_left hlt, Bool.not_false, Bool.not_true] using hgap
  · change outwardHeight b < outwardHeight a at hlt
    simpa only [slot, ite_eq_right hlt.not_gt, Bool.not_true] using hgap

/-- A bend connector avoids the other connector's boundary port. -/
theorem route_avoids_other_port {P : Profile} (hP : P.Valid) (second : Bool) :
    realPoint (P.port (!second)) ∉ support (P.route second) := by
  apply not_mem_support_of_routeContactCheck
  revert hP
  obtain ⟨a, b⟩ := P
  cases a <;> cases b <;> cases second <;> decide +kernel

end Profile
end Cslib.Orthogonal.BendFan
