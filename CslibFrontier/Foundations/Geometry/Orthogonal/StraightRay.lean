/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rational directions of lattice rays

The direction of a nonzero integer displacement is its signed horizontal direction and rational
slope, or its vertical direction. Two segments with common start and equal directions each
contain the point half a grid unit along the corresponding axis of the ray.

Adapted from `LeanTrominoes.Common.Geometry.GridSegmentStraightRayKeys` at revision
`96661a4d0aec857da619478f5f6ac0e3b4011f9c`.
-/

public section

namespace Cslib.Orthogonal

/-- The direction of a straight ray through two distinct grid points. -/
inductive StraightRay where
  /-- A ray with positive horizontal displacement and the given rise over run. -/
  | right (slope : ℚ)
  /-- A ray with negative horizontal displacement and the given rise over run. -/
  | left (slope : ℚ)
  /-- A ray directed vertically upwards. -/
  | up
  /-- A ray directed vertically downwards. -/
  | down
  deriving DecidableEq

namespace StraightRay

/-- Classify a grid displacement by direction and slope. The zero displacement returns `down`. -/
@[expose] def ofDisplacement (v : Point) : StraightRay :=
  if 0 < v.1 then .right ((v.2 : ℚ) / v.1)
  else if v.1 < 0 then .left ((v.2 : ℚ) / v.1)
  else if 0 < v.2 then .up else .down

/-- A displacement gives a rightward ray exactly when it has positive horizontal component
and the given rise over run. -/
theorem ofDisplacement_eq_right_iff {v : Point} {s : ℚ} :
    ofDisplacement v = .right s ↔ 0 < v.1 ∧ (v.2 : ℚ) / v.1 = s := by
  rcases lt_trichotomy v.1 0 with h | h | h
  · simp [ofDisplacement, h, h.not_gt]
  · by_cases hy : 0 < v.2 <;> simp [ofDisplacement, h, hy]
  · simp [ofDisplacement, h]

/-- A displacement gives a leftward ray exactly when it has negative horizontal component
and the given rise over run. -/
theorem ofDisplacement_eq_left_iff {v : Point} {s : ℚ} :
    ofDisplacement v = .left s ↔ v.1 < 0 ∧ (v.2 : ℚ) / v.1 = s := by
  rcases lt_trichotomy v.1 0 with h | h | h
  · simp [ofDisplacement, h, h.not_gt]
  · by_cases hy : 0 < v.2 <;> simp [ofDisplacement, h, hy]
  · simp [ofDisplacement, h, h.not_gt]

/-- The lexicographic code for clockwise order, starting just to the right of the upward ray. -/
@[expose] def clockwiseCode : StraightRay → Fin 4 ×ₗ ℚ
  | .right slope => toLex (0, -slope)
  | .down => toLex (1, 0)
  | .left slope => toLex (2, -slope)
  | .up => toLex (3, 0)

/-- The order code distinguishes all signed rational ray directions. -/
theorem clockwiseCode_injective : Function.Injective clockwiseCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [clockwiseCode]

private noncomputable def halfStep : StraightRay → ℝ × ℝ
  | .right slope => (1 / 2, (slope : ℝ) / 2)
  | .left slope => (-(1 / 2), -(slope : ℝ) / 2)
  | .up => (0, 1 / 2)
  | .down => (0, -(1 / 2))

private def axisLength (v : Point) : ℤ := if v.1 = 0 then |v.2| else |v.1|

private theorem halfStep_eq {v : Point} (hv : v ≠ 0) :
    (ofDisplacement v).halfStep = (1 / (2 * (axisLength v : ℝ))) • realPoint v := by
  obtain ⟨x, y⟩ := v
  have horizontal {x : ℤ} (hx : x ≠ 0) : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  have vertical (hx : x = 0) : y ≠ 0 := fun hy => hv (Prod.ext hx hy)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hn := horizontal hx.ne
    simp only [ofDisplacement, hx, not_lt_of_ge hx.le, ite_true, ite_false, axisLength, hx.ne,
      abs_of_neg hx, halfStep, realPoint, Rat.cast_div, Rat.cast_intCast, Int.cast_neg]
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hn]
  · have hy := vertical rfl
    rcases hy.lt_or_gt with hy | hy
    · have hn := horizontal hy.ne
      simp only [ofDisplacement, lt_irrefl, ite_false, hy.not_gt, halfStep, axisLength, ite_true,
        abs_of_neg hy, realPoint, Int.cast_zero, Int.cast_neg, Prod.smul_mk, smul_eq_mul, mul_zero]
      congr 1
      field_simp [hn]
    · have hn := horizontal hy.ne'
      simp only [ofDisplacement, lt_irrefl, ite_false, hy, halfStep, axisLength, ite_true,
        abs_of_pos hy, realPoint, Int.cast_zero, Prod.smul_mk, smul_eq_mul, mul_zero]
      congr 1
      field_simp [hn]
  · have hn := horizontal hx.ne'
    simp only [ofDisplacement, hx, ite_true, axisLength, hx.ne', ite_false, abs_of_pos hx,
      halfStep, realPoint, Rat.cast_div, Rat.cast_intCast]
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hn]

private theorem halfStep_mem_openSegment {a b : Point} (hab : a ≠ b) :
    (ofDisplacement (b - a)).halfStep + realPoint a ∈
      openSegment ℝ (realPoint a) (realPoint b) := by
  let v := b - a
  have hv : v ≠ 0 := fun h => hab (sub_eq_zero.mp h).symm
  have hlen : 1 ≤ axisLength v := by
    unfold axisLength
    split
    · next hx =>
      have hy : v.2 ≠ 0 := fun hy => hv (Prod.ext hx hy)
      exact Int.one_le_abs hy
    · exact Int.one_le_abs ‹v.1 ≠ 0›
  have hlen' : (1 : ℝ) ≤ (axisLength v : ℝ) := by exact_mod_cast hlen
  have hxy : realPoint v = realPoint b - realPoint a := by
    ext <;> simp [v, realPoint, Int.cast_sub]
  rw [halfStep_eq hv, hxy, ← AffineMap.lineMap_apply_module']
  have hden : (0 : ℝ) < 2 * (axisLength v : ℝ) := by linarith only [hlen']
  exact lineMap_mem_openSegment (𝕜 := ℝ) _ _
    ⟨div_pos zero_lt_one hden, (div_lt_one hden).mpr (by linarith only [hlen'])⟩

/-- Two nondegenerate grid segments starting at the same point and meeting only at endpoints
have different outgoing directions. -/
theorem ne_of_endpointContacts {a b c : Point} (hab : a ≠ b) (hac : a ≠ c)
    (h : EndpointContacts a b a c) : ofDisplacement (b - a) ≠ ofDisplacement (c - a) := by
  intro he
  have hb := halfStep_mem_openSegment hab
  have hc := halfStep_mem_openSegment hac
  rw [← he] at hc
  have hend := (h _ (openSegment_subset_segment ℝ _ _ hb) (openSegment_subset_segment ℝ _ _ hc)).1
  have hne := realPoint_injective.ne hab
  rcases hend with hp | hp
  · exact hne (left_mem_openSegment_iff.mp (hp ▸ hb))
  · exact hne (right_mem_openSegment_iff.mp (hp ▸ hb))

end StraightRay
end Cslib.Orthogonal
