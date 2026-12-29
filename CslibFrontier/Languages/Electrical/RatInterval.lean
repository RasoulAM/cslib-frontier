/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import CslibFrontier.Tactic.LinarithCast

/-!
# Intervals with rational ends

The interval type of the electrical checkers: ranges of input signals and enclosures of
computed quantities. The ends are not required to be ordered; a
check that needs a nonempty interval tests it.

## Main definitions

* `Cslib.Electrical.RatInterval`, `RatInterval.toSet`: the interval, and its set of real numbers.
* `RatInterval.mid`, `RatInterval.rad`: its middle and half its width.
* `RatInterval.hull`: the least interval that contains the numbers of a nonempty list; `[0, 0]` for
  the empty list.
* `RatInterval.mulMax`: the greatest of the four products of the ends of two intervals, an upper
  bound for the products of their members.

## Main results

* `RatInterval.abs_sub_mid_le`, `RatInterval.mem_hull`, `RatInterval.mul_le_mulMax`: a number of an
  interval is within half its width of the middle, the hull contains the numbers of the list, and a
  product is at most `mulMax`.

The proofs do not follow a source.
-/

public section

open Set

namespace Cslib.Electrical

/-- A closed interval `[lo, hi]` with rational ends. -/
structure RatInterval where
  /-- The lower end. -/
  lo : ℚ
  /-- The upper end. -/
  hi : ℚ
  deriving @[expose] DecidableEq, Repr

instance : Inhabited RatInterval := ⟨⟨0, 0⟩⟩

namespace RatInterval

/-- The range as a set of real numbers. -/
@[expose] def toSet (r : RatInterval) : Set ℝ := Icc (r.lo : ℝ) r.hi

/-- The middle of the range. -/
@[expose] def mid (r : RatInterval) : ℚ := (r.lo + r.hi) / 2

/-- Half the width of the range. -/
@[expose] def rad (r : RatInterval) : ℚ := (r.hi - r.lo) / 2

/-- A value in the range is within half the width of the middle. -/
theorem abs_sub_mid_le {r : RatInterval} {x : ℝ} (h : x ∈ r.toSet) : |x - r.mid| ≤ r.rad := by
  rw [toSet, mem_Icc] at h
  rw [abs_le, mid, rad]
  constructor <;> cast_linarith only [h.1, h.2]

/-- The greatest of the four products of the ends of `v` and `i`: an upper bound for the products of
a member of `v` and a member of `i` (`mul_le_mulMax`). If both intervals are nonempty it is the
greatest such product. If one is reversed it has no members, and the value is only the greatest
product of the ends. -/
@[expose] def mulMax (v i : RatInterval) : ℚ :=
  max (max (v.lo * i.lo) (v.lo * i.hi)) (max (v.hi * i.lo) (v.hi * i.hi))

/-- A product of a number in `v` and a number in `i` is at most `mulMax v i`. -/
theorem mul_le_mulMax {v i : RatInterval} {x y : ℝ} (hx : x ∈ v.toSet) (hy : y ∈ i.toSet) :
    x * y ≤ (mulMax v i : ℝ) := by
  simp only [toSet, mem_Icc] at hx hy
  simp only [mulMax, Rat.cast_max, Rat.cast_mul]
  rcases le_total 0 y with h | h
  · refine (mul_le_mul_of_nonneg_right hx.2 h).trans (le_max_of_le_right ?_)
    rcases le_total 0 (v.hi : ℝ) with hb | hb
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hy.2 hb)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hy.1 hb)
  · refine (mul_le_mul_of_nonpos_right hx.1 h).trans (le_max_of_le_left ?_)
    rcases le_total 0 (v.lo : ℝ) with ha | ha
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hy.2 ha)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hy.1 ha)

/-- The least interval that contains the numbers of a nonempty list; `[0, 0]` for the empty list. -/
@[expose] def hull (l : List ℚ) : RatInterval :=
  l.foldl (fun r y => ⟨min r.lo y, max r.hi y⟩) ⟨l.headD 0, l.headD 0⟩

private theorem foldl_hull (l : List ℚ) (r : RatInterval) :
    (l.foldl (fun r y => (⟨min r.lo y, max r.hi y⟩ : RatInterval)) r).lo ≤ r.lo ∧
      r.hi ≤ (l.foldl (fun r y => (⟨min r.lo y, max r.hi y⟩ : RatInterval)) r).hi ∧
      ∀ y ∈ l, (l.foldl (fun r y => (⟨min r.lo y, max r.hi y⟩ : RatInterval)) r).lo ≤ y ∧
        y ≤ (l.foldl (fun r y => (⟨min r.lo y, max r.hi y⟩ : RatInterval)) r).hi := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih ⟨min r.lo x, max r.hi x⟩
    refine ⟨h₁.trans (min_le_left _ _), (le_max_left _ _).trans h₂, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨h₁.trans (min_le_right _ _), (le_max_right _ _).trans h₂⟩
    · exact h₃ y hy

/-- The hull of a list contains its numbers. -/
theorem mem_hull {l : List ℚ} {y : ℚ} (h : y ∈ l) : (hull l).lo ≤ y ∧ y ≤ (hull l).hi :=
  (foldl_hull l _).2.2 y h

end RatInterval

end Cslib.Electrical
