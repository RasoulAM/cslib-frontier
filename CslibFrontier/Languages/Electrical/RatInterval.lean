/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import CslibFrontier.Tactic.LinarithCast

/-!
# Intervals with rational ends

The interval type of the electrical checkers: ranges of input signals, of temperatures and of
coefficients, and enclosures of computed quantities. The ends are not required to be ordered; a
check that needs a nonempty interval tests it.

## Main definitions

* `Cslib.Electrical.RatInterval`, `RatInterval.toSet`: the interval, and its set of real numbers.
* `RatInterval.mid`, `RatInterval.rad`: its middle and half its width.
* `RatInterval.hull`: the least interval that contains the numbers of a nonempty list; `[0, 0]` for
  the empty list.
* `RatInterval.mulMax`: the greatest of the four products of the ends of two intervals, an upper
  bound for the products of their members.
* `RatInterval.mul`: the least and the greatest of these four products, an interval that contains
  the products of the members.
* `RatInterval.between`, `RatInterval.cutsCover`: the intervals between consecutive cuts, and the
  check that increasing cuts cover an interval.

## Main results

* `RatInterval.mul_mem_mul`: products of numbers of any sign.
* `RatInterval.exists_mem_between`: the intervals between cuts cover what lies between the first
  and the last cut.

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

/-- The range of the products of a number of the range `v` and a number of the range `i`: the least
and the greatest of the four products of their ends, which may have any sign. If `v` and `i` are
nonempty, both ends are such products, so no smaller range contains them all; if one is reversed,
there are no products and the result means nothing. -/
@[expose] def mul (v i : RatInterval) : RatInterval where
  lo := min (min (v.lo * i.lo) (v.lo * i.hi)) (min (v.hi * i.lo) (v.hi * i.hi))
  hi := mulMax v i

/-- A product of a number in `v` and a number in `i` is in `mul v i`. -/
theorem mul_mem_mul {v i : RatInterval} {x y : ℝ} (hx : x ∈ v.toSet) (hy : y ∈ i.toSet) :
    x * y ∈ (mul v i).toSet := by
  refine ⟨?_, mul_le_mulMax hx hy⟩
  have h := mul_le_mulMax (v := ⟨-v.hi, -v.lo⟩) (x := -x)
    (by simpa [toSet, and_comm] using hx) hy
  simp only [mulMax, neg_mul, max_neg_neg, Rat.cast_neg, neg_le_neg_iff] at h
  rw [min_comm] at h
  exact h

/-- The ranges between consecutive numbers of a list of cuts. -/
@[expose] def between (cuts : List ℚ) : List RatInterval :=
  cuts.consecutivePairs.map fun p => ⟨p.1, p.2⟩

/-- **The ranges between the cuts cover what lies between the first and the last cut.** The cuts
need not be ordered. -/
theorem exists_mem_between {x : ℚ} : ∀ {cuts : List ℚ}, (∀ a ∈ cuts.head?, a ≤ x) →
    (∀ b ∈ cuts.getLast?, x ≤ b) → 2 ≤ cuts.length → ∃ I ∈ between cuts, I.lo ≤ x ∧ x ≤ I.hi
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: cuts, ha, hb, _ => by
    rcases le_or_gt x b with h | h
    · exact ⟨⟨a, b⟩, List.mem_map.2 ⟨(a, b), List.mem_cons_self, rfl⟩, ha a rfl, h⟩
    · have hl := List.getLast?_eq_some_getLast (List.cons_ne_nil b cuts)
      obtain ⟨e, he, h₁, h₂⟩ := List.exists_mem_consecutivePairs_boundary (· < x) rfl hl h
        (not_lt.2 (hb _ (by rw [List.getLast?_cons_cons, hl]; rfl)))
      exact ⟨⟨e.1, e.2⟩, List.mem_map.2 ⟨e, List.mem_cons_of_mem _ he, rfl⟩, h₁.le, not_lt.1 h₂⟩

/-- Whether increasing cuts cover `[lo, hi]`: there are at least two, none is below the one before
it, the first is at most `lo` and the last at least `hi`. Lists that are not increasing are
rejected, also when some of their ranges cover `[lo, hi]`, as for the cuts `2, 0, 2` of `[0, 2]`:
the range between descending cuts is empty, and the box computed for it would not be. -/
@[expose] def cutsCover (cuts : List ℚ) (lo hi : ℚ) : Bool :=
  decide (2 ≤ cuts.length) && (between cuts).all (fun I => decide (I.lo ≤ I.hi)) &&
    cuts.head?.all (fun a => decide (a ≤ lo)) && cuts.getLast?.all fun b => decide (hi ≤ b)

/-- A number of a covered range is between the first and the last cut. -/
theorem mem_of_cutsCover {cuts : List ℚ} {lo hi x : ℚ} (h : cutsCover cuts lo hi = true)
    (hlo : lo ≤ x) (hhi : x ≤ hi) :
    ((∀ a ∈ cuts.head?, a ≤ x) ∧ ∀ b ∈ cuts.getLast?, x ≤ b) ∧ 2 ≤ cuts.length := by
  simp only [cutsCover, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true] at h
  exact ⟨⟨fun a ha => (h.1.2 a ha).trans hlo, fun b hb => hhi.trans (h.2 b hb)⟩, h.1.1.1⟩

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
