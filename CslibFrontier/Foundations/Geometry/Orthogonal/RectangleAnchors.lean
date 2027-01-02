/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.StraightRay
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases

/-!
# Clockwise boundary anchors for orthogonal vertex fans

The rectangle is `[-5, 5] × [-10, 10]`. It has four possible anchors on each vertical side
and one each on the top and bottom. Side indices start at the right side and advance clockwise.

The anchor coordinates come from `OrthogonalVertexAnchorData` in the lean-trominoes companion
at revision `96661a4d0aec857da619478f5f6ac0e3b4011f9c`.
-/

public section

namespace Cslib.Orthogonal

/-- The occupied anchors of a vertex rectangle, specified by their counts on each side. -/
structure RectangleAnchors where
  /-- Number of right-side anchors. -/
  rightCount : Fin 5
  /-- Whether the bottom anchor is occupied. -/
  bottom : Bool
  /-- Number of left-side anchors. -/
  leftCount : Fin 5
  /-- Whether the top anchor is occupied. -/
  top : Bool

namespace RectangleAnchors

/-- Anchor coordinates clockwise, starting with the topmost occupied anchor on the right. -/
@[expose] def points (A : RectangleAnchors) : List Point :=
  (List.range A.rightCount.val).map (fun i => (5, 7 - 2 * (i : ℤ))) ++
    (if A.bottom then [(0, -10)] else []) ++
    (List.range A.leftCount.val).map (fun i => (-5, -7 + 2 * (i : ℤ))) ++
    (if A.top then [(0, 10)] else [])

/-- The side of each anchor, clockwise from right to bottom, left, and top. -/
@[expose] def sides (A : RectangleAnchors) : List (Fin 4) :=
  List.replicate A.rightCount.val 0 ++ (if A.bottom then [1] else []) ++
    List.replicate A.leftCount.val 2 ++ (if A.top then [3] else [])

/-- Count the supplied sides, filling up to four anchors on each vertical side. -/
@[expose] def ofSides (s : List (Fin 4)) : RectangleAnchors where
  rightCount := ⟨min (s.count 0) 4, (min_le_right ..).trans_lt (by decide)⟩
  bottom := decide (1 ∈ s)
  leftCount := ⟨min (s.count 2) 4, (min_le_right ..).trans_lt (by decide)⟩
  top := decide (3 ∈ s)

/-- The side index of an anchor coordinate in the vertex rectangle. -/
@[expose] def sideOfPoint (p : Point) : Fin 4 :=
  if p.1 = 5 then 0 else if p.2 = -10 then 1 else if p.1 = -5 then 2 else 3

/-- The side list identifies the actual sides of the anchor coordinates in order. -/
theorem points_sides (A : RectangleAnchors) : A.points.map sideOfPoint = A.sides := by
  obtain ⟨right, bottom, left, top⟩ := A
  fin_cases right <;> cases bottom <;> fin_cases left <;> cases top <;> decide +kernel

/-- Each occupied anchor is a distinct grid point. -/
theorem points_nodup (A : RectangleAnchors) : A.points.Nodup := by
  obtain ⟨right, bottom, left, top⟩ := A
  fin_cases right <;> cases bottom <;> fin_cases left <;> cases top <;> decide +kernel

/-- Rectangle anchors occupy their vertical side or the midpoint of a horizontal side. -/
theorem points_side_coordinates (A : RectangleAnchors) :
    ∀ p ∈ A.points,
      (p.1 = if sideOfPoint p = 0 then 5 else if sideOfPoint p = 2 then -5 else 0) ∧
      (sideOfPoint p = 1 → p.2 = -10) ∧ (sideOfPoint p = 3 → p.2 = 10) := by
  obtain ⟨right, bottom, left, top⟩ := A
  fin_cases right <;> cases bottom <;> fin_cases left <;> cases top <;> decide +kernel

/-- Distinct occupied heights on either vertical side differ by at least two units.
Clockwise order runs down the right side and up the left side. -/
theorem points_height_order (A : RectangleAnchors) : A.points.Pairwise fun p q =>
    (p.1 = 5 ∧ q.1 = 5 → q.2 + 2 ≤ p.2) ∧ (p.1 = -5 ∧ q.1 = -5 → p.2 + 2 ≤ q.2) := by
  obtain ⟨right, bottom, left, top⟩ := A
  fin_cases right <;> cases bottom <;> fin_cases left <;> cases top <;> decide +kernel

/-- Every anchor is in the rectangle and on at least one of its four boundary lines. -/
theorem points_on_boundary (A : RectangleAnchors) :
    ∀ p ∈ A.points, (-5 ≤ p.1 ∧ p.1 ≤ 5 ∧ -10 ≤ p.2 ∧ p.2 ≤ 10) ∧
      (p.1 = -5 ∨ p.1 = 5 ∨ p.2 = -10 ∨ p.2 = 10) := by
  obtain ⟨right, bottom, left, top⟩ := A
  fin_cases right <;> cases bottom <;> fin_cases left <;> cases top <;> decide +kernel

private theorem sides_ordered (A : RectangleAnchors) : A.sides.Pairwise (· ≤ ·) := by
  obtain ⟨right, bottom, left, top⟩ := A
  fin_cases right <;> cases bottom <;> fin_cases left <;> cases top <;> decide +kernel

/-- At degree at most four, sorted sides with unique top and bottom entries are realized
in their input order by the anchor profile. -/
theorem ofSides_sides {s : List (Fin 4)} (hlen : s.length ≤ 4) (hord : s.Pairwise (· ≤ ·))
    (hbottom : s.count 1 ≤ 1) (htop : s.count 3 ≤ 1) : (ofSides s).sides = s := by
  have hright : min (s.count 0) 4 = s.count 0 := min_eq_left (List.count_le_length.trans hlen)
  have hleft : min (s.count 2) 4 = s.count 2 := min_eq_left (List.count_le_length.trans hlen)
  have hvertical (i : Fin 4) (hi : s.count i ≤ 1) : (if i ∈ s then 1 else 0) = s.count i := by
    split
    · next h =>
      have := List.count_pos_iff.mpr h
      omega
    · next h => exact (List.count_eq_zero.mpr h).symm
  have hcount (p : Prop) [Decidable p] (i j : Fin 4) :
      (if p then [j] else []).count i = if i = j then (if p then 1 else 0) else 0 := by
    by_cases hp : p <;> by_cases h : i = j <;> simp [hp, h, eq_comm]
  have hperm : (ofSides s).sides.Perm s := by
    apply List.perm_iff_count.mpr
    intro i
    fin_cases i <;>
      simp [sides, ofSides, List.count_append, List.count_replicate, hcount, hright, hleft,
        hvertical 1 hbottom, hvertical 3 htop]
  exact List.Perm.eq_of_pairwise' (sides_ordered _) hord hperm

end RectangleAnchors

/-- The side of the anchor rectangle assigned to a ray, in clockwise side order. -/
@[expose] def StraightRay.boundarySide (ray : StraightRay) : Fin 4 := (ofLex ray.clockwiseCode).1

namespace RectangleAnchors

/-- The anchor profile obtained by grouping the outgoing directions by their rectangle sides. -/
@[expose] def ofRays (rays : List StraightRay) : RectangleAnchors :=
  ofSides (rays.map StraightRay.boundarySide)

private theorem count_boundarySide (rays : List StraightRay) (i : Fin 4) (ray : StraightRay)
    (hi : ∀ r : StraightRay, r.boundarySide = i ↔ r = ray) :
    (rays.map StraightRay.boundarySide).count i = rays.count ray := by
  simp only [List.count_eq_countP, List.countP_map]
  exact List.countP_congr (fun r _ => by simpa only [Function.comp_apply, beq_iff_eq] using hi r)

/-- At a vertex of degree at most four, a strictly clockwise list has one anchor on the
requested side for each outgoing ray, in the same order. -/
theorem ofRays_sides {rays : List StraightRay} (hlen : rays.length ≤ 4)
    (hord : rays.Pairwise fun a b => a.clockwiseCode < b.clockwiseCode) :
    (ofRays rays).sides = rays.map StraightRay.boundarySide := by
  have hn : rays.Nodup := hord.imp fun h he => h.ne (congrArg StraightRay.clockwiseCode he)
  have hsorted : (rays.map StraightRay.boundarySide).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (hord.imp fun h => Prod.Lex.monotone_fst _ _ h.le)
  apply ofSides_sides (by simpa only [List.length_map] using hlen) hsorted
  · rw [count_boundarySide rays 1 .down (fun r => by cases r <;> simp [StraightRay.boundarySide,
      StraightRay.clockwiseCode])]
    exact List.nodup_iff_count_le_one.mp hn .down
  · rw [count_boundarySide rays 3 .up (fun r => by cases r <;> simp [StraightRay.boundarySide,
      StraightRay.clockwiseCode])]
    exact List.nodup_iff_count_le_one.mp hn .up

end RectangleAnchors
end Cslib.Orthogonal
