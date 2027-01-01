/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.Separation
public import CslibFrontier.Foundations.Geometry.Orthogonal.Trim
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Tactic.Linarith

/-!
# Clearance between disjoint orthogonal routes

Disjoint grid segments are at least one unit apart in the maximum-coordinate metric. Each
axis-aligned segment is its bounding rectangle. If two such rectangles are less than one unit
apart in each coordinate, their integer bounds force them to overlap at a lattice point.
Dilation by a factor of `k` therefore gives at least `k` units of clearance. The same bound
holds for finite disjoint orthogonal routes, including singleton routes.
-/

public section

namespace Cslib.Orthogonal

private theorem intIntervals_overlap_of_close {a b c d : ℤ} {x y : ℝ}
    (hx : x ∈ Set.uIcc (a : ℝ) b) (hy : y ∈ Set.uIcc (c : ℝ) d)
    (hxy : |x - y| < 1) :
    max (min a b) (min c d) ≤ min (max a b) (max c d) := by
  rw [Set.uIcc, ← Int.cast_min, ← Int.cast_max, Set.mem_Icc] at hx hy
  have bounds := abs_lt.mp hxy
  have hcross {u v : ℤ} {p q : ℝ} (hp : p ≤ (u : ℝ)) (hq : (v : ℝ) ≤ q)
      (hqp : q - p < 1) : v ≤ u := by
    by_contra! h
    have hg : (u : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast (show u + 1 ≤ v by omega)
    linarith
  exact max_le (le_min (min_le_max ..) (hcross hy.2 hx.1 bounds.2))
    (le_min (hcross hx.2 hy.1 (by linarith)) (min_le_max ..))

private theorem dist_segment_ge_one {a b c d : Point}
    (hab : a.1 = b.1 ∨ a.2 = b.2) (hcd : c.1 = d.1 ∨ c.2 = d.2)
    (hdisj : Disjoint (segment a b) (segment c d))
    {p q : ℝ × ℝ} (hp : p ∈ segment a b) (hq : q ∈ segment c d) :
    1 ≤ dist p q := by
  by_contra! h
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
  obtain ⟨hpx, hpy⟩ := mem_segment_bounds hp
  obtain ⟨hqx, hqy⟩ := mem_segment_bounds hq
  have hx := intIntervals_overlap_of_close hpx hqx h.1
  have hy := intIntervals_overlap_of_close hpy hqy h.2
  let z : Point := (max (min a.1 b.1) (min c.1 d.1), max (min a.2 b.2) (min c.2 d.2))
  exact Set.disjoint_left.mp hdisj
    ((realPoint_mem_segment_iff (p := z) hab).2
      ⟨le_max_left .., hx.trans (min_le_left ..), le_max_left .., hy.trans (min_le_left ..)⟩)
    ((realPoint_mem_segment_iff (p := z) hcd).2
      ⟨le_max_right .., hx.trans (min_le_right ..), le_max_right .., hy.trans (min_le_right ..)⟩)

/-- Dilation by `k` separates disjoint axis-aligned segments by at least `k` in the
maximum-coordinate metric. Degenerate segments are allowed. -/
theorem dist_dilated_segments_ge {a b c d : Point}
    (hab : a.1 = b.1 ∨ a.2 = b.2) (hcd : c.1 = d.1 ∨ c.2 = d.2)
    (hdisj : Disjoint (segment a b) (segment c d))
    {k : ℕ} {p q : ℝ × ℝ} (hp : p ∈ segment (k • a) (k • b))
    (hq : q ∈ segment (k • c) (k • d)) : (k : ℝ) ≤ dist p q := by
  rw [segment_nsmul] at hp hq
  obtain ⟨p, hp, rfl⟩ := hp
  obtain ⟨q, hq, rfl⟩ := hq
  rw [dist_smul₀, Real.norm_of_nonneg (Nat.cast_nonneg k)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (dist_segment_ge_one hab hcd hdisj hp hq) (Nat.cast_nonneg k)

/-- Distinct lattice points have distance at least `k` after dilation by `k`. -/
theorem dist_dilated_points_ge {a b : Point} (hne : a ≠ b) (k : ℕ) :
    (k : ℝ) ≤ dist (realPoint (k • a)) (realPoint (k • b)) := by
  have hdisj : Disjoint (segment a a) (segment b b) := by
    simp only [segment, segment_same, Set.disjoint_singleton]
    exact realPoint_injective.ne hne
  exact dist_dilated_segments_ge (Or.inl rfl) (Or.inl rfl) hdisj
    (left_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)

private theorem axis_of_mem_segmentPieces {r : Route} (hr : IsOrthogonal r)
    {e : Point × Point} (he : e ∈ segmentPieces r) : e.1.1 = e.2.1 ∨ e.1.2 = e.2.2 := by
  match r with
  | [] => simp [segmentPieces] at he
  | [a] =>
    obtain rfl : e = (a, a) := List.mem_singleton.mp he
    exact Or.inl rfl
  | _ :: _ :: _ => exact (hr e he).1

/-- Dilation by `k` gives at least `k` units of clearance between the supports of disjoint
orthogonal routes. The points on the dilated supports may have arbitrary real coordinates. -/
theorem dist_dilated_routes_ge {r s : Route} (hr : IsOrthogonal r) (hs : IsOrthogonal s)
    (hdisj : Disjoint (support r) (support s))
    {k : ℕ} {p q : ℝ × ℝ} (hp : p ∈ support (dilateRoute k r))
    (hq : q ∈ support (dilateRoute k s)) : (k : ℝ) ≤ dist p q := by
  rw [support_dilateRoute] at hp hq
  obtain ⟨p, hp, rfl⟩ := hp
  obtain ⟨q, hq, rfl⟩ := hq
  obtain ⟨e, he, hpe⟩ := mem_support_iff_segmentPieces.mp hp
  obtain ⟨f, hf, hqf⟩ := mem_support_iff_segmentPieces.mp hq
  have hseg : Disjoint (segment e.1 e.2) (segment f.1 f.2) :=
    hdisj.mono (fun _ hz => mem_support_iff_segmentPieces.mpr ⟨e, he, hz⟩)
      (fun _ hz => mem_support_iff_segmentPieces.mpr ⟨f, hf, hz⟩)
  apply dist_dilated_segments_ge (axis_of_mem_segmentPieces hr he)
    (axis_of_mem_segmentPieces hs hf) hseg <;>
    rw [segment_nsmul]
  · exact Set.mem_image_of_mem _ hpe
  · exact Set.mem_image_of_mem _ hqf

/-- Within distance strictly less than the dilation factor from a dilated lattice point,
only segments that originally contained that lattice point can occur. -/
theorem mem_segment_of_dist_dilated_lt {a b c : Point}
    (hab : a.1 = b.1 ∨ a.2 = b.2) {k : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ segment (k • a) (k • b)) (hnear : dist p (realPoint (k • c)) < k) :
    realPoint c ∈ segment a b := by
  by_contra hc
  have hdisj : Disjoint (segment a b) (segment c c) := by
    rw [show segment c c = {realPoint c} by simp [segment]]
    exact Set.disjoint_singleton_right.mpr hc
  exact hnear.not_ge (dist_dilated_segments_ge hab (Or.inl rfl) hdisj hp
    (left_mem_segment ℝ _ _))

/-- In the open box of radius `k` about a dilated lattice point, the support consists
exactly of the dilated segments containing the original point. This isolates the pieces
incident to a bend, endpoint, or crossing from the rest of the route. -/
theorem mem_support_dilateRoute_iff_of_dist_lt {r : Route} (hr : IsOrthogonal r)
    {k : ℕ} {c : Point} {p : ℝ × ℝ} (hnear : dist p (realPoint (k • c)) < k) :
    p ∈ support (dilateRoute k r) ↔
      ∃ e ∈ segmentPieces r, realPoint c ∈ segment e.1 e.2 ∧
        p ∈ segment (k • e.1) (k • e.2) := by
  rw [support_dilateRoute]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨e, he, hqe⟩ := mem_support_iff_segmentPieces.mp hq
    have hp : (k : ℝ) • q ∈ segment (k • e.1) (k • e.2) :=
      segment_nsmul k _ _ ▸ Set.mem_image_of_mem _ hqe
    exact ⟨e, he, mem_segment_of_dist_dilated_lt (axis_of_mem_segmentPieces hr he) hp hnear, hp⟩
  · rintro ⟨e, he, _, hp⟩
    rw [segment_nsmul] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact Set.mem_image_of_mem _ (mem_support_iff_segmentPieces.mpr ⟨e, he, hq⟩)

private example :
    (2 : ℝ) ≤ dist (realPoint (2 • (0, 0))) (realPoint (2 • (0, 1))) := by
  have hdisj : Disjoint (segment (0, 0) (2, 0)) (segment (0, 1) (2, 1)) := by
    refine Set.disjoint_left.mpr fun _ hp hq => ?_
    obtain ⟨_, hm, _⟩ := segmentContactCheck_sound (allowed := []) (by decide) hp hq
    exact List.not_mem_nil hm
  refine dist_dilated_segments_ge (a := (0, 0)) (b := (2, 0)) (c := (0, 1)) (d := (2, 1))
    (Or.inr rfl) (Or.inr rfl) hdisj (left_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)

end Cslib.Orthogonal
