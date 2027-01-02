/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal
public import Mathlib.Analysis.Normed.Module.Basic
import CslibFrontier.Foundations.Geometry.Orthogonal.Trim
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Clearance between grid segments of arbitrary slope

Disjoint integer segments have a bounded integer separating axis. The gap between their
projected intervals is at least one before dilation. This gives clearance between the full
real segments, including a segment consisting of one grid vertex.

Adapted from the clearance argument in lean-trominoes at revision
96661a4d0aec857da619478f5f6ac0e3b4011f9c, modules
LeanTrominoes.Common.Geometry.GridSegmentNonparallelSeparation and
LeanTrominoes.Common.Geometry.GridSegmentCollinearSeparation.
-/

public section

namespace Cslib.Orthogonal

private theorem fit_lineMap_coordinate {ax ay bx by' px py : ℝ} (hne : ax ≠ bx)
    (hx : px ∈ Set.uIcc ax bx)
    (hcol : (bx - ax) * (py - ay) - (by' - ay) * (px - ax) = 0) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, t * (bx - ax) + ax = px ∧ t * (by' - ay) + ay = py := by
  rw [← segment_eq_uIcc, segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, he⟩ := hx
  rw [AffineMap.lineMap_apply_ring'] at he
  have hmul : (bx - ax) * (t * (by' - ay) + ay - py) = 0 := by
    linear_combination (by' - ay) * he - hcol
  have hy := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne.symm)
  exact ⟨t, ht, he, sub_eq_zero.mp hy⟩

private def projection (n p : Point) : ℤ := n.1 * p.1 + n.2 * p.2

private def normal (a b : Point) : Point := (a.2 - b.2, b.1 - a.1)

private def side (a b p : Point) : ℤ := projection (normal a b) p - projection (normal a b) a

private def directionDet (a b c d : Point) : ℤ :=
  (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)

private def separates (n a b c d : Point) : Prop :=
  max (projection n a) (projection n b) < min (projection n c) (projection n d)

private def HasBoundedSeparator (B : ℤ) (a b c d : Point) : Prop :=
  ∃ n : Point, |n.1| ≤ B ∧ |n.2| ≤ B ∧ separates n a b c d

private theorem projection_neg (n p : Point) : projection (-n) p = -projection n p := by
  simp only [projection, Prod.fst_neg, Prod.snd_neg]
  ring

private theorem HasBoundedSeparator.symm {B : ℤ} {a b c d : Point}
    (h : HasBoundedSeparator B a b c d) : HasBoundedSeparator B c d a b := by
  obtain ⟨n, hx, hy, hsep⟩ := h
  refine ⟨-n, by simpa only [Prod.fst_neg, abs_neg] using hx,
    by simpa only [Prod.snd_neg, abs_neg] using hy, ?_⟩
  simp only [separates, projection_neg] at hsep ⊢
  omega

private theorem directionDet_swap (a b c d : Point) :
    directionDet c d a b = -directionDet a b c d := by
  unfold directionDet
  ring

private theorem side_progress (a b c d : Point) :
    side a b d - side a b c = directionDet a b c d := by
  simp only [side, projection, normal, directionDet]
  ring

private theorem normal_projection_end (a b : Point) :
    projection (normal a b) b = projection (normal a b) a := by
  simp only [projection, normal]
  ring

private theorem normal_bounds {B : ℤ} {a b : Point}
    (hx : |b.1 - a.1| ≤ B) (hy : |b.2 - a.2| ≤ B) :
    |(normal a b).1| ≤ B ∧ |(normal a b).2| ≤ B :=
  ⟨by simpa only [normal, abs_sub_comm a.2 b.2] using hy, hx⟩

private theorem boundedSeparator_of_side_pos {B : ℤ} {a b c d : Point}
    (hx : |b.1 - a.1| ≤ B) (hy : |b.2 - a.2| ≤ B)
    (hc : 0 < side a b c) (hd : 0 < side a b d) : HasBoundedSeparator B a b c d := by
  have h := normal_bounds hx hy
  refine ⟨normal a b, h.1, h.2, ?_⟩
  simp only [separates, side, normal_projection_end] at hc hd ⊢
  omega

private theorem boundedSeparator_of_side_neg {B : ℤ} {a b c d : Point}
    (hx : |b.1 - a.1| ≤ B) (hy : |b.2 - a.2| ≤ B)
    (hc : side a b c < 0) (hd : side a b d < 0) : HasBoundedSeparator B a b c d := by
  have h := normal_bounds hx hy
  refine ⟨-normal a b, by simpa only [Prod.fst_neg, abs_neg] using h.1,
    by simpa only [Prod.snd_neg, abs_neg] using h.2, ?_⟩
  simp only [separates, projection_neg, side, normal_projection_end] at hc hd ⊢
  omega

private theorem intersects_of_straddles {a b c d : Point}
    (hdet : 0 < directionDet a b c d)
    (hc : side a b c ≤ 0) (hd : 0 ≤ side a b d)
    (ha : 0 ≤ side c d a) (hb : side c d b ≤ 0) :
    ∃ p ∈ segment a b, p ∈ segment c d := by
  have hreal : (0 : ℝ) < directionDet a b c d := by exact_mod_cast hdet
  have hab := side_progress a b c d
  have hcd := side_progress c d a b
  rw [directionDet_swap a b c d] at hcd
  let t : ℝ := (side c d a : ℝ) / (directionDet a b c d : ℝ)
  let u : ℝ := -(side a b c : ℝ) / (directionDet a b c d : ℝ)
  have ht : t ∈ Set.Icc 0 1 := by
    exact ⟨div_nonneg (by exact_mod_cast ha) hreal.le, (div_le_one hreal).mpr
      (by exact_mod_cast (show side c d a ≤ directionDet a b c d by omega))⟩
  have hu : u ∈ Set.Icc 0 1 := by
    exact ⟨div_nonneg (by exact_mod_cast (show 0 ≤ -side a b c by omega)) hreal.le,
      (div_le_one hreal).mpr
        (by exact_mod_cast (show -side a b c ≤ directionDet a b c d by omega))⟩
  have he : AffineMap.lineMap (realPoint a) (realPoint b) t =
      AffineMap.lineMap (realPoint c) (realPoint d) u := by
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
    apply Prod.ext
    · change t * ((b.1 : ℝ) - a.1) + a.1 = u * ((d.1 : ℝ) - c.1) + c.1
      dsimp only [t, u]
      field_simp [ne_of_gt hreal]
      simp only [side, normal, projection, directionDet, Int.cast_add, Int.cast_sub, Int.cast_mul]
      ring
    · change t * ((b.2 : ℝ) - a.2) + a.2 = u * ((d.2 : ℝ) - c.2) + c.2
      dsimp only [t, u]
      field_simp [ne_of_gt hreal]
      simp only [side, normal, projection, directionDet, Int.cast_add, Int.cast_sub, Int.cast_mul]
      ring
  exact ⟨_, lineMap_mem_segment ℝ _ _ ht, by rw [he]; exact lineMap_mem_segment ℝ _ _ hu⟩

private theorem boundedSeparator_of_det_pos {B : ℤ} {a b c d : Point}
    (hax : |b.1 - a.1| ≤ B) (hay : |b.2 - a.2| ≤ B)
    (hcx : |d.1 - c.1| ≤ B) (hcy : |d.2 - c.2| ≤ B)
    (hdet : 0 < directionDet a b c d) (hd : Disjoint (segment a b) (segment c d)) :
    HasBoundedSeparator B a b c d := by
  by_contra hn
  have hab := side_progress a b c d
  have hcd := side_progress c d a b
  rw [directionDet_swap a b c d] at hcd
  have hc₁ : side a b c ≤ 0 := by
    by_contra! hc
    exact hn (boundedSeparator_of_side_pos hax hay hc (by omega))
  have hc₂ : 0 ≤ side a b d := by
    by_contra! hc
    exact hn (boundedSeparator_of_side_neg hax hay (by omega) hc)
  have ha₁ : 0 ≤ side c d a := by
    by_contra! ha
    exact hn (boundedSeparator_of_side_neg hcx hcy ha (by omega)).symm
  have ha₂ : side c d b ≤ 0 := by
    by_contra! ha
    exact hn (boundedSeparator_of_side_pos hcx hcy (by omega) ha).symm
  obtain ⟨_, hp, hq⟩ := intersects_of_straddles hdet hc₁ hc₂ ha₁ ha₂
  exact Set.disjoint_left.mp hd hp hq

private theorem side_eq_det (a b p : Point) :
    side a b p = (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1) := by
  simp only [side, projection, normal]
  ring

private theorem mem_segment_of_collinear_x {a b p : Point} (hne : a.1 ≠ b.1)
    (hcol : side a b p = 0) (hx : p.1 ∈ Set.uIcc a.1 b.1) : realPoint p ∈ segment a b := by
  rw [side_eq_det] at hcol
  have hcol' : ((b.1 : ℝ) - a.1) * ((p.2 : ℝ) - a.2) -
      ((b.2 : ℝ) - a.2) * ((p.1 : ℝ) - a.1) = 0 := by exact_mod_cast hcol
  have hcast : (a.1 : ℝ) ≠ b.1 := by exact_mod_cast hne
  have hx' : (p.1 : ℝ) ∈ Set.uIcc (a.1 : ℝ) b.1 := by
    rw [Set.uIcc, ← Int.cast_min, ← Int.cast_max, Set.mem_Icc]
    exact ⟨Int.cast_le.mpr hx.1, Int.cast_le.mpr hx.2⟩
  obtain ⟨t, ht, he₁, he₂⟩ := fit_lineMap_coordinate hcast hx' hcol'
  rw [segment, segment_eq_image_lineMap]
  exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module']; exact Prod.ext he₁ he₂⟩

private theorem interval_gap {a b c d : ℤ}
    (hb : b ∉ Set.uIcc c d)
    (hc : c ∉ Set.uIcc a b) (hd : d ∉ Set.uIcc a b) :
    max a b < min c d ∨ max c d < min a b := by
  simp only [Set.uIcc, Set.mem_Icc] at hb hc hd
  omega

private theorem boundedSeparator_of_gap {B : ℤ} {n a b c d : Point}
    (hx : |n.1| ≤ B) (hy : |n.2| ≤ B) (hgap : separates n a b c d ∨ separates n c d a b) :
    HasBoundedSeparator B a b c d :=
  hgap.elim (fun h => ⟨n, hx, hy, h⟩)
    (fun h => (show HasBoundedSeparator B c d a b from ⟨n, hx, hy, h⟩).symm)

private theorem boundedSeparator_of_x_gap {B : ℤ} (hB : 1 ≤ B) {a b c d : Point}
    (h : max a.1 b.1 < min c.1 d.1 ∨ max c.1 d.1 < min a.1 b.1) :
    HasBoundedSeparator B a b c d := by
  apply boundedSeparator_of_gap (n := (1, 0))
  · simpa only [abs_one] using hB
  · simpa only [abs_zero] using (show (0 : ℤ) ≤ B by omega)
  · simpa only [separates, projection, one_mul, zero_mul, add_zero] using h

private theorem boundedSeparator_of_y_gap {B : ℤ} (hB : 1 ≤ B) {a b c d : Point}
    (h : max a.2 b.2 < min c.2 d.2 ∨ max c.2 d.2 < min a.2 b.2) :
    HasBoundedSeparator B a b c d := by
  apply boundedSeparator_of_gap (n := (0, 1))
  · simpa only [abs_zero] using (show (0 : ℤ) ≤ B by omega)
  · simpa only [abs_one] using hB
  · simpa only [separates, projection, zero_mul, one_mul, zero_add] using h

private theorem boundedSeparator_of_parallel_x_ne {B : ℤ} (hB : 1 ≤ B) {a b c d : Point}
    (hx : |b.1 - a.1| ≤ B) (hy : |b.2 - a.2| ≤ B) (hne : a.1 ≠ b.1)
    (hdet : directionDet a b c d = 0) (hdisj : Disjoint (segment a b) (segment c d)) :
    HasBoundedSeparator B a b c d := by
  have hab := side_progress a b c d
  rw [hdet] at hab
  by_cases hpos : 0 < side a b c
  · exact boundedSeparator_of_side_pos hx hy hpos (by omega)
  by_cases hneg : side a b c < 0
  · exact boundedSeparator_of_side_neg hx hy hneg (by omega)
  have hc : side a b c = 0 := by omega
  have hd : side a b d = 0 := by omega
  have hc_out : c.1 ∉ Set.uIcc a.1 b.1 := fun h =>
    Set.disjoint_left.mp hdisj (mem_segment_of_collinear_x hne hc h) (left_mem_segment ℝ _ _)
  apply boundedSeparator_of_x_gap hB
  by_cases hne' : c.1 ≠ d.1
  · have ha : side c d a = 0 := by
      have h : (b.1 - a.1) * side c d a =
          -(d.1 - c.1) * side a b c + (c.1 - a.1) * directionDet a b c d := by
        simp only [side_eq_det, directionDet]
        ring
      rw [hc, hdet, mul_zero, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne.symm)
    have hcd := side_progress c d a b
    rw [directionDet_swap a b c d, hdet, neg_zero] at hcd
    have hb : side c d b = 0 := by omega
    exact interval_gap
      (fun h => Set.disjoint_left.mp hdisj (right_mem_segment ℝ _ _)
        (mem_segment_of_collinear_x hne' hb h))
      hc_out
      (fun h => Set.disjoint_left.mp hdisj (mem_segment_of_collinear_x hne hd h)
        (right_mem_segment ℝ _ _))
  · have hx' : c.1 = d.1 := not_not.mp hne'
    simp only [Set.uIcc, Set.mem_Icc] at hc_out
    simp only [← hx', min_self, max_self]
    omega

private theorem mem_vertical_of_coord {a b p : Point} (hab : a.1 = b.1)
    (hp : p.1 = a.1) (hy : p.2 ∈ Set.uIcc a.2 b.2) : realPoint p ∈ segment a b :=
  (realPoint_mem_segment_iff (Or.inl hab)).mpr
    ⟨by simp only [← hab, min_self, hp, le_refl],
      by simp only [← hab, max_self, hp, le_refl], hy.1, hy.2⟩

private theorem boundedSeparator_of_vertical {B : ℤ} (hB : 1 ≤ B) {a b c d : Point}
    (hab : a.1 = b.1) (hcd : c.1 = d.1) (hdisj : Disjoint (segment a b) (segment c d)) :
    HasBoundedSeparator B a b c d := by
  by_cases h : a.1 = c.1
  · apply boundedSeparator_of_y_gap hB
    exact interval_gap
      (fun hbox => Set.disjoint_left.mp hdisj (right_mem_segment ℝ _ _)
        (mem_vertical_of_coord hcd (hab.symm.trans h) hbox))
      (fun hbox => Set.disjoint_left.mp hdisj (mem_vertical_of_coord hab h.symm hbox)
        (left_mem_segment ℝ _ _))
      (fun hbox => Set.disjoint_left.mp hdisj (mem_vertical_of_coord hab (h.trans hcd).symm hbox)
        (right_mem_segment ℝ _ _))
  · apply boundedSeparator_of_x_gap hB
    simp only [← hab, ← hcd, min_self, max_self]
    omega

private theorem exists_boundedSeparator {B : ℤ} (hB : 1 ≤ B) {a b c d : Point}
    (hax : |b.1 - a.1| ≤ B) (hay : |b.2 - a.2| ≤ B)
    (hcx : |d.1 - c.1| ≤ B) (hcy : |d.2 - c.2| ≤ B)
    (hdisj : Disjoint (segment a b) (segment c d)) : HasBoundedSeparator B a b c d := by
  rcases lt_trichotomy (directionDet a b c d) 0 with h | h | h
  · have h' : 0 < directionDet c d a b := by rw [directionDet_swap]; omega
    exact (boundedSeparator_of_det_pos hcx hcy hax hay h' hdisj.symm).symm
  · by_cases heq : a.1 = b.1
    · by_cases heq' : c.1 = d.1
      · exact boundedSeparator_of_vertical hB heq heq' hdisj
      · have h' : directionDet c d a b = 0 := by rw [directionDet_swap, h, neg_zero]
        exact (boundedSeparator_of_parallel_x_ne hB hcx hcy heq' h' hdisj.symm).symm
    · exact boundedSeparator_of_parallel_x_ne hB hax hay heq h hdisj
  · exact boundedSeparator_of_det_pos hax hay hcx hcy h hdisj

private def realProjection (n : Point) (p : ℝ × ℝ) : ℝ := n.1 * p.1 + n.2 * p.2

private theorem projection_bounds (n : Point) {a b : Point} {p : ℝ × ℝ} (hp : p ∈ segment a b) :
    realProjection n p ∈ Set.uIcc (projection n a : ℝ) (projection n b : ℝ) := by
  rw [segment, segment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  have he : realProjection n (AffineMap.lineMap (realPoint a) (realPoint b) t) =
      AffineMap.lineMap (projection n a : ℝ) (projection n b : ℝ) t := by
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_ring', realProjection, projection,
      projection]
    change (n.1 : ℝ) * (t * ((b.1 : ℝ) - a.1) + a.1) +
      (n.2 : ℝ) * (t * ((b.2 : ℝ) - a.2) + a.2) =
        t * ((((n.1 * b.1 + n.2 * b.2 : ℤ) : ℝ)) -
          ((n.1 * a.1 + n.2 * a.2 : ℤ) : ℝ)) + ((n.1 * a.1 + n.2 * a.2 : ℤ) : ℝ)
    push_cast
    ring
  rw [he, ← segment_eq_uIcc]
  exact lineMap_mem_segment ℝ _ _ ht

private theorem projection_variation {B : ℤ} {n : Point} (hx : |n.1| ≤ B) (hy : |n.2| ≤ B)
    (p q : ℝ × ℝ) : |realProjection n q - realProjection n p| ≤ 2 * (B : ℝ) * dist p q := by
  have hx' : |(n.1 : ℝ)| ≤ B := by exact_mod_cast hx
  have hy' : |(n.2 : ℝ)| ≤ B := by exact_mod_cast hy
  have hcoords : |q.1 - p.1| ≤ dist p q ∧ |q.2 - p.2| ≤ dist p q := by
    rw [dist_comm, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  have he : realProjection n q - realProjection n p =
      (n.1 : ℝ) * (q.1 - p.1) + (n.2 : ℝ) * (q.2 - p.2) := by unfold realProjection; ring
  rw [he, two_mul, add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hx' hcoords.1 (abs_nonneg _) ((abs_nonneg _).trans hy'))
    (mul_le_mul hy' hcoords.2 (abs_nonneg _) ((abs_nonneg _).trans hx'))

private theorem one_le_mul_dist_of_disjoint_segments {B : ℤ} (hB : 1 ≤ B) {a b c d : Point}
    (hax : |b.1 - a.1| ≤ B) (hay : |b.2 - a.2| ≤ B)
    (hcx : |d.1 - c.1| ≤ B) (hcy : |d.2 - c.2| ≤ B)
    (hdisj : Disjoint (segment a b) (segment c d))
    {p q : ℝ × ℝ} (hp : p ∈ segment a b) (hq : q ∈ segment c d) :
    1 ≤ 2 * (B : ℝ) * dist p q := by
  obtain ⟨n, hx, hy, hn⟩ := exists_boundedSeparator hB hax hay hcx hcy hdisj
  have hp' := projection_bounds n hp
  have hq' := projection_bounds n hq
  rw [Set.uIcc, ← Int.cast_min, ← Int.cast_max, Set.mem_Icc] at hp' hq'
  have hgap : ((max (projection n a) (projection n b) : ℤ) : ℝ) + 1 ≤
      (min (projection n c) (projection n d) : ℤ) := by
    exact_mod_cast Int.add_one_le_iff.mpr hn
  calc
    1 ≤ realProjection n q - realProjection n p := by linarith [hp'.2, hq'.1]
    _ ≤ |realProjection n q - realProjection n p| := le_abs_self _
    _ ≤ 2 * (B : ℝ) * dist p q := projection_variation hx hy p q

/-- Dilating disjoint grid segments separates their continuous supports by at least the
dilation divided by twice the common bound on their coordinate spans. -/
theorem dist_dilated_grid_segments_ge {B : ℤ} (hB : 1 ≤ B) {a b c d : Point}
    (hax : |b.1 - a.1| ≤ B) (hay : |b.2 - a.2| ≤ B)
    (hcx : |d.1 - c.1| ≤ B) (hcy : |d.2 - c.2| ≤ B)
    (hdisj : Disjoint (segment a b) (segment c d)) {k : ℕ}
    {p q : ℝ × ℝ} (hp : p ∈ segment (k • a) (k • b)) (hq : q ∈ segment (k • c) (k • d)) :
    (k : ℝ) ≤ 2 * (B : ℝ) * dist p q := by
  rw [segment_nsmul] at hp hq
  obtain ⟨p, hp, rfl⟩ := hp
  obtain ⟨q, hq, rfl⟩ := hq
  rw [dist_smul₀, Real.norm_of_nonneg (Nat.cast_nonneg k)]
  have h := one_le_mul_dist_of_disjoint_segments hB hax hay hcx hcy hdisj hp hq
  simpa only [mul_assoc, mul_left_comm, mul_comm, mul_one] using
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k)

/-- A vertex off the original segment has the same clearance bound as a degenerate segment. -/
theorem dist_dilated_vertex_segment_ge {B : ℤ} (hB : 1 ≤ B) {a b v : Point}
    (hbx : |b.1 - a.1| ≤ B) (hby : |b.2 - a.2| ≤ B)
    (hv : realPoint v ∉ segment a b) {k : ℕ} {q : ℝ × ℝ}
    (hq : q ∈ segment (k • a) (k • b)) :
    (k : ℝ) ≤ 2 * (B : ℝ) * dist q (realPoint (k • v)) := by
  have hdisj : Disjoint (segment a b) (segment v v) := by
    rw [show segment v v = {realPoint v} from segment_same ℝ _]
    exact Set.disjoint_singleton_right.mpr hv
  have hz : 0 ≤ B := by omega
  exact dist_dilated_grid_segments_ge hB hbx hby
    (by simpa only [sub_self, abs_zero] using hz) (by simpa only [sub_self, abs_zero] using hz)
    hdisj hq (left_mem_segment ℝ _ _)

/-- Moving each endpoint by at most `r` keeps the perturbed segment within distance `r`
of the original segment. -/
theorem segment_near_of_endpoints_near {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a b a' b' p : E} {r : ℝ}
    (ha : dist a' a ≤ r) (hb : dist b' b ≤ r) (hp : p ∈ _root_.segment ℝ a' b') :
    ∃ q ∈ _root_.segment ℝ a b, dist p q ≤ r := by
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  refine ⟨AffineMap.lineMap a b t, lineMap_mem_segment ℝ _ _ ht, ?_⟩
  have ha' : a' - a ∈ Metric.closedBall (0 : E) r := by
    rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  have hb' : b' - b ∈ Metric.closedBall (0 : E) r := by
    rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  have h := (convex_closedBall (0 : E) r).segment_subset ha' hb'
    (lineMap_mem_segment ℝ _ _ ht)
  have he : AffineMap.lineMap (a' - a) (b' - b) t =
      AffineMap.lineMap a' b' t - AffineMap.lineMap a b t :=
    (AffineMap.lineMap_vsub_lineMap a' b' a b t).symm
  rwa [he, Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm] at h

private theorem segment_height_of_horizontal_ne {a b : Point} (hne : a.1 ≠ b.1)
    {p : ℝ × ℝ} (hp : p ∈ segment a b) :
    p.2 = (a.2 : ℝ) + ((b.2 : ℝ) - a.2) / |(b.1 : ℝ) - a.1| * |p.1 - (a.1 : ℝ)| := by
  rw [segment, segment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  have hx : (AffineMap.lineMap (realPoint a) (realPoint b) t).1 - (a.1 : ℝ) =
      t * ((b.1 : ℝ) - a.1) := by
    rw [AffineMap.lineMap_apply_module']
    change t * ((b.1 : ℝ) - a.1) + a.1 - a.1 = _
    ring
  have hy : (AffineMap.lineMap (realPoint a) (realPoint b) t).2 =
      (a.2 : ℝ) + t * ((b.2 : ℝ) - a.2) := by
    rw [AffineMap.lineMap_apply_module']
    change t * ((b.2 : ℝ) - a.2) + a.2 = _
    ring
  have hn : |(b.1 : ℝ) - a.1| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast hne.symm))
  rw [hx, hy, abs_mul, abs_of_nonneg ht.1, ← mul_left_comm, div_mul_cancel₀ _ hn]

/-- Two nonvertical segments that start in the same column, and whose slopes per unit
outward horizontal distance are ordered by start height, have disjoint radius-`r`
neighborhoods when the gap between the start heights exceeds `2 * r` times one plus the
absolute slope of the upper segment. -/
theorem disjoint_of_ordered_segment_neighborhoods {a b c d : Point} {r : ℝ}
    (hax : a.1 ≠ b.1) (hcx : c.1 ≠ d.1) (hcol : a.1 = c.1)
    {S T : Set (ℝ × ℝ)} (hS : ∀ p ∈ S, ∃ q ∈ segment a b, dist p q ≤ r)
    (hT : ∀ p ∈ T, ∃ q ∈ segment c d, dist p q ≤ r) :
    let s := ((b.2 : ℝ) - a.2) / |(b.1 : ℝ) - a.1|
    let t := ((d.2 : ℝ) - c.2) / |(d.1 : ℝ) - c.1|
    s ≤ t → 2 * r * (|t| + 1) < (c.2 : ℝ) - a.2 → Disjoint S T := by
  let s := ((b.2 : ℝ) - a.2) / |(b.1 : ℝ) - a.1|
  let t := ((d.2 : ℝ) - c.2) / |(d.1 : ℝ) - c.1|
  change s ≤ t → 2 * r * (|t| + 1) < (c.2 : ℝ) - a.2 → _
  intro horder hgap
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨u, hu, hpu⟩ := hS p hp
  obtain ⟨v, hv, hpv⟩ := hT p hq
  have hu' : u.2 = (a.2 : ℝ) + s * |u.1 - (a.1 : ℝ)| := segment_height_of_horizontal_ne hax hu
  have hv' : v.2 = (c.2 : ℝ) + t * |v.1 - (c.1 : ℝ)| := segment_height_of_horizontal_ne hcx hv
  rw [← hcol] at hv'
  have hmul := mul_le_mul_of_nonneg_right horder (abs_nonneg (u.1 - (a.1 : ℝ)))
  have herror (q : ℝ × ℝ) (hq : dist p q ≤ r) :
      |p.2 - q.2| ≤ r ∧ abs (t * |p.1 - (a.1 : ℝ)| - t * |q.1 - (a.1 : ℝ)|) ≤ |t| * r := by
    rw [Prod.dist_eq, max_le_iff] at hq
    refine ⟨hq.2, ?_⟩
    have he := (dist_dist_dist_le_left p.1 q.1 (a.1 : ℝ)).trans hq.1
    rw [Real.dist_eq, Real.dist_eq p.1, Real.dist_eq q.1] at he
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg t)
  obtain ⟨hu₂, hu₁⟩ := herror u hpu
  obtain ⟨hv₂, hv₁⟩ := herror v hpv
  linarith only [hu', hv', hmul, (abs_le.mp hu₂).2, (abs_le.mp hv₂).1,
    (abs_le.mp hu₁).1, (abs_le.mp hv₁).2, hgap]

private theorem abs_det_le {u v : Point} {U V : ℤ} (hu : |u.1| ≤ U ∧ |u.2| ≤ U)
    (hv : |v.1| ≤ V ∧ |v.2| ≤ V) : |u.1 * v.2 - u.2 * v.1| ≤ 2 * U * V := by
  have hU := (abs_nonneg _).trans hu.1
  calc
    _ ≤ |u.1 * v.2| + |u.2 * v.1| := abs_sub _ _
    _ = |u.1| * |v.2| + |u.2| * |v.1| := by rw [abs_mul, abs_mul]
    _ ≤ U * V + U * V := add_le_add (mul_le_mul hu.1 hv.2 (abs_nonneg _) hU)
      (mul_le_mul hu.2 hv.1 (abs_nonneg _) hU)
    _ = _ := by ring

/-- Dilation by a factor linear in the coordinate bound preserves the strict determinant
order of integer directions under bounded coordinate perturbations. Adapted from
`GridSegmentBoundedDirectionPerturbation` in the lean-trominoes companion at revision
`96661a4d0aec857da619478f5f6ac0e3b4011f9c`. -/
theorem det_pos_of_bounded_perturbation {u v e f : Point} {B R k : ℤ}
    (hu : |u.1| ≤ B ∧ |u.2| ≤ B) (hv : |v.1| ≤ B ∧ |v.2| ≤ B)
    (he : |e.1| ≤ R ∧ |e.2| ≤ R) (hf : |f.1| ≤ R ∧ |f.2| ≤ R)
    (hk : 4 * B * R + 2 * R * R < k) (hdet : 0 < u.1 * v.2 - u.2 * v.1) :
    0 < (k * u.1 + e.1) * (k * v.2 + f.2) - (k * u.2 + e.2) * (k * v.1 + f.1) := by
  have hB := (abs_nonneg _).trans hu.1
  have hR := (abs_nonneg _).trans he.1
  have hk₀ : 0 < k := (show 0 ≤ 4 * B * R + 2 * R * R by positivity).trans_lt hk
  have he₁ := mul_le_mul_of_nonneg_left (abs_le.mp (abs_det_le hu hf)).1 hk₀.le
  have he₂ := mul_le_mul_of_nonneg_left (abs_le.mp (abs_det_le he hv)).1 hk₀.le
  have he₃ := (abs_le.mp (abs_det_le he hf)).1
  have hR' := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega)
    (show 0 ≤ 2 * R * R by positivity)
  have hscale := mul_lt_mul_of_pos_left hk hk₀
  have hlarge := mul_le_mul_of_nonneg_left (show 1 ≤ u.1 * v.2 - u.2 * v.1 by omega)
    (show 0 ≤ k * k by positivity)
  nlinarith only [he₁, he₂, he₃, hR', hscale, hlarge]

/-- A rightward grid displacement with bounded vertical span keeps its direction and has
bounded slope when dilated before a smaller coordinate perturbation. -/
theorem horizontal_slope_bound_of_perturbation {u e : Point} {B R k : ℤ}
    (hu : 0 < u.1) (hB : |u.2| ≤ B) (hex : |e.1| ≤ R) (hey : |e.2| ≤ R)
    (hk : 2 * R < k) :
    0 < k * u.1 + e.1 ∧ |k * u.2 + e.2| ≤ (2 * B + 1) * (k * u.1 + e.1) := by
  have hR := (abs_nonneg _).trans hex
  have hB₀ := (abs_nonneg _).trans hB
  have hk₀ : 0 ≤ k := by omega
  have hx := mul_le_mul_of_nonneg_left (show 1 ≤ u.1 by omega) hk₀
  have hx' : k - R ≤ k * u.1 + e.1 := by linarith only [hx, (abs_le.mp hex).1]
  have hy : |k * u.2 + e.2| ≤ k * B + R := calc
    _ ≤ |k * u.2| + |e.2| := abs_add_le _ _
    _ ≤ k * B + R := by
      rw [abs_mul, abs_of_nonneg hk₀]
      exact add_le_add (mul_le_mul_of_nonneg_left hB hk₀) hey
  have hh := mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ 2 * B + 1)
  have hs := mul_nonneg (show 0 ≤ k - 2 * R by omega) hB₀
  exact ⟨by omega, by nlinarith only [hy, hh, hs, hk]⟩

end Cslib.Orthogonal
