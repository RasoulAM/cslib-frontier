/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.Neighborhood
public import CslibFrontier.Foundations.Geometry.Orthogonal.Trim
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import Mathlib.Data.List.Infix

/-!
# Induced paths in the square grid

After dilation by an integer factor of at least two, every square-grid edge between
points of a subdivided orthogonal route occurs in the subdivision. At least one endpoint
of a horizontal grid edge has an abscissa outside the dilated grid, so a route containing
it must pass straight through it horizontally. The vertical case uses the ordinate.
For a simple route, the subdivision is therefore an induced path.
-/

public section

namespace Cslib.Orthogonal

/-- A list without repetitions whose successive steps are precisely the edges of the square
grid on its listed points. Empty and singleton lists are allowed. -/
structure IsInducedGridPath (r : Route) : Prop where
  /-- Each vertex occurs at most once. -/
  nodup : r.Nodup
  /-- Every successive step follows an edge of the square grid. -/
  unit : ∀ e ∈ r.consecutivePairs, length e.1 e.2 = 1
  /-- Every grid edge between path vertices occurs consecutively in the list. -/
  noChords : ∀ p ∈ r, ∀ q ∈ r, length p q = 1 → [p, q] <:+: r ∨ [q, p] <:+: r

private theorem index_succ_of_infix {r : Route} (hn : r.Nodup)
    {i j : Fin r.length} (h : [r[i.val], r[j.val]] <:+: r) : i.val + 1 = j.val := by
  obtain ⟨k, _, hk⟩ := List.infix_iff_getElem?.mp h
  have h₀ : r[k]? = some r[i.val] := by simpa using hk 0 (by simp)
  have h₁ : r[k + 1]? = some r[j.val] := by simpa [Nat.add_comm] using hk 1 (by simp)
  obtain ⟨_, hki⟩ := List.getElem?_eq_some_iff.mp h₀
  obtain ⟨_, hkj⟩ := List.getElem?_eq_some_iff.mp h₁
  rw [← hn.getElem_inj_iff.mp hki, hn.getElem_inj_iff.mp hkj]

/-- The only neighbors of a listed point within an induced grid path are the immediately
preceding and following points, when those positions exist. -/
theorem IsInducedGridPath.length_eq_one_iff {r : Route} (hr : IsInducedGridPath r)
    {i j : Fin r.length} :
    length r[i.val] r[j.val] = 1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  constructor
  · intro h
    have hi : r[i.val] ∈ r := List.getElem_mem i.isLt
    have hj : r[j.val] ∈ r := List.getElem_mem j.isLt
    exact (hr.noChords _ hi _ hj h).imp
      (index_succ_of_infix hr.nodup) (index_succ_of_infix hr.nodup)
  · rintro (h | h)
    · simpa only [h] using hr.unit _ (List.getElem_mem_consecutivePairs r i.val (by omega))
    · have hsymm : length r[i.val] r[j.val] = length r[j.val] r[i.val] := by
        unfold length
        omega
      rw [hsymm]
      simpa only [h] using hr.unit _ (List.getElem_mem_consecutivePairs r j.val (by omega))

private theorem ne_of_not_dvd {k x y : ℤ} (hx : ¬ k ∣ x) (hy : k ∣ y) : x ≠ y :=
  fun h => hx (h.symm ▸ hy)

private theorem strict_bounds_of_not_dvd {k a b x : ℤ} (ha : k ∣ a) (hb : k ∣ b)
    (hx : ¬ k ∣ x) (hbds : min a b ≤ x ∧ x ≤ max a b) :
    min a b < x ∧ x < max a b := by
  have hxa := ne_of_not_dvd hx ha
  have hxb := ne_of_not_dvd hx hb
  omega

private theorem dvd_scaled {k : ℕ} {r : Route} {a : Point} (ha : a ∈ dilateRoute k r) :
    (k : ℤ) ∣ a.1 ∧ (k : ℤ) ∣ a.2 := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  exact ⟨⟨b.1, by simp⟩, ⟨b.2, by simp⟩⟩

private theorem not_dvd_of_sub_eq_one {k x y : ℤ} (hk : 2 ≤ k) (hxy : x - y = 1) :
    ¬ k ∣ x ∨ ¬ k ∣ y := by
  by_contra! h
  have hd := Int.dvd_sub h.1 h.2
  rw [hxy] at hd
  have := Int.le_of_dvd (by decide : 0 < (1 : ℤ)) hd
  omega

private theorem straightThrough_of_not_dvd_fst {k : ℕ} {r : Route} {p : Point}
    (hr : IsOrthogonal (dilateRoute k r)) (hp : realPoint p ∈ support (dilateRoute k r))
    (hx : ¬ (k : ℤ) ∣ p.1) : StraightThrough (subdivide (dilateRoute k r)) p (1, 0) := by
  rcases (realPoint_mem_support_iff hr p).mp hp with hp | ⟨⟨a, b⟩, he, hbds⟩
  · exact (hx (dvd_scaled hp).1).elim
  have ha := (dvd_scaled (List.fst_mem_of_mem_consecutivePairs he)).1
  have hb := (dvd_scaled (List.snd_mem_of_mem_consecutivePairs he)).1
  have hnot : a.1 ≠ b.1 := by
    intro h
    have heq : p.1 = a.1 := by omega
    exact ne_of_not_dvd hx ha heq
  have hy : a.2 = b.2 := (hr (a, b) he).1.resolve_left hnot
  exact subdivide_horizontal hr he hy (by omega)
    (strict_bounds_of_not_dvd ha hb hx ⟨hbds.1, hbds.2.1⟩)

private theorem straightThrough_of_not_dvd_snd {k : ℕ} {r : Route} {p : Point}
    (hr : IsOrthogonal (dilateRoute k r)) (hp : realPoint p ∈ support (dilateRoute k r))
    (hy : ¬ (k : ℤ) ∣ p.2) : StraightThrough (subdivide (dilateRoute k r)) p (0, 1) := by
  rcases (realPoint_mem_support_iff hr p).mp hp with hp | ⟨⟨a, b⟩, he, hbds⟩
  · exact (hy (dvd_scaled hp).2).elim
  have ha := (dvd_scaled (List.fst_mem_of_mem_consecutivePairs he)).2
  have hb := (dvd_scaled (List.snd_mem_of_mem_consecutivePairs he)).2
  have hnot : a.2 ≠ b.2 := by
    intro h
    have heq : p.2 = a.2 := by omega
    exact ne_of_not_dvd hy ha heq
  have hx : a.1 = b.1 := (hr (a, b) he).1.resolve_right hnot
  exact subdivide_vertical hr he hx (by omega) (strict_bounds_of_not_dvd ha hb hy hbds.2.2)

private theorem StraightThrough.neighbor {r : Route} {p q d : Point}
    (ht : StraightThrough r p d) (hq : q = p - d ∨ q = p + d) :
    [p, q] <:+: r ∨ [q, p] <:+: r := by
  rcases ht with ht | ht <;> rcases hq with rfl | rfl
  · exact Or.inr ((List.infix_append_left (l₂ := [p + d])).trans ht)
  · exact Or.inl ((List.infix_append_right (l₁ := [p - d])).trans ht)
  · exact Or.inl ((List.infix_append_right (l₁ := [p + d])).trans ht)
  · exact Or.inr ((List.infix_append_left (l₂ := [p - d])).trans ht)

private theorem subdivide_dilate_adjacent_of_diff_one {k : ℕ} {r : Route}
    (hk : 2 ≤ k) (hr : IsOrthogonal r) {p q : Point}
    (hp : p ∈ subdivide (dilateRoute k r)) (hq : q ∈ subdivide (dilateRoute k r))
    (hstep : q - p = (1, 0) ∨ q - p = (0, 1)) :
    [p, q] <:+: subdivide (dilateRoute k r) ∨ [q, p] <:+: subdivide (dilateRoute k r) := by
  have hrk := (isOrthogonal_dilateRoute_iff (by omega : k ≠ 0) r).2 hr
  have hps : realPoint p ∈ support (dilateRoute k r) :=
    support_subdivide hrk ▸ Or.inl ⟨p, hp, rfl⟩
  have hqs : realPoint q ∈ support (dilateRoute k r) :=
    support_subdivide hrk ▸ Or.inl ⟨q, hq, rfl⟩
  have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
  rcases hstep with h | h
  · have hx : q.1 - p.1 = 1 := congrArg Prod.fst h
    have hpos : q = p + (1, 0) := by rw [← h, add_comm p, sub_add_cancel]
    have hneg : p = q - (1, 0) := by rw [hpos, add_sub_cancel_right]
    rcases not_dvd_of_sub_eq_one hk' hx with hq₀ | hp₀
    · exact ((straightThrough_of_not_dvd_fst hrk hqs hq₀).neighbor (Or.inl hneg)).symm
    · exact (straightThrough_of_not_dvd_fst hrk hps hp₀).neighbor (Or.inr hpos)
  · have hy : q.2 - p.2 = 1 := congrArg Prod.snd h
    have hpos : q = p + (0, 1) := by rw [← h, add_comm p, sub_add_cancel]
    have hneg : p = q - (0, 1) := by rw [hpos, add_sub_cancel_right]
    rcases not_dvd_of_sub_eq_one hk' hy with hq₀ | hp₀
    · exact ((straightThrough_of_not_dvd_snd hrk hqs hq₀).neighbor (Or.inl hneg)).symm
    · exact (straightThrough_of_not_dvd_snd hrk hps hp₀).neighbor (Or.inr hpos)

/-- Dilation by at least two rules out grid adjacencies between nonconsecutive points in the
unit subdivision of a simple orthogonal route. -/
theorem isInducedGridPath_subdivide_dilateRoute {k : ℕ} {r : Route}
    (hk : 2 ≤ k) (hr : IsOrthogonal r) (hs : IsSimple r) :
    IsInducedGridPath (subdivide (dilateRoute k r)) := by
  have hk₀ : k ≠ 0 := by omega
  have hrk := (isOrthogonal_dilateRoute_iff hk₀ r).2 hr
  refine ⟨subdivide_nodup hrk ((isSimple_dilateRoute_iff hk₀ r).2 hs),
    fun _ => subdivide_unit hrk, fun p hp q hq h => ?_⟩
  have hd : (q - p = (1, 0) ∨ q - p = (0, 1)) ∨
      (p - q = (1, 0) ∨ p - q = (0, 1)) := by
    rcases p, q with ⟨⟨px, py⟩, ⟨qx, qy⟩⟩
    change ((qx - px, qy - py) = (1, 0) ∨ (qx - px, qy - py) = (0, 1)) ∨
      (px - qx, py - qy) = (1, 0) ∨ (px - qx, py - qy) = (0, 1)
    simp only [length, Prod.mk.injEq] at h ⊢
    omega
  exact hd.elim (subdivide_dilate_adjacent_of_diff_one hk hr hp hq)
    (fun h => (subdivide_dilate_adjacent_of_diff_one hk hr hq hp h).symm)

private theorem straightThrough_horizontal_dilate {k : ℕ} (hk : 0 < k) {r : Route}
    (hr : IsOrthogonal r) {a b p : Point} (he : (a, b) ∈ r.consecutivePairs)
    (hy : a.2 = b.2) (hpy : p.2 = a.2) (hx : min a.1 b.1 < p.1 ∧ p.1 < max a.1 b.1) :
    StraightThrough (subdivide (dilateRoute k r)) (k • p) (1, 0) := by
  have hm : StrictMono fun x : ℤ => (k : ℤ) * x :=
    fun _ _ h => mul_lt_mul_of_pos_left h (by exact_mod_cast hk)
  apply subdivide_horizontal ((isOrthogonal_dilateRoute_iff hk.ne' r).2 hr)
    (by rw [consecutivePairs_dilateRoute]; exact List.mem_map_of_mem he)
  · exact congrArg ((k : ℤ) * ·) hy
  · exact congrArg ((k : ℤ) * ·) hpy
  · change min ((k : ℤ) * a.1) ((k : ℤ) * b.1) < (k : ℤ) * p.1 ∧
      (k : ℤ) * p.1 < max ((k : ℤ) * a.1) ((k : ℤ) * b.1)
    exact ⟨hm.monotone.map_min .. ▸ hm hx.1, hm.monotone.map_max .. ▸ hm hx.2⟩

private theorem straightThrough_vertical_dilate {k : ℕ} (hk : 0 < k) {r : Route}
    (hr : IsOrthogonal r) {a b p : Point} (he : (a, b) ∈ r.consecutivePairs)
    (hx : a.1 = b.1) (hpx : p.1 = a.1) (hy : min a.2 b.2 < p.2 ∧ p.2 < max a.2 b.2) :
    StraightThrough (subdivide (dilateRoute k r)) (k • p) (0, 1) := by
  have hm : StrictMono fun x : ℤ => (k : ℤ) * x :=
    fun _ _ h => mul_lt_mul_of_pos_left h (by exact_mod_cast hk)
  apply subdivide_vertical ((isOrthogonal_dilateRoute_iff hk.ne' r).2 hr)
    (by rw [consecutivePairs_dilateRoute]; exact List.mem_map_of_mem he)
  · exact congrArg ((k : ℤ) * ·) hx
  · exact congrArg ((k : ℤ) * ·) hpx
  · change min ((k : ℤ) * a.2) ((k : ℤ) * b.2) < (k : ℤ) * p.2 ∧
      (k : ℤ) * p.2 < max ((k : ℤ) * a.2) ((k : ℤ) * b.2)
    exact ⟨hm.monotone.map_min .. ▸ hm hy.1, hm.monotone.map_max .. ▸ hm hy.2⟩

/-- Subdivision at any positive dilation of a transverse crossing supplies the perpendicular
three-point neighborhoods centered at the crossing. -/
theorem straightThrough_subdivide_dilateRoute_of_transverse {k : ℕ} (hk : 0 < k)
    {r s : Route} (hr : IsOrthogonal r) (hs : IsOrthogonal s)
    {a b c d p : Point} (he : (a, b) ∈ r.consecutivePairs) (hf : (c, d) ∈ s.consecutivePairs)
    (hcross : Transverse a b c d (realPoint p)) :
    (StraightThrough (subdivide (dilateRoute k r)) (k • p) (1, 0) ∧
      StraightThrough (subdivide (dilateRoute k s)) (k • p) (0, 1)) ∨
    (StraightThrough (subdivide (dilateRoute k r)) (k • p) (0, 1) ∧
      StraightThrough (subdivide (dilateRoute k s)) (k • p) (1, 0)) := by
  simp only [Transverse, realPoint, Prod.mk.injEq, Int.cast_inj] at hcross
  rcases hcross with ⟨hrh, hsv, ⟨hpx, hpy⟩, hxl, hxu, hyl, hyu⟩ |
    ⟨hrv, hsh, ⟨hpx, hpy⟩, hxl, hxu, hyl, hyu⟩
  · exact Or.inl ⟨straightThrough_horizontal_dilate hk hr he hrh hpy (hpx ▸ ⟨hxl, hxu⟩),
      straightThrough_vertical_dilate hk hs hf hsv hpx (hpy ▸ ⟨hyl, hyu⟩)⟩
  · exact Or.inr ⟨straightThrough_vertical_dilate hk hr he hrv hpx (hpy ▸ ⟨hyl, hyu⟩),
      straightThrough_horizontal_dilate hk hs hf hsh hpy (hpx ▸ ⟨hxl, hxu⟩)⟩

private def uRoute : Route := [(0, 2), (0, 0), (1, 0), (1, 2)]

private example : ¬ IsInducedGridPath (subdivide uRoute) := by
  intro h
  have hchord := h.noChords (0, 2) (by decide) (1, 2) (by decide) (by decide)
  exact (by decide : ¬ ([((0, 2) : Point), (1, 2)] <:+: subdivide uRoute ∨
    [(1, 2), (0, 2)] <:+: subdivide uRoute)) hchord

private example : IsInducedGridPath (subdivide (dilateRoute 2 uRoute)) := by
  apply isInducedGridPath_subdivide_dilateRoute (by decide) (by decide)
  apply isSimple_of_segmentContactCheck (by decide)
  decide

private example :
    StraightThrough (subdivide (dilateRoute 2 [(-1, 0), (1, 0)])) (0, 0) (1, 0) ∧
    StraightThrough (subdivide (dilateRoute 2 [(0, -1), (0, 1)])) (0, 0) (0, 1) := by
  unfold StraightThrough
  decide

end Cslib.Orthogonal
