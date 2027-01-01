/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-trominoes contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.Macrocell
public import Mathlib.Analysis.Normed.Module.Basic
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import CslibFrontier.Foundations.Geometry.Orthogonal.Neighborhood
import CslibFrontier.Foundations.Geometry.Orthogonal.SegmentClearance
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-!
# Orthogonal rasterization of a grid segment

Sample the real segment at uniform intervals, round down to the integer grid, and connect
consecutive samples horizontally and then vertically. Integer division computes the rounded
samples, including for negative coordinates. The continuous route stays within distance two
of the original segment in the maximum metric.

`rasterSegmentWithHorizontalEnds` reserves a horizontal grid step at each endpoint when the
endpoints are in columns at least two units apart.

Adapted from the sampling construction in lean-trominoes (revision
`96661a4d0aec857da619478f5f6ac0e3b4011f9c`, files
`LeanTrominoes.Common.Geometry.GridSegmentDigitalSamples` and
`LeanTrominoes.Common.Geometry.GridSegmentDigitalRoute`) and the endpoint steps in
`LeanTrominoes.Common.Geometry.GridSegmentKickedDigitalRoute`.
-/

public section

namespace Cslib.Orthogonal

private def sample (a b : Point) (i : ℕ) : Point :=
  (a.1 + (i * (b.1 - a.1)) / (length a b + 1 : ℤ),
    a.2 + (i * (b.2 - a.2)) / (length a b + 1 : ℤ))

private def rasterFrom (a b : Point) (i : ℕ) : ℕ → Route
  | 0 => [sample a b i]
  | n + 1 =>
    let p := sample a b i
    let q := sample a b (i + 1)
    let rest := rasterFrom a b (i + 1) n
    if p = q then rest else
      if p.1 = q.1 ∨ p.2 = q.2 then p :: rest else p :: (q.1, p.2) :: rest

/-- The horizontal-then-vertical grid walk obtained by sampling the segment. -/
def rasterSegment (a b : Point) : Route := rasterFrom a b 0 (length a b + 1)

private theorem rasterFrom_head (a b : Point) (i n : ℕ) :
    (rasterFrom a b i n).head? = some (sample a b i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [rasterFrom]
    split
    · next h => rw [ih, h]
    · split <;> rfl

private theorem rasterFrom_last (a b : Point) (i n : ℕ) :
    (rasterFrom a b i n).getLast? = some (sample a b (i + n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hn : rasterFrom a b (i + 1) n ≠ [] :=
      fun h => by simpa only [h, List.head?_nil, reduceCtorEq] using rasterFrom_head a b (i + 1) n
    have hi : i + 1 + n = i + (n + 1) := by omega
    simp only [rasterFrom]
    rw [← hi]
    split
    · exact ih _
    · split <;> simp only [List.getLast?_cons_of_ne_nil hn, List.getLast?_cons_cons, ih]

/-- Rasterization retains both endpoints, including when they coincide. -/
theorem rasterSegment_endpoints (a b : Point) :
    (rasterSegment a b).head? = some a ∧ (rasterSegment a b).getLast? = some b := by
  refine ⟨?_, ?_⟩
  · simp only [rasterSegment, rasterFrom_head, sample, Nat.cast_zero, zero_mul, Int.zero_ediv,
      add_zero, Prod.mk.eta]
  · rw [rasterSegment, rasterFrom_last, zero_add]
    have hn : (length a b + 1 : ℤ) ≠ 0 := by positivity
    simp only [sample, Nat.cast_add, Nat.cast_one, Int.mul_ediv_cancel_left _ hn]
    exact congrArg some (Prod.ext (by omega) (by omega))

private noncomputable def sampleReal (a b : Point) (i : ℕ) : ℝ × ℝ :=
  AffineMap.lineMap (realPoint a) (realPoint b) ((i : ℝ) / (length a b + 1))

private theorem sampleReal_mem (a b : Point) {i : ℕ} (hi : i ≤ length a b + 1) :
    sampleReal a b i ∈ segment a b :=
  lineMap_mem_segment ℝ _ _
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩

private theorem sample_floor (a b : Point) (i : ℕ) :
    sample a b i = (⌊(sampleReal a b i).1⌋, ⌊(sampleReal a b i).2⌋) := by
  have coord (x y : ℤ) :
      x + (i * (y - x)) / (length a b + 1 : ℤ) =
        ⌊(i : ℝ) / (length a b + 1) * ((y : ℝ) - x) + x⌋ := by
    rw [Int.floor_add_intCast, add_comm]
    have h := Int.mul_cast_floor_div_cancel_of_pos (n := (length a b + 1 : ℤ))
      (by positivity) ((i : ℝ) / (length a b + 1) * ((y : ℝ) - x))
    have he :
        (i : ℝ) / (length a b + 1) * ((y : ℝ) - x) * ((length a b + 1 : ℤ) : ℝ) =
          ((↑i * (y - x) : ℤ) : ℝ) := by
      push_cast
      field_simp
    rw [he, Int.floor_intCast] at h
    rw [h]
  simp only [sample, sampleReal, AffineMap.lineMap_apply_module']
  exact Prod.ext (coord a.1 b.1) (coord a.2 b.2)

private theorem dist_sample_sampleReal (a b : Point) (i : ℕ) :
    dist (realPoint (sample a b i)) (sampleReal a b i) ≤ 1 := by
  have bound (x : ℝ) : |(⌊x⌋ : ℝ) - x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  rw [sample_floor, Prod.dist_eq, max_le_iff]
  simp only [realPoint, Real.dist_eq]
  exact ⟨bound _, bound _⟩

private theorem dist_sampleReal_succ (a b : Point) (i : ℕ) :
    dist (sampleReal a b (i + 1)) (sampleReal a b i) ≤ 1 := by
  have hn : (0 : ℝ) < length a b + 1 := by positivity
  have coord (x y : ℤ) (h : |(y : ℝ) - x| ≤ length a b + 1) :
      |(((i + 1 : ℕ) : ℝ) / (length a b + 1) * ((y : ℝ) - x) + x) -
        ((i : ℝ) / (length a b + 1) * ((y : ℝ) - x) + x)| ≤ 1 := by
    have he : (((i + 1 : ℕ) : ℝ) / (length a b + 1) * ((y : ℝ) - x) + x) -
        ((i : ℝ) / (length a b + 1) * ((y : ℝ) - x) + x) =
        ((y : ℝ) - x) / (length a b + 1) := by push_cast; ring
    rw [he, abs_div, abs_of_pos hn]
    exact (div_le_one hn).mpr h
  have hx : |(b.1 : ℝ) - a.1| ≤ length a b + 1 := by
    simp only [length, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    linarith [abs_nonneg ((b.2 : ℝ) - a.2)]
  have hy : |(b.2 : ℝ) - a.2| ≤ length a b + 1 := by
    simp only [length, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    linarith [abs_nonneg ((b.1 : ℝ) - a.1)]
  rw [Prod.dist_eq, max_le_iff]
  simp only [Real.dist_eq, sampleReal, AffineMap.lineMap_apply_module']
  exact ⟨coord a.1 b.1 hx, coord a.2 b.2 hy⟩

private theorem sample_succ_le (a b : Point) (i : ℕ) :
    ((sample a b (i + 1)).1 - (sample a b i).1).natAbs ≤ 1 ∧
      ((sample a b (i + 1)).2 - (sample a b i).2).natAbs ≤ 1 := by
  have h := dist_sampleReal_succ a b i
  simp only [Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at h
  have coord {x y : ℝ} (hl : -1 ≤ y - x) (hu : y - x ≤ 1) :
      (⌊y⌋ - ⌊x⌋).natAbs ≤ 1 := by
    have hup := Int.floor_mono (show y ≤ x + 1 by linarith)
    have hlo := Int.floor_mono (show x ≤ y + 1 by linarith)
    rw [Int.floor_add_one] at hup hlo
    omega
  simp only [sample_floor]
  exact ⟨coord h.1.1 h.1.2, coord h.2.1 h.2.2⟩

private theorem rasterFrom_step (a b : Point) (i n : ℕ) {e : Point × Point}
    (he : e ∈ (rasterFrom a b i n).consecutivePairs) :
    ∃ j, let u := sample a b j
         let v := sample a b (j + 1)
         let corner : Point := (v.1, u.2)
         (e = (u, corner) ∧ u.1 ≠ v.1) ∨ (e = (corner, v) ∧ u.2 ≠ v.2) := by
  induction n generalizing i with
  | zero => simp [rasterFrom] at he
  | succ n ih =>
    let u := sample a b i
    let v := sample a b (i + 1)
    have hh := rasterFrom_head a b (i + 1) n
    rw [rasterFrom] at he
    generalize hr : rasterFrom a b (i + 1) n = r at hh he
    cases r with
    | nil => simp at hh
    | cons q r =>
      have hq : v = q := (Option.some.inj hh).symm
      subst q
      change e ∈ (if u = v then v :: r else
        if u.1 = v.1 ∨ u.2 = v.2 then u :: v :: r else u :: (v.1, u.2) :: v :: r
        ).consecutivePairs at he
      split at he
      · exact ih _ (by rwa [hr])
      · next huv =>
        split at he
        · next h =>
          rcases List.mem_cons.mp he with rfl | he
          · rcases h with hx | hy
            · exact ⟨i, Or.inr ⟨congrArg (·, v) (Prod.ext hx rfl),
                fun hy => huv (Prod.ext hx hy)⟩⟩
            · exact ⟨i, Or.inl ⟨congrArg (u, ·) (Prod.ext rfl hy.symm),
                fun hx => huv (Prod.ext hx hy)⟩⟩
          · exact ih _ (by rwa [hr])
        · next h =>
          push Not at h
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨i, Or.inl ⟨rfl, h.1⟩⟩
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨i, Or.inr ⟨rfl, h.2⟩⟩
          · exact ih _ (by rwa [hr])

private theorem rasterFrom_unit (a b : Point) (i n : ℕ) {e : Point × Point}
    (he : e ∈ (rasterFrom a b i n).consecutivePairs) : length e.1 e.2 = 1 := by
  obtain ⟨j, hj⟩ := rasterFrom_step a b i n he
  obtain ⟨hx, hy⟩ := sample_succ_le a b j
  rcases hj with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simp only [length, sub_self, Int.natAbs_zero, add_zero]
    omega
  · simp only [length, sub_self, Int.natAbs_zero, zero_add]
    omega

/-- Every step of the rasterization has Manhattan length one. -/
theorem rasterSegment_unit {a b : Point} {e : Point × Point}
    (he : e ∈ (rasterSegment a b).consecutivePairs) : length e.1 e.2 = 1 :=
  rasterFrom_unit a b 0 _ he

/-- Every segment of the rasterization is proper and axis aligned. -/
theorem rasterSegment_orthogonal (a b : Point) : IsOrthogonal (rasterSegment a b) :=
  fun _ he => axisAligned_of_length_eq_one (rasterSegment_unit he)

private def orientedCoordinate (a b x : ℤ) : ℤ := if a ≤ b then x else -x

private theorem orientedCoordinate_injective (a b : ℤ) :
    Function.Injective (orientedCoordinate a b) := by
  intro x y h
  unfold orientedCoordinate at h
  split at h <;> omega

private theorem sample_succ_oriented_le (a b : Point) (i : ℕ) :
    orientedCoordinate a.1 b.1 (sample a b i).1 ≤
        orientedCoordinate a.1 b.1 (sample a b (i + 1)).1 ∧
      orientedCoordinate a.2 b.2 (sample a b i).2 ≤
        orientedCoordinate a.2 b.2 (sample a b (i + 1)).2 := by
  let s : ℝ := (i : ℝ) / (length a b + 1)
  let t : ℝ := ((i + 1 : ℕ) : ℝ) / (length a b + 1)
  have hst : s ≤ t := div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.le_succ i) (by positivity)
  have coordinate (x y : ℤ) :
      orientedCoordinate x y ⌊s * ((y : ℝ) - x) + x⌋ ≤
        orientedCoordinate x y ⌊t * ((y : ℝ) - x) + x⌋ := by
    by_cases h : x ≤ y
    · have hy : (0 : ℝ) ≤ (y : ℝ) - x := sub_nonneg.mpr (by exact_mod_cast h)
      simpa only [orientedCoordinate, ite_eq_left h] using
        Int.floor_mono (add_le_add (mul_le_mul_of_nonneg_right hst hy) (le_refl (x : ℝ)))
    · have hy : (y : ℝ) - x ≤ 0 := sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h)
      simpa only [orientedCoordinate, ite_eq_right h, neg_le_neg_iff] using
        Int.floor_mono (add_le_add (mul_le_mul_of_nonpos_right hst hy) (le_refl (x : ℝ)))
  simp only [sample_floor, sampleReal, AffineMap.lineMap_apply_module']
  exact ⟨coordinate a.1 b.1, coordinate a.2 b.2⟩

private def progress (a b p : Point) : ℤ :=
  orientedCoordinate a.1 b.1 p.1 + orientedCoordinate a.2 b.2 p.2

private theorem rasterSegment_progress {a b : Point} {e : Point × Point}
    (he : e ∈ (rasterSegment a b).consecutivePairs) :
    progress a b e.1 < progress a b e.2 := by
  obtain ⟨j, hj⟩ := rasterFrom_step a b 0 _ he
  obtain ⟨hx, hy⟩ := sample_succ_oriented_le a b j
  rcases hj with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have hx' := lt_of_le_of_ne hx (fun he => h (orientedCoordinate_injective a.1 b.1 he))
    exact add_lt_add_of_lt_of_le hx' le_rfl
  · have hy' := lt_of_le_of_ne hy (fun he => h (orientedCoordinate_injective a.2 b.2 he))
    exact add_lt_add_of_le_of_lt le_rfl hy'

/-- Rasterization yields a simple orthogonal route. Each step strictly advances along a
coordinate directed from its initial to its final endpoint. -/
theorem rasterSegment_simple (a b : Point) : IsSimple (rasterSegment a b) := by
  have hchain : ((rasterSegment a b).map (progress a b)).IsChain (· < ·) :=
    (List.isChain_map _).mpr
      (List.isChain_iff_forall_mem_consecutivePairs.mpr fun _ he => rasterSegment_progress he)
  exact isSimple_of_unit_nodup
    (List.Nodup.of_map _ (hchain.pairwise.imp fun h => ne_of_lt h))
    (fun _ he => rasterSegment_unit he)

private theorem rasterFrom_near (a b : Point) (i n : ℕ) (hi : i + n ≤ length a b + 1)
    {p : ℝ × ℝ} (hp : p ∈ support (rasterFrom a b i n)) :
    ∃ q ∈ segment a b, dist p q ≤ 2 := by
  induction n generalizing i with
  | zero =>
    simp only [rasterFrom, support, List.mem_singleton, exists_eq_left,
      List.consecutivePairs_singleton, List.not_mem_nil, false_and, exists_const, or_false,
      Set.mem_ofPred_eq] at hp
    exact ⟨_, sampleReal_mem a b (by omega),
      hp ▸ (dist_sample_sampleReal a b i).trans (by norm_num)⟩
  | succ n ih =>
    let u := sample a b i
    let v := sample a b (i + 1)
    let corner : Point := (v.1, u.2)
    let center := sampleReal a b i
    have hclose : center ∈ segment a b := sampleReal_mem a b (by omega)
    have hu : realPoint u ∈ Metric.closedBall center 2 :=
      (dist_sample_sampleReal a b i).trans (by norm_num)
    have hv : realPoint v ∈ Metric.closedBall center 2 := by
      change dist (realPoint v) center ≤ _
      calc
        _ ≤ _ := dist_triangle _ (sampleReal a b (i + 1)) _
        _ ≤ 1 + 1 :=
          add_le_add (dist_sample_sampleReal a b (i + 1)) (dist_sampleReal_succ a b i)
        _ ≤ 2 := by norm_num
    have hc : realPoint corner ∈ Metric.closedBall center 2 := by
      simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hu hv ⊢
      exact ⟨hv.1, hu.2⟩
    have finish : ∀ {x y : Point}, realPoint x ∈ Metric.closedBall center 2 →
        realPoint y ∈ Metric.closedBall center 2 → p ∈ segment x y →
        ∃ q ∈ segment a b, dist p q ≤ 2 :=
      fun hx hy hz => ⟨center, hclose, (convex_closedBall center 2).segment_subset hx hy hz⟩
    have hh := rasterFrom_head a b (i + 1) n
    have ht := ih (i + 1) (by omega)
    rw [rasterFrom] at hp
    generalize he : rasterFrom a b (i + 1) n = r at hh ht hp
    cases r with
    | nil => simp at hh
    | cons q r =>
      have hq : v = q := (Option.some.inj hh).symm
      subst q
      change p ∈ support (if u = v then v :: r else
        if u.1 = v.1 ∨ u.2 = v.2 then u :: v :: r else u :: corner :: v :: r) at hp
      split at hp
      · exact ht hp
      · split at hp
        · rw [support_cons_cons] at hp
          exact hp.elim (finish hu hv) ht
        · rw [support_cons_cons, support_cons_cons] at hp
          exact hp.elim (finish hu hc) (fun hp => hp.elim (finish hc hv) ht)

/-- Every real point of the rasterized route is within two grid units of the segment. -/
theorem rasterSegment_near (a b : Point) {p : ℝ × ℝ} (hp : p ∈ support (rasterSegment a b)) :
    ∃ q ∈ segment a b, dist p q ≤ 2 :=
  rasterFrom_near a b 0 _ (by omega) hp

private theorem sample_box (a b : Point) {i : ℕ} (hi : i ≤ length a b + 1) :
    (sample a b i).1 ∈ Set.uIcc a.1 b.1 ∧ (sample a b i).2 ∈ Set.uIcc a.2 b.2 := by
  have floor_mem {x y : ℤ} {t : ℝ} (h : t ∈ Set.uIcc (x : ℝ) (y : ℝ)) :
      ⌊t⌋ ∈ Set.uIcc x y := by
    change min (x : ℝ) y ≤ t ∧ t ≤ max (x : ℝ) y at h
    rw [← Int.cast_min, ← Int.cast_max] at h
    refine ⟨Int.le_floor.mpr h.1, ?_⟩
    simpa only [Int.floor_intCast] using Int.floor_mono h.2
  have h := mem_segment_bounds (sampleReal_mem a b hi)
  rw [sample_floor]
  exact ⟨floor_mem h.1, floor_mem h.2⟩

private theorem rasterFrom_box (a b : Point) (i n : ℕ) (hi : i + n ≤ length a b + 1)
    {p : Point} (hp : p ∈ rasterFrom a b i n) :
    p.1 ∈ Set.uIcc a.1 b.1 ∧ p.2 ∈ Set.uIcc a.2 b.2 := by
  have hcur := sample_box a b (i := i) (by omega)
  induction n generalizing i with
  | zero =>
    rw [rasterFrom, List.mem_singleton] at hp
    exact hp ▸ hcur
  | succ n ih =>
    have hnext := sample_box a b (i := i + 1) (by omega)
    have ht (hp : p ∈ rasterFrom a b (i + 1) n) := ih (i + 1) (by omega) hp hnext
    simp only [rasterFrom] at hp
    split at hp
    · exact ht hp
    · split at hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hcur
        · exact ht hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hcur
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hnext.1, hcur.2⟩
        · exact ht hp

/-- The entire rasterization lies in the closed coordinate rectangle of the input segment. -/
theorem rasterSegment_box {a b : Point} {p : ℝ × ℝ} (hp : p ∈ support (rasterSegment a b)) :
    p.1 ∈ Set.uIcc (a.1 : ℝ) (b.1 : ℝ) ∧ p.2 ∈ Set.uIcc (a.2 : ℝ) (b.2 : ℝ) := by
  obtain ⟨hx, hx', hy, hy'⟩ := support_bounds_of_points
    (r := rasterSegment a b) (x₀ := min a.1 b.1) (x₁ := max a.1 b.1)
    (y₀ := min a.2 b.2) (y₁ := max a.2 b.2)
    (fun _ h => by
      have hbox := rasterFrom_box a b 0 (length a b + 1) (by omega) h
      exact ⟨hbox.1.1, hbox.1.2, hbox.2.1, hbox.2.2⟩) hp
  change (min (a.1 : ℝ) b.1 ≤ p.1 ∧ p.1 ≤ max (a.1 : ℝ) b.1) ∧
    min (a.2 : ℝ) b.2 ≤ p.2 ∧ p.2 ≤ max (a.2 : ℝ) b.2
  rw [← Int.cast_min, ← Int.cast_max, ← Int.cast_min, ← Int.cast_max]
  exact ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩

/-- With two or more columns of horizontal separation, take one horizontal step at each
end and rasterize between the inner endpoints. Otherwise use ordinary rasterization. -/
@[expose] def rasterSegmentWithHorizontalEnds (a b : Point) : Route :=
  if 2 ≤ |b.1 - a.1| then
    let step : Point := ((b.1 - a.1).sign, 0)
    ([a, a + step] ++ (rasterSegment (a + step) (b - step)).tail) ++ [b]
  else rasterSegment a b

private theorem horizontalEnds_step {x : ℤ} (h : 2 ≤ |x|) :
    (2 ≤ x ∧ x.sign = 1) ∨ (x ≤ -2 ∧ x.sign = -1) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    exact Or.inl ⟨h, Int.sign_eq_one_of_pos (by omega)⟩
  · rw [abs_of_neg hx] at h
    exact Or.inr ⟨by omega, Int.sign_eq_neg_one_of_neg hx⟩

/-- The raster with horizontal endpoint steps starts and finishes at the given points. -/
theorem rasterSegmentWithHorizontalEnds_endpoints (a b : Point) :
    (rasterSegmentWithHorizontalEnds a b).head? = some a ∧
      (rasterSegmentWithHorizontalEnds a b).getLast? = some b := by
  unfold rasterSegmentWithHorizontalEnds
  split
  · exact ⟨rfl, by simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]⟩
  · exact rasterSegment_endpoints a b

/-- Every consecutive pair in the extended raster is still a unit grid step. -/
theorem rasterSegmentWithHorizontalEnds_unit {a b : Point} {e : Point × Point}
    (he : e ∈ (rasterSegmentWithHorizontalEnds a b).consecutivePairs) : length e.1 e.2 = 1 := by
  by_cases h : 2 ≤ |b.1 - a.1|
  · let step : Point := ((b.1 - a.1).sign, 0)
    let r := rasterSegment (a + step) (b - step)
    obtain ⟨hh, hl⟩ := rasterSegment_endpoints (a + step) (b - step)
    have hfirst := consecutivePairs_join (q := [a, a + step]) rfl hh
    have hlast := last_join (q := [a, a + step]) rfl hh
    rw [rasterSegmentWithHorizontalEnds, ite_eq_left h] at he
    change e ∈ (([a, a + step] ++ r.tail) ++ [b - step, b].tail).consecutivePairs at he
    rw [consecutivePairs_join (hlast.trans hl) (r := [b - step, b]) rfl, hfirst] at he
    simp only [List.mem_append, Cslib.ForMathlib.List.consecutivePairs_cons_cons,
      List.consecutivePairs_singleton, List.mem_singleton] at he
    have hu : length a (a + step) = 1 ∧ length (b - step) b = 1 := by
      rcases horizontalEnds_step h with ⟨_, hs⟩ | ⟨_, hs⟩ <;> simp [length, step, hs]
    rcases he with (rfl | he) | rfl
    · exact hu.1
    · exact rasterSegment_unit he
    · exact hu.2
  · rw [rasterSegmentWithHorizontalEnds, ite_eq_right h] at he
    exact rasterSegment_unit he

private theorem support_rasterSegmentWithHorizontalEnds {a b : Point} (h : 2 ≤ |b.1 - a.1|) :
    let step : Point := ((b.1 - a.1).sign, 0)
    support (rasterSegmentWithHorizontalEnds a b) =
      (segment a (a + step) ∪ support (rasterSegment (a + step) (b - step))) ∪
        segment (b - step) b := by
  let step : Point := ((b.1 - a.1).sign, 0)
  let r := rasterSegment (a + step) (b - step)
  obtain ⟨hh, hl⟩ := rasterSegment_endpoints (a + step) (b - step)
  change r.head? = some (a + step) at hh
  change r.getLast? = some (b - step) at hl
  have hs := support_join (q := [a, a + step]) rfl hh
  have ht := last_join (q := [a, a + step]) rfl hh
  rw [rasterSegmentWithHorizontalEnds, ite_eq_left h]
  change support (([a, a + step] ++ r.tail) ++ [b - step, b].tail) = _
  rw [support_join (ht.trans hl) (r := [b - step, b]) rfl, hs]
  simp only [support_pair, r, step]

private theorem horizontalEnds_inner_columns {a b : Point} (h : 2 ≤ |b.1 - a.1|) :
    let step : Point := ((b.1 - a.1).sign, 0)
    Set.uIcc ((a + step).1 : ℝ) ((b - step).1 : ℝ) ⊆ Set.uIoo (a.1 : ℝ) (b.1 : ℝ) := by
  dsimp only
  intro x hx
  rcases horizontalEnds_step h with ⟨hd, hs⟩ | ⟨hd, hs⟩
  · have hd : (a.1 : ℝ) + 2 ≤ b.1 := by exact_mod_cast (show a.1 + 2 ≤ b.1 by omega)
    rw [Set.uIoo_of_le (by linarith only [hd])]
    simp only [Prod.fst_add, Prod.fst_sub, hs, Int.cast_add, Int.cast_sub, Int.cast_one,
      Set.mem_uIcc] at hx
    grind
  · have hd : (b.1 : ℝ) + 2 ≤ a.1 := by exact_mod_cast (show b.1 + 2 ≤ a.1 by omega)
    rw [Set.uIoo_of_ge (by linarith only [hd])]
    simp only [Prod.fst_add, Prod.fst_sub, hs, Int.cast_add, Int.cast_sub, Int.cast_neg,
      Int.cast_one, Set.mem_uIcc] at hx
    grind

/-- If the endpoint columns are at least two units apart, all points other than the
endpoints have horizontal coordinate strictly between the endpoint columns. -/
theorem rasterSegmentWithHorizontalEnds_interior {a b : Point} (h : 2 ≤ |b.1 - a.1|)
    {p : ℝ × ℝ} (hp : p ∈ support (rasterSegmentWithHorizontalEnds a b)) :
    p.1 ∈ Set.uIoo (a.1 : ℝ) (b.1 : ℝ) ∨ p = realPoint a ∨ p = realPoint b := by
  let step : Point := ((b.1 - a.1).sign, 0)
  rw [support_rasterSegmentWithHorizontalEnds h] at hp
  change (p ∈ segment a (a + step) ∨ p ∈ support (rasterSegment (a + step) (b - step))) ∨
    p ∈ segment (b - step) b at hp
  by_cases ha : p = realPoint a
  · exact Or.inr (Or.inl ha)
  by_cases hb : p = realPoint b
  · exact Or.inr (Or.inr hb)
  left
  have hends (hx : (p.1 ∈ Set.uIcc (a.1 : ℝ) ((a + step).1 : ℝ) ∧ p.1 ≠ (a.1 : ℝ)) ∨
      (p.1 ∈ Set.uIcc ((b - step).1 : ℝ) (b.1 : ℝ) ∧ p.1 ≠ (b.1 : ℝ))) :
      p.1 ∈ Set.uIoo (a.1 : ℝ) (b.1 : ℝ) := by
    have hd : ((a.1 : ℝ) + 2 ≤ b.1 ∧ (step.1 : ℝ) = 1) ∨
        ((b.1 : ℝ) + 2 ≤ a.1 ∧ (step.1 : ℝ) = -1) := by
      rcases horizontalEnds_step h with ⟨hd, hs⟩ | ⟨hd, hs⟩
      · exact Or.inl ⟨by exact_mod_cast (show a.1 + 2 ≤ b.1 by omega), by simp [step, hs]⟩
      · exact Or.inr ⟨by exact_mod_cast (show b.1 + 2 ≤ a.1 by omega), by simp [step, hs]⟩
    simp only [Prod.fst_add, Prod.fst_sub, Int.cast_add, Int.cast_sub, Set.mem_uIcc] at hx
    rcases hd with ⟨hd, hs⟩ | ⟨hd, hs⟩
    · rw [Set.uIoo_of_le (by linarith only [hd])]
      grind
    · rw [Set.uIoo_of_ge (by linarith only [hd])]
      grind
  rcases hp with (hs | hs) | hs
  · simp only [segment, realPoint, Prod.snd_add, show step.2 = 0 from rfl, add_zero] at hs
    obtain ⟨hy, hx⟩ := mem_horizontal.mp hs
    exact hends (Or.inl ⟨hx, fun he => ha (Prod.ext he hy)⟩)
  · exact horizontalEnds_inner_columns h (rasterSegment_box hs).1
  · simp only [segment, realPoint, Prod.snd_sub, show step.2 = 0 from rfl, sub_zero] at hs
    obtain ⟨hy, hx⟩ := mem_horizontal.mp hs
    exact hends (Or.inr ⟨hx, fun he => hb (Prod.ext he hy)⟩)

/-- Reserving the endpoint steps preserves simplicity of the continuous route. -/
theorem rasterSegmentWithHorizontalEnds_simple (a b : Point) :
    IsSimple (rasterSegmentWithHorizontalEnds a b) := by
  refine isSimple_of_unit_nodup ?_ (fun _ he => rasterSegmentWithHorizontalEnds_unit he)
  by_cases h : 2 ≤ |b.1 - a.1|
  · let step : Point := ((b.1 - a.1).sign, 0)
    let r := rasterSegment (a + step) (b - step)
    have hh : r.head? = some (a + step) := (rasterSegment_endpoints (a + step) (b - step)).1
    have hfirst : [a, a + step] ++ r.tail = a :: r := by
      obtain ⟨rs, hr⟩ := List.head?_eq_some_iff.mp hh
      rw [hr]
      rfl
    rw [rasterSegmentWithHorizontalEnds, ite_eq_left h]
    change (([a, a + step] ++ r.tail) ++ [b]).Nodup
    rw [hfirst, List.cons_append, List.nodup_cons, List.nodup_append]
    have hmid {x : Point} (hx : x ∈ r) :
        (x.1 : ℝ) ∈ Set.uIoo (a.1 : ℝ) (b.1 : ℝ) := by
      exact horizontalEnds_inner_columns h
        (rasterSegment_box (a := a + step) (b := b - step) (p := realPoint x)
          (Or.inl ⟨x, hx, rfl⟩)).1
    refine ⟨?_, (rasterSegment_simple _ _).1, by simp, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun ha => Set.left_notMem_uIoo (hmid ha), fun he => by simp [he] at h⟩
    · intro x hx y hy
      rw [List.mem_singleton] at hy
      rintro rfl
      exact Set.right_notMem_uIoo (hmid (hy ▸ hx))
  · rw [rasterSegmentWithHorizontalEnds, ite_eq_right h]
    exact (rasterSegment_simple _ _).1

/-- The extended raster stays in the closed coordinate rectangle of its endpoints. -/
theorem rasterSegmentWithHorizontalEnds_box {a b : Point} {p : ℝ × ℝ}
    (hp : p ∈ support (rasterSegmentWithHorizontalEnds a b)) :
    p.1 ∈ Set.uIcc (a.1 : ℝ) (b.1 : ℝ) ∧ p.2 ∈ Set.uIcc (a.2 : ℝ) (b.2 : ℝ) := by
  by_cases h : 2 ≤ |b.1 - a.1|
  · have hx : p.1 ∈ Set.uIcc (a.1 : ℝ) (b.1 : ℝ) := by
      rcases rasterSegmentWithHorizontalEnds_interior h hp with hi | rfl | rfl
      · exact Set.uIoo_subset_uIcc_self hi
      · exact Set.left_mem_uIcc
      · exact Set.right_mem_uIcc
    refine ⟨hx, ?_⟩
    let step : Point := ((b.1 - a.1).sign, 0)
    have ha : (a + step).2 = a.2 := by change a.2 + 0 = a.2; rw [add_zero]
    have hb : (b - step).2 = b.2 := by change b.2 - 0 = b.2; rw [sub_zero]
    rw [support_rasterSegmentWithHorizontalEnds h] at hp
    change (p ∈ segment a (a + step) ∨ p ∈ support (rasterSegment (a + step) (b - step))) ∨
      p ∈ segment (b - step) b at hp
    rcases hp with (hp | hp) | hp
    · have hy := (mem_segment_bounds hp).2
      rw [ha, Set.uIcc_self, Set.mem_singleton_iff] at hy
      exact hy.symm ▸ Set.left_mem_uIcc
    · have hy := (rasterSegment_box hp).2
      rwa [ha, hb] at hy
    · have hy := (mem_segment_bounds hp).2
      rw [hb, Set.uIcc_self, Set.mem_singleton_iff] at hy
      exact hy.symm ▸ Set.right_mem_uIcc
  · rw [rasterSegmentWithHorizontalEnds, ite_eq_right h] at hp
    exact rasterSegment_box hp

/-- The endpoint steps increase the raster's distance bound from the original segment
by at most one grid unit. -/
theorem rasterSegmentWithHorizontalEnds_near {a b : Point} {p : ℝ × ℝ}
    (hp : p ∈ support (rasterSegmentWithHorizontalEnds a b)) :
    ∃ q ∈ segment a b, dist p q ≤ 3 := by
  by_cases h : 2 ≤ |b.1 - a.1|
  · rw [support_rasterSegmentWithHorizontalEnds h] at hp
    let step : Point := ((b.1 - a.1).sign, 0)
    have he : dist (realPoint step) 0 ≤ 1 := by
      rw [Prod.dist_eq]
      rcases lt_trichotomy (b.1 - a.1) 0 with hs | hs | hs
      · simp [step, realPoint, Int.sign_eq_neg_one_of_neg hs]
      · simp [step, realPoint, hs]
      · simp [step, realPoint, Int.sign_eq_one_of_pos hs]
    have hstep (x : Point) : dist (realPoint (x + step)) (realPoint x) ≤ 1 := by
      rw [realPoint_add, add_comm (realPoint x)]
      rwa [← dist_add_right (realPoint step) 0 (realPoint x), zero_add] at he
    have ha := hstep a
    have hb := hstep (b - step)
    rw [sub_add_cancel, dist_comm] at hb
    rcases hp with (hp | hp) | hp
    · obtain ⟨q, hq, hd⟩ := segment_near_of_endpoints_near
        (a := realPoint a) (b := realPoint a) (by simp) ha hp
      rw [segment_same, Set.mem_singleton_iff] at hq
      exact ⟨realPoint a, left_mem_segment ℝ _ _, hq ▸ hd.trans (by norm_num)⟩
    · obtain ⟨q, hq, hdist⟩ := rasterSegment_near _ _ hp
      obtain ⟨z, hz, hnear⟩ := segment_near_of_endpoints_near ha hb hq
      exact ⟨z, hz, (dist_triangle p q z).trans (by linarith only [hdist, hnear])⟩
    · obtain ⟨q, hq, hd⟩ := segment_near_of_endpoints_near
        (a := realPoint b) (b := realPoint b) hb (by simp) hp
      rw [segment_same, Set.mem_singleton_iff] at hq
      exact ⟨realPoint b, right_mem_segment ℝ _ _, hq ▸ hd.trans (by norm_num)⟩
  · rw [rasterSegmentWithHorizontalEnds, ite_eq_right h] at hp
    obtain ⟨q, hq, hd⟩ := rasterSegment_near _ _ hp
    exact ⟨q, hq, hd.trans (by norm_num)⟩

private theorem sample_add (v a b : Point) (i : ℕ) :
    sample (a + v) (b + v) i = sample a b i + v := by
  simp only [sample, length_add v, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]
  exact Prod.ext (by ac_rfl) (by ac_rfl)

/-- Integer translation commutes with rasterization, including across periodic boundaries. -/
theorem rasterSegment_translate (v a b : Point) :
    rasterSegment (a + v) (b + v) = translate v (rasterSegment a b) := by
  have h (i n : ℕ) :
      rasterFrom (a + v) (b + v) i n = translate v (rasterFrom a b i n) := by
    induction n generalizing i with
    | zero => simp only [rasterFrom, sample_add, translate, List.map_cons, List.map_nil]
    | succ n ih =>
      simp only [rasterFrom, sample_add, ih, Prod.fst_add, Prod.snd_add,
        add_right_cancel_iff]
      split
      · rfl
      · split <;> rfl
  simpa only [rasterSegment, length_add v] using h 0 (length a b + 1)

/-- The raster with horizontal endpoint steps commutes with integer translation. -/
theorem rasterSegmentWithHorizontalEnds_translate (v a b : Point) :
    rasterSegmentWithHorizontalEnds (a + v) (b + v) =
      translate v (rasterSegmentWithHorizontalEnds a b) := by
  simp only [rasterSegmentWithHorizontalEnds, Prod.fst_add, add_sub_add_right_eq_sub]
  split
  · let step : Point := ((b.1 - a.1).sign, 0)
    change ([(a + v), (a + v) + step] ++
        (rasterSegment ((a + v) + step) ((b + v) - step)).tail) ++ [b + v] =
      translate v (([a, a + step] ++ (rasterSegment (a + step) (b - step)).tail) ++ [b])
    rw [show (a + v) + step = a + step + v by abel,
      show (b + v) - step = b - step + v by abel, rasterSegment_translate]
    simp only [translate, List.map_cons, List.map_append, List.map_nil, List.map_tail]
  · exact rasterSegment_translate v a b

/-- Scaling by more than eight times the common coordinate span bound ensures that the
rasterized routes of disjoint grid segments still have disjoint continuous supports. -/
theorem disjoint_rasterSegment_of_dilate {B : ℤ} (hB : 1 ≤ B) {a b c d : Point}
    (hax : |b.1 - a.1| ≤ B) (hay : |b.2 - a.2| ≤ B)
    (hcx : |d.1 - c.1| ≤ B) (hcy : |d.2 - c.2| ≤ B)
    (hd : Disjoint (segment a b) (segment c d)) {k : ℕ} (hk : 8 * (B : ℝ) < k) :
    Disjoint (support (rasterSegment (k • a) (k • b)))
      (support (rasterSegment (k • c) (k • d))) := by
  refine Set.disjoint_left.mpr fun x hp hq => ?_
  obtain ⟨p, hp, hpx⟩ := rasterSegment_near _ _ hp
  obtain ⟨q, hq, hqx⟩ := rasterSegment_near _ _ hq
  have hdist : dist p q ≤ 4 := calc
    _ ≤ dist p x + dist x q := dist_triangle p x q
    _ ≤ 4 := by rw [dist_comm p x]; linarith
  have hclearance := dist_dilated_grid_segments_ge hB hax hay hcx hcy hd hp hq
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  nlinarith

end Cslib.Orthogonal
