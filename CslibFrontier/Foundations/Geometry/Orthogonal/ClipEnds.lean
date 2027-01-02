/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.Polygonal
public import CslibFrontier.Foundations.Geometry.Orthogonal.Macrocell
public import CslibFrontier.Foundations.Geometry.Orthogonal.Trim
public import CslibFrontier.Foundations.Geometry.Polygonal.LocalSplitRestriction
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import Mathlib.Analysis.Convex.Basic

/-!
# Cutting scaled integer routes at both ends

Cut each end at a fixed integer distance from the old vertex after dilation. The integer
construction agrees with affine cuts of the converted polygonal route. The same formula
works when both cuts lie on a single segment or when the route is a closed loop.
-/

public section

namespace Cslib.Orthogonal

/-- Dilate a route and trim a fixed distance from each end. Internal points are just dilated.
Routes with fewer than two points are only dilated. -/
@[expose] def clipEnds (k radius : ℕ) (r : Route) : Route :=
  if r.length < 2 then dilateRoute k r else
    r.mapIdx fun i p =>
      if i = 0 then cutPoint k radius p (r[1]?.getD p)
      else if i + 1 = r.length then cutPoint k radius p (r[r.length - 2]?.getD p)
      else k • p

/-- Trimming changes only point coordinates, retaining the chain's number of points. -/
theorem length_clipEnds (k radius : ℕ) (r : Route) : (clipEnds k radius r).length = r.length := by
  unfold clipEnds
  split <;> simp [dilateRoute]

private theorem clipEnds_zero (k : ℕ) (r : Route) : clipEnds k 0 r = dilateRoute k r := by
  unfold clipEnds
  split
  · rfl
  · apply List.ext_getElem
    · simp [dilateRoute]
    · intro i hi hj
      simp only [List.getElem_mapIdx, dilateRoute, List.getElem_map, cutPoint, zero_smul, add_zero]
      split_ifs <;> rfl

/-- Clipping commutes with translation when the shift is dilated with the route. -/
theorem clipEnds_translate (k radius : ℕ) (v : Point) (r : Route) :
    clipEnds k radius (translate v r) = translate (k • v) (clipEnds k radius r) := by
  apply List.ext_getElem
  · simp only [length_clipEnds, translate, List.length_map]
  intro i hi hj
  have shift (a b : Point) : cutPoint k radius (a + v) (b + v) = cutPoint k radius a b + k • v := by
    have hd : direction (a + v) (b + v) = direction a b := by simp [direction]
    simp only [cutPoint, hd, smul_add]
    exact add_right_comm _ _ _
  have optShift (a : Point) (j : ℕ) :
      ((r[j]?).map (· + v)).getD (a + v) = (r[j]?.getD a) + v := by
    cases r[j]? <;> rfl
  by_cases h : r.length < 2
  · simp only [clipEnds, translate, List.length_map, h, ↓reduceIte, dilateRoute,
      List.getElem_map, smul_add]
  · simp only [clipEnds, translate, List.length_map, h, ↓reduceIte, List.getElem_map,
      List.getElem_mapIdx, List.getElem?_map, optShift]
    split_ifs <;> simp only [shift, smul_add]

/-- The first and last points of a clipped route move along their outward rays. -/
theorem clipEnds_endpoints (k radius : ℕ) {r : Route} (hr : 2 ≤ r.length) :
    (clipEnds k radius r).head? = some (cutPoint k radius r[0] r[1]) ∧
      (clipEnds k radius r).getLast? =
        some (cutPoint k radius r[r.length - 1] r[r.length - 2]) := by
  have h0 : r.length - 1 ≠ 0 := by omega
  have h1 : r.length - 1 + 1 = r.length := by omega
  rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, length_clipEnds]
  simp only [clipEnds, not_lt.mpr hr, ↓reduceIte, List.getElem?_mapIdx,
    List.getElem?_eq_getElem (by omega : 0 < r.length),
    List.getElem?_eq_getElem (by omega : 1 < r.length),
    List.getElem?_eq_getElem (by omega : r.length - 1 < r.length),
    List.getElem?_eq_getElem (by omega : r.length - 2 < r.length),
    Option.map_some, Option.getD_some, h0, h1, true_and]

private theorem complexPoint_cutPoint {a b : Point} (hab : AxisAligned a b) {k radius : ℕ}
    (hk : 0 < k) : complexPoint (cutPoint k radius a b) =
      AffineMap.lineMap (complexPoint (k • a)) (complexPoint (k • b))
        ((radius : ℝ) / (k * length a b)) := by
  apply Complex.equivRealProdCLM.injective
  have hmap := AffineMap.apply_lineMap Complex.equivRealProdCLM.toLinearMap.toAffineMap
    (complexPoint (k • a)) (complexPoint (k • b)) ((radius : ℝ) / (k * length a b))
  change Complex.equivRealProdCLM
      (AffineMap.lineMap (complexPoint (k • a)) (complexPoint (k • b)) _) =
      AffineMap.lineMap (Complex.equivRealProdCLM (complexPoint (k • a)))
        (Complex.equivRealProdCLM (complexPoint (k • b))) _ at hmap
  rw [hmap, equivRealProd_complexPoint, equivRealProd_complexPoint, equivRealProd_complexPoint]
  rw [dilated_endpoint hab.1 k, realPoint_add]
  rw [cutPoint, realPoint_add, AffineMap.lineMap_apply_module', add_sub_cancel_left]
  simp only [realPoint_nsmul, smul_smul, Nat.cast_mul]
  have hlen : 0 < length a b := length_pos_of_axisAligned hab
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hlen' : (length a b : ℝ) ≠ 0 := by exact_mod_cast hlen.ne'
  rw [show (radius : ℝ) / (k * length a b) * (k * length a b) = radius by
    exact div_mul_cancel₀ _ (mul_ne_zero hk' hlen'), add_comm]

/-- The integer cuts agree with strictly ordered affine cuts in the dilated polygonal route.
With positive radius both original endpoints are removed. -/
theorem toPolygonalRoute_clipEnds {r : Route} (hr : 2 ≤ r.length) (ho : IsOrthogonal r)
    {k radius : ℕ} (hrad : 0 < radius) (hscale : 2 * radius < k) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧
      toPolygonalRoute (clipEnds k radius r) (by simpa [length_clipEnds] using hr) =
        (toPolygonalRoute (dilateRoute k r) (by simpa [dilateRoute] using hr)).cutEnds s t := by
  let a := r[0]
  let b := r[1]
  let c := r[r.length - 2]
  let d := r[r.length - 1]
  have hab : AxisAligned a b := ho (a, b) (List.getElem_mem_consecutivePairs r 0 (by omega))
  have hcIndex : r.length - 2 + 1 = r.length - 1 := by omega
  have hcd : AxisAligned c d := ho (c, d) (by
    have hget : r[r.length - 2 + 1] = d := getElem_congr rfl hcIndex (by omega)
    exact hget ▸ List.getElem_mem_consecutivePairs r (r.length - 2) (by omega))
  have hdc : AxisAligned d c := ⟨hcd.1.imp Eq.symm Eq.symm, hcd.2.symm⟩
  have limit {x y : Point} (hxy : AxisAligned x y) :
      0 < (radius : ℝ) / (k * length x y) ∧ (radius : ℝ) / (k * length x y) < 1 / 2 := by
    have hn : 0 < k * length x y := Nat.mul_pos (by omega) (length_pos_of_axisAligned hxy)
    have hn' : 0 < (k : ℝ) * length x y := by exact_mod_cast hn
    have hb : 2 * radius < k * length x y := hscale.trans_le (Nat.le_mul_of_pos_right _
      (length_pos_of_axisAligned hxy))
    refine ⟨div_pos (by exact_mod_cast hrad) hn', (div_lt_iff₀ hn').2 ?_⟩
    linarith [show 2 * (radius : ℝ) < (k : ℝ) * length x y by exact_mod_cast hb]
  let s := (radius : ℝ) / (k * length a b)
  let t := (radius : ℝ) / (k * length d c)
  have hs := limit hab
  have ht := limit hdc
  refine ⟨s, t, hs.1, ht.1, add_lt_add hs.2 ht.2 |>.trans_eq (by norm_num), ?_⟩
  simp only [toPolygonalRoute, Polygonal.Route.cutEnds, Polygonal.Route.segments]
  congr 1
  · simp only [length_clipEnds, dilateRoute, List.length_map]
  apply Function.hfunext (by simp [length_clipEnds, dilateRoute])
  intro i j hij
  have hval := (Fin.heq_ext_iff (by simp [length_clipEnds, dilateRoute])).mp hij
  have hj : j.val < r.length := by simpa [dilateRoute, Nat.sub_add_cancel hr] using j.isLt
  have he : ¬r.length < 2 := by omega
  apply heq_of_eq
  simp only [hval, clipEnds, he, ↓reduceIte, List.getElem_mapIdx, dilateRoute, List.length_map]
  have hlastIff : j.val = r.length - 2 + 1 ↔ j.val + 1 = r.length := by omega
  simp only [hlastIff]
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte, List.getElem?_eq_getElem (by omega : 1 < r.length),
      Option.getD_some, Polygonal.Route.eval]
    have hdil : 2 ≤ (dilateRoute k r).length := by simpa [dilateRoute] using hr
    change complexPoint (cutPoint k radius a b) =
      AffineMap.lineMap (complexPoint ((dilateRoute k r)[0]))
        (complexPoint ((dilateRoute k r)[1])) s
    simpa only [dilateRoute, List.getElem_map] using
        complexPoint_cutPoint hab (k := k) (radius := radius) (by omega)
  by_cases hlast : j.val + 1 = r.length
  · have hlast' : j.val = r.length - 1 := by omega
    have hn0 : r.length - 1 ≠ 0 := by omega
    have hn1 : r.length - 1 + 1 = r.length := by omega
    simp only [hlast', hn0, hn1, ↓reduceIte,
      List.getElem?_eq_getElem (by omega : r.length - 2 < r.length), Option.getD_some,
      Polygonal.Route.eval, List.getElem_map, Fin.val_castSucc, Fin.val_succ, Fin.val_last,
      List.length_map, AffineMap.lineMap_apply_one_sub]
    have hget : r[r.length - 2 + 1] = d := getElem_congr rfl hcIndex (by omega)
    rw [hget]
    exact complexPoint_cutPoint hdc (k := k) (radius := radius) (by omega)
  · simp only [h0, hlast, ↓reduceIte, List.getElem_map]

/-- Every point of a clipped route lies on the original dilated route. -/
theorem support_clipEnds_subset {r : Route} (ho : IsOrthogonal r)
    {k radius : ℕ} (hscale : 2 * radius < k) :
    support (clipEnds k radius r) ⊆ support (dilateRoute k r) := by
  by_cases hr : r.length < 2
  · simp only [clipEnds, hr, ↓reduceIte, Set.Subset.rfl]
  obtain rfl | hrad := Nat.eq_zero_or_pos radius
  · rw [clipEnds_zero]
  have hr : 2 ≤ r.length := by omega
  obtain ⟨s, t, hs, ht, hst, he⟩ := toPolygonalRoute_clipEnds hr ho hrad hscale
  intro p hp
  let q := Complex.equivRealProdCLM.symm p
  change Complex.equivRealProdCLM q ∈ support (dilateRoute k r)
  apply (mem_support_toPolygonalRoute _ (by simpa [dilateRoute] using hr) q).mp
  have hp' : Complex.equivRealProdCLM q ∈ support (clipEnds k radius r) := by simpa [q] using hp
  have hq := (mem_support_toPolygonalRoute _ (by simpa [length_clipEnds] using hr) q).mpr hp'
  rw [he] at hq
  exact Polygonal.Route.support_cutEnds_subset _ hs.le ht.le hst hq

/-- Positive clipping leaves a chain whose real position is determined by its point, even
if the original dilated route is a closed loop. -/
theorem position_eq_of_eval_clipEnds_eq {r : Route} (hr : 2 ≤ r.length) (ho : IsOrthogonal r)
    {k radius : ℕ} (hrad : 0 < radius) (hscale : 2 * radius < k)
    (hs : (toPolygonalRoute (dilateRoute k r) (by simpa [dilateRoute] using hr)).IsSimple) :
    let q := toPolygonalRoute (clipEnds k radius r) (by simpa [length_clipEnds] using hr)
    ∀ (i j : Fin q.segments) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      q.eval i s = q.eval j t → q.position i s = q.position j t := by
  dsimp only
  obtain ⟨s, t, hs', ht', hst, he⟩ := toPolygonalRoute_clipEnds hr ho hrad hscale
  rw [he]
  exact fun i j _ _ hu hv heq => hs.position_cutEnds_eq hs' ht'.le hst i j hu hv heq

/-- Positive clipping makes a scaled simple route simple with distinct ends, even when the
unclipped route was a closed loop. -/
theorem isSimple_and_start_ne_finish_clipEnds {r : Route} (hr : 2 ≤ r.length)
    (ho : IsOrthogonal r) {k radius : ℕ} (hrad : 0 < radius) (hscale : 2 * radius < k)
    (hs : (toPolygonalRoute (dilateRoute k r) (by simpa [dilateRoute] using hr)).IsSimple) :
    let q := toPolygonalRoute (clipEnds k radius r) (by simpa [length_clipEnds] using hr)
    q.IsSimple ∧ q.start ≠ q.finish := by
  let q := toPolygonalRoute (clipEnds k radius r) (by simpa [length_clipEnds] using hr)
  have hpos := position_eq_of_eval_clipEnds_eq hr ho hrad hscale hs
  refine ⟨fun _ _ _ _ ht hu heq => .inl (hpos _ _ _ _ ht hu heq), fun h => ?_⟩
  have hfinish : q.eval (Fin.last q.bends) 1 = q.finish := by rw [q.eval_one, Fin.succ_last]; rfl
  have heval : q.eval 0 0 = q.eval (Fin.last q.bends) 1 := by
    rw [q.eval_zero, hfinish]
    exact h
  have heq := hpos 0 (Fin.last q.bends) 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ heval
  have hzero : (0 : ℝ) = (q.bends : ℝ) + 1 := by
    simpa only [Polygonal.Route.position, Fin.val_zero, Fin.val_last, Nat.cast_zero, zero_add]
      using heq
  exact (show (0 : ℝ) < (q.bends : ℝ) + 1 by positivity).ne hzero

private theorem clipEnds_segment (k radius : ℕ) {r : Route} (j : ℕ) (hj : j + 1 < r.length) :
    (clipEnds k radius r)[j]'(by rw [length_clipEnds]; omega) =
        (if j = 0 then cutPoint k radius r[j] r[j + 1] else k • r[j]) ∧
    (clipEnds k radius r)[j + 1]'(by rw [length_clipEnds]; omega) =
        (if j + 2 = r.length then cutPoint k radius r[j + 1] r[j] else k • r[j + 1]) := by
  have hr : ¬r.length < 2 := by omega
  have hfirst : 1 < r.length := by omega
  have hnext : j + 1 ≠ 0 := by omega
  simp only [clipEnds, hr, ↓reduceIte, List.getElem_mapIdx, hnext]
  constructor
  · by_cases h : j = 0
    · subst j
      simp only [↓reduceIte, List.getElem?_eq_getElem hfirst, Option.getD_some]
    · have hlast : j + 1 ≠ r.length := by omega
      simp only [h, hlast, ↓reduceIte]
  · by_cases h : j + 2 = r.length
    · have hj' : r.length - 2 = j := by omega
      simp only [h, ↓reduceIte, hj', List.getElem?_eq_getElem (by omega : j < r.length),
        Option.getD_some]
    · simp only [h, ↓reduceIte]

private theorem cutPoint_reverse_eq_ray {a b : Point} (hab : AxisAligned a b) {k radius : ℕ}
    (hr : radius ≤ k * length a b) :
    cutPoint k radius b a = k • a + (k * length a b - radius) • direction a b := by
  have hdir : direction b a = -direction a b := by
    obtain ⟨x, y⟩ := a
    obtain ⟨u, v⟩ := b
    have hne := hab.2
    simp only [ne_eq, Prod.mk.injEq] at hne
    unfold direction
    split_ifs <;> simp <;> omega
  rw [cutPoint, dilated_endpoint hab.1 k, hdir, smul_neg, add_assoc,
    sub_nsmul (direction a b) hr]

private theorem cutPoints_ne {a b : Point} (hab : AxisAligned a b) {k radius : ℕ}
    (hscale : 2 * radius < k) : cutPoint k radius a b ≠ cutPoint k radius b a := by
  have hlen := Nat.le_mul_of_pos_right k (length_pos_of_axisAligned hab)
  rw [cutPoint_reverse_eq_ray hab (by omega), cutPoint]
  exact (nsmul_unit_injective (k • a) _ (direction_unit a b)).ne (by omega)

private theorem axisAligned_cut_both {a b : Point} (hab : AxisAligned a b) {k radius : ℕ}
    (hscale : 2 * radius < k) : AxisAligned (cutPoint k radius a b) (cutPoint k radius b a) := by
  have hscale' := ((axisAligned_nsmul_iff (by omega : k ≠ 0) a b).mpr hab).1
  have hrad : radius < k := by omega
  have hleft := (realPoint_mem_segment_iff hscale').mp (cutPoint_mem_segment hab hrad)
  have hreverse : AxisAligned b a := ⟨hab.1.imp Eq.symm Eq.symm, Ne.symm hab.2⟩
  have hright := (realPoint_mem_segment_iff hscale').mp
    (by rw [segment, _root_.segment_symm]; exact cutPoint_mem_segment hreverse hrad)
  refine ⟨?_, cutPoints_ne hab hscale⟩
  rcases hscale' with h | h
  · left
    omega
  · right
    omega

/-- Clipping an orthogonal route preserves proper axis alignment on every segment. -/
theorem isOrthogonal_clipEnds {r : Route} (ho : IsOrthogonal r)
    {k radius : ℕ} (hscale : 2 * radius < k) : IsOrthogonal (clipEnds k radius r) := by
  rintro ⟨x, y⟩ hxy
  obtain ⟨j, hj, rfl, rfl⟩ := List.mem_consecutivePairs_iff_exists_getElem.mp hxy
  rw [length_clipEnds] at hj
  obtain ⟨ha, hb⟩ := clipEnds_segment k radius j hj
  have hab := ho (r[j], r[j + 1]) (List.getElem_mem_consecutivePairs r j hj)
  have hba : AxisAligned r[j + 1] r[j] := ⟨hab.1.imp Eq.symm Eq.symm, hab.2.symm⟩
  have hd := (axisAligned_nsmul_iff (by omega : k ≠ 0) r[j] r[j + 1]).mpr hab
  have hrad : radius < k := by omega
  rw [ha, hb]
  split_ifs
  · exact axisAligned_cut_both hab hscale
  · exact axisAligned_cut_first hd.1 (cutPoint_mem_segment hab hrad)
      (cutPoint_ne_endpoint hab hrad)
  · have h := axisAligned_cut_first (hd.1.imp Eq.symm Eq.symm)
        (cutPoint_mem_segment hba hrad) (cutPoint_ne_endpoint hba hrad)
    exact ⟨h.1.imp Eq.symm Eq.symm, h.2.symm⟩
  · exact hd

/-- Clipping a simple dilated route removes each original endpoint from its real support. -/
theorem endpoint_notMem_support_clipEnds {r : Route} (hr : 2 ≤ r.length) (ho : IsOrthogonal r)
    {k radius : ℕ} (hrad : 0 < radius) (hscale : 2 * radius < k)
    (hs : (toPolygonalRoute (dilateRoute k r) (by simpa [dilateRoute] using hr)).IsSimple)
    (b : Bool) :
    Complex.equivRealProdCLM
        ((toPolygonalRoute (dilateRoute k r) (by simpa [dilateRoute] using hr)).endpoint b) ∉
      support (clipEnds k radius r) := by
  obtain ⟨s, t, hs', ht', hst, he⟩ := toPolygonalRoute_clipEnds hr ho hrad hscale
  intro hmem
  have h := (mem_support_toPolygonalRoute _ (by simpa [length_clipEnds] using hr) _).mpr hmem
  rw [he] at h
  exact hs.endpoint_notMem_cutEnds hs' ht' hst b h

private theorem clipEnds_segment_subset {r : Route} (ho : IsOrthogonal r) {k radius : ℕ}
    (hrad : radius < k) (i : ℕ) (hi : i + 1 < r.length) :
    segment ((clipEnds k radius r)[i]'(by rw [length_clipEnds]; omega))
        ((clipEnds k radius r)[i + 1]'(by rw [length_clipEnds]; omega)) ⊆
      segment (k • r[i]) (k • r[i + 1]) := by
  obtain ⟨ha, hb⟩ := clipEnds_segment k radius i hi
  have h := ho _ (List.getElem_mem_consecutivePairs r i hi)
  rw [ha, hb]
  apply (convex_segment (realPoint (k • r[i])) (realPoint (k • r[i + 1]))).segment_subset
  · split
    · exact cutPoint_mem_segment h hrad
    · exact left_mem_segment ℝ _ _
  · split
    · rw [_root_.segment_symm]
      exact cutPoint_mem_segment ⟨h.1.imp Eq.symm Eq.symm, h.2.symm⟩ hrad
    · exact right_mem_segment ℝ _ _

private theorem clipped_ray_box_contact {a b : Point} (hab : AxisAligned a b) {k radius : ℕ}
    (hscale : 2 * radius < k) {cutOpposite : Prop} [Decidable cutOpposite] {p : ℝ × ℝ}
    (hp : p ∈ segment (cutPoint k radius a b)
      (if cutOpposite then cutPoint k radius b a else k • b)) (hbox : inPointBox (k • a) radius p) :
    p = realPoint (cutPoint k radius a b) := by
  have hlen := Nat.le_mul_of_pos_right k (length_pos_of_axisAligned hab)
  split at hp
  · rw [cutPoint_reverse_eq_ray hab (by omega)] at hp
    exact ray_segment_box_contact (direction_unit a b) (by omega) hp hbox
  · rw [dilated_endpoint hab.1 k] at hp
    exact ray_segment_box_contact (direction_unit a b) (by omega) hp hbox

/-- A clipped route meets the box at an original endpoint only at its cut point. If the
original route was a loop, both cut points are allowed in the common box. -/
theorem clipEnds_endpointBox_contact {r : Route} (hr : 2 ≤ r.length) (ho : IsOrthogonal r)
    (hS : (toPolygonalRoute r hr).IsSimple) {k radius : ℕ}
    (hscale : 2 * radius < k) (b : Bool) {p : ℝ × ℝ} (hp : p ∈ support (clipEnds k radius r))
    (hbox : inPointBox (k • (if b then r[r.length - 1] else r[0])) radius p) :
    ∃ c : Bool, ∃ x, (if c then r[r.length - 1] else r[0]) = (if b then r[r.length - 1] else r[0]) ∧
      (if c then (clipEnds k radius r).getLast? else (clipEnds k radius r).head?) = some x ∧
      p = realPoint x := by
  have hclip : 2 ≤ (clipEnds k radius r).length := by rwa [length_clipEnds]
  obtain ⟨⟨x, y⟩, he, hp⟩ := mem_support_segment hclip hp
  obtain ⟨i, hi, rfl, rfl⟩ := List.mem_consecutivePairs_iff_exists_getElem.mp he
  rw [length_clipEnds] at hi
  have hA := ho _ (List.getElem_mem_consecutivePairs r i hi)
  have hrad : radius < k := by omega
  have hold := clipEnds_segment_subset ho hrad i hi hp
  rw [segment_nsmul] at hold
  obtain ⟨q, hq, heq⟩ := hold
  have hm := gridPoint_mem_segment_of_near hA.1 hq (near_of_scaled_box hrad (heq.symm ▸ hbox))
  let j : Fin (toPolygonalRoute r hr).segments := ⟨i, by change i < r.length - 2 + 1; omega⟩
  obtain ⟨ha, hb⟩ := clipEnds_segment k radius i hi
  rw [ha, hb] at hp
  obtain ⟨hhead, hlast⟩ := clipEnds_endpoints k radius hr
  rcases segment_index_of_endpoint_mem hS j b (by cases b <;> exact hm) with
    ⟨hfirst, hc⟩ | ⟨hfinal, hc⟩
  · have hi0 : i = 0 := congrArg Fin.val hfirst
    subst i
    simp only [↓reduceIte, zero_add] at hp
    exact ⟨false, _, hc.symm, hhead, clipped_ray_box_contact hA hscale hp (hc ▸ hbox)⟩
  · have hi' : i = r.length - 2 := congrArg Fin.val hfinal
    have hlastIndex : i + 2 = r.length := by omega
    have hx : r[i + 1] = r[r.length - 1] := getElem_congr rfl (by omega) (by omega)
    rw [ite_eq_left hlastIndex, segment, _root_.segment_symm] at hp
    have hbox' : inPointBox (k • r[i + 1]) radius p := by rwa [hx, ← hc]
    have hpoint := clipped_ray_box_contact ⟨hA.1.imp Eq.symm Eq.symm, hA.2.symm⟩ hscale hp hbox'
    rw [hx] at hpoint
    exact ⟨true, _, hc.symm, hlast, by simpa only [hi'] using hpoint⟩

end Cslib.Orthogonal
