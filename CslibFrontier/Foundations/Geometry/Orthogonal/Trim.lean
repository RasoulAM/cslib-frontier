/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal
public import CslibFrontier.Foundations.Geometry.Orthogonal.Subdivision
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fixed-distance cutting of dilated incidence routes

After dilation by `k`, every original proper integer segment has length at least `k`.
Consequently a fixed `radius < k` can be removed from the initial segment of every route.
The operation preserves the original list length, proper orthogonality, and continuous
simplicity, shrinks the dilated support, and removes exactly `radius` units of wire.

An orthogonal segment with integer endpoints that enters the open box of radius `1` about an
integer point must contain that integer point. In a simple route, only the initial segment can
contain its initial vertex. These facts supply uniform local isolation without searching for a
drawing-dependent real radius.

Positive integer dilation preserves continuous route supports, proper orthogonality, and
simplicity, multiplies Manhattan wire length, and preserves the number of listed segments.

Two proper integer segments leaving the same vertex in the same cardinal direction overlap
at a nonintegral real point. Thus incidence routes whose contacts are graph vertices must
have distinct directions at any common initial vertex, including parallel listed incidences.

Two simple orthogonal routes can be joined at a common endpoint when their full real supports
intersect only there. The joined route is again simple and orthogonal; existing subdivision
lemmas identify its support, final endpoint, segment list, and Manhattan wire length.

## Main definitions

* `cutPoint`: the point at a fixed distance along a dilated first segment.
* `cutStart`: dilate a route and remove a fixed initial distance.
* `nearGridPoint`: the open box of radius `1` about an integer point, an open square of side `2`.
* `dilateRoute`: multiply every integer coordinate by a natural factor.

## Main results

* `isOrthogonal_cutStart`, `isSimple_cutStart`, `support_cutStart_subset`.
* `length_cutStart`, `wireLength_cutStart`.
* `gridPoint_mem_segment_of_near`, `gridPoint_mem_support_of_near`.
* `segment_eq_first_of_head_mem`, `mem_first_segment_of_near_head`.
* `support_dilateRoute`, `isOrthogonal_dilateRoute_iff`, `isSimple_dilateRoute_iff`.
* `wireLength_dilateRoute`, `consecutivePairs_length_dilateRoute`.
* `nonGrid_contact_of_direction_eq`: a common direction forces a nonintegral intersection.
* `direction_ne_of_grid_contacts`: endpoint-only geometric contacts imply distinct exits.
* `head_mem_segment_endpoint`, `last_mem_segment_endpoint`: an endpoint of a simple route
  can occur on a segment only as a segment endpoint.
* `isOrthogonal_join`, `isSimple_join`: geometric correctness of endpoint gluing.

## References

The integer-grid endpoint refinement and proofs are original.
These integer-grid separation observations and proofs are original.
These elementary affine-coordinate lemmas and proofs are original.
The elementary cardinal-ray separation and proofs are original.
These finite polygonal-route gluing lemmas and proofs are original.
-/

@[expose] public section

namespace Cslib.Orthogonal


/-- The open box of radius `1` about an integer grid point: an open square of side `2`. -/
def nearGridPoint (c : Point) (p : ℝ × ℝ) : Prop :=
  (c.1 : ℝ) - 1 < p.1 ∧ p.1 < (c.1 : ℝ) + 1 ∧
    (c.2 : ℝ) - 1 < p.2 ∧ p.2 < (c.2 : ℝ) + 1

private theorem int_between_of_near {a b c : ℤ} {x : ℝ}
    (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ))
    (hc : (c : ℝ) - 1 < x ∧ x < (c : ℝ) + 1) : a ≤ c ∧ c ≤ b := by
  constructor
  · by_contra h
    have h' : c + 1 ≤ a := by omega
    cast_linarith [h', hc.2]
  · by_contra h
    have h' : b ≤ c - 1 := by omega
    cast_linarith [h', hc.1]

/-- Distinct grid points are not within the open box of radius `1` about one another. -/
theorem eq_of_nearGridPoint {a c : Point} (h : nearGridPoint c (realPoint a)) : a = c := by
  have hx := int_between_of_near (a := a.1) (b := a.1) le_rfl le_rfl ⟨h.1, h.2.1⟩
  have hy := int_between_of_near (a := a.2) (b := a.2) le_rfl le_rfl ⟨h.2.2.1, h.2.2.2⟩
  exact Prod.ext (le_antisymm hx.1 hx.2) (le_antisymm hy.1 hy.2)

/-- Entering the open box of radius `1` about a grid point forces an integer orthogonal segment
to contain that grid point. The statement concerns all real points of the segment. -/
theorem gridPoint_mem_segment_of_near {a b c : Point} (hab : a.1 = b.1 ∨ a.2 = b.2)
    {p : ℝ × ℝ} (hp : p ∈ segment a b) (hc : nearGridPoint c p) :
    realPoint c ∈ segment a b := by
  have hb := mem_segment_bounds hp
  have hx := int_between_of_near (a := min a.1 b.1) (b := max a.1 b.1)
    (by simpa only [Int.cast_min] using hb.1.1) (by simpa only [Int.cast_max] using hb.1.2)
    ⟨hc.1, hc.2.1⟩
  have hy := int_between_of_near (a := min a.2 b.2) (b := max a.2 b.2)
    (by simpa only [Int.cast_min] using hb.2.1) (by simpa only [Int.cast_max] using hb.2.2)
    ⟨hc.2.2.1, hc.2.2.2⟩
  exact (realPoint_mem_segment_iff hab).2 ⟨hx.1, hx.2, hy.1, hy.2⟩

/-- A nonincident integer vertex has a whole open box of radius `1` disjoint from an orthogonal
route. -/
theorem gridPoint_mem_support_of_near {r : Route} (hr : IsOrthogonal r)
    {c : Point} {p : ℝ × ℝ} (hp : p ∈ support r) (hc : nearGridPoint c p) :
    realPoint c ∈ support r := by
  rcases hp with ⟨a, ha, rfl⟩ | ⟨e, he, hp⟩
  · exact Or.inl ⟨a, ha, congrArg realPoint (eq_of_nearGridPoint hc).symm⟩
  · exact Or.inr ⟨e, he, gridPoint_mem_segment_of_near (hr e he).1 hp hc⟩

/-- In a simple route, the initial grid vertex lies on no segment other than the first. -/
theorem segment_eq_first_of_head_mem {a b : Point} {r : Route}
    (hr : IsSimple (a :: b :: r)) {e : Point × Point}
    (he : e ∈ (a :: b :: r).consecutivePairs) (ha : realPoint a ∈ segment e.1 e.2) :
    e = (a, b) := by
  by_contra hne
  have he' : e ∈ (b :: r).consecutivePairs := by
    simpa only [List.consecutivePairs, List.tail_cons, List.zip_cons_cons, List.mem_cons,
      hne, false_or] using he
  have hh := (hr.2 e he (a, b) (by simp [List.consecutivePairs]) hne _ ha
    (_root_.left_mem_segment ℝ _ _)).1
  have hnot := (List.nodup_cons.mp hr.1).1
  have hep := List.of_mem_zip he'
  exact hh.elim (fun h => hnot (realPoint_injective h ▸ hep.1))
    (fun h => hnot (realPoint_injective h ▸ List.mem_of_mem_tail hep.2))

/-- The open box of radius `1` about the initial vertex of a simple orthogonal route meets only
the route's first segment. -/
theorem mem_first_segment_of_near_head {a b : Point} {r : Route}
    (ho : IsOrthogonal (a :: b :: r)) (hs : IsSimple (a :: b :: r))
    {p : ℝ × ℝ} (hp : p ∈ support (a :: b :: r)) (ha : nearGridPoint a p) :
    p ∈ segment a b := by
  rcases hp with ⟨q, hq, rfl⟩ | ⟨e, he, hp⟩
  · obtain rfl := eq_of_nearGridPoint ha
    exact _root_.left_mem_segment ℝ _ _
  · have hea := gridPoint_mem_segment_of_near (ho e he).1 hp ha
    obtain rfl := segment_eq_first_of_head_mem hs he hea
    exact hp

/-- The tail of a simple proper orthogonal route avoids the entire open box of radius `1` about
the route's initial grid vertex. -/
theorem not_near_head_tail {a b : Point} {r : Route}
    (ho : IsOrthogonal (a :: b :: r)) (hs : IsSimple (a :: b :: r))
    {p : ℝ × ℝ} (hp : p ∈ support (b :: r)) : ¬ nearGridPoint a p := by
  intro hn
  have ha := gridPoint_mem_support_of_near ho.of_cons hp hn
  have hab : a = b := realPoint_injective
    (first_segment_tail_contact hs (_root_.left_mem_segment ℝ _ _) ha)
  exact (ho (a, b) (by simp [List.consecutivePairs])).2 hab

/-- Cutting the first segment at one of its grid points preserves proper axis alignment
provided the new segment has not collapsed. -/
theorem axisAligned_cut_first {a b c : Point} (hab : a.1 = b.1 ∨ a.2 = b.2)
    (hc : realPoint c ∈ segment a b) (hcb : c ≠ b) : AxisAligned c b := by
  have hb := (realPoint_mem_segment_iff hab).1 hc
  refine ⟨?_, hcb⟩
  rcases hab with hab | hab
  · left
    omega
  · right
    omega

/-- Removing an initial portion of the first segment only shrinks a route's real support. -/
theorem support_cut_first_subset {a b c : Point} {r : Route}
    (hc : realPoint c ∈ segment a b) : support (c :: b :: r) ⊆ support (a :: b :: r) := by
  rw [support_cons_cons, support_cons_cons]
  exact Set.union_subset_union_left _
    ((convex_segment (realPoint a) (realPoint b)).segment_subset hc
      (_root_.right_mem_segment ℝ _ _))

/-- Endpoint cutting preserves a route's orthogonality. -/
theorem isOrthogonal_cut_first {a b c : Point} {r : Route}
    (hr : IsOrthogonal (a :: b :: r)) (hc : realPoint c ∈ segment a b) (hcb : c ≠ b) :
    IsOrthogonal (c :: b :: r) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact axisAligned_cut_first (hr (a, b) (by simp [List.consecutivePairs])).1 hc hcb
  · exact hr.of_cons e he

/-- Moving the initial endpoint forward within its first segment preserves continuous
simplicity. No repeated point or contact with a later segment is introduced. -/
theorem isSimple_cut_first {a b c : Point} {r : Route}
    (hr : IsSimple (a :: b :: r)) (hc : realPoint c ∈ segment a b) (hcb : c ≠ b) :
    IsSimple (c :: b :: r) := by
  have hsub : segment c b ⊆ segment a b :=
    (convex_segment (realPoint a) (realPoint b)).segment_subset hc (_root_.right_mem_segment ℝ _ _)
  have hnot : c ∉ b :: r := fun hm =>
    hcb (realPoint_injective (first_segment_tail_contact hr hc (Or.inl ⟨c, hm, rfl⟩)))
  have hcontact (e : Point × Point) (he : e ∈ (b :: r).consecutivePairs) :
      EndpointContacts c b e.1 e.2 := fun p hp hq =>
    ⟨Or.inr (first_segment_tail_contact hr (hsub hp) (Or.inr ⟨e, he, hq⟩)),
      (hr.2 (a, b) (by simp [List.consecutivePairs]) e (List.mem_cons_of_mem _ he)
        (fun h => (List.nodup_cons.mp hr.1).1 (by simpa only [← h] using (List.of_mem_zip he).1))
        p (hsub hp) hq).2⟩
  refine ⟨List.nodup_cons.mpr ⟨hnot, hr.1.tail⟩, fun e he f hf hneq => ?_⟩
  rcases List.mem_cons.mp he with rfl | he <;> rcases List.mem_cons.mp hf with rfl | hf
  · exact absurd rfl hneq
  · exact hcontact f hf
  · exact (hcontact e he).symm
  · exact hr.of_cons.2 e he f hf hneq

/-- Manhattan length is additive when a grid point lies on an orthogonal segment. -/
theorem length_add_cut_first {a b c : Point} (hab : a.1 = b.1 ∨ a.2 = b.2)
    (hc : realPoint c ∈ segment a b) : length a c + length c b = length a b := by
  have h := (realPoint_mem_segment_iff hab).1 hc
  simp only [length]
  omega

/-- Endpoint cutting subtracts exactly the removed Manhattan length. -/
theorem wireLength_cut_first {a b c : Point} {r : Route}
    (hab : a.1 = b.1 ∨ a.2 = b.2) (hc : realPoint c ∈ segment a b) :
    wireLength (c :: b :: r) + length a c = wireLength (a :: b :: r) := by
  have h := length_add_cut_first hab hc
  simp only [wireLength, List.consecutivePairs, List.tail_cons, List.zip_cons_cons,
    List.map_cons, List.sum_cons]
  omega

end Cslib.Orthogonal

/-! ### Integer dilation of orthogonal drawings -/

namespace Cslib.Orthogonal


/-- Dilate each listed integer point by the same natural factor. -/
def dilateRoute (k : ℕ) (r : Route) : Route := r.map (k • ·)

/-- Integer dilation commutes with inclusion into the real plane. -/
theorem realPoint_nsmul (k : ℕ) (p : Point) :
    realPoint (k • p) = (k : ℝ) • realPoint p := by
  rcases p with ⟨px, py⟩
  ext <;> simp [realPoint, Prod.smul_mk]

/-- Positive integer dilation is injective on grid points. -/
theorem nsmul_point_injective {k : ℕ} (hk : k ≠ 0) :
    Function.Injective (fun p : Point => k • p) := by
  rintro ⟨ax, ay⟩ ⟨bx, by'⟩ h
  have hk' : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simp only [Prod.smul_mk, Int.nsmul_eq_mul, Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ hk' h.1) (mul_left_cancel₀ hk' h.2)

/-- The segment between dilated endpoints is the dilation of the original real segment. -/
theorem segment_nsmul (k : ℕ) (a b : Point) :
    segment (k • a) (k • b) = (fun p : ℝ × ℝ => (k : ℝ) • p) '' segment a b := by
  have h := image_segment ℝ ((k : ℝ) • AffineMap.id ℝ (ℝ × ℝ))
    (realPoint a) (realPoint b)
  change (fun p : ℝ × ℝ => (k : ℝ) • p) '' _root_.segment ℝ (realPoint a) (realPoint b) =
    _root_.segment ℝ ((k : ℝ) • realPoint a) ((k : ℝ) • realPoint b) at h
  simpa only [Orthogonal.segment, realPoint_nsmul] using h.symm

/-- Membership in a dilated segment is exactly dilated membership. -/
theorem mem_segment_nsmul_iff {k : ℕ} (hk : k ≠ 0) (a b : Point) (p : ℝ × ℝ) :
    (k : ℝ) • p ∈ segment (k • a) (k • b) ↔ p ∈ segment a b := by
  rw [segment_nsmul]
  exact (smul_right_injective (ℝ × ℝ) (Nat.cast_ne_zero.mpr hk)).mem_set_image

/-- Dilation maps the consecutive segments in their unchanged order. -/
theorem consecutivePairs_dilateRoute (k : ℕ) (r : Route) :
    (dilateRoute k r).consecutivePairs =
      r.consecutivePairs.map (fun e => (k • e.1, k • e.2)) :=
  List.consecutivePairs_map (k • ·) r

/-- Dilation leaves the number of listed segments unchanged. -/
theorem consecutivePairs_length_dilateRoute (k : ℕ) (r : Route) :
    (dilateRoute k r).consecutivePairs.length = r.consecutivePairs.length := by
  rw [consecutivePairs_dilateRoute, List.length_map]

/-- Dilation maps the entire real polygonal support, including singleton routes. -/
theorem support_dilateRoute (k : ℕ) (r : Route) :
    support (dilateRoute k r) = (fun p : ℝ × ℝ => (k : ℝ) • p) '' support r := by
  ext p
  simp only [support, Set.mem_ofPred_eq, consecutivePairs_dilateRoute]
  simp only [dilateRoute, List.mem_map, Set.mem_image]
  constructor
  · rintro (⟨_, ⟨a, ha, rfl⟩, rfl⟩ | ⟨_, ⟨e, he, rfl⟩, hp⟩)
    · exact ⟨realPoint a, Or.inl ⟨a, ha, rfl⟩, (realPoint_nsmul k a).symm⟩
    · obtain ⟨q, hq, rfl⟩ := (segment_nsmul k e.1 e.2) ▸ hp
      exact ⟨q, Or.inr ⟨e, he, hq⟩, rfl⟩
  · rintro ⟨q, ⟨a, ha, rfl⟩ | ⟨e, he, hq⟩, rfl⟩
    · exact Or.inl ⟨k • a, ⟨a, ha, rfl⟩, (realPoint_nsmul k a).symm⟩
    · exact Or.inr ⟨(k • e.1, k • e.2), ⟨e, he, rfl⟩,
        (segment_nsmul k e.1 e.2) ▸ Set.mem_image_of_mem _ hq⟩

/-- Proper axis alignment is invariant under positive integer dilation. -/
theorem axisAligned_nsmul_iff {k : ℕ} (hk : k ≠ 0) (a b : Point) :
    AxisAligned (k • a) (k • b) ↔ AxisAligned a b := by
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by'⟩
  simp only [AxisAligned, Prod.smul_mk, Int.nsmul_eq_mul,
    mul_right_inj' (Nat.cast_ne_zero.mpr hk : (k : ℤ) ≠ 0), Prod.mk.injEq, ne_eq]

/-- Proper orthogonality is invariant under positive integer dilation. -/
theorem isOrthogonal_dilateRoute_iff {k : ℕ} (hk : k ≠ 0) (r : Route) :
    IsOrthogonal (dilateRoute k r) ↔ IsOrthogonal r := by
  simp only [IsOrthogonal, consecutivePairs_dilateRoute, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, axisAligned_nsmul_iff hk]

/-- Every Manhattan segment length is multiplied by the dilation factor. -/
theorem length_nsmul (k : ℕ) (a b : Point) :
    length (k • a) (k • b) = k * length a b := by
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by'⟩
  simp [length, Prod.smul_mk, ← mul_sub, Int.natAbs_mul, Nat.mul_add]

/-- Total Manhattan wire length is multiplied by the dilation factor. -/
theorem wireLength_dilateRoute (k : ℕ) (r : Route) :
    wireLength (dilateRoute k r) = k * wireLength r := by
  simp only [wireLength, consecutivePairs_dilateRoute, List.map_map, Function.comp_def,
    length_nsmul, List.sum_map_mul_left]

/-- Endpoint-only segment contacts are invariant under positive integer dilation. -/
theorem endpointContacts_nsmul_iff {k : ℕ} (hk : k ≠ 0) (a b c d : Point) :
    EndpointContacts (k • a) (k • b) (k • c) (k • d) ↔ EndpointContacts a b c d := by
  have hinj := smul_right_injective (ℝ × ℝ) (Nat.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0)
  refine ⟨fun h p hp hq => ?_, fun h p hp hq => ?_⟩
  · have hh := h ((k : ℝ) • p) ((mem_segment_nsmul_iff hk a b p).2 hp)
      ((mem_segment_nsmul_iff hk c d p).2 hq)
    simp only [realPoint_nsmul, hinj.eq_iff] at hh
    exact hh
  · obtain ⟨q, hqa, rfl⟩ := (segment_nsmul k a b) ▸ hp
    have hh := h q hqa ((mem_segment_nsmul_iff hk c d q).1 hq)
    simp only [realPoint_nsmul, hinj.eq_iff]
    exact hh

/-- Continuous simplicity is invariant under positive integer dilation. -/
theorem isSimple_dilateRoute_iff {k : ℕ} (hk : k ≠ 0) (r : Route) :
    IsSimple (dilateRoute k r) ↔ IsSimple r := by
  simp only [IsSimple, consecutivePairs_dilateRoute]
  simp only [dilateRoute, List.nodup_map_iff (nsmul_point_injective hk), List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, endpointContacts_nsmul_iff hk]
  simp only [ne_eq, Prod.mk.injEq, (nsmul_point_injective hk).eq_iff, ← Prod.ext_iff]

end Cslib.Orthogonal

/-! ### Fixed-distance cutting of dilated incidence routes -/

namespace Cslib.Orthogonal


/-- A point at a fixed distance along a dilated segment's cardinal direction. -/
def cutPoint (k radius : ℕ) (a b : Point) : Point :=
  k • a + radius • direction a b

/-- Dilate a route and cut a fixed length from its first segment. Degenerate input lists
are merely dilated; geometric correctness is stated for proper routes of length at least two. -/
def cutStart (k radius : ℕ) : Route → Route
  | a :: b :: r => cutPoint k radius a b :: k • b :: dilateRoute k r
  | r => dilateRoute k r

/-- A proper integer segment has positive Manhattan length. -/
theorem length_pos_of_axisAligned {a b : Point} (hab : AxisAligned a b) :
    0 < length a b := by
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by'⟩
  have := hab.2
  simp only [length, ne_eq, Prod.mk.injEq] at this ⊢; omega

/-- Multiples along a cardinal ray have their expected Manhattan distances. -/
theorem length_add_nsmul_unit (a d : Point) (n : ℕ) (hd : UnitVector d) :
    length a (a + n • d) = n := by
  rcases a with ⟨ax, ay⟩
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp [length, Prod.smul_mk]

/-- Distinct natural distances specify distinct points along a cardinal ray. -/
theorem nsmul_unit_injective (a d : Point) (hd : UnitVector d) :
    Function.Injective (fun n : ℕ => a + n • d) := fun i j hij =>
  (length_add_nsmul_unit a d i hd).symm.trans
    ((congrArg (length a) hij).trans (length_add_nsmul_unit a d j hd))

/-- Dilation scales the endpoint's distance along its axis-aligned ray by the same factor. -/
theorem dilated_endpoint {a b : Point} (hab : a.1 = b.1 ∨ a.2 = b.2) (k : ℕ) :
    k • b = k • a + (k * length a b) • direction a b := by
  calc
    k • b = k • (a + length a b • direction a b) :=
      congrArg (k • ·) (add_length_direction hab).symm
    _ = k • a + (k * length a b) • direction a b := by rw [smul_add, smul_smul]

/-- A cut shorter than the dilation factor lies on every dilated proper first segment. -/
theorem cutPoint_mem_segment {a b : Point} (hab : AxisAligned a b)
    {k radius : ℕ} (hr : radius < k) :
    realPoint (cutPoint k radius a b) ∈ segment (k • a) (k • b) := by
  have hrad : radius < k * length a b := by nlinarith [length_pos_of_axisAligned hab]
  have hm : cutPoint k radius a b ∈ walk (k • a) (direction a b) (k * length a b) := by
    rw [walk_eq_map_range]
    exact List.mem_map.mpr ⟨radius, List.mem_range.mpr (by omega), rfl⟩
  rw [dilated_endpoint hab.1, ← support_walk _ _ _ (direction_unit a b)]
  exact Or.inl ⟨_, hm, rfl⟩

/-- A short cut never reaches the other endpoint of a proper dilated first segment. -/
theorem cutPoint_ne_endpoint {a b : Point} (hab : AxisAligned a b)
    {k radius : ℕ} (hr : radius < k) : cutPoint k radius a b ≠ k • b := fun h => by
  have := nsmul_unit_injective (k • a) (direction a b) (direction_unit a b)
    (dilated_endpoint hab.1 k ▸ h)
  nlinarith [length_pos_of_axisAligned hab]

/-- Cutting never changes the number of listed route points. -/
theorem length_cutStart (k radius : ℕ) (r : Route) : (cutStart k radius r).length = r.length := by
  rcases r with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [cutStart, dilateRoute]

/-- Cutting never changes the number of listed segments. -/
theorem consecutivePairs_length_cutStart (k radius : ℕ) (r : Route) :
    (cutStart k radius r).consecutivePairs.length = r.consecutivePairs.length := by
  simp only [List.length_consecutivePairs, length_cutStart]

/-- A route property preserved by dilation and by shortening a first segment from its start is
preserved by the fixed cut of an orthogonal route. -/
private theorem cutStart_of_cut_first {P : Route → Prop} {k radius : ℕ} (hr : radius < k)
    (hdil : ∀ r, P r → P (dilateRoute k r))
    (hcut : ∀ {a b c : Point} {r : Route}, P (a :: b :: r) → realPoint c ∈ segment a b →
      c ≠ b → P (c :: b :: r))
    {r : Route} (ho : IsOrthogonal r) (hP : P r) : P (cutStart k radius r) := by
  rcases r with _ | ⟨a, _ | ⟨b, r⟩⟩
  · exact hdil [] hP
  · exact hdil [a] hP
  · have hab := ho (a, b) (by simp [List.consecutivePairs])
    exact hcut (hdil _ hP) (cutPoint_mem_segment hab hr) (cutPoint_ne_endpoint hab hr)

/-- The fixed cut preserves proper orthogonality. -/
theorem isOrthogonal_cutStart {r : Route} (ho : IsOrthogonal r)
    {k radius : ℕ} (hr : radius < k) : IsOrthogonal (cutStart k radius r) :=
  cutStart_of_cut_first hr (fun r => (isOrthogonal_dilateRoute_iff (by omega) r).2)
    isOrthogonal_cut_first ho ho

/-- The fixed cut preserves continuous route simplicity. -/
theorem isSimple_cutStart {r : Route} (ho : IsOrthogonal r) (hs : IsSimple r)
    {k radius : ℕ} (hr : radius < k) : IsSimple (cutStart k radius r) :=
  cutStart_of_cut_first hr (fun r => (isSimple_dilateRoute_iff (by omega) r).2)
    isSimple_cut_first ho hs

/-- Every point of the cut route still belongs to the original dilated route. -/
theorem support_cutStart_subset {r : Route} (ho : IsOrthogonal r)
    {k radius : ℕ} (hr : radius < k) :
    support (cutStart k radius r) ⊆ support (dilateRoute k r) := by
  rcases r with _ | ⟨a, _ | ⟨b, r⟩⟩
  · exact Set.Subset.rfl
  · exact Set.Subset.rfl
  · exact support_cut_first_subset
      (cutPoint_mem_segment (ho (a, b) (by simp [List.consecutivePairs])) hr)

/-- The removed initial segment has precisely the chosen radius. -/
theorem length_cutPoint (k radius : ℕ) (a b : Point) :
    length (k • a) (cutPoint k radius a b) = radius :=
  length_add_nsmul_unit _ _ _ (direction_unit a b)

/-- A proper route loses exactly the chosen radius from its dilated wire length. -/
theorem wireLength_cutStart {r : Route} (ho : IsOrthogonal r) (hlen : 2 ≤ r.length)
    {k radius : ℕ} (hr : radius < k) :
    wireLength (cutStart k radius r) + radius = k * wireLength r := by
  rcases r with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp at hlen
  · simp at hlen
  · have hab := ho (a, b) (by simp [List.consecutivePairs])
    have ha' := ((axisAligned_nsmul_iff (by omega : k ≠ 0) a b).2 hab).1
    simpa only [length_cutPoint, ← wireLength_dilateRoute, cutStart, dilateRoute, List.map_cons]
      using wireLength_cut_first (r := dilateRoute k r) ha' (cutPoint_mem_segment hab hr)

/-- A closed real square centered on an integer grid point. -/
def inPointBox (a : Point) (radius : ℕ) (p : ℝ × ℝ) : Prop :=
  (a.1 : ℝ) - radius ≤ p.1 ∧ p.1 ≤ (a.1 : ℝ) + radius ∧
    (a.2 : ℝ) - radius ≤ p.2 ∧ p.2 ≤ (a.2 : ℝ) + radius

/-- A common translation preserves membership in a closed local square. -/
theorem inPointBox_translate_iff (c v : Point) (radius : ℕ) (p : ℝ × ℝ) :
    inPointBox (c + v) radius (p + realPoint v) ↔ inPointBox c radius p := by
  simp only [inPointBox, Prod.fst_add, Prod.snd_add, realPoint, Int.cast_add]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)) <;> constructor <;> intro <;> linarith

/-- The part of a cardinal ray beyond a box of the given radius meets the box at the cut. -/
theorem ray_segment_box_contact {a d : Point} (hd : UnitVector d)
    {radius n : ℕ} (hr : radius ≤ n) {p : ℝ × ℝ}
    (hp : p ∈ segment (a + radius • d) (a + n • d)) (hb : inPointBox a radius p) :
    p = realPoint (a + radius • d) := by
  have hr' : (radius : ℝ) ≤ n := mod_cast hr
  have hp' := mem_segment_bounds hp
  rcases a with ⟨ax, ay⟩
  rcases hd with rfl | rfl | rfl | rfl
  all_goals
    simp only [Prod.smul_mk, Int.nsmul_eq_mul, Prod.mk_add_mk, Int.cast_add, Int.cast_natCast,
      Int.cast_neg, mul_one, mul_zero, mul_neg_one, add_zero, Set.mem_uIcc] at hp'
    rcases hp' with ⟨hx | hx, hy | hy⟩ <;> apply Prod.ext <;>
      simp only [realPoint, Prod.smul_mk, Int.nsmul_eq_mul, Prod.mk_add_mk, Int.cast_add,
        Int.cast_natCast, Int.cast_neg, mul_one, mul_zero, mul_neg_one, add_zero] <;>
      simp only [inPointBox] at hb <;> linarith

/-- A box smaller than the integer dilation factor lies within the original open unit box
after dividing by that factor. -/
theorem near_of_scaled_box {a : Point} {q : ℝ × ℝ} {k radius : ℕ}
    (hr : radius < k) (hb : inPointBox (k • a) radius ((k : ℝ) • q)) :
    nearGridPoint a q := by
  have hr' : (radius : ℝ) < k := mod_cast hr
  have hk : 0 < (k : ℝ) := mod_cast (Nat.zero_le radius).trans_lt hr
  simp only [inPointBox, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.nsmul_eq_mul,
    Int.cast_mul, Int.cast_natCast] at hb
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The trimmed exterior route meets the closed local clause box only at its designated
cut port. This controls all real points of the route. -/
theorem cutStart_box_contact {a b : Point} {r : Route}
    (ho : IsOrthogonal (a :: b :: r)) (hs : IsSimple (a :: b :: r))
    {k radius : ℕ} (hr : radius < k) {p : ℝ × ℝ}
    (hp : p ∈ support (cutStart k radius (a :: b :: r)))
    (hb : inPointBox (k • a) radius p) : p = realPoint (cutPoint k radius a b) := by
  have hab := ho (a, b) (by simp [List.consecutivePairs])
  have hrad : radius ≤ k * length a b := by nlinarith [length_pos_of_axisAligned hab]
  rw [cutStart, support_cons_cons] at hp
  rcases hp with hp | hp
  · exact ray_segment_box_contact (direction_unit a b) hrad (dilated_endpoint hab.1 k ▸ hp) hb
  · change p ∈ support (dilateRoute k (b :: r)) at hp
    rw [support_dilateRoute] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (not_near_head_tail ho hs hq (near_of_scaled_box hr hb)).elim

/-- Closed local boxes about distinct integer source vertices cannot meet when the
dilation factor is larger than twice their radius. -/
theorem eq_of_inPointBoxes {a b : Point} {k radius : ℕ} (hr : 2 * radius < k)
    {p : ℝ × ℝ} (ha : inPointBox (k • a) radius p) (hb : inPointBox (k • b) radius p) :
    a = b := by
  -- One coordinate at a time: two `radius`-intervals about distinct multiples of `k` are disjoint.
  have hcoord {u v : ℤ} {q : ℝ} (hu₁ : (k : ℝ) * u - radius ≤ q) (hu₂ : q ≤ (k : ℝ) * u + radius)
      (hv₁ : (k : ℝ) * v - radius ≤ q) (hv₂ : q ≤ (k : ℝ) * v + radius) : u = v := by
    by_contra h
    rcases lt_or_gt_of_ne h with hd | hd
    · have : (u : ℝ) + 1 ≤ v := mod_cast hd
      cast_nlinarith [hr]
    · have : (v : ℝ) + 1 ≤ u := mod_cast hd
      cast_nlinarith
  simp only [inPointBox, Prod.smul_fst, Prod.smul_snd, Int.nsmul_eq_mul, Int.cast_mul,
    Int.cast_natCast] at ha hb
  exact Prod.ext (hcoord ha.1 ha.2.1 hb.1 hb.2.1) (hcoord ha.2.2.1 ha.2.2.2 hb.2.2.1 hb.2.2.2)

/-- Distinct source vertices have disjoint closed local boxes under a sufficiently large
integer dilation. -/
theorem pointBoxes_disjoint {a b : Point} (hab : a ≠ b) {k radius : ℕ}
    (hr : 2 * radius < k) :
    Disjoint {p | inPointBox (k • a) radius p} {p | inPointBox (k • b) radius p} := by
  rw [Set.disjoint_left]
  exact fun _ ha hb => hab (eq_of_inPointBoxes hr ha hb)

end Cslib.Orthogonal

/-! ### Distinct exit directions at orthogonal drawing vertices -/

namespace Cslib.Orthogonal


private theorem cutPoint_two_one_ne_even (a b v : Point) : cutPoint 2 1 a b ≠ 2 • v := by
  rcases a with ⟨ax, ay⟩
  rcases v with ⟨vx, vy⟩
  intro h
  rcases direction_unit (ax, ay) b with hd | hd | hd | hd <;>
    simp only [cutPoint, hd, one_smul, Prod.smul_mk, Int.nsmul_eq_mul,
      Prod.mk_add_mk, Prod.mk.injEq] at h <;> omega

/-- Equal cardinal directions force a common point that is not an integer grid point. -/
theorem nonGrid_contact_of_direction_eq {a b c : Point}
    (hab : AxisAligned a b) (hac : AxisAligned a c) (hd : direction a b = direction a c) :
    ∃ p ∈ segment a b, p ∈ segment a c ∧ ∀ v : Point, p ≠ realPoint v := by
  let q := cutPoint 2 1 a b
  let p : ℝ × ℝ := (1 / 2 : ℝ) • realPoint q
  have he : (2 : ℝ) • p = realPoint q := by
    dsimp only [p]
    rw [smul_smul]
    norm_num
  have hp_mem {x : Point} (hx : AxisAligned a x) (hdx : direction a b = direction a x) :
      p ∈ segment a x :=
    (mem_segment_nsmul_iff (by decide : 2 ≠ 0) a x p).1
      (by simpa only [Nat.cast_ofNat, he, q, cutPoint, hdx] using
        cutPoint_mem_segment hx (by decide))
  refine ⟨p, hp_mem hab rfl, hp_mem hac hd, fun v hv =>
    cutPoint_two_one_ne_even a b v (realPoint_injective ?_)⟩
  rw [← he, hv, realPoint_nsmul]; norm_num

/-- If common segment points must be integer graph vertices, two incidences cannot leave
their shared initial vertex in the same direction. -/
theorem direction_ne_of_grid_contacts {a b c : Point}
    (hab : AxisAligned a b) (hac : AxisAligned a c)
    (hc : ∀ p ∈ segment a b, p ∈ segment a c → ∃ v : Point, p = realPoint v) :
    direction a b ≠ direction a c := by
  intro hd
  obtain ⟨p, hp, hq, hng⟩ := nonGrid_contact_of_direction_eq hab hac hd
  exact (hc p hp hq).elim hng

end Cslib.Orthogonal

/-! ### Gluing local and exterior incidence routes -/

namespace Cslib.Orthogonal


/-- A simple route's initial listed vertex can lie on one of its segments only as an endpoint.
-/
theorem head_mem_segment_endpoint {r : Route} (hs : IsSimple r) {p : Point}
    (hp : r.head? = some p) {e : Point × Point} (he : e ∈ r.consecutivePairs)
    (hm : realPoint p ∈ segment e.1 e.2) : p = e.1 ∨ p = e.2 := by
  obtain ⟨_ | ⟨b, tail⟩, rfl⟩ := List.head?_eq_some_iff.mp hp
  · simp [List.consecutivePairs] at he
  · exact .inl (congrArg Prod.fst (segment_eq_first_of_head_mem hs he hm)).symm

/-- A simple route's final listed vertex can lie on one of its segments only as an endpoint.
-/
theorem last_mem_segment_endpoint {r : Route} (hs : IsSimple r) {p : Point}
    (hp : r.getLast? = some p) {e : Point × Point} (he : e ∈ r.consecutivePairs)
    (hm : realPoint p ∈ segment e.1 e.2) : p = e.1 ∨ p = e.2 := by
  induction r with
  | nil => simp at hp
  | cons a r ih =>
    cases r with
    | nil => simp [List.consecutivePairs] at he
    | cons b r =>
      have hp' : (b :: r).getLast? = some p := by simpa only [List.getLast?_cons_cons] using hp
      rcases List.mem_cons.mp he with rfl | he
      · exact .inr <| realPoint_injective <|
          first_segment_tail_contact hs hm (.inl ⟨p, List.mem_of_getLast? hp', rfl⟩)
      · exact ih hs.of_cons hp' he

/-- Joining properly orthogonal routes at their common listed endpoint remains orthogonal. -/
theorem isOrthogonal_join {q r : Route} {p : Point}
    (hq : q.getLast? = some p) (hr : r.head? = some p)
    (hoq : IsOrthogonal q) (hor : IsOrthogonal r) : IsOrthogonal (q ++ r.tail) := by
  intro e he
  rw [consecutivePairs_join hq hr, List.mem_append] at he
  exact he.elim (hoq e) (hor e)

/-- Joining simple routes whose only continuous intersection is their common endpoint
introduces neither repeated listed points nor forbidden segment contacts. -/
theorem isSimple_join {q r : Route} {p : Point}
    (hq : q.getLast? = some p) (hr : r.head? = some p)
    (hsq : IsSimple q) (hsr : IsSimple r)
    (hc : ∀ z ∈ support q, z ∈ support r → z = realPoint p) :
    IsSimple (q ++ r.tail) := by
  have hrnot : p ∉ r.tail := by
    obtain ⟨_, rfl⟩ := List.head?_eq_some_iff.mp hr
    exact (List.nodup_cons.mp hsr.1).1
  refine ⟨List.nodup_append.mpr ⟨hsq.1, hsr.1.tail, fun x hx _ hy heq => ?_⟩,
    fun e he f hf hne => ?_⟩
  · subst heq
    exact hrnot (realPoint_injective
      (hc _ (.inl ⟨x, hx, rfl⟩) (.inl ⟨x, List.mem_of_mem_tail hy, rfl⟩)) ▸ hy)
  · have hcross (e) (he : e ∈ q.consecutivePairs) (f) (hf : f ∈ r.consecutivePairs) :
        EndpointContacts e.1 e.2 f.1 f.2 := fun z hz hz' => by
      have hzp := hc z (.inr ⟨e, he, hz⟩) (.inr ⟨f, hf, hz'⟩)
      exact ⟨(last_mem_segment_endpoint hsq hq he (hzp ▸ hz)).imp
          (hzp.trans ∘ congrArg realPoint) (hzp.trans ∘ congrArg realPoint),
        (head_mem_segment_endpoint hsr hr hf (hzp ▸ hz')).imp
          (hzp.trans ∘ congrArg realPoint) (hzp.trans ∘ congrArg realPoint)⟩
    rw [consecutivePairs_join hq hr, List.mem_append] at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    exacts [hsq.2 e he f hf hne, hcross e he f hf, (hcross f hf e he).symm, hsr.2 e he f hf hne]

end Cslib.Orthogonal
