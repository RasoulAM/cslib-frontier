/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal
public import CslibFrontier.Foundations.Geometry.Polygonal.Route
import CslibFrontier.Foundations.Data.List.ConsecutivePairs

/-!
# Integer routes as polygonal routes

An integer route with at least two listed points gives a polygonal route with exactly the
same segments, in the same order. The coordinate identification sends `(x,y)` to `x + yi`.
Continuous endpoint-contact simplicity implies injectivity of the complete chain parameter;
the proof does not sample lattice points or replace full segments by discrete traces.

This is original representation transport. The consumer is the conversion of supplied
orthogonal incidence drawings to the existing polygonal embedding model.
-/

public section

namespace Cslib.Orthogonal

/-- Include an integer planar point in the complex plane, preserving the orientation. -/
@[expose] noncomputable def complexPoint (p : Point) : ℂ :=
  Complex.equivRealProdCLM.symm (realPoint p)

/-- The complex coordinate identification retains both real coordinates. -/
theorem equivRealProd_complexPoint (p : Point) :
    Complex.equivRealProdCLM (complexPoint p) = realPoint p :=
  Complex.equivRealProdCLM.apply_symm_apply _

/-- Different integer points stay different in the complex plane. -/
theorem complexPoint_injective : Function.Injective complexPoint :=
  Complex.equivRealProdCLM.symm.injective.comp realPoint_injective

/-- Retain every listed point and every consecutive segment of an integer route. -/
@[expose] noncomputable def toPolygonalRoute (r : Route) (h : 2 ≤ r.length) :
    Polygonal.Route where
  bends := r.length - 2
  point i := complexPoint (r[i.val]'(by have := i.isLt; omega))

/-- The end index of a converted segment is valid in the original route. -/
theorem toPolygonalRoute_segment_succ_lt (r : Route) (h : 2 ≤ r.length)
    (i : Fin (toPolygonalRoute r h).segments) : i.val + 1 < r.length := by
  have hi : i.val < r.length - 2 + 1 := i.isLt
  omega

/-- The first polygonal point is the original first listed point. -/
@[simp] theorem start_toPolygonalRoute (r : Route) (h : 2 ≤ r.length) :
    (toPolygonalRoute r h).start = complexPoint r[0] := rfl

/-- The last polygonal point is the original last listed point. -/
theorem finish_toPolygonalRoute (r : Route) (h : 2 ≤ r.length) :
    (toPolygonalRoute r h).finish = complexPoint r[r.length - 1] := by
  change complexPoint r[r.length - 2 + 1] = _
  congr 2; omega

private theorem real_eval_toPolygonalRoute (r : Route) (h : 2 ≤ r.length)
    (i : Fin (toPolygonalRoute r h).segments) (t : ℝ) :
    Complex.equivRealProdCLM ((toPolygonalRoute r h).eval i t) = AffineMap.lineMap
      (realPoint (r[i.val]'((Nat.lt_succ_self _).trans (toPolygonalRoute_segment_succ_lt r h i))))
      (realPoint (r[i.val + 1]'(toPolygonalRoute_segment_succ_lt r h i))) t := by
  have hic := toPolygonalRoute_segment_succ_lt r h i
  have he : Complex.equivRealProdCLM ((toPolygonalRoute r h).eval i t) =
      AffineMap.lineMap (Complex.equivRealProdCLM (complexPoint (r[i.val]'(by omega))))
        (Complex.equivRealProdCLM (complexPoint r[i.val + 1])) t :=
    AffineMap.apply_lineMap Complex.equivRealProdCLM.toLinearMap.toAffineMap _ _ t
  rw [he, equivRealProd_complexPoint, equivRealProd_complexPoint]

/-- Evaluating a converted segment stays on the corresponding original grid segment. -/
theorem segment_mem_toPolygonalRoute (r : Route) (h : 2 ≤ r.length)
    (i : Fin (toPolygonalRoute r h).segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    Complex.equivRealProdCLM ((toPolygonalRoute r h).eval i t) ∈
      segment (r[i.val]'((Nat.lt_succ_self _).trans (toPolygonalRoute_segment_succ_lt r h i)))
        (r[i.val + 1]'(toPolygonalRoute_segment_succ_lt r h i)) := by
  rw [real_eval_toPolygonalRoute]
  exact lineMap_mem_segment ℝ _ _ ht

/-- Every real point on a converted segment belongs to the original continuous support. -/
theorem eval_toPolygonalRoute_mem_support (r : Route) (h : 2 ≤ r.length)
    (i : Fin (toPolygonalRoute r h).segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    Complex.equivRealProdCLM ((toPolygonalRoute r h).eval i t) ∈ support r := by
  have hic := toPolygonalRoute_segment_succ_lt r h i
  exact Or.inr ⟨(r[i.val]'(by omega), r[i.val + 1]),
    List.getElem_mem_consecutivePairs r i.val hic, segment_mem_toPolygonalRoute r h i ht⟩

/-- The integer route and its converted polygonal route have the same continuous support under
the real-coordinate identification. -/
theorem mem_support_toPolygonalRoute (r : Route) (h : 2 ≤ r.length) (p : ℂ) :
    p ∈ (toPolygonalRoute r h).support ↔ Complex.equivRealProdCLM p ∈ support r := by
  constructor
  · intro hp
    obtain ⟨i, t, ht, rfl⟩ := (Polygonal.Route.mem_support_iff _ _).mp hp
    exact eval_toPolygonalRoute_mem_support r h i ht
  · intro hp
    obtain ⟨⟨a, b⟩, hab, hm⟩ := mem_support_segment h hp
    obtain ⟨i, hi, ha, hb⟩ := List.mem_consecutivePairs_iff_exists_getElem.mp hab
    let j : Fin (toPolygonalRoute r h).segments := ⟨i, by
      change i < r.length - 2 + 1
      omega⟩
    change Complex.equivRealProdCLM p ∈ segment a b at hm
    rw [segment, segment_eq_image_lineMap] at hm
    obtain ⟨t, ht, he⟩ := hm
    refine (Polygonal.Route.mem_support_iff _ _).mpr ⟨j, t, ht, ?_⟩
    apply Complex.equivRealProdCLM.injective
    rwa [real_eval_toPolygonalRoute, ha, hb]

/-- In a simple polygonal route made from grid points, distinct segments can intersect only at
grid points. This includes the joint between the last and first segments of a closed route. -/
theorem grid_contact_of_distinct_segments {r : Route} {h : 2 ≤ r.length}
    (hs : (toPolygonalRoute r h).IsSimple) {i j : Fin (toPolygonalRoute r h).segments}
    (hij : i ≠ j) {p : ℝ × ℝ}
    (hi : p ∈ segment
      (r[i.val]'((Nat.lt_succ_self _).trans (toPolygonalRoute_segment_succ_lt r h i)))
      (r[i.val + 1]'(toPolygonalRoute_segment_succ_lt r h i)))
    (hj : p ∈ segment
      (r[j.val]'((Nat.lt_succ_self _).trans (toPolygonalRoute_segment_succ_lt r h j)))
      (r[j.val + 1]'(toPolygonalRoute_segment_succ_lt r h j))) : ∃ v : Point, p = realPoint v := by
  let q := toPolygonalRoute r h
  have at_param (k : Fin q.segments)
      (hk : p ∈ segment
        (r[k.val]'((Nat.lt_succ_self _).trans (toPolygonalRoute_segment_succ_lt r h k)))
        (r[k.val + 1]'(toPolygonalRoute_segment_succ_lt r h k))) :
      ∃ t ∈ Set.Icc (0 : ℝ) 1, Complex.equivRealProdCLM (q.eval k t) = p := by
    rw [segment, segment_eq_image_lineMap] at hk
    obtain ⟨t, ht, he⟩ := hk
    exact ⟨t, ht, (real_eval_toPolygonalRoute r h k t).trans he⟩
  by_contra hgrid
  have interior (k : Fin q.segments) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (he : Complex.equivRealProdCLM (q.eval k t) = p) : t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hk := toPolygonalRoute_segment_succ_lt r h k
    constructor
    · refine lt_of_le_of_ne ht.1 (fun ht0 => hgrid ⟨r[k.val], ?_⟩)
      rw [← ht0, q.eval_zero] at he
      change Complex.equivRealProdCLM (complexPoint r[k.val]) = p at he
      rwa [equivRealProd_complexPoint, eq_comm] at he
    · refine lt_of_le_of_ne ht.2 (fun ht1 => hgrid ⟨r[k.val + 1], ?_⟩)
      rw [ht1, q.eval_one] at he
      change Complex.equivRealProdCLM (complexPoint r[k.val + 1]) = p at he
      rwa [equivRealProd_complexPoint, eq_comm] at he
  obtain ⟨s, hs', hsi⟩ := at_param i hi
  obtain ⟨t, ht', htj⟩ := at_param j hj
  have hsi' := interior i hs' hsi
  have htj' := interior j ht' htj
  rcases hs i j s t hs' ht' (Complex.equivRealProdCLM.injective (hsi.trans htj.symm)) with
    he | ⟨he, _⟩ | ⟨_, he⟩
  · change (i.val : ℝ) + s = (j.val : ℝ) + t at he
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hstep : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      linarith [hsi'.2, htj'.1]
    · have hstep : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hgt
      linarith [hsi'.1, htj'.2]
  · exact hsi'.1.ne' ((q.atEnd_false_iff i hs').mp he).2
  · exact htj'.1.ne' ((q.atEnd_false_iff j ht').mp he).2

/-- A segment of a simple grid route can contain one of its endpoints only if it is
incident to that endpoint. On a closed route, either end segment can contain the point. -/
theorem segment_index_of_endpoint_mem {r : Route} {h : 2 ≤ r.length}
    (hs : (toPolygonalRoute r h).IsSimple) (i : Fin (toPolygonalRoute r h).segments)
    (b : Bool) (hm : (if b then realPoint r[r.length - 1] else realPoint r[0]) ∈ segment
      (r[i.val]'((Nat.lt_succ_self _).trans (toPolygonalRoute_segment_succ_lt r h i)))
      (r[i.val + 1]'(toPolygonalRoute_segment_succ_lt r h i))) :
    (i = 0 ∧ (if b then r[r.length - 1] else r[0]) = r[0]) ∨
      (i = Fin.last (toPolygonalRoute r h).bends ∧
        (if b then r[r.length - 1] else r[0]) = r[r.length - 1]) := by
  let q := toPolygonalRoute r h
  rw [segment, segment_eq_image_lineMap] at hm
  obtain ⟨t, ht, he⟩ := hm
  have hpoint : q.eval i t = complexPoint (if b then r[r.length - 1] else r[0]) :=
    Complex.equivRealProdCLM.injective (by
      rw [real_eval_toPolygonalRoute, equivRealProd_complexPoint]
      cases b <;> exact he)
  have atStart (hp : q.AtEnd i t false) :
      i = 0 ∧ (if b then r[r.length - 1] else r[0]) = r[0] :=
    ⟨((q.atEnd_false_iff i ht).mp hp).1,
      complexPoint_injective (hpoint.symm.trans ((q.at_eq_start i ht hp).trans
        (start_toPolygonalRoute r h)))⟩
  have atFinish (hp : q.AtEnd i t true) : i = Fin.last q.bends ∧
      (if b then r[r.length - 1] else r[0]) = r[r.length - 1] :=
    ⟨((q.atEnd_true_iff i ht).mp hp).1,
      complexPoint_injective (hpoint.symm.trans ((q.at_eq_finish i ht hp).trans
        (finish_toPolygonalRoute r h)))⟩
  cases b
  · have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have he' : q.eval i t = q.eval 0 0 := hpoint.trans (q.eval_zero 0).symm
    rcases hs i 0 t 0 ht hzero he' with hp | ⟨hp, _⟩ | ⟨hp, _⟩
    · exact .inl (atStart (hp.trans (by simp [Polygonal.Route.position])))
    · exact .inl (atStart hp)
    · exact .inr (atFinish hp)
  · have hone : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    have hfin : q.eval (Fin.last q.bends) 1 = q.finish := by
      rw [q.eval_one, Fin.succ_last]
      rfl
    have he' : q.eval i t = q.eval (Fin.last q.bends) 1 :=
      hpoint.trans ((finish_toPolygonalRoute r h).symm.trans hfin.symm)
    rcases hs i _ t 1 ht hone he' with hp | ⟨hp, _⟩ | ⟨hp, _⟩
    · exact .inr (atFinish (hp.trans (by simp [Polygonal.Route.position])))
    · exact .inl (atStart hp)
    · exact .inr (atFinish hp)

private theorem point_injective_toPolygonalRoute {r : Route} (hr : r.Nodup)
    (h : 2 ≤ r.length) : Function.Injective (toPolygonalRoute r h).point :=
  fun _ _ hij => Fin.ext (hr.getElem_inj_iff.mp (complexPoint_injective hij))

private theorem point_castSucc_ne_succ {r : Route} (hr : r.Nodup) (h : 2 ≤ r.length)
    (i : Fin (toPolygonalRoute r h).segments) :
    (toPolygonalRoute r h).point i.castSucc ≠ (toPolygonalRoute r h).point i.succ := fun he =>
  Nat.ne_of_lt (Nat.lt_succ_self i.val)
    (congrArg Fin.val (point_injective_toPolygonalRoute hr h he))

private theorem parameter_eq_of_eval_eq_point {r : Route} (hr : r.Nodup)
    (h : 2 ≤ r.length) (i : Fin (toPolygonalRoute r h).segments)
    (j : Fin ((toPolygonalRoute r h).bends + 2)) (t : ℝ)
    (he : (toPolygonalRoute r h).eval i t = (toPolygonalRoute r h).point j)
    (hj : j = i.castSucc ∨ j = i.succ) :
    (toPolygonalRoute r h).position i t = j.val := by
  have hne := point_castSucc_ne_succ hr h i
  rcases hj with rfl | rfl
  · simp [Polygonal.Route.position, (AffineMap.lineMap_eq_left_iff.mp he).resolve_left hne]
  · simp [Polygonal.Route.position, (AffineMap.lineMap_eq_right_iff.mp he).resolve_left hne,
      Nat.cast_add, Nat.cast_one]

/-- Continuous simplicity of the integer route implies injectivity of the converted
route's complete real chain parameter, including all intermediate segment endpoints. -/
theorem position_eq_of_eval_toPolygonalRoute_eq {r : Route} (hr : IsSimple r)
    (h : 2 ≤ r.length) (i j : Fin (toPolygonalRoute r h).segments) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (he : (toPolygonalRoute r h).eval i s = (toPolygonalRoute r h).eval j t) :
    (toPolygonalRoute r h).position i s = (toPolygonalRoute r h).position j t := by
  have hinj := point_injective_toPolygonalRoute hr.1 h
  by_cases hij : i = j
  · subst j
    exact congrArg ((toPolygonalRoute r h).position i)
      (AffineMap.lineMap_injective ℝ (point_castSucc_ne_succ hr.1 h i) he)
  · have hic := toPolygonalRoute_segment_succ_lt r h i
    have hjc := toPolygonalRoute_segment_succ_lt r h j
    have hpair : (r[i.val], r[i.val + 1]) ≠ (r[j.val], r[j.val + 1]) := fun hp =>
      hij (Fin.ext (hr.1.getElem_inj_iff.mp (congrArg Prod.fst hp)))
    obtain ⟨hi, hj⟩ := hr.2 _ (List.getElem_mem_consecutivePairs r _ hic)
      _ (List.getElem_mem_consecutivePairs r _ hjc) hpair
      _ (segment_mem_toPolygonalRoute r h i hs)
      (he.symm ▸ segment_mem_toPolygonalRoute r h j ht)
    have hpoint (k : Fin (toPolygonalRoute r h).segments) (u : ℝ)
        (hk : Complex.equivRealProdCLM ((toPolygonalRoute r h).eval k u) =
          realPoint
            (r[k.val]'((Nat.lt_succ_self _).trans (toPolygonalRoute_segment_succ_lt r h k))) ∨
          Complex.equivRealProdCLM ((toPolygonalRoute r h).eval k u) =
            realPoint (r[k.val + 1]'(toPolygonalRoute_segment_succ_lt r h k))) :
        ∃ a : Fin ((toPolygonalRoute r h).bends + 2),
          (toPolygonalRoute r h).eval k u = (toPolygonalRoute r h).point a ∧
          (toPolygonalRoute r h).position k u = a.val := by
      rcases hk with hk | hk
      · have hq := Complex.equivRealProdCLM.injective (hk.trans (equivRealProd_complexPoint _).symm)
        exact ⟨k.castSucc, hq, parameter_eq_of_eval_eq_point hr.1 h k _ u hq (.inl rfl)⟩
      · have hq := Complex.equivRealProdCLM.injective (hk.trans (equivRealProd_complexPoint _).symm)
        exact ⟨k.succ, hq, parameter_eq_of_eval_eq_point hr.1 h k _ u hq (.inr rfl)⟩
    obtain ⟨a, ha, hpa⟩ := hpoint i s hi
    obtain ⟨b, hb, hpb⟩ := hpoint j t (by simpa only [he] using hj)
    rw [hpa, hpb, hinj (ha.symm.trans (he.trans hb))]

/-- The conversion meets the existing polygonal simplicity contract, with no extra
identifications of endpoints. -/
theorem isSimple_toPolygonalRoute {r : Route} (hr : IsSimple r) (h : 2 ≤ r.length) :
    (toPolygonalRoute r h).IsSimple :=
  fun i j s t hs ht he => .inl (position_eq_of_eval_toPolygonalRoute_eq hr h i j s t hs ht he)

/-- An endpoint of a converted simple route is visited only at its actual global endpoint
parameter. This supplies the vertex-contact obligation of a polygonal embedding. -/
theorem eval_toPolygonalRoute_eq_endpoint_iff {r : Route} (hr : IsSimple r)
    (h : 2 ≤ r.length) (i : Fin (toPolygonalRoute r h).segments) (t : ℝ)
    (ht : t ∈ Set.Icc 0 1) (side : Bool) :
    (toPolygonalRoute r h).eval i t = (toPolygonalRoute r h).endpoint side ↔
      (toPolygonalRoute r h).AtEnd i t side := by
  refine ⟨fun he => ?_, (toPolygonalRoute r h).at_eq_endpoint i ht side⟩
  cases side
  · simpa only [Polygonal.Route.AtEnd, Bool.false_eq_true, ↓reduceIte,
      Polygonal.Route.position, Fin.val_zero, Nat.cast_zero, zero_add] using
      position_eq_of_eval_toPolygonalRoute_eq hr h i 0 t 0 ht (by simp)
        (by simpa only [Polygonal.Route.endpoint, Bool.false_eq_true, ↓reduceIte,
          Polygonal.Route.eval, AffineMap.lineMap_apply_zero, Polygonal.Route.start,
          Fin.castSucc_zero] using he)
  · let last : Fin (toPolygonalRoute r h).segments := Fin.last (toPolygonalRoute r h).bends
    simpa only [Polygonal.Route.AtEnd, ↓reduceIte, Polygonal.Route.position, last,
      Fin.val_last, Polygonal.Route.segments, Nat.cast_add, Nat.cast_one] using
      position_eq_of_eval_toPolygonalRoute_eq hr h i last t 1 ht (by simp)
        (by simpa only [Polygonal.Route.endpoint, ↓reduceIte, Polygonal.Route.eval,
          AffineMap.lineMap_apply_one, last, Fin.succ_last, Polygonal.Route.finish,
          Polygonal.Route.segments] using he)

end Cslib.Orthogonal
