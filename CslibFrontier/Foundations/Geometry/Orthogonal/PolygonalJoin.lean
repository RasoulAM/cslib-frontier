/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.Polygonal
public import CslibFrontier.Foundations.Geometry.Polygonal.Concatenate
import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath

/-! # Joining integer and polygonal routes

Joining integer routes at a common endpoint and then converting to complex coordinates
gives the concatenation of their converted routes. This lets integer constructions use
the simple-concatenation theorem, including when the outer endpoints close a loop.
-/

public section

namespace Cslib.Orthogonal

private theorem route_eq_of_eval (p q : Polygonal.Route) (h : p.bends = q.bends)
    (he : ∀ (i : Fin p.segments) (t : ℝ), p.eval i t =
      q.eval (i.cast (congrArg (· + 1) h)) t) : p = q := by
  cases p
  cases q
  cases h
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Polygonal.Route.eval_one, Fin.cast_eq_self, Fin.succ_last] using
      he (Fin.last _) 1
  · simpa only [Polygonal.Route.eval_zero, Fin.cast_eq_self] using he j 0

/-- A listed initial point gives the initial point of the converted route. -/
theorem start_toPolygonalRoute_of_head {r : Route} (hr : 2 ≤ r.length) {a : Point}
    (h : r.head? = some a) : (toPolygonalRoute r hr).start = complexPoint a := by
  rw [List.head?_eq_getElem?] at h
  rw [start_toPolygonalRoute, (List.getElem_eq_iff (by omega : 0 < r.length)).mpr h]

/-- A listed final point gives the final point of the converted route. -/
theorem finish_toPolygonalRoute_of_last {r : Route} (hr : 2 ≤ r.length) {a : Point}
    (h : r.getLast? = some a) : (toPolygonalRoute r hr).finish = complexPoint a := by
  rw [List.getLast?_eq_getElem?] at h
  rw [finish_toPolygonalRoute, (List.getElem_eq_iff (by omega : r.length - 1 < r.length)).mpr h]

/-- An integer route join converts to polygonal concatenation at the same joint. -/
theorem toPolygonalRoute_join {a b : Route} (ha : 2 ≤ a.length) (hb : 2 ≤ b.length)
    {p : Point} (hap : a.getLast? = some p) (hbp : b.head? = some p) :
    toPolygonalRoute (a ++ b.tail) (by simp only [List.length_append, List.length_tail]; omega) =
      (toPolygonalRoute a ha).concat (toPolygonalRoute b hb) := by
  let r := a ++ b.tail
  have hlen : r.length = a.length + (b.length - 1) := by simp [r]
  let A := toPolygonalRoute a ha
  let B := toPolygonalRoute b hb
  let R := toPolygonalRoute r (by omega)
  have hlast : a[a.length - 1] = p := by
    rw [List.getLast?_eq_getElem?] at hap
    exact (List.getElem_eq_iff (by omega)).mpr hap
  have hhead : b[0] = p := by
    rw [List.head?_eq_getElem?] at hbp
    exact (List.getElem_eq_iff (by omega)).mpr hbp
  have hjoint : A.finish = B.start := by
    dsimp only [A, B]
    rw [finish_toPolygonalRoute, start_toPolygonalRoute, hlast, hhead]
  have hBends : R.bends = (A.concat B).bends := by
    have hseg := A.segments_concat B
    change (A.concat B).bends + 1 = a.length - 2 + 1 + (b.length - 2 + 1) at hseg
    change r.length - 2 = _
    omega
  have left (n : ℕ) (hn : n < a.length) : r[n]'(by omega) = a[n] :=
    List.getElem_append_left hn
  have right (n : ℕ) (hn : n < b.length) : r[a.length - 1 + n]'(by omega) = b[n] := by
    cases n with
    | zero => simpa only [Nat.add_zero, hhead, hlast] using left (a.length - 1) (by omega)
    | succ n =>
      have hi : a.length - 1 + (n + 1) = a.length + n := by omega
      have heq := getElem_congr (c := r) rfl hi (by omega : a.length - 1 + (n + 1) < r.length)
      rw [heq]
      simp only [r, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem_tail]
  change R = A.concat B
  apply route_eq_of_eval R _ hBends
  intro i t
  have hi : i.val < r.length - 2 + 1 := i.isLt
  let j := i.cast (congrArg (· + 1) hBends)
  rcases A.concat_eval_cases B hjoint j with ⟨k, hk, he⟩ | ⟨k, hk, he⟩
  · rw [he]
    have h : i.val = k.val := hk
    have hlt := toPolygonalRoute_segment_succ_lt a ha k
    change AffineMap.lineMap (complexPoint r[i.val]) (complexPoint r[i.val + 1]) t =
      AffineMap.lineMap (complexPoint a[k.val]) (complexPoint a[k.val + 1]) t
    have h0 := getElem_congr (c := r) rfl h (by omega : i.val < r.length)
    have h1 := getElem_congr (c := r) rfl (congrArg (· + 1) h) (by omega : i.val + 1 < r.length)
    rw [h0, h1, left k.val (by omega), left (k.val + 1) hlt]
  · rw [he]
    have hseg : A.segments = a.length - 2 + 1 := rfl
    have h : i.val = a.length - 1 + k.val := by
      change i.val = A.segments + k.val at hk
      omega
    have hlt := toPolygonalRoute_segment_succ_lt b hb k
    change AffineMap.lineMap (complexPoint r[i.val]) (complexPoint r[i.val + 1]) t =
      AffineMap.lineMap (complexPoint b[k.val]) (complexPoint b[k.val + 1]) t
    have h0 := getElem_congr (c := r) rfl h (by omega : i.val < r.length)
    have h1 := getElem_congr (c := r) rfl
      (show i.val + 1 = a.length - 1 + (k.val + 1) by omega) (by omega : i.val + 1 < r.length)
    rw [h0, h1, right k.val (by omega), right (k.val + 1) hlt]

/-- Two open simple routes join to give a simple polygonal route when their contacts
are confined to the joint and, if they coincide, the two outer endpoints. -/
theorem isSimple_toPolygonalRoute_join {a b : Route} (ha : 2 ≤ a.length) (hb : 2 ≤ b.length)
    (hA : (toPolygonalRoute a ha).IsSimple) (hB : (toPolygonalRoute b hb).IsSimple)
    {x y z : Point} (hx : a.head? = some x) (hay : a.getLast? = some y)
    (hby : b.head? = some y) (hz : b.getLast? = some z) (hxy : x ≠ y) (hyz : y ≠ z)
    (hc : ∀ p ∈ support a, p ∈ support b → p = realPoint y ∨ (p = realPoint x ∧ p = realPoint z)) :
    (toPolygonalRoute (a ++ b.tail)
      (by simp only [List.length_append, List.length_tail]; omega)).IsSimple := by
  rw [toPolygonalRoute_join ha hb hay hby]
  let A := toPolygonalRoute a ha
  let B := toPolygonalRoute b hb
  have hxa : A.start = complexPoint x := start_toPolygonalRoute_of_head ha hx
  have hya : A.finish = complexPoint y := finish_toPolygonalRoute_of_last ha hay
  have hyb : B.start = complexPoint y := start_toPolygonalRoute_of_head hb hby
  have hzb : B.finish = complexPoint z := finish_toPolygonalRoute_of_last hb hz
  have hopenA : A.start ≠ A.finish := fun h => hxy (complexPoint_injective
    (hxa.symm.trans (h.trans hya)))
  have hopenB : B.start ≠ B.finish := fun h => hyz (complexPoint_injective
    (hyb.symm.trans (h.trans hzb)))
  refine hA.concat hB hopenA hopenB (hya.trans hyb.symm) ?_
  intro i j s t hs ht he
  have hma := eval_toPolygonalRoute_mem_support a ha i hs
  have hmb := eval_toPolygonalRoute_mem_support b hb j ht
  have h := hc _ hma (he.symm ▸ hmb)
  have point {w : Point} (hw : Complex.equivRealProdCLM (A.eval i s) = realPoint w) :
      A.eval i s = complexPoint w :=
    Complex.equivRealProdCLM.injective (hw.trans (equivRealProd_complexPoint _).symm)
  rcases h with h | ⟨hl, hr⟩
  · exact .inl ⟨hA.atEnd_of_eval_eq_endpoint hopenA i hs true ((point h).trans hya.symm),
      hB.atEnd_of_eval_eq_endpoint hopenB j ht false (he.symm.trans ((point h).trans hyb.symm))⟩
  · exact .inr ⟨hA.atEnd_of_eval_eq_endpoint hopenA i hs false ((point hl).trans hxa.symm),
      hB.atEnd_of_eval_eq_endpoint hopenB j ht true (he.symm.trans ((point hr).trans hzb.symm))⟩

end Cslib.Orthogonal
