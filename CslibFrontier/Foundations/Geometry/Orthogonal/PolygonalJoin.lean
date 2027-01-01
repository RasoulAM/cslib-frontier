/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.Polygonal
public import CslibFrontier.Foundations.Geometry.Polygonal.Concatenate
public import CslibFrontier.Foundations.Geometry.Orthogonal.Macrocell
import CslibFrontier.Foundations.Geometry.Orthogonal.Trim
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

/-- Join a list of routes by keeping just one copy of each consecutive shared endpoint. -/
@[expose] def joinRouteChain : List Route → Route
  | [] => []
  | r :: rs => r ++ (joinRouteChain rs).tail

/-- When the first piece is nonempty, it supplies the first point of the chain. -/
theorem joinRouteChain_head_cons {r : Route} (hr : r ≠ []) (rs : List Route) :
    (joinRouteChain (r :: rs)).head? = r.head? := by
  cases r
  · exact (hr rfl).elim
  · rfl

/-- Translation distributes over the assembly of a chain of routes. -/
theorem joinRouteChain_translate (v : Point) (rs : List Route) :
    joinRouteChain (rs.map (translate v)) = translate v (joinRouteChain rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, joinRouteChain, ih, translate, List.map_append, List.map_tail]

private theorem joinRouteChain_joint {r s : Route} {rs : List Route}
    (hr : r ≠ []) (hj : r.getLast? = s.head?) :
    r.getLast? = some (r.getLast hr) ∧
      (joinRouteChain (s :: rs)).head? = some (r.getLast hr) := by
  have hlast := List.getLast?_eq_some_getLast hr
  have hs : s ≠ [] := fun h => by simp [h, hlast] at hj
  exact ⟨hlast, (joinRouteChain_head_cons hs rs).trans (hj.symm.trans hlast)⟩

private theorem joinRouteChain_nil_cons {rs : List Route}
    (hc : ([] :: rs).IsChain fun r s => r.getLast? = s.head?) :
    joinRouteChain ([] :: rs) = [] := by
  induction rs with
  | nil => rfl
  | cons s rs ih =>
    obtain ⟨hj, hc⟩ := List.isChain_cons_cons.mp hc
    have hs : s = [] := List.head?_eq_none_iff.mp hj.symm
    subst s
    rw [joinRouteChain, ih hc]
    rfl

/-- A chain with matching endpoints ends at the last point of its last piece. -/
theorem joinRouteChain_last {rs : List Route}
    (hc : rs.IsChain fun r s => r.getLast? = s.head?) :
    (joinRouteChain rs).getLast? = rs.getLast?.bind List.getLast? := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => simp [joinRouteChain]
    | cons s rs =>
      obtain ⟨hj, htail⟩ := List.isChain_cons_cons.mp hc
      by_cases he : r = []
      · subst r
        have hs : s = [] := List.head?_eq_none_iff.mp hj.symm
        subst s
        rw [joinRouteChain, List.getLast?_cons_cons, ← ih htail, joinRouteChain_nil_cons htail]
        rfl
      · obtain ⟨hr, hs⟩ := joinRouteChain_joint he hj
        rw [joinRouteChain, last_join hr hs, ih htail, List.getLast?_cons_cons]

/-- A chain with matching endpoints has exactly the continuous support of its pieces. -/
theorem mem_support_joinRouteChain {rs : List Route}
    (hc : rs.IsChain fun r s => r.getLast? = s.head?) {p : ℝ × ℝ} :
    p ∈ support (joinRouteChain rs) ↔ ∃ r ∈ rs, p ∈ support r := by
  induction rs with
  | nil => simp [joinRouteChain, support]
  | cons r rs ih =>
    cases rs with
    | nil => simp [joinRouteChain]
    | cons s rs =>
      obtain ⟨hj, htail⟩ := List.isChain_cons_cons.mp hc
      by_cases he : r = []
      · subst r
        have hs : s = [] := List.head?_eq_none_iff.mp hj.symm
        subst s
        rw [joinRouteChain, joinRouteChain_nil_cons htail]
        have h := ih htail
        rw [joinRouteChain_nil_cons htail] at h
        simpa [support] using h
      · obtain ⟨hr, hs⟩ := joinRouteChain_joint he hj
        rw [joinRouteChain, support_join hr hs, Set.mem_union, ih htail]
        simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- A chain of orthogonal pieces with matching endpoints is orthogonal. -/
theorem isOrthogonal_joinRouteChain {rs : List Route}
    (hc : rs.IsChain fun r s => r.getLast? = s.head?)
    (ho : ∀ r ∈ rs, IsOrthogonal r) : IsOrthogonal (joinRouteChain rs) := by
  induction rs with
  | nil => simp [joinRouteChain, IsOrthogonal]
  | cons r rs ih =>
    cases rs with
    | nil => simpa only [joinRouteChain, List.tail_nil, List.append_nil] using ho r (by simp)
    | cons s rs =>
      obtain ⟨hj, htail⟩ := List.isChain_cons_cons.mp hc
      by_cases he : r = []
      · subst r
        rw [joinRouteChain_nil_cons hc]
        exact ho [] (by simp)
      · obtain ⟨hr, hs⟩ := joinRouteChain_joint he hj
        exact isOrthogonal_join hr hs (ho r (by simp))
          (ih htail (fun q hq => ho q (List.mem_cons_of_mem _ hq)))

/-- A chain of open simple pieces is polygonally simple if pieces meet only at their
listed endpoints and the junctions are distinct except for a possible closing loop. -/
theorem isSimple_toPolygonalRoute_joinRouteChain {rs : List Route} (h₀ : rs ≠ [])
    (hlen : ∀ r ∈ rs, 2 ≤ r.length) (hs : ∀ r ∈ rs, IsSimple r) (v : ℕ → Point)
    (hh : ∀ i (hi : i < rs.length), rs[i].head? = some (v i))
    (ht : ∀ i (hi : i < rs.length), rs[i].getLast? = some (v (i + 1)))
    (hv : ∀ i j, i < j → j ≤ rs.length → v i = v j → i = 0 ∧ j = rs.length)
    (hc : ∀ i j (hi : i < rs.length) (hj : j < rs.length), i < j →
      ∀ p ∈ support rs[i], p ∈ support rs[j] →
        (p = realPoint (v i) ∨ p = realPoint (v (i + 1))) ∧
        (p = realPoint (v j) ∨ p = realPoint (v (j + 1)))) :
    ∃ hl : 2 ≤ (joinRouteChain rs).length, (toPolygonalRoute (joinRouteChain rs) hl).IsSimple := by
  induction rs generalizing v with
  | nil => exact (h₀ rfl).elim
  | cons r rs ih =>
    cases rs with
    | nil =>
      have hl := hlen r (by simp)
      simp only [joinRouteChain, List.tail_nil, List.append_nil]
      exact ⟨hl, isSimple_toPolygonalRoute (hs r (by simp)) hl⟩
    | cons s rs =>
      let tail : List Route := s :: rs
      let w : ℕ → Point := fun j => v (j + 1)
      have hlen' : ∀ q ∈ tail, 2 ≤ q.length := fun q hq => hlen q (List.mem_cons_of_mem _ hq)
      have hs' : ∀ q ∈ tail, IsSimple q := fun q hq => hs q (List.mem_cons_of_mem _ hq)
      have hn' : ∀ q ∈ tail, q ≠ [] := fun q hq => List.ne_nil_of_length_pos (by
        have h := hlen' q hq
        omega)
      have hh' (i : ℕ) (hi : i < tail.length) : tail[i].head? = some (w i) :=
        hh (i + 1) (by change i + 1 < tail.length + 1; omega)
      have ht' (i : ℕ) (hi : i < tail.length) : tail[i].getLast? = some (w (i + 1)) :=
        ht (i + 1) (by change i + 1 < tail.length + 1; omega)
      have hv' (i j : ℕ) (hij : i < j) (hj : j ≤ tail.length) (he : w i = w j) :
          i = 0 ∧ j = tail.length := by
        have hex := hv (i + 1) (j + 1) (by omega) (by change j + 1 ≤ tail.length + 1; omega) he
        omega
      have hc' (i j : ℕ) (hi : i < tail.length) (hj : j < tail.length) (hij : i < j)
          (p : ℝ × ℝ) (hp : p ∈ support tail[i]) (hq : p ∈ support tail[j]) :
          (p = realPoint (w i) ∨ p = realPoint (w (i + 1))) ∧
          (p = realPoint (w j) ∨ p = realPoint (w (j + 1))) :=
        hc (i + 1) (j + 1) (by change i + 1 < tail.length + 1; omega)
          (by change j + 1 < tail.length + 1; omega) (by omega) p hp hq
      obtain ⟨hlB, hB⟩ := ih (by simp) hlen' hs' w hh' ht' hv' hc'
      have hlA := hlen r (by simp)
      have hA := isSimple_toPolygonalRoute (hs r (by simp)) hlA
      have hx : r.head? = some (v 0) := hh 0 (by simp)
      have hay : r.getLast? = some (v 1) := ht 0 (by simp)
      have hby : (joinRouteChain tail).head? = some (v 1) :=
        (joinRouteChain_head_cons (hn' s (by simp [tail])) rs).trans (hh' 0 (by simp [tail]))
      have hchain : tail.IsChain fun a b => a.getLast? = b.head? := by
        apply List.isChain_iff_getElem.mpr
        intro k hk
        exact (ht' k (by omega)).trans (hh' (k + 1) hk).symm
      have hlast : tail.length - 1 < tail.length := by simp [tail]
      have hz : (joinRouteChain tail).getLast? = some (v (tail.length + 1)) := by
        rw [joinRouteChain_last hchain, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem hlast, Option.bind_some, ht' _ hlast]
        have he : tail.length - 1 + 1 = tail.length := by omega
        simp only [w, he]
      have hxy : v 0 ≠ v 1 := fun h => by
        have he := hv 0 1 (by decide) (by simp) h
        have he' : 1 = rs.length + 1 + 1 := he.2
        omega
      have hyz : v 1 ≠ v (tail.length + 1) := fun h => by
        have he := hv 1 (tail.length + 1) (by simp [tail]) (by simp [tail]) h
        exact (by decide : (1 : ℕ) ≠ 0) he.1
      refine ⟨_, isSimple_toPolygonalRoute_join hlA hlB hA hB hx hay hby hz hxy hyz ?_⟩
      intro p hp hq
      obtain ⟨q, hq', hpq⟩ := (mem_support_joinRouteChain hchain).mp hq
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq'
      have hj' : j + 1 < (r :: tail).length := by change j + 1 < tail.length + 1; omega
      rcases hc 0 (j + 1) (by simp) hj' (by omega) p hp hpq with ⟨hp₀ | hp₁, hpq⟩
      · have hend : p = realPoint (v (tail.length + 1)) := by
          rcases hpq with h | h
          · have he := hv 0 (j + 1) (by omega) (by change j + 1 ≤ tail.length + 1; omega)
              (realPoint_injective (hp₀.symm.trans h))
            have he' : j + 1 = tail.length + 1 := he.2
            simpa only [he'] using h
          · have he := hv 0 (j + 1 + 1) (by omega) (by change j + 1 + 1 ≤ tail.length + 1; omega)
              (realPoint_injective (hp₀.symm.trans h))
            have he' : j + 1 + 1 = tail.length + 1 := he.2
            simpa only [he'] using h
        exact Or.inr ⟨hp₀, hend⟩
      · exact Or.inl hp₁

end Cslib.Orthogonal
