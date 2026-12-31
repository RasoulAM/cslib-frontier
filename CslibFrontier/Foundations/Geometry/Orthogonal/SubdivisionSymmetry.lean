/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.Macrocell
public import CslibFrontier.Foundations.Geometry.Orthogonal.Subdivision
import CslibFrontier.Foundations.Data.List.ConsecutivePairs

/-!
# Symmetries of orthogonal unit subdivision

* `subdivide_translate`: translating a route translates every point of its subdivision.
* `subdivide_reverse`: reversing an orthogonal route reverses the subdivided list.
-/

public section

namespace Cslib.Orthogonal

private theorem segmentWalk_add (v a b : Point) :
    segmentWalk (a + v) (b + v) = (segmentWalk a b).map (· + v) := by
  have hdir : direction (a + v) (b + v) = direction a b := by
    simp only [direction, Prod.fst_add, Prod.snd_add, add_lt_add_iff_right]
  simp only [segmentWalk, length_add, hdir, walk_eq_map_range, List.map_map, Function.comp_def,
    add_right_comm a v]

/-- Translating a route before subdivision translates the resulting list of unit steps. -/
theorem subdivide_translate (v : Point) (r : Route) :
    subdivide (translate v r) = translate v (subdivide r) := by
  unfold translate
  fun_induction subdivide r with
  | case1 | case2 => rfl
  | case3 a b r ih =>
    simp only [List.map_cons, subdivide, segmentWalk_add, List.map_append, List.map_tail]
    rw [show subdivide ((b + v) :: r.map (· + v)) =
      List.map (· + v) (subdivide (b :: r)) from ih]

private theorem walk_reverse (a d : Point) (k : ℕ) :
    (walk a d k).reverse = walk (a + k • d) (-d) k := by
  simp only [walk_eq_map_range]
  apply List.ext_getElem
  · simp
  intro i hleft hright
  simp only [List.length_map, List.length_range] at hright
  simp only [List.getElem_reverse, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range]
  rw [show k + 1 - 1 - i = k - i by omega]
  have hk : k = k - i + i := by omega
  conv_rhs => rw [hk, add_nsmul]
  simp [add_assoc]

private theorem segmentWalk_reverse {a b : Point} (hab : AxisAligned a b) :
    (segmentWalk a b).reverse = segmentWalk b a := by
  have hlen : length a b = length b a := by
    unfold length
    omega
  have hdir : -direction a b = direction b a := by
    have hne := hab.2
    simp only [ne_eq, Prod.ext_iff] at hne
    unfold direction
    split_ifs <;> first | omega | decide
  rw [segmentWalk, walk_reverse, add_length_direction hab.1, hdir, hlen, segmentWalk]

private theorem consecutivePairs_subdivide {r : Route} (hr : IsOrthogonal r) :
    (subdivide r).consecutivePairs =
      r.consecutivePairs.flatMap fun e => (segmentWalk e.1 e.2).consecutivePairs := by
  fun_induction subdivide r with
  | case1 | case2 => rfl
  | case3 a b r ih =>
    have hab := (hr (a, b) List.mem_cons_self).1
    rw [consecutivePairs_join (segmentWalk_last hab) (subdivide_head (b :: r)), ih hr.of_cons]
    rfl

/-- Reversing an orthogonal route before subdivision reverses the list of unit steps. -/
theorem subdivide_reverse {r : Route} (hr : IsOrthogonal r) :
    subdivide r.reverse = (subdivide r).reverse := by
  have hhead : (subdivide r.reverse).head? = ((subdivide r).reverse).head? := by
    simp only [subdivide_head, List.head?_reverse, subdivide_last hr]
  have hpairs : (subdivide r.reverse).consecutivePairs =
      ((subdivide r).reverse).consecutivePairs := by
    rw [consecutivePairs_subdivide ((isOrthogonal_reverse_iff r).2 hr),
      consecutivePairs_reverse r, consecutivePairs_reverse (subdivide r),
      consecutivePairs_subdivide hr]
    simp only [List.flatMap_map, List.reverse_flatMap, List.map_flatMap]
    apply List.flatMap_congr
    intro e he
    change (segmentWalk e.2 e.1).consecutivePairs =
      (segmentWalk e.1 e.2).consecutivePairs.reverse.map Prod.swap
    rw [← consecutivePairs_reverse, segmentWalk_reverse (hr e (List.mem_reverse.1 he))]
  have htail : (subdivide r.reverse).tail = ((subdivide r).reverse).tail := by
    simpa only [List.map_snd_consecutivePairs] using congrArg (List.map Prod.snd) hpairs
  generalize subdivide r.reverse = l at *
  generalize (subdivide r).reverse = m at *
  cases l <;> cases m <;> simp_all

end Cslib.Orthogonal
