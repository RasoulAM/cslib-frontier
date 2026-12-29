/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.MaximumCardinalitySearch
public import CslibFrontier.Algorithms.TemporalNetworks.PartialPathConsistency
public import CslibFrontier.Init

import CslibFrontier.Algorithms.ShortestPaths.DistancePotential
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.Abel

/-!
# Tightening a constraint of a partially path-consistent network

A partially path-consistent network carries the shortest distances on the edges of a chordal graph
`Γ`. When the constraint from `a` to `b` is tightened to `c`, other entries may have to go down too.
The algorithm IPPC of Planken, de Weerdt and Yorke-Smith restores partial path consistency in one
pass over the vertices, and finds out whether the network became inconsistent.

It visits the vertices by maximum cardinality search, starting with `a` and `b`. For every vertex it
keeps a distance to `a` and a distance from `b`. Visiting `v` lowers every entry between `v` and a
visited neighbor to the length of the way through the tightened arc, if that is shorter, and passes
the two distances on to the unvisited neighbors of `v`.

## Main definitions

* `IncrementalPathConsistency.tag`: one visit (the procedure `Tag` of the source).
* `IncrementalPathConsistency.propagate`: all visits of an order.
* `IncrementalPathConsistency.propagateImpl`: array-backed compiler implementation of `propagate`.
* `IncrementalPathConsistency.tighten`: the algorithm. It returns `none` if the network became
  inconsistent.

## Main results

For a chordal graph `Γ`, a partially path-consistent `D` and an edge from `a` to `b`:

* `IncrementalPathConsistency.tighten_eq_some`: unless `c + D b a < 0`, every entry on an edge from
  `i` to `j` becomes the least of `D i j` and `d i a + c + d b j`, for the shortest distances `d`.
* `IncrementalPathConsistency.tighten_eq_none_iff`: the algorithm returns `none` exactly when no
  schedule of `D` has `s b ≤ s a + c`.
* `IncrementalPathConsistency.isPartiallyPathConsistent_of_tighten_eq_some`: otherwise the output is
  partially path-consistent.
* `IncrementalPathConsistency.isFeasiblePotential_iff_of_tighten_eq_some`: its schedules are those
  of `D` with `s b ≤ s a + c`.
* `IncrementalPathConsistency.exists_isShortestDistanceMatrix_of_tighten_eq_some`: its entries on
  the edges are the shortest distances of the tightened network.

Unconditionally, for any graph `Γ`, weight matrix `D`, and visit order:

* `IncrementalPathConsistency.propagate_eq_propagateImpl`: `propagate` equals `propagateImpl`
  (registered as `@[csimp]`).

## Comparison with the source

These results are the correctness part of [PlankenDeWeerdtYorkeSmith2010], Theorem 3.

* **Running time.** The source bounds the time and space by the number of edges. Neither is claimed
  here, and the search used here is not the linear-time implementation. A program for the improved
  algorithm, which has the same result, has these bounds: see
  `CslibFrontier.Algorithms.WordRAM.TemporalNetworks.ConstraintTightening`. The variant of Theorem
  5, which only passes on distances from ends of changed entries, is in
  `LocalIncrementalPathConsistency`.
* **Lemma 2.** The source says that when a vertex other than `a` is visited, its two stored values
  are its distance to `a` and its distance from `b`. This is true for the distance to `a`. The
  stored distance from `b` can be too large, or `⊤`, if every shortest path from `b` leads through
  `a`; an example is below. This does no harm. Then a way through the tightened arc and back from
  `b` to `a` contains a closed walk, whose weight is not negative, so it is no shortcut. The proof
  here uses this weaker statement.
* **Ties.** The source allows any vertex with the most visited neighbors. The algorithm here takes
  the first one in the input list `vs`.
* **Line 9 of Algorithm 1.** As printed, it looks for a vertex with the largest count among all
  vertices, and stops if all of these are visited already. Here only unvisited vertices are
  compared, as in maximum cardinality search. The text of the source says that every vertex is
  visited.
* **Numbers.** The weights lie in any linearly ordered commutative monoid, instead of the reals. The
  results on schedules and on the distances of the tightened network assume cancellation. The new
  bound `c` is finite.

## References

* [L. R. Planken, M. M. de Weerdt and N. Yorke-Smith, *Incrementally Solving STNs by Enforcing
  Partial Path Consistency*][PlankenDeWeerdtYorkeSmith2010], Section 3: Algorithm 1, Lemmas 1 and 2,
  Theorem 3
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open ShortestPaths Cslib.ForMathlib.SimpleGraph Cslib.Algorithms.Lean

variable {V G : Type*} [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

namespace IncrementalPathConsistency

/-- The data of the algorithm. -/
structure State (V G : Type*) where
  /-- The entries of the network. -/
  weight : V → V → WithTop G
  /-- The distance to `a` found so far. -/
  toA : V → WithTop G
  /-- The distance from `b` found so far. -/
  fromB : V → WithTop G

section Algorithm

variable [AddCommMonoid G] [LinearOrder G]

variable (Γ) in
/-- Visit `v` after the vertices `vis`: update the entries between `v` and its visited neighbors,
and the distances of its unvisited neighbors. The new bound from `a` to `b` is `c`. -/
@[expose] def tag (c : G) (vis : List V) (v : V) (s : State V G) : State V G where
  weight i j :=
    if Γ.Adj i j ∧ (i ∈ vis ∧ j = v ∨ i = v ∧ j ∈ vis) then
      min (s.weight i j) (s.toA i + c + s.fromB j)
    else s.weight i j
  toA u := if Γ.Adj u v ∧ u ∉ vis then min (s.toA u) (s.weight u v + s.toA v) else s.toA u
  fromB u := if Γ.Adj u v ∧ u ∉ vis then min (s.fromB u) (s.fromB v + s.weight v u) else s.fromB u

variable (Γ) in
/-- Visit the vertices of a list, whose last member is visited first. At the start, only the
distance from `a` to `a` and the distance from `b` to `b` are known. -/
@[expose] def propagate (D : V → V → WithTop G) (a b : V) (c : G) : List V → State V G
  | [] => ⟨D, fun v => if v = a then 0 else ⊤, fun v => if v = b then 0 else ⊤⟩
  | v :: vis => tag Γ c vis v (propagate D a b c vis)

/-- Relax distances from `v` (at finite distance `dv`) to vertices `verts[j .. verts.size)` in
place. -/
private def relaxInner (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (D : V → V → WithTop G)
    (verts : Array V) (v : V) (dv : G) (j : Nat)
    (dist : { a : Array (WithTop G) // a.size = verts.size }) :
    { a : Array (WithTop G) // a.size = verts.size } :=
  if hj : j < verts.size then
    let u := verts[j]
    let hj' : j < dist.val.size := Nat.lt_of_lt_of_eq hj dist.property.symm
    let dist' : { a : Array (WithTop G) // a.size = verts.size } :=
      if Γ.Adj u v then
        match D u v with
        | (w : G) =>
          ⟨dist.val.set j (min dist.val[j] ((w + dv : G) : WithTop G)),
            by rw [Array.size_set, dist.property]⟩
        | ⊤ => dist
      else dist
    relaxInner Γ D verts v dv (j + 1) dist'
  else dist
termination_by verts.size - j

/-- Visit `verts[k .. verts.size)` in order, updating `dist` for later vertices. -/
private def relaxOuter (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (D : V → V → WithTop G)
    (verts : Array V) (k : Nat) (dist : { a : Array (WithTop G) // a.size = verts.size }) :
    { a : Array (WithTop G) // a.size = verts.size } :=
  if hk : k < verts.size then
    let dist' := match dist.val[k]'(Nat.lt_of_lt_of_eq hk dist.property.symm) with
      | (dv : G) => relaxInner Γ D verts verts[k] dv (k + 1) dist
      | ⊤ => dist
    relaxOuter Γ D verts (k + 1) dist'
  else dist
termination_by verts.size - k

/-- Compute the materialized distance table for `verts` starting from `src`. -/
private def relaxDist (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (D : V → V → WithTop G)
    (src : V) (verts : Array V) : { a : Array (WithTop G) // a.size = verts.size } :=
  relaxOuter Γ D verts 0 ⟨verts.map fun v => if v = src then 0 else ⊤, Array.size_map⟩

/-- Fold distances from `u ∉ verts` across `verts[k .. verts.size)` against `dist`. -/
private def queryOutside (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (D : V → V → WithTop G)
    (verts : Array V) (dist : { a : Array (WithTop G) // a.size = verts.size })
    (u : V) (k : Nat) (acc : WithTop G) : WithTop G :=
  if hk : k < verts.size then
    let acc' :=
      if Γ.Adj u verts[k] then
        match dist.val[k]'(Nat.lt_of_lt_of_eq hk dist.property.symm) with
        | (dv : G) =>
          match D u verts[k] with
          | (w : G) => min acc ((w + dv : G) : WithTop G)
          | ⊤ => acc
        | ⊤ => acc
      else acc
    queryOutside Γ D verts dist u (k + 1) acc'
  else acc
termination_by verts.size - k

/-- Query the distance at `u`, reading `dist` directly if `u ∈ verts` or folding once over
`verts` otherwise. -/
private def queryDist (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (D : V → V → WithTop G) (src : V)
    (verts : Array V) (dist : { a : Array (WithTop G) // a.size = verts.size })
    (u : V) : WithTop G :=
  match verts.finIdxOf? u with
  | some i => dist.val[i.val]'(Nat.lt_of_lt_of_eq i.isLt dist.property.symm)
  | none => queryOutside Γ D verts dist u 0 (if u = src then 0 else ⊤)

variable (Γ) in
/-- Array-backed compiler implementation of `propagate`. Deduplicates the reversed visit order into
`verts` of size `U`, computes the length-`U` distance tables `toA` and `fromB` in place, and
answers queries from those materialized tables without nesting closures. -/
def propagateImpl (D : V → V → WithTop G) (a b : V) (c : G) (order : List V) : State V G :=
  let verts := order.reverse.eraseDups.toArray
  let toAArr := relaxDist Γ D a verts
  let fromBArr := relaxDist Γ (fun u v => D v u) b verts
  { weight := fun i j =>
      if Γ.Adj i j then
        match verts.finIdxOf? i, verts.finIdxOf? j with
        | some ii, some jj =>
          let ai := toAArr.val[ii.val]'(Nat.lt_of_lt_of_eq ii.isLt toAArr.property.symm)
          let bj := fromBArr.val[jj.val]'(Nat.lt_of_lt_of_eq jj.isLt fromBArr.property.symm)
          min (D i j) (ai + c + bj)
        | _, _ => D i j
      else D i j
    toA := queryDist Γ D a verts toAArr
    fromB := queryDist Γ (fun u v => D v u) b verts fromBArr }

/-- Unconditional closed form for the weights produced by `propagate`. -/
private theorem propagate_weight_eq (D : V → V → WithTop G) (a b : V) (c : G) :
    ∀ (order : List V) (i j : V), (propagate Γ D a b c order).weight i j =
      if Γ.Adj i j ∧ i ∈ order ∧ j ∈ order then
        min (D i j)
          ((propagate Γ D a b c order).toA i + c + (propagate Γ D a b c order).fromB j)
      else D i j
  | [], i, j => by simp [propagate]
  | v :: vis, i, j => by
    by_cases hij : Γ.Adj i j
    · simp only [propagate, tag, propagate_weight_eq D a b c vis i j, hij, true_and, List.mem_cons]
      by_cases hi : i ∈ vis <;> by_cases hj : j ∈ vis <;>
        rcases eq_or_ne v i with rfl | hiv <;> rcases eq_or_ne v j with rfl | hjv <;>
        simp_all [Ne.symm]
    · simp [propagate, tag, propagate_weight_eq D a b c vis i j, hij]

/-- `fromB` agrees with `toA` on the transposed matrix with `a` and `b` swapped. -/
private theorem propagate_fromB_eq_toA (D : V → V → WithTop G) (a b : V) (c : G) :
    ∀ order : List V, (propagate Γ D a b c order).fromB =
      (propagate Γ (fun u v => D v u) b a c order).toA
  | [] => rfl
  | v :: vis => funext fun u => by
    by_cases h : Γ.Adj u v ∧ u ∉ vis <;>
      simp [propagate, tag, h, propagate_weight_eq, propagate_fromB_eq_toA D a b c vis, add_comm]

/-- Once `v` is visited, its `toA` value does not change at `v` or on any later visit. -/
private theorem propagate_toA_append_cons (D : V → V → WithTop G) (a b : V) (c : G) {v : V} :
    ∀ (P L : List V),
      (propagate Γ D a b c (P ++ v :: L)).toA v = (propagate Γ D a b c L).toA v
  | [], _ => by simp [propagate, tag]
  | _ :: P, L => by simp [propagate, tag, propagate_toA_append_cons D a b c P L]

/-- Any unvisited neighbor of a visited vertex `v` already has `toA` at most `D u v + toA v`. -/
private theorem propagate_toA_le_of_mem {D : V → V → WithTop G} {a b : V} {c : G}
    {u v : V} (huv : Γ.Adj u v) : ∀ {vis : List V}, v ∈ vis → u ∉ vis →
      (propagate Γ D a b c vis).toA u ≤ D u v + (propagate Γ D a b c vis).toA v
  | _ :: vis, hv, hu => by
    simp only [List.mem_cons, not_or] at hv hu
    rcases hv with rfl | hv
    · simp [propagate, tag, huv, hu.2, propagate_weight_eq]
    · simp only [propagate, tag, hv, not_true_eq_false, and_false, ↓reduceIte]
      exact (by split_ifs <;> simp : _ ≤ _).trans (propagate_toA_le_of_mem huv hv hu.2)

/-- Duplicate visits in `order` do not change `toA`. -/
private theorem propagate_toA_eraseDups {D : V → V → WithTop G} {a b : V} {c : G} :
    ∀ order : List V, (propagate Γ D a b c order).toA =
      (propagate Γ D a b c order.reverse.eraseDups.reverse).toA
  | [] => rfl
  | v :: vis => funext fun u => by
    by_cases hv : v ∈ vis
    · rw [show (v :: vis).reverse.eraseDups.reverse = vis.reverse.eraseDups.reverse by
        simp [List.eraseDups_append, List.removeAll, hv], ← propagate_toA_eraseDups vis]
      by_cases h : Γ.Adj u v ∧ u ∉ vis
      · simp [propagate, tag, h, propagate_weight_eq, propagate_toA_le_of_mem h.1 hv h.2]
      · simp [propagate, tag, h]
    · simp [List.eraseDups_append, List.removeAll, List.eraseDups_cons, hv, propagate, tag,
        propagate_weight_eq, propagate_toA_eraseDups vis]

omit [DecidableEq V] [DecidableRel Γ.Adj] [AddCommMonoid G] [LinearOrder G] in
/-- Taking one more vertex of `verts` and reversing prepends `verts[k]`. -/
private theorem take_succ_reverse {verts : Array V} {k : Nat} (hk : k < verts.size) :
    (verts.toList.take (k + 1)).reverse = verts[k] :: (verts.toList.take k).reverse := by
  simp [List.take_succ_eq_append_getElem (l := verts.toList) hk]

omit [DecidableEq V] in
/-- Pointwise specification of `relaxInner`. -/
private theorem getElem_relaxInner (D : V → V → WithTop G) (verts : Array V)
    (v : V) (dv : G) (j : Nat)
    (dist : { a : Array (WithTop G) // a.size = verts.size }) (i : Nat) (hi : i < verts.size) :
    (relaxInner Γ D verts v dv j dist).val[i]'(Nat.lt_of_lt_of_eq hi
        (relaxInner Γ D verts v dv j dist).property.symm) =
      if j ≤ i ∧ Γ.Adj verts[i] v then
        min (dist.val[i]'(Nat.lt_of_lt_of_eq hi dist.property.symm)) (D verts[i] v + dv)
      else dist.val[i]'(Nat.lt_of_lt_of_eq hi dist.property.symm) := by
  unfold relaxInner
  split_ifs with hj
  · rw [getElem_relaxInner D verts v dv (j + 1) _ i hi]
    rcases eq_or_ne j i with rfl | hij <;> cases hw : D verts[j] v <;>
      split_ifs <;> simp_all [Array.getElem_set, lt_iff_le_and_ne, WithTop.coe_add]
  · simp [Nat.not_le.mpr (Nat.lt_of_lt_of_le hi (Nat.not_lt.mp hj))]
termination_by verts.size - j

/-- Loop invariant of `relaxOuter`: after visiting `verts[0 .. verts.size)`, every entry matches
`(propagate ... verts.toList.reverse).toA`. -/
private theorem getElem_relaxOuter (D : V → V → WithTop G) (a b : V) (c : G)
    (verts : Array V) (hnd : verts.toList.Nodup) (k : Nat)
    (dist : { a : Array (WithTop G) // a.size = verts.size })
    (hdist : ∀ (i : Nat) (hi : i < verts.size),
      dist.val[i]'(Nat.lt_of_lt_of_eq hi dist.property.symm) =
        (propagate Γ D a b c (verts.toList.take k).reverse).toA verts[i])
    (i : Nat) (hi : i < verts.size) :
    (relaxOuter Γ D verts k dist).val[i]'(Nat.lt_of_lt_of_eq hi
        (relaxOuter Γ D verts k dist).property.symm) =
      (propagate Γ D a b c verts.toList.reverse).toA verts[i] := by
  unfold relaxOuter
  split_ifs with hk
  · refine getElem_relaxOuter D a b c verts hnd (k + 1) _ (fun m hm => ?_) i hi
    simp only [take_succ_reverse hk, propagate, tag]
    cases hdv : dist.val[k]'(Nat.lt_of_lt_of_eq hk dist.property.symm) with
    | top => simp [hdist m hm, (hdist k hk).symm.trans hdv]
    | coe dv =>
      have hmem : verts[m] ∈ verts.toList.take k ↔ m < k := by
        simp [List.mem_take_iff_getElem, ← Array.getElem_toList, hnd.getElem_inj_iff, hm]
      simp only [getElem_relaxInner (hi := hm), hdist m hm, (hdist k hk).symm.trans hdv]
      rcases lt_trichotomy k m with hkm | rfl | hmk
      · simp [Nat.succ_le_of_lt hkm, hmem, hkm.not_gt, propagate_weight_eq]
      · simp
      · simp [Nat.not_le.mpr (Nat.lt_succ_of_lt hmk), hmem.mpr hmk]
  · simpa [List.take_of_length_le (Nat.not_lt.mp hk)] using hdist i hi
termination_by verts.size - k

/-- `queryOutside` reproduces `(propagate ... verts.toList.reverse).toA u` for `u ∉ verts`. -/
private theorem queryOutside_eq (D : V → V → WithTop G) (a b : V) (c : G)
    (verts : Array V) (dist : { a : Array (WithTop G) // a.size = verts.size })
    (hdist : ∀ (i : Nat) (hi : i < verts.size),
      dist.val[i]'(Nat.lt_of_lt_of_eq hi dist.property.symm) =
        (propagate Γ D a b c verts.toList.reverse).toA verts[i])
    {u : V} (hu : u ∉ verts) (k : Nat) :
    queryOutside Γ D verts dist u k
      ((propagate Γ D a b c (verts.toList.take k).reverse).toA u) =
      (propagate Γ D a b c verts.toList.reverse).toA u := by
  by_cases hk : k < verts.size
  · rw [queryOutside, dite_eq_left hk]
    have hkv := hdist k hk
    rw [← List.take_append_drop (k + 1) verts.toList, List.reverse_append, take_succ_reverse hk,
      propagate_toA_append_cons] at hkv
    convert queryOutside_eq D a b c verts dist hdist hu (k + 1) using 2
    cases hdv : dist.val[k]'(Nat.lt_of_lt_of_eq hk dist.property.symm) <;>
      cases hw : D u verts[k] <;>
      simp [take_succ_reverse hk, propagate, tag, ← hkv, hdv, hw, propagate_weight_eq,
        WithTop.coe_add, mt (Array.mem_def.mpr ∘ List.mem_of_mem_take) hu]
  · simp [queryOutside, hk, List.take_of_length_le (Nat.not_lt.mp hk)]
termination_by verts.size - k

/-- `queryDist` on `relaxDist` agrees pointwise with `(propagate ... order).toA`. -/
private theorem queryDist_eq (D : V → V → WithTop G) (a b : V) (c : G) (order : List V) (u : V) :
    queryDist Γ D a order.reverse.eraseDups.toArray
      (relaxDist Γ D a order.reverse.eraseDups.toArray) u =
      (propagate Γ D a b c order).toA u := by
  let verts := order.reverse.eraseDups.toArray
  rw [propagate_toA_eraseDups, queryDist, relaxDist]
  have hdist := getElem_relaxOuter (Γ := Γ) D a b c verts List.nodup_eraseDups 0
    ⟨verts.map fun v => if v = a then 0 else ⊤, Array.size_map⟩ fun i hi => by simp [propagate]
  cases h : verts.finIdxOf? u with
  | some i => exact (hdist i.val i.isLt).trans (congrArg _ (Array.finIdxOf?_eq_some_iff.mp h).1)
  | none => exact queryOutside_eq D a b c verts _ hdist (Array.finIdxOf?_eq_none_iff.mp h) 0

/-- `propagate` agrees unconditionally with its array-backed compiler implementation
`propagateImpl`. -/
@[csimp] theorem propagate_eq_propagateImpl : @propagate = @propagateImpl := by
  funext V G _ Γ _ _ _ D a b c order
  have hA := funext (queryDist_eq (Γ := Γ) D a b c order)
  have hB := (funext (queryDist_eq (Γ := Γ) (fun u v => D v u) b a c order)).trans
    (propagate_fromB_eq_toA D a b c order).symm
  refine (State.mk.injEq ..).mpr ⟨funext fun i => funext fun j => ?_, hA.symm, hB.symm⟩
  simp only [propagate_weight_eq]
  set verts := order.reverse.eraseDups.toArray
  have hmem {x : V} : x ∈ verts ↔ x ∈ order := by simp [verts]
  by_cases hij : Γ.Adj i j
  · cases hi : verts.finIdxOf? i with
    | none => simp [hij, hmem.not.mp (Array.finIdxOf?_eq_none_iff.mp hi)]
    | some ii => cases hj : verts.finIdxOf? j with
      | none => simp [hij, hmem.not.mp (Array.finIdxOf?_eq_none_iff.mp hj)]
      | some jj =>
        simp only [hij, ← hA, ← hB, queryDist, hi, hj, and_self, ↓reduceIte, verts,
          hmem.mp ((Array.finIdxOf?_eq_some_iff.mp hi).1 ▸ Array.getElem_mem ii.isLt),
          hmem.mp ((Array.finIdxOf?_eq_some_iff.mp hj).1 ▸ Array.getElem_mem jj.isLt)]
  · simp [hij]

variable (Γ) in
/-- **Incremental partial path consistency**: tighten the bound of `D` from `a` to `b` to `c`, where
`vs` lists all vertices, possibly more than once. The result is `none` if the network becomes
inconsistent. -/
@[expose] def tighten (vs : List V) (D : V → V → WithTop G) (a b : V) (c : G) :
    Option (V → V → WithTop G) :=
  if c + D b a < 0 then none
  else if D a b < c then some D
  else some (propagate Γ D a b c
    (MaximumCardinalitySearch.search Γ [b, a] (vs.filter fun v => v ≠ a ∧ v ≠ b))).weight

end Algorithm

variable [AddCommMonoid G] [LinearOrder G] {D d : V → V → WithTop G} {a b : V} {c : G}

/-- What holds after the visits `vis`, for the distances `d` of `D`. The stored distances are never
too small. For visited vertices the distance to `a` is right, and the distance from `b` is right or
some shortest path from `b` leads through `a`. The entries between visited neighbors are up to date.
-/
private structure Invariant (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (D d : V → V → WithTop G) (a b : V) (c : G) (vis : List V) (s : State V G) : Prop where
  toA_ge : ∀ u, d u a ≤ s.toA u
  fromB_ge : ∀ u, d b u ≤ s.fromB u
  toA_le : ∀ u, u ∉ vis → ∀ x ∈ vis, Γ.Adj u x → s.toA u ≤ D u x + d x a
  fromB_le : ∀ u, u ∉ vis → ∀ x ∈ vis, Γ.Adj u x → s.fromB u ≤ s.fromB x + D x u
  toA_root : s.toA a ≤ 0
  fromB_root : s.fromB b ≤ 0
  toA_eq : ∀ u ∈ vis, s.toA u = d u a
  fromB_eq : ∀ u ∈ vis, s.fromB u ≤ d b u ∨ d b a + d a u ≤ d b u
  weight_eq : ∀ i j, s.weight i j =
    if Γ.Adj i j ∧ i ∈ vis ∧ j ∈ vis then min (D i j) (d i a + c + d b j) else D i j

omit [DecidableRel Γ.Adj] in
/-- The invariant holds before the first visit. -/
private theorem invariant_nil (hd : IsDistanceMatrix d) (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    Invariant Γ D d a b c [] (propagate Γ D a b c []) where
  toA_ge u := by by_cases h : u = a <;> simp [propagate, h, hd.self]
  fromB_ge u := by by_cases h : u = b <;> simp [propagate, h, hd.self]
  toA_le := by simp
  fromB_le := by simp
  toA_root := by simp [propagate]
  fromB_root := by simp [propagate]
  toA_eq := by simp
  fromB_eq := by simp
  weight_eq := by simp [propagate]

section Ordered

variable [IsOrderedAddMonoid G]

/-- A visit keeps the invariant, if shortest paths between `v` and the ends of the tightened arc can
use a visited neighbor of `v`. -/
private theorem Invariant.tag (hd : IsDistanceMatrix d)
    (hdD : ∀ i j, Γ.Adj i j → d i j = D i j) (hc : 0 ≤ c + d b a) {vis : List V}
    {s : State V G} (h : Invariant Γ D d a b c vis s) {v : V} (hv : v ∉ vis)
    (hA : v = a ∨ d v a = ⊤ ∨ ∃ x ∈ vis, Γ.Adj v x ∧ d v a = D v x + d x a)
    (hB : v = a ∨ v = b ∨ d b v = ⊤ ∨ ∃ x ∈ vis, Γ.Adj v x ∧ d b v = d b x + D x v) :
    Invariant Γ D d a b c (v :: vis) (tag Γ c vis v s) := by
  have hwv (u : V) : s.weight u v = D u v := by rw [h.weight_eq]; simp [hv]
  have hvw (u : V) : s.weight v u = D v u := by rw [h.weight_eq]; simp [hv]
  have htoA : s.toA v = d v a := by
    refine le_antisymm ?_ (h.toA_ge v)
    rcases hA with rfl | hA | ⟨x, hx, hvx, hA⟩
    · exact h.toA_root.trans_eq (hd.self v).symm
    · exact hA ▸ le_top
    · exact hA ▸ h.toA_le v hv x hx hvx
  have hfromB : s.fromB v ≤ d b v ∨ d b a + d a v ≤ d b v := by
    rcases hB with rfl | rfl | hB | ⟨x, hx, hvx, hB⟩
    · exact .inr (by rw [hd.self, add_zero])
    · exact .inl (h.fromB_root.trans_eq (hd.self v).symm)
    · exact .inl (hB ▸ le_top)
    · rcases h.fromB_eq x hx with h' | h'
      · exact .inl ((h.fromB_le v hv x hx hvx).trans (hB ▸ add_le_add_left h' _))
      · refine .inr ((add_le_add_right (hd.tri a v x) _).trans ?_)
        rw [← add_assoc, hB, hdD x v hvx.symm]
        exact add_le_add_left h' _
  have hmin {i j : V} (hij : Γ.Adj i j) (hi : s.toA i = d i a)
      (hj : s.fromB j ≤ d b j ∨ d b a + d a j ≤ d b j) :
      min (D i j) (s.toA i + c + s.fromB j) = min (D i j) (d i a + c + d b j) := by
    rw [hi]
    rcases hj with hj | hj
    · rw [hj.antisymm (h.fromB_ge j)]
    · have key : D i j ≤ d i a + c + d b j := by
        rw [← hdD i j hij]
        calc d i j ≤ d i a + d a j := hd.tri i j a
          _ ≤ d i a + ((c + d b a) + d a j) := add_le_add_right (le_add_of_nonneg_left hc) _
          _ = d i a + c + (d b a + d a j) := by simp only [add_assoc]
          _ ≤ _ := add_le_add_right hj _
      rw [min_eq_left key, min_eq_left (key.trans (add_le_add_right (h.fromB_ge j) _))]
  have hA_le (u : V) : (IncrementalPathConsistency.tag Γ c vis v s).toA u ≤ s.toA u := by
    simp only [IncrementalPathConsistency.tag]; split_ifs <;> simp
  have hB_le (u : V) : (IncrementalPathConsistency.tag Γ c vis v s).fromB u ≤ s.fromB u := by
    simp only [IncrementalPathConsistency.tag]; split_ifs <;> simp
  refine ⟨fun u => ?_, fun u => ?_, fun u hu x hx hux => ?_, fun u hu x hx hux => ?_,
    (hA_le a).trans h.toA_root, (hB_le b).trans h.fromB_root,
    fun u hu => ?_, fun u hu => ?_, fun i j => ?_⟩
  · simp only [IncrementalPathConsistency.tag]
    split_ifs with hu
    · refine le_min (h.toA_ge u) ?_
      rw [hwv, htoA, ← hdD u v hu.1]
      exact hd.tri u a v
    · exact h.toA_ge u
  · simp only [IncrementalPathConsistency.tag]
    split_ifs with hu
    · refine le_min (h.fromB_ge u) ?_
      rw [hvw, ← hdD v u hu.1.symm]
      exact (hd.tri b u v).trans (add_le_add_left (h.fromB_ge v) _)
    · exact h.fromB_ge u
  · simp only [List.mem_cons, not_or] at hu
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [IncrementalPathConsistency.tag]
      rw [ite_eq_left ⟨hux, hu.2⟩, hwv, htoA]
      exact min_le_right _ _
    · exact (hA_le u).trans (h.toA_le u hu.2 x hx hux)
  · simp only [List.mem_cons, not_or] at hu
    have hx' : (IncrementalPathConsistency.tag Γ c vis v s).fromB x = s.fromB x := by
      rcases List.mem_cons.mp hx with rfl | hx <;> simp [IncrementalPathConsistency.tag, *]
    rw [hx']
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [IncrementalPathConsistency.tag]
      rw [ite_eq_left ⟨hux, hu.2⟩, hvw]
      exact min_le_right _ _
    · exact (hB_le u).trans (h.fromB_le u hu.2 x hx hux)
  · rcases List.mem_cons.mp hu with rfl | hu
    · simpa [IncrementalPathConsistency.tag] using htoA
    · simpa [IncrementalPathConsistency.tag, hu] using h.toA_eq u hu
  · rcases List.mem_cons.mp hu with rfl | hu
    · simpa [IncrementalPathConsistency.tag] using hfromB
    · simpa [IncrementalPathConsistency.tag, hu] using h.fromB_eq u hu
  · simp only [IncrementalPathConsistency.tag, h.weight_eq i j, List.mem_cons]
    by_cases hij : Γ.Adj i j
    · by_cases hi : i = v <;> by_cases hj : j = v
      · exact (hij.ne (hi.trans hj.symm)).elim
      · subst hi
        by_cases hj' : j ∈ vis
        · simpa [hij, hj, hv, hj'] using hmin hij htoA (h.fromB_eq j hj')
        · simp [hj, hv, hj']
      · subst hj
        by_cases hi' : i ∈ vis
        · simpa [hij, hi, hv, hi'] using hmin hij (h.toA_eq i hi') hfromB
        · simp [hi, hv, hi']
      · simp [hij, hi, hj]
    · simp [hij]

omit [DecidableEq V] [DecidableRel Γ.Adj] in
/-- The first two visits can be swapped. -/
private theorem isPerfectEliminationOrder_swap {a b : V} : ∀ {T : List V},
    IsPerfectEliminationOrder Γ (T ++ [b, a]) → IsPerfectEliminationOrder Γ (T ++ [a, b])
  | [], h => by
    have hab : a ≠ b := by simpa [eq_comm] using h.nodup
    refine ((IsPerfectEliminationOrder.cons ⟨.nil, fun i => i.elim0⟩ (by simp)
      (by simp)).cons (σ := [b]) (by simpa using hab) ?_)
    simp +contextual
  | v :: T, h => by
    have hmem {x : V} : x ∈ T ++ [a, b] ↔ x ∈ T ++ [b, a] := by simp [or_comm]
    exact (isPerfectEliminationOrder_swap h.of_cons).cons
      (fun hv => (List.nodup_cons.mp h.nodup).1 (hmem.mp hv))
      fun x hx y hy hvx hvy hxy => h.adj_of_cons (hmem.mp hx) (hmem.mp hy) hxy hvx hvy

omit [DecidableEq V] in
/-- The visits before `v`, in an order that starts with `a` and `b`. -/
private theorem suffix_cases {v : V} {vis : List V} : ∀ {T : List V}, v :: vis <:+ T ++ [b, a] →
    v = a ∧ vis = [] ∨ v = b ∧ vis = [a] ∨ ∃ W, vis = W ++ [b, a] ∧ v :: W <:+ T
  | [], h => by
    simp only [List.nil_append, List.suffix_cons_iff, List.cons.injEq, List.suffix_nil,
      List.cons_ne_nil, or_false] at h
    tauto
  | t :: T, h => by
    rcases List.suffix_cons_iff.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact .inr (.inr ⟨T, rfl, List.suffix_rfl⟩)
    · exact (suffix_cases h).imp_right (.imp_right fun ⟨W, hW, h⟩ =>
        ⟨W, hW, h.trans (List.suffix_cons _ _)⟩)

omit [DecidableEq V] [DecidableRel Γ.Adj] in
/-- Along a perfect elimination order that ends with `b` and `a`, a shortest path from `v` to `a`
starts with an arc to a later vertex, unless `v = a` or there is no path. -/
theorem exists_first_arc (hD : IsPartiallyPathConsistent Γ D) (hd : IsShortestDistanceMatrix D d)
    {T : List V} (hT : IsPerfectEliminationOrder Γ (T ++ [b, a])) (hmem : ∀ v, v ∈ T ++ [b, a])
    {v : V} {vis : List V} (hs : v :: vis <:+ T ++ [b, a]) :
    v = a ∨ d v a = ⊤ ∨ ∃ x ∈ vis, Γ.Adj v x ∧ d v a = D v x + d x a := by
  have key {W : List V} (hW : v :: W <:+ T ++ [b]) :=
    hD.exists_adj_eq_add hd (T := T ++ [b]) (a := a) (by simpa using hT) (by simpa using hmem) hW
  rcases suffix_cases hs with ⟨h, -⟩ | ⟨rfl, rfl⟩ | ⟨W, rfl, hW⟩
  · exact .inl h
  · exact .inr (key (W := []) (List.suffix_append _ _))
  · refine .inr ((key (W := W ++ [b]) ?_).imp_right (by simp))
    obtain ⟨p, rfl⟩ := hW
    exact ⟨p, by simp⟩

omit [DecidableEq V] [DecidableRel Γ.Adj] in
/-- Along a perfect elimination order that ends with `b` and `a`, a shortest path from `b` to `v`
ends with an arc from a later vertex, unless `v = b`, there is no path, or `v = a`. The last case is
left out because `a` comes after `b`. -/
theorem exists_last_arc (hD : IsPartiallyPathConsistent Γ D) (hd : IsShortestDistanceMatrix D d)
    {T : List V} (hT : IsPerfectEliminationOrder Γ (T ++ [b, a])) (hmem : ∀ v, v ∈ T ++ [b, a])
    {v : V} {vis : List V} (hs : v :: vis <:+ T ++ [b, a]) :
    v = a ∨ v = b ∨ d b v = ⊤ ∨ ∃ x ∈ vis, Γ.Adj v x ∧ d b v = d b x + D x v := by
  rcases suffix_cases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨W, rfl, hW⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ((hD.flip.exists_adj_eq_add hd.flip (T := T ++ [a]) (a := b)
      (by simpa using isPerfectEliminationOrder_swap hT)
      (fun v => by simpa [or_comm] using hmem v) (v := v) (T' := W ++ [a]) ?_).imp_right ?_))
    · obtain ⟨p, rfl⟩ := hW
      exact ⟨p, by simp⟩
    · rintro ⟨x, hx, hvx, h⟩
      exact ⟨x, by simp at hx ⊢; tauto, hvx, h.trans (add_comm _ _)⟩

/-- The invariant holds throughout. -/
private theorem invariant_propagate
    (hD : IsPartiallyPathConsistent Γ D) (hd : IsShortestDistanceMatrix D d)
    (hdD : ∀ i j, Γ.Adj i j → d i j = D i j) (hc : 0 ≤ c + d b a) {T : List V}
    (hT : IsPerfectEliminationOrder Γ (T ++ [b, a])) (hmem : ∀ v, v ∈ T ++ [b, a]) :
    ∀ vis, vis <:+ T ++ [b, a] → Invariant Γ D d a b c vis (propagate Γ D a b c vis)
  | [], _ => invariant_nil hd.toIsDistanceMatrix Γ
  | _ :: vis, hs =>
    (invariant_propagate hD hd hdD hc hT hmem vis ((List.suffix_cons _ _).trans hs)).tag
      hd.toIsDistanceMatrix hdD hc (List.nodup_cons.mp (hT.nodup.sublist hs.sublist)).1
      (exists_first_arc hD hd hT hmem hs) (exists_last_arc hD hd hT hmem hs)

/-- The entries after the visits `vis`, for the distances `d` of `D`: those between two visited
vertices are up to date, and the others are unchanged. -/
theorem propagate_weight (hD : IsPartiallyPathConsistent Γ D) (hd : IsShortestDistanceMatrix D d)
    (hc : 0 ≤ c + d b a) {T : List V}
    (hT : IsPerfectEliminationOrder Γ (T ++ [b, a])) (hmem : ∀ v, v ∈ T ++ [b, a]) {vis : List V}
    (hs : vis <:+ T ++ [b, a]) (i j : V) :
    (propagate Γ D a b c vis).weight i j =
      if Γ.Adj i j ∧ i ∈ vis ∧ j ∈ vis then min (D i j) (d i a + c + d b j) else D i j :=
  (invariant_propagate hD hd (fun _ _ => hD.eq_of_adj (hT.isChordal hmem) hd) hc hT hmem vis
    hs).weight_eq i j

/-- **The output of the algorithm**, for the distances `d` of `D`. -/
theorem tighten_eq_some {vs : List V} (hΓ : IsChordal Γ) (hD : IsPartiallyPathConsistent Γ D)
    (hd : IsShortestDistanceMatrix D d) (hc : 0 ≤ c + D b a) (hab : Γ.Adj a b)
    (hvs : ∀ v, v ∈ vs) : tighten Γ vs D a b c = some fun i j =>
      if Γ.Adj i j then min (D i j) (d i a + c + d b j) else D i j := by
  have hdD {i j : V} : Γ.Adj i j → d i j = D i j := hD.eq_of_adj hΓ hd
  rw [tighten, ite_eq_right hc.not_gt]
  split_ifs with hlt
  · congr! 3 with i j
    split_ifs with hij
    · rw [← hdD hij, min_eq_left (hd.le_add_add ((hdD hab).trans_le hlt.le) i j)]
    · rfl
  obtain ⟨hsearch, ⟨T, hT⟩, hmem⟩ := MaximumCardinalitySearch.isSearchOrder_search (G := Γ) [b, a]
    (vs.filter fun v => v ≠ a ∧ v ≠ b) (MaximumCardinalitySearch.isSearchOrder_pair hab.symm)
    fun v => by simp [hvs, and_comm]
  congr 1
  funext i j
  rw [propagate_weight hD hd (by rwa [hdD hab.symm]) (hT ▸ hsearch.isPerfectEliminationOrder hΓ)
    (hT ▸ hmem) (hT ▸ List.suffix_rfl)]
  simp only [hmem, and_true]

omit [DecidableEq V] in
/-- The distances after tightening one arc. -/
private theorem isDistanceMatrix_min (hd : IsDistanceMatrix d) (hc : 0 ≤ c + d b a) :
    IsDistanceMatrix fun i j => min (d i j) (d i a + c + d b j) := by
  have hback (k : V) : (0 : WithTop G) ≤ d k a + c + d b k :=
    calc (0 : WithTop G) ≤ c + (d b k + d k a) := hc.trans (add_le_add_right (hd.tri b a k) _)
      _ = _ := by abel
  refine ⟨fun i => by simpa [hd.self] using hback i, fun i j k => ?_⟩
  have h₁ : d i a + c + d b j ≤ d i k + (d k a + c + d b j) :=
    calc _ ≤ d i k + d k a + c + d b j :=
          add_le_add_left (add_le_add_left (hd.tri i a k) _) _
      _ = _ := by simp only [add_assoc]
  have h₂ : d i a + c + d b j ≤ d i a + c + d b k + d k j :=
    (add_le_add_right (hd.tri b j k) _).trans_eq (add_assoc _ _ _).symm
  rcases min_choice (d i k) (d i a + c + d b k) with h | h <;>
    rcases min_choice (d k j) (d k a + c + d b j) with h' | h' <;> rw [h, h']
  · exact (min_le_left _ _).trans (hd.tri i j k)
  · exact (min_le_right _ _).trans h₁
  · exact (min_le_right _ _).trans h₂
  · refine (min_le_right _ _).trans ?_
    calc d i a + c + d b j ≤ (d k a + c + d b k) + (d i a + c + d b j) :=
          le_add_of_nonneg_left (hback k)
      _ = _ := by abel

variable {vs : List V} {D' : V → V → WithTop G}

/-- The output is partially path-consistent. It lies below the tightened network, and every distance
matrix below the tightened network lies below it. -/
private theorem tighten_spec (hΓ : IsChordal Γ) (hD : IsPartiallyPathConsistent Γ D)
    (hab : Γ.Adj a b) (hvs : ∀ v, v ∈ vs) (h : tighten Γ vs D a b c = some D') :
    IsPartiallyPathConsistent Γ D' ∧ (∀ i j, D' i j ≤ tightenArc D a b (c : WithTop G) i j) ∧
      ∀ e, IsDistanceMatrix e → (∀ i j, e i j ≤ tightenArc D a b (c : WithTop G) i j) →
        ∀ i j, e i j ≤ D' i j := by
  have := Finite.of_finite_univ (vs.finite_toSet.subset fun v _ => hvs v)
  obtain ⟨d, hd, hdD⟩ := hD.exists_isShortestDistanceMatrix hΓ
  have hc : 0 ≤ c + D b a := not_lt.mp fun hc => by simp [tighten, hc] at h
  rw [tighten_eq_some hΓ hD hd hc hab hvs, Option.some.injEq] at h
  have hw (i j : V) := (congrFun₂ h i j).symm
  have hd' := isDistanceMatrix_min hd.toIsDistanceMatrix (hdD b a hab.symm ▸ hc)
  have hw' {i j : V} (hij : Γ.Adj i j) : D' i j = min (d i j) (d i a + c + d b j) := by
    rw [hw, ite_eq_left hij, hdD i j hij]
  refine ⟨isPartiallyPathConsistent_of_isDistanceMatrix (fun i => by simp [hw, hD.self])
    (fun i j hij hadj => by simp [hw, hadj, hD.eq_top i j hij]) hd' fun i j hij => (hw' hij).symm,
    le_tightenArc_iff.mpr ⟨fun i j => ?_, ?_⟩, fun e he hle i j => ?_⟩
  · rw [hw]
    split_ifs
    exacts [min_le_left _ _, le_rfl]
  · simpa [hd.self] using (hw' hab).trans_le (min_le_right _ _)
  · obtain ⟨heD, hec⟩ := le_tightenArc_iff.mp hle
    have hed := he.le_of_isRealizedByWalks heD hd.walk
    rw [hw]
    split_ifs
    · refine le_min (heD i j) ?_
      calc e i j ≤ e i a + (e a b + e b j) :=
            (he.tri i j a).trans (add_le_add_right (he.tri a j b) _)
        _ ≤ d i a + (c + d b j) := add_le_add (hed i a) (add_le_add hec (hed b j))
        _ = _ := (add_assoc _ _ _).symm
    · exact heD i j

/-- **Partial path consistency is restored** (compare [PlankenDeWeerdtYorkeSmith2010], Theorem 3).
-/
theorem isPartiallyPathConsistent_of_tighten_eq_some (hΓ : IsChordal Γ)
    (hD : IsPartiallyPathConsistent Γ D) (hab : Γ.Adj a b) (hvs : ∀ v, v ∈ vs)
    (h : tighten Γ vs D a b c = some D') : IsPartiallyPathConsistent Γ D' :=
  (tighten_spec hΓ hD hab hvs h).1

end Ordered

variable [IsOrderedCancelAddMonoid G] {vs : List V} {D' : V → V → WithTop G}

/-- **The output has the schedules of the tightened network.** -/
theorem isFeasiblePotential_iff_of_tighten_eq_some (hΓ : IsChordal Γ)
    (hD : IsPartiallyPathConsistent Γ D) (hab : Γ.Adj a b) (hvs : ∀ v, v ∈ vs)
    (h : tighten Γ vs D a b c = some D') {s : V → G} :
    (distanceGraph D').IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧ s b ≤ s a + c := by
  have := Finite.of_finite_univ (vs.finite_toSet.subset fun v _ => hvs v)
  obtain ⟨-, hle, hgreat⟩ := tighten_spec hΓ hD hab hvs h
  rw [← isFeasiblePotential_tightenArc_iff]
  constructor <;> intro hs
  · exact isFeasiblePotential_distanceGraph_iff.mpr fun i j =>
      (isFeasiblePotential_distanceGraph_iff.mp hs i j).trans (add_le_add_right (hle i j) _)
  · obtain ⟨e, he⟩ := exists_isShortestDistanceMatrix_iff.mpr ⟨s, hs⟩
    exact isFeasiblePotential_distanceGraph_iff.mpr fun i j =>
      (isFeasiblePotential_distanceGraph_iff.mp (he.isFeasiblePotential_iff.mp hs) i j).trans
        (add_le_add_right (hgreat e he.toIsDistanceMatrix he.le i j) _)

/-- **Inconsistency is detected**: the algorithm returns `none` exactly when no schedule meets the
new bound. -/
theorem tighten_eq_none_iff (hΓ : IsChordal Γ) (hD : IsPartiallyPathConsistent Γ D)
    (hab : Γ.Adj a b) (hvs : ∀ v, v ∈ vs) :
    tighten Γ vs D a b c = none ↔
      ¬∃ s : V → G, (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧ s b ≤ s a + c := by
  have := Finite.of_finite_univ (vs.finite_toSet.subset fun v _ => hvs v)
  constructor
  · rintro h ⟨s, hs, hsab⟩
    have hc : (c : WithTop G) + D b a < 0 := by
      by_contra hc
      simp only [tighten, hc, ite_false] at h
      split_ifs at h
    have hba := isFeasiblePotential_distanceGraph_iff.mp hs b a
    cases hw : D b a with
    | top => simp [hw] at hc
    | coe w =>
      rw [hw] at hc hba
      norm_cast at hc hba
      have := add_le_add hsab hba
      rw [show s a + c + (s b + w) = s b + s a + (c + w) by abel, le_add_iff_nonneg_right] at this
      exact this.not_gt hc
  · intro h
    by_contra hne
    obtain ⟨D', hD'⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨d', hd', -⟩ :=
      (tighten_spec hΓ hD hab hvs hD').1.exists_isShortestDistanceMatrix hΓ
    obtain ⟨s, hs⟩ := exists_isShortestDistanceMatrix_iff.mp ⟨d', hd'⟩
    exact h ⟨s, (isFeasiblePotential_iff_of_tighten_eq_some hΓ hD hab hvs hD').mp hs⟩

/-- **The output holds the shortest distances of the tightened network**, on the edges. -/
theorem exists_isShortestDistanceMatrix_of_tighten_eq_some (hΓ : IsChordal Γ)
    (hD : IsPartiallyPathConsistent Γ D) (hab : Γ.Adj a b) (hvs : ∀ v, v ∈ vs)
    (h : tighten Γ vs D a b c = some D') :
    ∃ e, IsShortestDistanceMatrix (tightenArc D a b (c : WithTop G)) e ∧
      ∀ i j, Γ.Adj i j → e i j = D' i j := by
  have := Finite.of_finite_univ (vs.finite_toSet.subset fun v _ => hvs v)
  obtain ⟨hD', hle, hgreat⟩ := tighten_spec hΓ hD hab hvs h
  obtain ⟨d', hd', hdD'⟩ := hD'.exists_isShortestDistanceMatrix hΓ
  obtain ⟨s, hs⟩ := exists_isShortestDistanceMatrix_iff.mp ⟨d', hd'⟩
  obtain ⟨e, he⟩ := exists_isShortestDistanceMatrix_iff.mpr ⟨s,
    isFeasiblePotential_tightenArc_iff.mpr
      ((isFeasiblePotential_iff_of_tighten_eq_some hΓ hD hab hvs h).mp hs)⟩
  refine ⟨e, he, fun i j hij => le_antisymm (hgreat e he.toIsDistanceMatrix he.le i j) ?_⟩
  rw [← hdD' i j hij]
  exact hd'.toIsDistanceMatrix.le_of_isRealizedByWalks (fun i j => (hd'.le i j).trans (hle i j))
    he.walk i j

/-! ### Examples -/

/-- The path `0 - 1 - 2`, with both bounds `5` on each edge. -/
private def path (i j : Fin 3) : WithTop ℤ :=
  if i = j then 0 else if (SimpleGraph.pathGraph 3).Adj i j then 5 else ⊤

/-- The stored distance from `b` can be wrong: for `a = 1` and `b = 2`, the vertex `0` is at
distance `10` from `2`, through `a`, but the algorithm stores `⊤` when it visits `0`. -/
private example :
    (propagate (SimpleGraph.pathGraph 3) path 1 2 (3 : ℤ) [2, 1]).fromB 0 = ⊤ ∧
      path 2 1 + path 1 0 = 10 := by decide

/-- The complete graph on three vertices, with all bounds `5`. -/
private def triangle (i j : Fin 3) : WithTop ℤ := if i = j then 0 else 5

/-- Tightening the bound from `0` to `1` to `-4` lowers two more entries. -/
private example : (propagate (⊤ : SimpleGraph (Fin 3)) triangle 0 1 (-4 : ℤ) [2, 1, 0]).weight =
    fun i j => if i = j then 0 else if i = 0 ∧ j = 1 then -4 else
      if i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 1 then 1 else 5 := by decide

/-- The theorems apply to this network. -/
private example {D' : Fin 3 → Fin 3 → WithTop ℤ}
    (h : tighten (⊤ : SimpleGraph (Fin 3)) [0, 1, 2] triangle 0 1 (-4) = some D') :
    IsPartiallyPathConsistent ⊤ D' :=
  isPartiallyPathConsistent_of_tighten_eq_some
    (IsPerfectEliminationOrder.isChordal (σ := [0, 1, 2])
      (isPerfectEliminationOrder_iff_fin.mpr (by decide)) (by decide))
    ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide) h

/-- A bound of `-6` contradicts the bound `5` in the other direction. -/
private example : tighten (⊤ : SimpleGraph (Fin 3)) [0, 1, 2] triangle 0 1 (-6 : ℤ) = none :=
  ite_eq_left (by decide)

end IncrementalPathConsistency

end Cslib.Algorithms.TemporalNetworks
