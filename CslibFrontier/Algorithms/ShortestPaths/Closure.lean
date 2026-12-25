/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix
public import CslibFrontier.Algorithms.ShortestPaths.Semiring
public import Mathlib.Algebra.Tropical.Basic
import Batteries.Data.Vector.Lemmas

/-!
# Closing a matrix, or finding a negative closed walk

Floyd–Warshall for matrices `D : V → V → WithTop G` that may have negative closed walks. The rounds
(`relax`) go through the pivots of a list in turn (`close`). Before the round through a pivot `k`,
the run stops if the current entry `D k k` is negative. The answer is certified either way:

* a stop at `k` comes with a closed walk at `k` of negative weight in the original graph
  (`exists_isWalk_walkWeight_neg_of_close_eq_inl`);
* a closed matrix satisfies the triangle inequality through every pivot
  (`le_add_of_close_eq_inr`), lies below the original (`le_of_close_eq_inr`), and its finite entries
  are weights of walks (`exists_isWalk_walkWeight_eq_of_close_eq_inr`).

With every vertex a pivot and the diagonal set to `0`, a closed matrix holds the shortest distances
(`isShortestDistanceMatrix_zeroDiag_of_close_eq_inr`).

`CslibFrontier.Algorithms.ShortestPaths.FloydWarshall` has the rounds over a semiring, for matrices
without negative closed walks. Here that is not assumed, but decided.

The proof has no paths in it beyond single arcs and their concatenation. While `D k k` is not
negative, a round through `k` leaves row and column `k` alone, so each new entry is the old one or
a sum of two old ones. From that the triangle inequality through `k` follows, and the ones already
established survive.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.relax`: one Floyd–Warshall round through a vertex; the semiring
  round `fwStep` over `MinTropical (WithTop G)` (`relax_eq_fwStep`).
* `Cslib.Algorithms.ShortestPaths.close`: the rounds through a list of pivots, stopping at a
  negative diagonal entry; `Cslib.Algorithms.ShortestPaths.closeWith` is its loop on any
  representation of the matrix, such as an array.

## Main results

* `Cslib.Algorithms.ShortestPaths.exists_isWalk_walkWeight_neg_of_close_eq_inl`: a stop is a
  negative closed walk.
* `Cslib.Algorithms.ShortestPaths.isShortestDistanceMatrix_zeroDiag_of_close_eq_inr`: closing
  through every vertex gives the shortest distances.
* `Cslib.Algorithms.ShortestPaths.exists_isShortestDistanceMatrix_iff_walkWeight_nonneg`: shortest
  distances exist exactly when no closed walk has negative weight.

## References

* [R. W. Floyd, *Algorithm 97: Shortest path*][Floyd1962].
* [R. K. Ahuja, T. L. Magnanti and J. B. Orlin, *Network Flows*][AhujaMagnantiOrlin1993],
  Section 5.6 (pp. 148-149): detecting a negative cycle by the sign of a diagonal entry.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {V G : Type*} [AddCommMonoid G] [LinearOrder G]

/-! ### The algorithm -/

/-- One Floyd–Warshall round through `k`: every entry becomes the shorter of itself and the walk
through `k`.

This is `fwStep` over `MinTropical (WithTop G)` (`relax_eq_fwStep`), kept on `WithTop G` itself:
the stop rule compares a diagonal entry with `0` and its proofs add inequalities in `G`. Stated
over `MinTropical`, the same rule reads `D k k < 1`, with `+` as `min` and `*` as addition. -/
@[expose] def relax (D : V → V → WithTop G) (k : V) : V → V → WithTop G :=
  fun i j => min (D i j) (D i k + D k j)

/-- A round is the semiring Floyd–Warshall round over the min-tropical semiring. -/
theorem relax_eq_fwStep (D : V → V → WithTop G) (k : V) :
    relax D k = fun i j =>
      MinTropical.untrop (fwStep (fun i j => MinTropical.trop (D i j)) k i j) := by
  funext i j
  simp [relax, fwStep, MinTropical.untrop_add]

/-- The loop of `close`, on any representation `M` of a matrix that has its entries and its
round given by `entry` and `step`: rounds through the pivots in order, stopping before the round
through the first pivot whose current diagonal entry is negative. -/
@[expose] def closeWith {M : Type*} (entry : M → V → V → WithTop G) (step : M → V → M) :
    M → List V → V ⊕ M
  | D, [] => .inr D
  | D, k :: ks => if entry D k k < 0 then .inl k else closeWith entry step (step D k) ks

/-- Floyd–Warshall rounds through the pivots in order, stopping before the round
through the first pivot whose current diagonal entry is negative. Pivots may come in any order
and may repeat. -/
@[expose] def close : (V → V → WithTop G) → List V → V ⊕ (V → V → WithTop G) :=
  closeWith (fun D => D) relax

/-- Ternary discriminating-coordinate tree indexing rows or columns of the initial pivot matrix. -/
private inductive PivotLookupTree (G : Type*) (m : ℕ) where
  | empty
  | leaf (idx : Fin m)
  | node (coord : Fin m) (piv : WithTop G) (lt eq gt : PivotLookupTree G m)

/-- Finds the first coordinate `≥ c` where `idxs` is not constant and returns a splitting pivot. -/
private def findDiffCoord {m : ℕ} (get : Fin m → Fin m → WithTop G)
    (idxs : Array (Fin m)) (h0 : 0 < idxs.size) (c : ℕ) : Option (Fin m × WithTop G) :=
  if hc : c < m then
    let cf : Fin m := ⟨c, hc⟩
    let firstVal := get idxs[0] cf
    let rec scan (k : ℕ) : Option (WithTop G) :=
      if hk : k < idxs.size then
        let v := get idxs[k] cf
        if v = firstVal then scan (k + 1) else some v
      else none
    match scan 1 with
    | none => findDiffCoord get idxs h0 (c + 1)
    | some otherVal =>
      let midVal := get (idxs[idxs.size / 2]'(by omega)) cf
      some (cf, if midVal = firstVal then otherVal else midVal)
  else none
termination_by m - c

/-- Partitions `idxs` into `< piv`, `= piv`, and `> piv` buckets at coordinate `cf`. -/
private def partitionByCoord {m : ℕ} (get : Fin m → Fin m → WithTop G) (cf : Fin m)
    (piv : WithTop G) (idxs : Array (Fin m)) (k : ℕ)
    (lt eq gt : Array (Fin m)) : Array (Fin m) × Array (Fin m) × Array (Fin m) :=
  if hk : k < idxs.size then
    let a := idxs[k]
    let v := get a cf
    if v < piv then partitionByCoord get cf piv idxs (k + 1) (lt.push a) eq gt
    else if piv < v then partitionByCoord get cf piv idxs (k + 1) lt eq (gt.push a)
    else partitionByCoord get cf piv idxs (k + 1) lt (eq.push a) gt
  else (lt, eq, gt)
termination_by idxs.size - k

/-- Builds a discriminating-coordinate tree over `idxs` using structural recursion on `fuel`. -/
private def buildPivotTree {m : ℕ} (get : Fin m → Fin m → WithTop G)
    (c : ℕ) (idxs : Array (Fin m)) (fuel : ℕ) : PivotLookupTree G m :=
  match fuel with
  | 0 => if h : 0 < idxs.size then .leaf idxs[0] else .empty
  | fuel + 1 =>
    if _ : idxs.size = 0 then .empty
    else if _ : idxs.size = 1 then .leaf (idxs[0]'(by omega))
    else
      match findDiffCoord get idxs (by omega) c with
      | none => .leaf (idxs[0]'(by omega))
      | some (cf, piv) =>
        let (ltArr, eqArr, gtArr) := partitionByCoord get cf piv idxs 0 #[] #[] #[]
        .node cf piv
          (buildPivotTree get cf.val ltArr fuel)
          (buildPivotTree get (cf.val + 1) eqArr fuel)
          (buildPivotTree get cf.val gtArr fuel)

/-- Probes a discriminating-coordinate tree to obtain a candidate pivot index. -/
@[specialize 3]
private def PivotLookupTree.find {m : ℕ} (probe : Fin m → WithTop G) :
    PivotLookupTree G m → Option (Fin m)
  | .empty => none
  | .leaf idx => some idx
  | .node coord piv lt eq gt =>
    let v := probe coord
    if v < piv then lt.find probe
    else if piv < v then gt.find probe
    else eq.find probe

/-- Raw `WithTop` tag equality avoiding generic `DecidableEq` overhead. -/
@[inline]
private def wtEq (x y : WithTop G) : Bool :=
  match x, y with
  | ⊤, ⊤ => true
  | (a : G), (b : G) => decide (a = b)
  | _, _ => false

omit [AddCommMonoid G] in
private theorem wtEq_eq_true (x y : WithTop G) : wtEq x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [wtEq]

/-- Checks pointwise equality between `f` and `v` from coordinate `c` upward. -/
@[specialize 3]
private def checkVecEq {m : ℕ} (f : Fin m → WithTop G) (v : Vector (WithTop G) m) (c : ℕ) : Bool :=
  if hc : c < m then
    let cf : Fin m := ⟨c, hc⟩
    if wtEq (f cf) (v.get cf) then checkVecEq f v (c + 1) else false
  else true
termination_by m - c

omit [AddCommMonoid G] in
private theorem checkVecEq_spec {m : ℕ} (f : Fin m → WithTop G) (v : Vector (WithTop G) m) (c : ℕ)
    (h : checkVecEq f v c = true) : ∀ k : Fin m, c ≤ k.val → f k = v.get k := by
  unfold checkVecEq at h
  intro k hk
  by_cases hc : c < m
  · rw [dite_eq_left hc] at h
    by_cases heq : wtEq (f ⟨c, hc⟩) (v.get ⟨c, hc⟩) = true
    · rw [ite_eq_left heq] at h
      by_cases hkc : k.val = c
      · have hk' : k = ⟨c, hc⟩ := Fin.ext hkc
        simpa only [hk'] using (wtEq_eq_true (f ⟨c, hc⟩) (v.get ⟨c, hc⟩)).mp heq
      · exact checkVecEq_spec f v (c + 1) h k (by omega)
    · rw [ite_eq_right heq] at h
      cases h
  · omega
termination_by m - c

/-- Fast `min cur (cand : WithTop G)` keeping `cur` untouched when `¬ cand < cv`. -/
@[inline]
private def wtMinCoe (cur : WithTop G) (cand : G) : WithTop G :=
  match cur with
  | ⊤ => (cand : WithTop G)
  | (cv : G) => if cand < cv then (cand : WithTop G) else cur

omit [AddCommMonoid G] in
private theorem wtMinCoe_eq (cur : WithTop G) (cand : G) :
    wtMinCoe cur cand = min cur (cand : WithTop G) := by
  cases cur with
  | top => simp [wtMinCoe]
  | coe cv =>
    dsimp only [wtMinCoe]
    by_cases h : cand < cv
    · rw [ite_eq_left h]
      exact (min_eq_right (WithTop.coe_le_coe.mpr h.le)).symm
    · rw [ite_eq_right h]
      exact (min_eq_left (WithTop.coe_le_coe.mpr (not_lt.mp h))).symm

/-- Relaxes indices `≥ k` of `v` in place (when unshared) against `piv + stepVec` or
`stepVec + piv`. -/
private def relaxVecFrom {m : ℕ} (addLeft : Bool) (piv : G)
    (stepVec v : Vector (WithTop G) m) (k : ℕ) : Vector (WithTop G) m :=
  if hk : k < m then
    let v' := match stepVec.get ⟨k, hk⟩ with
      | ⊤ => v
      | (sv : G) =>
        let cand : G := if addLeft then piv + sv else sv + piv
        match v.get ⟨k, hk⟩ with
        | ⊤ => v.set k (cand : WithTop G) hk
        | (cv : G) => if cand < cv then v.set k (cand : WithTop G) hk else v
    relaxVecFrom addLeft piv stepVec v' (k + 1)
  else v
termination_by m - k

private theorem relaxVecFrom_get {m : ℕ} (addLeft : Bool) (piv : G)
    (stepVec v : Vector (WithTop G) m) (k : ℕ) (idx : Fin m) :
    (relaxVecFrom addLeft piv stepVec v k).get idx =
      if k ≤ idx.val then
        min (v.get idx)
          (if addLeft then (piv : WithTop G) + stepVec.get idx
           else stepVec.get idx + (piv : WithTop G))
      else v.get idx := by
  unfold relaxVecFrom
  by_cases hk : k < m
  · rw [dite_eq_left hk]
    set v' := match stepVec.get ⟨k, hk⟩ with
      | ⊤ => v
      | (sv : G) =>
        let cand : G := if addLeft then piv + sv else sv + piv
        match v.get ⟨k, hk⟩ with
        | ⊤ => v.set k (cand : WithTop G) hk
        | (cv : G) => if cand < cv then v.set k (cand : WithTop G) hk else v
    have hv' : ∀ j : Fin m, v'.get j =
        if j.val = k then
          min (v.get j) (if addLeft then (piv : WithTop G) + stepVec.get j
                         else stepVec.get j + (piv : WithTop G))
        else v.get j := by
      intro j
      by_cases hjk : j.val = k
      · have hj : j = ⟨k, hk⟩ := Fin.ext hjk
        subst hj
        dsimp only [v']
        rw [ite_eq_left rfl]
        cases stepVec.get ⟨k, hk⟩ with
        | top => cases addLeft <;> simp
        | coe sv =>
          have hadd : ((if addLeft then piv + sv else sv + piv : G) : WithTop G) =
              if addLeft then (piv : WithTop G) + (sv : WithTop G)
              else (sv : WithTop G) + (piv : WithTop G) := by cases addLeft <;> rfl
          rw [← hadd, ← wtMinCoe_eq]
          cases hv : v.get ⟨k, hk⟩ with
          | top => simp [wtMinCoe, Vector.get_eq_getElem]
          | coe cv =>
            dsimp only [wtMinCoe]
            split_ifs <;> simp [hv, Vector.get_eq_getElem]
      · dsimp only [v']
        rw [ite_eq_right hjk]
        cases stepVec.get ⟨k, hk⟩ with
        | top => rfl
        | coe sv =>
          cases v.get ⟨k, hk⟩ with
          | top => simp [Vector.get_eq_getElem, Ne.symm hjk]
          | coe cv =>
            by_cases h : (if addLeft then piv + sv else sv + piv) < cv
            · simp [h, Vector.get_eq_getElem, Ne.symm hjk]
            · simp [h]
    rw [relaxVecFrom_get addLeft piv stepVec v' (k + 1) idx, hv' idx]
    split_ifs <;> first | rfl | omega
  · rw [dite_eq_right hk, ite_eq_right (by omega)]
termination_by m - k

/-- Applies one Floyd-Warshall pivot round to rows `≥ a` of `P` in place (when unshared). -/
private def relaxMatFrom {m : ℕ} (rowP colP : Vector (WithTop G) m)
    (P : Vector (Vector (WithTop G) m) m) (a : ℕ) : Vector (Vector (WithTop G) m) m :=
  if ha : a < m then
    let P' := match colP.get ⟨a, ha⟩ with
      | ⊤ => P
      | (ca : G) => P.set a (relaxVecFrom true ca rowP (P.get ⟨a, ha⟩) 0) ha
    relaxMatFrom rowP colP P' (a + 1)
  else P
termination_by m - a

private theorem relaxMatFrom_get {m : ℕ} (rowP colP : Vector (WithTop G) m)
    (P : Vector (Vector (WithTop G) m) m) (a : ℕ) (i j : Fin m) :
    ((relaxMatFrom rowP colP P a).get i).get j =
      if a ≤ i.val then min ((P.get i).get j) (colP.get i + rowP.get j)
      else (P.get i).get j := by
  unfold relaxMatFrom
  by_cases ha : a < m
  · rw [dite_eq_left ha]
    set P' := match colP.get ⟨a, ha⟩ with
      | ⊤ => P
      | (ca : G) => P.set a (relaxVecFrom true ca rowP (P.get ⟨a, ha⟩) 0) ha
    have hP' : ∀ r : Fin m, (P'.get r).get j =
        if r.val = a then min ((P.get r).get j) (colP.get r + rowP.get j)
        else (P.get r).get j := by
      intro r
      by_cases hra : r.val = a
      · have hr : r = ⟨a, ha⟩ := Fin.ext hra
        subst hr
        dsimp only [P']
        rw [ite_eq_left rfl]
        cases colP.get ⟨a, ha⟩ with
        | top => simp
        | coe ca =>
          have hget : (P.set a (relaxVecFrom true ca rowP (P.get ⟨a, ha⟩) 0) ha).get ⟨a, ha⟩ =
              relaxVecFrom true ca rowP (P.get ⟨a, ha⟩) 0 := by simp [Vector.get_eq_getElem]
          rw [hget, relaxVecFrom_get]
          simp
      · dsimp only [P']
        rw [ite_eq_right hra]
        cases colP.get ⟨a, ha⟩ with
        | top => rfl
        | coe ca => simp [Vector.get_eq_getElem, Ne.symm hra]
    rw [relaxMatFrom_get rowP colP P' (a + 1) i j, hP' i]
    split_ifs <;> first | rfl | omega
  · rw [dite_eq_right ha, ite_eq_right (by omega)]
termination_by m - a

/-- Runs Floyd-Warshall rounds from `t` to `m - 1` on the materialized `m × m` pivot matrix,
returning either the first pivot with a negative diagonal entry or `(P_final, rowSteps, colSteps)`
where `P_final` is the closed pivot matrix and `rowSteps`/`colSteps` store the per-round pivot rows
and columns for fallback queries outside the pivot set. -/
private def closeStepsAux {m : ℕ} (kv : Vector V m) (t : ℕ)
    (P : Vector (Vector (WithTop G) m) m)
    (rowSteps colSteps : Array (Vector (WithTop G) m)) :
    V ⊕ (Vector (Vector (WithTop G) m) m × Array (Vector (WithTop G) m) ×
      Array (Vector (WithTop G) m)) :=
  if ht : t < m then
    let idx : Fin m := ⟨t, ht⟩
    let rowP := P.get idx
    if rowP.get idx < 0 then
      .inl (kv.get idx)
    else
      let colP := Vector.ofFn fun b => (P.get b).get idx
      let P' := relaxMatFrom rowP colP P 0
      closeStepsAux kv (t + 1) P' (rowSteps.push rowP) (colSteps.push colP)
  else
    .inr (P, rowSteps, colSteps)
termination_by m - t

/-- Relaxes indices `> t` of `v` using pivot entry `v[t]` and saved round-`t` vector `steps[t]`. -/
@[inline]
private def relaxAt {m : ℕ} (addLeft : Bool) (steps : Array (Vector (WithTop G) m))
    (t : ℕ) (ht : t < m) (v : Vector (WithTop G) m) : Vector (WithTop G) m :=
  match v.get ⟨t, ht⟩ with
  | ⊤ => v
  | (pv : G) => if hst : t < steps.size then relaxVecFrom addLeft pv steps[t] v (t + 1) else v

private theorem relaxAt_get {m : ℕ} (addLeft : Bool) (steps : Array (Vector (WithTop G) m))
    (t : ℕ) (ht : t < m) (hst : t < steps.size) (v : Vector (WithTop G) m) (k : Fin m) :
    (relaxAt addLeft steps t ht v).get k =
      if t + 1 ≤ k.val then
        min (v.get k) (if addLeft then v.get ⟨t, ht⟩ + steps[t].get k
                       else steps[t].get k + v.get ⟨t, ht⟩)
      else v.get k := by
  dsimp only [relaxAt]
  cases hv : v.get ⟨t, ht⟩ with
  | top => cases addLeft <;> split_ifs <;> simp
  | coe pv =>
    change (if h : t < steps.size then relaxVecFrom addLeft pv steps[t] v (t + 1) else v).get k = _
    rw [dite_eq_left hst, relaxVecFrom_get]

/-- Replays row updates from round `t` upward in place, leaving indices `≤ t` untouched so
`(evalRowSteps rowSteps row t).get s` equals the round-`s` pivot entry `row_s[s]`. -/
private def evalRowSteps {m : ℕ} (rowSteps : Array (Vector (WithTop G) m))
    (row : Vector (WithTop G) m) (t : ℕ) : Vector (WithTop G) m :=
  if ht : t < m then
    evalRowSteps rowSteps (relaxAt true rowSteps t ht row) (t + 1)
  else row
termination_by m - t

private theorem evalRowSteps_get_of_lt {m : ℕ} (rowSteps : Array (Vector (WithTop G) m))
    (row : Vector (WithTop G) m) (t : ℕ) (idx : Fin m) (hidx : idx.val < t) :
    (evalRowSteps rowSteps row t).get idx = row.get idx := by
  unfold evalRowSteps
  by_cases ht : t < m
  · rw [dite_eq_left ht, evalRowSteps_get_of_lt rowSteps _ (t + 1) idx (by omega)]
    dsimp only [relaxAt]
    cases row.get ⟨t, ht⟩ with
    | top => rfl
    | coe rt =>
      split_ifs with hst
      · rw [relaxVecFrom_get, ite_eq_right (by omega)]
      · rfl
  · rw [dite_eq_right ht]
termination_by m - t

/-- Replays column updates and accumulates the entry minimum from round `t` upward using the
precomputed row-pivot vector `rVec`. -/
private def evalColSteps {m : ℕ} (colSteps : Array (Vector (WithTop G) m))
    (rVec col : Vector (WithTop G) m) (best : WithTop G) (t : ℕ) : WithTop G :=
  if ht : t < m then
    let best' := match col.get ⟨t, ht⟩ with
      | ⊤ => best
      | (ct : G) => match rVec.get ⟨t, ht⟩ with
        | ⊤ => best
        | (rt : G) => wtMinCoe best (rt + ct)
    evalColSteps colSteps rVec (relaxAt false colSteps t ht col) best' (t + 1)
  else best
termination_by m - t

private theorem evalRowSteps_step {m : ℕ} (rowSteps : Array (Vector (WithTop G) m))
    (row : Vector (WithTop G) m) {t : ℕ} (ht : t < m) :
    evalRowSteps rowSteps row t =
      evalRowSteps rowSteps (relaxAt true rowSteps t ht row) (t + 1) := by
  conv_lhs => unfold evalRowSteps
  rw [dite_eq_left ht]

private theorem evalColSteps_step {m : ℕ} (colSteps : Array (Vector (WithTop G) m))
    (rVec col : Vector (WithTop G) m) (best : WithTop G) {t : ℕ} (ht : t < m) :
    evalColSteps colSteps rVec col best t =
      evalColSteps colSteps rVec (relaxAt false colSteps t ht col)
        (min best (rVec.get ⟨t, ht⟩ + col.get ⟨t, ht⟩)) (t + 1) := by
  conv_lhs => unfold evalColSteps
  rw [dite_eq_left ht]
  cases col.get ⟨t, ht⟩ with
  | top => simp
  | coe ct =>
    cases rVec.get ⟨t, ht⟩ with
    | top => simp
    | coe rt => simp [wtMinCoe_eq]

private theorem closeStepsAux_spec {m : ℕ} (kv : Vector V m) (t : ℕ) (ht_le : t ≤ m)
    (D : V → V → WithTop G) (P : Vector (Vector (WithTop G) m) m)
    (hP : ∀ a b : Fin m, (P.get a).get b = D (kv.get a) (kv.get b))
    (rs₀ cs₀ : Array (Vector (WithTop G) m)) (hrs₀ : rs₀.size = t) (hcs₀ : cs₀.size = t) :
    match closeStepsAux kv t P rs₀ cs₀, close D (kv.toList.drop t) with
    | .inl k₁, .inl k₂ => k₁ = k₂
    | .inr (P_final, rs, cs), .inr D' =>
        rs.size = m ∧ cs.size = m ∧
        (∀ s, s < t → rs[s]? = rs₀[s]? ∧ cs[s]? = cs₀[s]?) ∧
        (∀ a b : Fin m, (P_final.get a).get b = D' (kv.get a) (kv.get b)) ∧
        (∀ i j (row col : Vector (WithTop G) m),
          (∀ k : Fin m, t ≤ k.val → row.get k = D i (kv.get k)) →
          (∀ k : Fin m, t ≤ k.val → col.get k = D (kv.get k) j) →
          evalColSteps cs (evalRowSteps rs row t) col (D i j) t = D' i j)
    | _, _ => False := by
  unfold closeStepsAux
  by_cases hlt : t < m
  · rw [dite_eq_left hlt]
    set idx : Fin m := ⟨t, hlt⟩
    have hdrop : kv.toList.drop t = kv.get idx :: kv.toList.drop (t + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt), Vector.getElem_toList]
      rfl
    by_cases hneg : (P.get idx).get idx < 0
    · rw [ite_eq_left hneg, hdrop, close, closeWith,
        ite_eq_left (by simpa only [hP idx idx] using hneg)]
    · rw [ite_eq_right hneg, hdrop, close, closeWith,
        ite_eq_right (by simpa only [hP idx idx] using hneg), ← close]
      set rowP := P.get idx
      set colP : Vector (WithTop G) m := Vector.ofFn fun b => (P.get b).get idx
      set P' := relaxMatFrom rowP colP P 0
      have hP' : ∀ a b : Fin m, (P'.get a).get b = relax D (kv.get idx) (kv.get a) (kv.get b) :=
        fun a b => by simp only [P', relaxMatFrom_get, Nat.zero_le, ↓reduceIte, colP, rowP,
          Vector.get_ofFn, relax, hP]
      have ih := closeStepsAux_spec kv (t + 1) (by omega) (relax D (kv.get idx)) P' hP'
        (rs₀.push rowP) (cs₀.push colP) (by simp [hrs₀]) (by simp [hcs₀])
      rcases h1 : closeStepsAux kv (t + 1) P' (rs₀.push rowP) (cs₀.push colP) with
          k₁ | ⟨P_final, rs, cs⟩ <;>
        rcases h2 : close (relax D (kv.get idx)) (kv.toList.drop (t + 1)) with k₂ | D'
      · simpa only [h1, h2] using ih
      · simp only [h1, h2] at ih
      · simp only [h1, h2] at ih
      · rw [h1, h2] at ih
        rcases ih with ⟨hrs, hcs, hpref, hPf, hEval⟩
        have hrst : rs[t]'(by omega) = rowP := Option.some.inj <| by
          rw [← Array.getElem?_eq_getElem (by omega), (hpref t (by omega)).1, ← hrs₀,
            Array.getElem?_push_size]
        have hcst : cs[t]'(by omega) = colP := Option.some.inj <| by
          rw [← Array.getElem?_eq_getElem (by omega), (hpref t (by omega)).2, ← hcs₀,
            Array.getElem?_push_size]
        refine ⟨hrs, hcs, fun s hs =>
            ⟨by rw [(hpref s (by omega)).1, Array.getElem?_push_lt (by omega),
                Array.getElem?_eq_getElem (by omega)],
             by rw [(hpref s (by omega)).2, Array.getElem?_push_lt (by omega),
                Array.getElem?_eq_getElem (by omega)]⟩,
          hPf, fun i j row col hrow hcol => ?_⟩
        rw [evalRowSteps_step (ht := hlt), evalColSteps_step (ht := hlt),
          evalRowSteps_get_of_lt rs _ (t + 1) idx (by simp [idx]),
          relaxAt_get true rs t hlt (by omega) row idx,
          ite_eq_right (by simp [idx]), hrow idx le_rfl, hcol idx le_rfl]
        exact hEval i j _ _
          (fun k hk => by
            rw [relaxAt_get true rs t hlt (by omega) row k, ite_eq_left hk,
              hrow k (by omega), hrow idx le_rfl, hrst]
            simp only [↓reduceIte, rowP, relax, hP])
          (fun k hk => by
            rw [relaxAt_get false cs t hlt (by omega) col k, ite_eq_left hk,
              hcol k (by omega), hcol idx le_rfl, hcst]
            simp only [Bool.false_eq_true, ↓reduceIte, colP, Vector.get_ofFn, relax, hP])
  · rw [dite_eq_right hlt, List.drop_eq_nil_of_le (by simp; omega), close, closeWith]
    refine ⟨by omega, by omega, fun s _ => ⟨rfl, rfl⟩, hP, fun i j row col _ _ => ?_⟩
    unfold evalColSteps
    rw [dite_eq_right hlt]
termination_by m - t

/-- Two-field box preventing Lean's LCNF compiler from arity-lifting the row-staging closure. -/
private inductive RowBox (α : Type*) where
  | mk (val : α) (tag : Bool)

/-- Stages row lookup for a single source vertex `i`, checking the initial pivot row tree before
falling back to precomputing `evalRowSteps` for `i`. -/
@[noinline]
private def buildRowLookup {m : ℕ} (D : V → V → WithTop G) (kv : Vector V m)
    (P₀ P₀T P_final : Vector (Vector (WithTop G) m) m)
    (rowSteps colSteps : Array (Vector (WithTop G) m))
    (rowTree colTree : PivotLookupTree G m) (i : V) : RowBox (V → WithTop G) :=
  match rowTree.find (fun c => D i (kv.get c)) with
  | some a =>
    if checkVecEq (fun c => D i (kv.get c)) (P₀.get a) 0 then
      let p0Row := P₀.get a
      let pfRow := P_final.get a
      .mk (fun j =>
        match colTree.find (fun c => D (kv.get c) j) with
        | some b =>
          if checkVecEq (fun c => D (kv.get c) j) (P₀T.get b) 0 && wtEq (D i j) (p0Row.get b) then
            pfRow.get b
          else
            let rVec := evalRowSteps rowSteps (Vector.ofFn fun c => D i (kv.get c)) 0
            evalColSteps colSteps rVec (Vector.ofFn fun c => D (kv.get c) j) (D i j) 0
        | none =>
          let rVec := evalRowSteps rowSteps (Vector.ofFn fun c => D i (kv.get c)) 0
          evalColSteps colSteps rVec (Vector.ofFn fun c => D (kv.get c) j) (D i j) 0) true
    else
      let rVec := evalRowSteps rowSteps (Vector.ofFn fun c => D i (kv.get c)) 0
      .mk (fun j =>
        evalColSteps colSteps rVec (Vector.ofFn fun c => D (kv.get c) j) (D i j) 0) true
  | none =>
    let rVec := evalRowSteps rowSteps (Vector.ofFn fun c => D i (kv.get c)) 0
    .mk (fun j =>
      evalColSteps colSteps rVec (Vector.ofFn fun c => D (kv.get c) j) (D i j) 0) true

/-- Unboxes a staged row closure without eta-expanding across the target argument `j`. -/
@[noinline]
private def unboxRowLookup {α β : Type*} (g : α → RowBox β) (x : α) : β :=
  match g x with
  | .mk v _ => v

/-- Compiler implementation of `close`, materializing the closed `m × m` pivot matrix `P_final`
once via `m` in-place (when unshared) Floyd-Warshall rounds and indexing rows and columns of the
initial pivot matrix so queries matching pivots read directly from `P_final` without replaying
per-round vectors, while arbitrary off-pivot queries fall back to in-place row/column replay. -/
def closeImpl (D : V → V → WithTop G) (ks : List V) : V ⊕ (V → V → WithTop G) :=
  match ks with
  | [] => .inr D
  | _ :: _ =>
    let kv : Vector V ks.length := ⟨ks.toArray, List.size_toArray⟩
    let m := ks.length
    let P₀ : Vector (Vector (WithTop G) m) m :=
      Vector.ofFn fun a => Vector.ofFn fun b => D (kv.get a) (kv.get b)
    match closeStepsAux kv 0 P₀ (Array.emptyWithCapacity m) (Array.emptyWithCapacity m) with
    | .inl k => .inl k
    | .inr (P_final, rowSteps, colSteps) =>
      let P₀T : Vector (Vector (WithTop G) m) m :=
        Vector.ofFn fun b => Vector.ofFn fun a => (P₀.get a).get b
      let allIdxs : Array (Fin m) := Array.ofFn id
      let fuel := 2 * m + 1
      let rowTree := buildPivotTree (fun a c => (P₀.get a).get c) 0 allIdxs fuel
      let colTree := buildPivotTree (fun b c => (P₀T.get b).get c) 0 allIdxs fuel
      .inr (unboxRowLookup (buildRowLookup D kv P₀ P₀T P_final rowSteps colSteps rowTree colTree))

/-- Proved compiler replacement of `close` by `closeImpl`. -/
@[csimp] theorem close_eq_closeImpl : @close = @closeImpl := by
  funext V G _ _ D ks
  cases ks with
  | nil => rfl
  | cons k₀ ks' =>
    let kv : Vector V (k₀ :: ks').length := ⟨(k₀ :: ks').toArray, List.size_toArray⟩
    let m := (k₀ :: ks').length
    let P₀ : Vector (Vector (WithTop G) m) m :=
      Vector.ofFn fun a => Vector.ofFn fun b => D (kv.get a) (kv.get b)
    have hspec := closeStepsAux_spec kv 0 (Nat.zero_le m) D P₀
      (fun a b => by simp [P₀]) (Array.emptyWithCapacity m) (Array.emptyWithCapacity m) rfl rfl
    rw [show kv.toList.drop 0 = k₀ :: ks' by simp [kv]] at hspec
    dsimp only [closeImpl]
    cases h1 : closeStepsAux kv 0 P₀ (Array.emptyWithCapacity m) (Array.emptyWithCapacity m) with
    | inl k₁ =>
      cases h2 : close D (k₀ :: ks') with
      | inl k₂ =>
        rw [h1, h2] at hspec
        exact congrArg Sum.inl hspec.symm
      | inr _ => simp only [h1, h2] at hspec
    | inr res =>
      rcases res with ⟨P_final, rowSteps, colSteps⟩
      cases h2 : close D (k₀ :: ks') with
      | inl _ => simp only [h1, h2] at hspec
      | inr D' =>
        rw [h1, h2] at hspec
        rcases hspec with ⟨_, _, _, hPf, hEval⟩
        refine congrArg Sum.inr (funext₂ fun i j => ?_)
        set P₀T : Vector (Vector (WithTop G) m) m :=
          Vector.ofFn fun b => Vector.ofFn fun a => (P₀.get a).get b
        have hFb : evalColSteps colSteps
            (evalRowSteps rowSteps (Vector.ofFn fun c => D i (kv.get c)) 0)
            (Vector.ofFn fun c => D (kv.get c) j) (D i j) 0 = D' i j :=
          hEval i j _ _ (fun _ _ => by simp) (fun _ _ => by simp)
        dsimp only [unboxRowLookup, buildRowLookup]
        split <;> try exact hFb.symm
        rename_i a _
        split_ifs with hrow <;> try exact hFb.symm
        dsimp only
        split <;> try exact hFb.symm
        rename_i b _
        split_ifs with hcol <;> try exact hFb.symm
        simp only [Bool.and_eq_true] at hcol
        have hEqA : (Vector.ofFn fun c => D i (kv.get c)) =
            Vector.ofFn fun c => D (kv.get a) (kv.get c) := by
          ext c hc
          simpa only [P₀, Vector.getElem_ofFn, Vector.get_ofFn] using
            checkVecEq_spec _ _ 0 hrow ⟨c, hc⟩ (Nat.zero_le c)
        have hEqB : (Vector.ofFn fun c => D (kv.get c) j) =
            Vector.ofFn fun c => D (kv.get c) (kv.get b) := by
          ext c hc
          simpa only [P₀T, P₀, Vector.getElem_ofFn, Vector.get_ofFn] using
            checkVecEq_spec _ _ 0 hcol.1 ⟨c, hc⟩ (Nat.zero_le c)
        have hValD : D i j = D (kv.get a) (kv.get b) := by
          simpa only [P₀, Vector.get_ofFn] using (wtEq_eq_true _ _).mp hcol.2
        have hEvalAB := hEval (kv.get a) (kv.get b)
          (Vector.ofFn fun c => D (kv.get a) (kv.get c))
          (Vector.ofFn fun c => D (kv.get c) (kv.get b))
          (fun _ _ => by simp) (fun _ _ => by simp)
        rw [hPf a b, ← hEvalAB, ← hEqA, ← hEqB, ← hValD, hFb]

/-- If its rounds are those of `relax`, then a representation of a matrix is closed exactly as the
matrix is. -/
theorem map_closeWith {M : Type*} {entry : M → V → V → WithTop G} {step : M → V → M}
    (h : ∀ D k, entry (step D k) = relax (entry D) k) (D : M) (ks : List V) :
    (closeWith entry step D ks).map id entry = close (entry D) ks := by
  induction ks generalizing D with
  | nil => rfl
  | cons k ks ih =>
    simp only [close, closeWith]
    split
    · rfl
    · rw [ih, h, close]

/-! ### What a round keeps -/

/-- What a round through `k` establishes: `D k k` is not negative, and the triangle inequality holds
through `k`. -/
private def Through (D : V → V → WithTop G) (k : V) : Prop :=
  0 ≤ D k k ∧ ∀ i j, D i j ≤ D i k + D k j

omit [LinearOrder G] in
private theorem isRealizedByWalks_self (D : V → V → WithTop G) : IsRealizedByWalks D D := by
  intro i j w h
  refine ⟨[⟨(i, j), by simp [h]⟩], ⟨rfl, trivial, rfl⟩, ?_⟩
  simp [distanceGraph, ArcGraph.walkWeight, h]

private theorem isRealizedByWalks_relax {D₀ D : V → V → WithTop G} (h : IsRealizedByWalks D₀ D)
    (k : V) : IsRealizedByWalks D₀ (relax D k) := by
  intro i j w hw
  rcases min_choice (D i j) (D i k + D k j) with e | e
  · exact h i j w (by rw [← e]; exact hw)
  · simp only [ShortestPaths.relax, e] at hw
    obtain ⟨a, b, ha, hb, hab⟩ := WithTop.add_eq_coe.mp hw
    obtain ⟨as, has, haw⟩ := h i k a ha.symm
    obtain ⟨bs, hbs, hbw⟩ := h k j b hb.symm
    refine ⟨as ++ bs, has.append hbs, ?_⟩
    rw [ArcGraph.walkWeight_append, ← hab, haw, hbw]

variable [IsOrderedAddMonoid G]

private theorem relax_row {D : V → V → WithTop G} {k : V} (hk : 0 ≤ D k k) (j : V) :
    relax D k k j = D k j :=
  min_eq_left (le_add_of_nonneg_left hk)

private theorem relax_col {D : V → V → WithTop G} {k : V} (hk : 0 ≤ D k k) (i : V) :
    relax D k i k = D i k :=
  min_eq_left (le_add_of_nonneg_right hk)

private theorem through_relax {D : V → V → WithTop G} {k : V} (hk : 0 ≤ D k k) :
    Through (relax D k) k := by
  refine ⟨by rwa [relax_row hk], fun i j => ?_⟩
  rw [relax_col hk, relax_row hk]
  exact min_le_right _ _

private theorem through_relax_of {D : V → V → WithTop G} {k k' : V} (hk : 0 ≤ D k k)
    (h : Through D k') : Through (relax D k) k' := by
  obtain ⟨h0, h⟩ := h
  refine ⟨le_min h0 (hk.trans ((h k k).trans_eq (add_comm _ _))), fun i j => ?_⟩
  have hij : relax D k i j ≤ D i j := min_le_left _ _
  have hvia : relax D k i j ≤ D i k + D k j := min_le_right _ _
  rcases min_choice (D i k') (D i k + D k k') with e1 | e1 <;>
    rcases min_choice (D k' j) (D k' k + D k j) with e2 | e2 <;>
    simp only [ShortestPaths.relax] at e1 e2 ⊢ <;> rw [e1, e2]
  · exact hij.trans (h i j)
  · calc _ ≤ D i k + D k j := hvia
      _ ≤ D i k' + D k' k + D k j := add_le_add_left (h i k) _
      _ = _ := add_assoc _ _ _
  · calc _ ≤ D i k + D k j := hvia
      _ ≤ D i k + (D k k' + D k' j) := add_le_add_right (h k j) _
      _ = _ := (add_assoc _ _ _).symm
  · calc _ ≤ D i k + D k j := hvia
      _ ≤ D i k + (D k k + D k j) := add_le_add_right (le_add_of_nonneg_left hk) _
      _ ≤ D i k + (D k k' + D k' k + D k j) := add_le_add_right (add_le_add_left (h k k) _) _
      _ = _ := by simp only [add_assoc]

private theorem close_spec (D₀ : V → V → WithTop G) :
    ∀ (ks : List V) (D : V → V → WithTop G) (done : List V),
      IsRealizedByWalks D₀ D → (∀ i j, D i j ≤ D₀ i j) → (∀ k ∈ done, Through D k) →
        match close D ks with
        | .inl k => ∃ arcs, (distanceGraph D₀).IsWalk (fun _ => True) k k arcs ∧
            (distanceGraph D₀).walkWeight arcs < 0
        | .inr D' => (∀ i j, D' i j ≤ D₀ i j) ∧ (∀ k ∈ done ++ ks, Through D' k) ∧
            IsRealizedByWalks D₀ D'
  | [], D, done, hs, hle, hdone => by simpa [close, closeWith] using ⟨hle, hdone, hs⟩
  | k :: ks, D, done, hs, hle, hdone => by
    by_cases hneg : D k k < 0
    · simp only [close, closeWith, hneg, ↓reduceIte]
      obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp (lt_of_lt_of_le hneg le_top).ne
      obtain ⟨arcs, harcs, hweight⟩ := hs k k w hw.symm
      refine ⟨arcs, harcs, hweight.trans_lt ?_⟩
      rw [← hw] at hneg
      exact_mod_cast hneg
    · have hk : 0 ≤ D k k := not_lt.mp hneg
      have := close_spec D₀ ks (relax D k) (done ++ [k])
        (isRealizedByWalks_relax hs k)
        (fun i j => (min_le_left _ _).trans (hle i j)) (by
          intro k' hk'
          rcases List.mem_append.mp hk' with hk' | hk'
          · exact through_relax_of hk (hdone k' hk')
          · rw [List.mem_singleton.mp hk']
            exact through_relax hk)
      simp only [close, closeWith, hneg, ↓reduceIte]
      simpa [close] using this

/-! ### The answers -/

/-- **A stop is a certificate**: when the run stops at `k`, the original graph
has a closed walk at `k` of negative weight. -/
theorem exists_isWalk_walkWeight_neg_of_close_eq_inl {D : V → V → WithTop G} {ks : List V} {k : V}
    (h : close D ks = .inl k) :
    ∃ arcs, (distanceGraph D).IsWalk (fun _ => True) k k arcs ∧
      (distanceGraph D).walkWeight arcs < 0 := by
  have := close_spec D ks D [] (isRealizedByWalks_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact this

/-- **A closed matrix** satisfies the triangle inequality through every pivot. -/
theorem le_add_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (h : close D ks = .inr D') {k : V} (hk : k ∈ ks) (i j : V) : D' i j ≤ D' i k + D' k j := by
  have := close_spec D ks D [] (isRealizedByWalks_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact (this.2.1 k (by simpa using hk)).2 i j

/-- A closed matrix has no negative diagonal entry at a pivot. -/
theorem zero_le_diag_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (h : close D ks = .inr D') {k : V} (hk : k ∈ ks) : 0 ≤ D' k k := by
  have := close_spec D ks D [] (isRealizedByWalks_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact (this.2.1 k (by simpa using hk)).1

omit [IsOrderedAddMonoid G] in
/-- A matrix that satisfies the triangle inequality is closed. -/
theorem close_eq_inr_self [IsOrderedCancelAddMonoid G] {D : V → V → WithTop G}
    (tri : ∀ i j k, D i j ≤ D i k + D k j) : ∀ ks, close D ks = .inr D
  | [] => rfl
  | k :: ks => by
    have hk : relax D k = D := funext₂ fun i j => min_eq_left (tri i j k)
    have ih := close_eq_inr_self tri ks
    simpa only [close, closeWith, not_lt.mpr (zero_le_diag tri k), ite_false, hk] using ih

/-- **Closed entries are walk weights**: a finite entry of a closed matrix is the weight of a walk
in the original graph. The pivots need not include every vertex. -/
theorem exists_isWalk_walkWeight_eq_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (h : close D ks = .inr D') {i j : V} {w : G} (hw : D' i j = w) :
    ∃ arcs, (distanceGraph D).IsWalk (fun _ => True) i j arcs ∧
      (distanceGraph D).walkWeight arcs = w := by
  have := close_spec D ks D [] (isRealizedByWalks_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact this.2.2 i j w hw

/-- **A closed matrix** lies below the original. -/
theorem le_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (h : close D ks = .inr D') (i j : V) : D' i j ≤ D i j := by
  have := close_spec D ks D [] (isRealizedByWalks_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact this.1 i j

/-- **Closing through every vertex gives the shortest distances**, once the diagonal is set to
`0`. -/
theorem isShortestDistanceMatrix_zeroDiag_of_close_eq_inr [DecidableEq V] {D D' : V → V → WithTop G}
    {ks : List V} (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D') :
    IsShortestDistanceMatrix D (zeroDiag D') := by
  have h0 : ∀ i, 0 ≤ D' i i := fun i => zero_le_diag_of_close_eq_inr h (hks i)
  refine ⟨isDistanceMatrix_zeroDiag h0 fun i j k => le_add_of_close_eq_inr h (hks k) i j,
    fun i j => (zeroDiag_le h0 i j).trans (le_of_close_eq_inr h i j), fun i j w hw => ?_⟩
  unfold zeroDiag at hw
  split_ifs at hw with e
  · exact ⟨[], e, by simpa using WithTop.coe_injective hw⟩
  · exact exists_isWalk_walkWeight_eq_of_close_eq_inr h hw

/-- **Shortest distances exist exactly when no closed walk has negative weight.** -/
theorem exists_isShortestDistanceMatrix_iff_walkWeight_nonneg [Finite V] {D : V → V → WithTop G} :
    (∃ d, IsShortestDistanceMatrix D d) ↔
      ∀ v p, (distanceGraph D).IsWalk (fun _ => True) v v p →
        0 ≤ (distanceGraph D).walkWeight p := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨d, hd⟩ v p hp
    have := hd.le_walkWeight hp
    rw [hd.self] at this
    exact_mod_cast this
  · intro h
    cases hc : close D Finset.univ.toList with
    | inl k =>
      obtain ⟨p, hp, hneg⟩ := exists_isWalk_walkWeight_neg_of_close_eq_inl hc
      exact absurd (h k p hp) (not_le.mpr hneg)
    | inr D' => exact ⟨_, isShortestDistanceMatrix_zeroDiag_of_close_eq_inr (by simp) hc⟩

end Cslib.Algorithms.ShortestPaths
