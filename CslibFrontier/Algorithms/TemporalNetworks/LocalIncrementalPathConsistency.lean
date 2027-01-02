/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.IncrementalPathConsistency
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.List.Append
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.Abel

/-!
# Tightening a constraint: visiting only what changes

`IncrementalPathConsistency.tighten` restores partial path consistency by visiting every vertex. If
the tightened constraint affects only a few entries, most of these visits do nothing. The improved
algorithm of Planken, de Weerdt and Yorke-Smith passes information on only from vertices with a
changed entry, and stops when no vertex can still be affected. This module shows that it has the
same result, and that the vertices visited in full are exactly the start `a` and the ends of the
changed entries.

A visit of `v` compares the entries between `v` and its neighbors that were visited in full. If none
of them changes, the visit is dropped. The next vertex is one with the most neighbors visited in
full, and the search ends when there is none with at least two.

## Main definitions

* `IncrementalPathConsistency.visit`: one visit (the procedure `Tag-improved` of the source).
* `IncrementalPathConsistency.localSearch`, `IncrementalPathConsistency.localRun`: the search. The
  result has the state and the list of the full visits, the last one first.
* `IncrementalPathConsistency.localRunImpl`: materialized array-backed compiler implementation of
  `localRun`.
* `IncrementalPathConsistency.tightenLocal`: the algorithm.

## Main results

* `IncrementalPathConsistency.tightenLocal_eq_tighten`: for a chordal graph `Γ`, a partially
  path-consistent `D` and an edge from `a` to `b`, the result is that of `tighten`. The two
  agree for every list of vertices. So the results on `tighten`, which need a list with all
  vertices, hold for it too.
* `IncrementalPathConsistency.mem_localRun_iff`: a vertex is visited in full exactly if it is `a` or
  one of its entries changes. This holds for every network.
* `IncrementalPathConsistency.nodup_localRun`: no vertex is visited in full twice.
* `IncrementalPathConsistency.localRun_eq_localRunImpl`: unconditional `@[csimp]` compiler
  replacement of `localRun` by `localRunImpl`.

## The proof

Call a vertex affected if one of its entries has to go down. Along a perfect elimination order that
ends with `b` and `a`, an entry that has to go down comes from another one that is closer to the end
(`Improves.exists_left`, `Improves.exists_right`). So some shortest paths that lower an entry stay
within the affected vertices, and the network can be restricted to them (`exists_restriction`). The
full visits are then the visits of the basic algorithm on this restricted network, in the order of a
maximum cardinality search. When an affected vertex is left, the last one in a completed order has
two neighbors that were visited in full, so the search does not stop too early.

This needs a list with all vertices. For other lists, both algorithms run in the subgraph of `a`,
`b` and the listed vertices, and leave all other entries unchanged.

## Comparison with the source

These results are the correctness part of [PlankenDeWeerdtYorkeSmith2010], Theorem 5, and its claim
that exactly the ends of changed entries are visited completely, besides `a`.

* **Running time.** The source bounds the time in two ways: by the number of edges of the chordal
  graph, and by the number of ends of changed entries times the greatest degree. These bounds are
  proved for a program in `CslibFrontier.Algorithms.WordRAM.TemporalNetworks.ConstraintTightening`.
* **The vertex `a`.** The source counts `a` among the ends of changed entries. If the bound does not
  change, there are none, but `a` is still visited in full. If the bound would go up, the algorithm
  returns `D` before any visit, and `localRun` describes a search that is not made.
* **Lemma 4.** The source says that any updated shortest path can be traced among the affected
  vertices, and proves it with a chord argument for a path with the fewest edges. If there are ties,
  other shortest paths may leave the affected vertices. The proof here uses a perfect elimination
  order, and shows that some shortest paths stay within them.
* **Line 9 of Algorithm 1.** As for `tighten`, only unvisited vertices are compared. As printed, the
  line compares all vertices, and then the search can stop too early.
* **Stored distances.** The source does not lower the stored distances of a vertex again after its
  visit. Here this holds only for full visits. The stored distances of the other visited vertices
  are not read again, so this makes no difference.
* **Ties and numbers.** As for `tighten`: ties go to the first vertex in the input list, and weights
  lie in any linearly ordered commutative monoid.

## References

* [L. R. Planken, M. M. de Weerdt and N. Yorke-Smith, *Incrementally Solving STNs by Enforcing
  Partial Path Consistency*][PlankenDeWeerdtYorkeSmith2010], Section 3: Procedure Tag-improved,
  Lemma 4, Theorem 5
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open ShortestPaths Cslib.ForMathlib.SimpleGraph Cslib.Algorithms.Lean MaximumCardinalitySearch

variable {V G : Type*} [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

namespace IncrementalPathConsistency

section Algorithm

variable [AddCommMonoid G] [LinearOrder G]

variable (Γ) in
/-- Visit `v`. The pair has the state and the list of the vertices visited in full. If no entry
between `v` and these vertices changes, the visit is dropped. -/
@[expose] def visit (c : G) (v : V) (p : State V G × List V) : State V G × List V :=
  let s := tag Γ c p.2 v p.1
  if ∃ x ∈ p.2, s.weight x v ≠ p.1.weight x v ∨ s.weight v x ≠ p.1.weight v x then
    (s, v :: p.2)
  else p

variable (Γ) in
/-- Visit the vertices `rem`, always one with the most neighbors visited in full, until none is left
with at least two such neighbors. -/
@[expose] def localSearch (c : G) (p : State V G × List V) (rem : List V) : State V G × List V :=
  match _h : rem.argmax (count Γ p.2) with
  | none => p
  | some v =>
    if count Γ p.2 v < 2 then p else localSearch c (visit Γ c v p) (rem.filter fun u => u ≠ v)
termination_by rem.length
decreasing_by
  rw [List.unattach_filter (g := fun u => decide (u ≠ v)) (hf := fun _ _ => rfl),
    List.unattach_attach]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨v, List.argmax_mem _h, by simp⟩

variable (Γ) in
/-- Start with a full visit of `a` and a visit of `b`, and search on. The list `vs` has all
vertices. -/
@[expose] def localRun (vs : List V) (D : V → V → WithTop G) (a b : V) (c : G) :
    State V G × List V :=
  localSearch Γ c (visit Γ c b (propagate Γ D a b c [a], [a])) (vs.filter fun v => v ≠ a ∧ v ≠ b)

/-- Add two `WithTop G` values directly without allocating an `Option.map₂` closure. -/
@[inline] private def addWT [Add G] (x y : WithTop G) : WithTop G :=
  match x, y with
  | (a : G), (b : G) => ((a + b : G) : WithTop G)
  | _, _ => ⊤

/-- Candidate vertex in the local search queue, caching its visited-neighbor count and current
distances to `a` and from `b`. -/
private structure LocalCand (V G : Type*) where
  vertex : V
  count : ℕ
  toA : WithTop G
  fromB : WithTop G

/-- Full-visited vertex record, caching its final distances to `a` and from `b`. -/
private structure LocalVisit (V G : Type*) where
  vertex : V
  toA : WithTop G
  fromB : WithTop G

variable (Γ) in
/-- Populate the initial candidate array for vertices of `vs` other than `a` and `b` after full
visits of `a` and `b`. -/
private def initCands (D : V → V → WithTop G) (a b : V) (dba : WithTop G)
    (acc : Array (LocalCand V G)) : List V → Array (LocalCand V G)
  | [] => acc
  | u :: vs =>
    let acc' :=
      if u ≠ a ∧ u ≠ b then
        let adjA := decide (Γ.Adj u a)
        let adjB := decide (Γ.Adj u b)
        let t₀ := if adjA then D u a else ⊤
        let toA := if adjB then min t₀ (addWT (D u b) dba) else t₀
        let fromB := if adjB then D b u else ⊤
        acc.push ⟨u, adjA.toNat + adjB.toNat, toA, fromB⟩
      else acc
    initCands D a b dba acc' vs

variable (Γ) in
/-- Compact `cands` in place by dropping all entries for `v`; when `changed` is true, increment the
cached neighbor count and relax `toA`/`fromB` for each remaining neighbor of `v`. -/
private def compactCands (D : V → V → WithTop G) (v : V) (changed : Bool)
    (vToA vFromB : WithTop G) (cands : Array (LocalCand V G)) (i w : ℕ) (hwi : w ≤ i) :
    Array (LocalCand V G) :=
  if hi : i < cands.size then
    let e := cands[i]
    if e.vertex = v then
      compactCands D v changed vToA vFromB cands (i + 1) w (Nat.le_succ_of_le hwi)
    else
      let e' :=
        if changed && decide (Γ.Adj e.vertex v) then
          ⟨e.vertex, e.count + 1, min e.toA (addWT (D e.vertex v) vToA),
            min e.fromB (addWT vFromB (D v e.vertex))⟩
        else e
      let cands' := cands.set w e' (Nat.lt_of_le_of_lt hwi hi)
      compactCands D v changed vToA vFromB cands' (i + 1) (w + 1) (Nat.succ_le_succ hwi)
  else
    cands.shrink w
termination_by cands.size - i

/-- Scan `cands[i .. cands.size)` for the first candidate with strictly largest count. -/
private def findBest (cands : Array (LocalCand V G)) (i : ℕ)
    (best : LocalCand V G) : LocalCand V G :=
  if hi : i < cands.size then
    let e := cands[i]
    findBest cands (i + 1) (if best.count < e.count then e else best)
  else best
termination_by cands.size - i

variable (Γ) in
/-- Check whether visiting `v` lowers any edge weight between `v` and `visData[i ..)`. -/
private def hasChanged (D : V → V → WithTop G) (v : V) (vToAC cFromB : WithTop G)
    (visData : Array (LocalVisit V G)) (i : ℕ) : Bool :=
  if hi : i < visData.size then
    let e := visData[i]
    if Γ.Adj e.vertex v ∧ (addWT e.toA cFromB < D e.vertex v ∨
        addWT vToAC e.fromB < D v e.vertex) then true
    else hasChanged D v vToAC cFromB visData (i + 1)
  else false
termination_by visData.size - i

variable (Γ) in
/-- Run up to `fuel` rounds of materialized local search over the compacted candidate array `cands`,
returning the list of full visits (last visit first). -/
private def localSearchLoop (D : V → V → WithTop G) (c : G) :
    ℕ → List V → Array (LocalVisit V G) → Array (LocalCand V G) → List V
  | 0, vis, _, _ => vis
  | fuel + 1, vis, visData, cands =>
    if h : 0 < cands.size then
      let best := findBest cands 1 cands[0]
      if best.count < 2 then vis
      else
        let fl := hasChanged Γ D best.vertex (addWT best.toA (c : WithTop G))
          (addWT (c : WithTop G) best.fromB) visData 0
        let cands' := compactCands Γ D best.vertex fl best.toA best.fromB cands 0 0 (Nat.zero_le 0)
        localSearchLoop D c fuel (if fl then best.vertex :: vis else vis)
          (if fl then visData.push ⟨best.vertex, best.toA, best.fromB⟩ else visData) cands'
    else vis

variable (Γ) in
/-- Materialized array-backed compiler implementation of `localRun`. Maintains incremental
visited-neighbor counts and cached `toA`/`fromB` distances in place during the local search, then
materializes the final `State` via `propagate` (compiled through `propagateImpl`). -/
def localRunImpl (vs : List V) (D : V → V → WithTop G) (a b : V) (c : G) :
    State V G × List V :=
  let vis :=
    if Γ.Adj a b ∧ (c : WithTop G) < D a b then
      let dba := D b a
      let cands := initCands Γ D a b dba (Array.emptyWithCapacity vs.length) vs
      let visData : Array (LocalVisit V G) := #[⟨a, 0, ⊤⟩, ⟨b, dba, 0⟩]
      localSearchLoop Γ D c cands.size [b, a] visData cands
    else [a]
  (propagate Γ D a b c vis, vis)

omit [DecidableEq V] [DecidableRel Γ.Adj] [AddCommMonoid G] [LinearOrder G] in
private theorem addWT_eq [Add G] (x y : WithTop G) : addWT x y = x + y := by
  cases x <;> cases y <;> rfl

private theorem toList_initCands {D : V → V → WithTop G} {a b : V} (c : G) (hab : Γ.Adj a b) :
    ∀ (vs : List V) (acc : Array (LocalCand V G)),
      (initCands Γ D a b (D b a) acc vs).toList = acc.toList ++
        (vs.filter fun u => u ≠ a ∧ u ≠ b).map fun u =>
          ⟨u, count Γ [b, a] u, (propagate Γ D a b c [b, a]).toA u,
            (propagate Γ D a b c [b, a]).fromB u⟩
  | [], acc => by simp [initCands]
  | u :: vs, acc => by
    rw [initCands, List.filter_cons, toList_initCands c hab]
    exact if hu : u ≠ a ∧ u ≠ b then by
      by_cases ha : Γ.Adj u a <;> by_cases hb : Γ.Adj u b <;>
        simp [hu, ha, hb, addWT_eq, count, propagate, tag, hab.symm, hab.ne, hab.ne.symm]
    else by simp [hu]

omit [DecidableEq V] [DecidableRel Γ.Adj] [AddCommMonoid G] [LinearOrder G] in
private theorem some_findBest_eq {f : V → LocalCand V G} {fc : V → ℕ}
    (hf : ∀ u, (f u).count = fc u) {rem : List V} {cands : Array (LocalCand V G)}
    (hc : cands.toList = rem.map f) (i : ℕ) (b : V) :
    some (findBest cands i (f b)) =
      ((rem.drop i).foldl (List.argAux fun x y => fc y < fc x) (some b)).map f := by
  rw [findBest]
  have hlen : rem.length = cands.size := by simpa using (congrArg List.length hc).symm
  split_ifs with hi
  · simp only [List.drop_eq_getElem_cons (hlen ▸ hi), List.foldl_cons, List.argAux,
      show cands[i] = f (rem[i]'(hlen ▸ hi)) by simpa [hc] using (Array.getElem_toList hi).symm, hf]
    split_ifs <;> exact some_findBest_eq hf hc (i + 1) _
  · simp [List.drop_eq_nil_of_le (hlen ▸ Nat.le_of_not_lt hi)]
termination_by cands.size - i

omit [DecidableEq V] in
private theorem hasChanged_eq_true (D : V → V → WithTop G) (v : V) (vToAC cFromB : WithTop G)
    (visData : Array (LocalVisit V G)) (i : ℕ) :
    hasChanged Γ D v vToAC cFromB visData i = true ↔
      ∃ e ∈ visData.toList.drop i, Γ.Adj e.vertex v ∧
        (e.toA + cFromB < D e.vertex v ∨ vToAC + e.fromB < D v e.vertex) := by
  rw [hasChanged]
  by_cases hi : i < visData.size
  · simp [hi, List.drop_eq_getElem_cons (l := visData.toList) (by simpa using hi),
      Array.getElem_toList, addWT_eq, hasChanged_eq_true D v vToAC cFromB visData (i + 1)]
  · simp [hi, List.drop_eq_nil_of_le (show visData.toList.length ≤ i by simpa using hi)]
termination_by visData.size - i

private theorem toList_compactCands (D : V → V → WithTop G) (v : V) (changed : Bool)
    (vToA vFromB : WithTop G) (cands : Array (LocalCand V G)) (i w : ℕ) (hwi : w ≤ i) :
    (compactCands Γ D v changed vToA vFromB cands i w hwi).toList =
      cands.toList.take w ++
        (cands.toList.drop i).filterMap fun e =>
          if e.vertex = v then none
          else some <|
            if changed && decide (Γ.Adj e.vertex v) then
              ⟨e.vertex, e.count + 1, min e.toA (D e.vertex v + vToA),
                min e.fromB (vFromB + D v e.vertex)⟩
            else e := by
  rw [compactCands]
  by_cases hi : i < cands.size
  · simp only [hi, ↓reduceDIte, List.drop_eq_getElem_cons (l := cands.toList) (by simpa using hi),
      Array.getElem_toList, List.filterMap_cons, addWT_eq]
    by_cases hv : cands[i].vertex = v
    · simpa [hv] using toList_compactCands D v changed vToA vFromB cands (i + 1) w (by omega)
    · rw [ite_eq_right hv, toList_compactCands, Array.toList_set, List.take_set,
        List.take_succ_eq_append_getElem (by simpa using Nat.lt_of_le_of_lt hwi hi), List.drop_set]
      simp [hv, show w ≤ cands.size by omega, hwi]
  · simp [hi, List.drop_eq_nil_of_le (show cands.toList.length ≤ i by simpa using hi)]
termination_by cands.size - i

private theorem localSearchLoop_eq (D : V → V → WithTop G) (a b : V) (c : G) :
    ∀ (fuel : ℕ) (vis rem : List V) (visData : Array (LocalVisit V G))
      (cands : Array (LocalCand V G)),
      rem.length ≤ fuel →
      (∀ u ∈ rem, u ∉ vis) →
      (∀ i j, ¬(i ∈ vis ∧ j ∈ vis) → (propagate Γ D a b c vis).weight i j = D i j) →
      visData.toList = vis.reverse.map (fun x =>
        ⟨x, (propagate Γ D a b c vis).toA x, (propagate Γ D a b c vis).fromB x⟩) →
      cands.toList = rem.map (fun u =>
        ⟨u, count Γ vis u, (propagate Γ D a b c vis).toA u,
          (propagate Γ D a b c vis).fromB u⟩) →
      let L := localSearchLoop Γ D c fuel vis visData cands
      (propagate Γ D a b c L, L) = localSearch Γ c (propagate Γ D a b c vis, vis) rem
  | 0, _, _, _, _, hle, _, _, _, _ => by
    simp [localSearchLoop, localSearch, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)]
  | _ + 1, _, [], _, cands, _, _, _, _, hcands => by
    simp [localSearchLoop, localSearch, ← Array.length_toList, hcands]
  | fuel + 1, vis, r₀ :: rest, visData, cands, hle, hrem, hwt, hvis, hcands => by
    let s := propagate Γ D a b c vis
    let f : V → LocalCand V G := fun u => ⟨u, count Γ vis u, s.toA u, s.fromB u⟩
    have hpos : 0 < cands.size := by simp [← Array.length_toList, hcands]
    rw [localSearch]
    split
    · next hmax => simp at hmax
    rename_i v hmax
    have hfv : findBest cands 1 cands[0] = f v := Option.some.inj <| by
      simpa [show cands[0] = f r₀ by simpa [hcands] using (Array.getElem_toList hpos).symm] using
        (some_findBest_eq (f := f) (fun _ => rfl) hcands 1 r₀).trans (congrArg _ hmax)
    by_cases hlt2 : count Γ vis v < 2
    · simp [localSearchLoop, hpos, hfv, f, hlt2]
    simp only [localSearchLoop, hpos, ↓reduceDIte, hfv, f, hlt2, ↓reduceIte]
    have hv := List.argmax_mem hmax
    set fl := hasChanged Γ D v (addWT (s.toA v) c) (addWT c (s.fromB v)) visData 0
    have hch : fl = true ↔ ∃ x ∈ vis, (tag Γ c vis v s).weight x v ≠ s.weight x v ∨
        (tag Γ c vis v s).weight v x ≠ s.weight v x :=
      (hasChanged_eq_true ..).trans <| by
        simpa [hvis] using exists_congr fun x => and_congr_right fun hx => by
          simp [addWT_eq, SimpleGraph.adj_comm, tag, hx, hrem v hv, s, add_assoc, ← and_or_left,
            hwt x v (fun h => hrem v hv h.2), hwt v x (fun h => hrem v hv h.1)]
    rw [show visit Γ c v (s, vis) = (propagate Γ D a b c (if fl then v :: vis else vis),
        if fl then v :: vis else vis) by cases hc : fl <;> simp [visit, s, hc, ← hch, propagate]]
    refine localSearchLoop_eq D a b c fuel _ _ _ _ (Nat.le_of_lt_succ <|
      (List.length_filter_lt_length_iff_exists.mpr ⟨v, hv, by simp⟩).trans_le hle)
      (by cases fl <;> simp +contextual [hrem]) ?_
      (by cases fl <;> simp +contextual [hvis, s, propagate, tag, List.map_reverse]) ?_
    · cases fl
      · simpa using hwt
      · exact fun i j hij => by
          simpa [propagate, tag, hwt i j fun h => hij ⟨.tail _ h.1, .tail _ h.2⟩] using
            fun _ h => (hij (by rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> simp [*])).elim
    · rw [toList_compactCands, List.take_zero, List.nil_append, List.drop_zero, hcands,
        List.filterMap_map, ← List.filterMap_eq_map', List.filterMap_filter]
      refine List.filterMap_congr rfl fun u hu => if huv : u = v then by simp [huv] else by
        cases fl <;> by_cases hadj : Γ.Adj u v <;> simp [huv, hadj, s, count, propagate, tag,
          hrem u hu, hwt u v (fun h => hrem u hu h.1), hwt v u (fun h => hrem u hu h.2)]

/-- `localRun` agrees unconditionally with its materialized compiler implementation
`localRunImpl`. -/
@[csimp] theorem localRun_eq_localRunImpl : @localRun = @localRunImpl := by
  funext V G _ Γ _ _ _ vs D a b c
  unfold localRun localRunImpl
  split_ifs with habc
  · have hcands := toList_initCands (Γ := Γ) (D := D) c habc.1 vs (.emptyWithCapacity vs.length)
    simp only [Array.emptyWithCapacity_eq, Array.toList_empty, List.nil_append] at hcands
    rw [show visit Γ c b (propagate Γ D a b c [a], [a]) = _ from ite_eq_left
      ⟨a, .head _, .inl <| by simp [propagate, tag, habc.1, habc.1.ne, habc.2.le, habc.2.ne]⟩]
    exact (localSearchLoop_eq D a b c _ [b, a] _ _ _
      (by simpa using (congrArg List.length hcands).ge) (by simp +contextual)
      (fun i j hij => by simpa [propagate, tag] using fun _ h =>
        (hij (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)).elim)
      (by simp [propagate, tag, habc.1.symm, habc.1.ne, habc.1.ne.symm]) hcands).symm
  · rw [show visit Γ c b (propagate Γ D a b c [a], [a]) = _ from ite_eq_right <| by
      simpa [tag, propagate, SimpleGraph.adj_comm] using
        ⟨fun h => by simp [h.ne, not_lt.mp (habc ⟨h, ·⟩)], fun h => by simp [h.ne, h.ne.symm]⟩,
      localSearch]
    split <;> first | rfl | exact ite_eq_left (Nat.lt_succ_of_le List.countP_le_length)

variable (Γ) in
/-- **Incremental partial path consistency, visiting only what changes**: tighten the bound of `D`
from `a` to `b` to `c`, where `vs` lists all vertices, possibly more than once. The result is `none`
if the network becomes inconsistent, and `D` if its bound is already below `c`. -/
@[expose] def tightenLocal (vs : List V) (D : V → V → WithTop G) (a b : V) (c : G) :
    Option (V → V → WithTop G) :=
  if c + D b a < 0 then none
  else if D a b < c then some D
  else some (localRun Γ vs D a b c).1.weight

end Algorithm

variable [AddCommMonoid G] [LinearOrder G] {D d : V → V → WithTop G} {a b : V} {c : G}

/-- A visit adds at most the visited vertex to the full visits. -/
private theorem visit_snd (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (c : G) (v : V)
    (p : State V G × List V) :
    (visit Γ c v p).2 = v :: p.2 ∨ (visit Γ c v p).2 = p.2 := by
  unfold visit
  dsimp only
  split_ifs <;> simp

/-- The search visits no vertex in full twice. -/
private theorem nodup_localSearch (p : State V G × List V) (rem : List V) (hp : p.2.Nodup)
    (hrem : ∀ v ∈ rem, v ∉ p.2) : (localSearch Γ c p rem).2.Nodup := by
  rw [localSearch]
  split
  · exact hp
  next v hmax =>
    have hv := List.argmax_mem hmax
    split_ifs
    · exact hp
    refine nodup_localSearch _ _ ?_ fun u hu => ?_
    · rcases visit_snd Γ c v p with h | h <;> rw [h]
      exacts [hp.cons (hrem v hv), hp]
    · obtain ⟨hu, huv⟩ := List.mem_filter.mp hu
      rcases visit_snd Γ c v p with h | h <;> rw [h]
      · exact List.mem_cons.not.mpr (not_or.mpr ⟨by simpa using huv, hrem u hu⟩)
      · exact hrem u hu
termination_by rem.length
decreasing_by exact List.length_filter_lt_length_iff_exists.mpr ⟨_, hv, by simp⟩

/-- What the search keeps, for any network: entries only go down, a changed entry lies between two
vertices visited in full, and each of these other than `a` has a changed entry. -/
private structure Tracks (D : V → V → WithTop G) (a : V) (p : State V G × List V) : Prop where
  root : a ∈ p.2
  le : ∀ i j, p.1.weight i j ≤ D i j
  mem : ∀ i j, p.1.weight i j ≠ D i j → i ∈ p.2 ∧ j ∈ p.2
  changed : ∀ v ∈ p.2, v = a ∨ ∃ y, p.1.weight v y ≠ D v y ∨ p.1.weight y v ≠ D y v

/-- A visit keeps this. -/
private theorem Tracks.visit {p : State V G × List V} (h : Tracks D a p) (c : G) (v : V) :
    Tracks D a (visit Γ c v p) := by
  have hle (i j : V) : (tag Γ c p.2 v p.1).weight i j ≤ p.1.weight i j := by
    simp only [tag]
    split_ifs <;> simp
  have hlt {i j : V} (hij : (tag Γ c p.2 v p.1).weight i j ≠ p.1.weight i j) :
      (tag Γ c p.2 v p.1).weight i j ≠ D i j :=
    (((hle i j).lt_of_ne hij).trans_le (h.le i j)).ne
  have hne {i j : V} (hij : p.1.weight i j ≠ D i j) :
      (tag Γ c p.2 v p.1).weight i j ≠ D i j :=
    ((hle i j).trans_lt ((h.le i j).lt_of_ne hij)).ne
  unfold IncrementalPathConsistency.visit
  dsimp only
  split_ifs with hch
  · refine ⟨List.mem_cons_of_mem _ h.root, fun i j => (hle i j).trans (h.le i j),
      fun i j hij => ?_, fun u hu => ?_⟩
    · by_cases hw : p.1.weight i j = D i j
      · rw [← hw] at hij
        simp only [tag, ne_eq, ite_eq_right_iff, not_forall] at hij
        obtain ⟨⟨-, ⟨hi, rfl⟩ | ⟨rfl, hj⟩⟩, -⟩ := hij <;> simp [*]
      · exact (h.mem i j hw).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · rcases List.mem_cons.mp hu with rfl | hu
      · obtain ⟨x, -, hx⟩ := hch
        exact .inr ⟨x, hx.symm.imp hlt hlt⟩
      · exact (h.changed u hu).imp_right fun ⟨y, hy⟩ => ⟨y, hy.imp hne hne⟩
  · exact h

/-- The search keeps this. -/
private theorem Tracks.localSearch (c : G) (p : State V G × List V) (rem : List V)
    (h : Tracks D a p) : Tracks D a (localSearch Γ c p rem) := by
  rw [IncrementalPathConsistency.localSearch]
  split
  · exact h
  next v hmax =>
    have hv := List.argmax_mem hmax
    split_ifs
    · exact h
    · exact Tracks.localSearch c _ _ (h.visit c v)
termination_by rem.length
decreasing_by exact List.length_filter_lt_length_iff_exists.mpr ⟨_, hv, by simp⟩

/-- The vertices visited in full are `a` and the ends of the changed entries of the run. -/
private theorem mem_localRun_iff_weight (vs : List V) (D : V → V → WithTop G) (a b : V) (c : G)
    (v : V) :
    v ∈ (localRun Γ vs D a b c).2 ↔ v = a ∨ ∃ y,
      (localRun Γ vs D a b c).1.weight v y ≠ D v y ∨
        (localRun Γ vs D a b c).1.weight y v ≠ D y v := by
  have h : Tracks D a (localRun Γ vs D a b c) := by
    refine Tracks.localSearch c _ _ (Tracks.visit ⟨by simp, ?_, ?_, ?_⟩ c b) <;>
      simp [propagate, tag]
  refine ⟨h.changed v, ?_⟩
  rintro (rfl | ⟨y, hy | hy⟩)
  exacts [h.root, (h.mem _ _ hy).1, (h.mem _ _ hy).2]

/-- If the bound does not go down, the search stops after `a`. -/
private theorem localRun_of_le (vs : List V) (h : D a b ≤ c) :
    localRun Γ vs D a b c = (propagate Γ D a b c [a], [a]) := by
  have hv : visit Γ c b (propagate Γ D a b c [a], [a]) = (propagate Γ D a b c [a], [a]) := by
    refine ite_eq_right ?_
    by_cases hab : a = b
    · simp [tag, hab]
    · simp [tag, propagate, hab, Ne.symm hab, h]
  rw [localRun, hv, localSearch]
  split
  · rfl
  · exact ite_eq_left (Nat.lt_succ_of_le List.countP_le_length)

/-- **Only the vertices with a changed entry are visited in full**, besides `a`. This holds for
every network. -/
theorem mem_localRun_iff {vs : List V} {D' : V → V → WithTop G}
    (h : tightenLocal Γ vs D a b c = some D') (v : V) :
    v ∈ (localRun Γ vs D a b c).2 ↔ v = a ∨ ∃ y, D' v y ≠ D v y ∨ D' y v ≠ D y v := by
  unfold tightenLocal at h
  split_ifs at h with h₁ h₂ <;> obtain rfl := Option.some.inj h
  · simp [localRun_of_le vs h₂.le]
  · exact mem_localRun_iff_weight vs D a b c v

/-- **No vertex is visited in full twice.** This holds for every network. -/
theorem nodup_localRun (vs : List V) (D : V → V → WithTop G) (a b : V) (c : G) :
    (localRun Γ vs D a b c).2.Nodup := by
  rcases eq_or_ne a b with rfl | hab
  · have hv : visit Γ c a (propagate Γ D a a c [a], [a]) = (propagate Γ D a a c [a], [a]) := by
      simp [visit, tag]
    rw [localRun, hv]
    exact nodup_localSearch _ _ (by simp) (by simp)
  · refine nodup_localSearch _ _ ?_ fun v hv => ?_
    · rcases visit_snd Γ c b (propagate Γ D a b c [a], [a]) with h | h <;> rw [h] <;>
        simp [hab.symm]
    · obtain ⟨hva, hvb⟩ : v ≠ a ∧ v ≠ b := by simpa using (List.mem_filter.mp hv).2
      rcases visit_snd Γ c b (propagate Γ D a b c [a], [a]) with h | h <;> rw [h] <;>
        simp [hva, hvb]

/-- The entry from `i` to `j` has to go down. -/
private def Improves (Γ : SimpleGraph V) (D d : V → V → WithTop G) (a b : V) (c : G) (i j : V) :
    Prop :=
  Γ.Adj i j ∧ d i a + c + d b j < D i j

/-- The vertices with an entry that has to go down. -/
private def Affected (Γ : SimpleGraph V) (D d : V → V → WithTop G) (a b : V) (c : G) (v : V) :
    Prop :=
  ∃ y, Improves Γ D d a b c v y ∨ Improves Γ D d a b c y v

section Descent

variable [IsOrderedAddMonoid G]

omit [DecidableEq V] [DecidableRel Γ.Adj] in
/-- If the entry from `u` has to go down, so does one from the next vertex on a shortest path from
`u` to `a`. -/
private theorem Improves.exists_left (hD : IsPartiallyPathConsistent Γ D)
    (hd : IsShortestDistanceMatrix D d)
    (hc : 0 ≤ c + d b a) {T : List V} (hT : IsPerfectEliminationOrder Γ (T ++ [b, a]))
    (hmem : ∀ v, v ∈ T ++ [b, a]) {u v : V} {vis : List V} (hs : u :: vis <:+ T ++ [b, a])
    (hv : v ∈ vis) (hua : u ≠ a) (h : Improves Γ D d a b c u v) :
    ∃ z ∈ vis, z ≠ v ∧ Γ.Adj u z ∧ d u a = D u z + d z a ∧ Improves Γ D d a b c z v := by
  obtain ⟨huv, h⟩ := h
  rcases exists_first_arc hD hd hT hmem hs with h' | h' | ⟨z, hz, huz, h'⟩
  · exact (hua h').elim
  · simp [h'] at h
  have hzv : z ≠ v := by
    rintro rfl
    refine h.not_ge ?_
    calc D u z ≤ D u z + (d z a + c + d b z) := le_add_of_nonneg_right <|
          calc (0 : WithTop G) ≤ c + (d b z + d z a) :=
                hc.trans (add_le_add_right (hd.tri b a z) _)
            _ = _ := by abel
      _ = _ := by rw [h']; abel
  have hzv' : Γ.Adj z v := (hT.of_suffix hs).adj_of_cons hz hv hzv huz huv
  refine ⟨z, hz, hzv, huz, h', hzv', lt_of_not_ge fun hle => h.not_ge ?_⟩
  calc D u v ≤ D u z + D z v := hD.tri u v z huv huz hzv'
    _ ≤ D u z + (d z a + c + d b v) := add_le_add_right hle _
    _ = _ := by rw [h']; abel

omit [DecidableEq V] [DecidableRel Γ.Adj] in
/-- If the entry to `v` has to go down, so does one to the previous vertex on a shortest path from
`b` to `v`. -/
private theorem Improves.exists_right (hD : IsPartiallyPathConsistent Γ D)
    (hd : IsShortestDistanceMatrix D d) (hdD : ∀ i j, Γ.Adj i j → d i j = D i j)
    (hc : 0 ≤ c + d b a) {T : List V} (hT : IsPerfectEliminationOrder Γ (T ++ [b, a]))
    (hmem : ∀ v, v ∈ T ++ [b, a]) {u v : V} {vis : List V} (hs : v :: vis <:+ T ++ [b, a])
    (hu : u ∈ vis) (hvb : v ≠ b) (h : Improves Γ D d a b c u v) :
    ∃ z ∈ vis, z ≠ u ∧ Γ.Adj v z ∧ d b v = d b z + D z v ∧ Improves Γ D d a b c u z := by
  obtain ⟨huv, h⟩ := h
  rcases exists_last_arc hD hd hT hmem hs with rfl | h' | h' | ⟨z, hz, hvz, h'⟩
  · refine (h.not_ge ?_).elim
    rw [← hdD u v huv, add_assoc]
    exact le_add_of_nonneg_right hc
  · exact (hvb h').elim
  · simp [h'] at h
  have hzu : z ≠ u := by
    rintro rfl
    refine h.not_ge ?_
    calc D z v ≤ D z v + (d z a + c + d b z) := le_add_of_nonneg_right <|
          calc (0 : WithTop G) ≤ c + (d b z + d z a) :=
                hc.trans (add_le_add_right (hd.tri b a z) _)
            _ = _ := by abel
      _ = _ := by rw [h']; abel
  have huz : Γ.Adj u z := (hT.of_suffix hs).adj_of_cons hu hz hzu.symm huv.symm hvz
  refine ⟨z, hz, hzu, hvz, h', huz, lt_of_not_ge fun hle => h.not_ge ?_⟩
  calc D u v ≤ D u z + D z v := hD.tri u v z huv huz hvz.symm
    _ ≤ (d u a + c + d b z) + D z v := add_le_add_left hle _
    _ = _ := by rw [h']; abel

omit [DecidableEq V] [DecidableRel Γ.Adj] in
/-- If an entry between `v` and any vertex has to go down, so does one in the same direction between
`v` and a vertex that comes later in the order. -/
private theorem Improves.exists_mem (hD : IsPartiallyPathConsistent Γ D)
    (hd : IsShortestDistanceMatrix D d) (hdD : ∀ i j, Γ.Adj i j → d i j = D i j)
    (hc : 0 ≤ c + d b a) {T : List V} (hT : IsPerfectEliminationOrder Γ (T ++ [b, a]))
    (hmem : ∀ v, v ∈ T ++ [b, a]) {v : V} {L : List V} (ha : a ∈ v :: L) (hb : b ∈ v :: L) :
    ∀ (P : List V) (_ : P ++ v :: L <:+ T ++ [b, a]) (y : V) (_ : y ∈ P ++ v :: L),
      (Improves Γ D d a b c v y → ∃ z ∈ L, Improves Γ D d a b c v z) ∧
      (Improves Γ D d a b c y v → ∃ z ∈ L, Improves Γ D d a b c z v)
  | [], _, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨fun h => (h.1.ne rfl).elim, fun h => (h.1.ne rfl).elim⟩
    · exact ⟨fun h => ⟨y, hy, h⟩, fun h => ⟨y, hy, h⟩⟩
  | p :: P, hs, y, hy => by
    have ih := exists_mem hD hd hdD hc hT hmem ha hb P ((List.suffix_cons _ _).trans hs)
    rcases List.mem_cons.mp hy with rfl | hy
    · have hy : y ∉ P ++ v :: L := (List.nodup_cons.mp (hT.nodup.sublist hs.sublist)).1
      have hv : v ∈ P ++ v :: L := by simp
      have hya : y ≠ a := by rintro rfl; exact hy (List.mem_append_right _ ha)
      have hyb : y ≠ b := by rintro rfl; exact hy (List.mem_append_right _ hb)
      constructor <;> intro h
      · obtain ⟨z, hz, -, -, -, h⟩ := h.exists_right hD hd hdD hc hT hmem hs hv hyb
        exact (ih z hz).1 h
      · obtain ⟨z, hz, -, -, -, h⟩ := h.exists_left hD hd hc hT hmem hs hv hya
        exact (ih z hz).2 h
    · exact ih y hy

end Descent

/-! ### Restriction to a set of vertices -/

/-- The edges of `Γ` within `S`. This is `(Γ.induce {v | S v}).spanningCoe`, with a simpler
adjacency. -/
private def onSet (Γ : SimpleGraph V) (S : V → Prop) : SimpleGraph V where
  Adj i j := Γ.Adj i j ∧ S i ∧ S j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [DecidableEq V] [DecidableRel Γ.Adj] in
/-- Adjacency in the restricted graph. -/
private theorem onSet_adj {S : V → Prop} {i j : V} :
    (onSet Γ S).Adj i j ↔ Γ.Adj i j ∧ S i ∧ S j := .rfl

open Classical in
/-- The entries of `D` within `S`. -/
private noncomputable def entriesOn (D : V → V → WithTop G) (S : V → Prop) (i j : V) : WithTop G :=
  if i = j ∨ S i ∧ S j then D i j else ⊤

omit [DecidableEq V] [DecidableRel Γ.Adj] in
/-- The restricted graph is chordal. -/
private theorem isChordal_onSet (hΓ : IsChordal Γ) (S : V → Prop) : IsChordal (onSet Γ S) := by
  intro v p hp hlen hc
  have hS {u : V} (hu : u ∈ p.support) : S u := by
    rcases SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mp hu with rfl | ⟨e, he, hue⟩
    · exact (p.adj_snd hp.not_nil).2.1
    · obtain ⟨x, rfl⟩ := hue
      exact (p.adj_of_mem_edges he).2.1
  have hle : onSet Γ S ≤ Γ := fun _ _ h => h.1
  refine hΓ (p.mapLe hle) (hp.mapLe hle) (by simpa using hlen)
    (SimpleGraph.Walk.isChordless_iff_forall_mem_edges.mpr fun x y hx hy hxy => ?_)
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at hx hy
  rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
  exact hc.mem_edges hx hy ⟨hxy, hS hx, hS hy⟩

omit [DecidableRel Γ.Adj] in
/-- The restricted network is partially path-consistent. -/
private theorem isPartiallyPathConsistent_entriesOn (hD : IsPartiallyPathConsistent Γ D)
    (S : V → Prop) : IsPartiallyPathConsistent (onSet Γ S) (entriesOn D S) where
  self i := by simp [entriesOn, hD.self]
  eq_top i j hij h := by
    by_cases hS : S i ∧ S j
    · simp only [entriesOn, hS, and_self, or_true, ite_true]
      exact hD.eq_top i j hij fun h' => h ⟨h', hS⟩
    · simp [entriesOn, hij, hS]
  nonneg i j h := by simpa [entriesOn, h.2.1, h.2.2] using hD.nonneg i j h.1
  tri i j k h₁ h₂ h₃ := by
    simpa [entriesOn, h₁.2.1, h₁.2.2, h₂.2.2] using hD.tri i j k h₁.1 h₂.1 h₃.1

/-- Entries that do not lie between two visited vertices are unchanged. -/
private theorem propagate_weight_of_notMem {i j : V} : ∀ {L : List V}, ¬(i ∈ L ∧ j ∈ L) →
    (propagate Γ D a b c L).weight i j = D i j
  | [], _ => rfl
  | v :: L, h => by
    simp only [propagate, tag]
    rw [ite_eq_right, propagate_weight_of_notMem fun h' => h (by simp [h'])]
    rintro ⟨-, ⟨hi, rfl⟩ | ⟨rfl, hj⟩⟩ <;> exact h (by simp [*])

open Classical in
/-- Within `S`, the visits of members of `S` do the same on the restricted network. -/
private theorem propagate_onSet {S : V → Prop} : ∀ {L : List V}, (∀ v ∈ L, S v) →
    (∀ i j, S i → S j → (propagate (onSet Γ S) (entriesOn D S) a b c L).weight i j =
      (propagate Γ D a b c L).weight i j) ∧
    (∀ i, S i → (propagate (onSet Γ S) (entriesOn D S) a b c L).toA i =
      (propagate Γ D a b c L).toA i) ∧
    ∀ i, S i → (propagate (onSet Γ S) (entriesOn D S) a b c L).fromB i =
      (propagate Γ D a b c L).fromB i
  | [], _ => ⟨fun i j hi hj => by simp [propagate, entriesOn, hi, hj], fun _ _ => rfl,
      fun _ _ => rfl⟩
  | v :: L, hL => by
    obtain ⟨h₁, h₂, h₃⟩ := propagate_onSet fun x hx => hL x (List.mem_cons_of_mem v hx)
    have hv := hL v List.mem_cons_self
    refine ⟨fun i j hi hj => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;>
      simp only [propagate, tag, onSet_adj, and_true, *]

section Bounds

variable [IsOrderedAddMonoid G]

/-- The stored distances are never too small. -/
private theorem le_propagate (hd : IsDistanceMatrix d) (hle : ∀ i j, d i j ≤ D i j) :
    ∀ {L : List V}, L.Nodup → ∀ u, d u a ≤ (propagate Γ D a b c L).toA u ∧
      d b u ≤ (propagate Γ D a b c L).fromB u
  | [], _, u => by
    constructor
    · by_cases h : u = a <;> simp [propagate, h, hd.self]
    · by_cases h : u = b <;> simp [propagate, h, hd.self]
  | v :: L, hL, u => by
    have hv := (List.nodup_cons.mp hL).1
    have ih := le_propagate hd hle (List.nodup_cons.mp hL).2
    simp only [propagate, tag, propagate_weight_of_notMem (Γ := Γ) (D := D) (i := u) (j := v)
      (L := L) (by simp [hv]), propagate_weight_of_notMem (Γ := Γ) (D := D) (i := v) (j := u)
      (L := L) (by simp [hv])]
    constructor <;> split_ifs
    · exact le_min (ih u).1 ((hd.tri u a v).trans (add_le_add (hle u v) (ih v).1))
    · exact (ih u).1
    · exact le_min (ih u).2 ((hd.tri b u v).trans (add_le_add (ih v).2 (hle v u)))
    · exact (ih u).2

end Bounds

/-- The network restricted to the affected vertices is partially path-consistent, with shortest
distances `e`, and the same entries have to go down in it, to the same values. -/
private structure Restriction (Γ : SimpleGraph V) (D d e : V → V → WithTop G) (a b : V) (c : G) :
    Prop where
  chordal : IsChordal (onSet Γ (Affected Γ D d a b c))
  ppc : IsPartiallyPathConsistent (onSet Γ (Affected Γ D d a b c))
    (entriesOn D (Affected Γ D d a b c))
  dist : IsShortestDistanceMatrix (entriesOn D (Affected Γ D d a b c)) e
  nonneg : 0 ≤ c + e b a
  left : Affected Γ D d a b c a
  right : Affected Γ D d a b c b
  le : ∀ i j, d i j ≤ e i j
  sum_eq : ∀ i j, Improves Γ D d a b c i j → e i a + c + e b j = d i a + c + d b j

namespace Restriction

variable {e : V → V → WithTop G}

omit [DecidableRel Γ.Adj] in
/-- The restricted network has its shortest distances on its edges. -/
private theorem dist_eq [IsOrderedAddMonoid G] (h : Restriction Γ D d e a b c) (i j : V)
    (hij : (onSet Γ (Affected Γ D d a b c)).Adj i j) :
    e i j = entriesOn D (Affected Γ D d a b c) i j :=
  h.ppc.eq_of_adj h.chordal h.dist hij

omit [DecidableRel Γ.Adj] in
/-- The same entries have to go down in the restricted network. -/
private theorem improves_iff [IsOrderedAddMonoid G] (h : Restriction Γ D d e a b c) {i j : V} :
    Improves (onSet Γ (Affected Γ D d a b c)) (entriesOn D (Affected Γ D d a b c)) e a b c i j ↔
      Improves Γ D d a b c i j := by
  constructor
  · rintro ⟨⟨hij, hi, hj⟩, hlt⟩
    refine ⟨hij, ?_⟩
    simp only [entriesOn, hi, hj, and_self, or_true, ite_true] at hlt
    exact (add_le_add (add_le_add_left (h.le i a) _) (h.le b j)).trans_lt hlt
  · intro hij
    have hi : Affected Γ D d a b c i := ⟨j, .inl hij⟩
    have hj : Affected Γ D d a b c j := ⟨i, .inr hij⟩
    refine ⟨⟨hij.1, hi, hj⟩, ?_⟩
    simp only [h.sum_eq i j hij, entriesOn, hi, hj, and_self, or_true, ite_true]
    exact hij.2

end Restriction

omit [DecidableEq V] in
/-- Two suffixes of a list without duplicates that start with the same member are equal. -/
private theorem eq_of_suffix {v : V} {U W L : List V} (hL : L.Nodup) (hU : v :: U <:+ L)
    (hW : v :: W <:+ L) : W = U := by
  obtain ⟨P, rfl⟩ := hU
  obtain ⟨Q, hQ⟩ := hW
  have hv {R X : List V} (h : (R ++ v :: X).Nodup) : v ∉ R := fun hR =>
    List.disjoint_of_nodup_append h hR List.mem_cons_self
  exact ((List.append_cons_inj_of_notMem_prefix (hv (hQ ▸ hL)) (hv hL)).mp hQ).2

omit [DecidableRel Γ.Adj] in
/-- Some shortest paths that improve an entry stay within the affected vertices. -/
private theorem exists_restriction [IsOrderedAddMonoid G] [Finite V] (hΓ : IsChordal Γ)
    (hD : IsPartiallyPathConsistent Γ D)
    (hd : IsShortestDistanceMatrix D d)
    (hc : 0 ≤ c + d b a) (hab : Γ.Adj a b) (hlt : c < D a b) :
    ∃ e, Restriction Γ D d e a b c := by
  have hdD := fun i j => hD.eq_of_adj hΓ hd (i := i) (j := j)
  classical
  have hI : Improves Γ D d a b c a b := ⟨hab, by simpa [hd.self] using hlt⟩
  have hchord := isChordal_onSet hΓ (Affected Γ D d a b c)
  have hppc := isPartiallyPathConsistent_entriesOn hD (Affected Γ D d a b c)
  obtain ⟨e, he, heD⟩ := hppc.exists_isShortestDistanceMatrix hchord
  have hle : ∀ i j, d i j ≤ e i j := hd.le_of_isRealizedByWalks (fun i j => by
    simp only [entriesOn]
    split_ifs
    exacts [hd.le i j, le_top]) he.walk
  obtain ⟨T, hT, hmem⟩ : ∃ T : List V, IsPerfectEliminationOrder Γ (T ++ [b, a]) ∧
      ∀ v, v ∈ T ++ [b, a] := by
    have := Fintype.ofFinite V
    obtain ⟨h₁, ⟨T, hT⟩, h₃⟩ := isSearchOrder_search (G := Γ) [b, a]
      (Finset.univ.toList.filter fun v => v ∉ [b, a]) (isSearchOrder_pair hab.symm) (by simp)
    exact ⟨T, hT ▸ h₁.isPerfectEliminationOrder hΓ, hT ▸ h₃⟩
  have hstep {i j : V} (hij : Γ.Adj i j) (hi : Affected Γ D d a b c i)
      (hj : Affected Γ D d a b c j) : e i j = D i j := by
    rw [heD i j ⟨hij, hi, hj⟩]
    simp [entriesOn, hi, hj]
  have key : ∀ W : List V, W <:+ T ++ [b, a] → ∀ i ∈ W, ∀ j ∈ W, Improves Γ D d a b c i j →
      e i a ≤ d i a ∧ e b j ≤ d b j := by
    intro W
    induction W with
    | nil => simp
    | cons w W ih =>
      intro hs i hi j hj hij
      have ih := ih ((List.suffix_cons _ _).trans hs)
      rcases List.mem_cons.mp hi with rfl | hi' <;> rcases List.mem_cons.mp hj with rfl | hj'
      · exact (hij.1.ne rfl).elim
      · by_cases hia : i = a
        · subst hia
          simp [eq_of_suffix hT.nodup (U := []) ⟨T ++ [b], by simp⟩ hs] at hj'
        · obtain ⟨z, hz, -, hiz, hdz, hzj⟩ := hij.exists_left hD hd hc hT hmem hs hj' hia
          refine ⟨?_, (ih z hz j hj' hzj).2⟩
          calc e i a ≤ e i z + e z a := he.tri i a z
            _ ≤ D i z + d z a :=
              add_le_add (hstep hiz ⟨j, .inl hij⟩ ⟨j, .inl hzj⟩).le (ih z hz j hj' hzj).1
            _ = d i a := hdz.symm
      · by_cases hjb : j = b
        · subst hjb
          obtain rfl : i = a := by
            simpa [eq_of_suffix hT.nodup (List.suffix_append T [j, a]) hs] using hi'
          simp [he.self, hd.self]
        · obtain ⟨z, hz, -, hjz, hdz, hiz⟩ := hij.exists_right hD hd hdD hc hT hmem hs hi' hjb
          refine ⟨(ih i hi' z hz hiz).1, ?_⟩
          calc e b j ≤ e b z + e z j := he.tri b j z
            _ ≤ d b z + D z j :=
              add_le_add (ih i hi' z hz hiz).2 (hstep hjz.symm ⟨i, .inr hiz⟩ ⟨i, .inr hij⟩).le
            _ = d b j := hdz.symm
      · exact ih i hi' j hj' hij
  refine ⟨e, hchord, hppc, he, hc.trans (add_le_add_right (hle b a) _), ⟨b, .inl hI⟩,
    ⟨a, .inr hI⟩, hle, fun i j hij => ?_⟩
  obtain ⟨h₁, h₂⟩ := key _ List.suffix_rfl i (hmem i) j (hmem j) hij
  rw [h₁.antisymm (hle i a), h₂.antisymm (hle b j)]

/-! ### The search -/

section Search

variable {e : V → V → WithTop G} [IsOrderedAddMonoid G]

open Classical in
/-- The full visits so far are those of a maximum cardinality search of the affected part. -/
private structure IsLocalSearch (Γ : SimpleGraph V) (D d : V → V → WithTop G) (a b : V) (c : G)
    (L : List V) : Prop where
  order : IsSearchOrder (onSet Γ (Affected Γ D d a b c)) L
  suffix : [b, a] <:+ L
  affected : ∀ v ∈ L, Affected Γ D d a b c v

omit [DecidableRel Γ.Adj] [IsOrderedAddMonoid G] in
open Classical in
/-- The visits can be continued to all vertices. -/
private theorem IsLocalSearch.exists_order [Finite V] (h : Restriction Γ D d e a b c) {L : List V}
    (hL : IsLocalSearch Γ D d a b c L) : ∃ P T : List V, P ++ L = T ++ [b, a] ∧
      IsPerfectEliminationOrder (onSet Γ (Affected Γ D d a b c)) (T ++ [b, a]) ∧
      ∀ v, v ∈ T ++ [b, a] := by
  have := Fintype.ofFinite V
  obtain ⟨h₁, ⟨P, hP⟩, h₃⟩ := isSearchOrder_search (G := onSet Γ (Affected Γ D d a b c)) L
    (Finset.univ.toList.filter fun v => v ∉ L) hL.order (by simp)
  obtain ⟨Q, hQ⟩ := hL.suffix
  refine ⟨P, P ++ Q, by simp [← hQ], ?_, ?_⟩ <;> rw [List.append_assoc, hQ, hP]
  exacts [h₁.isPerfectEliminationOrder h.chordal, h₃]

/-- If affected vertices are left, one of them has two visited neighbors. -/
private theorem IsLocalSearch.exists_two_le_count [Finite V] (h : Restriction Γ D d e a b c)
    {L : List V} (hL : IsLocalSearch Γ D d a b c L) {u : V} (hu : Affected Γ D d a b c u)
    (huL : u ∉ L) :
    ∃ v, Affected Γ D d a b c v ∧ v ∉ L ∧ 2 ≤ count Γ L v := by
  classical
  obtain ⟨P, T, hP, hT, hmem⟩ := hL.exists_order h
  have huP : u ∈ P := by simpa [← hP, huL] using hmem u
  obtain ⟨P₂, v, P₁, hP', hv, hP₂⟩ := List.exists_eq_append_cons_of_exists_mem
    ⟨u, List.mem_reverse.mpr huP, hu⟩
  obtain rfl : P = P₁.reverse ++ v :: P₂.reverse := by simpa using congrArg List.reverse hP'
  replace hP₂ : ∀ x ∈ P₂.reverse, ¬Affected Γ D d a b c x := by simpa using hP₂
  generalize P₁.reverse = P₁, P₂.reverse = P₂ at *
  have hs : v :: (P₂ ++ L) <:+ T ++ [b, a] := ⟨P₁, by simpa using hP⟩
  have hvL : v ∉ P₂ ++ L := (List.nodup_cons.mp (hT.nodup.sublist hs.sublist)).1
  have haL : a ∈ L := hL.suffix.subset (by simp)
  have hbL : b ∈ L := hL.suffix.subset (by simp)
  have hva : v ≠ a := by rintro rfl; exact hvL (by simp [haL])
  have hvb : v ≠ b := by rintro rfl; exact hvL (by simp [hbL])
  have hin {x : V} (hx : x ∈ P₂ ++ L) (hxS : Affected Γ D d a b c x) : x ∈ L :=
    (List.mem_append.mp hx).resolve_left fun h => hP₂ x h hxS
  have two {y z : V} (hy : y ∈ L) (hz : z ∈ L) (hyz : z ≠ y) (hvy : Γ.Adj v y)
      (hvz : Γ.Adj v z) : 2 ≤ count Γ L v := by
    rw [count, List.countP_eq_length_filter]
    refine le_trans ?_ (List.toFinset_card_le _)
    exact Finset.one_lt_card.mpr ⟨y, by simp [hy, hvy], z, by simp [hz, hvz], hyz.symm⟩
  refine ⟨v, hv, fun h => hvL (by simp [h]), ?_⟩
  have hmv := fun y => Improves.exists_mem h.ppc h.dist h.dist_eq h.nonneg hT hmem
    (L := P₂ ++ L) (v := v) (by simp [haL]) (by simp [hbL]) P₁ ⟨[], by simpa using hP⟩ y
    (by simpa [← hP] using hmem y)
  obtain ⟨y, hy | hy⟩ := hv
  · obtain ⟨y, hyL, hy⟩ := (hmv y).1 (h.improves_iff.mpr hy)
    obtain ⟨z, hz, hzy, hvz, -, hzy'⟩ := hy.exists_left h.ppc h.dist h.nonneg hT hmem hs hyL hva
    exact two (hin hyL hy.1.2.2) (hin hz hvz.2.2) hzy hy.1.1 hvz.1
  · obtain ⟨y, hyL, hy⟩ := (hmv y).2 (h.improves_iff.mpr hy)
    obtain ⟨z, hz, hzy, hvz, -, hzy'⟩ :=
      hy.exists_right h.ppc h.dist h.dist_eq h.nonneg hT hmem hs hyL hvb
    exact two (hin hyL hy.1.2.1) (hin hz hvz.2.2) hzy hy.1.1.symm hvz.1

/-- The entries after the full visits `L`. -/
private theorem IsLocalSearch.weight [Finite V] (h : Restriction Γ D d e a b c) {L : List V}
    (hL : IsLocalSearch Γ D d a b c L) (i j : V) : (propagate Γ D a b c L).weight i j =
      if Γ.Adj i j ∧ i ∈ L ∧ j ∈ L then min (D i j) (e i a + c + e b j) else D i j := by
  classical
  by_cases hij : i ∈ L ∧ j ∈ L
  · obtain ⟨P, T, hP, hT, hmem⟩ := hL.exists_order h
    have hi := hL.affected i hij.1
    have hj := hL.affected j hij.2
    rw [← (propagate_onSet hL.affected).1 i j hi hj,
      propagate_weight h.ppc h.dist h.nonneg hT hmem ⟨P, hP⟩]
    simp [onSet_adj, entriesOn, hi, hj]
  · rw [propagate_weight_of_notMem hij, ite_eq_right fun h => hij h.2]

variable (Γ) in
/-- Visiting `v` after `L` changes an entry. -/
private def Changes (D : V → V → WithTop G) (a b : V) (c : G) (L : List V) (v : V) : Prop :=
  ∃ x ∈ L, (propagate Γ D a b c (v :: L)).weight x v ≠ (propagate Γ D a b c L).weight x v ∨
    (propagate Γ D a b c (v :: L)).weight v x ≠ (propagate Γ D a b c L).weight v x

/-- Only visits of affected vertices change an entry. -/
private theorem Changes.affected (hd : IsShortestDistanceMatrix D d) {L : List V} (hL : L.Nodup)
    {v : V} (hv : v ∉ L) (h : Changes Γ D a b c L v) : Affected Γ D d a b c v := by
  by_contra hvS
  obtain ⟨x, hx, h⟩ := h
  have hge := le_propagate (Γ := Γ) (a := a) (b := b) (c := c) hd.toIsDistanceMatrix hd.le hL
  rcases h with h | h <;> refine h ?_ <;> simp only [propagate, tag] <;> split_ifs with hx' <;>
    try rfl
  · rw [propagate_weight_of_notMem fun h => hv h.2]
    exact min_eq_left ((not_lt.mp fun hlt => hvS ⟨x, .inr ⟨hx'.1, hlt⟩⟩).trans
      (add_le_add (add_le_add_left (hge x).1 _) (hge v).2))
  · rw [propagate_weight_of_notMem fun h => hv h.1]
    exact min_eq_left ((not_lt.mp fun hlt => hvS ⟨x, .inl ⟨hx'.1, hlt⟩⟩).trans
      (add_le_add (add_le_add_left (hge v).1 _) (hge x).2))

/-- Visits of affected vertices change an entry. -/
private theorem IsLocalSearch.changes [Finite V] (h : Restriction Γ D d e a b c) {L : List V}
    {v : V} (hL : IsLocalSearch Γ D d a b c (v :: L)) : Changes Γ D a b c L v := by
  classical
  have hv : v ∉ L := hL.order.1
  obtain ⟨P, T, hP, hT, hmem⟩ := hL.exists_order h
  have hmv := fun y => Improves.exists_mem h.ppc h.dist h.dist_eq h.nonneg hT hmem
    (L := L) (v := v) (hL.suffix.subset (by simp)) (hL.suffix.subset (by simp)) P
    ⟨[], by simpa using hP⟩ y (by simpa [← hP] using hmem y)
  obtain ⟨y, hy | hy⟩ := hL.affected v List.mem_cons_self
  · obtain ⟨y, hyL, hy⟩ := (hmv y).1 (h.improves_iff.mpr hy)
    have hy' := h.improves_iff.mp hy
    refine ⟨y, hyL, .inr ?_⟩
    rw [propagate_weight_of_notMem fun h => hv h.1, hL.weight h,
      ite_eq_left ⟨hy'.1, by simp, by simp [hyL]⟩, h.sum_eq _ _ hy', min_eq_right hy'.2.le]
    exact hy'.2.ne
  · obtain ⟨y, hyL, hy⟩ := (hmv y).2 (h.improves_iff.mpr hy)
    have hy' := h.improves_iff.mp hy
    refine ⟨y, hyL, .inl ?_⟩
    rw [propagate_weight_of_notMem fun h => hv h.2, hL.weight h,
      ite_eq_left ⟨hy'.1, by simp [hyL], by simp⟩, h.sum_eq _ _ hy', min_eq_right hy'.2.le]
    exact hy'.2.ne

omit [IsOrderedAddMonoid G] in
/-- A visit in the algorithm, if it changes an entry. -/
private theorem visit_of_changes {L : List V} {v : V} (h : Changes Γ D a b c L v) :
    visit Γ c v (propagate Γ D a b c L, L) = (propagate Γ D a b c (v :: L), v :: L) :=
  ite_eq_left h

omit [IsOrderedAddMonoid G] in
/-- A visit in the algorithm, if it changes no entry. -/
private theorem visit_of_not_changes {L : List V} {v : V} (h : ¬Changes Γ D a b c L v) :
    visit Γ c v (propagate Γ D a b c L, L) = (propagate Γ D a b c L, L) :=
  ite_eq_right h

/-- The main loop visits all affected vertices, and no others, in full. -/
private theorem localSearch_spec [Finite V] (h : Restriction Γ D d e a b c)
    (hd : IsShortestDistanceMatrix D d) (L rem : List V) (hL : IsLocalSearch Γ D d a b c L)
    (hrem : ∀ v ∈ rem, v ∉ L) (hrem' : ∀ v, Affected Γ D d a b c v → v ∉ L → v ∈ rem) :
    ∃ L', localSearch Γ c (propagate Γ D a b c L, L) rem = (propagate Γ D a b c L', L') ∧
      IsLocalSearch Γ D d a b c L' ∧ ∀ v, Affected Γ D d a b c v → v ∈ L' := by
  classical
  have done (hlt : ∀ v ∈ rem, count Γ L v < 2) : ∀ v, Affected Γ D d a b c v → v ∈ L := by
    intro v hv
    by_contra hvL
    obtain ⟨u, hu, huL, h2⟩ := hL.exists_two_le_count h hv hvL
    exact h2.not_gt (hlt u (hrem' u hu huL))
  rw [localSearch]
  split
  next hmax =>
    rw [List.argmax_eq_none] at hmax
    exact ⟨L, rfl, hL, done (by simp [hmax])⟩
  next v hmax =>
    have hv := List.argmax_mem hmax
    have hle (u : V) (hu : u ∈ rem) : count Γ L u ≤ count Γ L v := List.le_of_mem_argmax hu hmax
    split_ifs with h2
    · exact ⟨L, rfl, hL, done fun u hu => (hle u hu).trans_lt h2⟩
    have hvL : Affected Γ D d a b c v → IsLocalSearch Γ D d a b c (v :: L) := by
      intro hvS
      refine ⟨⟨hrem v hv, fun u hu => ?_, hL.order⟩, hL.suffix.trans (List.suffix_cons _ _),
        fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hvS) (hL.affected x)⟩
      by_cases huS : Affected Γ D d a b c u
      · have heq {w : V} (hw : Affected Γ D d a b c w) :
            count (onSet Γ (Affected Γ D d a b c)) L w = count Γ L w :=
          List.countP_congr fun x hx => by simp [onSet_adj, hw, hL.affected x hx]
        rw [heq huS, heq hvS]
        exact hle u (hrem' u huS hu)
      · rw [show count (onSet Γ (Affected Γ D d a b c)) L u = 0 from
          List.countP_eq_zero.mpr fun x _ => by simp [onSet_adj, huS]]
        exact Nat.zero_le _
    by_cases hvS : Affected Γ D d a b c v
    · rw [visit_of_changes ((hvL hvS).changes h)]
      exact localSearch_spec h hd (v :: L) _ (hvL hvS)
        (fun u hu => by
          obtain ⟨hu, huv⟩ := List.mem_filter.mp hu
          exact List.mem_cons.not.mpr (not_or.mpr ⟨by simpa using huv, hrem u hu⟩))
        (fun u huS hu => by
          obtain ⟨huv, hu⟩ := not_or.mp (List.mem_cons.not.mp hu)
          exact List.mem_filter.mpr ⟨hrem' u huS hu, by simpa using huv⟩)
    · rw [visit_of_not_changes fun h => hvS (h.affected hd hL.order.nodup (hrem v hv))]
      exact localSearch_spec h hd L _ hL (fun u hu => hrem u (List.mem_of_mem_filter hu))
        (fun u huS hu => List.mem_filter.mpr
          ⟨hrem' u huS hu, by
          simpa using fun h : u = v => hvS (h ▸ huS)⟩)
termination_by rem.length
decreasing_by
  all_goals exact List.length_filter_lt_length_iff_exists.mpr ⟨_, hv, by simp⟩

/-- The result of the run, for the distances `d` of `D`. -/
private theorem localRun_spec [Finite V] {vs : List V} (hΓ : IsChordal Γ)
    (hD : IsPartiallyPathConsistent Γ D) (hd : IsShortestDistanceMatrix D d) (hc : 0 ≤ c + d b a)
    (hab : Γ.Adj a b) (hvs : ∀ v, v ∈ vs) (i j : V) :
    (localRun Γ vs D a b c).1.weight i j =
      if Γ.Adj i j then min (D i j) (d i a + c + d b j) else D i j := by
  have hdD := fun i j => hD.eq_of_adj hΓ hd (i := i) (j := j)
  classical
  rcases le_or_gt (D a b) c with hcD | hlt
  · rw [localRun_of_le vs hcD, show (propagate Γ D a b c [a]).weight i j = D i j by
      simp [propagate, tag]]
    split_ifs with hij
    · rw [← hdD i j hij, min_eq_left (hd.le_add_add ((hdD a b hab).trans_le hcD) i j)]
    · rfl
  · obtain ⟨e, he⟩ := exists_restriction hΓ hD hd hc hab hlt
    have hgood : IsLocalSearch Γ D d a b c [b, a] :=
      ⟨isSearchOrder_pair ⟨hab.symm, he.right, he.left⟩, List.suffix_rfl,
        by simp [he.left, he.right]⟩
    obtain ⟨L, hrun, hL, hSL⟩ := localSearch_spec he hd [b, a]
      (vs.filter fun v => v ≠ a ∧ v ≠ b) hgood (by simp +contextual) (by simp +contextual [hvs])
    rw [← visit_of_changes (hgood.changes he)] at hrun
    rw [localRun, hrun, hL.weight he]
    by_cases hij : Γ.Adj i j
    · by_cases himp : Improves Γ D d a b c i j
      · rw [ite_eq_left ⟨hij, hSL i ⟨j, .inl himp⟩, hSL j ⟨i, .inr himp⟩⟩, he.sum_eq i j himp,
          ite_eq_left hij]
      · have hge := not_lt.mp fun h => himp ⟨hij, h⟩
        rw [ite_eq_left hij, min_eq_left hge, min_eq_left (hge.trans
          (add_le_add (add_le_add_left (he.le i a) _) (he.le b j))), ite_self]
    · simp [hij]

end Search

/-- The local algorithm is correct if the list has all vertices. -/
private theorem tightenLocal_eq_tighten_of_forall_mem [IsOrderedAddMonoid G] {vs : List V}
    (hΓ : IsChordal Γ) (hD : IsPartiallyPathConsistent Γ D) (hab : Γ.Adj a b)
    (hvs : ∀ v, v ∈ vs) : tightenLocal Γ vs D a b c = tighten Γ vs D a b c := by
  have := Finite.of_finite_univ (vs.finite_toSet.subset fun v _ => hvs v)
  obtain ⟨d, hd, hdD⟩ := hD.exists_isShortestDistanceMatrix hΓ
  by_cases hc : c + D b a < 0
  · simp [tightenLocal, tighten, hc]
  by_cases hle : D a b < c
  · simp [tightenLocal, tighten, hc, hle]
  rw [tighten_eq_some hΓ hD hd (not_lt.mp hc) hab hvs, tightenLocal, ite_eq_right hc,
    ite_eq_right hle]
  congr 1
  funext i j
  exact localRun_spec hΓ hD hd (by simpa [hdD b a hab.symm] using hc) hab hvs i j

/-! ### Lists that do not have all vertices

Both algorithms visit only `a`, `b` and members of the list, so they do the same on the subgraph of
these vertices, and leave all other entries unchanged. -/

section Comap

variable {W : Type*} [DecidableEq W] (f : W ↪ V)

/-- Visits of vertices in the range of `f` do the same on the network that `f` pulls back. -/
private theorem propagate_comap (a b : W) : ∀ L : List W,
    (∀ i j, (propagate Γ D (f a) (f b) c (L.map f)).weight (f i) (f j) =
      (propagate (Γ.comap f) (fun i j => D (f i) (f j)) a b c L).weight i j) ∧
    (∀ i, (propagate Γ D (f a) (f b) c (L.map f)).toA (f i) =
      (propagate (Γ.comap f) (fun i j => D (f i) (f j)) a b c L).toA i) ∧
    ∀ i, (propagate Γ D (f a) (f b) c (L.map f)).fromB (f i) =
      (propagate (Γ.comap f) (fun i j => D (f i) (f j)) a b c L).fromB i
  | [] => by simp [propagate]
  | v :: L => by
    obtain ⟨h₁, h₂, h₃⟩ := propagate_comap a b L
    refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_⟩ <;>
      simp [propagate, tag, h₁, h₂, h₃, List.mem_map_of_injective f.injective, -List.mem_map]

/-- The matrix `D` with the entries of `w` between vertices in the range of `f`. -/
private noncomputable def glue (D : V → V → WithTop G) (w : W → W → WithTop G) (i j : V) :
    WithTop G :=
  Function.extend (Prod.map f f) (fun p => w p.1 p.2) (fun p => D p.1 p.2) (i, j)

/-- The entries after visits of vertices in the range of `f`. -/
private theorem weight_map (a b : W) (L : List W) :
    (propagate Γ D (f a) (f b) c (L.map f)).weight =
      glue f D (propagate (Γ.comap f) (fun i j => D (f i) (f j)) a b c L).weight := by
  funext i j
  by_cases h : ∃ p, Prod.map f f p = (i, j)
  · obtain ⟨p, hp⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    refine ((propagate_comap f a b L).1 _ _).trans (Eq.symm ?_)
    exact (f.injective.prodMap f.injective).extend_apply _ _ p
  · rw [glue, Function.extend_apply' _ _ _ h]
    refine propagate_weight_of_notMem fun hij => h ?_
    obtain ⟨⟨x, -, hx⟩, y, -, hy⟩ := hij.imp List.mem_map.mp List.mem_map.mp
    exact ⟨(x, y), Prod.ext hx hy⟩

omit [DecidableEq V] [DecidableEq W] in
/-- The visited neighbors in the pulled back graph. -/
private theorem count_map (L : List W) (v : W) :
    count Γ (L.map f) (f v) = count (Γ.comap f) L v := by
  simp [count, List.countP_map, Function.comp_def]

omit [DecidableEq V] [DecidableEq W] in
/-- The next vertex in the pulled back graph. -/
private theorem argmax_map (L : List W) : ∀ rem : List W,
    (rem.map f).argmax (count Γ (L.map f)) = (rem.argmax (count (Γ.comap f) L)).map f
  | [] => rfl
  | v :: rem => by
    rw [List.map_cons, List.argmax_cons, argmax_map L rem, List.argmax_cons]
    cases rem.argmax (count (Γ.comap f) L) with
    | none => rfl
    | some u => simp only [Option.map_some, count_map]; split_ifs <;> rfl

/-- The search of `tighten` does the same on the pulled back graph. -/
private theorem search_map (L rem : List W) :
    search Γ (L.map f) (rem.map f) = (search (Γ.comap f) L rem).map f := by
  rw [search, search, argmax_map]
  cases h : rem.argmax (count (Γ.comap f) L) with
  | none => rfl
  | some v =>
    simpa [List.filter_map, Function.comp_def] using
      search_map (v :: L) (rem.filter fun u => u ≠ v)
termination_by rem.length
decreasing_by
  exact List.length_filter_lt_length_iff_exists.mpr ⟨_, List.argmax_mem h, by simp⟩

/-- The same visits change an entry in the pulled back network. -/
private theorem changes_map_iff {a b v : W} {L : List W} :
    Changes Γ D (f a) (f b) c (L.map f) (f v) ↔
      Changes (Γ.comap f) (fun i j => D (f i) (f j)) a b c L v := by
  have h := (propagate_comap (Γ := Γ) (D := D) (c := c) f a b (v :: L)).1
  rw [List.map_cons] at h
  simp only [Changes, List.mem_map, exists_exists_and_eq_and, h, (propagate_comap f a b L).1]

/-- A visit does the same on the pulled back network. -/
private theorem visit_map (a b v : W) (L : List W) :
    ∃ L', visit (Γ.comap f) c v (propagate (Γ.comap f) (fun i j => D (f i) (f j)) a b c L, L) =
        (propagate (Γ.comap f) (fun i j => D (f i) (f j)) a b c L', L') ∧
      visit Γ c (f v) (propagate Γ D (f a) (f b) c (L.map f), L.map f) =
        (propagate Γ D (f a) (f b) c (L'.map f), L'.map f) := by
  by_cases hv : Changes (Γ.comap f) (fun i j => D (f i) (f j)) a b c L v
  · exact ⟨v :: L, visit_of_changes hv, visit_of_changes ((changes_map_iff f).mpr hv)⟩
  · exact ⟨L, visit_of_not_changes hv, visit_of_not_changes ((changes_map_iff f).not.mpr hv)⟩

/-- The local search does the same on the pulled back network. -/
private theorem localSearch_map (a b : W) (L rem : List W) :
    ∃ L', localSearch (Γ.comap f) c (propagate (Γ.comap f) (fun i j => D (f i) (f j)) a b c L, L)
        rem = (propagate (Γ.comap f) (fun i j => D (f i) (f j)) a b c L', L') ∧
      localSearch Γ c (propagate Γ D (f a) (f b) c (L.map f), L.map f) (rem.map f) =
        (propagate Γ D (f a) (f b) c (L'.map f), L'.map f) := by
  rw [localSearch, localSearch, argmax_map]
  cases h : rem.argmax (count (Γ.comap f) L) with
  | none => exact ⟨L, rfl, rfl⟩
  | some v =>
    have hrem : (rem.map f).filter (fun u => u ≠ f v) = (rem.filter fun u => u ≠ v).map f := by
      simp [List.filter_map, Function.comp_def]
    simp only [Option.map_some, count_map, hrem]
    split_ifs
    · exact ⟨L, rfl, rfl⟩
    obtain ⟨L₁, h₁, h₂⟩ := visit_map (Γ := Γ) (D := D) (c := c) f a b v L
    rw [h₁, h₂]
    exact localSearch_map a b L₁ _
termination_by rem.length
decreasing_by
  exact List.length_filter_lt_length_iff_exists.mpr ⟨_, List.argmax_mem h, by simp⟩

/-- The candidates of the pulled back search. -/
private theorem filter_ne_map (a b : W) (vs : List W) :
    (vs.map f).filter (fun v => v ≠ f a ∧ v ≠ f b) =
      (vs.filter fun v => v ≠ a ∧ v ≠ b).map f := by
  simp [List.filter_map, Function.comp_def]

/-- `tightenLocal` does the same on the pulled back network. -/
private theorem tightenLocal_map (a b : W) (vs : List W) :
    tightenLocal Γ (vs.map f) D (f a) (f b) c =
      (tightenLocal (Γ.comap f) vs (fun i j => D (f i) (f j)) a b c).map (glue f D) := by
  have hrun : (localRun Γ (vs.map f) D (f a) (f b) c).1.weight =
      glue f D (localRun (Γ.comap f) vs (fun i j => D (f i) (f j)) a b c).1.weight := by
    rw [localRun, localRun, filter_ne_map]
    obtain ⟨L, h₁, h₂⟩ := visit_map (Γ := Γ) (D := D) (c := c) f a b b [a]
    obtain ⟨L', h, h'⟩ := localSearch_map (Γ := Γ) (D := D) (c := c) f a b L
      (vs.filter fun v => v ≠ a ∧ v ≠ b)
    rw [h₁, h]
    exact (congrArg (fun p => (localSearch Γ c p _).1.weight) h₂).trans
      ((congrArg (·.1.weight) h').trans (weight_map f a b L'))
  rw [tightenLocal, tightenLocal, hrun]
  split_ifs
  exacts [rfl, congrArg some (weight_map (Γ := Γ) (c := c) f a b []), rfl]

/-- `tighten` does the same on the pulled back network. -/
private theorem tighten_map (a b : W) (vs : List W) :
    tighten Γ (vs.map f) D (f a) (f b) c =
      (tighten (Γ.comap f) vs (fun i j => D (f i) (f j)) a b c).map (glue f D) := by
  rw [tighten, tighten, filter_ne_map, show [f b, f a] = [b, a].map f from rfl, search_map,
    weight_map]
  split_ifs
  exacts [rfl, congrArg some (weight_map (Γ := Γ) (c := c) f a b []), rfl]

end Comap

variable [IsOrderedAddMonoid G]

/-- **The local algorithm is correct**: it has the result of the basic algorithm. This holds for
every list `vs`. If `vs` does not have all vertices, the result need not be partially
path-consistent. -/
theorem tightenLocal_eq_tighten {vs : List V} (hΓ : IsChordal Γ)
    (hD : IsPartiallyPathConsistent Γ D) (hab : Γ.Adj a b) :
    tightenLocal Γ vs D a b c = tighten Γ vs D a b c := by
  -- Both algorithms run in the subgraph of `a`, `b` and the vertices of the list.
  let f : {v // v ∈ a :: b :: vs} ↪ V := .subtype _
  let a' : {v // v ∈ a :: b :: vs} := ⟨a, by simp⟩
  let b' : {v // v ∈ a :: b :: vs} := ⟨b, by simp⟩
  have hvs : (a :: b :: vs).attach.map f = a :: b :: vs := List.attach_map_subtype_val _
  have hD' : IsPartiallyPathConsistent (Γ.comap f) fun i j => D (f i) (f j) :=
    ⟨fun i => hD.self _, fun i j hij => hD.eq_top _ _ (f.injective.ne hij),
      fun i j => hD.nonneg _ _, fun i j k => hD.tri _ _ _⟩
  have h := congrArg (Option.map (glue f D)) (tightenLocal_eq_tighten_of_forall_mem (c := c)
    (hΓ.of_embedding (SimpleGraph.Embedding.comap f Γ)) hD' (a := a') (b := b') hab
    (List.mem_attach _))
  rw [← tightenLocal_map, ← tighten_map, hvs] at h
  have hfilter : (a :: b :: vs).filter (fun v => v ≠ a ∧ v ≠ b) =
      vs.filter fun v => v ≠ a ∧ v ≠ b := by simp
  change tightenLocal Γ (a :: b :: vs) D a b c = tighten Γ (a :: b :: vs) D a b c at h
  rwa [tightenLocal, localRun, tighten, hfilter] at h

/-! ### Examples -/

/-- The path `0 - 1 - 2 - 3`, with both bounds `5` on each edge. -/
private def path (i j : Fin 4) : WithTop ℤ :=
  if i = j then 0 else if (SimpleGraph.pathGraph 4).Adj i j then 5 else ⊤

/-- Tightening the bound from `0` to `1` changes no other entry, so only `0` and `1` are visited in
full. -/
private example :
    (localRun (SimpleGraph.pathGraph 4) [0, 1, 2, 3] path 0 1 (3 : ℤ)).2 = [1, 0] := by
  decide +kernel

/-- If the bound stays the same, only `0` is visited in full. -/
private example : (localRun (SimpleGraph.pathGraph 4) [0, 1, 2, 3] path 0 1 (5 : ℤ)).2 = [0] := by
  decide +kernel

/-- Two triangles `0, 1, 2` and `0, 1, 3` with a common edge. The bound from `1` to `2` is `0`, and
the others are `5`. -/
private def twoTriangles (i j : Fin 4) : WithTop ℤ :=
  if i = j ∨ i = 1 ∧ j = 2 then 0 else if i.val + j.val = 5 then ⊤ else 5

/-- Tightening the bound from `0` to `1` to `4` also lowers the bound from `0` to `2`. The vertex
`2` is visited in full, and the visit of `3` is dropped. -/
private example : (localRun (SimpleGraph.fromRel fun i j : Fin 4 => i.val + j.val ≠ 5) [0, 1, 2, 3]
    twoTriangles 0 1 (4 : ℤ)).2 = [2, 1, 0] := by
  decide +kernel

end IncrementalPathConsistency

end Cslib.Algorithms.TemporalNetworks
