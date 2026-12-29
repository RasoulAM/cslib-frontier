/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.DisjointSet.UnionFind

/-!
# Rollback union-find with stack marks and read-only find

This module implements a rollback-capable disjoint-set forest over `Fin n` built directly on
`Batteries.UnionFind` (union by rank, without path compression) and `DisjointSet.Partition`.

Path compression rewrites non-root parent pointers during `find`, so recording only the root link
performed by each `union` is insufficient to undo past a compressing query. Here `findRoot` and
`same` are strictly read-only traversals that never mutate `uf.arr`, while each
effective `union` links two distinct roots via `Batteries.UnionFind.link` and pushes a single
`UndoEntry` onto an explicit stack `history`. The inductive `ValidTrail` invariant tracks exact
reachability from `UnionFind.ofSize n`, yielding:

* `UnionFind.ValidRank` and the worst-case `O(log n)` parent-inspection bound
  `(findRoot s x).steps ≤ Nat.log 2 n + 1`;
* exact array inversion (`undoArr_link`) and single-step undo (`undoOne_union_of_merged`);
* exact `State` restoration (`rollbackTo_applyEdges`) of all parents, ranks, component counts, and
  undo history after any batch of effective unions, redundant unions, and self-loops, executing at
  most `es.length` undo steps;
* abstract partition coupling (`Rep`) to `Cslib.DataStructure.DisjointSet.Partition`.

## Cost model and limitations

The structural counters `FindResult.steps`, `SameResult.steps`, `UnionResult.steps`,
`ApplyEdgesResult.parentInspections`, and `RollbackResult.undos` count abstract forest operations
in pure Lean (`1` inspection at the root plus `1` per parent hop across root lookups, matching
`UnionFind.findSteps`, and `1` undo per popped `UndoEntry`; `UnionResult.steps` excludes
rank-based linking and undo-entry construction). They do not measure Word-RAM or multi-tape Turing
machine instruction counts, and they exclude array-copying overhead if a `State` value is shared
non-linearly.

## Main definitions

* `UndoEntry`, `mkUndoEntry`, `undoArr`: single-link undo log entries and array-level inversion.
* `toPartition`, `ValidTrail`: abstract partition projection and inductive reachability invariant.
* `State`, `init`, `State.mark`, `State.parent`, `State.rank`: rollback union-find state, stack
  marks, and read-only node accessors.
* `FindResult`, `findRoot`, `SameResult`, `same`: strictly read-only root lookup and
  connectivity query without path compression.
* `UnionResult`, `union`, `undoOne`, `undoMany`, `RollbackResult`, `rollbackTo`,
  `ApplyEdgesResult`, `applyEdges`: union by rank, stack-based rollback, and batch edge
  application.
* `Rep`: representation relation coupling `DisjointSet.Partition n` with `State n`.

## Main results

* `undoArr_link`: `undoArr` is an exact left inverse of `Batteries.UnionFind.link` on distinct
  roots.
* `ValidTrail.validRank`, `ValidTrail.numComp_eq`, `ValidTrail.numComp_add_length`,
  `ValidTrail.undo_exists`, `ValidTrail.unique`: rank validity, component-count conservation,
  rollback existence, and trail-history uniqueness.
* `findRoot_root_eq_rootD`, `findRoot_steps_eq_findSteps`, `findRoot_steps_le_log_add_one`,
  `same_steps_le`, `union_steps_le`: read-only root correctness and logarithmic parent-inspection
  bounds.
* `rep_init`, `same_answer_eq`, `union_merged_eq`, `union_rep`, `applyEdges_rep`: exact coupling
  to `DisjointSet.Partition`.
* `undoOne_union_of_merged`, `rollbackTo_union_of_le`, `rollbackTo_applyEdges`,
  `rollbackTo_applyEdges_undos_le`, `applyEdges_parentInspections_le`: exact rollback restoration
  and operation-count bounds across arbitrary effective, redundant, and self-loop edge batches.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 21][CLRS2009]
* [R. E. Tarjan, *Efficiency of a Good But Not Linear Set Union Algorithm*][Tarjan1975]
* [E. D. Demaine, J. Iacono and S. Langerman, *Retroactive Data Structures*][DIL2007]
* `Batteries.Data.UnionFind` by Mario Carneiro (Apache-2.0, pinned Batteries dependency).
-/

public section

namespace Cslib.DataStructure.DisjointSet.RollbackUnionFind

open Cslib.DataStructure.DisjointSet

private theorem ufNode_eq_of_eq {a b : Batteries.UFNode}
    (hp : a.parent = b.parent) (hr : a.rank = b.rank) : a = b := by
  cases a
  cases b
  cases hp
  cases hr
  rfl

/-! ### Undo log entries and array-level link inversion -/

/-- A single union-by-rank mutation log entry recording the child root attached to `winner` and
whether `winner`'s rank was incremented. -/
@[ext]
structure UndoEntry (n : ℕ) where
  /-- Former root whose parent pointer was redirected from itself to `winner`. -/
  child : Fin n
  /-- Surviving root whose rank may have been incremented by `1`. -/
  winner : Fin n
  /-- Whether `winner`'s rank was incremented during the link. -/
  rankBumped : Bool
  deriving Repr

instance instDecidableEqUndoEntry (n : ℕ) : DecidableEq (UndoEntry n) := fun a b =>
  if h : a.child = b.child ∧ a.winner = b.winner ∧ a.rankBumped = b.rankBumped then
    isTrue (UndoEntry.ext h.1 h.2.1 h.2.2)
  else
    isFalse fun heq => h (by cases heq; exact ⟨rfl, rfl, rfl⟩)

/-- Build the `UndoEntry` matching the mutation performed by `Batteries.UnionFind.link` on distinct
roots `rx` and `ry`. -/
@[expose] def mkUndoEntry {n : ℕ} (uf : Batteries.UnionFind) (hsz : uf.size = n)
    (rx ry : Fin n) : UndoEntry n :=
  let nx := uf.arr[rx.val]'(hsz.symm ▸ rx.isLt)
  let ny := uf.arr[ry.val]'(hsz.symm ▸ ry.isLt)
  if ny.rank < nx.rank then
    { child := ry, winner := rx, rankBumped := false }
  else
    { child := rx, winner := ry, rankBumped := nx.rank == ny.rank }

/-- Invert a single `Batteries.UnionFind.link` step on a node array by resetting `e.child`'s parent
to `e.child` and decrementing `e.winner`'s rank when `e.rankBumped` is `true`. -/
@[expose] def undoArr {n : ℕ} (arr : Array Batteries.UFNode) (hsz : arr.size = n)
    (e : UndoEntry n) : Array Batteries.UFNode :=
  let hc : e.child.val < arr.size := hsz.symm ▸ e.child.isLt
  let nc := arr[e.child.val]'hc
  let arr₁ := arr.set e.child.val { nc with parent := e.child.val } hc
  if e.rankBumped then
    let hw : e.winner.val < arr₁.size := by
      rw [Array.size_set, hsz]
      exact e.winner.isLt
    let nw := arr₁[e.winner.val]'hw
    arr₁.set e.winner.val { nw with rank := nw.rank - 1 } hw
  else
    arr₁

/-- `undoArr` preserves the node array size. -/
@[simp, scoped grind =]
theorem size_undoArr {n : ℕ} (arr : Array Batteries.UFNode) (hsz : arr.size = n)
    (e : UndoEntry n) : (undoArr arr hsz e).size = n := by
  unfold undoArr
  dsimp only
  split_ifs <;> simp [hsz]

private def applyEntry {n : ℕ} (arr : Array Batteries.UFNode) (hsz : arr.size = n)
    (e : UndoEntry n) : Array Batteries.UFNode :=
  let hc : e.child.val < arr.size := hsz.symm ▸ e.child.isLt
  let nc := arr[e.child.val]'hc
  let arr₁ := arr.set e.child.val { nc with parent := e.winner.val } hc
  if e.rankBumped then
    let hw : e.winner.val < arr₁.size := by
      rw [Array.size_set, hsz]
      exact e.winner.isLt
    let nw := arr₁[e.winner.val]'hw
    arr₁.set e.winner.val { nw with rank := nw.rank + 1 } hw
  else
    arr₁

private theorem size_applyEntry {n : ℕ} (arr : Array Batteries.UFNode) (hsz : arr.size = n)
    (e : UndoEntry n) : (applyEntry arr hsz e).size = n := by
  unfold applyEntry
  dsimp only
  split_ifs <;> simp [hsz]

private theorem arr_link_eq_applyEntry {n : ℕ} (uf : Batteries.UnionFind) (hsz : uf.size = n)
    {rx ry : Fin n} (hne : rx ≠ ry) (hry : uf.parent ry.val = ry.val) :
    (uf.link ⟨rx.val, hsz.symm ▸ rx.isLt⟩ ⟨ry.val, hsz.symm ▸ ry.isLt⟩ hry).arr =
      applyEntry uf.arr hsz (mkUndoEntry uf hsz rx ry) := by
  have hval : rx.val ≠ ry.val := Fin.val_ne_of_ne hne
  by_cases hlt :
      (uf.arr[ry.val]'(hsz.symm ▸ ry.isLt)).rank < (uf.arr[rx.val]'(hsz.symm ▸ rx.isLt)).rank
  · simp [Batteries.UnionFind.arr_link, Batteries.UnionFind.linkAux, mkUndoEntry, applyEntry,
      hval, hlt]
  · by_cases heq :
        (uf.arr[rx.val]'(hsz.symm ▸ rx.isLt)).rank = (uf.arr[ry.val]'(hsz.symm ▸ ry.isLt)).rank
    · simp [Batteries.UnionFind.arr_link, Batteries.UnionFind.linkAux, mkUndoEntry, applyEntry,
        hval, heq, Array.getElem_set]
    · simp [Batteries.UnionFind.arr_link, Batteries.UnionFind.linkAux, mkUndoEntry, applyEntry,
        hval, hlt, heq]

private theorem undoArr_applyEntry {n : ℕ} (arr : Array Batteries.UFNode) (hsz : arr.size = n)
    {e : UndoEntry n} (hne : e.child.val ≠ e.winner.val)
    (hc : (arr[e.child.val]'(hsz.symm ▸ e.child.isLt)).parent = e.child.val) :
    undoArr (applyEntry arr hsz e) (size_applyEntry arr hsz e) e = arr := by
  apply Array.ext
  · rw [size_undoArr, hsz]
  · intro i h₁ h₂
    rcases e with ⟨c, w, bumped⟩
    dsimp only at hne hc ⊢
    cases bumped
    · simp only [undoArr, applyEntry, Bool.false_eq_true, ↓reduceIte, Array.getElem_set]
      by_cases hci : c.val = i
      · subst hci
        simp only [↓reduceIte]
        exact ufNode_eq_of_eq hc.symm rfl
      · simp only [hci, ↓reduceIte]
    · simp only [undoArr, applyEntry, ↓reduceIte, Array.getElem_set, hne, Ne.symm hne]
      by_cases hwi : w.val = i
      · subst hwi
        simp only [↓reduceIte]
        exact ufNode_eq_of_eq rfl (Nat.add_sub_cancel _ 1)
      · by_cases hci : c.val = i
        · subst hci
          simp only [hwi, ↓reduceIte]
          exact ufNode_eq_of_eq hc.symm rfl
        · simp only [hwi, hci, ↓reduceIte]

/-- `undoArr` is an exact left inverse of `Batteries.UnionFind.link` on distinct roots `rx ≠ ry`.
-/
theorem undoArr_link {n : ℕ} (uf : Batteries.UnionFind) (hsz : uf.size = n)
    {rx ry : Fin n} (hne : rx ≠ ry)
    (hrx : uf.parent rx.val = rx.val) (hry : uf.parent ry.val = ry.val) :
    undoArr (uf.link ⟨rx.val, hsz.symm ▸ rx.isLt⟩ ⟨ry.val, hsz.symm ▸ ry.isLt⟩ hry).arr
      ((Batteries.UnionFind.arr_link ▸ Batteries.UnionFind.linkAux_size).trans hsz)
      (mkUndoEntry uf hsz rx ry) = uf.arr := by
  have hval : rx.val ≠ ry.val := Fin.val_ne_of_ne hne
  have hpx : (uf.arr[rx.val]'(hsz.symm ▸ rx.isLt)).parent = rx.val := by
    rwa [← Batteries.UnionFind.parentD_eq (hsz.symm ▸ rx.isLt)]
  have hpy : (uf.arr[ry.val]'(hsz.symm ▸ ry.isLt)).parent = ry.val := by
    rwa [← Batteries.UnionFind.parentD_eq (hsz.symm ▸ ry.isLt)]
  have hne' : (mkUndoEntry uf hsz rx ry).child.val ≠ (mkUndoEntry uf hsz rx ry).winner.val := by
    unfold mkUndoEntry
    dsimp only
    split_ifs
    · exact hval.symm
    · exact hval
  have hc : (uf.arr[(mkUndoEntry uf hsz rx ry).child.val]'(hsz.symm ▸
      (mkUndoEntry uf hsz rx ry).child.isLt)).parent =
      (mkUndoEntry uf hsz rx ry).child.val := by
    unfold mkUndoEntry
    dsimp only
    split_ifs
    · exact hpy
    · exact hpx
  simpa only [arr_link_eq_applyEntry uf hsz hne hry] using
    undoArr_applyEntry uf.arr hsz hne' hc

/-! ### Abstract partition projection and inductive trail invariant -/

/-- The abstract `Partition n` induced by the canonical roots of a `Batteries.UnionFind` forest.
-/
@[expose] def toPartition {n : ℕ} (uf : Batteries.UnionFind) : Partition n where
  rel x y := uf.rootD x.val == uf.rootD y.val
  refl x := by simp
  symm h := by
    rw [beq_iff_eq] at h ⊢
    exact h.symm
  trans h₁ h₂ := by
    rw [beq_iff_eq] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- Boolean equivalence in `toPartition uf` compares canonical roots. -/
@[simp, scoped grind =]
theorem rel_toPartition {n : ℕ} (uf : Batteries.UnionFind) (x y : Fin n) :
    (toPartition uf).rel x y = (uf.rootD x.val == uf.rootD y.val) := rfl

/-- Membership in `toPartition uf` agrees with `Batteries.UnionFind.Equiv`. -/
theorem rel_toPartition_eq_true {n : ℕ} (uf : Batteries.UnionFind) (x y : Fin n) :
    (toPartition uf).rel x y = true ↔ uf.Equiv x.val y.val :=
  beq_iff_eq

/-- `toPartition` of the singleton forest `UnionFind.ofSize n` is `Partition.discrete n`. -/
@[simp, scoped grind =]
theorem toPartition_ofSize (n : ℕ) :
    toPartition (n := n) (UnionFind.ofSize n) = Partition.discrete n := by
  ext x y
  simp [Fin.ext_iff]

/-- Linking two roots in `uf` merges their classes in `toPartition uf`. -/
theorem toPartition_link {n : ℕ} {uf : Batteries.UnionFind} (hsz : uf.size = n)
    {rx ry : Fin n} (hrx : uf.parent rx.val = rx.val) (hry : uf.parent ry.val = ry.val) :
    toPartition (uf.link ⟨rx.val, hsz.symm ▸ rx.isLt⟩ ⟨ry.val, hsz.symm ▸ ry.isLt⟩ hry) =
      (toPartition uf).merge rx ry := by
  ext a b
  refine Bool.eq_iff_iff.mpr ?_
  rw [rel_toPartition_eq_true, Batteries.UnionFind.equiv_link hrx hry, Partition.rel_merge_eq_true]
  simp only [rel_toPartition_eq_true]

/-- Inductive reachability and trail invariant for a rollback union-find state: `uf` is reached
from `UnionFind.ofSize n` by a finite sequence of effective union-by-rank links whose exact undo
entries are recorded in `hist` (most recent first), leaving `numComp` components. -/
inductive ValidTrail (n : ℕ) : Batteries.UnionFind → ℕ → List (UndoEntry n) → Prop where
  /-- Initial state of `n` singleton components with an empty undo trail. -/
  | init : ValidTrail n (UnionFind.ofSize n) n []
  /-- Linking two distinct roots decrements the component count by `1` and records the matching
  `UndoEntry`. -/
  | link {uf : Batteries.UnionFind} {numComp : ℕ} {hist : List (UndoEntry n)}
      (h : ValidTrail n uf (numComp + 1) hist) (hsz : uf.size = n)
      {rx ry : Fin n} (hne : rx ≠ ry)
      (hrx : uf.parent rx.val = rx.val) (hry : uf.parent ry.val = ry.val) :
      ValidTrail n (uf.link ⟨rx.val, hsz.symm ▸ rx.isLt⟩ ⟨ry.val, hsz.symm ▸ ry.isLt⟩ hry)
        numComp (mkUndoEntry uf hsz rx ry :: hist)

namespace ValidTrail

/-- Every state reachable by `ValidTrail n` has universe size `n`. -/
theorem size_eq {n : ℕ} {uf : Batteries.UnionFind} {numComp : ℕ} {hist : List (UndoEntry n)}
    (h : ValidTrail n uf numComp hist) : uf.size = n := by
  cases h with
  | init => exact UnionFind.size_ofSize n
  | link _ hsz _ _ _ => exact Batteries.UnionFind.linkAux_size.trans hsz

/-- Every state reachable by `ValidTrail n` satisfies `UnionFind.ValidRank`. -/
theorem validRank {n : ℕ} {uf : Batteries.UnionFind} {numComp : ℕ} {hist : List (UndoEntry n)}
    (h : ValidTrail n uf numComp hist) : UnionFind.ValidRank uf := by
  induction h with
  | init => exact UnionFind.ValidRank.ofSize n
  | link _ _ _ hrx hry ih => exact ih.link hrx hry

/-- The maintained component counter equals the number of equivalence classes of `toPartition uf`.
-/
theorem numComp_eq {n : ℕ} {uf : Batteries.UnionFind} {numComp : ℕ} {hist : List (UndoEntry n)}
    (h : ValidTrail n uf numComp hist) : numComp = (toPartition (n := n) uf).numComponents := by
  induction h with
  | init => simp
  | @link uf₀ _ _ _ hsz rx ry hne hrx hry ih =>
    have hrel : (toPartition (n := n) uf₀).rel rx ry = false := by
      rw [rel_toPartition, beq_eq_false_iff_ne, Batteries.UnionFind.rootD_eq_self.mpr hrx,
        Batteries.UnionFind.rootD_eq_self.mpr hry]
      exact Fin.val_ne_of_ne hne
    rw [toPartition_link hsz hrx hry]
    have hdec := Partition.numComponents_merge_of_not_rel hrel
    omega

/-- Conservation law: the current component count plus the undo-trail length equals `n`. -/
theorem numComp_add_length {n : ℕ} {uf : Batteries.UnionFind} {numComp : ℕ}
    {hist : List (UndoEntry n)} (h : ValidTrail n uf numComp hist) :
    numComp + hist.length = n := by
  induction h with
  | init => simp
  | link _ _ _ _ _ ih => simp only [List.length_cons]; omega

/-- Popping a non-empty valid trail via `undoArr` yields the exact predecessor `Batteries.UnionFind`
and its `ValidTrail` proof. -/
theorem undo_exists {n : ℕ} {uf : Batteries.UnionFind} {numComp : ℕ} {e : UndoEntry n}
    {hist : List (UndoEntry n)} (h : ValidTrail n uf numComp (e :: hist)) :
    ∃ uf₀ : Batteries.UnionFind,
      uf₀.arr = undoArr uf.arr h.size_eq e ∧ ValidTrail n uf₀ (numComp + 1) hist := by
  cases h with
  | link hprev hsz₀ hne hrx hry =>
    exact ⟨_, (undoArr_link _ hsz₀ hne hrx hry).symm, hprev⟩

/-- A valid trail's undo history uniquely determines both the underlying forest and the component
count. -/
theorem unique {n : ℕ} {uf₁ uf₂ : Batteries.UnionFind} {c₁ c₂ : ℕ} {hist : List (UndoEntry n)}
    (h₁ : ValidTrail n uf₁ c₁ hist) (h₂ : ValidTrail n uf₂ c₂ hist) :
    uf₁ = uf₂ ∧ c₁ = c₂ := by
  induction h₁ generalizing uf₂ c₂ with
  | init =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | @link uf₁₀ c₁' hist' hprev₁ hsz₁ rx₁ ry₁ hne₁ _ hry₁ ih =>
    generalize he : mkUndoEntry uf₁₀ hsz₁ rx₁ ry₁ = e at h₂
    cases h₂ with
    | @link uf₂₀ _ _ hprev₂ hsz₂ rx₂ ry₂ hne₂ _ hry₂ =>
      obtain ⟨rfl, hc⟩ := ih hprev₂
      refine ⟨UnionFind.unionFind_ext ?_, Nat.succ.inj hc⟩
      rw [arr_link_eq_applyEntry _ hsz₁ hne₁ hry₁, arr_link_eq_applyEntry _ hsz₂ hne₂ hry₂, he]

end ValidTrail

/-! ### Rollback union-find state and accessors -/

/-- Concrete rollback union-find state over `Fin n`: a `Batteries.UnionFind` forest paired with
its component counter, explicit undo stack, and erased `ValidTrail` proof. -/
structure State (n : ℕ) where
  /-- Underlying `Batteries.UnionFind` forest. -/
  uf : Batteries.UnionFind
  /-- Fixed universe size invariant. -/
  size_eq : uf.size = n
  /-- Maintained number of connected components. -/
  numComp : ℕ
  /-- Stack of undo entries for effective links (most recent first). -/
  history : List (UndoEntry n)
  /-- Inductive reachability and trail validity invariant. -/
  trail : ValidTrail n uf numComp history

/-- Extensionality for `State n`: equality is determined by the undo history alone, since
`ValidTrail.unique` reconstructs both `uf` and `numComp` from `history`. -/
@[ext]
theorem State.ext {n : ℕ} {s₁ s₂ : State n} (hhist : s₁.history = s₂.history) : s₁ = s₂ := by
  cases s₁ with
  | mk uf₁ _ c₁ hist₁ tr₁ =>
    cases s₂ with
    | mk uf₂ _ c₂ hist₂ tr₂ =>
      cases hhist
      obtain ⟨rfl, rfl⟩ := tr₁.unique tr₂
      rfl

/-- Current stack mark (undo-history depth) of a rollback union-find state. -/
@[expose] def State.mark {n : ℕ} (s : State n) : ℕ :=
  s.history.length

/-- Read-only parent pointer accessor for node `i` in `s`. -/
@[expose] def State.parent {n : ℕ} (s : State n) (i : ℕ) : ℕ :=
  s.uf.parent i

/-- Read-only rank accessor for node `i` in `s`. -/
@[expose] def State.rank {n : ℕ} (s : State n) (i : ℕ) : ℕ :=
  s.uf.rank i

/-- Every rollback union-find state satisfies `UnionFind.ValidRank`. -/
theorem State.validRank {n : ℕ} (s : State n) : UnionFind.ValidRank s.uf :=
  s.trail.validRank

/-- Component count plus current stack mark always equals `n`. -/
theorem State.numComp_add_mark {n : ℕ} (s : State n) : s.numComp + s.mark = n :=
  s.trail.numComp_add_length

scoped grind_pattern State.numComp_add_mark => s.mark

instance instDecidableEqState (n : ℕ) : DecidableEq (State n) := fun s₁ s₂ =>
  if h : s₁.history = s₂.history then
    isTrue (State.ext h)
  else
    isFalse fun heq => h (heq ▸ rfl)

/-- Initial rollback union-find state of `n` singleton components with empty undo history. -/
@[expose] def init (n : ℕ) : State n where
  uf := UnionFind.ofSize n
  size_eq := UnionFind.size_ofSize n
  numComp := n
  history := []
  trail := ValidTrail.init

/-- Underlying forest of `init n`. -/
@[simp, scoped grind =]
theorem uf_init (n : ℕ) : (init n).uf = UnionFind.ofSize n := rfl

/-- Initial component count of `init n`. -/
@[simp, scoped grind =]
theorem numComp_init (n : ℕ) : (init n).numComp = n := rfl

/-- Initial undo history of `init n` is empty. -/
@[simp, scoped grind =]
theorem history_init (n : ℕ) : (init n).history = [] := rfl

/-- Initial stack mark of `init n` is `0`. -/
@[simp, scoped grind =]
theorem mark_init (n : ℕ) : (init n).mark = 0 := rfl

/-- Every vertex is its own parent in `init n`. -/
@[simp, scoped grind =]
theorem parent_init (n i : ℕ) : (init n).parent i = i :=
  UnionFind.parent_ofSize n i

/-- Every vertex has rank `0` in `init n`. -/
@[simp, scoped grind =]
theorem rank_init (n i : ℕ) : (init n).rank i = 0 :=
  UnionFind.rank_ofSize n i

/-! ### Strictly read-only `findRoot` and `same` -/

/-- Result of a strictly read-only root lookup over `Fin n`. -/
@[ext]
structure FindResult (n : ℕ) where
  /-- Canonical root representative of the queried vertex. -/
  root : Fin n
  /-- Number of parent-pointer inspections (`1` at the root plus `1` per parent hop). -/
  steps : ℕ
  deriving Repr

instance instDecidableEqFindResult (n : ℕ) : DecidableEq (FindResult n) := fun a b =>
  if h : a.root = b.root ∧ a.steps = b.steps then
    isTrue (FindResult.ext h.1 h.2)
  else
    isFalse fun heq => h (by cases heq; exact ⟨rfl, rfl⟩)

private def rootGo (uf : Batteries.UnionFind) : ℕ → Fin uf.size → FindResult uf.size :=
  Nat.rec
    (fun x => { root := x, steps := 1 })
    (fun _ ih x =>
      let y := uf.arr[x.val].parent
      if y = x.val then
        { root := x, steps := 1 }
      else
        let res := ih ⟨y, uf.parent'_lt x.val x.isLt⟩
        { root := res.root, steps := res.steps + 1 })

private theorem rootGo_spec (uf : Batteries.UnionFind) :
    ∀ (fuel : ℕ) (x : Fin uf.size),
      uf.rank (uf.rootD x.val) - uf.rank x.val ≤ fuel →
      (rootGo uf fuel x).root.val = uf.rootD x.val ∧
        (rootGo uf fuel x).steps = UnionFind.findSteps uf x
  | 0, x, hle => by
    have hp : uf.arr[x.val].parent = x.val := by
      by_contra hne
      have hlt : uf.rank x.val < uf.rank uf.arr[x.val].parent := uf.rank'_lt x.val x.isLt hne
      have hle_root : uf.rank uf.arr[x.val].parent ≤ uf.rank (uf.rootD uf.arr[x.val].parent) :=
        Batteries.UnionFind.le_rank_root
      have hroot : uf.rootD uf.arr[x.val].parent = uf.rootD x.val := by
        rw [← Batteries.UnionFind.parentD_eq x.isLt, Batteries.UnionFind.rootD_parent]
      rw [hroot] at hle_root
      omega
    refine ⟨?_, ?_⟩
    · exact (Batteries.UnionFind.rootD_eq_self.mpr
        ((Batteries.UnionFind.parentD_eq x.isLt).trans hp)).symm
    · rw [UnionFind.findSteps_eq, ite_eq_left hp]
      rfl
  | fuel + 1, x, hle => by
    rw [UnionFind.findSteps_eq]
    dsimp only [rootGo]
    split
    · next h =>
      exact ⟨(Batteries.UnionFind.rootD_eq_self.mpr
        ((Batteries.UnionFind.parentD_eq x.isLt).trans h)).symm, rfl⟩
    · next h =>
      let y : Fin uf.size := ⟨uf.arr[x.val].parent, uf.parent'_lt x.val x.isLt⟩
      have hlt : uf.rank x.val < uf.rank y.val := uf.rank'_lt x.val x.isLt h
      have hroot : uf.rootD y.val = uf.rootD x.val := by
        rw [show y.val = uf.parent x.val from (Batteries.UnionFind.parentD_eq x.isLt).symm,
          Batteries.UnionFind.rootD_parent]
      have hle_root : uf.rank y.val ≤ uf.rank (uf.rootD y.val) :=
        Batteries.UnionFind.le_rank_root
      have ih := rootGo_spec uf fuel y (by rw [hroot] at hle_root ⊢; omega)
      exact ⟨ih.1.trans hroot, congrArg (· + 1) ih.2⟩

/-- Find the canonical root of `x` in `s` without mutating `s` (no path compression), returning
the root in `Fin n` and the number of parent-pointer inspections. -/
@[expose] def findRoot {n : ℕ} (s : State n) (x : Fin n) : FindResult n :=
  -- Inline `Nat.rec` so `findRoot` stays `@[expose]` without exposing an arbitrary-fuel helper.
  let go : ℕ → Fin s.uf.size → FindResult s.uf.size :=
    Nat.rec
      (fun x => { root := x, steps := 1 })
      (fun _ ih x =>
        let y := s.uf.arr[x.val].parent
        if y = x.val then
          { root := x, steps := 1 }
        else
          let res := ih ⟨y, s.uf.parent'_lt x.val x.isLt⟩
          { root := res.root, steps := res.steps + 1 })
  let res := go (Nat.log 2 n + 1) ⟨x.val, s.size_eq.symm ▸ x.isLt⟩
  { root := ⟨res.root.val, Nat.lt_of_lt_of_eq res.root.isLt s.size_eq⟩, steps := res.steps }

private theorem findRoot_fuel_le {n : ℕ} (s : State n) (x : Fin n) :
    s.uf.rank (s.uf.rootD x.val) - s.uf.rank x.val ≤ Nat.log 2 n + 1 := by
  have hlog := s.validRank.rank_le_log (s.uf.rootD x.val)
  rw [s.size_eq] at hlog
  omega

/-- `findRoot s x` returns the exact canonical root `s.uf.rootD x.val`. -/
@[simp, scoped grind =]
theorem findRoot_root_eq_rootD {n : ℕ} (s : State n) (x : Fin n) :
    (findRoot s x).root.val = s.uf.rootD x.val :=
  (rootGo_spec s.uf (Nat.log 2 n + 1) ⟨x.val, s.size_eq.symm ▸ x.isLt⟩ (findRoot_fuel_le s x)).1

/-- The vertex returned by `findRoot s x` is a root in `s`. -/
theorem findRoot_parent_self {n : ℕ} (s : State n) (x : Fin n) :
    s.parent (findRoot s x).root.val = (findRoot s x).root.val := by
  rw [State.parent, findRoot_root_eq_rootD]
  exact Batteries.UnionFind.parent_rootD s.uf x.val

/-- The read-only traversal step count `(findRoot s x).steps` equals `UnionFind.findSteps`. -/
theorem findRoot_steps_eq_findSteps {n : ℕ} (s : State n) (x : Fin n) :
    (findRoot s x).steps = UnionFind.findSteps s.uf ⟨x.val, s.size_eq.symm ▸ x.isLt⟩ :=
  (rootGo_spec s.uf (Nat.log 2 n + 1) ⟨x.val, s.size_eq.symm ▸ x.isLt⟩ (findRoot_fuel_le s x)).2

/-- Every read-only root lookup inspects at least `1` node. -/
theorem findRoot_steps_pos {n : ℕ} (s : State n) (x : Fin n) :
    0 < (findRoot s x).steps := by
  rw [findRoot_steps_eq_findSteps]
  exact UnionFind.findSteps_pos s.uf _

/-- Worst-case logarithmic parent-inspection bound: `findRoot` inspects at most `Nat.log 2 n + 1`
nodes. -/
theorem findRoot_steps_le_log_add_one {n : ℕ} (s : State n) (x : Fin n) :
    (findRoot s x).steps ≤ Nat.log 2 n + 1 := by
  have h := s.validRank.findSteps_le_log_add_one ⟨x.val, s.size_eq.symm ▸ x.isLt⟩
  rw [findRoot_steps_eq_findSteps]
  exact h.trans_eq (by rw [s.size_eq])

scoped grind_pattern findRoot_steps_pos => (findRoot s x).steps
scoped grind_pattern findRoot_steps_le_log_add_one => (findRoot s x).steps

/-- Result of a read-only equivalence query in a rollback union-find state. -/
@[ext]
structure SameResult where
  /-- `true` iff the two queried vertices belong to the same component. -/
  answer : Bool
  /-- Total parent-pointer inspections performed across both root lookups. -/
  steps : ℕ
  deriving Repr

instance instDecidableEqSameResult : DecidableEq SameResult := fun a b =>
  if h : a.answer = b.answer ∧ a.steps = b.steps then
    isTrue (SameResult.ext h.1 h.2)
  else
    isFalse fun heq => h (by cases heq; exact ⟨rfl, rfl⟩)

/-- Test whether `x` and `y` belong to the same component without mutating `s`. -/
@[expose] def same {n : ℕ} (s : State n) (x y : Fin n) : SameResult :=
  let r₁ := findRoot s x
  let r₂ := findRoot s y
  { answer := r₁.root == r₂.root, steps := r₁.steps + r₂.steps }

/-- `(same s x y).answer` compares canonical roots `s.uf.rootD x.val` and `s.uf.rootD y.val`. -/
@[simp, scoped grind =]
theorem same_answer {n : ℕ} (s : State n) (x y : Fin n) :
    (same s x y).answer = (s.uf.rootD x.val == s.uf.rootD y.val) := by
  rw [same, Bool.eq_iff_iff]
  simp only [beq_iff_eq, Fin.ext_iff, findRoot_root_eq_rootD]

/-- Step count of `same s x y` equals the sum of the two `findRoot` step counts. -/
@[simp, scoped grind =]
theorem same_steps {n : ℕ} (s : State n) (x y : Fin n) :
    (same s x y).steps = (findRoot s x).steps + (findRoot s y).steps := rfl

/-- Read-only connectivity queries inspect at most `2 * (Nat.log 2 n + 1)` nodes. -/
theorem same_steps_le {n : ℕ} (s : State n) (x y : Fin n) :
    (same s x y).steps ≤ 2 * (Nat.log 2 n + 1) := by
  have h₁ := findRoot_steps_le_log_add_one s x
  have h₂ := findRoot_steps_le_log_add_one s y
  rw [same_steps]
  omega

scoped grind_pattern same_steps_le => (same s x y).steps

/-! ### Union by rank, single-step undo, stack rollback, and batch edges -/

/-- Result of a union-by-rank operation on a rollback union-find state. -/
@[ext]
structure UnionResult (n : ℕ) where
  /-- Updated rollback union-find state (unchanged when `merged = false`). -/
  state : State n
  /-- `true` iff `x` and `y` lay in distinct components and a link was recorded. -/
  merged : Bool
  /-- Total parent-pointer inspections performed across both root lookups. -/
  steps : ℕ

instance instDecidableEqUnionResult (n : ℕ) : DecidableEq (UnionResult n) := fun a b =>
  if h : a.state = b.state ∧ a.merged = b.merged ∧ a.steps = b.steps then
    isTrue (UnionResult.ext h.1 h.2.1 h.2.2)
  else
    isFalse fun heq => h (by cases heq; exact ⟨rfl, rfl, rfl⟩)

/-- Merge the components of `x` and `y` by rank without path compression. When `x` and `y` are
already equivalent (including self-loops `x = y`), leaves `s` unchanged with `merged = false` and
pushes nothing onto `history`. -/
@[expose] def union {n : ℕ} (s : State n) (x y : Fin n) : UnionResult n :=
  let r₁ := findRoot s x
  let r₂ := findRoot s y
  let steps := r₁.steps + r₂.steps
  if h : r₁.root = r₂.root then
    { state := s, merged := false, steps := steps }
  else
    let rx := r₁.root
    let ry := r₂.root
    let rx' : Fin s.uf.size := ⟨rx.val, s.size_eq.symm ▸ rx.isLt⟩
    let ry' : Fin s.uf.size := ⟨ry.val, s.size_eq.symm ▸ ry.isLt⟩
    have hrx : s.uf.parent rx.val = rx.val := findRoot_parent_self s x
    have hry : s.uf.parent ry.val = ry.val := findRoot_parent_self s y
    have hcomp_pos : 1 ≤ s.numComp := by
      rw [s.trail.numComp_eq]
      exact Partition.numComponents_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) rx.isLt) _
    let uf' := s.uf.link rx' ry' hry
    have hsz' : uf'.size = n := Batteries.UnionFind.linkAux_size.trans s.size_eq
    have htrail' :
        ValidTrail n uf' (s.numComp - 1) (mkUndoEntry s.uf s.size_eq rx ry :: s.history) := by
      have htr : ValidTrail n s.uf ((s.numComp - 1) + 1) s.history := by
        rw [Nat.sub_add_cancel hcomp_pos]
        exact s.trail
      exact ValidTrail.link htr s.size_eq h hrx hry
    { state :=
        { uf := uf'
          size_eq := hsz'
          numComp := s.numComp - 1
          history := mkUndoEntry s.uf s.size_eq rx ry :: s.history
          trail := htrail' }
      merged := true
      steps := steps }

/-- Step count of `union s x y` equals the sum of the two `findRoot` step counts. -/
@[simp, scoped grind =]
theorem union_steps {n : ℕ} (s : State n) (x y : Fin n) :
    (union s x y).steps = (findRoot s x).steps + (findRoot s y).steps := by
  unfold union
  dsimp only
  split_ifs <;> rfl

/-- `(union s x y).steps` bounds the parent-pointer inspections across the two root lookups by
`2 * (Nat.log 2 n + 1)`; this counter excludes rank-based linking and undo-entry construction. -/
theorem union_steps_le {n : ℕ} (s : State n) (x y : Fin n) :
    (union s x y).steps ≤ 2 * (Nat.log 2 n + 1) := by
  have h₁ := findRoot_steps_le_log_add_one s x
  have h₂ := findRoot_steps_le_log_add_one s y
  rw [union_steps]
  omega

scoped grind_pattern union_steps_le => (union s x y).steps

/-- `(union s x y).merged` is `true` iff `x` and `y` were not already equivalent in `s`. -/
@[simp, scoped grind =]
theorem union_merged {n : ℕ} (s : State n) (x y : Fin n) :
    (union s x y).merged = (s.uf.rootD x.val != s.uf.rootD y.val) := by
  unfold union
  dsimp only
  split_ifs with h
  · have hval : s.uf.rootD x.val = s.uf.rootD y.val := by
      simpa only [findRoot_root_eq_rootD] using congrArg Fin.val h
    simp [hval]
  · have hval : s.uf.rootD x.val ≠ s.uf.rootD y.val := by
      intro heq
      exact h (Fin.ext (by simpa only [findRoot_root_eq_rootD] using heq))
    simp [hval]

/-- Redundant unions (including self-loops) leave the rollback union-find state untouched. -/
theorem union_state_eq_of_not_merged {n : ℕ} {s : State n} {x y : Fin n}
    (h : (union s x y).merged = false) : (union s x y).state = s := by
  unfold union at h ⊢
  dsimp only at h ⊢
  by_cases hc : (findRoot s x).root = (findRoot s y).root
  · rw [dite_eq_left hc]
  · rw [dite_eq_right hc] at h
    cases h

/-- Exact mark evolution across `union`: increments by `1` iff `merged = true`. -/
@[simp, scoped grind =]
theorem mark_union {n : ℕ} (s : State n) (x y : Fin n) :
    (union s x y).state.mark = s.mark + if (union s x y).merged then 1 else 0 := by
  unfold union State.mark
  dsimp only
  by_cases hc : (findRoot s x).root = (findRoot s y).root <;> simp [hc]

/-- `union` never decreases the stack mark. -/
theorem mark_le_union {n : ℕ} (s : State n) (x y : Fin n) :
    s.mark ≤ (union s x y).state.mark := by
  rw [mark_union]
  omega

scoped grind_pattern mark_le_union => (union s x y).state.mark

/-- Undo the single most recent effective link recorded on `s.history`, restoring the exact
previous node array, component count, and trail. Returns `s` unchanged when `s.history` is empty.
-/
@[expose] def undoOne {n : ℕ} (s : State n) : State n :=
  match hhist : s.history with
  | [] => s
  | e :: rest =>
    have htr : ValidTrail n s.uf s.numComp (e :: rest) := hhist ▸ s.trail
    have hex : ∃ uf₀ : Batteries.UnionFind,
        uf₀.arr = undoArr s.uf.arr s.size_eq e ∧ ValidTrail n uf₀ (s.numComp + 1) rest :=
      htr.undo_exists
    let arr' := undoArr s.uf.arr s.size_eq e
    let uf' : Batteries.UnionFind :=
      { arr := arr'
        parentD_lt := fun {i} hi => by
          obtain ⟨uf₀, harr, _⟩ := hex
          dsimp only [arr'] at hi ⊢
          rw [← harr] at hi ⊢
          exact uf₀.parentD_lt hi
        rankD_lt := fun {i} hne => by
          obtain ⟨uf₀, harr, _⟩ := hex
          dsimp only [arr'] at hne ⊢
          rw [← harr] at hne ⊢
          exact uf₀.rankD_lt hne }
    have hsz' : uf'.size = n := size_undoArr s.uf.arr s.size_eq e
    have htr' : ValidTrail n uf' (s.numComp + 1) rest := by
      obtain ⟨uf₀, harr, htr₀⟩ := hex
      exact (UnionFind.unionFind_ext (u := uf') (v := uf₀) harr.symm) ▸ htr₀
    { uf := uf'
      size_eq := hsz'
      numComp := s.numComp + 1
      history := rest
      trail := htr' }

/-- `undoOne` decrements the stack mark by `1` (saturating at `0`). -/
@[simp, scoped grind =]
theorem mark_undoOne {n : ℕ} (s : State n) : (undoOne s).mark = s.mark - 1 := by
  rcases s with ⟨uf, hsz, numComp, hist, tr⟩
  cases hist <;> rfl

/-- Undoing an effective `union` restores the exact prior `State` (all parents, ranks, component
count, and history). -/
theorem undoOne_union_of_merged {n : ℕ} {s : State n} {x y : Fin n}
    (hmerged : (union s x y).merged = true) : undoOne (union s x y).state = s := by
  unfold union at hmerged ⊢
  dsimp only at hmerged ⊢
  by_cases h : (findRoot s x).root = (findRoot s y).root
  · rw [dite_eq_left h] at hmerged
    cases hmerged
  · rw [dite_eq_right h]
    exact State.ext rfl

/-- Repeat `undoOne` structurally `k` times. -/
@[expose] def undoMany {n : ℕ} : ℕ → State n → State n
  | 0, s => s
  | k + 1, s => undoMany k (undoOne s)

/-- Zero undo steps leave the state unchanged. -/
@[simp, scoped grind =]
theorem undoMany_zero {n : ℕ} (s : State n) : undoMany 0 s = s := rfl

/-- Unfolding `undoMany` by one step. -/
@[simp, scoped grind =]
theorem undoMany_succ {n : ℕ} (k : ℕ) (s : State n) :
    undoMany (k + 1) s = undoMany k (undoOne s) := rfl

/-- Repeating `undoOne` `k` times subtracts `k` from the stack mark (saturating at `0`). -/
@[simp, scoped grind =]
theorem mark_undoMany {n : ℕ} (k : ℕ) (s : State n) :
    (undoMany k s).mark = s.mark - k := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [undoMany_succ, ih, mark_undoOne]
    omega

/-- Result of rolling back a union-find state to a previously saved stack mark. -/
@[ext]
structure RollbackResult (n : ℕ) where
  /-- Restored rollback union-find state. -/
  state : State n
  /-- Number of `undoOne` steps executed during the rollback. -/
  undos : ℕ

instance instDecidableEqRollbackResult (n : ℕ) : DecidableEq (RollbackResult n) := fun a b =>
  if h : a.state = b.state ∧ a.undos = b.undos then
    isTrue (RollbackResult.ext h.1 h.2)
  else
    isFalse fun heq => h (by cases heq; exact ⟨rfl, rfl⟩)

/-- Roll back `s` to stack mark `m` by executing `s.mark - m` single-link undo steps. When
`s.mark ≤ m`, executes `0` undo steps and returns `s` unchanged. -/
@[expose] def rollbackTo {n : ℕ} (s : State n) (m : ℕ) : RollbackResult n :=
  { state := undoMany (s.mark - m) s, undos := s.mark - m }

/-- Number of undo steps performed by `rollbackTo s m`. -/
@[simp, scoped grind =]
theorem rollbackTo_undos {n : ℕ} (s : State n) (m : ℕ) :
    (rollbackTo s m).undos = s.mark - m := rfl

/-- Stack mark after `rollbackTo s m` is `min s.mark m`. -/
@[simp, scoped grind =]
theorem mark_rollbackTo {n : ℕ} (s : State n) (m : ℕ) :
    (rollbackTo s m).state.mark = min s.mark m := by
  rw [rollbackTo, mark_undoMany]
  omega

/-- Rolling back to any mark `m ≥ s.mark` leaves `s` unchanged. -/
theorem rollbackTo_of_le {n : ℕ} {s : State n} {m : ℕ} (h : s.mark ≤ m) :
    (rollbackTo s m).state = s := by
  rw [rollbackTo, Nat.sub_eq_zero_of_le h, undoMany_zero]

/-- Rolling back a state to its own current mark is the identity. -/
@[simp, scoped grind =]
theorem rollbackTo_self {n : ℕ} (s : State n) : (rollbackTo s s.mark).state = s :=
  rollbackTo_of_le (Nat.le_refl _)

/-- Rolling back past a `union` to any mark `m ≤ s.mark` produces the same state as rolling back
`s` directly. -/
theorem rollbackTo_union_of_le {n : ℕ} {s : State n} {m : ℕ} (x y : Fin n) (hm : m ≤ s.mark) :
    (rollbackTo (union s x y).state m).state = (rollbackTo s m).state := by
  cases hmerged : (union s x y).merged
  · rw [union_state_eq_of_not_merged hmerged]
  · have hmark : (union s x y).state.mark - m = (s.mark - m) + 1 := by
      rw [mark_union, hmerged]
      simp only [↓reduceIte]
      omega
    rw [rollbackTo, rollbackTo, hmark, undoMany_succ, undoOne_union_of_merged hmerged]

/-- Result of applying a batch of edges to a rollback union-find state. -/
@[ext]
structure ApplyEdgesResult (n : ℕ) where
  /-- Resulting rollback union-find state after processing every edge in order. -/
  state : State n
  /-- Total parent-pointer inspections across all `union` calls in the batch. -/
  parentInspections : ℕ

instance instDecidableEqApplyEdgesResult (n : ℕ) : DecidableEq (ApplyEdgesResult n) := fun a b =>
  if h : a.state = b.state ∧ a.parentInspections = b.parentInspections then
    isTrue (ApplyEdgesResult.ext h.1 h.2)
  else
    isFalse fun heq => h (by cases heq; exact ⟨rfl, rfl⟩)

/-- Apply a list of undirected edges `(u, v)` to `s` in order via `union`, accumulating the total
number of parent-pointer inspections. -/
@[expose] def applyEdges {n : ℕ} : State n → List (Fin n × Fin n) → ApplyEdgesResult n
  | s, [] => { state := s, parentInspections := 0 }
  | s, e :: es =>
    let u := union s e.1 e.2
    let rest := applyEdges u.state es
    { state := rest.state, parentInspections := u.steps + rest.parentInspections }

/-- Applying an empty edge batch leaves `s` unchanged with `0` inspections. -/
@[simp, scoped grind =]
theorem applyEdges_nil {n : ℕ} (s : State n) :
    applyEdges s [] = { state := s, parentInspections := 0 } := rfl

/-- Recursive unfolding of `applyEdges` on a non-empty edge batch. -/
@[simp, scoped grind =]
theorem applyEdges_cons {n : ℕ} (s : State n) (e : Fin n × Fin n) (es : List (Fin n × Fin n)) :
    applyEdges s (e :: es) =
      { state := (applyEdges (union s e.1 e.2).state es).state
        parentInspections :=
          (union s e.1 e.2).steps + (applyEdges (union s e.1 e.2).state es).parentInspections } :=
  rfl

/-- Applying edges never decreases the stack mark. -/
theorem mark_le_applyEdges {n : ℕ} (s : State n) (es : List (Fin n × Fin n)) :
    s.mark ≤ (applyEdges s es).state.mark := by
  induction es generalizing s with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    exact (mark_le_union s e.1 e.2).trans (ih (union s e.1 e.2).state)

/-- Applying `es` pushes at most `es.length` undo entries onto the stack. -/
theorem mark_applyEdges_le {n : ℕ} (s : State n) (es : List (Fin n × Fin n)) :
    (applyEdges s es).state.mark ≤ s.mark + es.length := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    have hstep : (union s e.1 e.2).state.mark ≤ s.mark + 1 := by
      rw [mark_union]
      split_ifs <;> omega
    have hrest := ih (union s e.1 e.2).state
    simp only [applyEdges_cons, List.length_cons]
    omega

scoped grind_pattern mark_le_applyEdges => (applyEdges s es).state.mark
scoped grind_pattern mark_applyEdges_le => (applyEdges s es).state.mark

/-- Rolling back after `applyEdges s es` to any mark `m ≤ s.mark` produces the same state as
rolling back `s` directly. -/
theorem rollbackTo_applyEdges_of_le {n : ℕ} {s : State n} {m : ℕ}
    (es : List (Fin n × Fin n)) (hm : m ≤ s.mark) :
    (rollbackTo (applyEdges s es).state m).state = (rollbackTo s m).state := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have hm' : m ≤ (union s e.1 e.2).state.mark := hm.trans (mark_le_union s e.1 e.2)
    rw [applyEdges_cons, ih hm', rollbackTo_union_of_le e.1 e.2 hm]

/-- Rolling back `applyEdges s es` to `s.mark` restores the exact prior `State` (all parents,
ranks, component count, and history), even in the presence of redundant unions and self-loops. -/
@[simp, scoped grind =]
theorem rollbackTo_applyEdges {n : ℕ} (s : State n) (es : List (Fin n × Fin n)) :
    (rollbackTo (applyEdges s es).state s.mark).state = s := by
  rw [rollbackTo_applyEdges_of_le es (Nat.le_refl _), rollbackTo_self]

/-- Rolling back `applyEdges s es` to `s.mark` executes at most `es.length` undo steps. -/
theorem rollbackTo_applyEdges_undos_le {n : ℕ} (s : State n) (es : List (Fin n × Fin n)) :
    (rollbackTo (applyEdges s es).state s.mark).undos ≤ es.length := by
  rw [rollbackTo_undos]
  have hle := mark_applyEdges_le s es
  omega

/-- Applying a batch of `es` edges inspects at most `es.length * (2 * (Nat.log 2 n + 1))` parent
pointers in total. -/
theorem applyEdges_parentInspections_le {n : ℕ} (s : State n) (es : List (Fin n × Fin n)) :
    (applyEdges s es).parentInspections ≤ es.length * (2 * (Nat.log 2 n + 1)) := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    have h₁ := union_steps_le s e.1 e.2
    have h₂ := ih (union s e.1 e.2).state
    rw [applyEdges_cons, List.length_cons, Nat.succ_mul]
    dsimp only
    omega

scoped grind_pattern rollbackTo_applyEdges_undos_le =>
  (rollbackTo (applyEdges s es).state s.mark).undos
scoped grind_pattern applyEdges_parentInspections_le => (applyEdges s es).parentInspections

/-! ### Abstract partition coupling (`Rep`) -/

/-- Representation relation coupling an abstract `Partition n` with a rollback union-find state
`s : State n`. -/
@[expose] def Rep {n : ℕ} (p : Partition n) (s : State n) : Prop :=
  (∀ x y : Fin n, p.rel x y = true ↔ s.uf.Equiv x.val y.val) ∧ s.numComp = p.numComponents

/-- `Rep p s` holds iff `p` equals the canonical partition `toPartition s.uf`. -/
theorem rep_iff_eq_toPartition {n : ℕ} {p : Partition n} {s : State n} :
    Rep p s ↔ p = toPartition s.uf := by
  refine ⟨fun ⟨hrel, _⟩ => Partition.ext fun x y => Bool.eq_iff_iff.mpr <|
    (hrel x y).trans (rel_toPartition_eq_true s.uf x y).symm, ?_⟩
  rintro rfl
  exact ⟨fun x y => rel_toPartition_eq_true s.uf x y, s.trail.numComp_eq⟩

/-- `init n` represents the discrete partition `Partition.discrete n`. -/
theorem rep_init (n : ℕ) : Rep (Partition.discrete n) (init n) :=
  rep_iff_eq_toPartition.mpr (toPartition_ofSize n).symm

/-- Read-only `same s x y` answers `p.rel x y` whenever `Rep p s`. -/
theorem same_answer_eq {n : ℕ} {p : Partition n} {s : State n} (hr : Rep p s) (x y : Fin n) :
    (same s x y).answer = p.rel x y := by
  rw [rep_iff_eq_toPartition.mp hr, same_answer, rel_toPartition]

/-- `(union s x y).merged` is `!p.rel x y` whenever `Rep p s`. -/
theorem union_merged_eq {n : ℕ} {p : Partition n} {s : State n} (hr : Rep p s) (x y : Fin n) :
    (union s x y).merged = !p.rel x y := by
  rw [rep_iff_eq_toPartition.mp hr, union_merged, rel_toPartition, bne]

/-- `union s x y` preserves `Rep`, advancing the represented partition from `p` to `p.merge x y`.
-/
theorem union_rep {n : ℕ} {p : Partition n} {s : State n} (hr : Rep p s) (x y : Fin n) :
    Rep (p.merge x y) (union s x y).state := by
  obtain rfl := rep_iff_eq_toPartition.mp hr
  rw [rep_iff_eq_toPartition]
  unfold union
  dsimp only
  split_ifs with h
  · have hrel : (toPartition s.uf).rel x y = true := by
      rw [rel_toPartition, beq_iff_eq]
      simpa only [findRoot_root_eq_rootD] using congrArg Fin.val h
    exact Partition.merge_of_rel hrel
  · rw [toPartition_link s.size_eq (findRoot_parent_self s x) (findRoot_parent_self s y)]
    ext a b
    have hrx : (toPartition s.uf).rel a (findRoot s x).root = (toPartition s.uf).rel a x := by
      simp [Batteries.UnionFind.rootD_rootD]
    have hry : (toPartition s.uf).rel a (findRoot s y).root = (toPartition s.uf).rel a y := by
      simp [Batteries.UnionFind.rootD_rootD]
    have hxb : (toPartition s.uf).rel (findRoot s x).root b = (toPartition s.uf).rel x b := by
      simp [Batteries.UnionFind.rootD_rootD]
    have hyb : (toPartition s.uf).rel (findRoot s y).root b = (toPartition s.uf).rel y b := by
      simp [Batteries.UnionFind.rootD_rootD]
    simp only [Partition.rel_merge, hrx, hry, hxb, hyb]

/-- `applyEdges s es` preserves `Rep`, folding `Partition.merge` across `es` in order. -/
theorem applyEdges_rep {n : ℕ} {p : Partition n} {s : State n} (hr : Rep p s)
    (es : List (Fin n × Fin n)) :
    Rep (es.foldl (fun acc e => acc.merge e.1 e.2) p) (applyEdges s es).state := by
  induction es generalizing p s with
  | nil => exact hr
  | cons e es ih =>
    simpa only [applyEdges_cons, List.foldl_cons] using ih (union_rep hr e.1 e.2)

end Cslib.DataStructure.DisjointSet.RollbackUnionFind
