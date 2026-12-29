/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.DA.Reachable
public import Cslib.Computability.Languages.MyhillNerode
public import CslibFrontier.Algorithms.Reachability.WorklistBFS
public import CslibFrontier.Computability.Automata.DA.Brzozowski
public import CslibFrontier.Foundations.Combinatorics.SetPartition.Basic
public import CslibFrontier.Foundations.Data.List.Sort
public import Mathlib.Data.FinEnum
public import Mathlib.Data.List.Lex
import Cslib.Foundations.Semantics.FLTS.FLTSToLTS
import Cslib.Foundations.Semantics.LTS.Relation
import CslibFrontier.Computability.Languages.MyhillNerode

/-!
# Moore DFA Minimization by Partition Refinement and Shortest Distinguishing Words

This module implements Moore's partition-refinement algorithm
([Moore1956]; [BassinoDavidNicaud2009, Sections 2.2--2.3]) for minimizing complete finite
deterministic automata (`Cslib.Automata.DA.FinAcc`) over finite alphabets and for extracting
global shortest distinguishing words between inequivalent reachable states.

Every public definition and typeclass instance is completely computable (zero `noncomputable`
declarations) and runs without any semantic equivalence oracle:

1. **Numbering-independent partitions.** Partitions induced by state colorings are compared via
   `Setoid.ker`, with executable `blockCount` bridged to `Cslib.SetPartition.blocks` via
   `blockCount_eq_blocks_ker` and canonical ascending numbering via `idxOfSortVec`.
2. **Computable BFS reachability.** Requiring only `[Fintype State] [DecidableEq State]` and
   `[FinEnum α]` (without needing `[FinEnum State]`, so `RegularExpression.reachableDerivDA` plugs
   in directly), `reachableList` and `reachableFinDA` instantiate `Cslib.Reachability.worklistBFS`
   to prune unreachable states into an accessible DFA on `Fin M.reachableList.length`, caching the
   visited state list and its array view once per reachable-state operation outside the transition,
   acceptance, and witness-scan lookups.
3. **Materialized `Vector`-backed Moore refinement.** `initPartitionVec` and `refinePartitionVec`
   sort successor-block signatures lexicographically into contiguous block indices stored in
   `Vector ℕ n`, proving `k`-equivalence (`mooreRoundVec_eq_iff`) and `n - b` / `n - 2`
   stabilization bounds (`mooreRoundVec_stabilizes_at_sub`, `mooreRoundVec_stabilizes_at_sub_two`)
   via `Cslib.SetPartition.eq_of_antitone_step`.
4. **Early-terminating trace and shortest distinguishing words.** `mooreTrace` halts once
   `blockCount` stops growing (with proved `@[csimp]` replacement `mooreTrace_eq_mooreTraceImpl`
   routing compiled execution through the tail-recursive early-exit `mooreTraceImpl` while
   preserving ordinary-import kernel `decide` reduction); `distinguishingWord` backtracks from the
   first split round to return `none` iff states are equivalent, `some []` iff acceptance differs,
   and a global shortest distinguishing word of length at most `mooreStrictRefinements` otherwise.
5. **Computable quotient minimization.** `mooreMinimize` constructs the quotient DFA on
   `Fin M.mooreMinStates` with a precomputed transition table (and a precomputed acceptance table
   in its `DecidablePred` instance), proving `language_mooreMinimize`,
   `isMinimalAutomaton_mooreMinimize` (via `Cslib.Automata.DA.FinAcc.isMinimalAutomaton_iff`), and
   `isMinimalAutomaton_mooreMinimize_reachableDerivDA`.

Scope and attribution: the `k`-equivalence partition refinement, its one-step recurrence, quotient
minimization, and stabilization follow Moore (1956) ([Moore1956]) and Bassino, David, and Nicaud
(STACS 2009, Sections 2.2--2.3, Proposition 2.1; [BassinoDavidNicaud2009]); note that
[BassinoDavidNicaud2009, Lemma 2.3] counts main-loop iterations, which can include the terminal
equality check. The strict-refinement count bound (`mooreRounds_le_sub`,
`mooreStrictRefinements_le_sub`) and the executable trace-backtracking shortest distinguishing-word
specification (`distinguishingWord` and its optimality theorems) are this library's own
formulation (consistent with `original := true` in the results registry). This module does not
formalize Word-RAM running-time bounds or the Section 3 average-case analysis of
[BassinoDavidNicaud2009].

## Main definitions

* `blockCount`: executable block count `(Finset.univ.image π).card` on a finite type.
* `idxOfSortVec`: materialized `Vector ℕ n` canonical ascending value numbering via
  `List.insertSortedUnique`.
* `reachableList`, `reachableIndex`, `reachableFinDA`: computable `Cslib.Reachability.worklistBFS`
  reachable-state enumeration and accessible indexed DFA on `Fin M.reachableList.length`.
* `initPartitionVec`, `mooreSignatureVec`, `refinePartitionVec`, `mooreRoundVec`: materialized
  `Vector ℕ n` Moore partition-refinement operators via sorted successor-block signatures.
* `mooreTrace`, `mooreTraceImpl`, `mooreFinalVec`, `mooreRounds`, `mooreInitialBlocks`,
  `mooreStrictRefinements`, `mooreFinalPartition`: early-terminating refinement trace (and its
  tail-recursive `@[csimp]` compiler implementation) and stabilized partition without a semantic
  equivalence oracle.
* `Distinguishes`, `distinguishingWord`: distinguishability predicate and shortest
  distinguishing-word extractor from the canonical refinement trace.
* `mooreMinStates`, `mooreBlock`, `mooreBlockRep`, `mooreQuotient`, `mooreMinimize`:
  computable quotient DFA construction on `Fin M.mooreMinStates`.

## Main results

* `blockCount_eq_blocks_ker`: bridge between executable `blockCount` and
  `Cslib.SetPartition.blocks (Setoid.ker π)`.
* `idxOfSortVec_eq_iff`, `image_idxOfSortVec`, `blockCount_idxOfSortVec`: equality
  characterization, contiguous `0, ..., card - 1` range, and block count of `idxOfSortVec`.
* `mem_reachableList_iff_mem_reachable`, `language_reachableFinDA`, `reachable_reachableFinDA`:
  exactness and language preservation of BFS reachable-state pruning.
* `mooreRoundVec_eq_iff`, `ker_mooreRoundVec_eq_of_le`, `mooreRoundVec_stabilizes_at_sub`,
  `mooreRoundVec_stabilizes_at_sub_two`: `k`-equivalence, fixed-point propagation, and `n - b` /
  `n - 2` stabilization bounds.
* `mooreTrace_eq_mooreTraceImpl`, `mooreStrictRefinements_le_sub`,
  `mooreStrictRefinements_minimal`, `mooreFinalPartition_eq_iff`: proved compiler replacement,
  minimality, and semantic exactness of the early-terminating refinement loop.
* `distinguishingWord_eq_none_iff`, `distinguishingWord_eq_none_iff_mooreBlock_eq`,
  `distinguishingWord_eq_some_nil_iff`, `distinguishingWord_spec`,
  `length_distinguishingWord_le_rounds`: soundness, completeness, round-0 characterization, and
  global length optimality of `distinguishingWord`.
* `language_mooreMinimize`, `isMinimalAutomaton_mooreMinimize`,
  `mem_reachableList_reachableDerivDA`, `isMinimalAutomaton_mooreMinimize_reachableDerivDA`:
  language preservation, Myhill-Nerode minimality of `mooreMinimize`, and direct minimization of
  `RegularExpression.reachableDerivDA`.

## References

* [F. Bassino, J. David, and C. Nicaud, *On the Average Complexity of Moore's State Minimization
  Algorithm*, STACS 2009, LIPIcs Vol. 3, pp. 123--134][BassinoDavidNicaud2009]
* [E. F. Moore, *Gedanken-Experiments on Sequential Machines*, Automata Studies, Annals of
  Mathematics Studies No. 34, pp. 129--153][Moore1956]
-/

public section

namespace Cslib.Automata.DA.FinAcc

open Cslib Cslib.Automata Cslib.Automata.Acceptor

/-! ### 1. Block counts and canonical sorting -/

section Partitions

variable {R : Type*}

/-- Number of distinct blocks attained by `π` on `R`. -/
@[expose] def blockCount [Fintype R] (π : R → ℕ) : ℕ :=
  (Finset.univ.image π).card

/-- Executable `blockCount π` agrees with `Cslib.SetPartition.blocks (Setoid.ker π)`. -/
theorem blockCount_eq_blocks_ker [Fintype R] (π : R → ℕ) :
    blockCount π = Cslib.SetPartition.blocks (Setoid.ker π) :=
  (Cslib.SetPartition.blocks_ker_eq_card_image π).symm

/-- Canonical numbering of the distinct values of `f : Fin n → β` in strictly ascending order
`0, ..., card - 1`, materialized as a `Vector ℕ n` so the sorted duplicate-free value list is
computed once per call via `List.insertSortedUnique`. -/
@[expose] def idxOfSortVec {n : ℕ} {β : Type*} [LinearOrder β] (f : Fin n → β) : Vector ℕ n :=
  let vals : Vector β n := Vector.ofFn f
  let sorted := vals.toList.foldr List.insertSortedUnique []
  Vector.ofFn fun q => sorted.idxOf vals[q]

private theorem idxOfSortVec_getElem {n : ℕ} {β : Type*} [LinearOrder β] (f : Fin n → β)
    (q : Fin n) :
    (idxOfSortVec f)[q] =
      ((Vector.ofFn f).toList.foldr List.insertSortedUnique []).idxOf (f q) := by
  simp only [idxOfSortVec, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]

private theorem length_foldr_insertSortedUnique_toList_ofFn {n : ℕ} {β : Type*} [LinearOrder β]
    (f : Fin n → β) :
    ((Vector.ofFn f).toList.foldr List.insertSortedUnique []).length =
      (Finset.univ.image f).card := by
  rw [← List.toFinset_card_of_nodup (Cslib.ForMathlib.List.nodup_foldr_insertSortedUnique _)]
  congr 1
  ext x
  simp only [List.mem_toFinset, Cslib.ForMathlib.List.mem_foldr_insertSortedUnique,
    Vector.mem_toList_iff, Vector.mem_ofFn, Finset.mem_image, Finset.mem_univ, true_and]

/-- Two coordinates receive the same canonical index in `idxOfSortVec f` iff `f` takes the same
value on them. -/
theorem idxOfSortVec_eq_iff {n : ℕ} {β : Type*} [LinearOrder β] (f : Fin n → β)
    (p q : Fin n) : (idxOfSortVec f)[p] = (idxOfSortVec f)[q] ↔ f p = f q := by
  rw [idxOfSortVec_getElem, idxOfSortVec_getElem]
  exact List.idxOf_inj ((Cslib.ForMathlib.List.mem_foldr_insertSortedUnique _ _).mpr
    (Vector.mem_toList_iff.mpr (Vector.mem_ofFn.mpr ⟨p, rfl⟩)))

private theorem idxOfSortVec_lt_card {n : ℕ} {β : Type*} [LinearOrder β] (f : Fin n → β)
    (q : Fin n) : (idxOfSortVec f)[q] < (Finset.univ.image f).card := by
  rw [idxOfSortVec_getElem]
  have hmem : f q ∈ (Vector.ofFn f).toList.foldr List.insertSortedUnique [] :=
    (Cslib.ForMathlib.List.mem_foldr_insertSortedUnique _ _).mpr
      (Vector.mem_toList_iff.mpr (Vector.mem_ofFn.mpr ⟨q, rfl⟩))
  have hlt := List.idxOf_lt_length_of_mem hmem
  rwa [length_foldr_insertSortedUnique_toList_ofFn] at hlt

/-- The entries of `idxOfSortVec f` cover the contiguous range `0, ..., card - 1`. -/
theorem image_idxOfSortVec {n : ℕ} {β : Type*} [LinearOrder β] (f : Fin n → β) :
    Finset.univ.image (idxOfSortVec f).get = Finset.range (Finset.univ.image f).card := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    exact idxOfSortVec_lt_card f q
  · intro hk
    let sorted := (Vector.ofFn f).toList.foldr List.insertSortedUnique []
    have hk' : k < sorted.length := by rwa [length_foldr_insertSortedUnique_toList_ofFn]
    have hmem : sorted[k]'hk' ∈ (Vector.ofFn f).toList :=
      (Cslib.ForMathlib.List.mem_foldr_insertSortedUnique _ _).mp (List.getElem_mem hk')
    obtain ⟨q, hq⟩ := Vector.mem_ofFn.mp (Vector.mem_toList_iff.mp hmem)
    refine ⟨q, ?_⟩
    change (idxOfSortVec f)[q] = k
    rw [idxOfSortVec_getElem, hq]
    exact (Cslib.ForMathlib.List.nodup_foldr_insertSortedUnique _).idxOf_getElem k hk'

/-- The block count of `idxOfSortVec f` equals the number of distinct values of `f`. -/
@[scoped grind =]
theorem blockCount_idxOfSortVec {n : ℕ} {β : Type*} [LinearOrder β] (f : Fin n → β) :
    blockCount (idxOfSortVec f).get = (Finset.univ.image f).card := by
  rw [blockCount, image_idxOfSortVec, Finset.card_range]

end Partitions

/-! ### 2. Computable BFS reachable-state pruning -/

section Reachable

variable {State α : Type*} [Fintype State] [DecidableEq State] [FinEnum α]

/-- Computable duplicate-free list of all states reachable from `M.start`, starting at index `0`
with `M.start`, computed via `Cslib.Reachability.worklistBFS`. Requires only
`[Fintype State] [DecidableEq State] [FinEnum α]`. -/
@[expose] def reachableList (M : DA.FinAcc State α) : List State :=
  Cslib.Reachability.worklistBFS (fun q => (FinEnum.toList α).map (M.tr q))
    (Fintype.card State) [M.start] [M.start]

/-- `M.reachableList` has no duplicate states. -/
theorem nodup_reachableList (M : DA.FinAcc State α) : M.reachableList.Nodup :=
  Cslib.Reachability.nodup_worklistBFS (fun q => (FinEnum.toList α).map (M.tr q))
    (Fintype.card State) [M.start] (List.nodup_singleton M.start)

/-- The start state is the initial element of `M.reachableList`. -/
theorem start_mem_reachableList (M : DA.FinAcc State α) : M.start ∈ M.reachableList :=
  Cslib.Reachability.subset_worklistBFS (fun q => (FinEnum.toList α).map (M.tr q))
    (Fintype.card State) [M.start] [M.start] (List.mem_singleton_self M.start)

/-- `M.reachableList` always contains at least `M.start`. -/
theorem one_le_length_reachableList (M : DA.FinAcc State α) : 1 ≤ M.reachableList.length :=
  (Cslib.Reachability.prefix_worklistBFS (fun q => (FinEnum.toList α).map (M.tr q))
    (Fintype.card State) [M.start] [M.start]).length_le

scoped grind_pattern one_le_length_reachableList => M.reachableList.length

/-- `M.reachableList` has length at most `Fintype.card State`. -/
theorem length_reachableList_le_card (M : DA.FinAcc State α) :
    M.reachableList.length ≤ Fintype.card State := by
  rw [← List.toFinset_card_of_nodup M.nodup_reachableList]
  exact Finset.card_le_univ _

scoped grind_pattern length_reachableList_le_card => M.reachableList.length

/-- Index `0` of `M.reachableList` is `M.start`. -/
@[simp, scoped grind =]
theorem getElem_zero_reachableList (M : DA.FinAcc State α) :
    M.reachableList[0]'(M.one_le_length_reachableList) = M.start := by
  obtain ⟨t, ht⟩ := Cslib.Reachability.prefix_worklistBFS
    (fun q => (FinEnum.toList α).map (M.tr q)) (Fintype.card State) [M.start] [M.start]
  have hcons : M.reachableList = M.start :: t := ht.symm
  simp only [hcons, List.getElem_cons_zero]

omit [Fintype State] [DecidableEq State] in
private theorem reflTransGen_tr_iff_exists_mtr (M : DA.FinAcc State α) (s q : State) :
    Relation.ReflTransGen (fun a b => b ∈ (FinEnum.toList α).map (M.tr a)) s q ↔
      ∃ w : List α, M.mtr s w = q := by
  have hrel : (fun a b => b ∈ (FinEnum.toList α).map (M.tr a)) =
      M.toDA.toFLTS.toLTS.UnlabelledTr := by
    ext a b
    simp only [List.mem_map, FinEnum.mem_toList, true_and, LTS.UnlabelledTr, FLTS.toLTS]
  rw [hrel, LTS.reflTransGen_unlabelledTr_iff]
  exact exists_congr fun _ => FLTS.toLTS_mtr

private theorem mem_reachableList_iff_exists_mtr (M : DA.FinAcc State α) (q : State) :
    q ∈ M.reachableList ↔ ∃ w : List α, M.mtr M.start w = q := by
  have hdedup : ([M.start] : List State).dedup = [M.start] :=
    (List.nodup_singleton M.start).dedup
  change q ∈ Cslib.Reachability.worklistBFS (fun s => (FinEnum.toList α).map (M.tr s))
    (Fintype.card State) [M.start] [M.start] ↔ _
  rw [← hdedup, Cslib.Reachability.mem_worklistBFS_iff _ [M.start] le_rfl]
  simp only [List.mem_singleton, exists_eq_left, reflTransGen_tr_iff_exists_mtr]

/-- `M.reachableList` is closed under single-letter transitions. -/
theorem tr_mem_reachableList (M : DA.FinAcc State α) {q : State} (hq : q ∈ M.reachableList)
    (a : α) : M.tr q a ∈ M.reachableList := by
  obtain ⟨w, rfl⟩ := (M.mem_reachableList_iff_exists_mtr q).mp hq
  exact (M.mem_reachableList_iff_exists_mtr _).mpr ⟨w ++ [a], FLTS.mtr_concat_eq⟩

/-- `M.reachableList` is closed under word transitions. -/
theorem mtr_mem_reachableList (M : DA.FinAcc State α) {q : State} (hq : q ∈ M.reachableList)
    (w : List α) : M.mtr q w ∈ M.reachableList := by
  induction w generalizing q with
  | nil => exact hq
  | cons a w ih => exact ih (M.tr_mem_reachableList hq a)

/-- `M.reachableList` enumerates exactly the states in CSLib's `M.toDA.reachable` set. -/
theorem mem_reachableList_iff_mem_reachable {State : Type} [Fintype State] [DecidableEq State]
    (M : DA.FinAcc State α) (q : State) : q ∈ M.reachableList ↔ q ∈ M.toDA.reachable :=
  M.mem_reachableList_iff_exists_mtr q

/-- Index of a reachable state `q` inside `M.reachableList`. -/
@[expose, macro_inline] def reachableIndex (M : DA.FinAcc State α) (q : State)
    (hq : q ∈ M.reachableList) : Fin M.reachableList.length :=
  ⟨M.reachableList.idxOf q, List.idxOf_lt_length_of_mem hq⟩

/-- Looking up `M.reachableIndex q hq` in `M.reachableList` recovers `q`. -/
@[simp, scoped grind =]
theorem getElem_reachableList_reachableIndex (M : DA.FinAcc State α) (q : State)
    (hq : q ∈ M.reachableList) : M.reachableList[(M.reachableIndex q hq).val] = q :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem hq)

/-- Indexing the `i`-th state of `M.reachableList` recovers `i`. -/
@[simp, scoped grind =]
theorem reachableIndex_getElem_reachableList (M : DA.FinAcc State α)
    (i : Fin M.reachableList.length) :
    M.reachableIndex M.reachableList[i.val] (List.getElem_mem i.isLt) = i :=
  Fin.ext (M.nodup_reachableList.idxOf_getElem i.val i.isLt)

/-- Accessible DFA obtained by restricting `M` to its reachable states indexed by
`Fin M.reachableList.length`. Computes `M.reachableList` and its array view once outside the
transition closure so lookups reuse the cached traversal. -/
@[expose, macro_inline] def reachableFinDA (M : DA.FinAcc State α) :
    DA.FinAcc (Fin M.reachableList.length) α :=
  let states := M.reachableList
  let arr := states.toArray
  { tr := fun i a =>
      have hi : i.val < arr.size := by simpa only [arr, List.size_toArray] using i.isLt
      have hmem : M.tr arr[i.val] a ∈ states := by
        simpa only [arr, List.getElem_toArray] using
          M.tr_mem_reachableList (List.getElem_mem i.isLt) a
      ⟨states.idxOf (M.tr arr[i.val] a), List.idxOf_lt_length_of_mem hmem⟩
    start := ⟨0, M.one_le_length_reachableList⟩
    accept := { i | M.reachableList[i.val] ∈ M.accept } }

/-- Computable acceptance predicate for `M.reachableFinDA`, caching the visited state array
outside per-state lookups at each call site. -/
@[macro_inline]
instance instDecidablePredMemAcceptReachableFinDA (M : DA.FinAcc State α)
    [DecidablePred (· ∈ M.accept)] : DecidablePred (· ∈ M.reachableFinDA.accept) :=
  let states := M.reachableList
  let arr := states.toArray
  fun i =>
    have hi : i.val < arr.size := by simpa only [arr, List.size_toArray] using i.isLt
    decidable_of_iff (arr[i.val] ∈ M.accept) (by
      change arr[i.val] ∈ M.accept ↔ M.reachableList[i.val] ∈ M.accept
      simp only [arr, states, List.getElem_toArray])

/-- Running `M.reachableFinDA` intertwines with running `M` via `M.reachableList`. -/
@[simp, scoped grind =]
theorem getElem_reachableList_mtr_reachableFinDA (M : DA.FinAcc State α)
    (i : Fin M.reachableList.length) (w : List α) :
    M.reachableList[(M.reachableFinDA.mtr i w).val] = M.mtr M.reachableList[i.val] w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    change M.reachableList[(M.reachableFinDA.mtr (M.reachableFinDA.tr i a) w).val] =
      M.mtr (M.tr M.reachableList[i.val] a) w
    rw [ih]
    simp only [reachableFinDA, List.getElem_idxOf, List.getElem_toArray]

/-- Restricting `M` to `M.reachableFinDA` preserves the accepted language. -/
@[simp, scoped grind =]
theorem language_reachableFinDA (M : DA.FinAcc State α) :
    Acceptor.language M.reachableFinDA = Acceptor.language M := by
  ext w
  change M.reachableList[(M.reachableFinDA.mtr M.reachableFinDA.start w).val] ∈ M.accept ↔
    M.mtr M.start w ∈ M.accept
  rw [getElem_reachableList_mtr_reachableFinDA]
  change M.mtr (M.reachableList[0]'(M.one_le_length_reachableList)) w ∈ M.accept ↔
    M.mtr M.start w ∈ M.accept
  rw [getElem_zero_reachableList]

/-- Every state of `M.reachableFinDA` is reachable from its start state. -/
theorem reachable_reachableFinDA (M : DA.FinAcc State α) (i : Fin M.reachableList.length) :
    ∃ w : List α, M.reachableFinDA.mtr M.reachableFinDA.start w = i := by
  obtain ⟨w, hw⟩ := (M.mem_reachableList_iff_exists_mtr _).mp (List.getElem_mem i.isLt)
  refine ⟨w, Fin.ext ?_⟩
  have hget : M.reachableList[(M.reachableFinDA.mtr M.reachableFinDA.start w).val] =
      M.reachableList[i.val] := by
    rw [getElem_reachableList_mtr_reachableFinDA]
    change M.mtr (M.reachableList[0]'(M.one_le_length_reachableList)) w = M.reachableList[i.val]
    rw [getElem_zero_reachableList, hw]
  exact (M.nodup_reachableList.getElem_inj_iff).mp hget

end Reachable

/-! ### 3. Materialized `Vector`-backed Moore partition refinement -/

section MooreRefinement

variable {n : ℕ} {α : Type*}

/-- Round-0 Moore partition separating accepting and rejecting states with contiguous block
indices `0, ..., b - 1` (`b ≤ 2`). -/
@[expose] def initPartitionVec (D : DA.FinAcc (Fin n) α) [DecidablePred (· ∈ D.accept)] :
    Vector ℕ n :=
  idxOfSortVec fun i : Fin n => if i ∈ D.accept then (1 : ℕ) else 0

/-- Successor-block signature `(v[i], v[D.tr i a₁], ..., v[D.tr i aₖ])` for Moore refinement
(following [BassinoDavidNicaud2009, Sections 2.2-2.3]). -/
@[expose] def mooreSignatureVec [FinEnum α] (D : DA.FinAcc (Fin n) α) (v : Vector ℕ n)
    (i : Fin n) : List ℕ :=
  v[i] :: (FinEnum.toList α).map fun a => v[D.tr i a]

/-- One Moore partition-refinement step sorting successor-block signatures lexicographically
into contiguous block numbers `0, ..., m - 1` stored in a materialized `Vector ℕ n`. -/
@[expose] def refinePartitionVec [FinEnum α] (D : DA.FinAcc (Fin n) α) (v : Vector ℕ n) :
    Vector ℕ n :=
  idxOfSortVec (D.mooreSignatureVec v)

/-- Materialized `k`-th round Moore partition vector on `Fin n`. -/
@[expose] def mooreRoundVec [FinEnum α] (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] : ℕ → Vector ℕ n
  | 0 => D.initPartitionVec
  | k + 1 => D.refinePartitionVec (D.mooreRoundVec k)

/-- Round-0 Moore partition identifies two states iff they agree on acceptance. -/
theorem initPartitionVec_eq_iff (D : DA.FinAcc (Fin n) α) [DecidablePred (· ∈ D.accept)]
    (i j : Fin n) :
    D.initPartitionVec[i] = D.initPartitionVec[j] ↔ (i ∈ D.accept ↔ j ∈ D.accept) := by
  rw [initPartitionVec, idxOfSortVec_eq_iff]
  split_ifs <;> simp_all

/-- The initial Moore partition has at most `2` blocks (accepting vs. rejecting). -/
theorem blockCount_initPartitionVec_le_two (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] : blockCount D.initPartitionVec.get ≤ 2 := by
  rw [initPartitionVec, blockCount_idxOfSortVec]
  have hsub :
      (Finset.univ.image fun i : Fin n => if i ∈ D.accept then (1 : ℕ) else 0) ⊆ {0, 1} := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, or_true, true_or]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

scoped grind_pattern blockCount_initPartitionVec_le_two => blockCount D.initPartitionVec.get

variable [FinEnum α]

/-- One Moore refinement step identifies two states iff they share the current block and all
one-letter transitions land in matching current blocks. -/
theorem refinePartitionVec_eq_iff (D : DA.FinAcc (Fin n) α) (v : Vector ℕ n) (i j : Fin n) :
    (D.refinePartitionVec v)[i] = (D.refinePartitionVec v)[j] ↔
      v[i] = v[j] ∧ ∀ a : α, v[D.tr i a] = v[D.tr j a] := by
  simp only [refinePartitionVec, idxOfSortVec_eq_iff, mooreSignatureVec, List.cons.injEq,
    List.map_inj_left]
  refine and_congr Iff.rfl ⟨fun h a => h a (FinEnum.mem_toList a), fun h a _ => h a⟩

/-- One Moore refinement step refines the partition `Setoid.ker v.get`. -/
theorem ker_refinePartitionVec_le (D : DA.FinAcc (Fin n) α) (v : Vector ℕ n) :
    Setoid.ker (D.refinePartitionVec v).get ≤ Setoid.ker v.get :=
  fun i j h => ((D.refinePartitionVec_eq_iff v i j).mp h).1

/-- Every round of `mooreRoundVec` uses contiguous block numbers `0, ..., blockCount - 1`. -/
theorem image_mooreRoundVec (D : DA.FinAcc (Fin n) α) [DecidablePred (· ∈ D.accept)] (k : ℕ) :
    Finset.univ.image (D.mooreRoundVec k).get =
      Finset.range (blockCount (D.mooreRoundVec k).get) := by
  cases k with
  | zero =>
    change Finset.univ.image D.initPartitionVec.get =
      Finset.range (blockCount D.initPartitionVec.get)
    rw [initPartitionVec, image_idxOfSortVec, blockCount_idxOfSortVec]
  | succ k =>
    change Finset.univ.image (D.refinePartitionVec (D.mooreRoundVec k)).get =
      Finset.range (blockCount (D.refinePartitionVec (D.mooreRoundVec k)).get)
    rw [refinePartitionVec, image_idxOfSortVec, blockCount_idxOfSortVec]

/-- **Moore `k`-equivalence theorem** (following [Moore1956] and
[BassinoDavidNicaud2009, Sections 2.2--2.3, Proposition 2.1]): two states occupy the same block at
round `k` iff they agree on acceptance of all words of length at most `k`. -/
theorem mooreRoundVec_eq_iff (D : DA.FinAcc (Fin n) α) [DecidablePred (· ∈ D.accept)]
    (k : ℕ) (i j : Fin n) :
    (D.mooreRoundVec k)[i] = (D.mooreRoundVec k)[j] ↔
      ∀ w : List α, w.length ≤ k → (D.mtr i w ∈ D.accept ↔ D.mtr j w ∈ D.accept) := by
  induction k generalizing i j with
  | zero =>
    rw [mooreRoundVec, initPartitionVec_eq_iff]
    constructor
    · intro h w hw
      obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
      exact h
    · exact fun h => h [] (Nat.zero_le 0)
  | succ k ih =>
    rw [mooreRoundVec, refinePartitionVec_eq_iff, ih]
    constructor
    · rintro ⟨hcur, hnext⟩ w hw
      cases w with
      | nil => exact hcur [] (Nat.zero_le k)
      | cons a w =>
        exact (ih (D.tr i a) (D.tr j a)).mp (hnext a) w (Nat.le_of_succ_le_succ hw)
    · intro hall
      refine ⟨fun w hw => hall w (Nat.le_succ_of_le hw), fun a => ?_⟩
      exact (ih (D.tr i a) (D.tr j a)).mpr fun w hw => hall (a :: w) (Nat.succ_le_succ hw)

private theorem ker_refinePartitionVec_congr (D : DA.FinAcc (Fin n) α) {v₁ v₂ : Vector ℕ n}
    (h : Setoid.ker v₁.get = Setoid.ker v₂.get) :
    Setoid.ker (D.refinePartitionVec v₁).get = Setoid.ker (D.refinePartitionVec v₂).get := by
  have hiff : ∀ i j : Fin n, v₁[i] = v₁[j] ↔ v₂[i] = v₂[j] :=
    fun i j => Setoid.ext_iff.mp h i j
  ext i j
  change (D.refinePartitionVec v₁)[i] = (D.refinePartitionVec v₁)[j] ↔
    (D.refinePartitionVec v₂)[i] = (D.refinePartitionVec v₂)[j]
  rw [refinePartitionVec_eq_iff, refinePartitionVec_eq_iff]
  exact and_congr (hiff i j) (forall_congr' fun a => hiff (D.tr i a) (D.tr j a))

/-- **Fixed-point propagation** (following [BassinoDavidNicaud2009, Sections 2.2-2.3]): once two
consecutive Moore rounds induce the same partition, every later round induces that same
partition. -/
theorem ker_mooreRoundVec_eq_of_le (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] {k j : ℕ}
    (hstab : Setoid.ker (D.mooreRoundVec (k + 1)).get = Setoid.ker (D.mooreRoundVec k).get)
    (hkj : k ≤ j) :
    Setoid.ker (D.mooreRoundVec j).get = Setoid.ker (D.mooreRoundVec k).get :=
  (Nat.le_induction
    (motive := fun r _ =>
      Setoid.ker (D.mooreRoundVec r).get = Setoid.ker (D.mooreRoundVec k).get ∧
        Setoid.ker (D.mooreRoundVec (r + 1)).get = Setoid.ker (D.mooreRoundVec r).get)
    ⟨rfl, hstab⟩
    (fun _ _ ⟨h1, h2⟩ => ⟨h2.trans h1, D.ker_refinePartitionVec_congr h2⟩)
    j hkj).1

/-- Once Moore's partition stabilizes at round `k`, it agrees with full Myhill-Nerode
behavioral equivalence over all words. -/
theorem mooreRoundVec_eq_iff_all_words_of_stabilizes (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] {k : ℕ}
    (hstab : Setoid.ker (D.mooreRoundVec (k + 1)).get = Setoid.ker (D.mooreRoundVec k).get)
    (i j : Fin n) :
    (D.mooreRoundVec k)[i] = (D.mooreRoundVec k)[j] ↔
      ∀ w : List α, D.mtr i w ∈ D.accept ↔ D.mtr j w ∈ D.accept := by
  constructor
  · intro hij w
    have hsame := D.ker_mooreRoundVec_eq_of_le hstab (le_max_left k w.length)
    have hmax : (D.mooreRoundVec (max k w.length))[i] = (D.mooreRoundVec (max k w.length))[j] :=
      (Setoid.ext_iff.mp hsame i j).mpr hij
    exact (D.mooreRoundVec_eq_iff (max k w.length) i j).mp hmax w (le_max_right k w.length)
  · intro hall
    exact (D.mooreRoundVec_eq_iff k i j).mpr fun w _ => hall w

/-- When all states share the same acceptance status (`blockCount = 1`), Moore's partition
stabilizes immediately at round `0` (zero strict refinements). -/
theorem ker_mooreRoundVec_one_eq_zero_of_blockCount_eq_one (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] (hb : blockCount D.initPartitionVec.get = 1) :
    Setoid.ker (D.mooreRoundVec 1).get = Setoid.ker (D.mooreRoundVec 0).get := by
  have hall : ∀ i j : Fin n, D.initPartitionVec[i] = D.initPartitionVec[j] := fun i j =>
    Finset.card_le_one.mp hb.le
      _ (Finset.mem_image_of_mem D.initPartitionVec.get (Finset.mem_univ i))
      _ (Finset.mem_image_of_mem D.initPartitionVec.get (Finset.mem_univ j))
  ext i j
  change (D.refinePartitionVec D.initPartitionVec)[i] =
      (D.refinePartitionVec D.initPartitionVec)[j] ↔
    D.initPartitionVec[i] = D.initPartitionVec[j]
  rw [refinePartitionVec_eq_iff]
  exact ⟨fun h => h.1, fun _ => ⟨hall i j, fun a => hall (D.tr i a) (D.tr j a)⟩⟩

/-- **Unified `n - b` stabilization theorem**: Moore's refinement stabilizes by round
`n - b`, where `b = blockCount D.initPartitionVec.get ≤ 2`. -/
theorem mooreRoundVec_stabilizes_at_sub (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] :
    Setoid.ker (D.mooreRoundVec (n - blockCount D.initPartitionVec.get + 1)).get =
      Setoid.ker (D.mooreRoundVec (n - blockCount D.initPartitionVec.get)).get := by
  have hN : Nat.card (Fin n) -
      Cslib.SetPartition.blocks (Setoid.ker (D.mooreRoundVec 0).get) =
      n - blockCount D.initPartitionVec.get := by
    rw [Nat.card_fin, mooreRoundVec, ← blockCount_eq_blocks_ker]
  have h := Cslib.SetPartition.eq_of_antitone_step
    (fun k => Setoid.ker (D.mooreRoundVec k).get)
    (fun k => D.ker_refinePartitionVec_le (D.mooreRoundVec k))
    (fun _ hk => D.ker_refinePartitionVec_congr hk)
    (m := n - blockCount D.initPartitionVec.get + 1) (by omega)
  rwa [hN] at h

/-- **Classical `n - 2` stabilization bound** (following
[BassinoDavidNicaud2009, Sections 2.2-2.3]): Moore's refinement stabilizes by round `n - 2` for
every `n : ℕ`. -/
theorem mooreRoundVec_stabilizes_at_sub_two (D : DA.FinAcc (Fin n) α)
    [DecidablePred (· ∈ D.accept)] :
    Setoid.ker (D.mooreRoundVec (n - 2 + 1)).get =
      Setoid.ker (D.mooreRoundVec (n - 2)).get := by
  have hb2 := D.blockCount_initPartitionVec_le_two
  rcases Nat.le_succ_iff.mp hb2 with hb1 | hb2eq
  · rcases Nat.le_succ_iff.mp hb1 with hb0 | hb1eq
    · have hstab := D.mooreRoundVec_stabilizes_at_sub
      have hn0 : n = 0 := by
        by_contra hne
        have hpos : 0 < blockCount D.initPartitionVec.get :=
          Finset.card_pos.mpr
            ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hne⟩)⟩
        omega
      subst hn0
      simpa only [Nat.zero_sub] using hstab
    · have h0 := D.ker_mooreRoundVec_one_eq_zero_of_blockCount_eq_one hb1eq
      exact (D.ker_mooreRoundVec_eq_of_le h0 (Nat.zero_le (n - 2 + 1))).trans
        (D.ker_mooreRoundVec_eq_of_le h0 (Nat.zero_le (n - 2))).symm
  · simpa only [hb2eq] using D.mooreRoundVec_stabilizes_at_sub

end MooreRefinement

/-! ### 4. Early-terminating refinement trace without a semantic oracle -/

section TraceLoop

variable {n : ℕ} {State α : Type*} [FinEnum α]

section TraceFin

variable (D : DA.FinAcc (Fin n) α) [DecidablePred (· ∈ D.accept)]

-- Canonical reverse trace `[mooreRoundVec k, ..., mooreRoundVec 0]` of length `k + 1`.
private def mooreRoundTrace : ℕ → List (Vector ℕ n)
  | 0 => [D.initPartitionVec]
  | k + 1 => D.mooreRoundVec (k + 1) :: mooreRoundTrace k

/-- Computable early-terminating reverse trace of Moore partition vectors for `D`, halting as
soon as `blockCount` stops growing. -/
@[expose] def mooreTrace : List (Vector ℕ n) :=
  let v₀ := D.initPartitionVec
  (Nat.rec (motive := fun _ => Vector ℕ n → List (Vector ℕ n) → List (Vector ℕ n))
    (fun _ acc => acc)
    (fun _ ih cur acc =>
      let next := D.refinePartitionVec cur
      if blockCount next.get = blockCount cur.get then acc
      else ih next (next :: acc))
    (n - blockCount v₀.get)) v₀ [v₀]

-- Private tail-recursive early-exit loop backing `mooreTraceImpl`.
omit [DecidablePred (· ∈ D.accept)] in
private def mooreTraceLoop :
    ℕ → Vector ℕ n → ℕ → List (Vector ℕ n) → List (Vector ℕ n)
  | 0, _, _, acc => acc
  | fuel + 1, cur, curCount, acc =>
    let next := D.refinePartitionVec cur
    let nextCount := blockCount next.get
    if nextCount = curCount then acc
    else mooreTraceLoop fuel next nextCount (next :: acc)

/-- Tail-recursive early-exit compiler implementation of `mooreTrace`. -/
def mooreTraceImpl : List (Vector ℕ n) :=
  let v₀ := D.initPartitionVec
  let b₀ := blockCount v₀.get
  D.mooreTraceLoop (n - b₀) v₀ b₀ [v₀]

omit [DecidablePred (· ∈ D.accept)] in
private theorem mooreTraceLoop_eq (fuel : ℕ) (cur : Vector ℕ n) (curCount : ℕ)
    (hcnt : curCount = blockCount cur.get) (acc : List (Vector ℕ n)) :
    (Nat.rec (motive := fun _ => Vector ℕ n → List (Vector ℕ n) → List (Vector ℕ n))
      (fun _ acc => acc)
      (fun _ ih cur acc =>
        let next := D.refinePartitionVec cur
        if blockCount next.get = blockCount cur.get then acc
        else ih next (next :: acc))
      fuel) cur acc = D.mooreTraceLoop fuel cur curCount acc := by
  induction fuel generalizing cur curCount acc with
  | zero => rfl
  | succ fuel ih =>
    dsimp only [mooreTraceLoop]
    subst hcnt
    split_ifs
    · rfl
    · exact ih _ _ rfl _

omit [DecidablePred (· ∈ D.accept)] in
/-- Proved compiler replacement of `mooreTrace` by the tail-recursive early-exit
`mooreTraceImpl`. -/
@[csimp]
theorem mooreTrace_eq_mooreTraceImpl : @mooreTrace = @mooreTraceImpl := by
  funext n α _ D _
  exact D.mooreTraceLoop_eq _ _ _ rfl _

/-- Stabilized partition vector returned by the early-terminating Moore refinement loop. -/
@[expose] def mooreFinalVec : Vector ℕ n :=
  D.mooreTrace.headD D.initPartitionVec

/-- Exact number of strict refinement rounds executed by `D.mooreTrace`. -/
@[expose] def mooreRounds : ℕ :=
  D.mooreTrace.length - 1

@[local simp]
private theorem length_mooreRoundTrace (k : ℕ) : (D.mooreRoundTrace k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [mooreRoundTrace, List.length_cons, ih]

@[local simp]
private theorem headD_mooreRoundTrace (k : ℕ) (d : Vector ℕ n) :
    (D.mooreRoundTrace k).headD d = D.mooreRoundVec k := by
  cases k <;> rfl

private theorem mooreTrace_rec_spec (fuel k : ℕ)
    (hfuel : n - blockCount D.initPartitionVec.get ≤ k + fuel)
    (hstrict : ∀ j < k, blockCount (D.mooreRoundVec j).get <
      blockCount (D.mooreRoundVec (j + 1)).get) :
    ∃ r, k ≤ r ∧ r ≤ k + fuel ∧
      (Nat.rec (motive := fun _ => Vector ℕ n → List (Vector ℕ n) → List (Vector ℕ n))
        (fun _ acc => acc)
        (fun _ ih cur acc =>
          let next := D.refinePartitionVec cur
          if blockCount next.get = blockCount cur.get then acc
          else ih next (next :: acc))
        fuel) (D.mooreRoundVec k) (D.mooreRoundTrace k) = D.mooreRoundTrace r ∧
      (∀ j < r, blockCount (D.mooreRoundVec j).get <
        blockCount (D.mooreRoundVec (j + 1)).get) ∧
      Setoid.ker (D.mooreRoundVec (r + 1)).get = Setoid.ker (D.mooreRoundVec r).get := by
  induction fuel generalizing k with
  | zero =>
    have hstab := D.mooreRoundVec_stabilizes_at_sub
    have h1 := D.ker_mooreRoundVec_eq_of_le hstab
      (show n - blockCount D.initPartitionVec.get ≤ k by omega)
    have h2 := D.ker_mooreRoundVec_eq_of_le hstab
      (show n - blockCount D.initPartitionVec.get ≤ k + 1 by omega)
    exact ⟨k, le_rfl, Nat.le_add_right k 0, rfl, hstrict, h2.trans h1.symm⟩
  | succ fuel ih =>
    dsimp only
    split_ifs with hcard
    · have hsame : Setoid.ker (D.mooreRoundVec (k + 1)).get = Setoid.ker (D.mooreRoundVec k).get :=
        Cslib.SetPartition.eq_of_le_of_blocks_eq (D.ker_refinePartitionVec_le (D.mooreRoundVec k))
          (by simpa only [← blockCount_eq_blocks_ker, mooreRoundVec] using hcard)
      exact ⟨k, le_rfl, Nat.le_add_right k (fuel + 1), rfl, hstrict, hsame⟩
    · have hlt : blockCount (D.mooreRoundVec k).get <
          blockCount (D.mooreRoundVec (k + 1)).get := by
        have hle : blockCount (D.mooreRoundVec k).get ≤
            blockCount (D.refinePartitionVec (D.mooreRoundVec k)).get := by
          rw [blockCount_eq_blocks_ker, blockCount_eq_blocks_ker]
          exact Cslib.SetPartition.blocks_le_of_le (D.ker_refinePartitionVec_le (D.mooreRoundVec k))
        change blockCount (D.mooreRoundVec k).get <
          blockCount (D.refinePartitionVec (D.mooreRoundVec k)).get
        omega
      have hstrict' : ∀ j < k + 1, blockCount (D.mooreRoundVec j).get <
          blockCount (D.mooreRoundVec (j + 1)).get := fun j hj =>
        (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hstrict j) fun h => h ▸ hlt
      obtain ⟨r, hkr, hrle, htrace, hstr, hstab⟩ := ih (k + 1) (by omega) hstrict'
      exact ⟨r, by omega, by omega, htrace, hstr, hstab⟩

private theorem mooreTrace_spec :
    D.mooreTrace = D.mooreRoundTrace D.mooreRounds ∧
      D.mooreRounds ≤ n - blockCount D.initPartitionVec.get ∧
      (∀ j < D.mooreRounds, blockCount (D.mooreRoundVec j).get <
        blockCount (D.mooreRoundVec (j + 1)).get) ∧
      Setoid.ker (D.mooreRoundVec (D.mooreRounds + 1)).get =
        Setoid.ker (D.mooreRoundVec D.mooreRounds).get := by
  obtain ⟨r, -, hrle, htrace, hstr, hstab⟩ :=
    D.mooreTrace_rec_spec (n - blockCount D.initPartitionVec.get) 0 (by omega)
      (fun j hj => absurd hj (Nat.not_lt_zero j))
  change D.mooreTrace = D.mooreRoundTrace r at htrace
  have hr : D.mooreRounds = r := by
    rw [mooreRounds, htrace, length_mooreRoundTrace, Nat.add_sub_cancel]
  rw [hr]
  exact ⟨htrace, by omega, hstr, hstab⟩

-- `D.mooreTrace` equals the canonical reverse trace of `D.mooreRounds` rounds.
private theorem mooreTrace_eq_roundTrace : D.mooreTrace = D.mooreRoundTrace D.mooreRounds :=
  D.mooreTrace_spec.1

/-- `D.mooreFinalVec` equals `D.mooreRoundVec D.mooreRounds`. -/
@[scoped grind =]
theorem mooreFinalVec_eq_mooreRoundVec : D.mooreFinalVec = D.mooreRoundVec D.mooreRounds := by
  simp only [mooreFinalVec, mooreTrace_eq_roundTrace, headD_mooreRoundTrace]

/-- The early-terminating loop performs at most `n - b` strict refinements. -/
theorem mooreRounds_le_sub : D.mooreRounds ≤ n - blockCount D.initPartitionVec.get :=
  D.mooreTrace_spec.2.1

scoped grind_pattern mooreRounds_le_sub => D.mooreRounds

/-- Every round prior to `D.mooreRounds` strictly increases the number of blocks. -/
theorem mooreRounds_strict {k : ℕ} (hk : k < D.mooreRounds) :
    blockCount (D.mooreRoundVec k).get < blockCount (D.mooreRoundVec (k + 1)).get :=
  D.mooreTrace_spec.2.2.1 k hk

/-- Moore's partition stabilizes at `D.mooreRounds`. -/
theorem mooreRounds_stabilizes :
    Setoid.ker (D.mooreRoundVec (D.mooreRounds + 1)).get =
      Setoid.ker (D.mooreRoundVec D.mooreRounds).get :=
  D.mooreTrace_spec.2.2.2

/-- `D.mooreRounds` is the least round at which Moore's partition stabilizes. -/
theorem mooreRounds_minimal {k : ℕ}
    (hstab : Setoid.ker (D.mooreRoundVec (k + 1)).get = Setoid.ker (D.mooreRoundVec k).get) :
    D.mooreRounds ≤ k := by
  by_contra hlt
  have hstrict := D.mooreRounds_strict (Nat.lt_of_not_ge hlt)
  rw [blockCount_eq_blocks_ker, blockCount_eq_blocks_ker, hstab] at hstrict
  exact lt_irrefl _ hstrict

/-- `D.mooreFinalVec` uses contiguous block numbers `0, ..., blockCount - 1`. -/
theorem image_mooreFinalVec :
    Finset.univ.image D.mooreFinalVec.get = Finset.range (blockCount D.mooreFinalVec.get) := by
  rw [mooreFinalVec_eq_mooreRoundVec]
  exact D.image_mooreRoundVec D.mooreRounds

/-- Every block index in `D.mooreFinalVec` is strictly less than
`blockCount D.mooreFinalVec.get`. -/
theorem mooreFinalVec_lt_blockCount (i : Fin n) :
    D.mooreFinalVec[i] < blockCount D.mooreFinalVec.get := by
  have hmem : D.mooreFinalVec[i] ∈ Finset.univ.image D.mooreFinalVec.get :=
    Finset.mem_image_of_mem D.mooreFinalVec.get (Finset.mem_univ i)
  rw [image_mooreFinalVec] at hmem
  exact Finset.mem_range.mp hmem

scoped grind_pattern mooreFinalVec_lt_blockCount => D.mooreFinalVec[i]

/-- Two states of `D` have the same final Moore block iff they are behaviorally equivalent over
all input words. -/
theorem mooreFinalVec_eq_iff (i j : Fin n) :
    D.mooreFinalVec[i] = D.mooreFinalVec[j] ↔
      ∀ w : List α, D.mtr i w ∈ D.accept ↔ D.mtr j w ∈ D.accept := by
  rw [mooreFinalVec_eq_mooreRoundVec]
  exact D.mooreRoundVec_eq_iff_all_words_of_stabilizes D.mooreRounds_stabilizes i j

end TraceFin

variable [Fintype State] [DecidableEq State]

/-- Initial number of nonempty blocks (`1` or `2`) among the reachable states of `M`. -/
@[expose] def mooreInitialBlocks (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)] : ℕ :=
  blockCount M.reachableFinDA.initPartitionVec.get

/-- Exact number of strict Moore refinement rounds executed on the reachable states of `M`. -/
@[expose] def mooreStrictRefinements (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)] : ℕ :=
  M.reachableFinDA.mooreRounds

/-- Final Moore block identifier assigned to a reachable state of `M`. -/
@[expose] def mooreFinalPartition (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    (q : State) (hq : q ∈ M.reachableList) : ℕ :=
  M.reachableFinDA.mooreFinalVec[M.reachableIndex q hq]

/-- **Strict-refinement bound on reachable states**: the early-terminating Moore loop performs at
most `M.reachableList.length - M.mooreInitialBlocks` strict refinement rounds (counting strictly
refining rounds only, excluding the terminal equality check). -/
theorem mooreStrictRefinements_le_sub (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)] :
    M.mooreStrictRefinements ≤ M.reachableList.length - M.mooreInitialBlocks :=
  M.reachableFinDA.mooreRounds_le_sub

scoped grind_pattern mooreStrictRefinements_le_sub => M.mooreStrictRefinements

/-- `M.mooreStrictRefinements` is the least round at which the reachable partition stabilizes. -/
theorem mooreStrictRefinements_minimal (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    {k : ℕ}
    (hstab : Setoid.ker (M.reachableFinDA.mooreRoundVec (k + 1)).get =
      Setoid.ker (M.reachableFinDA.mooreRoundVec k).get) :
    M.mooreStrictRefinements ≤ k :=
  M.reachableFinDA.mooreRounds_minimal hstab

/-- Two reachable states of `M` share the same final Moore block iff they accept the exact same
residual language. -/
theorem mooreFinalPartition_eq_iff (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    (p q : State) (hp : p ∈ M.reachableList) (hq : q ∈ M.reachableList) :
    M.mooreFinalPartition p hp = M.mooreFinalPartition q hq ↔
      ∀ w : List α, M.mtr p w ∈ M.accept ↔ M.mtr q w ∈ M.accept := by
  rw [mooreFinalPartition, mooreFinalPartition, M.reachableFinDA.mooreFinalVec_eq_iff]
  refine forall_congr' fun w => ?_
  change (M.reachableList[(M.reachableFinDA.mtr (M.reachableIndex p hp) w).val] ∈ M.accept ↔
      M.reachableList[(M.reachableFinDA.mtr (M.reachableIndex q hq) w).val] ∈ M.accept) ↔ _
  rw [getElem_reachableList_mtr_reachableFinDA, getElem_reachableList_mtr_reachableFinDA,
    getElem_reachableList_reachableIndex, getElem_reachableList_reachableIndex]

end TraceLoop

/-! ### 5. Shortest distinguishing words from the refinement trace -/

section DistinguishingWords

variable {State α : Type*}

/-- Word `w` distinguishes states `p` and `q` in `M` when one reaches an accepting state on `w`
and the other does not. -/
@[expose] def Distinguishes (M : DA.FinAcc State α) (p q : State) (w : List α) : Prop :=
  ¬ (M.mtr p w ∈ M.accept ↔ M.mtr q w ∈ M.accept)

variable [Fintype State] [DecidableEq State] [FinEnum α]

/-- Computable shortest distinguishing word between two reachable states of `M`, returning `none`
iff the states are Myhill-Nerode equivalent. Binds the prepared reachable DFA once so refinement,
endpoint indexing, and the per-letter scan all reuse a single traversal. -/
@[expose] def distinguishingWord (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    (p q : State) (hp : p ∈ M.reachableList) (hq : q ∈ M.reachableList) : Option (List α) :=
  let D := M.reachableFinDA
  (D.mooreTrace.foldr
    (fun hd acc =>
      (some hd, acc.1.elim
        (fun i j => if hd[i] = hd[j] then none else some [])
        (fun v i j =>
          if v[i] ≠ v[j] then acc.2 i j
          else
            ((FinEnum.toList α).find?
              (fun a => decide (v[D.tr i a] ≠ v[D.tr j a]))).bind
              fun a =>
                (acc.2 (D.tr i a) (D.tr j a)).map (a :: ·))))
    (none, fun _ _ => none)).2 (M.reachableIndex p hp) (M.reachableIndex q hq)

private theorem distinguishingWord_foldr_spec (M : DA.FinAcc State α)
    [DecidablePred (· ∈ M.accept)] (k : ℕ) :
    let res := (M.reachableFinDA.mooreRoundTrace k).foldr
      (fun hd acc =>
        (some hd, acc.1.elim
          (fun i j => if hd[i] = hd[j] then none else some [])
          (fun v i j =>
            if v[i] ≠ v[j] then acc.2 i j
            else
              ((FinEnum.toList α).find?
                (fun a => decide (v[M.reachableFinDA.tr i a] ≠ v[M.reachableFinDA.tr j a]))).bind
                fun a =>
                  (acc.2 (M.reachableFinDA.tr i a) (M.reachableFinDA.tr j a)).map (a :: ·))))
      (none, fun _ _ => none)
    res.1 = some (M.reachableFinDA.mooreRoundVec k) ∧
      (∀ i j, res.2 i j = none ↔
        (M.reachableFinDA.mooreRoundVec k)[i] = (M.reachableFinDA.mooreRoundVec k)[j]) ∧
      (∀ i j w, res.2 i j = some w →
        M.reachableFinDA.Distinguishes i j w ∧ w.length ≤ k ∧
          ∀ u : List α, M.reachableFinDA.Distinguishes i j u → w.length ≤ u.length) := by
  set D := M.reachableFinDA
  induction k with
  | zero =>
    refine ⟨rfl, fun i j => ?_, fun i j w hw => ?_⟩
    · dsimp only [mooreRoundTrace, mooreRoundVec, List.foldr_cons, List.foldr_nil, Option.elim_none]
      split_ifs <;> simp_all
    · dsimp only [mooreRoundTrace, List.foldr_cons, List.foldr_nil, Option.elim_none] at hw
      split_ifs at hw with heq
      cases hw
      exact ⟨by simpa only [Distinguishes, FLTS.mtr_nil_eq,
        ← M.reachableFinDA.initPartitionVec_eq_iff i j] using heq,
        Nat.zero_le 0, fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨hfst, hnone, hspec⟩ := ih
    refine ⟨rfl, fun i j => ?_, fun i j w hw => ?_⟩
    · dsimp only [mooreRoundTrace, List.foldr_cons]
      rw [hfst]
      dsimp only [Option.elim_some]
      split_ifs with hne
      · rw [hnone i j]
        exact ⟨fun heq => absurd heq hne,
          fun h => absurd (D.ker_refinePartitionVec_le (D.mooreRoundVec k) h) hne⟩
      · push Not at hne
        rw [mooreRoundVec, refinePartitionVec_eq_iff]
        cases hfind : (FinEnum.toList α).find?
            (fun a => decide ((D.mooreRoundVec k)[D.tr i a] ≠ (D.mooreRoundVec k)[D.tr j a])) with
        | none =>
          simp only [Option.bind_none, true_iff, hne, true_and]
          exact fun a => Classical.byContradiction fun hne' =>
            List.find?_eq_none.mp hfind a (FinEnum.mem_toList a) (decide_eq_true hne')
        | some a =>
          have hdec := List.find?_some hfind
          have hne_a : (D.mooreRoundVec k)[D.tr i a] ≠ (D.mooreRoundVec k)[D.tr j a] :=
            of_decide_eq_true hdec
          exact ⟨fun h => absurd (Option.map_eq_none_iff.mp h) (mt (hnone _ _).mp hne_a),
            fun ⟨_, hall⟩ => absurd (hall a) hne_a⟩
    · dsimp only [mooreRoundTrace, List.foldr_cons] at hw
      rw [hfst] at hw
      dsimp only [Option.elim_some] at hw
      split_ifs at hw with hne
      · obtain ⟨hdist, hlen, hmin⟩ := hspec i j w hw
        exact ⟨hdist, Nat.le_succ_of_le hlen, hmin⟩
      · push Not at hne
        cases hfind : (FinEnum.toList α).find?
            (fun a => decide ((D.mooreRoundVec k)[D.tr i a] ≠ (D.mooreRoundVec k)[D.tr j a])) with
        | none =>
          rw [hfind] at hw
          cases hw
        | some a =>
          rw [hfind] at hw
          obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
          obtain ⟨hdist', hlen', -⟩ := hspec (D.tr i a) (D.tr j a) w' hw'
          refine ⟨hdist', Nat.succ_le_succ hlen', fun u hu => ?_⟩
          have huk : k + 1 ≤ u.length := by
            by_contra hlt
            exact hu ((D.mooreRoundVec_eq_iff k i j).mp hne u
              (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)))
          simp only [List.length_cons]
          omega

/-- `M.distinguishingWord p q hp hq` returns `none` iff `p` and `q` have identical residual
languages. -/
theorem distinguishingWord_eq_none_iff (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    (p q : State) (hp : p ∈ M.reachableList) (hq : q ∈ M.reachableList) :
    M.distinguishingWord p q hp hq = none ↔
      ∀ w : List α, M.mtr p w ∈ M.accept ↔ M.mtr q w ∈ M.accept := by
  dsimp only [distinguishingWord]
  rw [M.reachableFinDA.mooreTrace_eq_roundTrace,
    (M.distinguishingWord_foldr_spec M.reachableFinDA.mooreRounds).2.1,
    ← M.reachableFinDA.mooreFinalVec_eq_mooreRoundVec]
  exact M.mooreFinalPartition_eq_iff p q hp hq

/-- **Optimality of `distinguishingWord`**: whenever `M.distinguishingWord p q hp hq = some w`,
`w` distinguishes `p` and `q` and has global minimum length among all distinguishing words. -/
theorem distinguishingWord_spec (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    {p q : State} {hp : p ∈ M.reachableList} {hq : q ∈ M.reachableList} {w : List α}
    (hw : M.distinguishingWord p q hp hq = some w) :
    M.Distinguishes p q w ∧ ∀ u : List α, M.Distinguishes p q u → w.length ≤ u.length := by
  dsimp only [distinguishingWord] at hw
  rw [M.reachableFinDA.mooreTrace_eq_roundTrace] at hw
  obtain ⟨hdist, -, hmin⟩ := (M.distinguishingWord_foldr_spec M.reachableFinDA.mooreRounds).2.2
    (M.reachableIndex p hp) (M.reachableIndex q hq) w hw
  have hiff : ∀ u : List α,
      M.reachableFinDA.Distinguishes (M.reachableIndex p hp) (M.reachableIndex q hq) u ↔
        M.Distinguishes p q u := fun u => by
    change ¬ (M.reachableList[(M.reachableFinDA.mtr (M.reachableIndex p hp) u).val] ∈ M.accept ↔
        M.reachableList[(M.reachableFinDA.mtr (M.reachableIndex q hq) u).val] ∈ M.accept) ↔
      ¬ (M.mtr p u ∈ M.accept ↔ M.mtr q u ∈ M.accept)
    rw [getElem_reachableList_mtr_reachableFinDA, getElem_reachableList_mtr_reachableFinDA,
      getElem_reachableList_reachableIndex, getElem_reachableList_reachableIndex]
  exact ⟨(hiff w).mp hdist, fun u hu => hmin u ((hiff u).mpr hu)⟩

/-- `M.distinguishingWord p q hp hq` returns `some []` iff `p` and `q` already differ in
acceptance (round 0). -/
theorem distinguishingWord_eq_some_nil_iff (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    (p q : State) (hp : p ∈ M.reachableList) (hq : q ∈ M.reachableList) :
    M.distinguishingWord p q hp hq = some [] ↔ ¬ (p ∈ M.accept ↔ q ∈ M.accept) := by
  constructor
  · intro hnil
    exact (M.distinguishingWord_spec hnil).1
  · intro hdiff
    have hne : M.distinguishingWord p q hp hq ≠ none :=
      fun hnone => hdiff ((M.distinguishingWord_eq_none_iff p q hp hq).mp hnone [])
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
    have hw0 : w = [] :=
      List.eq_nil_of_length_eq_zero (Nat.le_zero.mp ((M.distinguishingWord_spec hw).2 [] hdiff))
    rw [hw, hw0]

/-- Any shortest distinguishing word returned by `distinguishingWord` has length at most
`M.mooreStrictRefinements`. -/
theorem length_distinguishingWord_le_rounds (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    {p q : State} {hp : p ∈ M.reachableList} {hq : q ∈ M.reachableList} {w : List α}
    (hw : M.distinguishingWord p q hp hq = some w) :
    w.length ≤ M.mooreStrictRefinements := by
  dsimp only [distinguishingWord] at hw
  rw [M.reachableFinDA.mooreTrace_eq_roundTrace] at hw
  exact ((M.distinguishingWord_foldr_spec M.reachableFinDA.mooreRounds).2.2
    (M.reachableIndex p hp) (M.reachableIndex q hq) w hw).2.1

end DistinguishingWords

/-! ### 6. Computable quotient DFA, minimality, and Brzozowski bridge -/

section QuotientMinimization

variable {n : ℕ} {State α : Type*} [FinEnum α]

section QuotientFin

variable (D : DA.FinAcc (Fin n) α) [DecidablePred (· ∈ D.accept)]

/-- Every final block index `b < blockCount D.mooreFinalVec.get` is attained by some state in
`List.finRange n`. -/
theorem isSome_find?_mooreFinalVec (b : Fin (blockCount D.mooreFinalVec.get)) :
    ((List.finRange n).find? (fun i => decide (D.mooreFinalVec[i] = b.val))).isSome = true := by
  rw [List.find?_isSome]
  have hb : b.val ∈ Finset.univ.image D.mooreFinalVec.get := by
    rw [D.image_mooreFinalVec]
    exact Finset.mem_range.mpr b.isLt
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hb
  exact ⟨i, List.mem_finRange i, decide_eq_true hi⟩

/-- Computable canonical state representative of final Moore block `b`. -/
@[expose] def mooreBlockRep (b : Fin (blockCount D.mooreFinalVec.get)) : Fin n :=
  let finalVec := D.mooreFinalVec
  ((List.finRange n).find? (fun i => decide (finalVec[i] = b.val))).get
    (D.isSome_find?_mooreFinalVec b)

/-- The representative of final block `b` lies in block `b`. -/
@[simp, scoped grind =]
theorem mooreFinalVec_mooreBlockRep (b : Fin (blockCount D.mooreFinalVec.get)) :
    D.mooreFinalVec[(D.mooreBlockRep b).val] = b.val := by
  have hdec := List.find?_some (Option.some_get (D.isSome_find?_mooreFinalVec b)).symm
  exact of_decide_eq_true hdec

private theorem getElem_foldl_set_of_eq {k : ℕ} {β : Type*} (v : Vector ℕ n)
    (hv : ∀ i : Fin n, v[i] < k) (f : Fin n → β) (d : β) (b : Fin k)
    (hb : ∃ j : Fin n, v[j] = b.val) :
    ∃ j : Fin n, v[j] = b.val ∧
      (Fin.foldl n (fun acc i => acc.set v[i] (f i) (hv i)) (Vector.replicate k d))[b] = f j := by
  have hinv : ∀ (m : ℕ) (hm : m ≤ n),
      (∃ j : Fin n, j.val < m ∧ v[j] = b.val) →
      ∃ j : Fin n, v[j] = b.val ∧
        (Fin.foldl m (fun acc i => acc.set v[i.val] (f ⟨i.val, by omega⟩) (hv ⟨i.val, by omega⟩))
          (Vector.replicate k d))[b] = f j := by
    intro m
    induction m with
    | zero =>
      intro _ ⟨j, hj, _⟩
      exact absurd hj (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm ⟨j, hj, hvj⟩
      simp only [Fin.foldl_succ_last]
      by_cases hbi : v[m] = b.val
      · refine ⟨⟨m, hm⟩, hbi, ?_⟩
        simp only [Fin.val_last, Fin.getElem_fin, Vector.getElem_set, hbi, ↓reduceIte]
      · simp only [Fin.val_last, Fin.getElem_fin, Vector.getElem_set, hbi, ↓reduceIte]
        have hne : j.val ≠ m := fun h => hbi (h ▸ hvj)
        exact ih (Nat.le_of_succ_le hm) ⟨j, by omega, hvj⟩
  obtain ⟨j, hj⟩ := hb
  exact hinv n le_rfl ⟨j, j.isLt, hj⟩

/-- Computable quotient DFA on `Fin (blockCount D.mooreFinalVec.get)` for an indexed DFA `D`.
Precomputes the stabilized partition vector, one representative per quotient block, and the full
quotient transition table once so each transition performs a direct indexed lookup. -/
@[expose] def mooreQuotient : DA.FinAcc (Fin (blockCount D.mooreFinalVec.get)) α :=
  let finalVec := D.mooreFinalVec
  let k := blockCount finalVec.get
  let reps : Vector (Fin n) k :=
    Fin.foldl n (fun acc i => acc.set finalVec[i] i (D.mooreFinalVec_lt_blockCount i))
      (Vector.replicate k D.start)
  let toIdx := (FinEnum.equiv (α := α)).toFun
  let fromIdx := (FinEnum.equiv (α := α)).invFun
  let trTable : Vector (Vector (Fin k) (FinEnum.card α)) k :=
    Vector.ofFn fun b =>
      let rep := reps[b]
      Vector.ofFn fun idx =>
        ⟨finalVec[D.tr rep (fromIdx idx)], D.mooreFinalVec_lt_blockCount _⟩
  { tr := fun b a => trTable[b][toIdx a]
    start := ⟨finalVec[D.start], D.mooreFinalVec_lt_blockCount D.start⟩
    accept := { b | D.mooreBlockRep b ∈ D.accept } }

/-- Computable acceptance predicate for `D.mooreQuotient`, precomputing the quotient acceptance
vector once outside per-state lookups at each call site. -/
@[macro_inline]
instance instDecidablePredMemAcceptMooreQuotient : DecidablePred (· ∈ D.mooreQuotient.accept) :=
  let finalVec := D.mooreFinalVec
  let k := blockCount finalVec.get
  let accTable : Vector Bool k :=
    Fin.foldl n
      (fun acc i =>
        acc.set finalVec[i] (decide (i ∈ D.accept)) (D.mooreFinalVec_lt_blockCount i))
      (Vector.replicate k false)
  fun b =>
    decidable_of_iff (accTable[b] = true) (by
      obtain ⟨j, hj, hget⟩ :=
        getElem_foldl_set_of_eq finalVec D.mooreFinalVec_lt_blockCount
          (fun i => decide (i ∈ D.accept)) false b
          ⟨D.mooreBlockRep b, D.mooreFinalVec_mooreBlockRep b⟩
      rw [hget, decide_eq_true_iff]
      exact (D.mooreFinalVec_eq_iff j (D.mooreBlockRep b)).mp
        (hj.trans (D.mooreFinalVec_mooreBlockRep b).symm) [])

private theorem mooreQuotient_tr_block (i : Fin n) (a : α) :
    D.mooreQuotient.tr ⟨D.mooreFinalVec[i], D.mooreFinalVec_lt_blockCount i⟩ a =
      ⟨D.mooreFinalVec[D.tr i a], D.mooreFinalVec_lt_blockCount (D.tr i a)⟩ := by
  refine Fin.ext ?_
  let b : Fin (blockCount D.mooreFinalVec.get) :=
    ⟨D.mooreFinalVec[i], D.mooreFinalVec_lt_blockCount i⟩
  obtain ⟨j, hj, hrep⟩ :=
    getElem_foldl_set_of_eq D.mooreFinalVec D.mooreFinalVec_lt_blockCount (fun x => x) D.start b
      ⟨i, rfl⟩
  have ha : (FinEnum.equiv (α := α)).invFun ((FinEnum.equiv (α := α)).toFun a) = a :=
    (FinEnum.equiv (α := α)).left_inv a
  simp only [mooreQuotient, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, ha]
  simp only [Fin.getElem_fin, b] at hrep
  change D.mooreFinalVec[D.tr _ a] = D.mooreFinalVec[D.tr i a]
  simp only [hrep]
  rw [D.mooreFinalVec_eq_iff]
  intro w
  exact (D.mooreFinalVec_eq_iff j i).mp hj (a :: w)

private theorem mooreQuotient_mtr_block (i : Fin n) (w : List α) :
    D.mooreQuotient.mtr ⟨D.mooreFinalVec[i], D.mooreFinalVec_lt_blockCount i⟩ w =
      ⟨D.mooreFinalVec[D.mtr i w], D.mooreFinalVec_lt_blockCount (D.mtr i w)⟩ := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    change D.mooreQuotient.mtr (D.mooreQuotient.tr _ a) w = _
    rw [mooreQuotient_tr_block]
    exact ih (D.tr i a)

private theorem mem_accept_mooreQuotient_block (i : Fin n) :
    (⟨D.mooreFinalVec[i], D.mooreFinalVec_lt_blockCount i⟩ :
      Fin (blockCount D.mooreFinalVec.get)) ∈ D.mooreQuotient.accept ↔ i ∈ D.accept := by
  let b : Fin (blockCount D.mooreFinalVec.get) :=
    ⟨D.mooreFinalVec[i], D.mooreFinalVec_lt_blockCount i⟩
  exact (D.mooreFinalVec_eq_iff _ _).mp (D.mooreFinalVec_mooreBlockRep b) []

end QuotientFin

variable [Fintype State] [DecidableEq State]

/-- Number of states in the Moore-minimized DFA `M.mooreMinimize`. -/
@[expose] def mooreMinStates (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)] : ℕ :=
  blockCount M.reachableFinDA.mooreFinalVec.get

/-- Quotient block state in `Fin M.mooreMinStates` associated to a reachable state of `M`. -/
@[expose] def mooreBlock (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    (q : State) (hq : q ∈ M.reachableList) : Fin M.mooreMinStates :=
  ⟨M.mooreFinalPartition q hq, M.reachableFinDA.mooreFinalVec_lt_blockCount _⟩

/-- Computable Moore-minimized DFA on `Fin M.mooreMinStates`, obtained by pruning unreachable
states (`reachableFinDA`) and taking the Moore partition-refinement quotient (`mooreQuotient`).
Binds `M.reachableFinDA` once so BFS, partition refinement, and quotient transition-table
precomputation each execute once per call. -/
@[expose] def mooreMinimize (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)] :
    DA.FinAcc (Fin M.mooreMinStates) α :=
  let D := M.reachableFinDA
  D.mooreQuotient

/-- Computable acceptance predicate for `M.mooreMinimize`, precomputing the quotient acceptance
vector once outside per-state lookups at each call site. -/
@[macro_inline]
instance instDecidablePredMemAcceptMooreMinimize (M : DA.FinAcc State α)
    [DecidablePred (· ∈ M.accept)] : DecidablePred (· ∈ M.mooreMinimize.accept) :=
  let D := M.reachableFinDA
  instDecidablePredMemAcceptMooreQuotient D

/-- `M.mooreBlock` is a DFA homomorphism intertwining `M.mtr` and `M.mooreMinimize.mtr`. -/
@[simp, scoped grind =]
theorem mtr_mooreMinimize_mooreBlock (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)]
    (q : State) (hq : q ∈ M.reachableList) (w : List α) :
    M.mooreMinimize.mtr (M.mooreBlock q hq) w =
      M.mooreBlock (M.mtr q w) (M.mtr_mem_reachableList hq w) := by
  have hq' := M.reachableFinDA.mooreQuotient_mtr_block (M.reachableIndex q hq) w
  refine hq'.trans (Fin.ext ?_)
  have hidx : M.reachableFinDA.mtr (M.reachableIndex q hq) w =
      M.reachableIndex (M.mtr q w) (M.mtr_mem_reachableList hq w) := by
    refine Fin.ext ?_
    have hget : M.reachableList[(M.reachableFinDA.mtr (M.reachableIndex q hq) w).val] =
        M.reachableList[(M.reachableIndex (M.mtr q w) (M.mtr_mem_reachableList hq w)).val] := by
      rw [getElem_reachableList_mtr_reachableFinDA, getElem_reachableList_reachableIndex,
        getElem_reachableList_reachableIndex]
    exact (M.nodup_reachableList.getElem_inj_iff).mp hget
  simp only [mooreBlock, mooreFinalPartition, hidx]

/-- A reachable state is accepting in `M` iff its quotient block is accepting in
`M.mooreMinimize`. -/
@[simp, scoped grind =]
theorem mem_accept_mooreMinimize_mooreBlock (M : DA.FinAcc State α)
    [DecidablePred (· ∈ M.accept)] (q : State) (hq : q ∈ M.reachableList) :
    M.mooreBlock q hq ∈ M.mooreMinimize.accept ↔ q ∈ M.accept := by
  have h := M.reachableFinDA.mem_accept_mooreQuotient_block (M.reachableIndex q hq)
  change M.mooreBlock q hq ∈ M.mooreMinimize.accept ↔
    M.reachableList[(M.reachableIndex q hq).val] ∈ M.accept at h
  rwa [getElem_reachableList_reachableIndex] at h

/-- `M.distinguishingWord` returns `none` iff two reachable states map to the same state in
`M.mooreMinimize`. -/
theorem distinguishingWord_eq_none_iff_mooreBlock_eq (M : DA.FinAcc State α)
    [DecidablePred (· ∈ M.accept)] (p q : State)
    (hp : p ∈ M.reachableList) (hq : q ∈ M.reachableList) :
    M.distinguishingWord p q hp hq = none ↔ M.mooreBlock p hp = M.mooreBlock q hq := by
  rw [M.distinguishingWord_eq_none_iff p q hp hq, ← M.mooreFinalPartition_eq_iff p q hp hq]
  exact (Fin.ext_iff (a := M.mooreBlock p hp) (b := M.mooreBlock q hq)).symm

/-- **Language preservation of Moore minimization**: `M.mooreMinimize` recognizes the exact same
language as `M`. -/
@[simp, scoped grind =]
theorem language_mooreMinimize (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)] :
    Acceptor.language M.mooreMinimize = Acceptor.language M := by
  ext w
  have hstart : M.mooreMinimize.start = M.mooreBlock M.start M.start_mem_reachableList := by
    refine Fin.ext ?_
    have h0 : M.reachableIndex M.start M.start_mem_reachableList = M.reachableFinDA.start := by
      refine Fin.ext ?_
      have hget : M.reachableList[(M.reachableIndex M.start M.start_mem_reachableList).val] =
          M.reachableList[0]'(M.one_le_length_reachableList) := by
        rw [getElem_reachableList_reachableIndex, getElem_zero_reachableList]
      exact (M.nodup_reachableList.getElem_inj_iff).mp hget
    exact congrArg (fun idx : Fin M.reachableList.length => M.reachableFinDA.mooreFinalVec[idx])
      h0.symm
  change M.mooreMinimize.mtr M.mooreMinimize.start w ∈ M.mooreMinimize.accept ↔
    M.mtr M.start w ∈ M.accept
  rw [hstart, mtr_mooreMinimize_mooreBlock, mem_accept_mooreMinimize_mooreBlock]

/-- The minimized DFA always has at least one state. -/
theorem one_le_mooreMinStates (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)] :
    1 ≤ M.mooreMinStates :=
  Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt
    (M.reachableFinDA.mooreFinalVec_lt_blockCount M.reachableFinDA.start))

scoped grind_pattern one_le_mooreMinStates => M.mooreMinStates

/-- The minimized DFA has no more states than `M` has reachable states. -/
theorem mooreMinStates_le_length_reachableList (M : DA.FinAcc State α)
    [DecidablePred (· ∈ M.accept)] : M.mooreMinStates ≤ M.reachableList.length := by
  simpa only [mooreMinStates, blockCount, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_image_le (f := M.reachableFinDA.mooreFinalVec.get) (s := Finset.univ))

scoped grind_pattern mooreMinStates_le_length_reachableList => M.mooreMinStates

/-- **Minimality of Moore partition-refinement minimization** (following
[BassinoDavidNicaud2009, Sections 2.2-2.3]): `M.mooreMinimize` is a minimum-state DFA recognizing
`Acceptor.language M`, proved directly via `Cslib.Automata.DA.FinAcc.isMinimalAutomaton_iff`. -/
theorem isMinimalAutomaton_mooreMinimize {State : Type*} {α : Type} [Fintype State]
    [DecidableEq State] [FinEnum α] (M : DA.FinAcc State α) [DecidablePred (· ∈ M.accept)] :
    M.mooreMinimize.IsMinimalAutomaton (Acceptor.language M) := by
  rw [← M.language_mooreMinimize]
  refine (isMinimalAutomaton_iff (M := M.mooreMinimize)).mpr fun b => ?_
  let i := M.reachableFinDA.mooreBlockRep b
  obtain ⟨x, hx⟩ := M.reachable_reachableFinDA i
  refine ⟨x, fun y => ?_⟩
  have hlang : Acceptor.language M.mooreMinimize = Acceptor.language M.reachableFinDA := by
    rw [M.language_mooreMinimize, M.language_reachableFinDA]
  rw [hlang, _root_.Language.da_nerodeCongruence_iff, hx]
  have hy : M.mooreMinimize.mtr M.mooreMinimize.start y =
      ⟨M.reachableFinDA.mooreFinalVec[M.reachableFinDA.mtr M.reachableFinDA.start y],
        M.reachableFinDA.mooreFinalVec_lt_blockCount _⟩ :=
    M.reachableFinDA.mooreQuotient_mtr_block M.reachableFinDA.start y
  rw [hy, Fin.ext_iff, ← M.reachableFinDA.mooreFinalVec_mooreBlockRep b]
  change M.reachableFinDA.mooreFinalVec[M.reachableFinDA.mtr M.reachableFinDA.start y] =
      M.reachableFinDA.mooreFinalVec[i] ↔ _
  rw [M.reachableFinDA.mooreFinalVec_eq_iff]
  exact forall_congr' fun _ => Iff.comm

/-- Every state of `RegularExpression.reachableDerivDA` lies in its computable `reachableList`. -/
theorem mem_reachableList_reachableDerivDA {α : Type*} [DecidableEq α] [Fintype α] [FinEnum α]
    (r : RegularExpression α) (q : r.reachableDerivFinset) :
    q ∈ r.reachableDerivDA.reachableList := by
  obtain ⟨w, rfl⟩ := r.reachable_reachableDerivDA q
  exact r.reachableDerivDA.mtr_mem_reachableList r.reachableDerivDA.start_mem_reachableList w

/-- **Direct Brzozowski-to-Moore minimization**: applying `mooreMinimize` to
`RegularExpression.reachableDerivDA` yields a computable minimum-state DFA recognizing
`r.matches'`. -/
theorem isMinimalAutomaton_mooreMinimize_reachableDerivDA {α : Type} [DecidableEq α] [Fintype α]
    [FinEnum α] (r : RegularExpression α) :
    r.reachableDerivDA.mooreMinimize.IsMinimalAutomaton r.matches' := by
  simpa only [RegularExpression.language_reachableDerivDA] using
    r.reachableDerivDA.isMinimalAutomaton_mooreMinimize

end QuotientMinimization

end Cslib.Automata.DA.FinAcc
