/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Contracts
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.PermRep
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Table
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Deterministic Worklist Construction of Complete Schreier-Sims Tables

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It implements the deterministic worklist Schreier-Sims algorithm
([DixonMortimer1996]) over `SimsTable` (`Sims.Table`)
as a total `Function.iterate`-based loop ready for `ComputableInPolyTime.iterateWith_spec`:

* **Worklist state (`BuildState`, `encBuildState`):** pairs the sparse `SimsTable` with the list
  of pending `(row, perm)` items (`SiftState`) awaiting sifting.
* **Single-item insertion and worklist step (`newItems`, `insertGen`, `buildStep`):** pops the
  head pending item, sifts it through `st.table`, and if the residue stops at an empty in-range
  slot `(r.row, j)`, inserts it into `st.table` and queues all new Schreier closure products
  `(e.row, h ∘ e.perm)` for `e.row ≤ r.row` and `(r.row, e.perm ∘ h)` for `r.row ≤ e.row`.
* **Termination without group orders (`buildFuel`):** at most `n ^ 2` slots exist and each
  insertion queues at most `2 * n ^ 2` items (`length_newItems_le`), so the worklist potential
  drops at every active step and `buildFuel n L = L + 2 * n ^ 4 + 1` iterations always drain the
  worklist.
* **Completeness and unconditional bounds (`complete_build`, `buildTable_keys`,
  `buildTable_entries_valid`, `buildTable_entries_length_le`):** on any valid `BaseOrder` and
  `PermGroupGen` of degree `n`, `buildTable b G` is complete for `G.toSubgroupAt` and generates
  `G.toSubgroupAt` (`closure_entrySet_buildTable`); key distinctness/range and quadratic size
  bounds hold even on malformed `G`.

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.BuildState`, `encBuildState`: worklist state
  record and framed `Turing.MultiTapeTM` encoding.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.newItemsStep`, `newItems`, `insertGen`,
  `buildStep`, `buildInit`, `buildFuel`, `buildState`, `buildTable`: deterministic worklist
  Schreier-Sims construction functions.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.mem_newItems`, `length_newItems_le`: exact
  membership and linear size bound (`≤ 2 * entries.length`) for queued closure products.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.buildTable_keys`, `buildTable_entries_valid`,
  `buildTable_entries_length_le`: unconditional key invariant, entry validity without `b.Valid`,
  and quadratic entry-count cap (`≤ b.deg ^ 2`) for arbitrary generator lists.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.complete_build`, `closure_entrySet_buildTable`:
  completeness and exact subgroup generation of `buildTable b G`.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, license: Apache-2.0, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), specifically lean/GraphIso/Sims/Basic.lean and
  lean/GraphIso/Sims/Construct.lean.
  Modifications (Apache-2.0 Section 4(b)): replaced bare product state tuples and synchronized
  2D `Array` tables with sparse `SimsTable` and named-field `BuildState` (`encBuildState`),
  replaced option-returning `iter` with total `Function.iterate`-ready `buildStep` and
  `insertGen` (guarded on in-range empty slots so table size stays bounded even on malformed
  inputs), factored `TableWF.fill` and potential arithmetic into standalone lemmas, and proved
  exact subgroup generation against `PermGroupGen.toSubgroupAt`.
* [Babai2017GraphIsomorphism]: polynomial-time Schreier-Sims table construction for Babai's
  string isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: Schreier-Sims strong generating set construction and quadratic size bound.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Sims

open Equiv Turing.MultiTapeTM

/-! ### 1. Worklist state and executable construction -/

/-- Worklist state of the deterministic Schreier-Sims construction: the partial sparse table and
the remaining pending `(row, perm)` items to sift. -/
@[ext] structure BuildState where
  /-- Current partial Schreier-Sims table. -/
  table : SimsTable
  /-- Pending `(row, perm)` items awaiting sifting. -/
  pending : List SiftState
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `BuildState` with `encSimsTable` and framed list of `SiftState`. -/
enc_structure encBuildState : BuildState where
  table : encSimsTable,
  pending : (encList encSiftState)

/-- Queue the closure-criterion products of an existing entry `e` with a newly inserted entry `h`
at row `k`: `(e.row, h ∘ e.perm)` when `e.row ≤ k`, and `(k, e.perm ∘ h)` when `k ≤ e.row`. -/
@[expose] def newItemsStep (k : ℕ) (h : FinPerm) (acc : List SiftState) (e : SimsEntry) :
    List SiftState :=
  let acc₁ := if k < e.row then acc else ⟨e.row, h.comp e.perm⟩ :: acc
  if e.row < k then acc₁ else ⟨k, e.perm.comp h⟩ :: acc₁

/-- All closure-criterion products queued when inserting `h` at row `k` into a table whose filled
entries (including `h`) are `entries`. -/
@[expose] def newItems (k : ℕ) (h : FinPerm) (entries : List SimsEntry) : List SiftState :=
  entries.foldl (newItemsStep k h) []

/-- Sift one item `it` into `st`: if the residue stops at an empty in-range slot `(r.row, j)`,
fill that slot and prepend all newly required closure products to `st.pending`; otherwise leave
`st` unchanged. -/
@[expose] def insertGen (b : BaseOrder) (st : BuildState) (it : SiftState) : BuildState :=
  let r := sift b st.table it.row it.perm
  let j := r.perm.applyNat (b.point r.row)
  if r.row < b.deg && j < b.deg && (st.table.slot r.row j).isNone then
    let T' := st.table.fill r.row j r.perm
    ⟨T', newItems r.row r.perm T'.entries ++ st.pending⟩
  else st

/-- One deterministic worklist step: pop the head of `st.pending` and apply `insertGen`, acting
as the identity once `st.pending = []`. Ready for `ComputableInPolyTime.iterateWith_spec`. -/
@[expose] def buildStep (b : BaseOrder) (st : BuildState) : BuildState :=
  match st.pending with
  | [] => st
  | it :: rest => insertGen b ⟨st.table, rest⟩ it

/-- Initial worklist state: identity diagonal table for `b`, with every generator of `G` queued
at row `0`. -/
@[expose] def buildInit (b : BaseOrder) (G : PermGroupGen) : BuildState :=
  ⟨SimsTable.initTable b, G.gens.map fun g => ⟨0, g⟩⟩

/-- Worklist iteration budget sufficient for `numGens` generators at degree `n`:
`numGens + 2 * n ^ 4 + 1`. -/
@[expose] def buildFuel (n numGens : ℕ) : ℕ :=
  numGens + 2 * n ^ 4 + 1

/-- Full worklist execution producing the final `BuildState` for base `b` and generators `G`. -/
def buildState (b : BaseOrder) (G : PermGroupGen) : BuildState :=
  (buildStep b)^[buildFuel b.deg G.gens.length] (buildInit b G)

/-- Unfolding equation for `buildState` as an iteration of `buildStep`. -/
theorem buildState_eq_iterate (b : BaseOrder) (G : PermGroupGen) :
    buildState b G = (buildStep b)^[buildFuel b.deg G.gens.length] (buildInit b G) := by rfl

/-- Deterministic Schreier-Sims table constructed for base order `b` and generator list `G`. -/
@[expose] def buildTable (b : BaseOrder) (G : PermGroupGen) : SimsTable :=
  (buildState b G).table

private theorem iterate_buildStep_preserve {b : BaseOrder} {P : BuildState → Prop}
    (hstep : ∀ st, P st → P (buildStep b st)) :
    ∀ m (st : BuildState), P st → P ((buildStep b)^[m] st)
  | 0, _, h => h
  | m + 1, st, h => Function.iterate_succ_apply' _ _ _ ▸
      hstep _ (iterate_buildStep_preserve hstep m st h)

/-- `insertGen` always preserves `st.table.deg`. -/
@[simp, scoped grind =] theorem insertGen_table_deg (b : BaseOrder) (st : BuildState)
    (it : SiftState) : (insertGen b st it).table.deg = st.table.deg := by
  dsimp only [insertGen]
  split_ifs <;> rfl

/-- `buildStep` always preserves `st.table.deg`. -/
@[simp, scoped grind =] theorem buildStep_table_deg (b : BaseOrder) (st : BuildState) :
    (buildStep b st).table.deg = st.table.deg := by
  cases h : st.pending with
  | nil => simp only [buildStep, h]
  | cons it rest => simp only [buildStep, h, insertGen_table_deg]

/-- `buildTable b G` always has degree `b.deg`. -/
@[simp, scoped grind =] theorem buildTable_deg (b : BaseOrder) (G : PermGroupGen) :
    (buildTable b G).deg = b.deg := by
  rw [buildTable, buildState_eq_iterate]
  exact iterate_buildStep_preserve (P := fun st => st.table.deg = b.deg)
    (fun st h => (buildStep_table_deg b st).trans h) _ _ rfl

/-! ### 2. Properties of queued closure items -/

section NewItems

private theorem mem_newItemsStep {k : ℕ} {h : FinPerm} {acc : List SiftState} {e : SimsEntry}
    {it : SiftState} :
    it ∈ newItemsStep k h acc e ↔
      it ∈ acc ∨
        (e.row ≤ k ∧ it = ⟨e.row, h.comp e.perm⟩) ∨
        (k ≤ e.row ∧ it = ⟨k, e.perm.comp h⟩) := by
  unfold newItemsStep
  by_cases h₁ : k < e.row <;> by_cases h₂ : e.row < k
  · omega
  · have hA : ¬ e.row ≤ k := by omega
    have hB : k ≤ e.row := by omega
    simp only [h₁, h₂, hA, hB, ↓reduceIte, List.mem_cons, true_and, false_and, false_or]
    tauto
  · have hA : e.row ≤ k := by omega
    have hB : ¬ k ≤ e.row := by omega
    simp only [h₁, h₂, hA, hB, ↓reduceIte, List.mem_cons, true_and, false_and, or_false]
    tauto
  · have hA : e.row ≤ k := by omega
    have hB : k ≤ e.row := by omega
    simp only [h₁, h₂, hA, hB, ↓reduceIte, List.mem_cons, true_and]
    tauto

private theorem mem_foldl_newItemsStep (k : ℕ) (h : FinPerm) :
    ∀ (entries : List SimsEntry) (acc : List SiftState) (it : SiftState),
      it ∈ entries.foldl (newItemsStep k h) acc ↔
        it ∈ acc ∨
          ∃ e ∈ entries,
            (e.row ≤ k ∧ it = ⟨e.row, h.comp e.perm⟩) ∨
            (k ≤ e.row ∧ it = ⟨k, e.perm.comp h⟩)
  | [], acc, it => by
    simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false]
  | e :: entries, acc, it => by
    rw [List.foldl_cons, mem_foldl_newItemsStep k h entries, mem_newItemsStep,
      List.exists_mem_cons_iff, or_assoc]

/-- Exact membership characterization of `newItems k h entries`. -/
theorem mem_newItems {k : ℕ} {h : FinPerm} {entries : List SimsEntry} {it : SiftState} :
    it ∈ newItems k h entries ↔
      ∃ e ∈ entries,
        (e.row ≤ k ∧ it = ⟨e.row, h.comp e.perm⟩) ∨
        (k ≤ e.row ∧ it = ⟨k, e.perm.comp h⟩) := by
  rw [newItems, mem_foldl_newItemsStep]
  simp only [List.not_mem_nil, false_or]

private theorem length_foldl_newItemsStep (k : ℕ) (h : FinPerm) :
    ∀ (entries : List SimsEntry) (acc : List SiftState),
      (entries.foldl (newItemsStep k h) acc).length ≤ acc.length + 2 * entries.length
  | [], acc => by simp only [List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.add_zero, le_refl]
  | e :: entries, acc => by
    rw [List.foldl_cons]
    refine (length_foldl_newItemsStep k h entries _).trans ?_
    by_cases h₁ : k < e.row <;> by_cases h₂ : e.row < k <;>
      simp only [newItemsStep, h₁, h₂, ↓reduceIte, List.length_cons] <;> omega

/-- Each table insertion queues at most `2 * entries.length` new worklist items. -/
theorem length_newItems_le (k : ℕ) (h : FinPerm) (entries : List SimsEntry) :
    (newItems k h entries).length ≤ 2 * entries.length := by
  have hle := length_foldl_newItemsStep k h entries []
  simpa only [newItems, List.length_nil, Nat.zero_add] using hle

end NewItems

/-! ### 3. Unconditional key and entry-validity invariants -/

/-- Unconditional key invariant of `buildTable b G`: `(row, point)` keys are distinct, every row
lies below `b.deg`, and every entry's point is either below `b.deg` or equal to `b.point e.row`. -/
theorem buildTable_keys (b : BaseOrder) (G : PermGroupGen) :
    ((buildTable b G).entries.map fun e => (e.row, e.point)).Nodup ∧
      ∀ e ∈ (buildTable b G).entries,
        e.row < b.deg ∧ (e.point < b.deg ∨ e.point = b.point e.row) := by
  let P (st : BuildState) : Prop :=
    (st.table.entries.map fun e => (e.row, e.point)).Nodup ∧
      ∀ e ∈ st.table.entries, e.row < b.deg ∧ (e.point < b.deg ∨ e.point = b.point e.row)
  have hins : ∀ (st : BuildState) (it : SiftState), P st → P (insertGen b st it) :=
    fun st it ⟨hnd, hmem⟩ => by
      dsimp only [insertGen]
      split_ifs with hg
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hg
        obtain ⟨⟨hr, hj⟩, hnone⟩ := hg
        exact ⟨SimsTable.nodup_fill hnd hnone, fun e he =>
          (List.mem_cons.1 he).elim (fun h => h ▸ ⟨hr, Or.inl hj⟩) (hmem e)⟩
      · exact ⟨hnd, hmem⟩
  have hstep : ∀ st, P st → P (buildStep b st) := fun st h => by
    cases hp : st.pending with
    | nil => simpa only [buildStep, hp] using h
    | cons it rest => simpa only [buildStep, hp] using hins ⟨st.table, rest⟩ it h
  have hinit : P (buildInit b G) := ⟨SimsTable.initTable_nodup b, fun e he => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
    exact ⟨List.mem_range.1 hk, Or.inr rfl⟩⟩
  rw [buildTable, buildState_eq_iterate]
  exact iterate_buildStep_preserve hstep _ _ hinit

/-- `buildTable b G` has at most `b.deg ^ 2` entries whenever every base point `< b.deg` lies
below `b.deg` (holding for any `G`, including malformed inputs). -/
theorem buildTable_entries_length_le {b : BaseOrder} (hb : ∀ k < b.deg, b.point k < b.deg)
    (G : PermGroupGen) : (buildTable b G).entries.length ≤ b.deg ^ 2 := by
  obtain ⟨hnd, hmem⟩ := buildTable_keys b G
  exact entries_length_le_sq hnd (fun e he => (hmem e he).1) fun e he =>
    (hmem e he).2.elim id fun h => h ▸ hb e.row (hmem e he).1

/-- Every entry of `buildTable b G` is a valid permutation of degree `b.deg` whenever
`b.deg = G.deg` and `G.Valid`, without requiring `b.Valid`. -/
theorem buildTable_entries_valid {b : BaseOrder} {G : PermGroupGen} (hdeg : b.deg = G.deg)
    (hG : G.Valid) : ∀ e ∈ (buildTable b G).entries, e.perm.deg = b.deg ∧ e.perm.Valid := by
  let P (st : BuildState) : Prop :=
    (∀ e ∈ st.table.entries, e.perm.deg = b.deg ∧ e.perm.Valid) ∧
    (∀ it ∈ st.pending, it.perm.deg = b.deg ∧ it.perm.Valid)
  have hnew {T : SimsTable} (hT : ∀ e ∈ T.entries, e.perm.deg = b.deg ∧ e.perm.Valid)
      {k : ℕ} {h : FinPerm} (hh : h.deg = b.deg ∧ h.Valid) {y : SiftState}
      (hy : y ∈ newItems k h T.entries) : y.perm.deg = b.deg ∧ y.perm.Valid := by
    obtain ⟨e, he, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := mem_newItems.1 hy
    · obtain ⟨hed, hev⟩ := hT e he
      exact ⟨(FinPerm.comp_deg _ _).trans hh.1,
        FinPerm.comp_valid (hh.1.trans hed.symm) hh.2 hev⟩
    · obtain ⟨hed, hev⟩ := hT e he
      exact ⟨(FinPerm.comp_deg _ _).trans hed,
        FinPerm.comp_valid (hed.trans hh.1.symm) hev hh.2⟩
  have hins : ∀ (st : BuildState) (it : SiftState),
      P st → it.perm.deg = b.deg ∧ it.perm.Valid → P (insertGen b st it) :=
    fun st it ⟨hT, hp⟩ ⟨hid, hiv⟩ => by
      dsimp only [insertGen]
      set r := sift b st.table it.row it.perm
      set j := r.perm.applyNat (b.point r.row)
      split_ifs
      · have hr := sift_perm_valid (b := b) (k := it.row) hT hid hiv
        have hT' : ∀ e ∈ (st.table.fill r.row j r.perm).entries,
            e.perm.deg = b.deg ∧ e.perm.Valid :=
          fun e he => (List.mem_cons.1 he).elim (fun h => h ▸ hr) (hT e)
        exact ⟨hT', fun y hy => (List.mem_append.1 hy).elim (hnew hT' hr) (hp y)⟩
      · exact ⟨hT, hp⟩
  have hstep : ∀ st, P st → P (buildStep b st) := fun st ⟨hT, hp⟩ => by
    rcases st with ⟨T, _ | ⟨it, rest⟩⟩
    · exact ⟨hT, hp⟩
    · exact hins ⟨T, rest⟩ it ⟨hT, fun y hy => hp y (List.mem_cons_of_mem _ hy)⟩
        (hp it List.mem_cons_self)
  have hinit : P (buildInit b G) := ⟨fun e he => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
    exact ⟨FinPerm.id_deg _, FinPerm.id_valid _⟩, fun it hit => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hit
    exact ⟨(hG g hg).1.trans hdeg.symm, (hG g hg).2⟩⟩
  rw [buildTable, buildState_eq_iterate]
  exact (iterate_buildStep_preserve hstep _ _ hinit).1

/-! ### 4. Worklist invariant, termination, and completeness -/

private def Met (n : ℕ) (T : SimsTable) (pend : List SiftState) (k : ℕ) (x : Perm (Fin n)) :
    Prop :=
  InGamma n T k x ∨
    ∃ it ∈ pend, ∃ (hdeg : it.perm.deg = n) (hv : it.perm.Valid),
      it.row = k ∧ it.perm.toPermAt hdeg hv = x

private structure ItemOK {n : ℕ} (b : BaseOrder) (G : Subgroup (Perm (Fin n)))
    (it : SiftState) : Prop where
  perm_deg : it.perm.deg = n
  perm_valid : it.perm.Valid
  row_le : it.row ≤ n
  mem : it.perm.toPermAt perm_deg perm_valid ∈ G
  fixes : ∀ i < it.row, act (it.perm.toPermAt perm_deg perm_valid) (b.point i) = b.point i

private structure BuildInv {n : ℕ} (b : BaseOrder) (G : PermGroupGen) (hG_deg : G.deg = n)
    (hG : G.Valid) (st : BuildState) : Prop where
  wf : TableWF b (G.toSubgroupAt hG_deg hG) st.table
  items : ∀ it ∈ st.pending, ItemOK b (G.toSubgroupAt hG_deg hG) it
  pairs : ∀ e₁ (he₁ : e₁ ∈ st.table.entries) e₂ (he₂ : e₂ ∈ st.table.entries),
    e₁.row ≤ e₂.row →
    Met n st.table st.pending e₁.row
      (e₂.perm.toPermAt (wf.perm_deg e₂ he₂) (wf.perm_valid e₂ he₂) *
        e₁.perm.toPermAt (wf.perm_deg e₁ he₁) (wf.perm_valid e₁ he₁))
  gens : ∀ g (hg : g ∈ G.gens),
    Met n st.table st.pending 0 (g.toPermAt ((hG g hg).1.trans hG_deg) (hG g hg).2)

private def buildPot (n : ℕ) (st : BuildState) : ℕ :=
  st.pending.length + 2 * n ^ 2 * (n ^ 2 - st.table.entries.length)

section Invariant

variable {n : ℕ} {b : BaseOrder} {G : PermGroupGen} {hG_deg : G.deg = n} {hG : G.Valid}

private theorem Met.carry {T T' : SimsTable} {it : SiftState} {rest pend' : List SiftState} {k : ℕ}
    {x : Perm (Fin n)} (h : Met n T (it :: rest) k x) (hTT : Extends T T')
    (hit : ∀ (hd : it.perm.deg = n) (hv : it.perm.Valid),
      InGamma n T' it.row (it.perm.toPermAt hd hv))
    (hrest : ∀ y ∈ rest, y ∈ pend') :
    Met n T' pend' k x := by
  rcases h with h | ⟨y, hy, hd, hv, rfl, rfl⟩
  · exact Or.inl (h.mono hTT)
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact Or.inl (hit hd hv)
    · exact Or.inr ⟨y, hrest y hy, hd, hv, rfl, rfl⟩

private theorem buildInit_inv (hb_deg : b.deg = n) (hb : b.Valid) (hG_deg : G.deg = n)
    (hG : G.Valid) : BuildInv b G hG_deg hG (buildInit b G) := by
  subst hb_deg
  have hwf := TableWF.init rfl hb (G.toSubgroupAt hG_deg hG)
  refine ⟨hwf, fun it hit => ?_, fun e₁ he₁ e₂ he₂ _ => ?_,
    fun g hg => Or.inr ⟨⟨0, g⟩, List.mem_map.2 ⟨g, hg, rfl⟩, _, _, rfl, rfl⟩⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hit
    exact ⟨(hG g hg).1.trans hG_deg, (hG g hg).2, Nat.zero_le _,
      G.mem_toSubgroupAt_of_mem_gens hG_deg hG hg, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 he₁
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 he₂
    rw [FinPerm.toPermAt_id, mul_one]
    exact Or.inl (inGamma_one hwf _)

private theorem buildPot_init_lt (b : BaseOrder) (G : PermGroupGen) :
    buildPot n (buildInit b G) < buildFuel n G.gens.length := by
  simp only [buildPot, buildInit, buildFuel, List.length_map]
  exact Nat.lt_succ_of_le (Nat.add_le_add_left
    ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring)) _)

private theorem ItemOK.comp {H : Subgroup (Perm (Fin n))} {p q : SiftState} {r : ℕ}
    (hp : ItemOK b H p) (hq : ItemOK b H q) (hrp : r ≤ p.row) (hrq : r ≤ q.row) :
    ItemOK b H ⟨r, p.perm.comp q.perm⟩ :=
  ⟨(FinPerm.comp_deg _ _).trans hp.perm_deg,
    FinPerm.comp_valid (hp.perm_deg.trans hq.perm_deg.symm) hp.perm_valid hq.perm_valid,
    hrp.trans hp.row_le,
    (FinPerm.toPermAt_comp hp.perm_deg hq.perm_deg hp.perm_valid hq.perm_valid).symm ▸
      H.mul_mem hp.mem hq.mem, fun i hi => by
      rw [FinPerm.toPermAt_comp hp.perm_deg hq.perm_deg hp.perm_valid hq.perm_valid, act_mul,
        hq.fixes i (lt_of_lt_of_le hi hrq), hp.fixes i (lt_of_lt_of_le hi hrp)]⟩

private theorem itemOK_of_mem_newItems {H : Subgroup (Perm (Fin n))} {T' : SimsTable}
    (hwf : TableWF b H T') {h : SiftState} (hh : ItemOK b H h) {y : SiftState}
    (hy : y ∈ newItems h.row h.perm T'.entries) : ItemOK b H y := by
  obtain ⟨e, he, hcase⟩ := mem_newItems.1 hy
  have heok : ItemOK b H ⟨e.row, e.perm⟩ :=
    ⟨hwf.perm_deg e he, hwf.perm_valid e he, (hwf.row_lt e he).le, hwf.perm_mem e he,
      hwf.fixes e he⟩
  rcases hcase with ⟨hle, rfl⟩ | ⟨hle, rfl⟩
  · exact hh.comp heok hle le_rfl
  · exact heok.comp hh hle le_rfl

private theorem buildPot_fill_lt {T : SimsTable} {k j : ℕ} {h : FinPerm} {it : SiftState}
    {rest : List SiftState} (hlen : (T.fill k j h).entries.length ≤ n ^ 2) :
    buildPot n ⟨T.fill k j h, newItems k h (T.fill k j h).entries ++ rest⟩ + 1 ≤
      buildPot n ⟨T, it :: rest⟩ := by
  simp only [buildPot, SimsTable.fill_entries, List.length_append, List.length_cons] at hlen ⊢
  have hnl := length_newItems_le k h (⟨k, j, h⟩ :: T.entries)
  rw [show n ^ 2 - T.entries.length = n ^ 2 - (T.entries.length + 1) + 1 by omega, Nat.mul_succ]
  simp only [List.length_cons] at hnl
  omega

private theorem buildStep_insert {T : SimsTable} {it : SiftState} {rest : List SiftState}
    (hI : BuildInv b G hG_deg hG ⟨T, it :: rest⟩)
    (hlt : (sift b T it.row it.perm).row < n) :
    BuildInv b G hG_deg hG (insertGen b ⟨T, rest⟩ it) ∧
      buildPot n (insertGen b ⟨T, rest⟩ it) + 1 ≤ buildPot n ⟨T, it :: rest⟩ := by
  have hit := hI.items it List.mem_cons_self
  have hr := siftResult hI.wf hit.perm_deg hit.perm_valid hit.row_le
  set r := sift b T it.row it.perm with hr_def
  set j := r.perm.applyNat (b.point r.row) with hj_def
  have hbk := hI.wf.base_deg ▸ hI.wf.base_valid.point_lt (hI.wf.base_deg.symm ▸ hlt)
  have hact : act (r.perm.toPermAt hr.perm_deg hr.perm_valid) (b.point r.row) = j :=
    act_toPermAt hr.perm_deg hr.perm_valid hbk
  have hempty : T.slot r.row j = none := hact ▸ hr.empty hlt
  have hres : ItemOK b (G.toSubgroupAt hG_deg hG) r :=
    ⟨hr.perm_deg, hr.perm_valid, hlt.le, hr.mem_iff.2 hit.mem, hr.fixes hit.fixes⟩
  set T' := T.fill r.row j r.perm
  have hext : Extends T T' := extends_fill_of_none hempty
  have hwf := hI.wf.fill hlt hempty hres.perm_deg hres.perm_valid hres.mem hres.fixes hact
  have hitg : ∀ (hd : it.perm.deg = n) (hv : it.perm.Valid),
      InGamma n T' it.row (it.perm.toPermAt hd hv) := fun _ _ =>
    hr.to_gamma hext (inGamma_of_slot hwf ((SimsTable.slot_fill T r.row j r.perm r.row j).trans
      (ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩))) le_rfl)
  have hpair {k : ℕ} {p q : FinPerm} (hpd : p.deg = n) (hqd : q.deg = n) (hp : p.Valid)
      (hq : q.Valid) (hm : ⟨k, p.comp q⟩ ∈ newItems r.row r.perm T'.entries) :
      Met n T' (newItems r.row r.perm T'.entries ++ rest) k
        (p.toPermAt hpd hp * q.toPermAt hqd hq) :=
    Or.inr ⟨⟨k, p.comp q⟩, List.mem_append_left _ hm, (FinPerm.comp_deg _ _).trans hpd,
      FinPerm.comp_valid (hpd.trans hqd.symm) hp hq, rfl, FinPerm.toPermAt_comp hpd hqd hp hq⟩
  simp only [insertGen, ← hr_def, ← hj_def, hI.wf.base_deg, hlt, hact ▸ act_lt _ hbk, hempty,
    Option.isNone_none, Bool.and_self, decide_true, ↓reduceIte]
  refine ⟨⟨hwf, fun y hy => (List.mem_append.1 hy).elim (itemOK_of_mem_newItems hwf hres)
      (fun hy => hI.items y (List.mem_cons_of_mem _ hy)),
    fun e₁ he₁ e₂ he₂ hle => ?_,
    fun g hg => (hI.gens g hg).carry hext hitg fun _ => List.mem_append_right _⟩,
    buildPot_fill_lt (hwf.table_deg ▸ hwf.entries_length_le)⟩
  rcases List.mem_cons.1 he₂ with rfl | he₂'
  · exact hpair hr.perm_deg _ hr.perm_valid _ (mem_newItems.2 ⟨e₁, he₁, Or.inl ⟨hle, rfl⟩⟩)
  · rcases List.mem_cons.1 he₁ with rfl | he₁'
    · exact hpair _ hr.perm_deg _ hr.perm_valid (mem_newItems.2 ⟨e₂, he₂, Or.inr ⟨hle, rfl⟩⟩)
    · exact (hI.pairs e₁ he₁' e₂ he₂' hle).carry hext hitg fun _ => List.mem_append_right _

private theorem buildStep_spec {T : SimsTable} {it : SiftState} {rest : List SiftState}
    (hI : BuildInv b G hG_deg hG ⟨T, it :: rest⟩) :
    BuildInv b G hG_deg hG (buildStep b ⟨T, it :: rest⟩) ∧
      buildPot n (buildStep b ⟨T, it :: rest⟩) + 1 ≤ buildPot n ⟨T, it :: rest⟩ := by
  have hit := hI.items it List.mem_cons_self
  have hr := siftResult hI.wf hit.perm_deg hit.perm_valid hit.row_le
  by_cases hlt : (sift b T it.row it.perm).row < n
  · exact buildStep_insert hI hlt
  · have hitg : ∀ (hd : it.perm.deg = n) (hv : it.perm.Valid),
        InGamma n T it.row (it.perm.toPermAt hd hv) := fun hd hv =>
      (sift_row_eq_iff hI.wf hd hv hit.row_le hit.fixes).1
        (le_antisymm (hr.le_n : (sift b T it.row it.perm).row ≤ n) (Nat.le_of_not_lt hlt))
    simp only [buildStep, insertGen, hI.wf.base_deg, hlt, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨hI.wf, fun y hy => hI.items y (List.mem_cons_of_mem _ hy),
      fun e₁ he₁ e₂ he₂ hle => (hI.pairs e₁ he₁ e₂ he₂ hle).carry (.refl T) hitg fun _ => id,
      fun g hg => (hI.gens g hg).carry (.refl T) hitg fun _ => id⟩,
      (Nat.add_right_comm rest.length _ 1).le⟩

private theorem iterate_buildStep_spec :
    ∀ (m : ℕ) (st : BuildState), BuildInv b G hG_deg hG st → buildPot n st < m →
      BuildInv b G hG_deg hG ((buildStep b)^[m] st) ∧ ((buildStep b)^[m] st).pending = []
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | m + 1, ⟨T, []⟩, hI, _ =>
    (Function.iterate_fixed (show buildStep b ⟨T, []⟩ = ⟨T, []⟩ from rfl) (m + 1)).symm ▸
      ⟨hI, rfl⟩
  | m + 1, ⟨T, it :: rest⟩, hI, hm => by
    obtain ⟨hI', hpot⟩ := buildStep_spec hI
    exact Function.iterate_succ_apply _ _ _ ▸ iterate_buildStep_spec m _ hI' (by omega)

/-- **Completeness of `buildTable`:** the constructed table is well-formed, closed, and complete
for `G.toSubgroupAt hG_deg hG`. -/
theorem complete_build (hb_deg : b.deg = n) (hb : b.Valid) (hG_deg : G.deg = n) (hG : G.Valid) :
    Complete b (G.toSubgroupAt hG_deg hG) (buildTable b G) := by
  obtain ⟨hI, hp⟩ : BuildInv b G hG_deg hG (buildState b G) ∧ (buildState b G).pending = [] :=
    buildState_eq_iterate b G ▸ hb_deg ▸
      iterate_buildStep_spec _ _ (buildInit_inv hb_deg hb hG_deg hG) (buildPot_init_lt b G)
  have hmet {k : ℕ} {x : Perm (Fin n)}
      (hm : Met n (buildTable b G) (buildState b G).pending k x) :
      InGamma n (buildTable b G) k x :=
    hm.elim id fun ⟨_, hit, _⟩ => absurd (hp ▸ hit) List.not_mem_nil
  have hwf := PermGroupGen.toSubgroupAt_eq_closure G hG_deg hG ▸ hI.wf
  rw [PermGroupGen.toSubgroupAt_eq_closure]
  refine complete_of_closed hwf (isClosed_iff.2 fun hσ _ _ hkl hτ _ _ =>
    hmet (hI.pairs _ (SimsTable.mem_entries_of_slot_eq_some hσ)
      _ (SimsTable.mem_entries_of_slot_eq_some hτ) hkl)) ?_
  rintro _ ⟨g, hg, rfl⟩
  exact hmet (hI.gens g hg)

/-- The entries of `buildTable b G` generate the exact subgroup `G.toSubgroupAt hG_deg hG`. -/
theorem closure_entrySet_buildTable (hb_deg : b.deg = n) (hb : b.Valid) (hG_deg : G.deg = n)
    (hG : G.Valid) :
    Subgroup.closure (entrySet n (buildTable b G) 0) = G.toSubgroupAt hG_deg hG := by
  have hC := complete_build hb_deg hb hG_deg hG
  ext x
  rw [mem_closure_entrySet_iff hC.wf hC.closed 0, hC.gamma_iff]
  simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]

end Invariant

/-! ### 5. Boundary and `S_3` witness -/

/-- Degenerate `deg = 0, 1` and full `S_3` (`deg = 3`) witnesses for `buildTable`: `S_3` drains its
worklist in 40 steps to 6 filled entries (`≤ 3 ^ 2 = 9`) and sifts `(0 1 2)` to `FinPerm.id 3`. -/
private example :
    let b0 := BaseOrder.standard 0
    let b1 := BaseOrder.standard 1
    let b3 := BaseOrder.standard 3
    let swap01 : FinPerm := ⟨3, [1, 0, 2]⟩
    let swap12 : FinPerm := ⟨3, [0, 2, 1]⟩
    let cyc012 : FinPerm := ⟨3, [1, 2, 0]⟩
    let s3 : PermGroupGen := ⟨3, [swap01, swap12]⟩
    let t3 := buildTable b3 s3
    (buildTable b0 ⟨0, []⟩).entries.length = 0 ∧
      (buildTable b1 ⟨1, []⟩).entries.length = 1 ∧
      t3.entries.length = 6 ∧
      (sift b3 t3 0 cyc012).row = 3 ∧
      (sift b3 t3 0 cyc012).perm.img = [0, 1, 2] := by
  intro b0 b1 b3 swap01 swap12 cyc012 s3 t3
  let st40 := (buildStep b3)^[40] (buildInit b3 s3)
  have hdone : st40.pending = [] := by decide
  have hfix : buildStep b3 st40 = st40 := by simp only [buildStep, hdone]
  have ht3 : t3 = st40.table := by
    change (buildState b3 s3).table = st40.table
    rw [buildState_eq_iterate]
    have hsplit : buildFuel b3.deg s3.gens.length = 125 + 40 := rfl
    rw [hsplit, Function.iterate_add_apply]
    exact congrArg BuildState.table (Function.iterate_fixed hfix 125)
  rw [ht3]
  decide

end Cslib.Algorithms.GraphIsomorphism.Babai.Sims
