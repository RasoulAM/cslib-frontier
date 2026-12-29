/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.PermRep
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Construct
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Ops
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Table
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Native Multi-Tape Turing Machine Polynomial-Time Certificates for Schreier-Sims

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It provides native `Turing.MultiTapeTM.ComputableInPolyTime`
certificates for all Schreier-Sims table, worklist construction, and permutation-group operations
defined in `Sims.Table`, `Sims.Construct`, and `Sims.Ops`, preserving the unconditional quadratic
generator-count cap `gens.length ≤ deg ^ 2` across all strong-generating-set outputs:

* **Base-order and table primitives:** `ComputableInPolyTime` certificates for `BaseOrder.point`,
  `BaseOrder.isValid`, `BaseOrder.standard`, `BaseOrder.windowFirst`, `BaseOrder.pointFirst`,
  `SimsTable.slot`, `SimsTable.fill`, and `SimsTable.initTable`.
* **Sifting and worklist construction:** `ComputableInPolyTime` certificates for `siftStep`, `sift`,
  `newItemsStep`, `newItems`, `insertGen`, `buildStep`, `buildInit`, `buildFuel`, `buildState` (via
  `ComputableInPolyTime.iterateWith_spec` with `PermSizeBound` from `PermRep`, the `O(n ^ 4)`
  worklist budget, and unconditional `≤ 2 * b.deg ^ 2` sparse-table entry bound on arbitrary
  encoded inputs), and `buildTable`.
* **Schreier-Sims group operations:** `ComputableInPolyTime` certificates for `strongGenSet`,
  `generate`, `prefixStabilizer`, `stabilizer`, `kernel`, `memTable`, `mem`, `liftStep`, `lift`
  (via `ComputableInPolyTime.foldlWith_inv`), `orbitsStep`, `orbits` (via
  `ComputableInPolyTime.foldlWith_of_bounded_growth`, reusing `orbitPoints` from `PermRep.lean`),
  and domain restriction (`restrictPerm`, `restrictGroupRaw`, `restrictGroup`).

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.BaseOrder.computableInPolyTime_point`,
  `BaseOrder.computableInPolyTime_isValid`, `BaseOrder.computableInPolyTime_standard`,
  `BaseOrder.computableInPolyTime_windowFirst`, `BaseOrder.computableInPolyTime_pointFirst`,
  `SimsTable.computableInPolyTime_slot`, `SimsTable.computableInPolyTime_fill`,
  `SimsTable.computableInPolyTime_initTable`: polynomial-time base-order and table primitives.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.computableInPolyTime_siftStep`,
  `computableInPolyTime_sift`, `computableInPolyTime_newItemsStep`,
  `computableInPolyTime_newItems`, `computableInPolyTime_insertGen`,
  `computableInPolyTime_buildStep`, `computableInPolyTime_buildInit`,
  `computableInPolyTime_buildFuel`, `computableInPolyTime_buildState`,
  `computableInPolyTime_buildTable`: polynomial-time sifting and deterministic worklist table
  construction.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Sims.computableInPolyTime_strongGenSet`,
  `computableInPolyTime_generate`, `computableInPolyTime_prefixStabilizer`,
  `computableInPolyTime_stabilizer`, `computableInPolyTime_kernel`,
  `computableInPolyTime_memTable`, `computableInPolyTime_mem`,
  `computableInPolyTime_liftStep`, `computableInPolyTime_lift`,
  `computableInPolyTime_orbitsStep`, `computableInPolyTime_orbits`,
  `computableInPolyTime_restrictPerm`, `computableInPolyTime_restrictGroupRaw`,
  `computableInPolyTime_restrictGroup`: polynomial-time certificates for all Schreier-Sims
  subgroup, membership, lifting, orbit-partition, and domain-restriction operations.

## References

* Native `Turing.MultiTapeTM` complexity certification for the Schreier-Sims operations in
  `Sims.Table`, `Sims.Construct`, and `Sims.Ops` (which adapt Troy Lee's Apache-2.0 Lean 4
  formalization [Lee2026GraphIso], `https://github.com/troyjlee/graph-iso-lean`, license:
  Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`,
  lean/GraphIso/Sims/Basic.lean, lean/GraphIso/Sims/Table.lean,
  lean/GraphIso/Sims/Construct.lean, lean/GraphIso/Sims/Ops.lean,
  lean/GraphIso/Sims/Orbits.lean, and lean/GraphIso/Sims/Oracle.lean; no external code is copied
  in this module).
* [Babai2017GraphIsomorphism]: polynomial-time Schreier-Sims subroutines for Babai's string
  isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: Schreier-Sims strong generating sets and polynomial-time permutation-group
  algorithms.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Sims

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Polynomial-time `BaseOrder` and `SimsTable` primitives -/

section Primitives

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- `BaseOrder.point` is computable in polynomial time. -/
@[fun_prop] theorem BaseOrder.computableInPolyTime_point {b : γ → BaseOrder} {k : γ → ℕ}
    (hb : ComputableInPolyTime b encIn encBaseOrder)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => (b x).point (k x)) encIn encUnary := by
  polytime [BaseOrder.point]

/-- `BaseOrder.isValid` is computable in polynomial time. -/
@[fun_prop] theorem BaseOrder.computableInPolyTime_isValid {b : γ → BaseOrder}
    (hb : ComputableInPolyTime b encIn encBaseOrder) :
    ComputableInPolyTime (fun x => (b x).isValid) encIn encBool := by
  have hnd : ComputableInPolyTime (fun x => decide (b x).points.Nodup) encIn encBool :=
    decide_nodup (by polytime)
  polytime [BaseOrder.isValid]

/-- `BaseOrder.standard` is computable in polynomial time. -/
@[fun_prop] theorem BaseOrder.computableInPolyTime_standard {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => BaseOrder.standard (n x)) encIn encBaseOrder := by
  polytime [BaseOrder.standard]

/-- `BaseOrder.windowFirst` is computable in polynomial time. -/
@[fun_prop] theorem BaseOrder.computableInPolyTime_windowFirst {n : γ → ℕ} {w : γ → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hw : ComputableInPolyTime w encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => BaseOrder.windowFirst (n x) (w x)) encIn encBaseOrder := by
  polytime [BaseOrder.windowFirst]

/-- `BaseOrder.pointFirst` is computable in polynomial time. -/
@[fun_prop] theorem BaseOrder.computableInPolyTime_pointFirst {n u : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x => BaseOrder.pointFirst (n x) (u x)) encIn encBaseOrder := by
  polytime [BaseOrder.pointFirst]

/-- `SimsTable.slot` is computable in polynomial time. -/
@[fun_prop] theorem SimsTable.computableInPolyTime_slot {T : γ → SimsTable} {k j : γ → ℕ}
    (hT : ComputableInPolyTime T encIn encSimsTable)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => (T x).slot (k x) (j x)) encIn (encSilentOption encFinPerm) := by
  have hfind : ComputableInPolyTime
      (fun x => (T x).entries.find? fun e => decide (e.row = k x ∧ e.point = j x))
      encIn (encSilentOption encSimsEntry) :=
    findWithInput (by fun_prop) (by polytime)
  exact optionMapWithInput hfind (by fun_prop)

/-- `SimsTable.fill` is computable in polynomial time. -/
@[fun_prop] theorem SimsTable.computableInPolyTime_fill {T : γ → SimsTable} {k j : γ → ℕ}
    {h : γ → FinPerm} (hT : ComputableInPolyTime T encIn encSimsTable)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hh : ComputableInPolyTime h encIn encFinPerm) :
    ComputableInPolyTime (fun x => (T x).fill (k x) (j x) (h x)) encIn encSimsTable := by
  polytime [SimsTable.fill]

/-- `SimsTable.initTable` is computable in polynomial time. -/
@[fun_prop] theorem SimsTable.computableInPolyTime_initTable {b : γ → BaseOrder}
    (hb : ComputableInPolyTime b encIn encBaseOrder) :
    ComputableInPolyTime (fun x => SimsTable.initTable (b x)) encIn encSimsTable := by
  polytime [SimsTable.initTable]

end Primitives

/-! ### 2. Polynomial-time sifting (`siftStep` and `sift`) -/

private structure SiftParam where
  base : BaseOrder
  table : SimsTable

private enc_structure encSiftParam : SiftParam where
  base : encBaseOrder,
  table : encSimsTable

private structure SiftInput where
  base : BaseOrder
  table : SimsTable
  row : ℕ
  perm : FinPerm

private enc_structure encSiftInput : SiftInput where
  base : encBaseOrder,
  table : encSimsTable,
  row : encUnary,
  perm : encFinPerm

private theorem siftStep_size_inv {M : ℕ} {b : BaseOrder} {T : SimsTable}
    (hT : ∀ e ∈ T.entries, PermSizeBound M e.perm) {R : ℕ} (hb : b.deg ≤ R)
    {st : SiftState} (hrow : st.row ≤ R) (hp : PermSizeBound M st.perm) :
    (siftStep b T st).row ≤ R ∧ PermSizeBound M (siftStep b T st).perm := by
  unfold siftStep
  split_ifs with hlt
  · cases hs : T.slot st.row (st.perm.applyNat (b.point st.row)) with
    | none => exact ⟨hrow, hp⟩
    | some σ =>
      have hσ := hT _ (SimsTable.mem_entries_of_slot_eq_some hs)
      exact ⟨Nat.succ_le_of_lt (lt_of_lt_of_le hlt hb), hσ.inv.comp st.perm⟩
  · exact ⟨hrow, hp⟩

private theorem sift_size_inv {M : ℕ} {b : BaseOrder} {T : SimsTable}
    (hT : ∀ e ∈ T.entries, PermSizeBound M e.perm) {R k : ℕ} (hb : b.deg ≤ R) (hk : k ≤ R)
    {x : FinPerm} (hx : PermSizeBound M x) :
    (sift b T k x).row ≤ R ∧ PermSizeBound M (sift b T k x).perm := by
  have hiter : ∀ m (st : SiftState), st.row ≤ R → PermSizeBound M st.perm →
      ((siftStep b T)^[m] st).row ≤ R ∧ PermSizeBound M ((siftStep b T)^[m] st).perm := by
    intro m
    induction m with
    | zero => exact fun _ h1 h2 => ⟨h1, h2⟩
    | succ m ih =>
      intro st h1 h2
      rw [Function.iterate_succ_apply']
      exact siftStep_size_inv hT hb (ih st h1 h2).1 (ih st h1 h2).2
  exact hiter b.deg ⟨k, x⟩ hk hx

/-- `siftStep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_siftStep {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → BaseOrder} {T : γ → SimsTable} {st : γ → SiftState}
    (hb : ComputableInPolyTime b encIn encBaseOrder)
    (hT : ComputableInPolyTime T encIn encSimsTable)
    (hst : ComputableInPolyTime st encIn encSiftState) :
    ComputableInPolyTime (fun x => siftStep (b x) (T x) (st x)) encIn encSiftState := by
  have hslot : ComputableInPolyTime
      (fun x => (T x).slot (st x).row ((st x).perm.applyNat ((b x).point (st x).row)))
      encIn (encSilentOption encFinPerm) := by
    fun_prop
  have helim : ComputableInPolyTime
      (fun x => ((T x).slot (st x).row ((st x).perm.applyNat ((b x).point (st x).row))).elim
        (st x) fun σ => ⟨(st x).row + 1, σ.inv.comp (st x).perm⟩)
      encIn encSiftState :=
    optionElimWithInput hslot hst (by polytime)
  have hcond : ComputableInPolyTime (fun x => decide ((st x).row < (b x).deg)) encIn encBool :=
    unary_lt' (by fun_prop) (by fun_prop)
  exact (hcond.ite' helim hst).of_enc_eq fun x => by
    unfold siftStep
    by_cases hlt : (st x).row < (b x).deg
    · simp only [hlt, decide_true, ↓reduceIte]
      cases (T x).slot (st x).row ((st x).perm.applyNat ((b x).point (st x).row)) <;> rfl
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem computableInPolyTime_sift_raw :
    ComputableInPolyTime (fun inp : SiftInput => sift inp.base inp.table inp.row inp.perm)
      encSiftInput encSiftState := by
  have hpar : ComputableInPolyTime (fun inp : SiftInput => SiftParam.mk inp.base inp.table)
      encSiftInput encSiftParam := by fun_prop
  have hstep : ComputableInPolyTime
      (fun p : SiftParam × SiftState => siftStep p.1.base p.1.table p.2)
      (encProd encSiftParam encSiftState) encSiftState := by fun_prop
  have hT_bound (inp : SiftInput) :
      ∀ e ∈ inp.table.entries, PermSizeBound (encSiftInput inp).length e.perm := fun e he => by
    have hTe := (SizedListEncoding.length_elem_le (encA := encSimsEntry)
      (encL := encList encSimsEntry) inp.table.entries e he).trans
      ((encSimsTable_entries_length_le inp.table).trans (encSiftInput_table_length_le inp))
    exact (PermSizeBound.of_encFinPerm e.perm).mono ((encSimsEntry_perm_length_le e).trans hTe)
  have hdeg_le (inp : SiftInput) : inp.base.deg ≤ (encSiftInput inp).length := by
    have h := (encBaseOrder_deg_length_le inp.base).trans (encSiftInput_base_length_le inp)
    enc_len at h
  have hrow_le (inp : SiftInput) : inp.row ≤ (encSiftInput inp).length := by
    have h := encSiftInput_row_length_le inp
    enc_len at h
  exact (iterateWith_spec
    (par := fun inp : SiftInput => SiftParam.mk inp.base inp.table)
    (count := fun inp : SiftInput => inp.base.deg)
    (init := fun inp : SiftInput => SiftState.mk inp.row inp.perm)
    (step := fun p st => siftStep p.base p.table st)
    hpar (by fun_prop) (by fun_prop) hstep
    (fun inp _ st =>
      st.row ≤ (encSiftInput inp).length ∧ PermSizeBound (encSiftInput inp).length st.perm)
    (fun inp => ⟨hrow_le inp,
      (PermSizeBound.of_encFinPerm inp.perm).mono (encSiftInput_perm_length_le inp)⟩)
    (fun inp _ _ _ hinv => siftStep_size_inv (hT_bound inp) (hdeg_le inp) hinv.1 hinv.2)
    (size := fun inp =>
      let L := (encSiftInput inp).length
      2 * L + 1 + (2 * L + 1 + L * (2 * L + 1)))
    (by growth_poly)
    (fun inp _ st _ hinv => by
      have hr : st.row ≤ (encSiftInput inp).length := hinv.1
      have hp := hinv.2.enc_length_le
      enc_len [encSiftState_apply, encSiftStateFields])).1

/-- `sift` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_sift {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → BaseOrder} {T : γ → SimsTable} {k : γ → ℕ} {p : γ → FinPerm}
    (hb : ComputableInPolyTime b encIn encBaseOrder)
    (hT : ComputableInPolyTime T encIn encSimsTable)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hp : ComputableInPolyTime p encIn encFinPerm) :
    ComputableInPolyTime (fun x => sift (b x) (T x) (k x) (p x)) encIn encSiftState :=
  computableInPolyTime_sift_raw.comp (encSiftInput_mk_polyTime hb hT hk hp)

/-! ### 3. Polynomial-time worklist construction (`buildState` and `buildTable`) -/

private structure NewItemsParam where
  row : ℕ
  perm : FinPerm

private enc_structure encNewItemsParam : NewItemsParam where
  row : encUnary,
  perm : encFinPerm

private structure NewItemsInput where
  row : ℕ
  perm : FinPerm
  entries : List SimsEntry

private enc_structure encNewItemsInput : NewItemsInput where
  row : encUnary,
  perm : encFinPerm,
  entries : (encList encSimsEntry)

/-- `newItemsStep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_newItemsStep {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {h : γ → FinPerm} {acc : γ → List SiftState} {e : γ → SimsEntry}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hh : ComputableInPolyTime h encIn encFinPerm)
    (hacc : ComputableInPolyTime acc encIn (encList encSiftState))
    (he : ComputableInPolyTime e encIn encSimsEntry) :
    ComputableInPolyTime (fun x => newItemsStep (k x) (h x) (acc x) (e x))
      encIn (encList encSiftState) := by
  have hlt1 : ComputableInPolyTime (fun x => decide (k x < (e x).row)) encIn encBool :=
    unary_lt' hk (by fun_prop)
  have hcons1 : ComputableInPolyTime
      (fun x => SiftState.mk (e x).row ((h x).comp (e x).perm) :: acc x)
      encIn (encList encSiftState) := by polytime
  have hacc1 : ComputableInPolyTime
      (fun x => if k x < (e x).row then acc x else ⟨(e x).row, (h x).comp (e x).perm⟩ :: acc x)
      encIn (encList encSiftState) :=
    (hlt1.ite' hacc hcons1).of_enc_eq fun x => by
      by_cases hcond : k x < (e x).row <;>
        simp only [hcond, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hlt2 : ComputableInPolyTime (fun x => decide ((e x).row < k x)) encIn encBool :=
    unary_lt' (by fun_prop) hk
  have hcons2 : ComputableInPolyTime
      (fun x => SiftState.mk (k x) ((e x).perm.comp (h x)) ::
        (if k x < (e x).row then acc x else ⟨(e x).row, (h x).comp (e x).perm⟩ :: acc x))
      encIn (encList encSiftState) := by polytime
  exact (hlt2.ite' hacc1 hcons2).of_enc_eq fun x => by
    unfold newItemsStep
    by_cases hcond : (e x).row < k x <;>
      simp only [hcond, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem computableInPolyTime_newItems_raw :
    ComputableInPolyTime (fun inp : NewItemsInput => newItems inp.row inp.perm inp.entries)
      encNewItemsInput (encList encSiftState) := by
  have hpar : ComputableInPolyTime (fun inp : NewItemsInput => NewItemsParam.mk inp.row inp.perm)
      encNewItemsInput encNewItemsParam := by polytime
  have hlist : ComputableInPolyTime (fun inp : NewItemsInput => inp.entries)
      encNewItemsInput (encList encSimsEntry) := by polytime
  have hstep : ComputableInPolyTime
      (fun p : (NewItemsParam × List SiftState) × SimsEntry =>
        newItemsStep p.1.1.row p.1.1.perm p.1.2 p.2)
      (encProd (encProd encNewItemsParam (encList encSiftState)) encSimsEntry)
      (encList encSiftState) := by polytime
  exact foldlWith_of_bounded_growth
    (par := fun inp : NewItemsInput => NewItemsParam.mk inp.row inp.perm)
    (list := fun inp : NewItemsInput => inp.entries)
    (init := fun _ : NewItemsInput => ([] : List SiftState))
    (step := fun p acc e => newItemsStep p.row p.perm acc e)
    hpar hlist (const []) hstep
    (growth := fun inp =>
      let L := (encNewItemsInput inp).length
      2 * (2 * (2 * L + 1 + (2 * L + 1 + L * (2 * L + 1))) + 1))
    (by growth_poly)
    (fun inp acc e he => by
      set L := (encNewItemsInput inp).length
      have hkL : inp.row ≤ L := by
        have h := encNewItemsInput_row_length_le inp; enc_len at h
      have heL : (encSimsEntry e).length ≤ L :=
        (SizedListEncoding.length_elem_le (encA := encSimsEntry)
          (encL := encList encSimsEntry) inp.entries e he).trans
          (encNewItemsInput_entries_length_le inp)
      have herL : e.row ≤ L := by
        have h := (encSimsEntry_row_length_le e).trans heL; enc_len at h
      have hhB : PermSizeBound L inp.perm :=
        (PermSizeBound.of_encFinPerm inp.perm).mono (encNewItemsInput_perm_length_le inp)
      have heB : PermSizeBound L e.perm :=
        (PermSizeBound.of_encFinPerm e.perm).mono ((encSimsEntry_perm_length_le e).trans heL)
      have h1 : (encSiftState ⟨e.row, inp.perm.comp e.perm⟩).length ≤
          2 * L + 1 + (2 * L + 1 + L * (2 * L + 1)) := by
        have hp := (hhB.comp e.perm).enc_length_le
        enc_len [encSiftState_apply, encSiftStateFields]
      have h2 : (encSiftState ⟨inp.row, e.perm.comp inp.perm⟩).length ≤
          2 * L + 1 + (2 * L + 1 + L * (2 * L + 1)) := by
        have hp := (heB.comp inp.perm).enc_length_le
        enc_len [encSiftState_apply, encSiftStateFields]
      unfold newItemsStep
      split_ifs <;> enc_len)

/-- `newItems` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_newItems {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {h : γ → FinPerm} {entries : γ → List SimsEntry}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hh : ComputableInPolyTime h encIn encFinPerm)
    (hentries : ComputableInPolyTime entries encIn (encList encSimsEntry)) :
    ComputableInPolyTime (fun x => newItems (k x) (h x) (entries x))
      encIn (encList encSiftState) :=
  computableInPolyTime_newItems_raw.comp (encNewItemsInput_mk_polyTime hk hh hentries)

/-- `insertGen` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_insertGen {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → BaseOrder} {st : γ → BuildState} {it : γ → SiftState}
    (hb : ComputableInPolyTime b encIn encBaseOrder)
    (hst : ComputableInPolyTime st encIn encBuildState)
    (hit : ComputableInPolyTime it encIn encSiftState) :
    ComputableInPolyTime (fun x => insertGen (b x) (st x) (it x)) encIn encBuildState := by
  let r (x : γ) := sift (b x) (st x).table (it x).row (it x).perm
  let j (x : γ) := (r x).perm.applyNat ((b x).point (r x).row)
  have hr : ComputableInPolyTime r encIn encSiftState := by fun_prop
  have hj : ComputableInPolyTime j encIn encUnary := by fun_prop
  have hcond : ComputableInPolyTime
      (fun x => decide ((r x).row < (b x).deg) && decide (j x < (b x).deg) &&
        ((st x).table.slot (r x).row (j x)).isNone)
      encIn encBool := by
    have hdeg : ComputableInPolyTime (fun x => (b x).deg) encIn encUnary := by fun_prop
    have h1 := unary_lt' (by fun_prop : ComputableInPolyTime (fun x => (r x).row) encIn encUnary)
      hdeg
    have h2 := unary_lt' hj hdeg
    have h3 : ComputableInPolyTime (fun x => ((st x).table.slot (r x).row (j x)).isNone)
        encIn encBool := by fun_prop
    polytime
  have hthen : ComputableInPolyTime
      (fun x =>
        let T' := (st x).table.fill (r x).row (j x) (r x).perm
        BuildState.mk T' (newItems (r x).row (r x).perm T'.entries ++ (st x).pending))
      encIn encBuildState := by polytime
  exact (hcond.ite' hthen hst).of_enc_eq fun x => by
    unfold insertGen
    rfl

/-- `buildStep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_buildStep {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → BaseOrder} {st : γ → BuildState}
    (hb : ComputableInPolyTime b encIn encBaseOrder)
    (hst : ComputableInPolyTime st encIn encBuildState) :
    ComputableInPolyTime (fun x => buildStep (b x) (st x)) encIn encBuildState := by
  have hemp : ComputableInPolyTime (fun x => (st x).pending.isEmpty) encIn encBool :=
    (listIsEmpty' encSiftState).comp (by fun_prop)
  have hhead : ComputableInPolyTime (fun x => (st x).pending.headD default) encIn encSiftState :=
    listHeadDWithInput (by fun_prop) (const default)
  have htail : ComputableInPolyTime (fun x => (st x).pending.tail) encIn (encList encSiftState) :=
    (listTail encSiftState).comp (by fun_prop)
  have hcons : ComputableInPolyTime
      (fun x => insertGen (b x) ⟨(st x).table, (st x).pending.tail⟩ ((st x).pending.headD default))
      encIn encBuildState := by fun_prop
  exact (hemp.ite' hst hcons).of_enc_eq fun x => by
    unfold buildStep
    cases (st x).pending <;> rfl

/-- `buildInit` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_buildInit {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → BaseOrder} {G : γ → PermGroupGen}
    (hb : ComputableInPolyTime b encIn encBaseOrder)
    (hG : ComputableInPolyTime G encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => buildInit (b x) (G x)) encIn encBuildState := by
  polytime [buildInit]

/-- `buildFuel` is computable in polynomial time (with unary output). -/
@[fun_prop] theorem computableInPolyTime_buildFuel {γ : Type} {encIn : γ ↪ List Bool}
    {n numGens : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hnum : ComputableInPolyTime numGens encIn encUnary) :
    ComputableInPolyTime (fun x => buildFuel (n x) (numGens x)) encIn encUnary := by
  have hpow4 : ComputableInPolyTime (fun x => (n x) ^ 4) encIn encUnary :=
    (unary_pow 4).comp hn
  polytime [buildFuel]

private structure BuildInput where
  base : BaseOrder
  group : PermGroupGen

private enc_structure encBuildInput : BuildInput where
  base : encBaseOrder,
  group : encPermGroupGen

private theorem entries_length_le_two_mul_sq {b : BaseOrder} {T : SimsTable}
    (hnd : (T.entries.map fun e => (e.row, e.point)).Nodup)
    (hmem : ∀ e ∈ T.entries, e.row < b.deg ∧ (e.point < b.deg ∨ e.point = b.point e.row)) :
    T.entries.length ≤ 2 * b.deg ^ 2 := by
  let S : Finset ℕ := Finset.range b.deg ∪ ((List.range b.deg).map b.point).toFinset
  have hsub : ∀ p ∈ T.entries.map (fun e => (e.row, e.point)), p ∈ Finset.range b.deg ×ˢ S := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hr, hpt⟩ := hmem e he
    refine Finset.mem_product.2 ⟨Finset.mem_range.2 hr, ?_⟩
    rcases hpt with hlt | heq
    · exact Finset.mem_union_left _ (Finset.mem_range.2 hlt)
    · exact Finset.mem_union_right _
        (List.mem_toFinset.2 (List.mem_map.2 ⟨e.row, List.mem_range.2 hr, heq.symm⟩))
  have hle := hnd.length_le_card_of_subset hsub
  have hS : S.card ≤ 2 * b.deg := by
    have hu : S.card ≤
        (Finset.range b.deg).card + (((List.range b.deg).map b.point).toFinset).card :=
      Finset.card_union_le _ _
    have hl : (((List.range b.deg).map b.point).toFinset).card ≤ b.deg :=
      (List.toFinset_card_le _).trans (by simp only [List.length_map, List.length_range, le_refl])
    simp only [Finset.card_range] at hu
    omega
  rw [List.length_map, Finset.card_product, Finset.card_range] at hle
  calc T.entries.length ≤ b.deg * S.card := hle
    _ ≤ b.deg * (2 * b.deg) := Nat.mul_le_mul_left b.deg hS
    _ = 2 * b.deg ^ 2 := by ring

private structure BuildSizeInv (inp : BuildInput) (st : BuildState) : Prop where
  table_deg : st.table.deg = inp.base.deg
  nodup : (st.table.entries.map fun e => (e.row, e.point)).Nodup
  keys : ∀ e ∈ st.table.entries,
    e.row < inp.base.deg ∧ (e.point < inp.base.deg ∨ e.point = inp.base.point e.row)
  table_perm : ∀ e ∈ st.table.entries, PermSizeBound (encBuildInput inp).length e.perm
  pend_row : ∀ it ∈ st.pending, it.row ≤ (encBuildInput inp).length
  pend_perm : ∀ it ∈ st.pending, PermSizeBound (encBuildInput inp).length it.perm
  pend_len : st.pending.length ≤
    inp.group.gens.length + 4 * inp.base.deg ^ 2 * st.table.entries.length

private theorem buildInput_deg_le (inp : BuildInput) :
    inp.base.deg ≤ (encBuildInput inp).length := by
  have h := (encBaseOrder_deg_length_le inp.base).trans (encBuildInput_base_length_le inp)
  enc_len at h

private theorem buildInit_sizeInv (inp : BuildInput) :
    BuildSizeInv inp (buildInit inp.base inp.group) :=
  ⟨rfl, SimsTable.initTable_nodup inp.base,
    fun _ he => let ⟨_, hk, h⟩ := List.mem_map.1 he; h ▸ ⟨List.mem_range.1 hk, Or.inr rfl⟩,
    fun _ he => let ⟨_, _, h⟩ := List.mem_map.1 he; h ▸ PermSizeBound.id (buildInput_deg_le inp),
    fun _ hit => let ⟨_, _, h⟩ := List.mem_map.1 hit; h ▸ Nat.zero_le _,
    fun _ hit => let ⟨_, hg, h⟩ := List.mem_map.1 hit
      h ▸ (PermSizeBound.of_mem_permGroupGen hg).mono (encBuildInput_group_length_le inp),
    by simp only [buildInit, List.length_map, Nat.le_add_right]⟩

private theorem buildStep_sizeInv (inp : BuildInput) (st : BuildState) (hI : BuildSizeInv inp st) :
    BuildSizeInv inp (buildStep inp.base st) := by
  rcases st with ⟨T, _ | ⟨it, rest⟩⟩
  · exact hI
  · simp only [buildStep, insertGen]
    have hbL := buildInput_deg_le inp
    set r := sift inp.base T it.row it.perm
    set j := r.perm.applyNat (inp.base.point r.row)
    have hrB := sift_size_inv hI.table_perm hbL (hI.pend_row it List.mem_cons_self)
      (hI.pend_perm it List.mem_cons_self)
    split_ifs with hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hg
      obtain ⟨⟨hrlt, hjlt⟩, hnone⟩ := hg
      have hnd' := SimsTable.nodup_fill (h := r.perm) hI.nodup hnone
      have hkeys' : ∀ e ∈ (T.fill r.row j r.perm).entries,
          e.row < inp.base.deg ∧ (e.point < inp.base.deg ∨ e.point = inp.base.point e.row) :=
        fun e he => (List.mem_cons.1 he).elim (fun h => h ▸ ⟨hrlt, Or.inl hjlt⟩) (hI.keys e)
      have hTperm' : ∀ e ∈ (T.fill r.row j r.perm).entries,
          PermSizeBound (encBuildInput inp).length e.perm :=
        fun e he => (List.mem_cons.1 he).elim (fun h => h ▸ hrB.2) (hI.table_perm e)
      have hlen' := entries_length_le_two_mul_sq hnd' hkeys'
      have hnew_len := length_newItems_le r.row r.perm (T.fill r.row j r.perm).entries
      refine ⟨hI.table_deg, hnd', hkeys', hTperm',
        fun y hy => (List.mem_append.1 hy).elim
          (fun hy => let ⟨e, he, hc⟩ := mem_newItems.1 hy
            hc.elim (fun h => h.2 ▸ (hkeys' e he).1.le.trans hbL) (fun h => h.2 ▸ hrB.1))
          (fun hy => hI.pend_row y (List.mem_cons_of_mem _ hy)),
        fun y hy => (List.mem_append.1 hy).elim
          (fun hy => let ⟨e, he, hc⟩ := mem_newItems.1 hy
            hc.elim (fun h => h.2 ▸ hrB.2.comp e.perm) (fun h => h.2 ▸ (hTperm' e he).comp r.perm))
          (fun hy => hI.pend_perm y (List.mem_cons_of_mem _ hy)), ?_⟩
      have hpl := hI.pend_len
      simp only [List.length_cons, SimsTable.fill_entries] at hpl hlen'
      simp only [List.length_cons, List.length_append, SimsTable.fill_entries] at hnew_len ⊢
      have hmul : 4 * inp.base.deg ^ 2 * (T.entries.length + 1) =
          4 * inp.base.deg ^ 2 * T.entries.length + 4 * inp.base.deg ^ 2 := by ring
      omega
    · have hpl := hI.pend_len
      simp only [List.length_cons] at hpl
      exact ⟨hI.table_deg, hI.nodup, hI.keys, hI.table_perm,
        fun y hy => hI.pend_row y (List.mem_cons_of_mem _ hy),
        fun y hy => hI.pend_perm y (List.mem_cons_of_mem _ hy), by dsimp only; omega⟩

private theorem encBuildState_length_le_of_sizeInv (inp : BuildInput) (st : BuildState)
    (hI : BuildSizeInv inp st) :
    let L := (encBuildInput inp).length
    let P := 2 * L + 1 + L * (2 * L + 1)
    let E := 2 * L + 1 + (2 * L + 1 + P)
    let S := 2 * L + 1 + P
    (encBuildState st).length ≤
      2 * (2 * L + 1 + 2 * L ^ 2 * (2 * E + 1)) + 1 + (L + 8 * L ^ 4) * (2 * S + 1) := by
  set L := (encBuildInput inp).length
  set P := 2 * L + 1 + L * (2 * L + 1)
  set E := 2 * L + 1 + (2 * L + 1 + P)
  set S := 2 * L + 1 + P
  have hbL : inp.base.deg ≤ L := buildInput_deg_le inp
  have hgensL : inp.group.gens.length ≤ L :=
    (length_le_length_encList encFinPerm inp.group.gens).trans
      ((encPermGroupGen_gens_length_le inp.group).trans (encBuildInput_group_length_le inp))
  have hptL (k : ℕ) : inp.base.point k ≤ L :=
    List.getD_le_of_forall_le (fun v hv => by
      have hv' := (SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
        inp.base.points v hv).trans
        ((encBaseOrder_points_length_le inp.base).trans (encBuildInput_base_length_le inp))
      enc_len at hv') k
  have hTlen : st.table.entries.length ≤ 2 * L ^ 2 :=
    (entries_length_le_two_mul_sq hI.nodup hI.keys).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbL 2))
  have hTenc : (encList encSimsEntry st.table.entries).length ≤ 2 * L ^ 2 * (2 * E + 1) :=
    length_encList_le_mul encSimsEntry hTlen fun e he => by
      have hr : e.row ≤ L := (hI.keys e he).1.le.trans hbL
      have hpt : e.point ≤ L := (hI.keys e he).2.elim (fun h => h.le.trans hbL) (· ▸ hptL e.row)
      have hp : (encFinPerm e.perm).length ≤ P := (hI.table_perm e he).enc_length_le
      enc_len [encSimsEntry_apply, encSimsEntryFields]
  have hPlen : st.pending.length ≤ L + 8 * L ^ 4 :=
    hI.pend_len.trans (Nat.add_le_add hgensL
      ((Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hbL 2)) hTlen).trans_eq
        (by ring)))
  have hPenc : (encList encSiftState st.pending).length ≤ (L + 8 * L ^ 4) * (2 * S + 1) :=
    length_encList_le_mul encSiftState hPlen fun it hit => by
      have hr : it.row ≤ L := hI.pend_row it hit
      have hp : (encFinPerm it.perm).length ≤ P := (hI.pend_perm it hit).enc_length_le
      enc_len [encSiftState_apply, encSiftStateFields]
  have htdeg : st.table.deg ≤ L := hI.table_deg ▸ hbL
  change (encBuildState st).length ≤
    2 * (2 * L + 1 + 2 * L ^ 2 * (2 * E + 1)) + 1 + (L + 8 * L ^ 4) * (2 * S + 1)
  enc_len [encBuildState_apply, encBuildStateFields, encSimsTable_apply, encSimsTableFields]

private theorem computableInPolyTime_buildState_raw :
    ComputableInPolyTime (fun inp : BuildInput => buildState inp.base inp.group)
      encBuildInput encBuildState :=
  (iterateWith_spec
    (par := fun inp : BuildInput => inp.base)
    (count := fun inp : BuildInput => buildFuel inp.base.deg inp.group.gens.length)
    (init := fun inp : BuildInput => buildInit inp.base inp.group)
    (step := buildStep) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun inp _ st => BuildSizeInv inp st) buildInit_sizeInv
    (fun inp _ st _ => buildStep_sizeInv inp st)
    (size := fun inp =>
      let L := (encBuildInput inp).length
      let P := 2 * L + 1 + L * (2 * L + 1)
      let E := 2 * L + 1 + (2 * L + 1 + P)
      let S := 2 * L + 1 + P
      2 * (2 * L + 1 + 2 * L ^ 2 * (2 * E + 1)) + 1 + (L + 8 * L ^ 4) * (2 * S + 1))
    (by growth_poly) (fun inp _ st _ => encBuildState_length_le_of_sizeInv inp st)).1.of_enc_eq
    fun inp => by rw [buildState_eq_iterate]

/-- `buildState` is computable in polynomial time (via `iterateWith_spec` with the `O(n ^ 4)`
worklist budget). -/
@[fun_prop] theorem computableInPolyTime_buildState {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → BaseOrder} {G : γ → PermGroupGen}
    (hb : ComputableInPolyTime b encIn encBaseOrder)
    (hG : ComputableInPolyTime G encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => buildState (b x) (G x)) encIn encBuildState :=
  computableInPolyTime_buildState_raw.comp (encBuildInput_mk_polyTime hb hG)

/-- `buildTable` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_buildTable {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → BaseOrder} {G : γ → PermGroupGen}
    (hb : ComputableInPolyTime b encIn encBaseOrder)
    (hG : ComputableInPolyTime G encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => buildTable (b x) (G x)) encIn encSimsTable := by
  polytime [buildTable]

/-! ### 4. Polynomial-time Schreier-Sims group operations -/

section GroupOps

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- `strongGenSet` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_strongGenSet {T : γ → SimsTable} {k : γ → ℕ}
    (hT : ComputableInPolyTime T encIn encSimsTable)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => strongGenSet (T x) (k x)) encIn encPermGroupGen := by
  polytime [strongGenSet]

/-- `generate` is computable in polynomial time (preserving `(generate G).gens.length ≤ G.deg ^ 2`
by `generate_gens_length_le`). -/
@[fun_prop] theorem computableInPolyTime_generate {G : γ → PermGroupGen}
    (hG : ComputableInPolyTime G encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => generate (G x)) encIn encPermGroupGen := by
  polytime [generate]

/-- `prefixStabilizer` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_prefixStabilizer {b : γ → BaseOrder}
    {G : γ → PermGroupGen} {k : γ → ℕ}
    (hb : ComputableInPolyTime b encIn encBaseOrder)
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => prefixStabilizer (b x) (G x) (k x)) encIn encPermGroupGen := by
  polytime [prefixStabilizer]

/-- `stabilizer` is computable in polynomial time (preserving
`(stabilizer G u).gens.length ≤ G.deg ^ 2` by `stabilizer_gens_length_le`). -/
@[fun_prop] theorem computableInPolyTime_stabilizer {G : γ → PermGroupGen} {u : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x => stabilizer (G x) (u x)) encIn encPermGroupGen := by
  polytime [stabilizer]

/-- `kernel` is computable in polynomial time (preserving
`(kernel G w).gens.length ≤ G.deg ^ 2` by `kernel_gens_length_le`). -/
@[fun_prop] theorem computableInPolyTime_kernel {G : γ → PermGroupGen} {w : γ → List ℕ}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hw : ComputableInPolyTime w encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => kernel (G x) (w x)) encIn encPermGroupGen := by
  polytime [kernel]

/-- `memTable` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_memTable {b : γ → BaseOrder} {T : γ → SimsTable}
    {p : γ → FinPerm} (hb : ComputableInPolyTime b encIn encBaseOrder)
    (hT : ComputableInPolyTime T encIn encSimsTable)
    (hp : ComputableInPolyTime p encIn encFinPerm) :
    ComputableInPolyTime (fun x => memTable (b x) (T x) (p x)) encIn encBool := by
  polytime [memTable]

/-- `mem` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_mem {G : γ → PermGroupGen} {p : γ → FinPerm}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hp : ComputableInPolyTime p encIn encFinPerm) :
    ComputableInPolyTime (fun x => mem (G x) (p x)) encIn encBool := by
  polytime [mem]

/-- `liftStep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_liftStep {T : γ → SimsTable} {w : γ → List ℕ}
    {π' cur : γ → FinPerm} {i : γ → ℕ}
    (hT : ComputableInPolyTime T encIn encSimsTable)
    (hw : ComputableInPolyTime w encIn (encList encUnary))
    (hπ' : ComputableInPolyTime π' encIn encFinPerm)
    (hcur : ComputableInPolyTime cur encIn encFinPerm)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => liftStep (T x) (w x) (π' x) (cur x) (i x))
      encIn encFinPerm := by
  have hslot : ComputableInPolyTime
      (fun x => (T x).slot (i x) ((cur x).inv.applyNat ((w x).getD ((π' x).applyNat (i x)) 0)))
      encIn (encSilentOption encFinPerm) := by polytime
  exact (optionElimWithInput (body := fun x σ => (cur x).comp σ) hslot hcur (by polytime)).of_enc_eq
    fun x => by
    unfold liftStep
    cases (T x).slot (i x) ((cur x).inv.applyNat ((w x).getD ((π' x).applyNat (i x)) 0)) <;> rfl

end GroupOps

private structure LiftParam where
  table : SimsTable
  window : List ℕ
  idxPerm : FinPerm

private enc_structure encLiftParam : LiftParam where
  table : encSimsTable,
  window : (encList encUnary),
  idxPerm : encFinPerm

private structure LiftInput where
  group : PermGroupGen
  window : List ℕ
  idxPerm : FinPerm

private enc_structure encLiftInput : LiftInput where
  group : encPermGroupGen,
  window : (encList encUnary),
  idxPerm : encFinPerm

private theorem computableInPolyTime_lift_raw :
    ComputableInPolyTime (fun inp : LiftInput => lift inp.group inp.window inp.idxPerm)
      encLiftInput encFinPerm := by
  have hpar : ComputableInPolyTime
      (fun inp : LiftInput =>
        LiftParam.mk (buildTable (BaseOrder.windowFirst inp.group.deg inp.window) inp.group)
          inp.window inp.idxPerm)
      encLiftInput encLiftParam := by fun_prop
  have hlist : ComputableInPolyTime (fun inp : LiftInput => List.range inp.window.length)
      encLiftInput (encList encUnary) := by polytime
  have hstep : ComputableInPolyTime
      (fun p : (LiftParam × FinPerm) × ℕ =>
        liftStep p.1.1.table p.1.1.window p.1.1.idxPerm p.1.2 p.2)
      (encProd (encProd encLiftParam encFinPerm) encUnary) encFinPerm := by
    have hfst := (fst (encProd encLiftParam encFinPerm) encUnary).fst'
    exact computableInPolyTime_liftStep (encLiftParam_table_polyTime hfst)
      (encLiftParam_window_polyTime hfst) (encLiftParam_idxPerm_polyTime hfst)
      ((fst (encProd encLiftParam encFinPerm) encUnary).snd') (snd _ _)
  exact foldlWith_inv
    (par := fun inp : LiftInput =>
      LiftParam.mk (buildTable (BaseOrder.windowFirst inp.group.deg inp.window) inp.group)
        inp.window inp.idxPerm)
    (list := fun inp : LiftInput => List.range inp.window.length)
    (init := fun inp : LiftInput => FinPerm.id inp.group.deg)
    (step := fun p cur i => liftStep p.table p.window p.idxPerm cur i)
    hpar hlist (by fun_prop) hstep
    (fun inp cur => PermSizeBound inp.group.deg cur)
    (fun inp => PermSizeBound.id le_rfl)
    (fun inp cur i _ hcur => by
      unfold liftStep
      cases (buildTable (BaseOrder.windowFirst inp.group.deg inp.window) inp.group).slot i
          (cur.inv.applyNat (inp.window.getD (inp.idxPerm.applyNat i) 0)) with
      | none => exact hcur
      | some σ => exact hcur.comp σ)
    (size := fun inp =>
      let L := (encLiftInput inp).length
      2 * L + 1 + L * (2 * L + 1))
    (by growth_poly)
    (fun inp cur hcur => by
      have hdegL : inp.group.deg ≤ (encLiftInput inp).length := by
        have h := (encPermGroupGen_deg_length_le inp.group).trans
          (encLiftInput_group_length_le inp)
        enc_len at h
      exact (hcur.mono hdegL).enc_length_le)

/-- `lift` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_lift {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → PermGroupGen} {w : γ → List ℕ} {π' : γ → FinPerm}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hw : ComputableInPolyTime w encIn (encList encUnary))
    (hπ' : ComputableInPolyTime π' encIn encFinPerm) :
    ComputableInPolyTime (fun x => lift (G x) (w x) (π' x)) encIn encFinPerm :=
  computableInPolyTime_lift_raw.comp (encLiftInput_mk_polyTime hG hw hπ')

/-- `orbitsStep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_orbitsStep {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → PermGroupGen} {parts : γ → List (List ℕ)} {p : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hparts : ComputableInPolyTime parts encIn (encList (encList encUnary)))
    (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun x => orbitsStep (G x) (parts x) (p x))
      encIn (encList (encList encUnary)) := by
  polytime [orbitsStep]

private structure OrbitsInput where
  group : PermGroupGen
  window : List ℕ

private enc_structure encOrbitsInput : OrbitsInput where
  group : encPermGroupGen,
  window : (encList encUnary)

private theorem computableInPolyTime_orbits_raw :
    ComputableInPolyTime (fun inp : OrbitsInput => orbits inp.group inp.window)
      encOrbitsInput (encList (encList encUnary)) := by
  have hstep : ComputableInPolyTime
      (fun p : (PermGroupGen × List (List ℕ)) × ℕ => orbitsStep p.1.1 p.1.2 p.2)
      (encProd (encProd encPermGroupGen (encList (encList encUnary))) encUnary)
      (encList (encList encUnary)) := by polytime
  exact foldlWith_of_bounded_growth (by polytime) (by polytime) (const []) hstep
    (growth := fun inp =>
      let L := (encOrbitsInput inp).length
      2 * (L * (2 * L + 1)) + 1)
    (by growth_poly)
    (fun inp parts p _ => by
      set L := (encOrbitsInput inp).length
      have hdegL : inp.group.deg ≤ L := by
        have h := (encPermGroupGen_deg_length_le inp.group).trans
          (encOrbitsInput_group_length_le inp)
        enc_len at h
      have hpts : ∀ y ∈ orbitPoints inp.group p, y < inp.group.deg := fun y hy => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
        exact schreierOrbit_point_lt inp.group p e he
      have hlen : (orbitPoints inp.group p).length ≤ L := by
        have hcard := (schreierOrbit_nodup_points inp.group p).length_le_card_of_subset
          (s := Finset.range inp.group.deg) fun y hy => Finset.mem_range.2 (hpts y hy)
        rw [Finset.card_range] at hcard
        exact hcard.trans hdegL
      have horb : (encList encUnary (orbitPoints inp.group p)).length ≤ L * (2 * L + 1) :=
        length_encList_unary_le hlen fun y hy => (hpts y hy).le.trans hdegL
      unfold orbitsStep
      split_ifs
      · omega
      · enc_len)

/-- `orbits` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_orbits {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → PermGroupGen} {w : γ → List ℕ}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hw : ComputableInPolyTime w encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => orbits (G x) (w x)) encIn (encList (encList encUnary)) :=
  computableInPolyTime_orbits_raw.comp (encOrbitsInput_mk_polyTime hG hw)

/-- `restrictPerm` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_restrictPerm {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → List ℕ} {p : γ → FinPerm}
    (hw : ComputableInPolyTime w encIn (encList encUnary))
    (hp : ComputableInPolyTime p encIn encFinPerm) :
    ComputableInPolyTime (fun x => restrictPerm (w x) (p x)) encIn encFinPerm :=
  encFinPerm_mk_polyTime (by polytime)
    (mapWithInput hw (idxOfWithInput (hw.comp (fst encIn encUnary))
      (FinPerm.computableInPolyTime_applyNat (hp.comp (fst encIn encUnary)) (snd encIn encUnary))))

/-- `restrictGroupRaw` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_restrictGroupRaw {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → List ℕ} {G : γ → PermGroupGen}
    (hw : ComputableInPolyTime w encIn (encList encUnary))
    (hG : ComputableInPolyTime G encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => restrictGroupRaw (w x) (G x)) encIn encPermGroupGen := by
  polytime [restrictGroupRaw]

/-- `restrictGroup` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_restrictGroup {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → List ℕ} {G : γ → PermGroupGen}
    (hw : ComputableInPolyTime w encIn (encList encUnary))
    (hG : ComputableInPolyTime G encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => restrictGroup (w x) (G x)) encIn encPermGroupGen := by
  polytime [restrictGroup]

end Cslib.Algorithms.GraphIsomorphism.Babai.Sims
