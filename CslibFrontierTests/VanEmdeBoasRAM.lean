/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.CellProbe
public import CslibFrontier.DataStructure.VanEmdeBoas.Insert
public import CslibFrontier.DataStructure.OrderedSet.ExtractMin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
Native Word-RAM and cell-probe van Emde Boas non-vacuous theorem witnesses on hostile nonzero
memory (`fixtureTree`, `staleEmptyMemory`, `initStart`), covering all six operations,
`OrderedSet.spec`, cell-probe bridges, and noncanonical flag rejection.
-/

@[expose] public section

namespace CslibFrontierTests.VanEmdeBoasRAM

open Cslib
open Cslib.WordRAM
open Cslib.DataStructure.VanEmdeBoas
open Cslib.DataStructure Cslib.DataStructure.VanEmdeBoas.WordRAM

/-- The test tree represents exactly the three keys zero, one and three. -/
def fixtureTree : Tree 1 := (((Tree.empty 1).insert 0).insert 1).insert 3

/-- Concrete headers for the represented test tree. -/
def fixtureWords : List ℕ :=
  [1, 0, 3, 2, 5, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0]

-- A fake occupied leaf immediately beyond the tree would make the old unguarded program
-- report key 4 as present. All other unowned cells are deliberately nonzero/stale.
/-- The fixture's tree region, a hostile fake leaf, and nonzero unowned memory. -/
def poisonedMemory (a : ℕ) : ℕ :=
  if 8 ≤ a ∧ a < 28 then fixtureWords[a - 8]!
  else if a = 28 then 1 else if a ∈ [29, 30, 31, 32] then 0 else 173

/-- A fully fitting eight-bit caller with nonzero stale scratch registers. -/
def caller (query : ℕ) : Data 32 where
  regs i := if i = root then 8 else if i = arg then query else if i = tag then 1 else 173
  mem := poisonedMemory

/-- A concrete valid represented instance, including deliberately hostile outside memory. -/
theorem fixture_valid : fixtureTree.Valid := by
  unfold fixtureTree
  iterate 3 apply Tree.valid_insert (hx := by decide)
  exact Tree.valid_empty 1

/-- The recursive memory hypothesis is inhabited by the finite nonzero-background fixture. -/
theorem fixture_represented : Rep fixtureTree 8 poisonedMemory := by
  refine ⟨?_, ?_, ?_⟩
  · change Header 1 (some (0, 3)) 8 poisonedMemory
    unfold Header
    decide
  · change Header 0 (some (0, 1)) 13 poisonedMemory
    unfold Header
    decide
  · intro i
    fin_cases i <;> change Header 0 (some (1, 1)) _ poisonedMemory <;>
      unfold Header <;> decide

/-- The represented fixture satisfies the machine's global bounded-memory hypothesis. -/
theorem caller_bounded (query : ℕ) (hq : Fits 8 query) : (caller query).Bounded 8 := by
  constructor
  · intro i
    simp only [caller]
    split_ifs <;> first | exact hq | decide
  · intro a
    simp only [caller, poisonedMemory]
    split_ifs with htree
    · obtain ⟨hlo, hhi⟩ := htree
      interval_cases a <;> decide
    · decide
    · decide
    · decide

/-- The complete flat-call membership theorem applies to every fitting query on hostile outside
memory, binding the halting state `z` directly to the run. -/
theorem fixture_call (query : ℕ) (hq : Fits 8 query) :
    ∃ (z : Data 32) (m : ℕ), m + 1 ≤ 74 ∧
      Runs 8 (program.program out) ⟨0, caller query⟩ ⟨program.size, z⟩ m ∧
      step 8 (program.program out) ⟨program.size, z⟩ =
        .halt (if fixtureTree.member query then 1 else 0) ∧
      z.Bounded 8 ∧ Rep fixtureTree 8 z.mem ∧ z.regs root = 8 ∧
      z.regs found = (if fixtureTree.member query then 1 else 0) ∧
      z.mem = poisonedMemory :=
  member_executes (caller_bounded query hq) fixture_valid fixture_represented
    (by decide) (by simp +decide [caller]) (by simp +decide [caller])
    (by simp +decide [caller])

-- Empty extrema may be stale even inside the represented interval.
private def staleEmptyMemory (a : ℕ) : ℕ :=
  if a ∈ [8, 13, 18, 23, 16, 17, 21, 22, 26, 27] then 0
  else if a = 11 then 2 else if a = 12 then 5 else 173

example : Rep (Tree.empty 1) 8 staleEmptyMemory := by
  refine ⟨?_, ?_, ?_⟩
  · change Header 1 none 8 staleEmptyMemory
    unfold Header
    decide
  · change Header 0 none 13 staleEmptyMemory
    unfold Header
    decide
  · intro i
    fin_cases i <;> change Header 0 none _ staleEmptyMemory <;> unfold Header <;> decide

/-- Initial state for depth-1 initialization at base 8 on hostile nonzero memory (`173`). -/
def initStart : Data 32 where
  regs i := if i = root then 8 else if i = depth then 1 else 173
  mem _ := 173

theorem initStart_bounded : initStart.Bounded 8 := by
  refine ⟨fun i => ?_, fun a => ?_⟩
  · simp only [initStart]
    split_ifs <;> decide
  · change Fits 8 173
    decide

/-- Non-vacuous instantiation of `init_executes` on hostile nonzero memory. -/
theorem fixture_init_executes :
    ∃ n ≤ 205, Executes 8 (initProgram.program out) ⟨0, initStart⟩ 28 n :=
  init_executes (base := 8) (d := 1) initStart_bounded (by decide) rfl rfl

private theorem bounded_set {x : Data 32} (hx : x.Bounded 8) (r : Fin 32) {v : ℕ}
    (hv : Fits 8 v) : (x.set r v).Bounded 8 := by
  refine ⟨fun i => ?_, hx.2⟩
  simp only [Data.set_regs, Function.update_apply]
  split_ifs
  · exact hv
  · exact hx.1 i

/-- Non-vacuous instantiation of `insert_executes` on the fixture tree, binding the halting state
`z` directly to the run with `Rep (fixtureTree.insert 2)` and memory framing. -/
theorem fixture_insert_executes :
    ∃ (z : Data 32) (m : ℕ), m + 1 ≤ 94 ∧
      Runs 8 (program.program out) ⟨0, (caller 2).set tag 0⟩ ⟨program.size, z⟩ m ∧
      step 8 (program.program out) ⟨program.size, z⟩ = .halt 0 ∧
      z.Bounded 8 ∧ Rep (fixtureTree.insert 2) 8 z.mem ∧
      z.regs root = 8 ∧ z.regs stackBase = (caller 2).regs stackBase ∧
      (∀ a, a < 8 ∨ 28 ≤ a → z.mem a = poisonedMemory a) :=
  insert_executes (key := 2)
    (bounded_set (caller_bounded 2 (by decide)) tag (by decide))
    fixture_valid fixture_represented (by decide) (by decide) rfl rfl rfl

/-- Key `2` is absent before insertion, present in `fixtureTree.insert 2`, and not represented by
the untouched `poisonedMemory` (ruling out a no-op insertion program). -/
theorem fixture_insert_nontrivial :
    fixtureTree.member 2 = false ∧ (fixtureTree.insert 2).member 2 = true ∧
      ¬ Rep (fixtureTree.insert 2) 8 poisonedMemory := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  have hc := h.2.2 1
  change Header 0 (some (0, 1)) 23 poisonedMemory at hc
  have hmin : poisonedMemory 24 = 0 := hc.2.1.1
  have hactual : poisonedMemory 24 = 1 := by decide
  omega

/-- Non-vacuous instantiation of `successor_executes` on the fixture tree, binding the halting
state `z` directly to the run with canonical `found`, `Rep fixtureTree`, and memory framing. -/
theorem fixture_successor_executes (query : ℕ) (hq : Fits 8 query) :
    ∃ (z : Data 32) (m : ℕ), m + 1 ≤ 152 ∧
      Runs 8 (program.program out)
        ⟨0, ((caller query).set stackBase 28).set tag 2⟩ ⟨program.size, z⟩ m ∧
      step 8 (program.program out) ⟨program.size, z⟩ = .halt (z.regs out) ∧
      z.Bounded 8 ∧ Rep fixtureTree 8 z.mem ∧
      z.regs root = 8 ∧ z.regs stackBase = 28 ∧ z.regs sp = 28 ∧
      z.regs found = (if (fixtureTree.successor query).isSome then 1 else 0) ∧
      (if z.regs found = 0 then none else some (z.regs out)) =
        fixtureTree.successor query ∧
      (∀ a, a < 28 ∨ 32 ≤ a → z.mem a = poisonedMemory a) :=
  successor_executes (d := 1) (w := 8) (base := 8) (stackBase₀ := 28) (query := query)
    (bounded_set (bounded_set (caller_bounded query hq) stackBase (by decide)) tag (by decide))
    fixture_valid fixture_represented (by decide) (by decide) rfl rfl rfl rfl

private example :
    (∃ (z : Data 32) (m : ℕ), m + 1 ≤ 152 ∧
      Runs 8 (program.program out)
        ⟨0, ((caller 1).set stackBase 28).set tag 2⟩ ⟨program.size, z⟩ m ∧
      step 8 (program.program out) ⟨program.size, z⟩ = .halt 3 ∧
      z.regs found = 1 ∧ z.regs out = 3 ∧ Rep fixtureTree 8 z.mem) ∧
    (∃ (z : Data 32) (m : ℕ), m + 1 ≤ 152 ∧
      Runs 8 (program.program out)
        ⟨0, ((caller 3).set stackBase 28).set tag 2⟩ ⟨program.size, z⟩ m ∧
      step 8 (program.program out) ⟨program.size, z⟩ = .halt (z.regs out) ∧
      z.regs found = 0 ∧ Rep fixtureTree 8 z.mem) := by
  constructor
  · obtain ⟨z, m, hm, hruns, hhalt, _, hrep, _, _, _, hfound, hans, _⟩ :=
      fixture_successor_executes 1 (by decide)
    have hs1 : fixtureTree.successor 1 = some 3 := by decide
    rw [hs1] at hfound hans
    have hf1 : z.regs found = 1 := hfound
    have ho3 : z.regs out = 3 := by
      rw [hf1] at hans
      simpa using hans
    exact ⟨z, m, hm, hruns, ho3 ▸ hhalt, hf1, ho3, hrep⟩
  · obtain ⟨z, m, hm, hruns, hhalt, _, hrep, _, _, _, hfound, _, _⟩ :=
      fixture_successor_executes 3 (by decide)
    have hs3 : fixtureTree.successor 3 = none := by decide
    rw [hs3] at hfound
    exact ⟨z, m, hm, hruns, hhalt, hfound, hrep⟩

/-- Binding `z` via `Runs` rejects a corrupted successor program that overwrites `mem[0]` and sets
`found := 1` on the `none` query `3` (neither canonical `found = 0` nor memory framing can hold).
-/
theorem corrupted_successor_rejected :
    let badCode : Code .standard 32 :=
      .seq (.seq (.seq (.op (.const zero 0)) (.op (.store zero zero)))
        (.op (.const found 1))) (.op (.const out 0))
    let s₀ := ((caller 3).set stackBase 28).set tag 2
    ¬ ∃ (z : Data 32) (m : ℕ),
        Runs 8 (badCode.program out) ⟨0, s₀⟩ ⟨badCode.size, z⟩ m ∧
        step 8 (badCode.program out) ⟨badCode.size, z⟩ = .halt (z.regs out) ∧
        (z.regs found = 0 ∨ ∀ a, a < 28 ∨ 32 ≤ a → z.mem a = poisonedMemory a) := by
  intro badCode s₀ ⟨z, m, hruns, hhalt, hbad_post⟩
  let s₁ := s₀.set zero 0
  let s₂ := s₁.write 0 0
  let s₃ := s₂.set found 1
  let s₄ := s₃.set out 0
  have h1 : WordRAM.Exec (B := .standard) 8 (.op (.const zero 0)) s₀ s₁ 1 :=
    .op (by simp [s₁, Op.eval_const, Data.put_of_fits (fits_zero 8)])
  have h2 : WordRAM.Exec (B := .standard) 8 (.op (.store zero zero)) s₁ s₂ 1 :=
    .op (by simp [s₁, s₂, Op.eval_store, Data.set_regs])
  have h3 : WordRAM.Exec (B := .standard) 8 (.op (.const found 1)) s₂ s₃ 1 :=
    .op (by simp [s₃, Op.eval_const, Data.put_of_fits (show Fits 8 1 by decide)])
  have h4 : WordRAM.Exec (B := .standard) 8 (.op (.const out 0)) s₃ s₄ 1 :=
    .op (by simp [s₄, Op.eval_const, Data.put_of_fits (fits_zero 8)])
  have hbad : WordRAM.Exec 8 badCode s₀ s₄ 4 := ((h1.seq h2).seq h3).seq h4
  have hm : m = 4 := by
    have heq := (hbad.executes out).unique ⟨⟨badCode.size, z⟩, m, hruns, hhalt, rfl⟩
    omega
  subst hm
  have hruns_det : ∀ {n : ℕ} {a b₁ b₂ : State 32},
      Runs 8 (badCode.program out) a b₁ n → Runs 8 (badCode.program out) a b₂ n → b₁ = b₂ := by
    intro n
    induction n with
    | zero =>
      intro a b₁ b₂ hr₁ hr₂
      exact hr₁.zero.symm.trans hr₂.zero
    | succ n ih =>
      intro a b₁ b₂ hr₁ hr₂
      obtain ⟨u₁, hu₁, hr₁'⟩ := hr₁.succ'
      obtain ⟨u₂, hu₂, hr₂'⟩ := hr₂.succ'
      have hu : u₁ = u₂ := Outcome.next.inj (hu₁.symm.trans hu₂)
      exact ih (hu ▸ hr₁') hr₂'
  have hz : z = s₄ := congrArg State.data (hruns_det hruns (hbad.runs_program out))
  rcases hbad_post with hfound | hframe
  · have hf1 : s₄.regs found = 1 := by simp +decide [s₄, s₃, Data.set_regs]
    rw [hz, hf1] at hfound
    omega
  · have hmem0 : s₄.mem 0 = 0 := by simp [s₄, s₃, s₂, Data.set_mem, Data.write_mem]
    have hp0 : poisonedMemory 0 = 173 := by decide
    have h0 := hframe 0 (Or.inl (by omega))
    rw [hz, hmem0, hp0] at h0
    omega

/-- Non-vacuous instantiation of `predecessor_call` on the fixture tree with hostile outside
memory. -/
theorem fixture_predecessor_call (query : ℕ) (hq : Fits 8 query) :
    ∃ (z : Data 32) (n : ℕ), n + 1 ≤ 160 ∧
      WordRAM.Exec 8 program (((caller query).set stackBase 28).set tag 4) z n ∧
      z.Bounded 8 ∧ Rep fixtureTree 8 z.mem ∧
      z.regs root = 8 ∧ z.regs stackBase = 28 ∧ z.regs sp = 28 ∧
      z.regs found = (if (fixtureTree.predecessor query).isSome then 1 else 0) ∧
      (if z.regs found = 0 then none else some (z.regs out)) =
        fixtureTree.predecessor query ∧
      (∀ a, a < 28 ∨ 32 ≤ a → z.mem a = poisonedMemory a) :=
  predecessor_call (d := 1) (w := 8) (base := 8) (stackBase₀ := 28) (query := query)
    (bounded_set (bounded_set (caller_bounded query hq) stackBase (by decide)) tag (by decide))
    fixture_valid fixture_represented (by decide) (by decide) rfl rfl rfl rfl

/-- Non-vacuous instantiation of `erase_call` on the fixture tree with hostile outside memory. -/
theorem fixture_erase_call (key : ℕ) (hk : Fits 8 key) :
    ∃ (z : Data 32) (n : ℕ), n + 1 ≤ 176 ∧
      WordRAM.Exec 8 program (((caller key).set stackBase 28).set tag 3) z n ∧
      z.Bounded 8 ∧ Rep (fixtureTree.erase key) 8 z.mem ∧
      z.regs root = 8 ∧ z.regs stackBase = 28 ∧ z.regs sp = 28 ∧
      z.regs out = 0 ∧
      (∀ a, (a < 8 ∨ 28 ≤ a) → (a < 28 ∨ 29 ≤ a) → z.mem a = poisonedMemory a) :=
  erase_call (d := 1) (w := 8) (base := 8) (stackBase₀ := 28) (key := key)
    (bounded_set (bounded_set (caller_bounded key hk) stackBase (by decide)) tag (by decide))
    fixture_valid fixture_represented (by decide) (by decide) rfl rfl rfl rfl

/-- Non-vacuous instantiation of `minimum_call` on the fixture tree. -/
theorem fixture_minimum_call :
    ∃ (z : Data 32) (n : ℕ), n + 1 ≤ 29 ∧
      WordRAM.Exec 8 program ((caller 0).set tag 5) z n ∧
      z.Bounded 8 ∧ Rep fixtureTree 8 z.mem ∧
      z.regs root = 8 ∧ z.regs stackBase = (caller 0).regs stackBase ∧
      z.regs found = 1 ∧
      (if z.regs found = 0 then none else some (z.regs out)) = some 0 ∧
      z.mem = poisonedMemory :=
  minimum_call (d := 1) (w := 8) (base := 8)
    (bounded_set (caller_bounded 0 (by decide)) tag (by decide))
    fixture_represented (by decide) rfl rfl

/-- Adaptive client exercising all six operations (`insert`, `member`, `minimum`, `successor`,
`predecessor`, `erase`) on `spec 1 8`. -/
def sampleAdaptiveClient : (spec 1 8).Client (Option ℕ) :=
  .liftBind (.insert 1) fun _ =>
    .liftBind (.insert 3) fun _ =>
      .liftBind (.successor 0) fun s0 =>
        let nextKey := match s0 with
          | some 1 => 2
          | _ => 0
        .liftBind (.insert nextKey) fun _ =>
          .liftBind (.member nextKey) fun hasNext =>
            .liftBind .minimum fun m =>
              let eraseKey := if hasNext then m.getD 0 else 0
              .liftBind (.erase eraseKey) fun _ =>
                .liftBind (.member eraseKey) fun stillPresent =>
                  .liftBind (.predecessor (if stillPresent then 2 else 3)) fun p3 =>
                    .pure p3

/-- Non-vacuous instantiation of `run_initialized` combining `initProgram` with the adaptive
six-operation client `sampleAdaptiveClient` on hostile initial memory. -/
theorem sampleAdaptiveClient_run_initialized :
    ∃ x₀ n_init y traces,
      n_init + 1 ≤ 205 ∧
      WordRAM.Exec 8 initProgram initStart x₀ n_init ∧
      SetRep 1 8 28 8 (∅ : Finset ℕ) x₀ ∧
      DataStructure.Executes ((dynamicProgram 1 8).ExecOp 8) sampleAdaptiveClient x₀
        ((spec 1 8).clientResult (∅ : Finset ℕ) sampleAdaptiveClient) y traces ∧
      SetRep 1 8 28 8 ((spec 1 8).clientState (∅ : Finset ℕ) sampleAdaptiveClient) y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
        ((spec 1 8).clientHistory (∅ : Finset ℕ) sampleAdaptiveClient).length * 179 ∧
      (∀ j, j < 8 ∨ 36 ≤ j → y.mem j = initStart.mem j) :=
  run_initialized (d := 1) (w := 8) (base := 8)
    initStart_bounded (by decide) rfl rfl sampleAdaptiveClient
    (by
      dsimp only [spec, DataStructure.StateTransitionSpec.clientHistory,
        DataStructure.StateTransitionSpec.runClient,
        DataStructure.StateTransitionSpec.ValidHistory,
        sampleAdaptiveClient, OrderedSet.least, OrderedSet.successor, OrderedSet.predecessor,
        OrderedSet.greatest]
      refine ⟨by decide, by decide, by decide, by decide, by decide, trivial,
        by decide, by decide, by decide, trivial⟩)

private example :
    (spec 1 8).clientHistory (∅ : Finset ℕ) sampleAdaptiveClient =
      [.insert 1, .insert 3, .successor 0, .insert 2, .member 2, .minimum,
        .erase 1, .member 1, .predecessor 3] ∧
    (spec 1 8).clientResult (∅ : Finset ℕ) sampleAdaptiveClient = some 2 :=
  ⟨rfl, rfl⟩

/-- The native Boolean parser rejects a noncanonical flag. -/
example : (dynamicProgram 1 8).decode (.member 0) (fun _ => 7) = none := by
  decide

/-! ## Shared `OrderedSet.spec` Word-RAM and Cell-Probe bridge tests -/

/-- Adaptive `OrderedSet.spec (Fin 4)` client inserting two keys and running the shared
`OrderedSet.extractMin` client. -/
def orderedSetExtractClient :
    (OrderedSet.spec (Fin (universeSize 1))).Client (Option (Fin (universeSize 1))) := do
  let _ ← PFunctor.FreeM.lift (P := (OrderedSet.spec (Fin (universeSize 1))).signature)
    (.insert ⟨3, by decide⟩)
  let _ ← PFunctor.FreeM.lift (P := (OrderedSet.spec (Fin (universeSize 1))).signature)
    (.insert ⟨1, by decide⟩)
  OrderedSet.extractMin

/-- Non-vacuous instantiation of `orderedSetImpl` / `orderedSetCertificate` on the shared
`OrderedSet.extractMin` adaptive client at `d = 1, w = 8, base = 8`. -/
theorem orderedSet_extractMin_wordRAM :
    ∃ x₀ n_init y traces,
      n_init + 1 ≤ 205 ∧
      WordRAM.Exec 8 initProgram initStart x₀ n_init ∧
      DataStructure.Executes
        (((orderedSetImpl (d := 1) (w := 8) (base := 8) (by decide)).toDynamicProgram
          (orderedSetRecoding (by decide))).ExecOp 8)
        orderedSetExtractClient x₀ (some ⟨1, by decide⟩) y traces ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤ 4 * 179 := by
  have ha : Fits 8 (8 + span 1 + 4 * (1 + 1)) := by decide
  obtain ⟨x₀, n_init, hn, he_init, hbdd, hrep, hr, hstk, _, _⟩ :=
    init_call (d := 1) (w := 8) (base := 8) initStart_bounded ha rfl rfl
  have hx₀ : (orderedSetCertificate ha).rep ∅ x₀ :=
    ⟨hbdd, hr, hstk, Tree.empty 1, Tree.valid_empty 1, Tree.finElements_empty 1, hrep⟩
  have hv_all := (OrderedSet.spec (Fin (universeSize 1))).validHistory_of_forall_valid
    (fun _ _ => trivial) ∅
    ((OrderedSet.spec (Fin (universeSize 1))).clientHistory ∅ orderedSetExtractClient)
  obtain ⟨y, traces, he, _, hcost⟩ :=
    (orderedSetCertificate ha).run_client_const (orderedSet_instruction_bound ha)
      orderedSetExtractClient hx₀ hv_all
  have hres : (OrderedSet.spec (Fin (universeSize 1))).clientResult ∅ orderedSetExtractClient =
      some ⟨1, by decide⟩ := by
    decide
  have hlen :
      ((OrderedSet.spec (Fin (universeSize 1))).clientHistory ∅ orderedSetExtractClient).length =
        4 := by
    decide
  rw [hres] at he
  rw [hlen] at hcost
  exact ⟨x₀, n_init, y, traces, hn, he_init, he, hcost⟩

/-- Non-vacuous instantiation of the six-operation cell-probe bridge (`cellProbe_seq_spec` and
`cellProbe_simInit_spec`) at `d = 1, w = 8, base = 8` (`30` cells of `8` bits, `≤ 181` probes/op).
-/
theorem fixture_cellProbe_sixOp :
    let ha : Fits 8 (8 + span 1 + 4 * (1 + 1)) := by decide
    let ops : List Operation :=
      [.insert 3, .insert 1, .minimum, .predecessor 3, .erase 1, .successor 0]
    ((cellProbe ha).1.runSeq ops).1 = ((spec 1 8).run ∅ ops).2 ∧
    (cellProbe ha).1.seqProbes ops ≤ 6 * 181 ∧
    ((stateTransitionImpl ha).simInit (mkInitData 8 1)).probes (fun _ => 0) ≤ 235 := by
  have ha : Fits 8 (8 + span 1 + 4 * (1 + 1)) := by decide
  let ops : List Operation :=
    [.insert 3, .insert 1, .minimum, .predecessor 3, .erase 1, .successor 0]
  have hv : (spec 1 8).ValidHistory ∅ ops := by
    dsimp only [ops, spec, DataStructure.StateTransitionSpec.ValidHistory]
    refine ⟨by decide, by decide, trivial, ?_, ?_, ?_, trivial⟩
    · change 3 < 2 ^ 8; decide
    · change 1 < 2 ^ 8; decide
    · change 0 < 2 ^ 8; decide
  obtain ⟨htr, hpr⟩ := cellProbe_seq_spec ha ops hv
  obtain ⟨_, hinit⟩ := cellProbe_simInit_spec ha
  exact ⟨htr, hpr, hinit⟩

/-- Non-vacuous instantiation of the `OrderedSet.spec (Fin 4)` cell-probe bridge
(`orderedSetCellProbe_client_spec`, `orderedSetCellProbe_simInit_spec`, `orderedSetCellProbeWide`,
and zero-potential worst-case bounds) on `orderedSetExtractClient`. -/
theorem fixture_orderedSet_cellProbe :
    let ha : Fits 8 (8 + span 1 + 4 * (1 + 1)) := by decide
    (∃ m' traces,
      DataStructure.Executes (DataStructure.CellProbe.ExecOp (orderedSetCellProbe ha).1)
        orderedSetExtractClient (orderedSetCellProbe ha).1.init (some ⟨1, by decide⟩) m' traces ∧
      (∀ tr ∈ traces, tr.probes ≤ 181) ∧
      DataStructure.total DataStructure.CellProbe.OperationTrace.probes traces ≤ 4 * 181) ∧
    ((orderedSetImpl ha).simInit (mkInitData 8 1)).probes (fun _ => 0) ≤ 235 ∧
    (∀ m, (orderedSetCellProbe ha).2.val.potential m = 0) ∧
    (∀ m, (orderedSetCellProbeWide ha).2.val.potential m = 0) ∧
    (∀ s o, (orderedSetCellProbeWide ha).2.val.charge s o = 179) := by
  have ha : Fits 8 (8 + span 1 + 4 * (1 + 1)) := by decide
  obtain ⟨m', traces, he, _, hstep, hpr⟩ :=
    orderedSetCellProbe_client_spec ha orderedSetExtractClient
  have hres : (OrderedSet.spec (Fin (universeSize 1))).clientResult ∅ orderedSetExtractClient =
      some ⟨1, by decide⟩ := by
    decide
  have hlen :
      ((OrderedSet.spec (Fin (universeSize 1))).clientHistory ∅ orderedSetExtractClient).length =
        4 := by
    decide
  rw [hres] at he
  rw [hlen] at hpr
  exact ⟨⟨m', traces, he, hstep, hpr⟩, (orderedSetCellProbe_simInit_spec ha).2,
    (orderedSetCellProbe ha).2.property.2.1, (orderedSetCellProbeWide ha).2.property.2.1,
    (orderedSetCellProbeWide ha).2.property.2.2⟩

/-- Positive single-step worst-case cell-probe witnesses from non-empty reachable `rep` states
covering standard (`≤ 181`) and wide (`≤ 179`) realizations of both `spec 1 8` and
`OrderedSet.spec (Fin 4)` together with identically zero potential. -/
theorem fixture_cellProbe_worstCase_singleStep :
    let ha : Fits 8 (8 + span 1 + 4 * (1 + 1)) := by decide
    let mStd := ((cellProbe ha).1.runSeq [.insert 3, .insert 1]).2
    let mWide := ((cellProbeWide ha).1.runSeq [.insert 3, .insert 1]).2
    let k3 : Fin (universeSize 1) := ⟨3, by decide⟩
    let mOrd := ((orderedSetCellProbe ha).1.runSeq [.insert k3]).2
    let mOrdWide := ((orderedSetCellProbeWide ha).1.runSeq [.insert k3]).2
    ((cellProbe ha).1.step .minimum).probes mStd ≤ 181 ∧
      (cellProbe ha).2.val.potential mStd = 0 ∧
      ((cellProbeWide ha).1.step .minimum).probes mWide ≤ 179 ∧
      (cellProbeWide ha).2.val.potential mWide = 0 ∧
      ((orderedSetCellProbe ha).1.step .minimum).probes mOrd ≤ 181 ∧
      ((orderedSetCellProbeWide ha).1.step .minimum).probes mOrdWide ≤ 179 := by
  intro ha mStd mWide k3 mOrd mOrdWide
  have hv2 : (spec 1 8).ValidHistory (∅ : Finset ℕ) [.insert 3, .insert 1] := by
    dsimp only [spec, DataStructure.StateTransitionSpec.ValidHistory]
    exact ⟨by decide, by decide, trivial⟩
  have hrepStd := ((cellProbe ha).2.val.runSeq_ofFn [.insert 3, .insert 1] hv2).2.1
  have hrepWide := ((cellProbeWide ha).2.val.runSeq_ofFn [.insert 3, .insert 1] hv2).2.1
  have hvOrd := (OrderedSet.spec (Fin (universeSize 1))).validHistory_of_forall_valid
    (fun _ _ => trivial) ∅ [.insert k3]
  have hrepOrd := ((orderedSetCellProbe ha).2.val.runSeq_ofFn [.insert k3] hvOrd).2.1
  have hrepOrdWide :=
    ((orderedSetCellProbeWide ha).2.val.runSeq_ofFn [.insert k3] hvOrd).2.1
  exact ⟨cellProbe_bound ha hrepStd trivial
      (DataStructure.CellProbe.execOp_run (cellProbe ha).1 mStd .minimum),
    (cellProbe ha).2.property.2.1 _,
    cellProbeWide_bound ha hrepWide trivial
      (DataStructure.CellProbe.execOp_run (cellProbeWide ha).1 mWide .minimum),
    (cellProbeWide ha).2.property.2.1 _,
    orderedSetCellProbe_bound ha hrepOrd trivial
      (DataStructure.CellProbe.execOp_run (orderedSetCellProbe ha).1 mOrd .minimum),
    orderedSetCellProbeWide_bound ha hrepOrdWide trivial
      (DataStructure.CellProbe.execOp_run (orderedSetCellProbeWide ha).1 mOrdWide .minimum)⟩

private def repeatRead0 : ℕ → Cslib.CellProbe.ProbeTree 1 8 PUnit →
    Cslib.CellProbe.ProbeTree 1 8 PUnit
  | 0, t => t
  | k + 1, t => do
      let _ ← Cslib.CellProbe.ProbeTree.read (0 : Fin 1)
      repeatRead0 k t

private theorem repeatRead0_spec (k : ℕ) (t : Cslib.CellProbe.ProbeTree 1 8 PUnit)
    (m : Cslib.CellProbe.Mem 1 8) :
    (repeatRead0 k t).run m = t.run m ∧
      (repeatRead0 k t).probes m = k + t.probes m := by
  induction k with
  | zero => exact ⟨rfl, (Nat.zero_add _).symm⟩
  | succ k ih =>
    simp only [repeatRead0, Cslib.CellProbe.ProbeTree.run_bind,
      Cslib.CellProbe.ProbeTree.run_read, Cslib.CellProbe.ProbeTree.probes_bind,
      Cslib.CellProbe.ProbeTree.probes_read, ih.1, ih.2]
    exact ⟨trivial, by omega⟩

/-- Negative witness showing why `∀ m, potential m = 0` is required: `initPotential = 0` and
constant `charge = 181` alone permit a reachable represented state whose single step incurs
`300 > 181` probes. -/
theorem initPotential_zero_alone_allows_amortized_spike :
    let D := DataStructure.StateTransitionSpec.ofFn (State := PUnit) (Op := PUnit)
      (Result := fun _ => PUnit) (fun _ _ => (PUnit.unit, PUnit.unit)) (fun _ _ => True)
    ∃ (P : Cslib.CellProbe.Scheme D.Op D.Result 1 8)
      (C : DataStructure.CellProbe.StateTransitionImpl D P PUnit.unit),
      C.initPotential = 0 ∧ (∀ s o, C.charge s o = 181) ∧
      ∃ m, m = ((P.step PUnit.unit).run P.init).2 ∧
        C.rep PUnit.unit m ∧ 181 < (P.step PUnit.unit).probes m := by
  intro D
  let stepTree : Cslib.CellProbe.ProbeTree 1 8 PUnit := do
    let v ← Cslib.CellProbe.ProbeTree.read (0 : Fin 1)
    if v = 0 then Cslib.CellProbe.ProbeTree.write (0 : Fin 1) (1 : BitVec 8)
    else repeatRead0 298 (Cslib.CellProbe.ProbeTree.write (0 : Fin 1) (0 : BitVec 8))
  let P : Cslib.CellProbe.Scheme D.Op D.Result 1 8 :=
    { init := fun _ => 0, step := fun _ => stepTree }
  have hne : (1 : BitVec 8) ≠ 0 := by decide
  let C : DataStructure.CellProbe.StateTransitionImpl D P PUnit.unit :=
    { rep := fun _ m => m 0 = 0 ∨ m 0 = 1
      potential := fun m => if m 0 = 0 then 0 else 179
      initPotential := 0
      charge := fun _ _ => 181
      init_rep := Or.inl rfl
      init_potential := by simp [P]
      step_exec := fun _ hr _ => by
        refine ⟨PUnit.unit, rfl, ?_, ?_⟩
        · rcases hr with h0 | h1
          · right
            simp only [P, stepTree, Cslib.CellProbe.ProbeTree.run_bind,
              Cslib.CellProbe.ProbeTree.run_read, h0, ↓reduceIte]
            rw [Cslib.CellProbe.ProbeTree.run_write]
            simp
          · left
            simp only [P, stepTree, Cslib.CellProbe.ProbeTree.run_bind,
              Cslib.CellProbe.ProbeTree.run_read, h1, hne, ↓reduceIte, (repeatRead0_spec _ _ _).1]
            rw [Cslib.CellProbe.ProbeTree.run_write]
            simp
        · rcases hr with h0 | h1
          · simp only [P, stepTree, Cslib.CellProbe.ProbeTree.probes_bind,
              Cslib.CellProbe.ProbeTree.probes_read, Cslib.CellProbe.ProbeTree.run_bind,
              Cslib.CellProbe.ProbeTree.run_read, h0, ↓reduceIte]
            rw [Cslib.CellProbe.ProbeTree.probes_write, Cslib.CellProbe.ProbeTree.run_write]
            simp
          · simp only [P, stepTree, Cslib.CellProbe.ProbeTree.probes_bind,
              Cslib.CellProbe.ProbeTree.probes_read, Cslib.CellProbe.ProbeTree.run_bind,
              Cslib.CellProbe.ProbeTree.run_read, h1, hne, ↓reduceIte,
              (repeatRead0_spec _ _ _).1, (repeatRead0_spec _ _ _).2]
            rw [Cslib.CellProbe.ProbeTree.probes_write, Cslib.CellProbe.ProbeTree.run_write]
            simp }
  have hm_reach : (fun _ : Fin 1 => (1 : BitVec 8)) = ((P.step PUnit.unit).run P.init).2 := by
    funext i
    fin_cases i
    simp only [P, stepTree, Cslib.CellProbe.ProbeTree.run_bind,
      Cslib.CellProbe.ProbeTree.run_read, ↓reduceIte]
    rw [Cslib.CellProbe.ProbeTree.run_write]
    simp
  refine ⟨P, C, rfl, fun _ _ => rfl, fun _ => 1, hm_reach, Or.inr rfl, ?_⟩
  simp only [P, stepTree, Cslib.CellProbe.ProbeTree.probes_bind,
    Cslib.CellProbe.ProbeTree.probes_read, Cslib.CellProbe.ProbeTree.run_read, hne, ↓reduceIte,
    (repeatRead0_spec _ _ _).2]
  rw [Cslib.CellProbe.ProbeTree.probes_write]
  omega

end CslibFrontierTests.VanEmdeBoasRAM
