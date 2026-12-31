/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.VanEmdeBoas.Elements
public import CslibFrontier.DataStructure.VanEmdeBoas.Impl
public import CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Erase
public import CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Init
public import CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Insert
public import CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Member
public import CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Predecessor
public import CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.Successor
public import CslibFrontier.DataStructure.WordRAM.StateTransition
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import Mathlib.Tactic.FinCases

/-!
# Complete native van Emde Boas calls and Word-RAM `StateTransitionImpl` realizations

All six ordered-set operations — `insert` (`tag = 0`), `member` (`tag = 1`), strict `successor`
(`tag = 2`), single-recursion `erase` (`tag = 3`), strict `predecessor` (`tag = 4`), and cached
`minimum` (`tag = 5`) — execute on the single fixed 32-register dispatcher `program`, charging
constant setup, dispatch branches, every loop and unwind instruction, and the final `halt`.

Every operation writes its canonical observation directly into the shared `(found, out)` output
bank, so projecting to `DynamicProgram` requires only the paid 1-instruction canonical recoding
(`NativeResultRecoding.ofCanonical`). The single relocatable `subroutineCode` (with two persistent
registers, `root` and `stackBase`, and contiguous footprint `span d + 4 * (d + 1)`) is certified as
a `Cslib.DataStructure.WordRAM.StateTransitionImpl` for both:
* the six-operation finite-set specification `spec d w` over `Finset ℕ` (including `predecessor`),
  and
* the shared `Cslib.DataStructure.OrderedSet.spec (Fin (universeSize d))` interface (`contains`,
  `insert`, `delete`, `minimum`, `successor`).

Every operation runs in at most `76 * (d + 1) + 25` body instructions (`76 * (d + 1) + 27`
including canonical recoding and `halt`), i.e., `O(log log U)` since `universeSize d = 2 ^ (2 ^ d)`.

## Main definitions

* `Operation`, `Operation.Result`, `spec`: six-operation stateful finite-set specification on
  `Finset ℕ`.
* `allocSpanCode`, `initSetupCode`, `subroutineCode`: relocatable 32-register `SubroutineCode`
  packaging `initProgram` and the six-operation dispatcher `program`.
* `SetRep`, `stateTransitionImpl`, `recoding`, `dynamicProgram`, `certificate`: `WordRAM`
  state-transition and standalone dynamic realizations of `spec d w`.
* `FinSetRep`, `orderedSetImpl`, `orderedSetRecoding`, `orderedSetCertificate`: `WordRAM`
  state-transition and standalone dynamic realizations of
  `OrderedSet.spec (Fin (universeSize d))` over the same `subroutineCode`.

## Main results

* `insert_dispatch_spec`, `insert_call`, `insert_executes`, `insert_executes_generic`,
  `insert_executes_log`: native insertion in `39 * (d + 1) + 16` instructions.
* `member_dispatch_spec`, `member_call`, `member_executes`, `member_executes_generic`,
  `member_executes_log`: native membership in `28 * (d + 1) + 18` instructions.
* `successor_dispatch_spec`, `successor_call`, `successor_executes`,
  `successor_executes_generic`, `successor_executes_log`: native strict successor in
  `65 * (d + 1) + 22` instructions.
* `erase_dispatch_spec`, `erase_call`: native single-recursion deletion in `76 * (d + 1) + 24`
  instructions.
* `predecessor_dispatch_spec`, `predecessor_call`: native strict predecessor in
  `67 * (d + 1) + 26` instructions.
* `minimum_dispatch_spec`, `minimum_call`: `O(1)` cached minimum in `29` instructions.
* `instruction_bound`, `instruction_bound_log`, `client_spec`, `run_initialized`: adaptive
  history execution and combined initialization-plus-client certificates in `76 * (d + 1) + 27`
  instructions per operation.
* `orderedSet_instruction_bound`, `orderedSet_instruction_bound_log`: `O(log log U)` worst-case
  instruction bounds for `OrderedSet.spec (Fin (universeSize d))`.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Section 20.3][CLRS2009]
* [E. Demaine, *Divide and conquer: van Emde Boas trees*, Lecture 4][Demaine2015VanEmdeBoas]
* [P. van Emde Boas, R. Kaas and E. Zijlstra, *Design and implementation of an efficient
  priority queue*][VanEmdeBoasKaasZijlstra1977]
-/

public section

namespace Cslib.DataStructure.VanEmdeBoas.WordRAM

open Cslib.WordRAM
open Cslib.DataStructure Cslib.DataStructure.VanEmdeBoas

@[wram_simps]
private theorem insertEntry_iff {base key : ℕ} {s : Data 32} :
    InsertEntry base key s ↔
      s.regs zero = 0 ∧ s.regs one = 1 ∧ s.regs two = 2 ∧ s.regs three = 3 ∧
        s.regs four = 4 ∧ s.regs five = 5 ∧ s.regs p = base ∧ s.regs x = key ∧
        s.regs runFlag = 1 :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩,
   fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

@[wram_simps]
private theorem memberEntry_iff {base query : ℕ} {s : Data 32} :
    MemberEntry base query s ↔
      s.regs zero = 0 ∧ s.regs one = 1 ∧ s.regs two = 2 ∧ s.regs three = 3 ∧
        s.regs four = 4 ∧ s.regs five = 5 ∧ s.regs p = base ∧ s.regs x = query ∧
        s.regs out = 0 ∧ s.regs found = 0 ∧ s.regs runFlag = 1 :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩,
   fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩⟩

@[wram_simps]
private theorem stackEntry_iff {stackBase₀ sp₀ base key : ℕ} {s : Data 32} :
    StackEntry stackBase₀ sp₀ base key s ↔
      s.regs zero = 0 ∧ s.regs one = 1 ∧ s.regs two = 2 ∧ s.regs three = 3 ∧
        s.regs four = 4 ∧ s.regs five = 5 ∧ s.regs stackBase = stackBase₀ ∧ s.regs sp = sp₀ ∧
        s.regs p = base ∧ s.regs x = key ∧ s.regs runFlag = 1 :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩,
   fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩⟩

/-- The single compiled six-operation program contains 443 body instructions and a final halt. -/
theorem compiled_program_length : (program.program out).length = 444 := by
  simp only [Code.program, List.length_append, Code.length_assemble, program_size,
    List.length_cons, List.length_nil]

/-- Compiling the fixed dispatcher introduces no word-width instruction. -/
theorem compiled_program_not_readsWidth : ¬(program.program out).ReadsWidth :=
  Code.not_readsWidth_program program_not_readsWidth out

/-- The supported double-exponential universe has exactly `d` iterated binary logarithms. -/
theorem log_log_universeSize (d : ℕ) : Nat.log 2 (Nat.log 2 (universeSize d)) = d := by
  simp only [universeSize_eq_two_pow, Nat.log_pow Nat.one_lt_two]

/-- Lift a bounded `ExecWithin` run of `program` to an exact `WordRAM.Exec` witness while preserving
boundedness and the persistent `root` and `stackBase` registers. -/
private theorem program_call_of_execWithin {w T : ℕ} {s : Data 32} {P : Data 32 → Prop}
    (hs : s.Bounded w) (h : ∃ z, ExecWithin w program s z T ∧ P z) :
    ∃ z n, n + 1 ≤ T + 1 ∧ WordRAM.Exec w program s z n ∧ z.Bounded w ∧
      z.regs root = s.regs root ∧ z.regs stackBase = s.regs stackBase ∧ P z := by
  obtain ⟨z, ⟨n, hn, he⟩, hP⟩ := h
  exact ⟨z, n, Nat.succ_le_succ hn, he, he.bounded hs, by regs_frame, by regs_frame, hP⟩

/-! ## Complete native insertion calls (`tag = 0`) -/

/-- A complete insertion dispatch (`tag = 0`), including setup and all control flow but not final
halt, executes in at most `39 * (d + 1) + 15` instructions, updates the represented tree to
`tree.insert key`, leaves `out = 0`, and preserves all memory outside `[base, base + span d)`. -/
theorem insert_dispatch_spec {d w base key : ℕ} {tree : Tree d} {s : Data 32}
    (ht : tree.Valid) (hr : Rep tree base s.mem) (hx : key < universeSize d)
    (ha : Fits w (base + span d)) (hroot : s.regs root = base)
    (harg : s.regs arg = key) (htag : s.regs tag = 0) :
    ∃ z, ExecWithin w program s z (39 * (d + 1) + 15) ∧
      Rep (tree.insert key) base z.mem ∧
      z.regs out = 0 ∧
      (∀ a, a < base ∨ base + span d ≤ a → z.mem a = s.mem a) := by
  have := five_le_span d
  wram_exec * [program, setup]
  wram_call (insertLoop_spec (base := base) (key := key) (tree := tree) ..) framed [hr]
    with v m ⟨hrep, hframe⟩
  exact ⟨by omega, hrep, hframe⟩

/-- Bounded-caller insertion certificate (`tag = 0`) in `39 * (d + 1) + 16` instructions. -/
theorem insert_call {d w base key : ℕ} {tree : Tree d} {s : Data 32}
    (hs : s.Bounded w) (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hx : key < universeSize d) (ha : Fits w (base + span d))
    (hroot : s.regs root = base) (harg : s.regs arg = key) (htag : s.regs tag = 0) :
    ∃ z n, n + 1 ≤ 39 * (d + 1) + 16 ∧ WordRAM.Exec w program s z n ∧
      z.Bounded w ∧ Rep (tree.insert key) base z.mem ∧
      z.regs root = base ∧ z.regs stackBase = s.regs stackBase ∧
      z.regs out = 0 ∧
      (∀ a, a < base ∨ base + span d ≤ a → z.mem a = s.mem a) := by
  obtain ⟨z, n, hn, he, hb, hroot', hstk', hrep, hout, hframe⟩ :=
    program_call_of_execWithin hs (insert_dispatch_spec ht hr hx ha hroot harg htag)
  exact ⟨z, n, hn, he, hb, hrep, hroot'.trans hroot, hstk', hout, hframe⟩

/-- Actual flat bounded-word insertion execution, including its final halt, in
`39 * (d + 1) + 16` instructions, binding the halting state `z` directly to the run with
`Rep (tree.insert key)`, boundedness, persistent registers, and memory framing. -/
theorem insert_executes {d w base key : ℕ} {tree : Tree d} {s : Data 32}
    (hs : s.Bounded w) (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hx : key < universeSize d) (ha : Fits w (base + span d))
    (hroot : s.regs root = base) (harg : s.regs arg = key) (htag : s.regs tag = 0) :
    ∃ (z : Data 32) (m : ℕ), m + 1 ≤ 39 * (d + 1) + 16 ∧
      Cslib.WordRAM.Runs w (program.program out) ⟨0, s⟩ ⟨program.size, z⟩ m ∧
      Cslib.WordRAM.step w (program.program out) ⟨program.size, z⟩ = .halt 0 ∧
      z.Bounded w ∧ Rep (tree.insert key) base z.mem ∧
      z.regs root = base ∧ z.regs stackBase = s.regs stackBase ∧
      (∀ a, a < base ∨ base + span d ≤ a → z.mem a = s.mem a) := by
  obtain ⟨z, m, hm, he, hb, hrep, hroot', hstk', hout, hframe⟩ :=
    insert_call hs ht hr hx ha hroot harg htag
  exact ⟨z, m, hm, he.runs_program out, hout ▸ program.step_program_size out z, hb, hrep,
    hroot', hstk', hframe⟩

/-- Exact transfer of the flat insertion call into the shared generic RAM model, binding the
halting state `z` directly to the generic run with `Rep (tree.insert key)` and memory framing. -/
theorem insert_executes_generic {d w base key : ℕ} {tree : Tree d} {s : Data 32}
    (hs : s.Bounded w) (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hx : key < universeSize d) (ha : Fits w (base + span d))
    (hroot : s.regs root = base) (harg : s.regs arg = key) (htag : s.regs tag = 0) :
    ∃ (z : Data 32) (m : ℕ), m + 1 ≤ 39 * (d + 1) + 16 ∧
      GenericRAM.Runs w (program.program out).toGeneric
        ((⟨0, s⟩ : State 32).toGeneric .standard)
        ((⟨program.size, z⟩ : State 32).toGeneric .standard) m ∧
      GenericRAM.step w (program.program out).toGeneric
        ((⟨program.size, z⟩ : State 32).toGeneric .standard) = .halt 0 ∧
      z.Bounded w ∧ Rep (tree.insert key) base z.mem ∧
      z.regs root = base ∧ z.regs stackBase = s.regs stackBase ∧
      (∀ a, a < base ∨ base + span d ≤ a → z.mem a = s.mem a) := by
  obtain ⟨z, m, hm, hruns, hhalt, hb, hrep, hroot', hstk', hframe⟩ :=
    insert_executes hs ht hr hx ha hroot harg htag
  exact ⟨z, m, hm, runs_toGeneric_iff.mpr hruns,
    (step_toGeneric w (program.program out) ⟨program.size, z⟩).trans
      (congrArg (Outcome.toGeneric .standard) hhalt),
    hb, hrep, hroot', hstk', hframe⟩

/-- The charged native insertion bound written directly in terms of the universe size, binding the
halting state `z` directly to the run with `Rep (tree.insert key)` and memory framing. -/
theorem insert_executes_log {d w base key : ℕ} {tree : Tree d} {s : Data 32}
    (hs : s.Bounded w) (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hx : key < universeSize d) (ha : Fits w (base + span d))
    (hroot : s.regs root = base) (harg : s.regs arg = key) (htag : s.regs tag = 0) :
    ∃ (z : Data 32) (m : ℕ), m + 1 ≤ 39 * (Nat.log 2 (Nat.log 2 (universeSize d)) + 1) + 16 ∧
      Cslib.WordRAM.Runs w (program.program out) ⟨0, s⟩ ⟨program.size, z⟩ m ∧
      Cslib.WordRAM.step w (program.program out) ⟨program.size, z⟩ = .halt 0 ∧
      z.Bounded w ∧ Rep (tree.insert key) base z.mem ∧
      z.regs root = base ∧ z.regs stackBase = s.regs stackBase ∧
      (∀ a, a < base ∨ base + span d ≤ a → z.mem a = s.mem a) := by
  simpa only [log_log_universeSize] using insert_executes hs ht hr hx ha hroot harg htag

/-! ## Complete native membership calls (`tag = 1`) -/

/-- A complete membership dispatch (`tag = 1`), including setup and all control flow but not final
halt. Writes the Boolean result to both `out` and `found` and leaves all memory unchanged. -/
theorem member_dispatch_spec {d w base query : ℕ} {tree : Tree d} {s : Data 32}
    (ht : tree.Valid) (hr : Rep tree base s.mem) (ha : Fits w (base + span d))
    (hroot : s.regs root = base) (harg : s.regs arg = query) (htag : s.regs tag = 1) :
    ∃ z, ExecWithin w program s z (28 * (d + 1) + 17) ∧
      z.regs out = (if tree.member query then 1 else 0) ∧
      z.regs found = (if tree.member query then 1 else 0) ∧
      z.mem = s.mem := by
  have := five_le_span d
  wram_exec * [program, setup]
  wram_call (memberLoop_spec (base := base) (query := query) (tree := tree) ..) framed [hr]
    with v m ⟨hout, hfound, hmem⟩
  exact ⟨by omega, hout, hfound, hmem⟩

/-- Bounded-caller membership certificate (`tag = 1`) in `28 * (d + 1) + 18` instructions. -/
theorem member_call {d w base query : ℕ} {tree : Tree d} {s : Data 32}
    (hs : s.Bounded w) (ht : tree.Valid) (hr : Rep tree base s.mem)
    (ha : Fits w (base + span d)) (hroot : s.regs root = base)
    (harg : s.regs arg = query) (htag : s.regs tag = 1) :
    ∃ z n, n + 1 ≤ 28 * (d + 1) + 18 ∧ WordRAM.Exec w program s z n ∧
      z.Bounded w ∧ Rep tree base z.mem ∧ z.regs root = base ∧
      z.regs out = (if tree.member query then 1 else 0) ∧
      z.regs found = (if tree.member query then 1 else 0) ∧ z.mem = s.mem := by
  obtain ⟨z, n, hn, he, hb, hroot', _, hout, hfound, hmem⟩ :=
    program_call_of_execWithin hs (member_dispatch_spec ht hr ha hroot harg htag)
  exact ⟨z, n, hn, he, hb, hmem ▸ hr, hroot'.trans hroot, hout, hfound, hmem⟩

/-- Actual flat bounded-word membership execution, including its final halt, in
`28 * (d + 1) + 18` instructions, binding the halting state `z` directly to the run with
`Rep tree`, canonical `found`, and unchanged memory. -/
theorem member_executes {d w base query : ℕ} {tree : Tree d} {s : Data 32}
    (hs : s.Bounded w) (ht : tree.Valid) (hr : Rep tree base s.mem)
    (ha : Fits w (base + span d)) (hroot : s.regs root = base)
    (harg : s.regs arg = query) (htag : s.regs tag = 1) :
    ∃ (z : Data 32) (m : ℕ), m + 1 ≤ 28 * (d + 1) + 18 ∧
      Cslib.WordRAM.Runs w (program.program out) ⟨0, s⟩ ⟨program.size, z⟩ m ∧
      Cslib.WordRAM.step w (program.program out) ⟨program.size, z⟩ =
        .halt (if tree.member query then 1 else 0) ∧
      z.Bounded w ∧ Rep tree base z.mem ∧ z.regs root = base ∧
      z.regs found = (if tree.member query then 1 else 0) ∧ z.mem = s.mem := by
  obtain ⟨z, m, hm, he, hb, hrep, hroot', hout, hfound, hmem⟩ :=
    member_call hs ht hr ha hroot harg htag
  exact ⟨z, m, hm, he.runs_program out, hout ▸ program.step_program_size out z, hb, hrep,
    hroot', hfound, hmem⟩

/-- Exact transfer of the flat membership call into the shared generic RAM model, binding the
halting state `z` directly to the generic run with `Rep tree`, canonical `found`, and unchanged
memory. -/
theorem member_executes_generic {d w base query : ℕ} {tree : Tree d} {s : Data 32}
    (hs : s.Bounded w) (ht : tree.Valid) (hr : Rep tree base s.mem)
    (ha : Fits w (base + span d)) (hroot : s.regs root = base)
    (harg : s.regs arg = query) (htag : s.regs tag = 1) :
    ∃ (z : Data 32) (m : ℕ), m + 1 ≤ 28 * (d + 1) + 18 ∧
      GenericRAM.Runs w (program.program out).toGeneric
        ((⟨0, s⟩ : State 32).toGeneric .standard)
        ((⟨program.size, z⟩ : State 32).toGeneric .standard) m ∧
      GenericRAM.step w (program.program out).toGeneric
        ((⟨program.size, z⟩ : State 32).toGeneric .standard) =
        .halt (if tree.member query then 1 else 0) ∧
      z.Bounded w ∧ Rep tree base z.mem ∧ z.regs root = base ∧
      z.regs found = (if tree.member query then 1 else 0) ∧ z.mem = s.mem := by
  obtain ⟨z, m, hm, hruns, hhalt, hb, hrep, hroot', hfound, hmem⟩ :=
    member_executes hs ht hr ha hroot harg htag
  exact ⟨z, m, hm, runs_toGeneric_iff.mpr hruns,
    (step_toGeneric w (program.program out) ⟨program.size, z⟩).trans
      (congrArg (Outcome.toGeneric .standard) hhalt),
    hb, hrep, hroot', hfound, hmem⟩

/-- The charged native membership bound written directly in terms of the universe size, binding the
halting state `z` directly to the run with `Rep tree` and unchanged memory. -/
theorem member_executes_log {d w base query : ℕ} {tree : Tree d} {s : Data 32}
    (hs : s.Bounded w) (ht : tree.Valid) (hr : Rep tree base s.mem)
    (ha : Fits w (base + span d)) (hroot : s.regs root = base)
    (harg : s.regs arg = query) (htag : s.regs tag = 1) :
    ∃ (z : Data 32) (m : ℕ), m + 1 ≤ 28 * (Nat.log 2 (Nat.log 2 (universeSize d)) + 1) + 18 ∧
      Cslib.WordRAM.Runs w (program.program out) ⟨0, s⟩ ⟨program.size, z⟩ m ∧
      Cslib.WordRAM.step w (program.program out) ⟨program.size, z⟩ =
        .halt (if tree.member query then 1 else 0) ∧
      z.Bounded w ∧ Rep tree base z.mem ∧ z.regs root = base ∧
      z.regs found = (if tree.member query then 1 else 0) ∧ z.mem = s.mem := by
  simpa only [log_log_universeSize] using member_executes hs ht hr ha hroot harg htag

/-! ## Complete native strict-successor calls (`tag = 2`) -/

/-- A complete strict-successor dispatch (`tag = 2`), including setup, descent, and stack unwind
but not final halt, executes in at most `65 * (d + 1) + 21` instructions. -/
theorem successor_dispatch_spec {d w base stackBase₀ query : ℕ} {tree : Tree d} {s : Data 32}
    (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hstk_lo : base + span d ≤ stackBase₀) (hstk_fit : Fits w (stackBase₀ + 4 * d))
    (hroot : s.regs root = base) (hstk : s.regs stackBase = stackBase₀)
    (harg : s.regs arg = query) (htag : s.regs tag = 2) :
    ∃ z, ExecWithin w program s z (65 * (d + 1) + 21) ∧
      z.regs found = (if (tree.successor query).isSome then 1 else 0) ∧
      (if z.regs found = 0 then none else some (z.regs out)) = tree.successor query ∧
      Rep tree base z.mem ∧
      z.regs sp = stackBase₀ ∧
      (∀ a, a < stackBase₀ ∨ stackBase₀ + 4 * d ≤ a → z.mem a = s.mem a) := by
  have := five_le_span d
  wram_exec * [program, setup]
  wram_call (successor_loop_spec (stackBase₀ := stackBase₀) (base := base) (query := query)
    (tree := tree) ..) framed [hr, hstk] with v m ⟨hfound, hans, hsp, hrep, hframe⟩
  exact ⟨by omega, hfound, hans, hrep, hsp, hframe⟩

/-- Bounded-caller strict-successor certificate (`tag = 2`) in `65 * (d + 1) + 22` instructions. -/
theorem successor_call {d w base stackBase₀ query : ℕ} {tree : Tree d} {s : Data 32}
    (hs : s.Bounded w) (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hstk_lo : base + span d ≤ stackBase₀) (hstk_fit : Fits w (stackBase₀ + 4 * d))
    (hroot : s.regs root = base) (hstk : s.regs stackBase = stackBase₀)
    (harg : s.regs arg = query) (htag : s.regs tag = 2) :
    ∃ z n, n + 1 ≤ 65 * (d + 1) + 22 ∧ WordRAM.Exec w program s z n ∧
      z.Bounded w ∧ Rep tree base z.mem ∧
      z.regs root = base ∧ z.regs stackBase = stackBase₀ ∧ z.regs sp = stackBase₀ ∧
      z.regs found = (if (tree.successor query).isSome then 1 else 0) ∧
      (if z.regs found = 0 then none else some (z.regs out)) = tree.successor query ∧
      (∀ a, a < stackBase₀ ∨ stackBase₀ + 4 * d ≤ a → z.mem a = s.mem a) := by
  obtain ⟨z, n, hn, he, hb, hroot', hstk', hfound, hans, hrep, hsp, hframe⟩ :=
    program_call_of_execWithin hs
      (successor_dispatch_spec ht hr hstk_lo hstk_fit hroot hstk harg htag)
  exact ⟨z, n, hn, he, hb, hrep, hroot'.trans hroot, hstk'.trans hstk, hsp, hfound, hans, hframe⟩

/-- Actual flat bounded-word strict-successor execution, including its final halt, in
`65 * (d + 1) + 22` instructions, binding the halting state `z` directly to the run. -/
theorem successor_executes {d w base stackBase₀ query : ℕ} {tree : Tree d} {s : Data 32}
    (hs : s.Bounded w) (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hstk_lo : base + span d ≤ stackBase₀) (hstk_fit : Fits w (stackBase₀ + 4 * d))
    (hroot : s.regs root = base) (hstk : s.regs stackBase = stackBase₀)
    (harg : s.regs arg = query) (htag : s.regs tag = 2) :
    ∃ (z : Data 32) (m : ℕ), m + 1 ≤ 65 * (d + 1) + 22 ∧
      Cslib.WordRAM.Runs w (program.program out) ⟨0, s⟩ ⟨program.size, z⟩ m ∧
      Cslib.WordRAM.step w (program.program out) ⟨program.size, z⟩ = .halt (z.regs out) ∧
      z.Bounded w ∧ Rep tree base z.mem ∧
      z.regs root = base ∧ z.regs stackBase = stackBase₀ ∧ z.regs sp = stackBase₀ ∧
      z.regs found = (if (tree.successor query).isSome then 1 else 0) ∧
      (if z.regs found = 0 then none else some (z.regs out)) = tree.successor query ∧
      (∀ a, a < stackBase₀ ∨ stackBase₀ + 4 * d ≤ a → z.mem a = s.mem a) := by
  obtain ⟨z, m, hm, he, hb, hrep, hroot', hstk', hsp, hfound, hans, hframe⟩ :=
    successor_call hs ht hr hstk_lo hstk_fit hroot hstk harg htag
  exact ⟨z, m, hm, he.runs_program out, program.step_program_size out z, hb, hrep, hroot',
    hstk', hsp, hfound, hans, hframe⟩

/-- Exact transfer of the flat strict-successor call into the shared generic RAM model, binding the
halting state `z` directly to the generic run. -/
theorem successor_executes_generic {d w base stackBase₀ query : ℕ} {tree : Tree d} {s : Data 32}
    (hs : s.Bounded w) (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hstk_lo : base + span d ≤ stackBase₀) (hstk_fit : Fits w (stackBase₀ + 4 * d))
    (hroot : s.regs root = base) (hstk : s.regs stackBase = stackBase₀)
    (harg : s.regs arg = query) (htag : s.regs tag = 2) :
    ∃ (z : Data 32) (m : ℕ), m + 1 ≤ 65 * (d + 1) + 22 ∧
      GenericRAM.Runs w (program.program out).toGeneric
        ((⟨0, s⟩ : State 32).toGeneric .standard)
        ((⟨program.size, z⟩ : State 32).toGeneric .standard) m ∧
      GenericRAM.step w (program.program out).toGeneric
        ((⟨program.size, z⟩ : State 32).toGeneric .standard) = .halt (z.regs out) ∧
      z.Bounded w ∧ Rep tree base z.mem ∧
      z.regs root = base ∧ z.regs stackBase = stackBase₀ ∧ z.regs sp = stackBase₀ ∧
      z.regs found = (if (tree.successor query).isSome then 1 else 0) ∧
      (if z.regs found = 0 then none else some (z.regs out)) = tree.successor query ∧
      (∀ a, a < stackBase₀ ∨ stackBase₀ + 4 * d ≤ a → z.mem a = s.mem a) := by
  obtain ⟨z, m, hm, hruns, hhalt, hb, hrep, hroot', hstk', hsp, hfound, hans, hframe⟩ :=
    successor_executes hs ht hr hstk_lo hstk_fit hroot hstk harg htag
  exact ⟨z, m, hm, runs_toGeneric_iff.mpr hruns,
    (step_toGeneric w (program.program out) ⟨program.size, z⟩).trans
      (congrArg (Outcome.toGeneric .standard) hhalt),
    hb, hrep, hroot', hstk', hsp, hfound, hans, hframe⟩

/-- The charged native strict-successor bound written directly in terms of the universe size,
binding the halting state `z` directly to the run. -/
theorem successor_executes_log {d w base stackBase₀ query : ℕ} {tree : Tree d} {s : Data 32}
    (hs : s.Bounded w) (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hstk_lo : base + span d ≤ stackBase₀) (hstk_fit : Fits w (stackBase₀ + 4 * d))
    (hroot : s.regs root = base) (hstk : s.regs stackBase = stackBase₀)
    (harg : s.regs arg = query) (htag : s.regs tag = 2) :
    ∃ (z : Data 32) (m : ℕ), m + 1 ≤ 65 * (Nat.log 2 (Nat.log 2 (universeSize d)) + 1) + 22 ∧
      Cslib.WordRAM.Runs w (program.program out) ⟨0, s⟩ ⟨program.size, z⟩ m ∧
      Cslib.WordRAM.step w (program.program out) ⟨program.size, z⟩ = .halt (z.regs out) ∧
      z.Bounded w ∧ Rep tree base z.mem ∧
      z.regs root = base ∧ z.regs stackBase = stackBase₀ ∧ z.regs sp = stackBase₀ ∧
      z.regs found = (if (tree.successor query).isSome then 1 else 0) ∧
      (if z.regs found = 0 then none else some (z.regs out)) = tree.successor query ∧
      (∀ a, a < stackBase₀ ∨ stackBase₀ + 4 * d ≤ a → z.mem a = s.mem a) := by
  simpa only [log_log_universeSize] using
    successor_executes hs ht hr hstk_lo hstk_fit hroot hstk harg htag

/-! ## Complete native single-recursion deletion calls (`tag = 3`) -/

/-- A complete deletion dispatch (`tag = 3`), including setup, descent, and cached-maximum unwind
but not final halt, executes in at most `76 * (d + 1) + 23` instructions, updates the represented
tree to `tree.erase key`, restores `sp = stackBase₀`, leaves `out = 0`, and preserves all memory
outside `[base, base + span d) ∪ [stackBase₀, stackBase₀ + d)`. -/
theorem erase_dispatch_spec {d w base stackBase₀ key : ℕ} {tree : Tree d} {s : Data 32}
    (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hstk_lo : base + span d ≤ stackBase₀) (hstk_fit : Fits w (stackBase₀ + d))
    (hroot : s.regs root = base) (hstk : s.regs stackBase = stackBase₀)
    (harg : s.regs arg = key) (htag : s.regs tag = 3) :
    ∃ z, ExecWithin w program s z (76 * (d + 1) + 23) ∧
      Rep (tree.erase key) base z.mem ∧
      z.regs out = 0 ∧
      z.regs sp = stackBase₀ ∧
      (∀ a, (a < base ∨ base + span d ≤ a) →
        (a < stackBase₀ ∨ stackBase₀ + d ≤ a) → z.mem a = s.mem a) := by
  have := five_le_span d
  wram_exec * [program, setup]
  wram_call (erase_loop_spec (stackBase₀ := stackBase₀) (base := base) (key := key)
    (tree := tree) ..) framed [hr, hstk] with v m ⟨hrep, hsp, hframe⟩
  exact ⟨by omega, hrep, hsp, hframe⟩

/-- Bounded-caller deletion certificate (`tag = 3`) in `76 * (d + 1) + 24` instructions. -/
theorem erase_call {d w base stackBase₀ key : ℕ} {tree : Tree d} {s : Data 32}
    (hs : s.Bounded w) (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hstk_lo : base + span d ≤ stackBase₀) (hstk_fit : Fits w (stackBase₀ + d))
    (hroot : s.regs root = base) (hstk : s.regs stackBase = stackBase₀)
    (harg : s.regs arg = key) (htag : s.regs tag = 3) :
    ∃ z n, n + 1 ≤ 76 * (d + 1) + 24 ∧ WordRAM.Exec w program s z n ∧
      z.Bounded w ∧ Rep (tree.erase key) base z.mem ∧
      z.regs root = base ∧ z.regs stackBase = stackBase₀ ∧ z.regs sp = stackBase₀ ∧
      z.regs out = 0 ∧
      (∀ a, (a < base ∨ base + span d ≤ a) →
        (a < stackBase₀ ∨ stackBase₀ + d ≤ a) → z.mem a = s.mem a) := by
  obtain ⟨z, n, hn, he, hb, hroot', hstk', hrep, hout, hsp, hframe⟩ :=
    program_call_of_execWithin hs
      (erase_dispatch_spec ht hr hstk_lo hstk_fit hroot hstk harg htag)
  exact ⟨z, n, hn, he, hb, hrep, hroot'.trans hroot, hstk'.trans hstk, hsp, hout, hframe⟩

/-! ## Complete native strict-predecessor calls (`tag = 4`) -/

/-- A complete strict-predecessor dispatch (`tag = 4`), including setup, descent, and stack unwind
but not final halt, executes in at most `67 * (d + 1) + 25` instructions. -/
theorem predecessor_dispatch_spec {d w base stackBase₀ query : ℕ} {tree : Tree d} {s : Data 32}
    (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hstk_lo : base + span d ≤ stackBase₀) (hstk_fit : Fits w (stackBase₀ + 4 * d))
    (hroot : s.regs root = base) (hstk : s.regs stackBase = stackBase₀)
    (harg : s.regs arg = query) (htag : s.regs tag = 4) :
    ∃ z, ExecWithin w program s z (67 * (d + 1) + 25) ∧
      z.regs found = (if (tree.predecessor query).isSome then 1 else 0) ∧
      (if z.regs found = 0 then none else some (z.regs out)) = tree.predecessor query ∧
      Rep tree base z.mem ∧
      z.regs sp = stackBase₀ ∧
      (∀ a, a < stackBase₀ ∨ stackBase₀ + 4 * d ≤ a → z.mem a = s.mem a) := by
  have := five_le_span d
  wram_exec * [program, setup]
  wram_call (predecessor_loop_spec (stackBase₀ := stackBase₀) (base := base) (query := query)
    (tree := tree) ..) framed [hr, hstk] with v m ⟨hfound, hans, hsp, hrep, hframe⟩
  exact ⟨by omega, hfound, hans, hrep, hsp, hframe⟩

/-- Bounded-caller strict-predecessor certificate (`tag = 4`) in `67 * (d + 1) + 26` instructions.
-/
theorem predecessor_call {d w base stackBase₀ query : ℕ} {tree : Tree d} {s : Data 32}
    (hs : s.Bounded w) (ht : tree.Valid) (hr : Rep tree base s.mem)
    (hstk_lo : base + span d ≤ stackBase₀) (hstk_fit : Fits w (stackBase₀ + 4 * d))
    (hroot : s.regs root = base) (hstk : s.regs stackBase = stackBase₀)
    (harg : s.regs arg = query) (htag : s.regs tag = 4) :
    ∃ z n, n + 1 ≤ 67 * (d + 1) + 26 ∧ WordRAM.Exec w program s z n ∧
      z.Bounded w ∧ Rep tree base z.mem ∧
      z.regs root = base ∧ z.regs stackBase = stackBase₀ ∧ z.regs sp = stackBase₀ ∧
      z.regs found = (if (tree.predecessor query).isSome then 1 else 0) ∧
      (if z.regs found = 0 then none else some (z.regs out)) = tree.predecessor query ∧
      (∀ a, a < stackBase₀ ∨ stackBase₀ + 4 * d ≤ a → z.mem a = s.mem a) := by
  obtain ⟨z, n, hn, he, hb, hroot', hstk', hfound, hans, hrep, hsp, hframe⟩ :=
    program_call_of_execWithin hs
      (predecessor_dispatch_spec ht hr hstk_lo hstk_fit hroot hstk harg htag)
  exact ⟨z, n, hn, he, hb, hrep, hroot'.trans hroot, hstk'.trans hstk, hsp, hfound, hans, hframe⟩

/-! ## Complete native cached-minimum calls (`tag = 5`) -/

/-- A complete cached-minimum dispatch (`tag = 5`), including setup and all control flow but not
final halt, executes in `O(1)` (`≤ 28`) instructions and leaves all memory unchanged. -/
theorem minimum_dispatch_spec {d w base : ℕ} {tree : Tree d} {s : Data 32}
    (hr : Rep tree base s.mem) (ha : Fits w (base + span d))
    (hroot : s.regs root = base) (htag : s.regs tag = 5) :
    ∃ z, ExecWithin w program s z 28 ∧
      z.regs found = (if tree.minimum.isSome then 1 else 0) ∧
      (if z.regs found = 0 then none else some (z.regs out)) = tree.minimum ∧
      z.mem = s.mem := by
  have h5_le := five_le_span d
  have hheader := hr.header
  rcases hb : tree.bounds with _ | ⟨m, M⟩ <;> rw [hb] at hheader
  · have h0 : s.mem base = 0 := hheader.1
    wram_exec * [program, setup, minimumPhase]
    exact ⟨by wram_simp [Tree.minimum, hb, Option.map_none, Option.isSome, Bool.false_eq_true],
      by wram_simp [Tree.minimum, hb, Option.map_none], by wram_simp⟩
  · obtain ⟨h1 : s.mem base = 1, ⟨hm, _⟩, _⟩ := hheader
    wram_exec * [program, setup, minimumPhase, readAt]
    exact ⟨by wram_simp [Tree.minimum, hb, Option.map_some, Option.isSome],
      by wram_simp [Tree.minimum, hb, Option.map_some], by wram_simp⟩

/-- Bounded-caller cached-minimum certificate (`tag = 5`) in `29` instructions. -/
theorem minimum_call {d w base : ℕ} {tree : Tree d} {s : Data 32}
    (hs : s.Bounded w) (hr : Rep tree base s.mem) (ha : Fits w (base + span d))
    (hroot : s.regs root = base) (htag : s.regs tag = 5) :
    ∃ z n, n + 1 ≤ 29 ∧ WordRAM.Exec w program s z n ∧
      z.Bounded w ∧ Rep tree base z.mem ∧
      z.regs root = base ∧ z.regs stackBase = s.regs stackBase ∧
      z.regs found = (if tree.minimum.isSome then 1 else 0) ∧
      (if z.regs found = 0 then none else some (z.regs out)) = tree.minimum ∧
      z.mem = s.mem := by
  obtain ⟨z, n, hn, he, hb, hroot', hstk', hfound, hans, hmem⟩ :=
    program_call_of_execWithin hs (minimum_dispatch_spec hr ha hroot htag)
  exact ⟨z, n, hn, he, hb, hmem ▸ hr, hroot'.trans hroot, hstk', hfound, hans, hmem⟩

/-! ## Relocatable `SubroutineCode` packaging `initProgram` and `program` -/

/-- Pure-register span allocation: copies `tableBase` (the bump frontier) into `root`, runs
`initSetup; sizeLoop` to compute `span d` without memory writes, and advances `tableBase` by
`span d + 4 * (d + 1)`. -/
@[expose] def allocSpanCode : Code .standard 32 := ram[
  root ← tableBase;
  ⟪initSetup⟫;
  ⟪sizeLoop⟫;
  tmp ← depth + one; tmp ← tmp * four; tmp ← t + tmp;
  tableBase ← root + tmp ]

/-- Full empty-tree initialization for `SubroutineCode`: runs `initProgram` to populate the empty
depth-`d` tree at `root` and set `stackBase = root + span d`, then restores the frontier register
`tableBase` to `stackBase + 4 * (d + 1) = root + span d + 4 * (d + 1)`. -/
@[expose] def initSetupCode : Code .standard 32 := ram[
  ⟪initProgram⟫;
  one ← #1; four ← #4;
  tmp ← depth + one; tmp ← tmp * four;
  tableBase ← stackBase + tmp ]

/-- Single uniform 32-register `SubroutineCode` for dynamic van Emde Boas trees, shared across all
six operations and both the `Finset ℕ` and `OrderedSet.spec (Fin (universeSize d))` realizations.
Only `root` and `stackBase` are persistent (`input = false`). -/
@[expose] def subroutineCode : SubroutineCode .standard 32 1 where
  allocSpan := allocSpanCode
  initSetup := initSetupCode
  code := program
  frontierReg := tableBase
  baseReg := root
  initParams := ![depth]
  curReg := p
  zeroReg := zero
  oneReg := one
  incCur := Op.bin .add p p one
  input j := j != root && j != stackBase
  output := out

private theorem allocSpanCode_exec {w base d : ℕ} {x : Data 32}
    (ha : Fits w (base + span d + 4 * (d + 1)))
    (hfr : x.regs tableBase = base) (hdepth : x.regs depth = d) :
    ∃ x₁, ExecWithin w allocSpanCode x x₁ (8 * d + 16) ∧
      x₁.mem = x.mem ∧ x₁.regs root = base ∧
      x₁.regs tableBase = base + (span d + 4 * (d + 1)) ∧ x₁.regs depth = d := by
  have h5_le := five_le_span d
  wram_exec * [allocSpanCode, initSetup]
  wram_call (sizeLoop_spec (w := w) (d := d) d (k := 0) (by omega) (by fits) (by fits))
    [hdepth, universeSize, span]
    with s₂ ⟨hs₂0, hs₂1, hs₂2, hs₂3, hs₂4, hs₂5, hs₂r, hs₂d, _, hs₂t, hs₂m⟩
  wram_exec * []
  exact ⟨by wram_simp [hs₂m], by wram_simp [hs₂r], by wram_simp; omega, by wram_simp [hs₂d]⟩

private theorem initSetupCode_exec {w base d : ℕ} {x₁ : Data 32}
    (hx₁ : x₁.Bounded w) (ha : Fits w (base + span d + 4 * (d + 1)))
    (hroot : x₁.regs root = base) (hdepth : x₁.regs depth = d) :
    ∃ y, ExecWithin w initSetupCode x₁ y (8 * span d + 20 * d + 29) ∧
      y.Bounded w ∧ y.regs root = base ∧ y.regs stackBase = base + span d ∧
      y.regs tableBase = base + (span d + 4 * (d + 1)) ∧
      Rep (Tree.empty d) base y.mem ∧
      Modifies (Block.mk base (span d + 4 * (d + 1))).footprint x₁.mem y.mem := by
  have h5_le := five_le_span d
  refine WP.exists_execWithin (WP.bounded hx₁ ?_)
  unfold initSetupCode
  wram_call (init_dispatch_spec ha hroot hdepth) with z ⟨hrep, hr_z, hstk_z, _, hframe⟩
  have hd_z : z.regs depth = d := (by regs_frame : z.regs depth = x₁.regs depth).trans hdepth
  wram_exec * []
  refine fun hy_bdd => ⟨by omega, hy_bdd, by wram_simp [hr_z], by wram_simp [hstk_z],
    by wram_simp; omega, hrep, fun a ha_not => ?_⟩
  exact hframe a (by simp only [Block.mem_footprint, Block.Owns] at ha_not; omega)

private theorem incCur_subroutineCode_eval {w : ℕ} {x : Data 32}
    (h1 : x.regs subroutineCode.oneReg = 1) (hfit : Fits w (x.regs subroutineCode.curReg + 1)) :
    subroutineCode.incCur.eval w x =
      some (x.set subroutineCode.curReg (x.regs subroutineCode.curReg + 1)) := by
  change x.regs one = 1 at h1
  change Data.put w x p (x.regs p + x.regs one) = some (x.set p (x.regs p + 1))
  rw [h1]
  exact Data.put_of_fits hfit

/-! ## Six-operation `Finset ℕ` specification and `WordRAM.StateTransitionImpl` -/

/-- `Tree.minimum` on a valid tree computes `OrderedSet.least t.elements`. -/
private theorem minimum_eq_least {d : ℕ} {t : Tree d} (ht : t.Valid) :
    t.minimum = OrderedSet.least t.elements := by
  apply OrderedSet.LeastResult.eq_least
  cases hb : t.bounds with
  | none =>
    simp only [Tree.minimum, hb, Option.map_none, OrderedSet.LeastResult]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun x =>
      mt (Tree.mem_elements_iff ht x).mp (Tree.not_contains_of_bounds_none hb x)
  | some b =>
    obtain ⟨_, _, hm, _, hbounds⟩ := ht.extrema_of_bounds hb
    simp only [Tree.minimum, hb, Option.map_some, OrderedSet.LeastResult, Tree.mem_elements_iff ht]
    exact ⟨hm, fun z hz => (hbounds z hz).1⟩

/-- All six dynamic ordered-set operations supported by the fixed van Emde Boas dispatcher. -/
inductive Operation where
  /-- Insert a bounded universe key into the set. -/
  | insert (key : ℕ)
  /-- Query whether a fitting word belongs to the set. -/
  | member (query : ℕ)
  /-- Delete any fitting word from the set (no-op if absent). -/
  | erase (key : ℕ)
  /-- Return the least stored key, if the set is nonempty. -/
  | minimum
  /-- Return the least stored key strictly greater than a fitting query, if any. -/
  | successor (query : ℕ)
  /-- Return the greatest stored key strictly less than a fitting query, if any. -/
  | predecessor (query : ℕ)
  deriving DecidableEq, Repr

/-- Typed observation returned by each van Emde Boas operation. -/
abbrev Operation.Result : Operation → Type
  | .insert _ => PUnit
  | .member _ => Bool
  | .erase _ => PUnit
  | .minimum => Option ℕ
  | .successor _ => Option ℕ
  | .predecessor _ => Option ℕ

/-- Every `Operation.Result o` is inhabited, enabling cell-probe default values. -/
instance instInhabitedOperationResult (o : Operation) : Inhabited o.Result := by
  cases o <;> infer_instance

/-- Abstract six-operation finite-set specification on `[0, universeSize d)`. -/
abbrev spec (d w : ℕ) : DataStructure.StateTransitionSpec :=
  DataStructure.StateTransitionSpec.ofFn (State := Finset ℕ) (Op := Operation)
    (Result := Operation.Result)
    (fun s => fun
      | .insert k => (Insert.insert k s, PUnit.unit)
      | .member q => (s, decide (q ∈ s))
      | .erase k => (s.erase k, PUnit.unit)
      | .minimum => (s, OrderedSet.least s)
      | .successor q => (s, OrderedSet.successor s q)
      | .predecessor q => (s, OrderedSet.predecessor s q))
    (fun _ => fun
      | .insert k => k < universeSize d
      | .member q => Fits w q
      | .erase k => Fits w k
      | .minimum => True
      | .successor q => Fits w q
      | .predecessor q => Fits w q)

/-- Canonical native result formats: unit, exact Boolean, or tag followed by a natural word. -/
@[expose] def nativeResultType : Operation → ResultType
  | .insert _ => .unit
  | .member _ => .bool
  | .erase _ => .unit
  | .minimum => .option .nat
  | .successor _ => .option .nat
  | .predecessor _ => .option .nat

/-- The result format presents each operation's observation type by equality. -/
theorem nativeResultType_eq (o : Operation) : Operation.Result o = (nativeResultType o).Value := by
  cases o <;> rfl

/-- Fixed output register bank shared by all six operations: flag `found`, then payload `out`. -/
@[expose] def nativeResultBank (i : ℕ) : Fin 32 := if i = 0 then found else out

/-- Standalone register encoding for `Operation` into `tag` and `arg` (`0` on other inputs). -/
@[expose] def encodeOp (o : Operation) (j : Fin 32) : ℕ :=
  match o with
  | .insert k => if j = tag then 0 else if j = arg then k else 0
  | .member q => if j = tag then 1 else if j = arg then q else 0
  | .successor q => if j = tag then 2 else if j = arg then q else 0
  | .erase k => if j = tag then 3 else if j = arg then k else 0
  | .predecessor q => if j = tag then 4 else if j = arg then q else 0
  | .minimum => if j = tag then 5 else 0

/-- Inline argument-matching predicate for `Operation`. -/
@[expose] def argMatchOp (o : Operation) (regs : Fin 32 → ℕ) : Prop :=
  match o with
  | .insert k => regs tag = 0 ∧ regs arg = k
  | .member q => regs tag = 1 ∧ regs arg = q
  | .successor q => regs tag = 2 ∧ regs arg = q
  | .erase k => regs tag = 3 ∧ regs arg = k
  | .predecessor q => regs tag = 4 ∧ regs arg = q
  | .minimum => regs tag = 5

/-- Canonical register decoder for `Operation`, matching `ResultType.decode` on
`nativeResultBank`. -/
@[expose] def decodeOp (o : Operation) (regs : Fin 32 → ℕ) : Option o.Result :=
  ((nativeResultType o).decode (regs ∘ nativeResultBank) 0).map (cast (nativeResultType_eq o).symm)

/-- Persistent machine representation of an abstract finite set `s : Finset ℕ` by a valid tree
at `base` and scratch stack pointer at `stackBase₀`. -/
structure SetRep (d base stackBase₀ w : ℕ) (s : Finset ℕ) (x : Data 32) : Prop where
  bounded : x.Bounded w
  root_eq : x.regs root = base
  stackBase_eq : x.regs stackBase = stackBase₀
  tree : ∃ t : Tree d, t.Valid ∧ t.elements = s ∧ Rep t base x.mem

/-- Every encoded argument of a valid van Emde Boas operation fits the machine word width. -/
theorem arguments_fit {d w base stackBase₀ : ℕ}
    (hstk_lo : base + span d ≤ stackBase₀) (hstk_fit : Fits w (stackBase₀ + 4 * d))
    {s : Finset ℕ} (o : Operation) (ho : (spec d w).valid s o) (j : Fin 32) :
    Fits w (encodeOp o j) := by
  have := five_le_span d
  have := universeSize_le_span d
  cases o <;> simp only [encodeOp] at ho ⊢ <;> split_ifs <;> fits

private theorem decode_option_nat {regs : Fin 32 → ℕ} {r : Option ℕ}
    (hf : regs found = if r.isSome then 1 else 0)
    (ha : (if regs found = 0 then none else some (regs out)) = r) :
    (ResultType.option .nat).decode (regs ∘ nativeResultBank) 0 = some r := by
  dsimp only [ResultType.decode, Function.comp_apply, nativeResultBank]
  cases r <;> simp_all

private theorem decode_of_map_cast {α β : Type} {h : β = α} {x : Option α} {a : β}
    (hd : x.map (cast h.symm) = some a) : x = some (cast h a) := by
  cases x with
  | none => simp at hd
  | some v =>
    simp only [Option.map_some, Option.some.injEq] at hd
    subst hd
    simp

/-- Unified six-operation execution theorem for `program`: from any `SetRep` state matching
`argMatchOp o x.regs`, `program` executes in at most `76 * (d + 1) + 25` instructions, produces
the canonical observation for `(spec d w).stepFn s o`, preserves `SetRep`, and leaves all memory
outside `[base, base + span d) ∪ [stackBase₀, stackBase₀ + 4 * d)` unchanged. -/
theorem program_step_spec {d w base stackBase₀ : ℕ} {s : Finset ℕ} {x : Data 32}
    (hstk_lo : base + span d ≤ stackBase₀) (hstk_fit : Fits w (stackBase₀ + 4 * d))
    (o : Operation) (hx : SetRep d base stackBase₀ w s x) (ho : (spec d w).valid s o)
    (harg : argMatchOp o x.regs) :
    ∃ y n, n ≤ 76 * (d + 1) + 25 ∧ WordRAM.Exec w program x y n ∧
      decodeOp o y.regs = some ((spec d w).stepFn s o).2 ∧
      SetRep d base stackBase₀ w ((spec d w).stepFn s o).1 y ∧
      (∀ a, (a < base ∨ base + span d ≤ a) →
        (a < stackBase₀ ∨ stackBase₀ + 4 * d ≤ a) → y.mem a = x.mem a) := by
  obtain ⟨t, hvalid, rfl, hrep⟩ := hx.tree
  have ha : Fits w (base + span d) := by fits
  cases o with
  | insert k =>
    obtain ⟨y, n, hn, he, hyb, hyr, hr', hstk', -, hfr⟩ :=
      insert_call hx.bounded hvalid hrep ho ha hx.root_eq harg.2 harg.1
    exact ⟨y, n, by omega, he, rfl,
      ⟨hyb, hr', hstk'.trans hx.stackBase_eq,
        t.insert k, Tree.valid_insert hvalid ho, Tree.elements_insert hvalid ho, hyr⟩,
      fun a ha_t _ => hfr a ha_t⟩
  | member q =>
    obtain ⟨y, n, hn, he, hyb, hyr, hr', _, hfound, hmem⟩ :=
      member_call hx.bounded hvalid hrep ha hx.root_eq harg.2 harg.1
    have hm_eq : t.member q = decide (q ∈ t.elements) :=
      Bool.eq_iff_iff.mpr ((Tree.member_iff_contains hvalid q).trans
        ((Tree.mem_elements_iff hvalid q).symm.trans decide_eq_true_iff.symm))
    have hstk' : y.regs stackBase = x.regs stackBase := by regs_frame
    refine ⟨y, n, by omega, he, ?_, ⟨hyb, hr', hstk'.trans hx.stackBase_eq, t, hvalid, rfl, hyr⟩,
      fun a _ _ => congrFun hmem a⟩
    have hd : (nativeResultType (.member q)).decode (y.regs ∘ nativeResultBank) 0 =
        some (decide (q ∈ t.elements)) := by
      dsimp only [nativeResultType, ResultType.decode, Function.comp_apply, nativeResultBank]
      cases hq : t.member q <;> simp [hfound, hq, ← hm_eq]
    dsimp only [decodeOp, spec]; rw [hd]; rfl
  | erase k =>
    obtain ⟨y, n, hn, he, hyb, hyr, hr', hstk', -, -, hfr⟩ :=
      erase_call hx.bounded hvalid hrep hstk_lo (by fits) hx.root_eq hx.stackBase_eq harg.2 harg.1
    exact ⟨y, n, by omega, he, rfl,
      ⟨hyb, hr', hstk', t.erase k, Tree.valid_erase hvalid k, Tree.elements_erase hvalid k, hyr⟩,
      fun a ha_t ha_s => hfr a ha_t (by omega)⟩
  | minimum =>
    obtain ⟨y, n, hn, he, hyb, hyr, hr', hstk', hfound, hans, hmem⟩ :=
      minimum_call hx.bounded hrep ha hx.root_eq harg
    refine ⟨y, n, by omega, he, ?_,
      ⟨hyb, hr', hstk'.trans hx.stackBase_eq, t, hvalid, rfl, hyr⟩,
      fun a _ _ => congrFun hmem a⟩
    dsimp only [decodeOp, nativeResultType, spec]
    rw [← minimum_eq_least hvalid, decode_option_nat hfound hans]; rfl
  | successor q =>
    obtain ⟨y, n, hn, he, hyb, hyr, hr', hstk', -, hfound, hans, hfr⟩ :=
      successor_call hx.bounded hvalid hrep hstk_lo hstk_fit
        hx.root_eq hx.stackBase_eq harg.2 harg.1
    refine ⟨y, n, by omega, he, ?_, ⟨hyb, hr', hstk', t, hvalid, rfl, hyr⟩,
      fun a _ ha_s => hfr a ha_s⟩
    dsimp only [decodeOp, nativeResultType, spec]
    rw [← Tree.successor_eq_successor_elements hvalid q, decode_option_nat hfound hans]
    rfl
  | predecessor q =>
    obtain ⟨y, n, hn, he, hyb, hyr, hr', hstk', -, hfound, hans, hfr⟩ :=
      predecessor_call hx.bounded hvalid hrep hstk_lo hstk_fit
        hx.root_eq hx.stackBase_eq harg.2 harg.1
    refine ⟨y, n, by omega, he, ?_, ⟨hyb, hr', hstk', t, hvalid, rfl, hyr⟩,
      fun a _ ha_s => hfr a ha_s⟩
    dsimp only [decodeOp, nativeResultType, spec]
    rw [← Tree.predecessor_eq_predecessor_elements hvalid q, decode_option_nat hfound hans]; rfl

/-- Certified `WordRAM.StateTransitionImpl` realizing the six-operation specification `spec d w`
(`insert`, `member`, `erase`, `minimum`, `successor`, `predecessor`) on `subroutineCode` in
`span d + 4 * (d + 1)` contiguous words and `76 * (d + 1) + 25` worst-case body instructions per
operation (`potential = 0`). -/
@[expose] def stateTransitionImpl {d w base : ℕ}
    (ha : Fits w (base + span d + 4 * (d + 1))) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl subroutineCode (spec d w) w base ![d]
      (∅ : Finset ℕ) :=
  Cslib.DataStructure.WordRAM.StateTransitionImpl.ofFn
    (space := span d + 4 * (d + 1))
    (spanTime := 8 * d + 16)
    (setupTime := 8 * span d + 20 * d + 29)
    (initPotential := 0)
    (charge := fun _ _ => 76 * (d + 1) + 25)
    (rep := SetRep d base (base + span d) w)
    (potential := fun _ => 0)
    (encode := encodeOp)
    (argMatch := argMatchOp)
    (decode := decodeOp)
    (bounded := SetRep.bounded)
    (arguments_fit := fun o ho j _ =>
      arguments_fit (stackBase₀ := base + span d) le_rfl (by fits) o ho j)
    (encode_matches := fun o regs => by cases o <;> simp +decide [argMatchOp, encodeOp])
    (rep_supported := fun hreg hmem hbdd hr => by
      obtain ⟨t, hv, rfl, hrt⟩ := hr.tree
      refine ⟨hbdd, (hreg root rfl).trans hr.root_eq, (hreg stackBase rfl).trans hr.stackBase_eq,
        t, hv, rfl, rep_frame hrt fun a ha_lo ha_hi => ?_⟩
      exact hmem a (by simp only [Block.mem_footprint, Block.Owns]; omega))
    (potential_supported := fun _ _ _ => rfl)
    (clear_nodup := by decide)
    (params_not_clear := fun j => by fin_cases j; decide)
    (incCur_eval := fun h1 hfit => by exact incCur_subroutineCode_eval h1 hfit)
    (span_exec := fun _ hfr hpar => by
      obtain ⟨x₁, he, hmem, hr, hfr', hd⟩ := allocSpanCode_exec ha hfr (hpar 0)
      exact ⟨x₁, he, hmem, hr, hfr', fun j => by fin_cases j; exact hd⟩)
    (setup_exec := fun hx₁ hb _ hpar _ => by
      obtain ⟨y, he, hyb, hyr, hystk, hyfr, hrep, hmod⟩ := initSetupCode_exec hx₁ ha hb (hpar 0)
      exact ⟨y, he, hyfr,
        ⟨hyb, hyr, hystk, Tree.empty d, Tree.valid_empty d, Tree.elements_empty d, hrep⟩,
        le_rfl, hmod⟩)
    (step_exec := fun o hr hv harg => by
      obtain ⟨y, n, hn, he, hdec, hrep, hfr⟩ :=
        program_step_spec le_rfl (by fits) o hr hv harg
      refine ⟨y, n, he, hdec, hrep, fun a ha_not => ?_, by omega⟩
      simp only [Block.mem_footprint, Block.Owns] at ha_not
      exact hfr a (by omega) (by omega))

/-- Paid 1-instruction canonical result recoding for `stateTransitionImpl`. -/
@[expose] def recoding {d w base : ℕ} (ha : Fits w (base + span d + 4 * (d + 1))) :
    NativeResultRecoding Operation.Result .standard 32 w
      (stateTransitionImpl ha).decode (stateTransitionImpl ha).rep
      (stateTransitionImpl ha).potential :=
  NativeResultRecoding.ofCanonical out nativeResultBank nativeResultType nativeResultType_eq
    fun _ _ _ hd => by exact decode_of_map_cast hd

/-- The fixed standalone `DynamicProgram` for the six-operation specification `spec d w`,
definitionally equal to `(stateTransitionImpl ha).toDynamicProgram (recoding ha)`. -/
@[expose] def dynamicProgram (d w : ℕ) : DynamicProgram (spec d w) 32 where
  code := .seq program (.op (.copy out out))
  output := out
  input := subroutineCode.input
  encode := encodeOp
  resultBank := nativeResultBank
  resultType := nativeResultType
  resultType_eq := nativeResultType_eq

/-- Standalone `DynamicCertificate` projected from `stateTransitionImpl` via `toCertificate`. -/
@[expose] def certificate {d w base : ℕ} (ha : Fits w (base + span d + 4 * (d + 1))) :
    DynamicCertificate (dynamicProgram d w) w :=
  (stateTransitionImpl ha).toCertificate (recoding ha) (fun _ _ _ _ => trivial)

/-- Worst-case per-operation instruction bound (`76 * (d + 1) + 27`, counting canonical recoding
and final `halt`) across all six operations. -/
theorem instruction_bound {d w base : ℕ} (ha : Fits w (base + span d + 4 * (d + 1))) :
    DataStructure.Bound (certificate ha).impl
      DynamicProgram.OperationTrace.instructions (fun _ _ => 76 * (d + 1) + 27) :=
  (stateTransitionImpl ha).toBound (recoding ha) (fun _ _ _ _ => trivial) (fun _ => rfl)

/-- The per-operation instruction certificate written directly in terms of `universeSize d`. -/
theorem instruction_bound_log {d w base : ℕ} (ha : Fits w (base + span d + 4 * (d + 1))) :
    DataStructure.Bound (certificate ha).impl
      DynamicProgram.OperationTrace.instructions
      (fun _ _ => 76 * (Nat.log 2 (Nat.log 2 (universeSize d)) + 1) + 27) := by
  rw [log_log_universeSize]
  exact instruction_bound ha

/-- Every admissible adaptive client executes on `dynamicProgram d w` with exact six-operation
semantics, at most `76 * (d + 1) + 27` instructions per operation, and unchanged memory outside
`[base, base + span d + 4 * (d + 1))`. -/
theorem client_spec {d w base : ℕ} (ha : Fits w (base + span d + 4 * (d + 1)))
    {α : Type} (p : (spec d w).Client α) {s : Finset ℕ} {x : Data 32}
    (hx : SetRep d base (base + span d) w s x)
    (hv : (spec d w).ValidHistory s ((spec d w).clientHistory s p)) :
    ∃ y traces, DataStructure.Executes ((dynamicProgram d w).ExecOp w) p x
        ((spec d w).clientResult s p) y traces ∧
      SetRep d base (base + span d) w ((spec d w).clientState s p) y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
        ((spec d w).clientHistory s p).length * (76 * (d + 1) + 27) ∧
      Modifies (Block.mk base (span d + 4 * (d + 1))).footprint x.mem y.mem := by
  obtain ⟨y, traces, he, hr, hcost⟩ :=
    (certificate ha).run_client_const (instruction_bound ha) p hx hv
  have hmod_step : ∀ {s' x' y' o a tr}, SetRep d base (base + span d) w s' x' →
      (spec d w).valid s' o → (dynamicProgram d w).ExecOp w x' o a y' tr →
      Modifies (Block.mk base (span d + 4 * (d + 1))).footprint x'.mem y'.mem := by
    intro s' x' y' o a tr hx' ho' he'
    have hreg : ∀ i, subroutineCode.input i = false →
        ((dynamicProgram d w).prepare o x').regs i = x'.regs i :=
      fun i hi => (dynamicProgram d w).prepare_regs_of_not_input hi o x'
    have hx_p : SetRep d base (base + span d) w s' ((dynamicProgram d w).prepare o x') :=
      (stateTransitionImpl ha).rep_supported hreg (fun _ _ => rfl)
        ((dynamicProgram d w).prepare_bounded hx'.bounded
          (fun j _ => arguments_fit (stackBase₀ := base + span d) le_rfl (by fits)
            o ho' j)) hx'
    have harg : argMatchOp o ((dynamicProgram d w).prepare o x').regs :=
      (stateTransitionImpl ha).encode_matches o x'.regs
    obtain ⟨z, n, _, hz, _, _, hfr⟩ :=
      program_step_spec le_rfl (by fits) o hx_p ho' harg
    obtain ⟨k, _, hcopy⟩ := (ExecWithin.copy_self : ExecWithin w (.op (.copy out out)) z z 1)
    have hfull :
        WordRAM.Exec w (dynamicProgram d w).code ((dynamicProgram d w).prepare o x') z (n + k) :=
      hz.seq hcopy
    obtain ⟨rfl, _⟩ := he'.eq_of_exec hfull
    intro j hj
    simp only [Block.mem_footprint, Block.Owns] at hj
    exact hfr j (by omega) (by omega)
  exact ⟨y, traces, he, hr, hcost,
    (certificate ha).executes_client_modifies hmod_step hx hv he⟩

/-- Combined native initialization (`initProgram`) and adaptive six-operation client execution from
any bounded machine state with `s₀.regs root = base` and `s₀.regs depth = d`. -/
theorem run_initialized {d w base : ℕ} {s₀ : Data 32}
    (hs₀ : s₀.Bounded w) (ha : Fits w (base + span d + 4 * (d + 1)))
    (hroot : s₀.regs root = base) (hdepth : s₀.regs depth = d)
    {α : Type} (p : (spec d w).Client α)
    (hv : (spec d w).ValidHistory (∅ : Finset ℕ)
      ((spec d w).clientHistory (∅ : Finset ℕ) p)) :
    ∃ x₀ n_init y traces,
      n_init + 1 ≤ 8 * span d + 20 * d + 25 ∧
      WordRAM.Exec w initProgram s₀ x₀ n_init ∧
      SetRep d base (base + span d) w (∅ : Finset ℕ) x₀ ∧
      DataStructure.Executes ((dynamicProgram d w).ExecOp w) p x₀
        ((spec d w).clientResult (∅ : Finset ℕ) p) y traces ∧
      SetRep d base (base + span d) w ((spec d w).clientState (∅ : Finset ℕ) p) y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
        ((spec d w).clientHistory (∅ : Finset ℕ) p).length * (76 * (d + 1) + 27) ∧
      (∀ j, j < base ∨ base + span d + 4 * (d + 1) ≤ j → y.mem j = s₀.mem j) := by
  obtain ⟨x₀, n_init, hn_init, he_init, hbounded₀, hrep₀, hroot₀, hstk₀, _, hframe₀⟩ :=
    init_call hs₀ ha hroot hdepth
  have hx₀ : SetRep d base (base + span d) w (∅ : Finset ℕ) x₀ :=
    ⟨hbounded₀, hroot₀, hstk₀, Tree.empty d, Tree.valid_empty d, Tree.elements_empty d, hrep₀⟩
  obtain ⟨y, traces, he_client, hy, hcost, hmod⟩ := client_spec ha p hx₀ hv
  refine ⟨x₀, n_init, y, traces, hn_init, he_init, hx₀, he_client, hy, hcost, fun j hj => ?_⟩
  rw [hmod j (by simp only [Block.mem_footprint, Block.Owns]; omega), hframe₀ j hj]

/-! ## Shared `OrderedSet.spec (Fin (universeSize d))` Word-RAM realization -/

/-- Persistent machine representation of `s : Finset (Fin (universeSize d))` by a valid tree
at `base` and scratch stack pointer at `stackBase₀`. -/
structure FinSetRep (d base stackBase₀ w : ℕ)
    (s : Finset (Fin (universeSize d))) (x : Data 32) : Prop where
  bounded : x.Bounded w
  root_eq : x.regs root = base
  stackBase_eq : x.regs stackBase = stackBase₀
  tree : ∃ t : Tree d, t.Valid ∧ t.finElements = s ∧ Rep t base x.mem

/-- Canonical native result format for `OrderedSet.Op (Fin (universeSize d))`. -/
@[expose] def orderedSetResultType (d : ℕ) : OrderedSet.Op (Fin (universeSize d)) → ResultType
  | .contains _ => .bool
  | .insert _ => .unit
  | .delete _ => .unit
  | .minimum => .option (.fin (universeSize d))
  | .successor _ => .option (.fin (universeSize d))

/-- The abstract return type of each `OrderedSet.Op (Fin (universeSize d))` coincides with the
decoded value type of `orderedSetResultType d`. -/
theorem orderedSetResultType_eq (d : ℕ) (o : OrderedSet.Op (Fin (universeSize d))) :
    OrderedSet.Op.Result o = (orderedSetResultType d o).Value := by
  cases o <;> rfl

/-- Standalone register encoding for `OrderedSet.Op (Fin (universeSize d))` onto the same
six-operation dispatcher `program`. -/
@[expose] def encodeOrderedSetOp {d : ℕ}
    (o : OrderedSet.Op (Fin (universeSize d))) (j : Fin 32) : ℕ :=
  match o with
  | .insert k => if j = tag then 0 else if j = arg then k.val else 0
  | .contains q => if j = tag then 1 else if j = arg then q.val else 0
  | .successor q => if j = tag then 2 else if j = arg then q.val else 0
  | .delete k => if j = tag then 3 else if j = arg then k.val else 0
  | .minimum => if j = tag then 5 else 0

/-- Inline argument-matching predicate for `OrderedSet.Op (Fin (universeSize d))`. -/
@[expose] def argMatchOrderedSetOp {d : ℕ}
    (o : OrderedSet.Op (Fin (universeSize d))) (regs : Fin 32 → ℕ) : Prop :=
  match o with
  | .insert k => regs tag = 0 ∧ regs arg = k.val
  | .contains q => regs tag = 1 ∧ regs arg = q.val
  | .successor q => regs tag = 2 ∧ regs arg = q.val
  | .delete k => regs tag = 3 ∧ regs arg = k.val
  | .minimum => regs tag = 5

/-- Canonical register decoder for `OrderedSet.Op (Fin (universeSize d))`, matching
`ResultType.decode` on `nativeResultBank`. -/
@[expose] def decodeOrderedSetOp {d : ℕ}
    (o : OrderedSet.Op (Fin (universeSize d))) (regs : Fin 32 → ℕ) :
    Option (OrderedSet.Op.Result o) :=
  ((orderedSetResultType d o).decode (regs ∘ nativeResultBank) 0).map
    (cast (orderedSetResultType_eq d o).symm)

private theorem elements_eq_map_finElements {d : ℕ} {t : Tree d} (ht : t.Valid) :
    t.elements = t.finElements.map Fin.valEmbedding := by
  ext x
  simp only [Tree.mem_elements_iff ht, Finset.mem_map, Fin.valEmbedding_apply,
    Tree.mem_finElements_iff ht]
  exact ⟨fun hx => ⟨⟨x, ht.contains_lt hx⟩, hx, rfl⟩, fun ⟨a, ha, hax⟩ => hax ▸ ha⟩

private theorem finSetRep_iff_setRep {d base stackBase₀ w : ℕ}
    {s : Finset (Fin (universeSize d))} {x : Data 32} :
    FinSetRep d base stackBase₀ w s x ↔ SetRep d base stackBase₀ w (s.map Fin.valEmbedding) x := by
  constructor
  · rintro ⟨hb, hr, hstk, t, hv, rfl, hrep⟩
    exact ⟨hb, hr, hstk, t, hv, elements_eq_map_finElements hv, hrep⟩
  · rintro ⟨hb, hr, hstk, t, hv, he, hrep⟩
    refine ⟨hb, hr, hstk, t, hv, ?_, hrep⟩
    ext a
    have hmem : a.val ∈ t.finElements.map Fin.valEmbedding ↔ a.val ∈ s.map Fin.valEmbedding := by
      rw [← elements_eq_map_finElements hv, he]
    simpa only [Finset.mem_map, Fin.valEmbedding_apply, Fin.val_eq_val, exists_eq_right] using hmem

private theorem least_map_finVal {n : ℕ} (s : Finset (Fin n)) :
    OrderedSet.least (s.map Fin.valEmbedding) = (OrderedSet.least s).map Fin.val := by
  symm
  apply OrderedSet.LeastResult.eq_least
  have hs := OrderedSet.least_spec s
  cases hl : OrderedSet.least s with
  | none =>
    rw [hl] at hs
    simp only [OrderedSet.LeastResult] at hs
    simp [OrderedSet.LeastResult, hs]
  | some a =>
    rw [hl] at hs
    simp only [Option.map_some, OrderedSet.LeastResult, Finset.mem_map, Fin.valEmbedding_apply]
    exact ⟨⟨a, hs.1, rfl⟩, fun _ ⟨b, hb, hba⟩ => hba ▸ hs.2 b hb⟩

private theorem decode_option_fin_of_nat {d : ℕ} {regs : Fin 32 → ℕ}
    {r : Option (Fin (universeSize d))}
    (h : (ResultType.option .nat).decode (regs ∘ nativeResultBank) 0 = some (r.map Fin.val)) :
    (ResultType.option (.fin (universeSize d))).decode (regs ∘ nativeResultBank) 0 = some r := by
  simp only [ResultType.decode, Function.comp_apply, nativeResultBank, ↓reduceIte,
    Nat.zero_add, one_ne_zero] at h ⊢
  split_ifs at h ⊢ with h0 h1 hlt
  · cases r <;> simp_all
  · cases r with
    | none => simp at h
    | some a =>
      simp only [Option.map_some, Option.some.injEq] at h
      exact congrArg some (congrArg some (Fin.ext h))
  · cases r with
    | none => simp at h
    | some a =>
      simp only [Option.map_some, Option.some.injEq] at h
      exact absurd (h ▸ a.isLt) hlt

/-- `OrderedSet.successor` commutes with lifting `Fin n` to `ℕ`. -/
private theorem successor_map_finVal {n : ℕ} (s : Finset (Fin n)) (q : Fin n) :
    OrderedSet.successor (s.map Fin.valEmbedding) q.val =
      (OrderedSet.successor s q).map Fin.val := by
  cases hs : OrderedSet.successor s q with
  | none =>
    simp only [Option.map_none, OrderedSet.successor_eq_none_iff] at hs ⊢
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    exact hs a ha
  | some a =>
    simp only [Option.map_some, OrderedSet.successor_eq_some_iff] at hs ⊢
    refine ⟨Finset.mem_map.mpr ⟨a, hs.1, rfl⟩, hs.2.1, fun b hb hqb => ?_⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
    exact hs.2.2 c hc hqb

private def opOfOrderedSet {d : ℕ} : OrderedSet.Op (Fin (universeSize d)) → Operation
  | .contains q => .member q.val
  | .insert k => .insert k.val
  | .delete k => .erase k.val
  | .minimum => .minimum
  | .successor q => .successor q.val

private theorem orderedSet_step_spec {d w base : ℕ}
    (ha : Fits w (base + span d + 4 * (d + 1)))
    {s : Finset (Fin (universeSize d))} {x : Data 32}
    (o : OrderedSet.Op (Fin (universeSize d)))
    (hx : FinSetRep d base (base + span d) w s x) (harg : argMatchOrderedSetOp o x.regs) :
    ∃ y n, WordRAM.Exec w program x y n ∧
      decodeOrderedSetOp o y.regs = some (OrderedSet.step s o).2 ∧
      FinSetRep d base (base + span d) w (OrderedSet.step s o).1 y ∧
      Modifies (Block.mk base (span d + 4 * (d + 1))).footprint x.mem y.mem ∧
      n ≤ 76 * (d + 1) + 25 := by
  have hu_le := universeSize_le_span d
  have hval : (spec d w).valid (s.map Fin.valEmbedding) (opOfOrderedSet o) := by
    cases o with
    | insert k => exact k.isLt
    | contains q | delete q | successor q =>
      change Fits w q.val
      fits [q.isLt]
    | minimum => trivial
  obtain ⟨y, n, hn, he, hdec, hrep', hfr⟩ :=
    program_step_spec le_rfl (by fits) (opOfOrderedSet o)
      (finSetRep_iff_setRep.mp hx) hval (by cases o <;> exact harg)
  refine ⟨y, n, he, ?_, ?_, fun a ha_not => ?_, hn⟩
  · cases o with
    | contains q =>
      have hmem : (q.val ∈ s.map Fin.valEmbedding) ↔ q ∈ s := by
        simp only [Finset.mem_map, Fin.valEmbedding_apply, Fin.val_eq_val, exists_eq_right]
      simpa only [decodeOrderedSetOp, orderedSetResultType, opOfOrderedSet, decodeOp,
        nativeResultType, spec, OrderedSet.step, hmem] using hdec
    | insert _ | delete _ => rfl
    | minimum =>
      have hdec' := decode_of_map_cast (h := nativeResultType_eq _) hdec
      dsimp only [opOfOrderedSet, nativeResultType, spec] at hdec'
      rw [least_map_finVal] at hdec'
      dsimp only [decodeOrderedSetOp, orderedSetResultType, OrderedSet.step]
      rw [decode_option_fin_of_nat hdec']; rfl
    | successor q =>
      have hdec' := decode_of_map_cast (h := nativeResultType_eq _) hdec
      dsimp only [opOfOrderedSet, nativeResultType, spec] at hdec'
      rw [successor_map_finVal] at hdec'
      dsimp only [decodeOrderedSetOp, orderedSetResultType, OrderedSet.step]
      rw [decode_option_fin_of_nat hdec']; rfl
  · refine finSetRep_iff_setRep.mpr ?_
    cases o with
    | contains _ | minimum | successor _ => exact hrep'
    | insert k =>
      simpa only [OrderedSet.step, opOfOrderedSet, spec, Finset.map_insert,
        Fin.valEmbedding_apply] using hrep'
    | delete k =>
      simpa only [OrderedSet.step, opOfOrderedSet, spec, Finset.map_erase,
        Fin.valEmbedding_apply] using hrep'
  · simp only [Block.mem_footprint, Block.Owns] at ha_not
    exact hfr a (by omega) (by omega)

/-- Certified `WordRAM.StateTransitionImpl` realizing the shared
`Cslib.DataStructure.OrderedSet.spec (Fin (universeSize d))` interface on `subroutineCode` in
`span d + 4 * (d + 1)` contiguous words and `76 * (d + 1) + 25` worst-case body instructions per
operation (`potential = 0`). -/
@[expose] def orderedSetImpl {d w base : ℕ}
    (ha : Fits w (base + span d + 4 * (d + 1))) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl subroutineCode
      (OrderedSet.spec (Fin (universeSize d))) w base ![d]
      (∅ : Finset (Fin (universeSize d))) :=
  Cslib.DataStructure.WordRAM.StateTransitionImpl.ofFn
    (space := span d + 4 * (d + 1))
    (spanTime := 8 * d + 16)
    (setupTime := 8 * span d + 20 * d + 29)
    (initPotential := 0)
    (charge := fun _ _ => 76 * (d + 1) + 25)
    (rep := FinSetRep d base (base + span d) w)
    (potential := fun _ => 0)
    (encode := encodeOrderedSetOp)
    (argMatch := argMatchOrderedSetOp)
    (decode := decodeOrderedSetOp)
    (bounded := FinSetRep.bounded)
    (arguments_fit := fun o _ j _ => by
      have := five_le_span d
      have := universeSize_le_span d
      cases o with
      | contains q | insert q | delete q | successor q =>
        have := q.isLt
        simp only [encodeOrderedSetOp]; split_ifs <;> fits
      | minimum => simp only [encodeOrderedSetOp]; split_ifs <;> fits)
    (encode_matches := fun o regs => by
      cases o <;> simp +decide [argMatchOrderedSetOp, encodeOrderedSetOp])
    (rep_supported := fun hreg hmem hbdd hr => by
      obtain ⟨t, hv, rfl, hrt⟩ := hr.tree
      refine ⟨hbdd, (hreg root rfl).trans hr.root_eq, (hreg stackBase rfl).trans hr.stackBase_eq,
        t, hv, rfl, rep_frame hrt fun a ha_lo ha_hi => ?_⟩
      exact hmem a (by simp only [Block.mem_footprint, Block.Owns]; omega))
    (potential_supported := fun _ _ _ => rfl)
    (clear_nodup := by decide)
    (params_not_clear := fun j => by fin_cases j; decide)
    (incCur_eval := fun h1 hfit => by exact incCur_subroutineCode_eval h1 hfit)
    (span_exec := fun _ hfr hpar => by
      obtain ⟨x₁, he, hmem, hr, hfr', hd⟩ := allocSpanCode_exec ha hfr (hpar 0)
      exact ⟨x₁, he, hmem, hr, hfr', fun j => by fin_cases j; exact hd⟩)
    (setup_exec := fun hx₁ hb _ hpar _ => by
      obtain ⟨y, he, hyb, hyr, hystk, hyfr, hrep, hmod⟩ := initSetupCode_exec hx₁ ha hb (hpar 0)
      exact ⟨y, he, hyfr,
        ⟨hyb, hyr, hystk, Tree.empty d, Tree.valid_empty d, Tree.finElements_empty d, hrep⟩,
        le_rfl, hmod⟩)
    (step_exec := fun o hr _ harg => by
      obtain ⟨y, n, he, hdec, hrep, hmod, hn⟩ := orderedSet_step_spec ha o hr harg
      exact ⟨y, n, he, hdec, hrep, hmod, by omega⟩)

/-- Paid 1-instruction canonical result recoding for `orderedSetImpl`. -/
@[expose] def orderedSetRecoding {d w base : ℕ} (ha : Fits w (base + span d + 4 * (d + 1))) :
    NativeResultRecoding (OrderedSet.Op.Result (α := Fin (universeSize d))) .standard 32 w
      (orderedSetImpl ha).decode (orderedSetImpl ha).rep (orderedSetImpl ha).potential :=
  NativeResultRecoding.ofCanonical out nativeResultBank (orderedSetResultType d)
    (orderedSetResultType_eq d) fun _ _ _ hd => by exact decode_of_map_cast hd

/-- Standalone `DynamicCertificate` for `OrderedSet.spec (Fin (universeSize d))`. -/
@[expose] def orderedSetCertificate {d w base : ℕ} (ha : Fits w (base + span d + 4 * (d + 1))) :
    DynamicCertificate (D := OrderedSet.spec (Fin (universeSize d)))
      ((orderedSetImpl ha).toDynamicProgram (orderedSetRecoding ha)) w :=
  (orderedSetImpl ha).toCertificate (orderedSetRecoding ha) (fun _ _ _ _ => trivial)

/-- Worst-case per-operation instruction bound (`76 * (d + 1) + 27`, counting canonical recoding
and `halt`) for `OrderedSet.spec (Fin (universeSize d))`. -/
theorem orderedSet_instruction_bound {d w base : ℕ} (ha : Fits w (base + span d + 4 * (d + 1))) :
    DataStructure.Bound (orderedSetCertificate ha).impl
      DynamicProgram.OperationTrace.instructions (fun _ _ => 76 * (d + 1) + 27) :=
  (orderedSetImpl ha).toBound (orderedSetRecoding ha) (fun _ _ _ _ => trivial) (fun _ => rfl)

/-- The `OrderedSet.spec (Fin (universeSize d))` per-operation instruction bound written directly
in terms of `universeSize d`. -/
theorem orderedSet_instruction_bound_log {d w base : ℕ}
    (ha : Fits w (base + span d + 4 * (d + 1))) :
    DataStructure.Bound (orderedSetCertificate ha).impl
      DynamicProgram.OperationTrace.instructions
      (fun _ _ => 76 * (Nat.log 2 (Nat.log 2 (universeSize d)) + 1) + 27) := by
  rw [log_log_universeSize]
  exact orderedSet_instruction_bound ha

end Cslib.DataStructure.VanEmdeBoas.WordRAM
