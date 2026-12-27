/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (RV64I callable array-sum admission and architectural trace checks)

import CslibFrontier.Computability.Machines.RISCV.RV64I.ArraySum

/-! # Admitted calls and concrete architectural trace boundary checks -/

set_option linter.privateModule false

open Cslib.RISCV.RV64I

private def dataBytes (different : Bool) : List (BitVec 8) :=
  if different then [1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]
  else [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]

private def memory (different : Bool) : ByteMemory := fun address =>
  if 0x10000 ≤ address.toNat ∧ address.toNat < 0x10064 then
    ArraySum.bytes[address.toNat - 0x10000]?
  else if 0x20000 ≤ address.toNat ∧ address.toNat < 0x20018 then
    (dataBytes different)[address.toNat - 0x20000]?
  else if 0x30000 ≤ address.toNat ∧ address.toNat < 0x30020 then some 0 else none

private def writable (address : BitVec 64) : Bool :=
  0x30000 ≤ address.toNat && address.toNat < 0x30020

private def initial (empty different collision : Bool) : MemoryState :=
  ⟨⟨0x10000, fun r => if r = 1 then if collision then 0x10000 else 0x40000
    else if r = 2 then 0x30020
    else if r = 10 then if empty then 0 else 0x20000
    else if r = 11 then if empty then 0 else 3 else 7⟩, memory different⟩

-- This discharges every contract field, including permissions and disjointness.
-- The empty case is admitted even though address zero is unmapped.
example (empty different collision : Bool) :
    ArraySum.CallPrecondition writable (initial empty different collision)
      (if empty then [] else [if different then 1 else 0xffffffffffffffff, 3, 7]) := by
  constructor
  · rfl
  · intro address lower upper
    simp [initial, memory, lower, upper]
  · cases empty <;> rfl
  · cases empty <;> cases different <;>
      simp [initial, WordsAt, memory, dataBytes, read64]
  · cases collision <;> simp [initial]
  · simp [initial]
  · intro i hi
    have checked : ∀ i : Fin 32,
        (memory different (0x30000#64 + BitVec.ofNat 64 i.val)).isSome = true := by
      cases different <;> decide
    simpa [initial] using checked ⟨i, hi⟩
  · intro i hi
    have checked : ∀ i : Fin 32,
        writable (0x30000#64 + BitVec.ofNat 64 i.val) = true := by decide
    simpa [initial] using checked ⟨i, hi⟩
  · intro position lower upper
    simp only [initial, State.read_mk_of_ne_zero, ne_eq, BitVec.ofNat_eq_ofNat, BitVec.reduceEq,
      not_false_eq_true, ↓reduceIte, BitVec.reduceSub]
    simp only [BitVec.toNat_sub, BitVec.reduceToNat, Nat.reducePow, Nat.reduceSub]
    lia
  · cases empty with
    | false =>
      intro i hi
      have checked : ∀ i : Fin 24,
          32 ≤ (0x20000#64 + BitVec.ofNat 64 i.val - 0x30000#64).toNat := by decide
      simpa [initial] using checked ⟨i, hi⟩
    | true =>
      intro i hi
      exact False.elim (Nat.not_lt_zero i hi)

-- A test-only bounded evaluator uses the actual shared memoryStep; it stops by retirement
-- count, never by comparing PC with ra. These checks do not instantiate the trace theorem.
private def run : ℕ → MemoryState → Except MemoryFault (List MemoryRetirement)
  | 0, _ => .ok []
  | n + 1, state => do
    let retired ← memoryStep writable state
    let rest ← run n retired.state
    pure (retired.observation :: rest)

-- Compare the projected fields directly: imported record equality instances are opaque.
private def observed (event : MemoryRetirement) : List (BitVec 64) :=
  let view := event.observe
  [view.control.pc, view.control.instruction.zeroExtend 64, view.control.nextPc] ++
    match view.access with
    | none => [0]
    | some (.load64 address) => [1, address]
    | some (.store64 address) => [2, address]

-- Jointly admitted, different nonempty arrays produce identical architectural observations.
example : (run 46 (initial false false false)).toOption.map List.length = some 46 ∧
    (run 46 (initial false false false)).toOption.map (List.map observed) =
      (run 46 (initial false true false)).toOption.map (List.map observed) := by decide +kernel

-- Data-bearing observations distinguish these runs: erasing load/store values is necessary.
example : (run 46 (initial false false false)).toOption.map
      (List.filterMap fun event => match event.access with
        | some (.load64 _ value) => some value | _ => none) ≠
    (run 46 (initial false true false)).toOption.map
      (List.filterMap fun event => match event.access with
        | some (.load64 _ value) => some value | _ => none) := by decide +kernel

-- Empty/null returns successfully; the final event is the routine's final JALR.
example : (run 16 (initial true false false)).toOption.map (fun events => events.getLast?.map
    (fun event => (event.control.pc, event.control.nextPc))) =
    some (some (0x10058, 0x40000)) := by decide +kernel

-- ra = entry does not mean zero-step completion: all 46 retirements precede this return.
example : (run 46 (initial false false true)).toOption.map (fun events =>
    (events.length, events.getLast?.map (fun event => (event.control.pc, event.control.nextPc)))) =
    some (46, some (0x10058, 0x10000)) := by decide +kernel

private def misalignedInitial (count : BitVec 64) : MemoryState :=
  ⟨⟨0x10000, fun r => if r = 1 then 0x40000 else if r = 2 then 0x30020
    else if r = 10 then 0x20004 else if r = 11 then count else 7⟩, memory true⟩

-- A 4-byte-only aligned input pointer (a0 = 0x20004) succeeds in 16 steps for `count = 0`
-- (empty `WordsAt` performs zero loads), whereas `count = 1` retires 9 instructions and faults
-- with `.error .loadMisaligned` on step 10 (`ld a1, 0(s0)`).
example : (run 16 (misalignedInitial 0)).toOption.map (fun events =>
      (events.length, events.getLast?.map (fun e => (e.control.pc, e.control.nextPc)))) =
      some (16, some (0x10058, 0x40000)) ∧
    (run 9 (misalignedInitial 1)).isOk = true ∧
    (match run 10 (misalignedInitial 1) with
      | .error .loadMisaligned => true | _ => false) = true := by decide +kernel

private def wrapMemory : ByteMemory := fun address =>
  if 0x10000 ≤ address.toNat ∧ address.toNat < 0x10064 then
    ArraySum.bytes[address.toNat - 0x10000]?
  else if 0x30000 ≤ address.toNat ∧ address.toNat < 0x30020 then some 0
  else if address = 0xfffffffffffffff8 then some 10
  else if 0xfffffffffffffff9 ≤ address.toNat then some 0
  else if address = 0 then some 20
  else if address.toNat < 8 then some 0
  else none

private def wrapInitial : MemoryState :=
  ⟨⟨0x10000, fun r => if r = 1 then 0x40000 else if r = 2 then 0x30020
    else if r = 10 then 0xfffffffffffffff8 else if r = 11 then 2 else 7⟩, wrapMemory⟩

private def runFinish : ℕ → MemoryState → Except MemoryFault (List MemoryRetirement × MemoryState)
  | 0, state => .ok ([], state)
  | n + 1, state => do
    let retired ← memoryStep writable state
    let (rest, finish) ← runFinish n retired.state
    pure (retired.observation :: rest, finish)

-- Two aligned words wrapping across `2^64` (`0xfffffffffffffff8` and `0x0`) satisfy
-- `ArraySum.CallPrecondition` (without any artificial non-wrapping hypothesis) and retire
-- cleanly in `16 + 10 * 2 = 36` steps with sum `10 + 20 = 30`.
example : ArraySum.CallPrecondition writable wrapInitial [10, 20] := by
  constructor
  · rfl
  · intro address lower upper
    simp [wrapInitial, wrapMemory, lower, upper]
  · rfl
  · simp [wrapInitial, WordsAt, wrapMemory, read64]
  · decide
  · decide
  · intro i hi
    have checked : ∀ i : Fin 32,
        (wrapMemory (0x30000#64 + BitVec.ofNat 64 i.val)).isSome = true := by decide
    simpa [wrapInitial] using checked ⟨i, hi⟩
  · intro i hi
    have checked : ∀ i : Fin 32,
        writable (0x30000#64 + BitVec.ofNat 64 i.val) = true := by decide
    simpa [wrapInitial] using checked ⟨i, hi⟩
  · intro position lower upper
    simp only [wrapInitial, State.read_mk_of_ne_zero, ne_eq, BitVec.ofNat_eq_ofNat,
      BitVec.reduceEq, not_false_eq_true, ↓reduceIte, BitVec.reduceSub]
    simp only [BitVec.toNat_sub, BitVec.reduceToNat, Nat.reducePow, Nat.reduceSub]
    lia
  · intro i hi
    have checked : ∀ i : Fin 16,
        32 ≤ (0xfffffffffffffff8#64 + BitVec.ofNat 64 i.val - 0x30000#64).toNat := by decide
    simpa [wrapInitial] using checked ⟨i, hi⟩

example : (runFinish 36 wrapInitial).toOption.map (fun (events, finish) =>
    (events.length, finish.registers.read 10, finish.registers.pc)) =
    some (36, 30, 0x40000) := by decide +kernel
