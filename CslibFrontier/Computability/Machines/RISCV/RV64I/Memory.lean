/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.RISCV.RV64I.Register
import Mathlib.Data.BitVec

/-!
# RV64I doubleword access in a shared byte address space

Instruction fetch and LD/SD use the same byte map. The register and control instructions
delegate to `executeRegister`. All mapped bytes can be read or fetched; an independent
permission map controls stores. A store checks all eight mapped, writable bytes before
committing. LD and SD require eight-byte alignment. This is a single-hart execution
environment with no virtual memory, device memory, interrupts, or concurrent writes.

Addresses and register arithmetic wrap modulo `2^64`. The instruction and doubleword
alignment checks ensure that a successful access does not straddle the address-space end.
Code is not immutable by definition: clients prove preservation from the locations written.

`memoryStep` distinguishes unsupported instructions, failed instruction fetch, bad control
targets, and data alignment/access failures. These are local stop reasons, not privileged
RISC-V trap-state transitions. Successful observations include loaded/stored values and
therefore are not a timing-leakage observer. `MemoryRetirement.observe` projects them to
retired control/instruction and access kind/address, erasing transferred values. `ArraySum`
proves architectural trace independence for this projection; physical timing is not modeled.

## Main definitions

* `read64`, `write64`, `WordsAt`: little-endian doubleword access and aligned word-array layout.
* `MemoryFault`, `MemoryAccess`, `MemoryState`, `MemoryInstruction`: shared byte-memory state,
  supported doubleword loads and stores, and local fault outcomes.
* `decodeMemory`, `executeMemory`, `memoryStep`, `memoryLTS`: instruction decoding, execution,
  and labelled transition system over unified byte memory (with `.Tr` unfolding `memoryLTS_tr`).
* `MemoryRetirement.observe`: value-erased architectural control and access-address projection.

## Main results

* `read64_write64`: storing and reloading the eight little-endian bytes recovers the word.
* `write64_frame`: all other bytes are preserved.
* `WordsAt.congr`: a consecutive aligned word array survives changes outside its bytes.
* `memoryStep_of_registerStep`: register-slice execution lifts with unchanged bytes.
* `memoryStep_memory`: a successful store changes exactly its reported eight bytes;
  other successful instructions preserve memory.

## References

The LD/SD field layouts and full-width data effects follow [SailRISCV2026], revision
`06ee55efcf91e21cd74b0ee48f22d85bb35f037b`, `model/extensions/I/base_insts.sail`,
lines 274-331. The model's `vmem_read`/`vmem_write` calls include virtual-memory and
platform behavior outside this aligned, mapped-byte environment. Mechanized correspondence
with generated Sail output is outside this module's scope.
-/

public section

namespace Cslib.RISCV.RV64I

/-- Read eight little-endian bytes, using modular byte addresses and failing on an absent byte.
Alignment is checked by instruction execution, not by this byte-level operation. -/
@[expose] def read64 (memory : ByteMemory) (address : BitVec 64) : Option (BitVec 64) := do
  let b0 ← memory address
  let b1 ← memory (address + 1)
  let b2 ← memory (address + 2)
  let b3 ← memory (address + 3)
  let b4 ← memory (address + 4)
  let b5 ← memory (address + 5)
  let b6 ← memory (address + 6)
  let b7 ← memory (address + 7)
  return b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0

/-- Replace eight consecutive bytes by a word's little-endian representation.
Addresses are modular; instruction execution checks alignment and permission first. -/
@[expose] def write64 (memory : ByteMemory) (address value : BitVec 64) :
    ByteMemory := fun position =>
  if (position - address).toNat < 8 then
    some (value.extractLsb' (8 * (position - address).toNat) 8)
  else memory position

/-- A doubleword write preserves every byte outside its eight modular addresses. -/
theorem write64_frame (memory : ByteMemory) (address value position : BitVec 64)
    (outside : 8 ≤ (position - address).toNat) :
    write64 memory address value position = memory position := by
  simp only [write64, ite_eq_right (Nat.not_lt.mpr outside)]

/-- Reading back a doubleword recovers exactly the stored word, including modular addresses. -/
@[simp, scoped grind =] theorem read64_write64 (memory : ByteMemory) (address value : BitVec 64) :
    read64 (write64 memory address value) address = some value := by
  simp only [read64, write64, BitVec.add_comm address, BitVec.add_sub_cancel, BitVec.sub_self]
  simp only [BitVec.reduceToNat, Nat.reduceLT, ite_true,
    Nat.reduceMul, bind, pure, Option.bind]
  congr 1
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

/-- A doubleword read depends only on its eight byte addresses. -/
theorem read64_congr {first second : ByteMemory} (address : BitVec 64)
    (same : ∀ i < 8, first (address + BitVec.ofNat 64 i) =
      second (address + BitVec.ofNat 64 i)) : read64 first address = read64 second address := by
  have atZero : first address = second address := by simpa using same 0 (by decide)
  simp only [read64, BitVec.ofNat_eq_ofNat, atZero, same 1 (by decide),
    same 2 (by decide), same 3 (by decide),
    same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]

/-- A write cannot unmap a previously mapped byte. -/
theorem write64_isSome {memory : ByteMemory} (address value position : BitVec 64)
    (mapped : (memory position).isSome = true) :
    (write64 memory address value position).isSome = true := by
  simp only [write64]
  split <;> simp_all

/-- A write within a region preserves bytes past that write in the region's modular offsets. -/
theorem write64_frame_offset (memory : ByteMemory) (base value position : BitVec 64)
    (offset : Nat) (afterWrite : offset + 8 ≤ (position - base).toNat) :
    write64 memory (base + BitVec.ofNat 64 offset) value position = memory position := by
  apply write64_frame
  rw [← BitVec.sub_sub]
  have offsetBound : offset < 2 ^ 64 := by have := (position - base).isLt; lia
  have noUnderflow : ¬ BitVec.usubOverflow (position - base) (BitVec.ofNat 64 offset) := by
    simp only [BitVec.usubOverflow, decide_eq_true_eq, Nat.not_lt, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt offsetBound]
    lia
  rw [BitVec.toNat_sub_of_not_usubOverflow noUnderflow]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetBound]
  lia

/-- A doubleword store below a disjoint doubleword read preserves that read. -/
theorem read64_write64_before (memory : ByteMemory) (base value : BitVec 64)
    (low high : Nat) (separate : low + 8 ≤ high) (bounded : high + 8 ≤ 2 ^ 64) :
    read64 (write64 memory (base + BitVec.ofNat 64 low) value) (base + BitVec.ofNat 64 high) =
      read64 memory (base + BitVec.ofNat 64 high) := by
  apply read64_congr
  intro i hi
  apply write64_frame
  rw [add_assoc, add_sub_add_left_eq_sub, ← BitVec.ofNat_add,
    BitVec.ofNat_sub_ofNat_of_le _ _ (by lia) (by lia), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by lia)]
  lia

/-- Consecutive aligned doublewords in memory, advancing by eight modulo `2^64`.
An empty list does not dereference or require alignment of its address. -/
@[expose] def WordsAt (memory : ByteMemory) (address : BitVec 64) : List (BitVec 64) → Prop
  | [] => True
  | value :: values => address.toNat % 8 = 0 ∧ read64 memory address = some value ∧
      WordsAt memory (address + 8) values

/-- A word array depends only on its consecutive bytes, including modular addresses. -/
theorem WordsAt.congr {first second : ByteMemory} (address : BitVec 64)
    (values : List (BitVec 64))
    (same : ∀ i < 8 * values.length, first (address + BitVec.ofNat 64 i) =
      second (address + BitVec.ofNat 64 i)) :
    WordsAt first address values ↔ WordsAt second address values := by
  induction values generalizing address with
  | nil => rfl
  | cons value values ih =>
    have wordEq := read64_congr address (fun i hi => same i (by simp only [List.length_cons]; lia))
    have restEq := ih (address + 8) (by
      intro i hi
      simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc] using
        same (8 + i) (by simp only [List.length_cons]; lia))
    simp only [WordsAt, wordEq, restEq]

/-- Local reasons why the selected execution environment cannot retire an instruction. -/
inductive MemoryFault where
  /-- An unaligned fetch address or an unmapped instruction byte. -/
  | instructionFetch
  /-- A word outside the supported instruction slice. -/
  | unsupportedInstruction
  /-- A taken branch or jump whose target is not four-byte aligned. -/
  | instructionTargetMisaligned
  /-- LD's effective address is not eight-byte aligned. -/
  | loadMisaligned
  /-- LD touches an unmapped byte. -/
  | loadAccess
  /-- SD's effective address is not eight-byte aligned. -/
  | storeMisaligned
  /-- SD touches an unmapped or non-writable byte. -/
  | storeAccess
  deriving DecidableEq, Repr

/-- One successful eight-byte data access, including its value. -/
inductive MemoryAccess where
  /-- A little-endian doubleword read. -/
  | load64 (address value : BitVec 64)
  /-- A little-endian doubleword write. -/
  | store64 (address value : BitVec 64)
  deriving DecidableEq, Repr

/-- Committed register state and the one byte map shared by instructions and data. -/
structure MemoryState where
  /-- The shared RV64I register/PC state. -/
  registers : State
  /-- Every byte available for instruction fetch or data reads. -/
  memory : ByteMemory

/-- Register/control instructions together with full-width loads and stores. -/
inductive MemoryInstruction where
  /-- Execute an existing register/control instruction. -/
  | register (instruction : RegisterInstruction)
  /-- Load a doubleword at base plus a sign-extended 12-bit offset. -/
  | ld (dst base : BitVec 5) (immediate : BitVec 12)
  /-- Store a doubleword at base plus a sign-extended 12-bit offset. -/
  | sd (src base : BitVec 5) (immediate : BitVec 12)
  deriving DecidableEq, Repr

/-- Extend the existing decoder with LD and SD, rejecting other load/store widths. -/
@[expose] def decodeMemory (word : BitVec 32) : Option MemoryInstruction :=
  match decodeRegister word with
  | some instruction => some (.register instruction)
  | none =>
    let opcode := word.extractLsb' 0 7
    let funct3 := word.extractLsb' 12 3
    let base := word.extractLsb' 15 5
    if opcode = 0x03 && funct3 = 3 then
      some (.ld (word.extractLsb' 7 5) base (word.extractLsb' 20 12))
    else if opcode = 0x23 && funct3 = 3 then
      some (.sd (word.extractLsb' 20 5) base
        (word.extractLsb' 25 7 ++ word.extractLsb' 7 5))
    else none

/-- The state and optional data access produced by a decoded instruction. -/
structure MemoryEffect where
  /-- State after successful execution. -/
  state : MemoryState
  /-- Data access, absent for register/control instructions. -/
  access : Option MemoryAccess

/-- Execute a decoded instruction; a failed store commits no prefix of its write.
Writable permissions are fixed throughout a run and do not grant access to unmapped bytes. -/
@[expose] def executeMemory (writable : BitVec 64 → Bool) (state : MemoryState) :
    MemoryInstruction → Except MemoryFault MemoryEffect
  | .register instruction => do
    let some next := executeRegister state.registers instruction
      | throw .instructionTargetMisaligned
    return ⟨{ state with registers := next }, none⟩
  | .ld dst base immediate => do
    let address := state.registers.read base + immediate.signExtend 64
    if address.toNat % 8 != 0 then throw .loadMisaligned
    let some value := read64 state.memory address | throw .loadAccess
    return ⟨{ state with
      registers := state.registers.write dst value (state.registers.pc + 4) },
      some (.load64 address value)⟩
  | .sd src base immediate => do
    let address := state.registers.read base + immediate.signExtend 64
    if address.toNat % 8 != 0 then throw .storeMisaligned
    if !(List.range 8).all (fun i =>
        (state.memory (address + BitVec.ofNat 64 i)).isSome &&
          writable (address + BitVec.ofNat 64 i)) then throw .storeAccess
    let value := state.registers.read src
    return ⟨{ registers := { state.registers with pc := state.registers.pc + 4 }
              memory := write64 state.memory address value }, some (.store64 address value)⟩

/-- A successful architectural retirement, including any full data access. -/
structure MemoryRetirement where
  /-- The same instruction/PC observation as the register slice. -/
  control : Retirement
  /-- Data address and value, absent for register/control instructions. -/
  access : Option MemoryAccess
  deriving DecidableEq, Repr

/-- The kind and address of a successful data access, without its loaded or stored value. -/
inductive MemoryAccessObservation where
  /-- An eight-byte read at the given address. -/
  | load64 (address : BitVec 64)
  /-- An eight-byte write at the given address. -/
  | store64 (address : BitVec 64)
  deriving DecidableEq, Repr

/-- Architectural control flow and data-access locations. Register values, transferred data and
physical clock cycles are absent. Faults remain the separate outcomes of `memoryStep`. -/
structure MemoryObservation where
  /-- Fetched instruction, PC and next PC. -/
  control : Retirement
  /-- Access kind and address, absent for register/control instructions. -/
  access : Option MemoryAccessObservation
  deriving DecidableEq, Repr

/-- Erase transferred values while retaining every retirement and its control/access addresses. -/
@[expose] def MemoryRetirement.observe (retirement : MemoryRetirement) : MemoryObservation :=
  ⟨retirement.control, retirement.access.map fun access => match access with
    | .load64 address _ => .load64 address
    | .store64 address _ => .store64 address⟩

/-- The next state and observation after fetching and executing one instruction. -/
structure MemoryRetired where
  /-- Architectural state after retirement. -/
  state : MemoryState
  /-- Full functional retirement observation. -/
  observation : MemoryRetirement

/-- Fetch and execute using the same memory map, returning an explicit local stop reason. -/
@[expose] def memoryStep (writable : BitVec 64 → Bool) (state : MemoryState) :
    Except MemoryFault MemoryRetired := do
  let some word := fetch32 state.memory state.registers.pc | throw .instructionFetch
  let some instruction := decodeMemory word | throw .unsupportedInstruction
  let effect ← executeMemory writable state instruction
  return ⟨effect.state,
    ⟨⟨state.registers.pc, word, effect.state.registers.pc⟩, effect.access⟩⟩

/-- Successful byte-memory execution, labelled by the instruction and data effects. -/
def memoryLTS (writable : BitVec 64 → Bool) : LTS MemoryState MemoryRetirement :=
  ⟨fun start observation finish => memoryStep writable start = .ok ⟨finish, observation⟩⟩

/-- A transition in `memoryLTS` is a successful `memoryStep` with matching state and label. -/
@[simp, scoped grind =] theorem memoryLTS_tr (writable : BitVec 64 → Bool)
    (start : MemoryState) (observation : MemoryRetirement) (finish : MemoryState) :
    (memoryLTS writable).Tr start observation finish ↔
      memoryStep writable start = .ok ⟨finish, observation⟩ :=
  Iff.rfl

/-- A successful register-slice step lifts to the shared byte-memory semantics without
changing any byte or adding a data access. -/
theorem memoryStep_of_registerStep (writable : BitVec 64 → Bool)
    {memory : ByteMemory} {start finish : State} {observation : Retirement}
    (step : registerStep memory start = some ⟨finish, observation⟩) :
    memoryStep writable ⟨start, memory⟩ =
      .ok ⟨⟨finish, memory⟩, ⟨observation, none⟩⟩ := by
  simp only [registerStep, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at step
  obtain ⟨word, fetched, instruction, decoded, next, executed, equal⟩ := step
  cases equal
  simp [memoryStep, fetched, decodeMemory, decoded, executeMemory, executed,
    pure, Except.pure, bind, Except.bind]

/-- A successful store writes exactly its reported doubleword, after checking its alignment
and every mapped, writable byte. Every other successful instruction preserves memory. -/
theorem memoryStep_memory {writable : BitVec 64 → Bool} {start : MemoryState}
    {retired : MemoryRetired} (step : memoryStep writable start = .ok retired) :
    match retired.observation.access with
    | some (.store64 address value) =>
      retired.state.memory = write64 start.memory address value ∧ address.toNat % 8 = 0 ∧
        ∀ i ∈ List.range 8, (start.memory (address + BitVec.ofNat 64 i)).isSome = true ∧
          writable (address + BitVec.ofNat 64 i) = true
    | _ => retired.state.memory = start.memory := by
  unfold memoryStep at step
  split at step
  · split at step
    · rename_i instruction decoded
      cases instruction with
      | register instruction =>
        simp only [executeMemory] at step
        split at step
        · simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at step
          subst retired
          rfl
        · contradiction
      | ld dst base immediate =>
        simp only [executeMemory] at step
        split at step
        · contradiction
        · split at step
          · simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at step
            subst retired
            rfl
          · contradiction
      | sd src base immediate =>
        simp only [executeMemory] at step
        split at step
        · contradiction
        · split at step
          · contradiction
          · simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq] at step
            subst retired
            simp_all
    · contradiction
  · contradiction

end Cslib.RISCV.RV64I
