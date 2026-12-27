/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.RISCV.RV64I.Memory
import CslibFrontier.Foundations.Semantics.LTS.PartialStep
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# A callable RV64I array sum

The linked routine loads each doubleword and calls a two-instruction addition helper.
Its 32-byte stack frame saves `ra` and `s0` through `s2`. Words and the accumulator use arithmetic
modulo `2^64`. The code is the 100 bytes of
`tools/systems/rv64-array-sum/sum_u64.S`, placed at `0x10000`.

## Main definitions

* `bytes`, `Loaded`: the 100-byte linked routine and helper image at `[0x10000, 0x10064)`.
* `CallPrecondition`: code, argument, alignment, mapping, and stack-separation obligations.
* `CallPostcondition`: modular sum, return address, callee-saved register, and memory-frame
  guarantees.
* `trace`: value-erased architectural control and memory-address trace of a complete call.

## Main results

* `length_trace`, `trace_return_boundary`: exact retirement count `16 + 10 * count` and unique
  final-JALR boundary at `0x10058`.
* `execution`: proves the entire call, including the helper call, in `16 + 10 * values.length`
  architectural retirements with the projected `trace`.
* `execution_prefix`: characterizes every proper prefix and proves it can retire another
  instruction without faulting.
* `complete_execution`: identifies every execution ending at its first final-JALR retirement,
  recovering the retirement count and functional postcondition.
* `architectural_trace_independent`: proves equal retirement counts and value-erased control,
  instruction, access-kind, and address traces for any two complete admitted calls sharing
  their input address, word count, stack pointer, and return address.

Input array words and stack-frame addresses use modular 64-bit arithmetic: an aligned input array
may wrap across the end of the address space provided every byte remains disjoint from the
32-byte stack frame. An empty input has no alignment
or dereference requirement, so a null input pointer is admitted. Read-only code/input overlap
is allowed: both calls must be admitted, so code overlap can constrain their array words.
Completion is the final JALR at `0x10058`, even if the return address equals the entry point.
The trace theorem excludes data/results and physical cycle counts; it does not constrain
invalid calls or execution in caller memory after the final JALR.

The execution model is the shared single-hart, aligned-access RV64I byte-memory slice.
The Linux probe is a separate conformance check; neither the loader nor Linux is verified
by these statements. Typed source compilation and mechanized correspondence with generated
Sail output are outside this module's scope.

## References

This is an original correctness proof of the displayed routine. The register roles and
16-byte entry-stack alignment follow [RISCVABI2026], sections 1.1 and 2.1. The local
instruction semantics and their Sail source boundary are documented in `Memory`.
-/

public section

namespace Cslib.RISCV.RV64I.ArraySum

/-- The 92-byte `sum_u64` routine followed by its eight-byte `add_words` helper. -/
@[expose] def bytes : List (BitVec 8) :=
  [0x13, 0x01, 0x01, 0xfe, 0x23, 0x3c, 0x11, 0x00, 0x23, 0x38, 0x81, 0x00,
   0x23, 0x34, 0x91, 0x00, 0x23, 0x30, 0x21, 0x01, 0x13, 0x04, 0x05, 0x00,
   0x93, 0x84, 0x05, 0x00, 0x13, 0x09, 0x00, 0x00, 0x63, 0x80, 0x04, 0x02,
   0x83, 0x35, 0x04, 0x00, 0x13, 0x05, 0x09, 0x00, 0xef, 0x00, 0x00, 0x03,
   0x13, 0x09, 0x05, 0x00, 0x13, 0x04, 0x84, 0x00, 0x93, 0x84, 0xf4, 0xff,
   0x6f, 0xf0, 0x5f, 0xfe, 0x13, 0x05, 0x09, 0x00, 0x03, 0x39, 0x01, 0x00,
   0x83, 0x34, 0x81, 0x00, 0x03, 0x34, 0x01, 0x01, 0x83, 0x30, 0x81, 0x01,
   0x13, 0x01, 0x01, 0x02, 0x67, 0x80, 0x00, 0x00, 0x33, 0x05, 0xb5, 0x00,
   0x67, 0x80, 0x00, 0x00]

/-- The exact routine bytes occupy `[0x10000, 0x10064)` in the shared memory map. -/
@[expose] def Loaded (memory : ByteMemory) : Prop :=
  ∀ address, 0x10000 ≤ address.toNat → address.toNat < 0x10064 →
    memory address = bytes[address.toNat - 0x10000]?

/-- Admitted calls: exact code, ordinary argument registers, an aligned writable stack frame,
and a readable input array disjoint from that frame. Addresses follow the modular RV64 model. -/
structure CallPrecondition (writable : BitVec 64 → Bool) (initial : MemoryState)
    (values : List (BitVec 64)) : Prop where
  /-- The routine begins at its linked entry point. -/
  entry : initial.registers.pc = 0x10000
  /-- The shared byte map contains the complete routine and helper. -/
  code : Loaded initial.memory
  /-- Register `a1` carries the number of array words. -/
  count : initial.registers.read 11 = BitVec.ofNat 64 values.length
  /-- Register `a0` points to the supplied aligned little-endian words. -/
  input : WordsAt initial.memory (initial.registers.read 10) values
  /-- The caller's return address is instruction aligned. -/
  returnAligned : (initial.registers.read 1).toNat % 4 = 0
  /-- The caller's stack pointer satisfies the 16-byte ABI alignment. -/
  stackAligned : (initial.registers.read 2).toNat % 16 = 0
  /-- All 32 bytes below the entry stack pointer are mapped. -/
  stackMapped : ∀ i < 32,
    (initial.memory (initial.registers.read 2 - 32 + BitVec.ofNat 64 i)).isSome = true
  /-- All 32 frame bytes permit stores. -/
  stackWritable : ∀ i < 32,
    writable (initial.registers.read 2 - 32 + BitVec.ofNat 64 i) = true
  /-- No code byte lies in the stack frame. -/
  codeSeparate : ∀ position, 0x10000 ≤ position.toNat → position.toNat < 0x10064 →
    32 ≤ (position - (initial.registers.read 2 - 32)).toNat
  /-- No input byte lies in the stack frame. -/
  inputSeparate : ∀ i < 8 * values.length,
    32 ≤ (initial.registers.read 10 + BitVec.ofNat 64 i - (initial.registers.read 2 - 32)).toNat

/-- The result and ABI/frame guarantees when the final JALR retires.
Only argument registers `a0` and `a1` may change; this preserves SP, every callee-saved
register, and the caller's return-address register. The released frame retains its saved words. -/
structure CallPostcondition (initial : MemoryState) (values : List (BitVec 64))
    (finish : MemoryState) : Prop where
  /-- The modular 64-bit sum is returned in `a0`. -/
  result : finish.registers.read 10 = values.foldl (· + ·) 0
  /-- Control returns to the caller's original return address. -/
  returned : finish.registers.pc = initial.registers.read 1
  /-- All registers other than the two argument registers are preserved. -/
  registers : ∀ r, r ≠ 10 → r ≠ 11 → finish.registers.read r = initial.registers.read r
  /-- Every byte outside the frame below the entry stack pointer is preserved. -/
  memory : ∀ position, 32 ≤ (position - (initial.registers.read 2 - 32)).toNat →
    finish.memory position = initial.memory position

private def instructionWords : List (BitVec 32) :=
  [0xfe010113, 0x00113c23, 0x00813823, 0x00913423, 0x01213023, 0x00050413,
   0x00058493, 0x00000913, 0x02048063, 0x00043583, 0x00090513, 0x030000ef,
   0x00050913, 0x00840413, 0xfff48493, 0xfe5ff06f, 0x00090513, 0x00013903,
   0x00813483, 0x01013403, 0x01813083, 0x02010113, 0x00008067, 0x00b50533,
   0x00008067]

private theorem fetch_instruction {memory : ByteMemory} (loaded : Loaded memory)
    (index : Fin 25) :
    fetch32 memory (BitVec.ofNat 64 (0x10000 + 4 * index.val)) =
      some instructionWords[index.val] := by
  change ∀ address, _ → _ → _ at loaded
  fin_cases index <;> simp [fetch32, loaded, instructionWords, bytes, guard, bind, pure]

/-- Loop-head registers: `s0` is the cursor, `s1` the remaining count, and `s2` the sum.
Other registers keep their supplied backing values. -/
private def loopState (memory : ByteMemory) (cursor remaining sum : BitVec 64)
    (initial : BitVec 5 → BitVec 64) : MemoryState :=
  ⟨⟨0x10020, fun r => if r = 8 then cursor else if r = 9 then remaining
    else if r = 18 then sum else initial r⟩, memory⟩

private def iterationTrace (cursor value : BitVec 64) : List MemoryRetirement :=
  [⟨⟨0x10020, 0x02048063, 0x10024⟩, none⟩,
   ⟨⟨0x10024, 0x00043583, 0x10028⟩, some (.load64 cursor value)⟩,
   ⟨⟨0x10028, 0x00090513, 0x1002c⟩, none⟩,
   ⟨⟨0x1002c, 0x030000ef, 0x1005c⟩, none⟩,
   ⟨⟨0x1005c, 0x00b50533, 0x10060⟩, none⟩,
   ⟨⟨0x10060, 0x00008067, 0x10030⟩, none⟩,
   ⟨⟨0x10030, 0x00050913, 0x10034⟩, none⟩,
   ⟨⟨0x10034, 0x00840413, 0x10038⟩, none⟩,
   ⟨⟨0x10038, 0xfff48493, 0x1003c⟩, none⟩,
   ⟨⟨0x1003c, 0xfe5ff06f, 0x10020⟩, none⟩]

private def loopObservations (cursor : BitVec 64) : ℕ → List MemoryObservation
  | 0 => []
  | n + 1 => (iterationTrace cursor 0).map MemoryRetirement.observe ++
      loopObservations (cursor + 8) n

private def entryObservations (base : BitVec 64) : List MemoryObservation :=
  [⟨⟨0x10000, 0xfe010113, 0x10004⟩, none⟩,
   ⟨⟨0x10004, 0x00113c23, 0x10008⟩, some (.store64 (base + 24))⟩,
   ⟨⟨0x10008, 0x00813823, 0x1000c⟩, some (.store64 (base + 16))⟩,
   ⟨⟨0x1000c, 0x00913423, 0x10010⟩, some (.store64 (base + 8))⟩,
   ⟨⟨0x10010, 0x01213023, 0x10014⟩, some (.store64 base)⟩,
   ⟨⟨0x10014, 0x00050413, 0x10018⟩, none⟩,
   ⟨⟨0x10018, 0x00058493, 0x1001c⟩, none⟩,
   ⟨⟨0x1001c, 0x00000913, 0x10020⟩, none⟩]

private def exitObservations (base returnAddress : BitVec 64) : List MemoryObservation :=
  [⟨⟨0x10020, 0x02048063, 0x10040⟩, none⟩,
   ⟨⟨0x10040, 0x00090513, 0x10044⟩, none⟩,
   ⟨⟨0x10044, 0x00013903, 0x10048⟩, some (.load64 base)⟩,
   ⟨⟨0x10048, 0x00813483, 0x1004c⟩, some (.load64 (base + 8))⟩,
   ⟨⟨0x1004c, 0x01013403, 0x10050⟩, some (.load64 (base + 16))⟩,
   ⟨⟨0x10050, 0x01813083, 0x10054⟩, some (.load64 (base + 24))⟩,
   ⟨⟨0x10054, 0x02010113, 0x10058⟩, none⟩,
   ⟨⟨0x10058, 0x00008067, returnAddress⟩, none⟩]

/-- The complete call's architectural observations, determined by its public input address,
entry stack pointer, return address and word count. The last event retires the JALR at
`0x10058`; reaching the return address earlier does not end the call. -/
def trace (input stack returnAddress : BitVec 64) (count : ℕ) :
    List MemoryObservation :=
  entryObservations (stack - 32) ++ loopObservations input count ++
    exitObservations (stack - 32) returnAddress

private theorem length_loopObservations (cursor : BitVec 64) (count : ℕ) :
    (loopObservations cursor count).length = 10 * count := by
  induction count generalizing cursor with
  | zero => rfl
  | succ n ih => simp [loopObservations, iterationTrace, ih, Nat.mul_succ, Nat.add_assoc]

/-- One retirement per observation: eight entry events, ten per input word and eight exit events. -/
@[simp, scoped grind =] theorem length_trace (input stack returnAddress : BitVec 64) (count : ℕ) :
    (trace input stack returnAddress count).length = 16 + 10 * count := by
  simp only [trace, List.length_append, entryObservations, exitObservations,
    List.length_cons, List.length_nil, length_loopObservations]
  lia

private theorem loopObservations_no_return (cursor : BitVec 64) (count : ℕ) :
    ∀ event ∈ loopObservations cursor count, event.control.pc ≠ 0x10058 := by
  induction count generalizing cursor with
  | zero => simp [loopObservations]
  | succ n ih =>
    simp only [loopObservations, List.mem_append]
    intro event member
    rcases member with first | rest
    · simp only [iterationTrace, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at first
      rcases first with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [MemoryRetirement.observe]
    · exact ih (cursor + 8) event rest

/-- Completion is the unique retirement of the final JALR at `0x10058`, at the end of the
specified call trace. This remains true when the return address equals the routine entry
or another address visited during the call. -/
theorem trace_return_boundary (input stack returnAddress : BitVec 64) (count : ℕ) :
    ∃ beforeReturn, trace input stack returnAddress count =
      beforeReturn ++ [⟨⟨0x10058, 0x00008067, returnAddress⟩, none⟩] ∧
      ∀ event ∈ beforeReturn, event.control.pc ≠ 0x10058 := by
  refine ⟨entryObservations (stack - 32) ++ loopObservations input count ++
    (exitObservations (stack - 32) returnAddress).take 7, ?_, ?_⟩
  · simp [trace, exitObservations, List.append_assoc]
  · intro event member
    simp only [List.mem_append] at member
    rcases member with (entry | loop) | leave
    · simp only [entryObservations, List.mem_cons, List.not_mem_nil, or_false] at entry
      rcases entry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · exact loopObservations_no_return input count event loop
    · simp only [exitObservations, List.take_succ_cons, List.take_zero, List.mem_cons,
        List.not_mem_nil, or_false] at leave
      rcases leave with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem decode_8 : decodeMemory 0x02048063#32 = some (.register (.beq 9 0 32)) := rfl
private theorem decode_9 : decodeMemory 0x00043583#32 = some (.ld 11 8 0) := rfl
private theorem decode_10 : decodeMemory 0x00090513#32 = some (.register (.addi 10 18 0)) := rfl
private theorem decode_11 : decodeMemory 0x030000ef#32 = some (.register (.jal 1 48)) := rfl
private theorem decode_12 : decodeMemory 0x00050913#32 = some (.register (.addi 18 10 0)) := rfl
private theorem decode_13 : decodeMemory 0x00840413#32 = some (.register (.addi 8 8 8)) := rfl
private theorem decode_14 : decodeMemory 0xfff48493#32 = some (.register (.addi 9 9 0xfff)) := rfl
private theorem decode_15 : decodeMemory 0xfe5ff06f#32 = some (.register (.jal 0 0x1fffe4)) := rfl
private theorem decode_23 :
    decodeMemory 0x00b50533#32 = some (.register (.register .add 10 10 11)) := rfl
private theorem decode_24 : decodeMemory 0x00008067#32 = some (.register (.jalr 0 1 0)) := rfl

private theorem helper_call (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (initial : BitVec 5 → BitVec 64) (loaded : Loaded memory) :
    (memoryLTS writable).MTr ⟨⟨0x1002c, initial⟩, memory⟩
      [⟨⟨0x1002c, 0x030000ef, 0x1005c⟩, none⟩,
       ⟨⟨0x1005c, 0x00b50533, 0x10060⟩, none⟩,
       ⟨⟨0x10060, 0x00008067, 0x10030⟩, none⟩]
      ⟨⟨0x10030, fun r => if r = 10 then initial 10 + initial 11
        else if r = 1 then 0x10030 else initial r⟩, memory⟩ := by
  have f11 : fetch32 memory 0x1002c#64 = some 0x030000ef#32 :=
    fetch_instruction loaded 11
  have f23 : fetch32 memory 0x1005c#64 = some 0x00b50533#32 :=
    fetch_instruction loaded 23
  have f24 : fetch32 memory 0x10060#64 = some 0x00008067#32 :=
    fetch_instruction loaded 24
  iterate 3
    eapply LTS.MTr.stepL
    · simp [memoryStep, executeMemory, executeRegister, bind, Except.bind, pure, Except.pure,
        Option.bind, guard, f11, f23, f24, decode_11, decode_23, decode_24]
      rfl
  apply (LTS.MTr.nil_iff _ _ _).mpr
  simp [State.write_of_ne_zero]

private theorem advance (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (initial : BitVec 5 → BitVec 64) (loaded : Loaded memory) :
    (memoryLTS writable).MTr ⟨⟨0x10030, initial⟩, memory⟩
      [⟨⟨0x10030, 0x00050913, 0x10034⟩, none⟩,
       ⟨⟨0x10034, 0x00840413, 0x10038⟩, none⟩,
       ⟨⟨0x10038, 0xfff48493, 0x1003c⟩, none⟩,
       ⟨⟨0x1003c, 0xfe5ff06f, 0x10020⟩, none⟩]
      (loopState memory (initial 8 + 8) (initial 9 - 1) (initial 10) initial) := by
  have f12 : fetch32 memory 0x10030#64 = some 0x00050913#32 := fetch_instruction loaded 12
  have f13 : fetch32 memory 0x10034#64 = some 0x00840413#32 := fetch_instruction loaded 13
  have f14 : fetch32 memory 0x10038#64 = some 0xfff48493#32 := fetch_instruction loaded 14
  have f15 : fetch32 memory 0x1003c#64 = some 0xfe5ff06f#32 := fetch_instruction loaded 15
  iterate 4
    eapply LTS.MTr.stepL
    · rw [memoryLTS_tr]
      dsimp only [memoryStep, executeMemory, executeRegister, State.write_pc]
      simp only [bind, Except.bind, pure, Except.pure, Option.bind, guard, BitVec.ofNat_eq_ofNat,
        f12, f13, f14, f15, decode_12, decode_13, decode_14, decode_15,
        State.read_mk_of_ne_zero, State.read_write_ne, State.write_zero,
        ne_eq, BitVec.reduceEq, not_false_eq_true, ↓reduceIte, BitVec.reduceSignExtend,
        BitVec.reduceAdd, BitVec.add_zero, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
        Except.ok.injEq, MemoryRetired.mk.injEq]
      refine ⟨rfl, ?_⟩
      trivial
  apply (LTS.MTr.nil_iff _ _ _).mpr
  simp only [loopState, BitVec.sub_eq_add_neg, BitVec.ofNat_eq_ofNat, BitVec.reduceNeg]
  refine congrArg (MemoryState.mk · memory) (State.ext rfl (funext fun r => ?_))
  by_cases h8 : r = 8#5 <;> by_cases h9 : r = 9#5 <;> by_cases h18 : r = 18#5 <;>
    simp [h8, h9, h18]

/-- A nonempty loop iteration loads one word and makes the actual helper call. -/
private theorem iteration (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (cursor remaining sum value : BitVec 64) (initial : BitVec 5 → BitVec 64)
    (loaded : Loaded memory) (nonempty : remaining ≠ 0)
    (aligned : cursor.toNat % 8 = 0) (word : read64 memory cursor = some value) :
    ∃ next, (memoryLTS writable).MTr
      (loopState memory cursor remaining sum initial) (iterationTrace cursor value)
      (loopState memory (cursor + 8) (remaining - 1) (sum + value) next) ∧
      (∀ r, r ≠ 1 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 18 → next r = initial r) := by
  have f8 : fetch32 memory 0x10020#64 = some 0x02048063#32 := fetch_instruction loaded 8
  have f9 : fetch32 memory 0x10024#64 = some 0x00043583#32 := fetch_instruction loaded 9
  have f10 : fetch32 memory 0x10028#64 = some 0x00090513#32 := fetch_instruction loaded 10
  change remaining ≠ 0#64 at nonempty
  let args := fun r => if r = 10 then sum else if r = 11 then value
    else (loopState memory cursor remaining sum initial).registers.regs r
  have prepared : (memoryLTS writable).MTr (loopState memory cursor remaining sum initial)
      [⟨⟨0x10020, 0x02048063, 0x10024⟩, none⟩,
       ⟨⟨0x10024, 0x00043583, 0x10028⟩, some (.load64 cursor value)⟩,
       ⟨⟨0x10028, 0x00090513, 0x1002c⟩, none⟩]
      ⟨⟨0x1002c, args⟩, memory⟩ := by
    iterate 3
      eapply LTS.MTr.stepL
      · simp [memoryStep, loopState, executeMemory, executeRegister, bind, Except.bind, pure,
          Except.pure, f8, f9, f10, decode_8, decode_9, decode_10, nonempty, aligned, word]
        rfl
    apply (LTS.MTr.nil_iff _ _ _).mpr
    simp [args, loopState, State.write_of_ne_zero]
  let next := fun r => if r = 10 then sum + value else if r = 1 then 0x10030 else args r
  have call : (memoryLTS writable).MTr ⟨⟨0x1002c, args⟩, memory⟩
      [⟨⟨0x1002c, 0x030000ef, 0x1005c⟩, none⟩,
       ⟨⟨0x1005c, 0x00b50533, 0x10060⟩, none⟩,
       ⟨⟨0x10060, 0x00008067, 0x10030⟩, none⟩]
      ⟨⟨0x10030, next⟩, memory⟩ := by
    simpa [next, args] using helper_call memory writable args loaded
  have suffix : (memoryLTS writable).MTr ⟨⟨0x10030, next⟩, memory⟩
      [⟨⟨0x10030, 0x00050913, 0x10034⟩, none⟩,
       ⟨⟨0x10034, 0x00840413, 0x10038⟩, none⟩,
       ⟨⟨0x10038, 0xfff48493, 0x1003c⟩, none⟩,
       ⟨⟨0x1003c, 0xfe5ff06f, 0x10020⟩, none⟩]
      (loopState memory (cursor + 8) (remaining - 1) (sum + value) next) := by
    simpa [next, args, loopState] using advance memory writable next loaded
  refine ⟨next, prepared.comp _ (call.comp _ suffix), ?_⟩
  intro r h1 h8 h9 h10 h11 h18
  simp only [BitVec.ofNat_eq_ofNat] at h1 h8 h9 h10 h11 h18
  simp [next, args, loopState, h1, h8, h9, h10, h11, h18]

private theorem loop (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (values : List (BitVec 64)) (cursor sum : BitVec 64) (initial : BitVec 5 → BitVec 64)
    (loaded : Loaded memory) (fits : values.length < 2 ^ 64)
    (words : WordsAt memory cursor values) :
    ∃ trace cursor' next, (memoryLTS writable).MTr
      (loopState memory cursor (BitVec.ofNat 64 values.length) sum initial) trace
      (loopState memory cursor' 0 (values.foldl (· + ·) sum) next) ∧
      trace.length = 10 * values.length ∧
      trace.map MemoryRetirement.observe = loopObservations cursor values.length ∧
      (∀ r, r ≠ 1 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 18 → next r = initial r) := by
  induction values generalizing cursor sum initial with
  | nil => exact ⟨[], cursor, initial, .refl, rfl, rfl, fun _ _ _ _ _ _ _ => rfl⟩
  | cons value values ih =>
    obtain ⟨aligned, word, rest⟩ := words
    have nonempty : BitVec.ofNat 64 (value :: values).length ≠ 0 := by
      intro equal
      have equalNat := congrArg BitVec.toNat equal
      change (value :: values).length % 2 ^ 64 = 0 at equalNat
      rw [Nat.mod_eq_of_lt fits] at equalNat
      simp at equalNat
    obtain ⟨middle, first, firstFrame⟩ := iteration memory writable cursor
      (BitVec.ofNat 64 (value :: values).length) sum value initial loaded nonempty aligned word
    simp only [List.length_cons, BitVec.ofNat_add, BitVec.ofNat_eq_ofNat,
      BitVec.add_sub_cancel] at first
    obtain ⟨trace, cursor', next, remaining, remainingLength, remainingTrace, remainingFrame⟩ :=
      ih (cursor + 8) (sum + value) middle (by simpa using Nat.lt_of_succ_lt fits) rest
    refine ⟨iterationTrace cursor value ++ trace, cursor', next, ?_, ?_, ?_, ?_⟩
    · simpa only [List.length_cons, List.foldl_cons, BitVec.ofNat_add,
        BitVec.ofNat_eq_ofNat] using first.comp _ remaining
    · simp only [List.length_append, iterationTrace, List.length_cons, List.length_nil,
        remainingLength]
      lia
    · simp [loopObservations, remainingTrace, iterationTrace,
        MemoryRetirement.observe]
    intro r h1 h8 h9 h10 h11 h18
    exact (remainingFrame r h1 h8 h9 h10 h11 h18).trans (firstFrame r h1 h8 h9 h10 h11 h18)

private def saveFrame (memory : ByteMemory) (base : BitVec 64)
    (initial : BitVec 5 → BitVec 64) : ByteMemory :=
  let memory := write64 memory (base + 24) (initial 1)
  let memory := write64 memory (base + 16) (initial 8)
  let memory := write64 memory (base + 8) (initial 9)
  write64 memory base (initial 18)

private theorem saveFrame_frame (memory : ByteMemory) (base : BitVec 64)
    (initial : BitVec 5 → BitVec 64) (position : BitVec 64)
    (outside : 32 ≤ (position - base).toNat) :
    saveFrame memory base initial position = memory position := by
  unfold saveFrame
  simp only [BitVec.ofNat_eq_ofNat]
  rw [write64_frame _ _ _ _ (by lia)]
  rw [write64_frame_offset _ _ _ _ 8 (by lia)]
  rw [write64_frame_offset _ _ _ _ 16 (by lia)]
  rw [write64_frame_offset _ _ _ _ 24 (by lia)]

private theorem saveFrame_read (memory : ByteMemory) (base : BitVec 64)
    (initial : BitVec 5 → BitVec 64) :
    read64 (saveFrame memory base initial) base = some (initial 18) ∧
    read64 (saveFrame memory base initial) (base + 8) = some (initial 9) ∧
    read64 (saveFrame memory base initial) (base + 16) = some (initial 8) ∧
    read64 (saveFrame memory base initial) (base + 24) = some (initial 1) := by
  have clear (m : ByteMemory) (value : BitVec 64) (high : Nat)
      (positive : 8 ≤ high) (bounded : high + 8 ≤ 2 ^ 64) :
      read64 (write64 m base value) (base + BitVec.ofNat 64 high) =
        read64 m (base + BitVec.ofNat 64 high) := by
    simpa using read64_write64_before m base value 0 high positive bounded
  simp only [saveFrame, read64_write64, BitVec.ofNat_eq_ofNat]
  rw [clear _ _ 8 (by decide) (by decide), read64_write64]
  rw [clear _ _ 16 (by decide) (by decide),
    read64_write64_before _ _ _ 8 16 (by decide) (by decide), read64_write64]
  rw [clear _ _ 24 (by decide) (by decide),
    read64_write64_before _ _ _ 8 24 (by decide) (by decide),
    read64_write64_before _ _ _ 16 24 (by decide) (by decide), read64_write64]
  trivial

private theorem loaded_store (memory : ByteMemory) (base value : BitVec 64)
    (loaded : Loaded memory)
    (separate : ∀ position, 0x10000 ≤ position.toNat → position.toNat < 0x10064 →
      32 ≤ (position - base).toNat) (offset : Nat) (inside : offset + 8 ≤ 32) :
    Loaded (write64 memory (base + BitVec.ofNat 64 offset) value) := by
  intro position lower upper
  rw [write64_frame_offset _ _ _ _ _ (by have := separate position lower upper; lia)]
  exact loaded position lower upper

private theorem stack_access (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (base : BitVec 64) (mapped : ∀ i < 32, (memory (base + BitVec.ofNat 64 i)).isSome = true)
    (allowed : ∀ i < 32, writable (base + BitVec.ofNat 64 i) = true)
    (offset : Nat) (inside : offset + 8 ≤ 32) :
    (List.range 8).all (fun i =>
      (memory (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i)).isSome &&
        writable (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i)) = true := by
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true]
  intro i hi
  have index : offset + i < 32 := by lia
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using
    And.intro (mapped (offset + i) index) (allowed (offset + i) index)

private theorem save_stores (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (base : BitVec 64) (initial : BitVec 5 → BitVec 64)
    (loaded : Loaded memory) (sp : initial 2 = base) (aligned : base.toNat % 8 = 0)
    (mapped : ∀ i < 32, (memory (base + BitVec.ofNat 64 i)).isSome = true)
    (allowed : ∀ i < 32, writable (base + BitVec.ofNat 64 i) = true)
    (separate : ∀ position, 0x10000 ≤ position.toNat → position.toNat < 0x10064 →
      32 ≤ (position - base).toNat) :
    (memoryLTS writable).MTr ⟨⟨0x10004, initial⟩, memory⟩
      [⟨⟨0x10004, 0x00113c23, 0x10008⟩, some (.store64 (base + 24) (initial 1))⟩,
       ⟨⟨0x10008, 0x00813823, 0x1000c⟩, some (.store64 (base + 16) (initial 8))⟩,
       ⟨⟨0x1000c, 0x00913423, 0x10010⟩, some (.store64 (base + 8) (initial 9))⟩,
       ⟨⟨0x10010, 0x01213023, 0x10014⟩, some (.store64 base (initial 18))⟩]
      ⟨⟨0x10014, initial⟩, saveFrame memory base initial⟩ := by
  let m1 := write64 memory (base + 24) (initial 1)
  let m2 := write64 m1 (base + 16) (initial 8)
  let m3 := write64 m2 (base + 8) (initial 9)
  have l1 : Loaded m1 := loaded_store memory base (initial 1) loaded separate 24 (by decide)
  have l2 : Loaded m2 := loaded_store m1 base (initial 8) l1 separate 16 (by decide)
  have l3 : Loaded m3 := loaded_store m2 base (initial 9) l2 separate 8 (by decide)
  have mapped1 : ∀ i < 32, (m1 (base + BitVec.ofNat 64 i)).isSome = true :=
    fun i hi => write64_isSome _ _ _ (mapped i hi)
  have mapped2 : ∀ i < 32, (m2 (base + BitVec.ofNat 64 i)).isSome = true :=
    fun i hi => write64_isSome _ _ _ (mapped1 i hi)
  have mapped3 : ∀ i < 32, (m3 (base + BitVec.ofNat 64 i)).isSome = true :=
    fun i hi => write64_isSome _ _ _ (mapped2 i hi)
  have a24 := stack_access memory writable base mapped allowed 24 (by decide)
  have a16 := stack_access m1 writable base mapped1 allowed 16 (by decide)
  have a8 := stack_access m2 writable base mapped2 allowed 8 (by decide)
  have a0 := stack_access m3 writable base mapped3 allowed 0 (by decide)
  have f1 : fetch32 memory 0x10004#64 = some 0x00113c23#32 := fetch_instruction loaded 1
  have f2 : fetch32 m1 0x10008#64 = some 0x00813823#32 := fetch_instruction l1 2
  have f3 : fetch32 m2 0x1000c#64 = some 0x00913423#32 := fetch_instruction l2 3
  have f4 : fetch32 m3 0x10010#64 = some 0x01213023#32 := fetch_instruction l3 4
  have d1 : decodeMemory 0x00113c23#32 = some (.sd 1 2 24) := rfl
  have d2 : decodeMemory 0x00813823#32 = some (.sd 8 2 16) := rfl
  have d3 : decodeMemory 0x00913423#32 = some (.sd 9 2 8) := rfl
  have d4 : decodeMemory 0x01213023#32 = some (.sd 18 2 0) := rfl
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at sp a0
  simp only [m1, m2, m3, BitVec.ofNat_eq_ofNat] at f2 f3 f4 a16 a8 a0
  iterate 4
    eapply LTS.MTr.stepL
    · simp only [memoryLTS_tr, memoryStep, BitVec.ofNat_eq_ofNat, f1, f2, f3, f4, d1, d2, d3, d4,
        executeMemory, bind, Except.bind, State.read_mk_of_ne_zero, ne_eq, BitVec.reduceEq,
        not_false_eq_true, sp, BitVec.reduceSignExtend, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod, Nat.add_mod, Nat.dvd_refl, Nat.mod_mod_of_dvd,
        Nat.reduceDvd, aligned, Nat.add_zero, Nat.zero_mod, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, a24, Bool.not_true, pure, Except.pure, BitVec.reduceAdd,
        Except.ok.injEq, MemoryRetired.mk.injEq, and_true, a16, a8, BitVec.add_zero, a0]
      rfl
  exact .refl

private theorem allocate (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (base : BitVec 64) (initial : BitVec 5 → BitVec 64)
    (loaded : Loaded memory) (sp : initial 2 = base + 32) :
    (memoryLTS writable).Tr ⟨⟨0x10000, initial⟩, memory⟩
      ⟨⟨0x10000, 0xfe010113, 0x10004⟩, none⟩
      ⟨⟨0x10004, fun r => if r = 2 then base else initial r⟩, memory⟩ := by
  have fetched : fetch32 memory 0x10000#64 = some 0xfe010113#32 := fetch_instruction loaded 0
  have decoded : decodeMemory 0xfe010113#32 = some (.register (.addi 2 2 0xfe0)) := rfl
  simp only [BitVec.ofNat_eq_ofNat] at sp
  simp [memoryStep, fetched, decoded, executeMemory, executeRegister, bind, Except.bind, pure,
    Except.pure, sp, BitVec.add_assoc, State.write_of_ne_zero]

private theorem initialize_loop (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (initial : BitVec 5 → BitVec 64) (loaded : Loaded memory) :
    (memoryLTS writable).MTr ⟨⟨0x10014, initial⟩, memory⟩
      [⟨⟨0x10014, 0x00050413, 0x10018⟩, none⟩,
       ⟨⟨0x10018, 0x00058493, 0x1001c⟩, none⟩,
       ⟨⟨0x1001c, 0x00000913, 0x10020⟩, none⟩]
      (loopState memory (initial 10) (initial 11) 0 initial) := by
  have f5 : fetch32 memory 0x10014#64 = some 0x00050413#32 := fetch_instruction loaded 5
  have f6 : fetch32 memory 0x10018#64 = some 0x00058493#32 := fetch_instruction loaded 6
  have f7 : fetch32 memory 0x1001c#64 = some 0x00000913#32 := fetch_instruction loaded 7
  have d5 : decodeMemory 0x00050413#32 = some (.register (.addi 8 10 0)) := rfl
  have d6 : decodeMemory 0x00058493#32 = some (.register (.addi 9 11 0)) := rfl
  have d7 : decodeMemory 0x00000913#32 = some (.register (.addi 18 0 0)) := rfl
  iterate 3
    eapply LTS.MTr.stepL
    · simp [memoryStep, executeMemory, executeRegister, bind, Except.bind, pure, Except.pure,
        f5, f6, f7, d5, d6, d7]
      rfl
  apply (LTS.MTr.nil_iff _ _ _).mpr
  simp only [loopState]
  refine congrArg (MemoryState.mk · memory) (State.ext rfl (funext fun r => ?_))
  by_cases h8 : r = 8#5
  · simp [h8]
  by_cases h9 : r = 9#5
  · simp [h9]
  by_cases h18 : r = 18#5 <;> simp [h8, h9, h18]

private theorem prologue (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (base : BitVec 64) (initial : BitVec 5 → BitVec 64)
    (loaded : Loaded memory) (sp : initial 2 = base + 32) (aligned : base.toNat % 8 = 0)
    (mapped : ∀ i < 32, (memory (base + BitVec.ofNat 64 i)).isSome = true)
    (allowed : ∀ i < 32, writable (base + BitVec.ofNat 64 i) = true)
    (separate : ∀ position, 0x10000 ≤ position.toNat → position.toNat < 0x10064 →
      32 ≤ (position - base).toNat) :
    ∃ trace, (memoryLTS writable).MTr ⟨⟨0x10000, initial⟩, memory⟩ trace
      (loopState (saveFrame memory base initial) (initial 10) (initial 11) 0
        (fun r => if r = 2 then base else initial r)) ∧ trace.length = 8 ∧
      trace.map MemoryRetirement.observe = entryObservations base := by
  let lowered := fun r => if r = 2 then base else initial r
  have saved := save_stores memory writable base lowered loaded (by simp [lowered])
    aligned mapped allowed separate
  have loadedSaved : Loaded (saveFrame memory base lowered) := by
    intro position lower upper
    rw [saveFrame_frame _ _ _ _ (separate position lower upper)]
    exact loaded position lower upper
  have entered := initialize_loop (saveFrame memory base lowered) writable lowered loadedSaved
  have run : ∃ trace, (memoryLTS writable).MTr ⟨⟨0x10000, initial⟩, memory⟩ trace
      (loopState (saveFrame memory base lowered) (lowered 10) (lowered 11) 0 lowered) ∧
      trace.length = 8 ∧ trace.map MemoryRetirement.observe = entryObservations base :=
    ⟨_, ((LTS.MTr.single _ (allocate memory writable base initial loaded sp)).comp _ saved).comp _
      entered, rfl, rfl⟩
  simpa [lowered, saveFrame] using run

private def restoreRegs (saved current : BitVec 5 → BitVec 64) : BitVec 5 → BitVec 64 :=
  fun r => if r = 1 ∨ r = 8 ∨ r = 9 ∨ r = 18 then saved r else current r

private theorem restore_loads (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (base : BitVec 64) (saved current : BitVec 5 → BitVec 64)
    (loaded : Loaded (saveFrame memory base saved)) (sp : current 2 = base)
    (aligned : base.toNat % 8 = 0) :
    (memoryLTS writable).MTr ⟨⟨0x10044, current⟩, saveFrame memory base saved⟩
      [⟨⟨0x10044, 0x00013903, 0x10048⟩, some (.load64 base (saved 18))⟩,
       ⟨⟨0x10048, 0x00813483, 0x1004c⟩, some (.load64 (base + 8) (saved 9))⟩,
       ⟨⟨0x1004c, 0x01013403, 0x10050⟩, some (.load64 (base + 16) (saved 8))⟩,
       ⟨⟨0x10050, 0x01813083, 0x10054⟩, some (.load64 (base + 24) (saved 1))⟩]
      ⟨⟨0x10054, restoreRegs saved current⟩, saveFrame memory base saved⟩ := by
  have f17 : fetch32 (saveFrame memory base saved) 0x10044#64 = some 0x00013903#32 :=
    fetch_instruction loaded 17
  have f18 : fetch32 (saveFrame memory base saved) 0x10048#64 = some 0x00813483#32 :=
    fetch_instruction loaded 18
  have f19 : fetch32 (saveFrame memory base saved) 0x1004c#64 = some 0x01013403#32 :=
    fetch_instruction loaded 19
  have f20 : fetch32 (saveFrame memory base saved) 0x10050#64 = some 0x01813083#32 :=
    fetch_instruction loaded 20
  have d17 : decodeMemory 0x00013903#32 = some (.ld 18 2 0) := rfl
  have d18 : decodeMemory 0x00813483#32 = some (.ld 9 2 8) := rfl
  have d19 : decodeMemory 0x01013403#32 = some (.ld 8 2 16) := rfl
  have d20 : decodeMemory 0x01813083#32 = some (.ld 1 2 24) := rfl
  obtain ⟨r0, r8, r16, r24⟩ := saveFrame_read memory base saved
  simp only [BitVec.ofNat_eq_ofNat] at sp r0 r8 r16 r24
  iterate 4
    eapply LTS.MTr.stepL
    · simp only [memoryLTS_tr, memoryStep, BitVec.ofNat_eq_ofNat, f17, f18, f19, f20,
        d17, d18, d19, d20, executeMemory, bind, Except.bind, State.read_write_ne,
        State.read_mk_of_ne_zero, ne_eq, BitVec.reduceEq, not_false_eq_true, sp,
        BitVec.reduceSignExtend, BitVec.add_zero, aligned, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, r0, pure, Except.pure, State.write_pc, BitVec.reduceAdd, Except.ok.injEq,
        MemoryRetired.mk.injEq, and_true, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod, Nat.add_mod, Nat.dvd_refl, Nat.mod_mod_of_dvd, Nat.reduceDvd, r8,
        Nat.add_zero, Nat.zero_mod, r16, r24]
      rfl
  apply (LTS.MTr.nil_iff _ _ _).mpr
  refine congrArg (MemoryState.mk · (saveFrame memory base saved))
    (State.ext rfl (funext fun r => ?_))
  by_cases h1 : r = 1#5
  · simp [restoreRegs, h1]
  by_cases h8 : r = 8#5
  · simp [restoreRegs, h8]
  by_cases h9 : r = 9#5
  · simp [restoreRegs, h9]
  by_cases h18 : r = 18#5 <;> simp [restoreRegs, h1, h8, h9, h18]

private theorem return_to_caller (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (current : BitVec 5 → BitVec 64) (loaded : Loaded memory)
    (aligned : (current 1 &&& ~~~(1 : BitVec 64)).toNat % 4 = 0) :
    (memoryLTS writable).MTr ⟨⟨0x10054, current⟩, memory⟩
      [⟨⟨0x10054, 0x02010113, 0x10058⟩, none⟩,
       ⟨⟨0x10058, 0x00008067, current 1 &&& ~~~(1 : BitVec 64)⟩, none⟩]
      ⟨⟨current 1 &&& ~~~(1 : BitVec 64),
        fun r => if r = 2 then current 2 + 32 else current r⟩, memory⟩ := by
  have f21 : fetch32 memory 0x10054#64 = some 0x02010113#32 := fetch_instruction loaded 21
  have f22 : fetch32 memory 0x10058#64 = some 0x00008067#32 := fetch_instruction loaded 22
  have d21 : decodeMemory 0x02010113#32 = some (.register (.addi 2 2 32)) := rfl
  have d22 : decodeMemory 0x00008067#32 = some (.register (.jalr 0 1 0)) := rfl
  simp only [BitVec.toNat_and, BitVec.ofNat_eq_ofNat] at aligned
  change ((current 1#5).toNat &&& 0xfffffffffffffffe) % 4 = 0 at aligned
  iterate 2
    eapply LTS.MTr.stepL
    · simp [memoryStep, executeMemory, executeRegister, bind, Except.bind, pure, Except.pure,
        Option.bind, guard, f21, f22, d21, d22, aligned]
      rfl
  apply (LTS.MTr.nil_iff _ _ _).mpr
  simp [State.write_of_ne_zero]

private theorem leave_loop (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (cursor sum : BitVec 64) (current : BitVec 5 → BitVec 64) (loaded : Loaded memory) :
    (memoryLTS writable).MTr (loopState memory cursor 0 sum current)
      [⟨⟨0x10020, 0x02048063, 0x10040⟩, none⟩,
       ⟨⟨0x10040, 0x00090513, 0x10044⟩, none⟩]
      ⟨⟨0x10044, fun r => if r = 10 then sum
        else (loopState memory cursor 0 sum current).registers.regs r⟩, memory⟩ := by
  have f8 : fetch32 memory 0x10020#64 = some 0x02048063#32 := fetch_instruction loaded 8
  have f16 : fetch32 memory 0x10040#64 = some 0x00090513#32 := fetch_instruction loaded 16
  iterate 2
    eapply LTS.MTr.stepL
    · simp [memoryStep, loopState, executeMemory, executeRegister, bind, Except.bind, pure,
        Except.pure, Option.bind, guard, f8, f16, decode_8, decode_10]
      rfl
  apply (LTS.MTr.nil_iff _ _ _).mpr
  simp [loopState, State.write_of_ne_zero]

private theorem return_address_clear (address : BitVec 64) (aligned : address.toNat % 4 = 0) :
    address &&& ~~~(1 : BitVec 64) = address := by
  have even : address.toNat % 2 = 0 := by
    rw [← Nat.mod_mod_of_dvd address.toNat (by decide : 2 ∣ 4), aligned]
  have zero : address &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simpa using even
  have splitBits := @BitVec.and_or_distrib_left 64 address 1#64 (~~~1#64)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.or_not_self, BitVec.and_allOnes, zero,
    BitVec.zero_or] using splitBits.symm

/-- The actual fetched routine sums every admitted input and returns with its ABI and frame
contract after exactly `16 + 10 * values.length` architectural retirements. This is a theorem
about the local RV64I semantics, not Linux or Sail correspondence or physical clock timing. -/
theorem execution (writable : BitVec 64 → Bool) (initial : MemoryState)
    (values : List (BitVec 64)) (admitted : CallPrecondition writable initial values) :
    ∃ observations finish, (memoryLTS writable).MTr initial observations finish ∧
      observations.length = 16 + 10 * values.length ∧ CallPostcondition initial values finish ∧
      observations.map MemoryRetirement.observe = trace (initial.registers.read 10)
        (initial.registers.read 2) (initial.registers.read 1) values.length := by
  rcases initial with ⟨⟨pc, regs⟩, memory⟩
  have entry := admitted.entry
  change pc = 0x10000 at entry
  subst pc
  let base := regs 2#5 - 32#64
  let lowered := fun r => if r = 2 then base else regs r
  let framed := saveFrame memory base regs
  have sp : regs 2#5 = base + 32#64 := by simp only [base, BitVec.sub_add_cancel]
  have aligned16 : (regs 2#5).toNat % 16 = 0 := by
    simpa using admitted.stackAligned
  have aligned8 : (regs 2#5).toNat % 8 = 0 := by
    rw [← Nat.mod_mod_of_dvd (regs 2#5).toNat (by decide : 8 ∣ 16), aligned16]
  have aligned : base.toNat % 8 = 0 := by
    simp [base, BitVec.toNat_sub, Nat.add_mod, aligned8]
  have mapped : ∀ i < 32, (memory (base + BitVec.ofNat 64 i)).isSome = true := by
    simpa [base] using admitted.stackMapped
  have allowed : ∀ i < 32, writable (base + BitVec.ofNat 64 i) = true := by
    simpa [base] using admitted.stackWritable
  have separate : ∀ position, 0x10000 ≤ position.toNat → position.toNat < 0x10064 →
      32 ≤ (position - base).toNat := by simpa [base] using admitted.codeSeparate
  have inputSeparate : ∀ i < 8 * values.length,
      32 ≤ (regs 10#5 + BitVec.ofNat 64 i - base).toNat := by
    simpa [base] using admitted.inputSeparate
  have input : WordsAt memory (regs 10#5) values := by simpa using admitted.input
  have count : regs 11 = BitVec.ofNat 64 values.length := by
    simpa using admitted.count
  have fits : values.length < 2 ^ 64 := by
    by_contra overflow
    have within : (base - regs 10#5).toNat < 8 * values.length := by
      have := (base - regs 10#5).isLt
      lia
    have sep := inputSeparate (base - regs 10#5).toNat within
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (regs 10#5),
      BitVec.sub_add_cancel, BitVec.sub_self] at sep
    simp at sep
  have loaded : Loaded framed := by
    intro position lower upper
    exact (saveFrame_frame memory base regs position (separate position lower upper)).trans
      (admitted.code position lower upper)
  have framedInput : WordsAt framed (regs 10#5) values :=
    (WordsAt.congr (regs 10#5) values
      (fun i hi => saveFrame_frame memory base regs _ (inputSeparate i hi))).mpr input
  obtain ⟨entryTrace, entered, entryLength, entryObserved⟩ :=
    prologue memory writable base regs admitted.code sp
    aligned mapped allowed separate
  rw [count] at entered
  obtain ⟨loopTrace, cursor, next, iterated, loopLength, loopObserved, loopFrame⟩ :=
    loop framed writable values (regs 10#5) 0 lowered loaded fits framedInput
  let result := values.foldl (· + ·) (0 : BitVec 64)
  let after := fun r => if r = 10 then result
    else (loopState framed cursor 0 result next).registers.regs r
  have nextSP : next 2#5 = base := by
    simpa [lowered] using loopFrame 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have afterSP : after 2 = base := by simp [after, loopState, nextSP]
  have returnAligned : (regs 1#5).toNat % 4 = 0 := by
    simpa using admitted.returnAligned
  have clear := return_address_clear (regs 1#5) returnAligned
  change regs 1#5 &&& 0xfffffffffffffffe#64 = regs 1#5 at clear
  have returnReady : ((restoreRegs regs after) 1 &&& ~~~(1 : BitVec 64)).toNat % 4 = 0 := by
    simpa [restoreRegs, clear] using returnAligned
  let finish : MemoryState := ⟨⟨regs 1, fun r => if r = 2 then base + 32
    else restoreRegs regs after r⟩, framed⟩
  have returned : (memoryLTS writable).MTr
      ⟨⟨0x10054, restoreRegs regs after⟩, framed⟩
      [⟨⟨0x10054, 0x02010113, 0x10058⟩, none⟩,
       ⟨⟨0x10058, 0x00008067, regs 1⟩, none⟩] finish := by
    simpa [finish, restoreRegs, after, loopState, nextSP, clear] using
      return_to_caller framed writable (restoreRegs regs after) loaded returnReady
  have whole := entered.comp _ (iterated.comp _
    ((leave_loop framed writable cursor result next loaded).comp _
      ((restore_loads memory writable base regs after loaded afterSP aligned).comp _ returned)))
  refine ⟨_, finish, whole, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, entryLength, loopLength]
    lia
  · constructor
    · simp [finish, restoreRegs, after, result]
    · rfl
    · intro r h10 h11
      simp only [BitVec.ofNat_eq_ofNat] at h10 h11
      by_cases h0 : r = 0#5
      · simp [h0]
      · rw [State.read_of_ne_zero _ h0, State.read_of_ne_zero _ h0]
        by_cases h2 : r = 2#5
        · simp [finish, h2, sp]
        by_cases saved : r = 1#5 ∨ r = 8#5 ∨ r = 9#5 ∨ r = 18#5
        · simp [finish, h2, restoreRegs, saved]
        simp only [not_or] at saved
        obtain ⟨h1, h8, h9, h18⟩ := saved
        have same : next r = regs r := by
          simpa [lowered, h2] using loopFrame r h1 h8 h9 h10 h11 h18
        simp [finish, h2, restoreRegs, after, loopState, h1, h8, h9, h10, h18, same]
    · intro position outside
      exact saveFrame_frame memory base regs position outside
  · simp only [List.map_append, entryObserved, loopObserved]
    simp [trace, exitObservations, MemoryRetirement.observe, base, List.append_assoc]

private theorem unique_step (writable : BitVec 64 → Bool) :
    ∀ {s a b t u}, (memoryLTS writable).Tr s a t →
      (memoryLTS writable).Tr s b u → a = b ∧ t = u := by
  intro s a b t u first second
  rw [memoryLTS_tr] at first second
  have equal := Except.ok.inj (first.symm.trans second)
  cases equal
  exact ⟨rfl, rfl⟩

/-- Every actual prefix of an admitted call has the specified architectural observations.
Every proper prefix can retire another instruction successfully, so no fault can occur before
the complete call's `16 + 10 * values.length` retirements. This does not constrain execution
in the caller after the final JALR. -/
theorem execution_prefix {writable : BitVec 64 → Bool} {initial current : MemoryState}
    {values : List (BitVec 64)} (admitted : CallPrecondition writable initial values)
    {observations : List MemoryRetirement}
    (run : (memoryLTS writable).MTr initial observations current)
    (bounded : observations.length ≤ 16 + 10 * values.length) :
    observations.map MemoryRetirement.observe =
      (trace (initial.registers.read 10) (initial.registers.read 2)
        (initial.registers.read 1) values.length).take observations.length ∧
    (observations.length < 16 + 10 * values.length →
      ∃ next, memoryStep writable current = .ok next) := by
  obtain ⟨complete, finish, full, size, _, observed⟩ := execution writable initial values admitted
  have bound : observations.length ≤ complete.length := by lia
  obtain ⟨middle, first, rest⟩ := Cslib.LTS.MTr.split
    (show (memoryLTS writable).MTr initial
      (complete.take observations.length ++ complete.drop observations.length) finish by
        simpa only [List.take_append_drop] using full)
  obtain ⟨equal, rfl⟩ := Cslib.LTS.MTr.eq_of_length_eq_of_unique_step
    (unique_step writable) run first (by simp [List.length_take, Nat.min_eq_left bound])
  constructor
  · rw [equal, List.map_take, observed]
    simp only [List.length_take, Nat.min_eq_left bound]
  · intro proper
    have nonempty : complete.drop observations.length ≠ [] := by
      intro empty
      have := List.drop_eq_nil_iff.mp empty
      lia
    cases tail : complete.drop observations.length with
    | nil => exact False.elim (nonempty tail)
    | cons event events =>
      rw [tail] at rest
      obtain ⟨next, step, _⟩ := Cslib.LTS.MTr.cons_iff.mp rest
      exact ⟨⟨next, event⟩, (memoryLTS_tr writable current event next).mp step⟩

/-- An actual call ending at its first retirement of the final JALR has exactly the proved
retirement count, functional/ABI postcondition and architectural trace. No bound or equal-time
premise is imposed on this execution. The boundary refers to the retiring instruction's PC,
not equality of the current PC with the caller's return address. -/
theorem complete_execution {writable : BitVec 64 → Bool} {initial finish : MemoryState}
    {values : List (BitVec 64)} (admitted : CallPrecondition writable initial values)
    {beforeReturn : List MemoryRetirement} {last : MemoryRetirement}
    (run : (memoryLTS writable).MTr initial (beforeReturn ++ [last]) finish)
    (returned : last.control.pc = 0x10058)
    (earlier : ∀ event ∈ beforeReturn, event.control.pc ≠ 0x10058) :
    (beforeReturn ++ [last]).length = 16 + 10 * values.length ∧
      CallPostcondition initial values finish ∧
      (beforeReturn ++ [last]).map MemoryRetirement.observe =
        trace (initial.registers.read 10) (initial.registers.read 2)
          (initial.registers.read 1) values.length := by
  obtain ⟨complete, target, full, size, post, observed⟩ :=
    execution writable initial values admitted
  obtain ⟨before, boundary, noReturn⟩ := trace_return_boundary
    (initial.registers.read 10) (initial.registers.read 2) (initial.registers.read 1) values.length
  have beforeLength : before.length + 1 = complete.length := by
    have := congrArg List.length boundary
    simp only [length_trace, List.length_append, List.length_cons, List.length_nil] at this
    lia
  have bound : (beforeReturn ++ [last]).length ≤ complete.length := by
    by_contra greater
    have shorter : complete.length ≤ beforeReturn.length := by
      simp only [List.length_append, List.length_cons, List.length_nil] at greater
      lia
    obtain ⟨middle, first, _⟩ := Cslib.LTS.MTr.split
      (show (memoryLTS writable).MTr initial
        ((beforeReturn ++ [last]).take complete.length ++
          (beforeReturn ++ [last]).drop complete.length) finish by
            simpa only [List.take_append_drop] using run)
    have equal := (Cslib.LTS.MTr.eq_of_length_eq_of_unique_step
      (unique_step writable) full first (by
        simp only [List.length_take, List.length_append, List.length_cons, List.length_nil]
        lia)).1
    have member : (⟨⟨0x10058, 0x00008067, initial.registers.read 1⟩, none⟩ :
        MemoryObservation) ∈ complete.map MemoryRetirement.observe := by
      rw [observed, boundary]
      simp
    rw [equal, List.take_append_of_le_length shorter] at member
    obtain ⟨event, member, same⟩ := List.mem_map.mp member
    exact earlier event (List.take_subset _ _ member)
      (congrArg (fun e : MemoryObservation => e.control.pc) same)
  have length_eq : (beforeReturn ++ [last]).length = complete.length := by
    apply Nat.le_antisymm bound
    by_contra shorter
    have takeBefore : (beforeReturn ++ [last]).length ≤ before.length := by lia
    have observation := (execution_prefix admitted run (by lia)).1
    rw [boundary, List.take_append_of_le_length takeBefore] at observation
    have member : last.observe ∈ (beforeReturn ++ [last]).map MemoryRetirement.observe := by
      simp
    rw [observation] at member
    exact noReturn last.observe (List.take_subset _ _ member) returned
  obtain ⟨equal, rfl⟩ := Cslib.LTS.MTr.eq_of_length_eq_of_unique_step
    (unique_step writable) run full length_eq
  exact ⟨length_eq.trans size, post, equal ▸ observed⟩

/-- Architectural trace independence for two actual complete admitted calls with the same
public layout. The retirement counts are equal as a conclusion. Array words, saved registers,
other memory and permissions may differ; both calls must satisfy `CallPrecondition`, which
still allows read-only code/input overlap. Completion is the first final-JALR retirement.

The observer retains retired instruction/control and memory access kind/address, erasing
transferred data and results. `execution_prefix` rules out faults before completion. These are
architectural retirements, not physical cycles or a hardware constant-time guarantee. -/
theorem architectural_trace_independent
    {writable₁ writable₂ : BitVec 64 → Bool} {initial₁ initial₂ finish₁ finish₂ : MemoryState}
    {values₁ values₂ : List (BitVec 64)}
    (admitted₁ : CallPrecondition writable₁ initial₁ values₁)
    (admitted₂ : CallPrecondition writable₂ initial₂ values₂)
    (count : values₁.length = values₂.length)
    (input : initial₁.registers.read 10 = initial₂.registers.read 10)
    (stack : initial₁.registers.read 2 = initial₂.registers.read 2)
    (returnAddress : initial₁.registers.read 1 = initial₂.registers.read 1)
    {before₁ before₂ : List MemoryRetirement} {last₁ last₂ : MemoryRetirement}
    (run₁ : (memoryLTS writable₁).MTr initial₁ (before₁ ++ [last₁]) finish₁)
    (run₂ : (memoryLTS writable₂).MTr initial₂ (before₂ ++ [last₂]) finish₂)
    (returned₁ : last₁.control.pc = 0x10058) (returned₂ : last₂.control.pc = 0x10058)
    (earlier₁ : ∀ event ∈ before₁, event.control.pc ≠ 0x10058)
    (earlier₂ : ∀ event ∈ before₂, event.control.pc ≠ 0x10058) :
    (before₁ ++ [last₁]).length = (before₂ ++ [last₂]).length ∧
      (before₁ ++ [last₁]).map MemoryRetirement.observe =
        (before₂ ++ [last₂]).map MemoryRetirement.observe := by
  obtain ⟨size₁, _, observation₁⟩ := complete_execution admitted₁ run₁ returned₁ earlier₁
  obtain ⟨size₂, _, observation₂⟩ := complete_execution admitted₂ run₂ returned₂ earlier₂
  constructor
  · lia
  · rw [observation₁, observation₂, count, input, stack, returnAddress]

end Cslib.RISCV.RV64I.ArraySum
