/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.RISCV.RV64I.Register
import CslibFrontier.Computability.Machines.RISCV.RV64I.StraightLine
import CslibFrontier.Foundations.Semantics.LTS.PartialStep
import Mathlib.Tactic.IntervalCases

/-!
# An RV64I conditional selector and its architectural trace

A secret bit in `a0` selects the word in `a1` or `a2`. The five linked instructions compute
`right XOR ((left XOR right) AND -bit)` and return through `ra`. The machine fetches and
decodes the actual 20 instruction bytes at address `0x10000`.
The four data instructions use the general encoded straight-line execution theorem;
the final JALR step checks the return target separately.

`execution` proves the selected result and exact retirement trace for arbitrary secret
bits and words and arbitrary other initial registers. `trace_eq` says every five-step
execution from such a state has that same trace. The observer includes instruction words,
PCs, and next PCs; it excludes the selected result and all register values. These are
original theorems about the explicitly defined RV64I slice, not physical timing results.

Instruction memory and the cleared return target are public. `execution` assumes four-byte
target alignment; `trace_eq` derives it from successful execution. The result ends when JALR
retires; it does not fetch the caller's next instruction.
Mechanized equivalence with generated Sail output and clocked RTL refinement are outside this
module's scope. The companion assembly fixture, RTL core, and executable-ELF binding check live
under `tools/systems/rv64-select/`.

## Main definitions

* `bytes`, `memory`, `start`, `trace`: linked 20-byte selector image, memory map, boolean-entry
  state, and public five-step retirement trace.

## Main results

* `execution`: a successful execution from arbitrary operands yields the selected word.
* `trace_eq`: every five-step execution has the displayed public retirement trace.
-/

public section

namespace Cslib.RISCV.RV64I.Select

/-- Exact executable text of `select.S` linked at address `0x10000`. -/
@[expose] def bytes : List (BitVec 8) :=
  [0xb3, 0x02, 0xa0, 0x40, 0x33, 0xc3, 0xc5, 0x00, 0x33, 0x73,
    0x53, 0x00, 0x33, 0x45, 0x66, 0x00, 0x67, 0x80, 0x00, 0x00]

/-- Map the executable text at its linked address; other addresses are unmapped. -/
@[expose] def memory : ByteMemory := fun address =>
  if 0x10000 ≤ address.toNat then bytes[address.toNat - 0x10000]? else none

/-- Entry state with a secret selector bit and words and an arbitrary public return address. -/
@[expose] def start (selectLeft : Bool) (left right returnAddress : BitVec 64)
    (initial : BitVec 5 → BitVec 64) : State :=
  { pc := 0x10000
    regs := fun r =>
      if r = 1 then returnAddress
      else if r = 10 then if selectLeft then 1 else 0
      else if r = 11 then left
      else if r = 12 then right
      else initial r }

/-- The trace records fetched words and public control transfers, including the JALR target. -/
@[expose] def trace (returnAddress : BitVec 64) : List Retirement :=
  [⟨0x10000, 0x40a002b3, 0x10004⟩,
   ⟨0x10004, 0x00c5c333, 0x10008⟩,
   ⟨0x10008, 0x00537333, 0x1000c⟩,
   ⟨0x1000c, 0x00664533, 0x10010⟩,
   ⟨0x10010, 0x00008067, returnAddress &&& ~~~(1 : BitVec 64)⟩]

private theorem fetch_4 : fetch32 memory 0x10010#64 = some 0x00008067#32 := by decide
private theorem decode_4 : decodeRegister 0x00008067#32 = some (.jalr 0 1 0) := rfl

private def bodyWords : List (BitVec 32) :=
  [0x40a002b3, 0x00c5c333, 0x00537333, 0x00664533]

private theorem body_execution (selectLeft : Bool) (left right returnAddress : BitVec 64)
    (initial : BitVec 5 → BitVec 64) :
    ∃ body, (registerLTS memory).MTr (start selectLeft left right returnAddress initial)
      (straightLineTrace 0x10000 bodyWords) body ∧
      body.read 10 = (if selectLeft then left else right) ∧
      body.read 1#5 = returnAddress ∧ body.pc = 0x10010#64 := by
  let instructions : List RegisterInstruction :=
    [.register .sub 5 0 10, .register .xor 6 11 12,
      .register .and 6 6 5, .register .xor 10 12 6]
  have encoded : instructions.mapM RegisterInstruction.encodeData = some bodyWords := rfl
  have loaded (i : Nat) (byte : BitVec 8)
      (atIndex : (instructionBytes bodyWords)[i]? = some byte) :
      memory (0x10000 + BitVec.ofNat 64 i) = some byte := by
    have bound : i < 16 := by
      simpa [bodyWords] using (List.getElem?_eq_some_iff.mp atIndex).1
    interval_cases i <;> simpa [instructionBytes, Program.compileBlocks, bodyWords,
      memory, bytes] using atIndex
  have selectWord : right ^^^ ((left ^^^ right) &&& 0xffffffffffffffff#64) = left := by
    change right ^^^ ((left ^^^ right) &&& BitVec.allOnes 64) = left
    rw [BitVec.and_allOnes, BitVec.xor_comm left right, ← BitVec.xor_assoc]
    simp
  have sourceRun : ∃ body, instructions.foldlM executeRegister
      (start selectLeft left right returnAddress initial) = some body ∧
      body.read 10 = (if selectLeft then left else right) ∧
      body.read 1#5 = returnAddress ∧ body.pc = 0x10010#64 := by
    cases selectLeft <;>
      simp [instructions, List.foldlM_cons, executeRegister, start, selectWord]
  obtain ⟨body, executed, result⟩ := sourceRun
  exact ⟨body, execute_encodedData encoded loaded (by change 0x10000 % 4 = 0; decide)
    executed, result⟩

/-- The five fetched instructions select the secret word and return at the cleared target. -/
theorem execution (selectLeft : Bool) (left right returnAddress : BitVec 64)
    (initial : BitVec 5 → BitVec 64)
    (aligned : (returnAddress &&& ~~~(1 : BitVec 64)).toNat % 4 = 0) :
    ∃ finish, (registerLTS memory).MTr (start selectLeft left right returnAddress initial)
      (trace returnAddress) finish ∧
      finish.read 10 = (if selectLeft then left else right) ∧
      finish.pc = returnAddress &&& ~~~(1 : BitVec 64) := by
  obtain ⟨body, bodySteps, result, returnValue, bodyPc⟩ :=
    body_execution selectLeft left right returnAddress initial
  refine ⟨body.write 0 (body.pc + 4) (returnAddress &&& ~~~1), ?_, ?_, rfl⟩
  · apply bodySteps.stepR
    rw [registerLTS_tr]
    simp only [BitVec.toNat_and] at aligned
    change (returnAddress.toNat &&& 0xfffffffffffffffe) % 4 = 0 at aligned
    simp [registerStep, bodyPc, fetch_4, decode_4, executeRegister, returnValue,
      bind, pure, Option.bind, guard, aligned, Nat.mod_eq_of_lt returnAddress.isLt]
  · simpa [State.read_of_ne_zero] using result

/-- Every successful five-step execution has the same public architectural trace, whatever
the secrets. Its successful JALR retirement already entails return-target alignment. -/
theorem trace_eq (selectLeft : Bool) (left right returnAddress : BitVec 64)
    (initial : BitVec 5 → BitVec 64)
    {observations : List Retirement} {finish : State}
    (steps : (registerLTS memory).MTr (start selectLeft left right returnAddress initial)
      observations finish) (length : observations.length = 5) :
    observations = trace returnAddress := by
  obtain ⟨a, b, c, d, e, rfl⟩ : ∃ a b c d e, [a, b, c, d, e] = observations := by
    simpa [List.length_eq_succ_iff] using length
  obtain ⟨middle, firstFour, last⟩ := steps.split (μs := [a, b, c, d]) (μs' := [e])
  obtain ⟨body, bodySteps, _, returnValue, bodyPc⟩ :=
    body_execution selectLeft left right returnAddress initial
  have same := firstFour.eq_of_length_eq_of_unique_step ?_ bodySteps (by simp [bodyWords])
  · obtain ⟨prefixEq, rfl⟩ := same
    have lastStep := last.single_invert _ _ _ _
    rw [registerLTS_tr] at lastStep
    simp only [registerStep, bodyPc, fetch_4, bind, Option.bind, decode_4,
      executeRegister] at lastStep
    simp only [BitVec.ofNat_eq_ofNat, returnValue, guard] at lastStep
    split_ifs at lastStep
    simp_all [trace, straightLineTrace, bodyWords]
  · intro state firstEvent secondEvent firstState secondState firstStep secondStep
    rw [registerLTS_tr] at firstStep secondStep
    have equal := Option.some.inj (firstStep.symm.trans secondStep)
    cases equal
    exact ⟨rfl, rfl⟩

end Cslib.RISCV.RV64I.Select
