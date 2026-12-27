/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.RISCV.RV64I.Encoding

/-!
# Fetched execution of encoded RV64I data instructions

A list of register-register and ADDI instructions uses the existing `executeRegister`
semantics through `List.foldlM`. `execute_encodedData` transfers that execution to the
machine fetching the encoded bytes, with exactly one retirement per instruction.

Byte placement and PC increments use modular 64-bit addresses. An image may wrap around
the address space, provided its byte equalities are consistent. The final PC may be zero.
Instruction memory is immutable; the theorem makes no assumption about other mapped bytes.
This is an execution theorem for the local ISA slice; typed source compilation and mechanized
correspondence with generated Sail output are outside this module's scope.

## Main definitions

* `straightLineTrace`: expected retirement trace for a contiguous straight-line word block.

## Main results

* `length_straightLineTrace`: a straight-line trace has one retirement per instruction word.
* `execute_encodedData`: source instruction execution implies fetched byte execution with
  the stated retirement trace.
-/

public section

namespace Cslib.RISCV.RV64I

/-- The fetched word and modular PC increment for each instruction of a straight-line block. -/
@[expose] def straightLineTrace (base : BitVec 64) (words : List (BitVec 32)) : List Retirement :=
  words.mapIdx fun i word =>
    ⟨base + BitVec.ofNat 64 (4 * i), word, base + BitVec.ofNat 64 (4 * (i + 1))⟩

/-- A straight-line retirement trace has one entry per encoded instruction word. -/
@[simp, scoped grind =] theorem length_straightLineTrace (base : BitVec 64)
    (words : List (BitVec 32)) :
    (straightLineTrace base words).length = words.length := by
  simp [straightLineTrace]

private theorem straightLineTrace_cons (base : BitVec 64) (word : BitVec 32)
    (words : List (BitVec 32)) :
    straightLineTrace base (word :: words) =
      ⟨base, word, base + 4⟩ :: straightLineTrace (base + 4) words := by
  simp only [straightLineTrace, List.mapIdx_cons]
  congr 1
  · simp
  · congr 1
    funext i word
    simp only [Nat.mul_add, BitVec.ofNat_add, Nat.reduceMul, BitVec.ofNat_eq_ofNat]
    congr 1 <;> ac_rfl

private theorem executeData_pc {instruction : RegisterInstruction} {word : BitVec 32}
    (encoded : instruction.encodeData = some word) {start finish : State}
    (executed : executeRegister start instruction = some finish) :
    finish.pc = start.pc + 4 := by
  cases instruction with
  | register | addi =>
    simp only [executeRegister, Option.some.injEq] at executed
    subst finish
    rfl
  | jalr | jal | beq => cases encoded

/-- Executing an encodable data-instruction list agrees with fetching its loaded bytes.
The source uses `executeRegister`, including modular arithmetic and the zero-register rules.
The trace has one retirement per encoded word. All addresses, including the final PC, wrap
modulo `2^64`; no nonwrapping or final-target-mapping assumption is needed. -/
theorem execute_encodedData {instructions : List RegisterInstruction} {words : List (BitVec 32)}
    (encoded : instructions.mapM RegisterInstruction.encodeData = some words)
    {memory : ByteMemory} {start finish : State}
    (loaded : ∀ i byte, (instructionBytes words)[i]? = some byte →
      memory (start.pc + BitVec.ofNat 64 i) = some byte)
    (aligned : start.pc.toNat % 4 = 0)
    (executed : instructions.foldlM executeRegister start = some finish) :
    (registerLTS memory).MTr start (straightLineTrace start.pc words) finish := by
  have fetched (i : Nat) (word : BitVec 32) (atIndex : words[i]? = some word) :
      fetch32 memory (start.pc + BitVec.ofNat 64 (4 * i)) = some word :=
    fetch_instructionBytes loaded aligned atIndex
  clear loaded aligned
  induction instructions generalizing words start with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at encoded
    subst words
    simp only [List.foldlM_nil, pure, Option.some.injEq] at executed
    subst finish
    exact .refl
  | cons instruction instructions ih =>
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at encoded
    obtain ⟨word, encoded, words, encodedTail, rfl⟩ := encoded
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at executed
    obtain ⟨next, step, tail⟩ := executed
    have nextPc := executeData_pc encoded step
    rw [straightLineTrace_cons, ← nextPc]
    refine LTS.MTr.stepL ?_ (ih encodedTail tail ?_)
    · rw [registerLTS_tr]
      have first : fetch32 memory start.pc = some word := by
        simpa using fetched 0 word (by simp)
      simp [registerStep, first, decode_encodeData encoded, step, nextPc]
    · intro i word atIndex
      have later := fetched (i + 1) word (by simpa using atIndex)
      rw [nextPc]
      convert later using 2
      simp only [Nat.mul_add, BitVec.ofNat_add, Nat.reduceMul, BitVec.ofNat_eq_ofNat]
      ac_rfl

end Cslib.RISCV.RV64I
