/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.RISCV.RV64I.StraightLine
import Mathlib.Tactic.IntervalCases

/-!
# Boundary witnesses for encoded data-instruction execution

An ADDI at the last aligned address ends exactly at zero; a second instruction executes
from the wrapped image. The examples also check signed immediates, arithmetic overflow,
and the boundary between data and control instructions.
-/

set_option linter.privateModule false

open Cslib.RISCV.RV64I

private def wrapStart : State := ⟨0xfffffffffffffffc, fun _ => 0⟩

private def wrapWords : List (BitVec 32) := [0xfff00093, 0x00108113]

private def wrapMemory : ByteMemory := fun address =>
  (instructionBytes wrapWords)[(address - 0xfffffffffffffffc).toNat]?

private theorem wrapLoaded (i : Nat) (byte : BitVec 8)
    (atIndex : (instructionBytes wrapWords)[i]? = some byte) :
    wrapMemory (wrapStart.pc + BitVec.ofNat 64 i) = some byte := by
  have bound : i < 8 := by
    simpa [wrapWords] using (List.getElem?_eq_some_iff.mp atIndex).1
  interval_cases i <;>
    simpa [wrapMemory, wrapStart, wrapWords, instructionBytes, Cslib.Program.compileBlocks]
      using atIndex

-- The first instruction ends exactly at the address-space boundary, and retires at PC zero.
example : (registerLTS wrapMemory).MTr wrapStart
    [⟨0xfffffffffffffffc, 0xfff00093, 0⟩]
    (wrapStart.write 1 0xffffffffffffffff 0) := by
  suffices (registerLTS wrapMemory).MTr wrapStart
      (straightLineTrace wrapStart.pc [0xfff00093])
      (wrapStart.write 1 0xffffffffffffffff 0) by
    simpa [straightLineTrace, wrapStart] using this
  apply execute_encodedData (instructions := [.addi 1 0 0xfff]) (by rfl)
  · intro i byte atIndex
    apply wrapLoaded
    have bound : i < 4 := by
      simpa using (List.getElem?_eq_some_iff.mp atIndex).1
    interval_cases i <;> simpa [wrapWords, instructionBytes, Cslib.Program.compileBlocks]
      using atIndex
  · decide
  · simp [List.foldlM_cons, executeRegister, wrapStart]

-- The block crosses the boundary: -1 is sign-extended, then adding one wraps the value to zero.
example : (registerLTS wrapMemory).MTr wrapStart (straightLineTrace wrapStart.pc wrapWords)
    ((wrapStart.write 1 0xffffffffffffffff 0).write 2 0 4) := by
  apply execute_encodedData (instructions := [.addi 1 0 0xfff, .addi 2 1 1]) (by rfl)
    wrapLoaded (by decide)
  simp [List.foldlM_cons, executeRegister, wrapStart]

example : RegisterInstruction.encodeData (.jalr 0 1 0) = none ∧
    RegisterInstruction.encodeData (.jal 1 4) = none ∧
    RegisterInstruction.encodeData (.beq 1 2 4) = none := by decide
