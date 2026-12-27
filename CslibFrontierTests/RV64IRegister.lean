/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (RV64I register-slice boundary checks)

import CslibFrontier.Computability.Machines.RISCV.RV64I.Select

/-! # Imported boundary checks for fetched RV64I execution -/

set_option linter.privateModule false

open Cslib.RISCV.RV64I

-- Missing even the last instruction byte prevents retirement.
example : (registerStep
    (fun address => if address = 0x10003 then none else Select.memory address)
    (Select.start true 41 93 0x20000 (fun _ => 7))).isNone = true := by decide

-- Compressed alignment is not silently admitted.
example : fetch32 Select.memory 0x10002 = none := by decide

-- Reserved funct7 values and unsupported instructions do not decode.
example : decodeRegister 0x42a002b3 = none := by decide
example : decodeRegister 0 = none := by decide

-- JALR first clears bit zero; bit one still causes an alignment failure.
example : (executeRegister ⟨0x10010, fun _ => 0x20001⟩ (.jalr 0 1 0)).map
    State.pc = some 0x20000 := by decide
example : (executeRegister ⟨0x10010, fun _ => 0x20002⟩ (.jalr 0 1 0)).isNone =
    true := by decide

-- Both the zero-register read and the ignored write tolerate nonzero backing storage.
example : (executeRegister ⟨0x10000, fun _ => 9⟩ (.addi 0 0 7)).map
    (fun state => (state.read 0, state.regs 0)) = some (0, 9) := by decide

-- The immediate is signed, and arithmetic is modulo the register width.
example : (executeRegister ⟨0x10000, fun _ => 0⟩ (.addi 10 0 0xfff)).map
    (fun state => state.read 10) = some 0xffffffffffffffff := by decide

-- An aliased JALR source is read before its destination is overwritten.
example : (executeRegister ⟨0x10000, fun _ => 0x20001⟩ (.jalr 1 1 0)).map
    (fun state => (state.pc, state.read 1)) = some (0x20000, 0x10004) := by decide

-- The public theorem supplies successful executions even with junk in other registers.
example : ∃ finish, (registerLTS Select.memory).MTr
    (Select.start true 41 93 0x20001 (fun _ => 7)) (Select.trace 0x20001) finish ∧
    finish.read 10 = 41 ∧ finish.pc = 0x20000 :=
  Select.execution true 41 93 0x20001 (fun _ => 7) (by decide)

-- Two arbitrary secret states give identical observations at the same public return address.
example (bit₁ bit₂ : Bool) (left₁ right₁ left₂ right₂ ra : BitVec 64)
    (initial₁ initial₂ : BitVec 5 → BitVec 64)
    {observations₁ observations₂ : List Retirement} {finish₁ finish₂ : State}
    (first : (registerLTS Select.memory).MTr (Select.start bit₁ left₁ right₁ ra initial₁)
      observations₁ finish₁)
    (second : (registerLTS Select.memory).MTr (Select.start bit₂ left₂ right₂ ra initial₂)
      observations₂ finish₂)
    (length₁ : observations₁.length = 5) (length₂ : observations₂.length = 5) :
    observations₁ = observations₂ := by
  rw [Select.trace_eq bit₁ left₁ right₁ ra initial₁ first length₁,
    Select.trace_eq bit₂ left₂ right₂ ra initial₂ second length₂]

private def runSelect : ℕ → State → Option (List Retirement × State)
  | 0, state => some ([], state)
  | n + 1, state => do
    let retired ← registerStep Select.memory state
    let (rest, finish) ← runSelect n retired.state
    return (retired.observation :: rest, finish)

-- Non-boolean truthy C input (a0 = 2) retires the exact public trace `Select.trace 0x20000`,
-- yet `sub t0, zero, a0` produces mask `-2 = 0xfffffffffffffffe` and corrupts the output to
-- `0xfe` (neither `left = 0xff` nor `right = 0x00`), motivating `Select.start`'s boolean guard.
example : (runSelect 5 ⟨0x10000, fun r =>
      if r = 1 then 0x20000 else if r = 10 then 2
      else if r = 11 then 0xff else if r = 12 then 0x00 else 0⟩).map
      (fun (events, finish) => (events, finish.pc, finish.read 10)) =
      some (Select.trace 0x20000, 0x20000, 0xfe) ∧
    (0xfe : BitVec 64) ≠ 0xff ∧ (0xfe : BitVec 64) ≠ 0x00 :=
  ⟨rfl, by decide, by decide⟩
