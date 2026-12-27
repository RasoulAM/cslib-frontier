/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# A register-instruction slice of RV64I

This slice fetches little-endian instruction bytes and executes ADDI, ADD, SUB, XOR, AND,
BEQ, JAL, and JALR on 64-bit registers and addresses. `registerLTS` labels each successful
architectural step with its instruction word, old PC, and next PC. `Select.lean` proves
conditional selection for arbitrary input words and independence of the retirement trace.

Instruction memory is immutable. Compressed instructions are absent, so instruction
addresses and JALR targets must be four-byte aligned. Register zero reads as zero and
ignores writes. Unsupported instructions, missing bytes, and misalignment stop execution
with `none`. There are no data-memory operations, privilege, interrupts, or detailed traps.
An architectural step carries no claim about clock cycles or physical latency.

## Main definitions

* `State`, `State.read`, `State.write`, `ByteMemory`, `fetch32`: committed registers (with `x0`
  read/write normal forms `State.read_zero` and `State.write_pc`), PC, and byte-addressed fetch.
* `RegisterInstruction`, `decodeRegister`, `executeRegister`: the supported instruction slice.
* `registerStep`, `registerLTS`: executable steps and their labelled transition system (with
  `.Tr` unfolding `registerLTS_tr`).

## Main results

* `State.read_mk_of_ne_zero`, `State.read_of_ne_zero`: nonzero-register read normal forms.
* `State.write_zero`, `State.write_of_ne_zero`, `State.read_write_self`, `State.read_write_ne`,
  `State.regs_write_self`, `State.regs_write_ne`: state and register-read algebra for
  `State.write` (with `@[ext]` extensionality `State.ext`).

## References

The field encodings and register expressions follow the pinned Sail RISC-V source
[SailRISCV2026]. At revision `06ee55efcf91e21cd74b0ee48f22d85bb35f037b`,
`model/extensions/I/base_insts.sail` lines 143-168 give ADDI; lines 225-252 give the
register-register instructions; lines 70-81 give JAL, lines 101-128 give conditional
branches, and lines 89-94 give JALR's fields. `model/extensions/I/jalr_seq.sail` lines 11-27
read the old source, clear target bit zero, and write the link only after a successful jump.
`model/extensions/I/base_insts.sail` lines 49-67 impose four-byte alignment when compressed
instructions are absent. The source's extension hooks, privilege, and trap state are outside this
slice. The cited Sail source is an external specification reference, not an imported Lean
dependency; mechanized equivalence with generated Sail output and refinement to clocked RTL are
outside this module's scope.
-/

public section

namespace Cslib.RISCV.RV64I

/-- Byte-addressed memory, with an explicit absence for each unmapped byte.
The register slice uses this map as immutable instruction memory. -/
abbrev ByteMemory := BitVec 64 → Option (BitVec 8)

/-- Architecturally committed PC and the backing integer register file. -/
@[ext] structure State where
  /-- The byte address of the next instruction. -/
  pc : BitVec 64
  /-- Register contents; `read` and `write` enforce the distinguished zero register. -/
  regs : BitVec 5 → BitVec 64

/-- Read an integer register, returning zero for register `x0`. -/
@[expose] def State.read (state : State) (register : BitVec 5) : BitVec 64 :=
  if register = 0 then 0 else state.regs register

/-- Commit a PC and destination value, ignoring writes to integer register `x0`. -/
@[expose] def State.write (state : State) (dst : BitVec 5) (value pc : BitVec 64) : State :=
  { pc
    regs := fun register =>
      if register = dst && register != 0 then value else state.regs register }

/-- Register `x0` always reads as zero, regardless of backing storage. -/
@[simp] theorem State.read_zero (state : State) :
    state.read 0#5 = 0#64 :=
  rfl

/-- Reading a nonzero register from an explicit `State` record returns its backing entry. -/
@[simp] theorem State.read_mk_of_ne_zero (pc : BitVec 64)
    (regs : BitVec 5 → BitVec 64) {register : BitVec 5} (nonzero : register ≠ 0#5) :
    (⟨pc, regs⟩ : State).read register = regs register := by
  simp [State.read, nonzero]

/-- Any nonzero register reads from the backing register file. -/
theorem State.read_of_ne_zero (state : State) {register : BitVec 5}
    (nonzero : register ≠ 0#5) :
    state.read register = state.regs register := by
  simp [State.read, nonzero]

/-- `State.write` always commits the supplied next PC, even when writing to `x0`. -/
@[simp] theorem State.write_pc (state : State) (dst : BitVec 5)
    (value pc : BitVec 64) :
    (state.write dst value pc).pc = pc :=
  rfl

/-- Writing to `x0` discards the destination value and updates only `pc`. -/
@[simp] theorem State.write_zero (state : State) (value pc : BitVec 64) :
    state.write 0#5 value pc = { state with pc := pc } := by
  cases state
  simp [State.write]

/-- Writing to a nonzero destination updates `pc` and overrides that entry in `regs`. -/
theorem State.write_of_ne_zero (state : State) {dst : BitVec 5} (nonzero : dst ≠ 0#5)
    (value pc : BitVec 64) :
    state.write dst value pc =
      ⟨pc, fun register => if register = dst then value else state.regs register⟩ := by
  ext register
  · rfl
  · by_cases same : register = dst <;> simp [State.write, same, nonzero]

/-- Reading back a nonzero destination after `State.write` returns the written value. -/
@[simp] theorem State.read_write_self (state : State) {dst : BitVec 5}
    (nonzero : dst ≠ 0#5) (value pc : BitVec 64) :
    (state.write dst value pc).read dst = value := by
  simp [State.read, State.write, nonzero]

/-- `State.write` preserves reads of every register distinct from the destination. -/
@[simp] theorem State.read_write_ne (state : State) (dst : BitVec 5)
    (value pc : BitVec 64) {register : BitVec 5} (ne : register ≠ dst) :
    (state.write dst value pc).read register = state.read register := by
  by_cases zero : register = 0#5 <;> simp [State.read, State.write, zero, ne]

/-- `State.write` stores the written value in the backing array at a nonzero destination. -/
@[simp] theorem State.regs_write_self (state : State) {dst : BitVec 5}
    (nonzero : dst ≠ 0#5) (value pc : BitVec 64) :
    (state.write dst value pc).regs dst = value := by
  simp [State.write, nonzero]

/-- `State.write` leaves the backing array unchanged at every register distinct from `dst`. -/
@[simp] theorem State.regs_write_ne (state : State) (dst : BitVec 5)
    (value pc : BitVec 64) {register : BitVec 5} (ne : register ≠ dst) :
    (state.write dst value pc).regs register = state.regs register := by
  simp [State.write, ne]

attribute [scoped grind =]
  State.read_zero State.read_mk_of_ne_zero State.read_of_ne_zero
  State.write_pc State.write_zero State.read_write_self State.read_write_ne
  State.regs_write_self State.regs_write_ne

/-- Fetch four mapped bytes in little-endian order at a four-byte-aligned address. -/
@[expose] def fetch32 (memory : ByteMemory) (pc : BitVec 64) : Option (BitVec 32) := do
  guard (pc.toNat % 4 = 0)
  let byte0 ← memory pc
  let byte1 ← memory (pc + 1)
  let byte2 ← memory (pc + 2)
  let byte3 ← memory (pc + 3)
  return byte3 ++ byte2 ++ byte1 ++ byte0

/-- The register-register operations in this instruction slice. -/
inductive RegisterOp where
  /-- Addition modulo `2^64`. -/
  | add
  /-- Subtraction modulo `2^64`. -/
  | sub
  /-- Bitwise exclusive OR. -/
  | xor
  /-- Bitwise AND. -/
  | and
  deriving DecidableEq, Repr

/-- Supported instructions, with register indices and I-type immediates at their encoded field
widths and PC-relative JAL/BEQ signed byte offsets including bit zero (21 and 13 bits). -/
inductive RegisterInstruction where
  /-- Register-register arithmetic or logic. -/
  | register (op : RegisterOp) (dst src1 src2 : BitVec 5)
  /-- Add a sign-extended 12-bit immediate. -/
  | addi (dst src : BitVec 5) (immediate : BitVec 12)
  /-- Jump to a register plus a sign-extended offset and write the return address. -/
  | jalr (dst src : BitVec 5) (immediate : BitVec 12)
  /-- Jump by a sign-extended PC-relative offset and write the return address. -/
  | jal (dst : BitVec 5) (immediate : BitVec 21)
  /-- Branch by a sign-extended PC-relative offset if the registers agree. -/
  | beq (src1 src2 : BitVec 5) (immediate : BitVec 13)
  deriving DecidableEq, Repr

/-- Decode the supported register and control instructions, rejecting other words and
reserved fields. Branch and JAL offsets include the encoded low zero bit. -/
@[expose] def decodeRegister (word : BitVec 32) : Option RegisterInstruction :=
  let opcode := word.extractLsb' 0 7
  let dst := word.extractLsb' 7 5
  let funct3 := word.extractLsb' 12 3
  let src1 := word.extractLsb' 15 5
  let src2 := word.extractLsb' 20 5
  let funct7 := word.extractLsb' 25 7
  let immediate := word.extractLsb' 20 12
  if opcode = 0x33 then
    if funct7 = 0 && funct3 = 0 then some (.register .add dst src1 src2)
    else if funct7 = 0x20 && funct3 = 0 then some (.register .sub dst src1 src2)
    else if funct7 = 0 && funct3 = 4 then some (.register .xor dst src1 src2)
    else if funct7 = 0 && funct3 = 7 then some (.register .and dst src1 src2)
    else none
  else if opcode = 0x13 && funct3 = 0 then some (.addi dst src1 immediate)
  else if opcode = 0x67 && funct3 = 0 then some (.jalr dst src1 immediate)
  else if opcode = 0x6f then
    some (.jal dst (word.extractLsb' 31 1 ++ word.extractLsb' 12 8 ++
      word.extractLsb' 20 1 ++ word.extractLsb' 21 10 ++ 0#1))
  else if opcode = 0x63 && funct3 = 0 then
    some (.beq src1 src2 (word.extractLsb' 31 1 ++ word.extractLsb' 7 1 ++
      word.extractLsb' 25 6 ++ word.extractLsb' 8 4 ++ 0#1))
  else none

/-- Execute a supported instruction. JALR reads its source before writing its destination,
clears target bit zero, and then requires four-byte target alignment. -/
@[expose] def executeRegister (state : State) : RegisterInstruction → Option State
  | .register op dst src1 src2 =>
    let left := state.read src1
    let right := state.read src2
    let value := match op with
      | .add => left + right
      | .sub => left - right
      | .xor => left ^^^ right
      | .and => left &&& right
    some (state.write dst value (state.pc + 4))
  | .addi dst src immediate =>
    some (state.write dst (state.read src + immediate.signExtend 64) (state.pc + 4))
  | .jalr dst src immediate => do
    let target := (state.read src + immediate.signExtend 64) &&& ~~~(1 : BitVec 64)
    guard (target.toNat % 4 = 0)
    return state.write dst (state.pc + 4) target
  | .jal dst immediate => do
    let target := state.pc + immediate.signExtend 64
    guard (target.toNat % 4 = 0)
    return state.write dst (state.pc + 4) target
  | .beq src1 src2 immediate => do
    if state.read src1 = state.read src2 then
      let target := state.pc + immediate.signExtend 64
      guard (target.toNat % 4 = 0)
      return { state with pc := target }
    else return { state with pc := state.pc + 4 }

/-- Architectural control information observed when one instruction retires. -/
structure Retirement where
  /-- Address at which the instruction was fetched. -/
  pc : BitVec 64
  /-- The actual fetched instruction word. -/
  instruction : BitVec 32
  /-- PC after the instruction's register effects. -/
  nextPc : BitVec 64
  deriving DecidableEq, Repr

/-- The next committed state and its retirement observation. -/
structure Retired where
  /-- Architectural state after the instruction. -/
  state : State
  /-- Control information exposed by this step. -/
  observation : Retirement

/-- Fetch at the current PC, decode the fetched word, and execute its register effect. -/
@[expose] def registerStep (memory : ByteMemory) (state : State) : Option Retired := do
  let word ← fetch32 memory state.pc
  let instruction ← decodeRegister word
  let next ← executeRegister state instruction
  return ⟨next, ⟨state.pc, word, next.pc⟩⟩

/-- Successful register-slice execution, labelled by actual retirement observations. -/
def registerLTS (memory : ByteMemory) : LTS State Retirement :=
  ⟨fun start observation finish => registerStep memory start = some ⟨finish, observation⟩⟩

/-- A transition in `registerLTS` is a successful `registerStep` with matching state and label. -/
@[simp, scoped grind =] theorem registerLTS_tr (memory : ByteMemory) (start : State)
    (observation : Retirement) (finish : State) :
    (registerLTS memory).Tr start observation finish ↔
      registerStep memory start = some ⟨finish, observation⟩ :=
  Iff.rfl

end Cslib.RISCV.RV64I
