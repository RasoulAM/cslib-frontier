/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (RV64I byte-memory boundary checks)

import CslibFrontier.Computability.Machines.RISCV.RV64I.Memory

/-! # Imported checks for unified instruction and data memory -/

set_option linter.privateModule false

open Cslib Cslib.RISCV.RV64I

-- Real instruction words, including the negative PC-relative back jump and split S offset.
example : decodeRegister 0x00b50533 = some (.register .add 10 10 11) := rfl
example : decodeRegister 0x030000ef = some (.jal 1 48) := rfl
example : decodeRegister 0xfe5ff06f = some (.jal 0 0x1fffe4) := rfl
example : decodeRegister 0x02048063 = some (.beq 9 0 32) := rfl
example : decodeMemory 0xffb53423 = some (.sd 27 10 0xfe8) := rfl
example : decodeMemory 0x00053603 = some (.ld 12 10 0) := rfl
example : decodeMemory 0x00050603 = none := rfl -- LB is outside this slice.

-- ADD wraps, and JAL links to the instruction after the jump.
example : (executeRegister ⟨0x10000, fun r => if r = 1 then -1 else 1⟩
    (.register .add 3 1 2)).map (fun s => s.read 3) = some 0 := by decide
example : (executeRegister ⟨0x10000, fun _ => 7⟩ (.jal 1 48)).map
    (fun s => (s.pc, s.read 1)) = some (0x10030, 0x10004) := by decide

-- An untaken branch ignores target alignment; a taken branch and JAL check it.
example : (executeRegister ⟨0x10000, fun _ => 1⟩ (.beq 1 0 2)).map State.pc =
    some 0x10004 := by decide
example : (executeRegister ⟨0x10000, fun _ => 1⟩ (.beq 1 1 2)).isNone = true := by decide
example : (executeRegister ⟨0x10000, fun _ => 1⟩ (.jal 1 2)).isNone = true := by decide

private def bytes : List (BitVec 8) :=
  [0x23, 0x30, 0xb5, 0x00, 0x03, 0x36, 0x05, 0x00] -- sd a1, 0(a0); ld a2, 0(a0)

private def memory : ByteMemory := fun address =>
  if 0x10000 ≤ address.toNat ∧ address.toNat < 0x10008 then
    bytes[address.toNat - 0x10000]?
  else if 0x20000 ≤ address.toNat ∧ address.toNat < 0x20008 then some 0 else none

private def writable (address : BitVec 64) : Bool :=
  0x20000 ≤ address.toNat && address.toNat < 0x20008

private def start (value : BitVec 64) : MemoryState :=
  ⟨⟨0x10000, fun r => if r = 10 then 0x20000 else if r = 11 then value else 7⟩, memory⟩

private theorem fetch_store : fetch32 memory 0x10000#64 = some 0x00b53023#32 := by decide
private theorem decode_store : decodeMemory 0x00b53023#32 = some (.sd 11 10 0) := rfl
private theorem decode_load : decodeMemory 0x00053603#32 = some (.ld 12 10 0) := rfl

-- The two fetched instructions store and reload an arbitrary word; this is not a test
-- of read64/write64 in isolation. The following fetch uses the updated shared byte map.
example (value : BitVec 64) :
    ∃ finish, (memoryLTS writable).MTr (start value)
      [⟨⟨0x10000, 0x00b53023, 0x10004⟩, some (.store64 0x20000 value)⟩,
       ⟨⟨0x10004, 0x00053603, 0x10008⟩, some (.load64 0x20000 value)⟩] finish ∧
      finish.registers.read 12 = value ∧ finish.registers.pc = 0x10008 := by
  have nextFetch : fetch32 (write64 memory 0x20000#64 value) 0x10004#64 =
      some 0x00053603#32 := by
    simp [fetch32, write64, memory, bytes, guard, bind, pure]
  have allowed : (List.range 8).all (fun i =>
      (memory (0x20000#64 + BitVec.ofNat 64 i)).isSome &&
        writable (0x20000#64 + BitVec.ofNat 64 i)) = true := by decide
  let stored : MemoryState :=
    ⟨{ (start value).registers with pc := 0x10004 }, write64 memory 0x20000 value⟩
  have storeStep : memoryStep writable (start value) =
      .ok ⟨stored, ⟨⟨0x10000, 0x00b53023, 0x10004⟩, some (.store64 0x20000 value)⟩⟩ := by
    simp only [memoryStep, start, BitVec.ofNat_eq_ofNat, fetch_store, decode_store]
    simp [executeMemory, allowed, stored, start, bind, pure, Except.bind, Except.pure]
  let loaded : MemoryState :=
    { stored with registers := stored.registers.write 12 value 0x10008 }
  have loadStep : memoryStep writable stored =
      .ok ⟨loaded, ⟨⟨0x10004, 0x00053603, 0x10008⟩, some (.load64 0x20000 value)⟩⟩ := by
    simp [memoryStep, stored, start, nextFetch, decode_load, executeMemory,
      loaded, bind, pure, Except.bind, Except.pure]
  exact ⟨loaded, .stepL ((memoryLTS_tr _ _ _ _).mpr storeStep)
    (.stepL ((memoryLTS_tr _ _ _ _).mpr loadStep) .refl), by
    simp [loaded, stored]⟩

-- Little-endian bytes, including the top byte.
example : write64 (fun _ => none) 0x20000 0x0123456789abcdef 0x20007 = some 0x01 := by decide

-- LD succeeds at the last aligned word; exactly its eight bytes are mapped.
example : (executeMemory (fun _ => false)
    ⟨⟨0, fun _ => 0xfffffffffffffff8⟩, fun a =>
      if 0xfffffffffffffff8 ≤ a.toNat then
        some (BitVec.ofNat 8 (a.toNat - 0xfffffffffffffff8)) else none⟩
    (.ld 1 2 0)).map (fun effect => effect.state.registers.read 1) =
      .ok 0x0706050403020100 := rfl

-- LD to x0 still reads memory and faults if the last byte is missing.
example : executeMemory writable
    ⟨⟨0, fun _ => 0x20000⟩, fun a => if a = 0x20007 then none else some 0⟩
    (.ld 0 1 0) = .error .loadAccess := rfl
example : executeMemory writable ⟨⟨0, fun _ => 0x20001⟩, memory⟩
    (.ld 1 1 0) = .error .loadMisaligned := rfl

-- The final byte's permission is checked before any successful store result is returned.
example : executeMemory (fun a => writable a && a != 0x20007) (start 9)
    (.sd 11 10 0) = .error .storeAccess := rfl
example : executeMemory (fun _ => true)
    { start 9 with memory := fun a => if a = 0x20007 then none else memory a }
    (.sd 11 10 0) = .error .storeAccess := rfl
