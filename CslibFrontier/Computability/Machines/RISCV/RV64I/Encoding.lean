/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.RISCV.RV64I.Register
public import CslibFrontier.Computability.Program.Blocks

/-!
# Encoding RV64I data instructions

`RegisterInstruction.encodeData` encodes the register-register and ADDI instructions of the
local RV64I slice. It rejects control instructions. `instructionBytes` lays out words in
little-endian order, four bytes per instruction.

`decode_encodeData` proves roundtrip through the existing decoder. This is an original
property of the local instruction semantics, not a correspondence with generated Sail.

## Main definitions

* `RegisterInstruction.encodeData`: encode register-register arithmetic/logic and ADDI words.
* `instructionBytes`: lay out 32-bit instruction words as consecutive little-endian bytes.

## Main results

* `decode_encodeData`: decoding an encoded data instruction recovers the original instruction.
* `length_instructionBytes`: `instructionBytes` produces `4 * words.length` bytes.
* `fetch_instructionBytes`: fetching at four-byte stride recovers each encoded word.
-/

public section

namespace Cslib.RISCV.RV64I

/-- Encode register-register arithmetic/logic and ADDI, rejecting control instructions. -/
@[expose] def RegisterInstruction.encodeData : RegisterInstruction → Option (BitVec 32)
  | .register op dst src1 src2 =>
    let funct7 : BitVec 7 := if op = .sub then 0x20 else 0
    let funct3 : BitVec 3 := match op with
      | .add | .sub => 0
      | .xor => 4
      | .and => 7
    some (funct7 ++ src2 ++ src1 ++ funct3 ++ dst ++ 0x33#7)
  | .addi dst src immediate => some (immediate ++ src ++ 0#3 ++ dst ++ 0x13#7)
  | .jalr .. | .jal .. | .beq .. => none

/-- Every successfully encoded data instruction decodes to the original instruction. -/
theorem decode_encodeData {instruction : RegisterInstruction} {word : BitVec 32}
    (encoded : instruction.encodeData = some word) : decodeRegister word = some instruction := by
  cases instruction with
  | register op dst src1 src2 =>
    cases op <;> simp only [RegisterInstruction.encodeData, reduceCtorEq, ↓reduceIte,
      Option.some.injEq] at encoded <;> subst word <;>
      simp [decodeRegister,
        BitVec.extractLsb'_append_eq_ite (v := 25) (w := 7),
        BitVec.extractLsb'_append_eq_ite (v := 20) (w := 5),
        BitVec.extractLsb'_append_eq_ite (v := 17) (w := 3),
        BitVec.extractLsb'_append_eq_ite (v := 12) (w := 5),
        BitVec.extractLsb'_append_eq_ite (v := 7) (w := 5)]
  | addi dst src immediate =>
    simp only [RegisterInstruction.encodeData, Option.some.injEq] at encoded
    subst word
    simp [decodeRegister,
      BitVec.extractLsb'_append_eq_ite (v := 25) (w := 7),
      BitVec.extractLsb'_append_eq_ite (v := 20) (w := 5),
      BitVec.extractLsb'_append_eq_ite (v := 17) (w := 3),
      BitVec.extractLsb'_append_eq_ite (v := 12) (w := 5)]
  | jalr | jal | beq => cases encoded

/-- Four little-endian bytes per instruction word, in program order. -/
@[expose] def instructionBytes (words : List (BitVec 32)) : List (BitVec 8) :=
  Program.compileBlocks (fun _ word =>
    [word.extractLsb' 0 8, word.extractLsb' 8 8,
      word.extractLsb' 16 8, word.extractLsb' 24 8]) 0 words

/-- Each 32-bit instruction word expands to four little-endian bytes. -/
@[simp, scoped grind =] theorem length_instructionBytes (words : List (BitVec 32)) :
    (instructionBytes words).length = 4 * words.length :=
  Program.length_compileBlocks (k := 4) (fun _ _ _ => rfl) 0

/-- Fetch an instruction from its loaded little-endian bytes. Addresses are modular, so
the image may cross the end of the address space when the stated byte equalities hold. -/
theorem fetch_instructionBytes {memory : ByteMemory} {base : BitVec 64}
    {words : List (BitVec 32)} {index : ℕ} {word : BitVec 32}
    (loaded : ∀ i byte, (instructionBytes words)[i]? = some byte →
      memory (base + BitVec.ofNat 64 i) = some byte)
    (aligned : base.toNat % 4 = 0) (atIndex : words[index]? = some word) :
    fetch32 memory (base + BitVec.ofNat 64 (4 * index)) = some word := by
  have byteAt (i : ℕ) (hi : i < 4) :
      memory (base + BitVec.ofNat 64 (4 * index + i)) =
        some (word.extractLsb' (8 * i) 8) := by
    apply loaded
    apply Program.getElem?_compileBlocks (k := 4) (start := 0)
      (fun _ _ _ => rfl) atIndex
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by lia) with rfl | rfl | rfl | rfl <;> rfl
  have alignedIndex : (base + BitVec.ofNat 64 (4 * index)).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod,
      Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64)]
    simp [aligned]
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc] at byteAt
  have byte0 : memory (base + BitVec.ofNat 64 (4 * index)) =
      some (word.extractLsb' 0 8) := by simpa using byteAt 0 (by decide)
  simp only [fetch32, alignedIndex, guard, ite_true, pure, bind, Option.bind,
    BitVec.ofNat_eq_ofNat, byte0, byteAt 1 (by decide), byteAt 2 (by decide),
    byteAt 3 (by decide), Nat.reduceMul]
  congr 1
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

end Cslib.RISCV.RV64I
