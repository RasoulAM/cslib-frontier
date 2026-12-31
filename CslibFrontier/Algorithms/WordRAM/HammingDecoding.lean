/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Copy
public import CslibFrontier.Foundations.Data.Code.HammingGenerator
public import CslibFrontier.Foundations.Data.Code.HammingCode
import CslibFrontier.Foundations.Data.Code.BoundedDecoding
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Binary Hamming codes on the word RAM

For [GuruswamiRudraSudan2025, Exercise 2.26] we choose systematic order.
For Theorem 2.5.1 we use numerical column order. Each bit occupies one word.
-/

public section

namespace Cslib.WordRAM.Hamming

open ArrayCopy Matrix Cslib.Code

/-- Copy out the message of a systematic Hamming codeword in linear time. The data
columns appear first in order e, followed by the check bits. The caller supplies
the block addresses and message length. Only the data prefix is read. -/
theorem recover {r k w : ℕ} (e : Fin k ≃ HammingData r) (m : HammingData r → Bool)
    (x : Data 7) (hl : x.regs len = k)
    (hd : x.regs src + (2 ^ r - 1) ≤ x.regs dst)
    (hw : Fits w (x.regs dst + k)) (h1 : Fits w 1)
    (hin : ∀ i : Fin k, x.mem (x.regs src + i.val) =
      ((m ᵥ* fromCols (1 : Matrix (HammingData r) (HammingData r) Bool)
        (hammingDataBlock r)ᵀ) (.inl (e i))).toNat) :
    ∃ y, ExecWithin w program x y (7 * (2 ^ r - 1) + 4) ∧
      ∀ i : Fin k, y.mem (x.regs dst + i.val) = (m (e i)).toNat := by
  have hc := card_hammingData_add r
  rw [← Fintype.card_congr e, Fintype.card_fin] at hc
  obtain ⟨y, hy, hm, _⟩ := ArrayCopy.exec x h1 (by unfold Fits at *; omega)
    (by rwa [hl]) (by omega)
  refine ⟨y, ?_, fun i => ?_⟩
  · exact hy.mono (by omega)
  · rw [hm, hl, copyPrefix_read i.isLt, hin]
    exact congrArg Bool.toNat (congrFun (recover_hamming_message m) (e i))

private def scan (mem : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => scan mem i ^^^ ((i + 1) * mem (i + 1))

private theorem scan_lt {mem : ℕ → ℕ} {w n : ℕ} (hn : Fits w n)
    (hm : ∀ i : Fin n, mem (i.val + 1) ≤ 1) (j : ℕ) (hj : j ≤ n) :
    Fits w (scan mem j) := by
  induction j with
  | zero => simp [Fits, scan]
  | succ i ih =>
    rw [scan]
    apply Nat.xor_lt_two_pow (ih (by omega))
    have h := Nat.mul_le_mul_left (i + 1) (hm ⟨i, hj⟩)
    simp only [Nat.mul_one] at h
    unfold Fits at hn
    omega

private theorem scan_bit (mem : ℕ → ℕ) (j b : ℕ) :
    (scan mem j).testBit b =
      ∑ i ∈ Finset.range j, ((i + 1) * mem (i + 1)).testBit b := by
  induction j with
  | zero => simp [scan]; rfl
  | succ i ih =>
    rw [scan, Nat.testBit_xor, ih, Finset.sum_range_succ]
    exact (by decide : ∀ a b : Bool, (a ^^ b) = a + b) _ _

private theorem scan_eq {n : ℕ} (y : Fin n → Bool) (mem : ℕ → ℕ)
    (hm : ∀ i : Fin n, mem (i.val + 1) = (y i).toNat) :
    scan mem n = (BitString.equivFin _ (syndrome (hammingCheckMatrix n) y)).val := by
  have hn : Fits (Nat.clog 2 (n + 1)) n := Nat.le_pow_clog one_lt_two _
  let a : Fin (2 ^ Nat.clog 2 (n + 1)) :=
    ⟨scan mem n, scan_lt hn (fun i => (hm i).le.trans (Bool.toNat_le _)) n le_rfl⟩
  suffices a = BitString.equivFin _ (syndrome (hammingCheckMatrix n) y) from
    congrArg Fin.val this
  apply (BitString.equivFin _).symm.injective
  rw [Equiv.symm_apply_apply, syndrome_eq]
  funext b
  rw [BitString.equivFin_symm_apply, mulVec, dotProduct]
  dsimp only [a]
  rw [scan_bit, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [hm, hammingCheckMatrix, BitString.indexBits, BitString.equivFin_symm_apply]
  cases y i
  · rw [Bool.toNat_false, Nat.mul_zero, Nat.zero_testBit, show false = (0 : Bool) from rfl,
      mul_zero]
  · rw [Bool.toNat_true, Nat.mul_one, show true = (1 : Bool) from rfl, mul_one]
    rfl

/-- Accumulate the current index when its bit is set. -/
private def scanStep : Code .standard 7 := ram[
  idx ← idx + one; value ← *idx; value ← idx * value; addr ← addr ^^^ value ]

/-- One-based input, with cell zero reserved as scratch for a zero syndrome. -/
def decoder : Code .standard 7 := ram[
  idx ← #0; one ← #1; addr ← #0; while idx < len do [ ⟪scanStep⟫ ];
  value ← *addr; value ← one - value; *addr ← value ]

private theorem run {n w : ℕ} (x : Data 7) (hl : x.regs len = n)
    (hn : Fits w n) (h1 : Fits w 1) (hm : ∀ i : Fin n, x.mem (i.val + 1) ≤ 1) :
    ∃ z, ExecWithin w decoder x z (6 * n + 8) ∧
      z.mem = Function.update x.mem (scan x.mem n) (1 - x.mem (scan x.mem n)) := by
  wram_exec [decoder]
  let P (j : ℕ) (y : Data 7) : Prop :=
    y.regs len = n ∧ y.regs one = 1 ∧ y.mem = x.mem ∧ y.regs addr = scan x.mem j
  refine WP.of_spec
    (ExecWithin.loop_count (N := n) (T := 4) P (fun _ hy => hy.1) ?_ ?_ ?_) ?_
  · rintro y ⟨hyl, hyo, hym, hya⟩ hi
    have ht := scan_lt hn hm (y.regs idx + 1) hi
    rw [scan] at ht
    have hp := Nat.mul_le_mul_left (y.regs idx + 1) (hm ⟨_, hi⟩)
    simp only [Nat.mul_one] at hp
    wram_exec [scanStep, hyo, hym, hya]
    dsimp only [P]
    wram_simp [hyl, hyo, hym, hya, scan]
  · wram_simp [Nat.zero_le]
  · dsimp only [P]; wram_simp [hl, scan]
  · rintro y ⟨⟨_, hyo, hym, hya⟩, _⟩
    wram_exec [hyo, hym, hya]
    wram_simp [hym]

/-- In column-number order, one error is corrected in place in at most 6n + 8
instructions. This includes reading each bit, accumulating the packed syndrome and
writing the correction. A word holding n suffices, even for shortened codes. -/
theorem correct {n w : ℕ} (sent received : Fin n → Bool)
    (hc : sent ∈ parityCheckCode (hammingCheckMatrix n)) (he : hammingDist sent received ≤ 1)
    (x : Data 7) (hl : x.regs len = n) (hn : Fits w n) (h1 : Fits w 1)
    (hm : ∀ i : Fin n, x.mem (i.val + 1) = (received i).toNat) :
    ∃ z, ExecWithin w decoder x z (6 * n + 8) ∧
      ∀ i : Fin n, z.mem (i.val + 1) = (sent i).toNat := by
  obtain ⟨z, hz, hout⟩ := run x hl hn h1 (fun i => (hm i).le.trans (Bool.toNat_le _))
  refine ⟨z, hz, fun i => ?_⟩
  rw [hout, scan_eq received _ hm, ← hamming_flip_eq hc he i]
  split
  next h =>
    rw [← h, Function.update_self, hm]
    cases received i <;> rfl
  next h => rw [Function.update_of_ne h, hm]

end Cslib.WordRAM.Hamming
