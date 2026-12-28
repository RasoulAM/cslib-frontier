/-
Copyright (c) 2026 cslib-frontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cslib-frontier contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.SubfieldSubcode
public import CslibFrontier.Foundations.Data.Code.AlternantCode
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial

/-!
# The expanded binary check matrix in Roth's length-fifteen example

The two checks over GF(16) use the powers with exponents `3j` and `4j`.
Expanding those values in the power basis of the modulus with binary code 19
gives the eight rows displayed in [Roth2006], Example 5.4, p. 159.
-/

public section

namespace Cslib.Code

/-- The binary matrix displayed in [Roth2006], Example 5.4. The first row
index selects the power-basis coordinate, and the second is the GRS check. -/
def rothFifteenCheckMatrix : Matrix (Fin 4 × Fin 2) (Fin 15) (ZMod 2) :=
  Matrix.of fun row col =>
    (![![1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1],
       ![0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1],
       ![0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1],
       ![0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1],
       ![1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0],
       ![0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1],
       ![0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1],
       ![0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1]] :
       Fin 8 → Fin 15 → ZMod 2) ⟨4 * row.2.val + row.1.val, by omega⟩ col

private noncomputable abbrev root : BinaryField 4 := AdjoinRoot.root (leastIrreducible 4)

private theorem val_power (n : ℕ) :
    (BinaryField.equivFin (by decide) (root ^ n)).val = powModCode 2 n 19 := by
  have h := BinaryField.val_equivFin_pow (w := 4) (p := 19) (by decide)
    (by
      rw [← polyOfCode_leastIrreducibleCode (B := 32) (by decide) (by decide)]
      rfl) root n
  rw [BinaryField.val_equivFin_root (by decide : 1 < 4)] at h
  exact h

/-- The power-basis root used in Example 5.4 is primitive in GF(16). -/
theorem orderOf_rothFifteen_root : orderOf (AdjoinRoot.root (leastIrreducible 4)) = 15 := by
  have hpow (n : ℕ) : root ^ n = 1 ↔ powModCode 2 n 19 = 1 := by
    rw [← val_power]
    constructor
    · intro h
      rw [h, BinaryField.val_equivFin_one]
    · intro h
      apply (BinaryField.equivFin (by decide : 4 ≠ 0)).injective
      exact Fin.ext (h.trans (BinaryField.val_equivFin_one _).symm)
  refine orderOf_eq_of_pow_and_pow_div_prime ((hpow 15).mpr (by decide)) ?_
  intro p hp hd
  change root ^ (15 / p) ≠ 1
  rcases hp.dvd_mul.mp (show p ∣ 3 * 5 from hd) with h | h
  · have hp3 := (Nat.dvd_prime_two_le (by decide : Nat.Prime 3) hp.two_le).mp h
    subst p
    intro hz
    exact (by decide : powModCode 2 5 19 ≠ 1) ((hpow 5).mp hz)
  · have hp5 := (Nat.dvd_prime_two_le (by decide : Nat.Prime 5) hp.two_le).mp h
    subst p
    intro hz
    exact (by decide : powModCode 2 3 19 ≠ 1) ((hpow 3).mp hz)

/-- Every entry of the printed binary matrix is the indicated coefficient
in the displayed GF(16) parity-check matrix. -/
theorem basisExpand_rothFifteen_grsParityCheck :
    ForMathlib.Matrix.basisExpand (BinaryField.basis (by decide : 4 ≠ 0))
      (grsParityCheck (fun j : Fin 15 => (AdjoinRoot.root (leastIrreducible 4)) ^ j.val)
        (fun j => (AdjoinRoot.root (leastIrreducible 4)) ^ (3 * j.val)) 2) =
      rothFifteenCheckMatrix := by
  ext ⟨k, i⟩ j
  rw [ForMathlib.Matrix.basisExpand_apply, grsParityCheck, Matrix.of_apply, ← pow_mul,
    ← pow_add]
  apply BitString.bitEquiv.injective
  rw [← BinaryField.equivBits_apply]
  let power := 3 * j.val + j.val * i.val
  have hb : (BinaryField.equivBits (by decide : 4 ≠ 0) (root ^ power)) k =
      (BinaryField.equivFin (by decide : 4 ≠ 0) (root ^ power)).val.testBit k.val :=
    (BitString.testBit_equivFin _ k).symm
  rw [hb, val_power]
  have h : ∀ (i : Fin 2) (k : Fin 4) (j : Fin 15),
      (powModCode 2 (3 * j.val + j.val * i.val) 19).testBit k.val =
        BitString.bitEquiv (rothFifteenCheckMatrix (k, i) j) := by decide +kernel
  exact h i k j

/-- The concrete binary matrix presents the alternant code of Example 5.4. -/
theorem parityCheckCode_rothFifteenCheckMatrix :
    parityCheckCode rothFifteenCheckMatrix =
      alternantCode (ZMod 2) (fun j : Fin 15 => (AdjoinRoot.root (leastIrreducible 4)) ^ j.val)
        (fun j => (AdjoinRoot.root (leastIrreducible 4)) ^ (3 * j.val)) 3 := by
  rw [← basisExpand_rothFifteen_grsParityCheck, parityCheckCode_basisExpand]
  rfl


/-- The code of the printed matrix has dimension at least seven and exact
distance five at length fifteen [Roth2006], Example 5.4. -/
theorem rothFifteenCheckMatrix_parameters :
    7 ≤ Module.finrank (ZMod 2) (parityCheckCode rothFifteenCheckMatrix) ∧
      minDist (parityCheckCode rothFifteenCheckMatrix : Set (Fin 15 → ZMod 2)) = 5 := by
  have hCode : parityCheckCode rothFifteenCheckMatrix = bchCode (ZMod 2) 15 root 3 3 := by
    rw [parityCheckCode_rothFifteenCheckMatrix, bchCode_eq_alternantCode]
    congr 1
    funext j
    rw [← pow_mul, Nat.mul_comm]
  rw [hCode]
  let basis := BinaryField.basis (by decide : 4 ≠ 0)
  let := Module.Finite.of_basis basis
  have hDim := Module.finrank_eq_card_basis basis
  rw [Fintype.card_fin] at hDim
  have hRed := redundancy_bchCode_le (ZMod 2) 15 root 3 3
  rw [hDim] at hRed
  exact ⟨by omega, minDist_bchCode_binary_length_fifteen (ZMod 2) (by decide)
    orderOf_rothFifteen_root⟩

end Cslib.Code
