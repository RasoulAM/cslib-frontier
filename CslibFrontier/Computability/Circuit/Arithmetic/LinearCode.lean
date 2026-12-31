/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Formula
public import CslibFrontier.Foundations.Data.Code.ParityCheck

/-!
# Field operations for encoding and parity checks

Propositions 2.3.4–5 of [GuruswamiRudraSudan2025] count operations over the alphabet.
The matrix entries are coefficients. Each output has a formula with one addition and
one multiplication per input. Comparing syndrome outputs to zero is separate from
field arithmetic. These counts do not bound machine time.
-/

public section

namespace Cslib.Circuits.Formula

open Code Matrix

variable {F : Type*} [Field F] {k n r : ℕ}

/-- Formula for one output of a matrix-vector multiplication. -/
def matrixRow (A : Matrix (Fin r) (Fin n) F) (i : Fin r) : Formula (arithSignature F) n :=
  linearForm 0 (A i) id

theorem eval_matrixRow (A : Matrix (Fin r) (Fin n) F) (x : Fin n → F) :
    (fun i => (matrixRow A i).eval (arithInterpretation F) x) = A *ᵥ x := by
  funext i
  exact eval_linearForm 0 id rfl (A i) id x

/-- The exact number of binary field operations across all output formulas. -/
theorem cost_matrixRow (A : Matrix (Fin r) (Fin n) F) :
    ∑ i, ((matrixRow A i).cost ArithOp.addCost + (matrixRow A i).cost ArithOp.mulCost) =
      2 * n * r := by
  simp [matrixRow, cost_linearForm, ArithOp.addCost, ArithOp.mulCost, two_mul, Nat.mul_comm]

/-- Applying the transposed generator computes all encoded symbols. -/
theorem eval_generator (G : Matrix (Fin k) (Fin n) F) (x : Fin k → F) :
    (fun i => (matrixRow Gᵀ i).eval (arithInterpretation F) x) = x ᵥ* G := by
  rw [eval_matrixRow, mulVec_transpose]

/-- The syndrome formulas all vanish exactly on valid words. -/
theorem eval_check_eq_zero_iff (H : Matrix (Fin r) (Fin n) F) (y : Fin n → F) :
    (fun i => (matrixRow H i).eval (arithInterpretation F) y) = 0 ↔ y ∈ parityCheckCode H := by
  rw [eval_matrixRow, mem_parityCheckCode]

end Cslib.Circuits.Formula
