/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Computability.Circuit.Program

/-!
# Coefficients of affine wires

Evaluate an affine program on standard basis vectors, discarding gate constants.
The resulting rows describe the linear part over any semiring.

## Main definitions

* `Program.affineCoeff`: the input coefficient row at a wire.

## Main results

* `Program.trace_eq_affine`: the row and the ordinary trace at zero determine every wire value.
* `Circuit.Computes.affineCoeff_outputs`: the output rows recover the computed matrix.

## References

The construction uses the wire semantics of `Cslib.Circuits.Program.trace` and the
operations of `Cslib.Circuits.affineSignature`.
-/

public section

namespace Cslib.Circuits

open scoped Matrix

variable {R : Type*} {n m g : ℕ}

namespace Program

variable [Semiring R] (p : Program (affineSignature R) n g)

/-- The coefficients of the inputs at a wire, propagated without the constant terms. -/
def affineCoeff (w : Wire n g) : Fin n → R :=
  p.trace (fun op xs => ∑ a, op.coeffs a • xs a) (fun i => Pi.single i 1) w

/-- The coefficient row of an input is the corresponding basis vector. -/
theorem affineCoeff_input (i : Fin n) : p.affineCoeff (.input i) = Pi.single i 1 := by
  simp only [affineCoeff, trace_input]

/-- A gate combines the coefficients of its arguments with the same weights. -/
theorem affineCoeff_gate (k : Fin g) (j : Fin n) :
    p.affineCoeff (.gate k) j =
      ∑ a, (p.lines k).op.coeffs a * p.affineCoeff ((p.lines k).wires a) j := by
  simp only [affineCoeff, trace_gate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Appending a line preserves the coefficient rows of existing wires. -/
theorem affineCoeff_castSucc (line : Line (affineSignature R) n g) (w : Wire n g) :
    (p.gate line).affineCoeff w.castSucc = p.affineCoeff w := by
  simp only [affineCoeff, trace_gate_castSucc]

/-- The coefficient row of a newly appended gate is a linear combination of earlier rows. -/
theorem affineCoeff_gate_last (line : Line (affineSignature R) n g) :
    (p.gate line).affineCoeff (.gate (Fin.last g)) =
      ∑ a, line.op.coeffs a • p.affineCoeff (line.wires a) := by
  simp only [affineCoeff, trace_gate_last]

/-- The coefficient row and the value at zero determine the wire at every input. -/
theorem trace_eq_affine (x : Fin n → R) (w : Wire n g) :
    p.trace (affineInterpretation R) x w =
      ∑ j, p.affineCoeff w j * x j + p.trace (affineInterpretation R) 0 w := by
  induction w using p.wire_induction with
  | input i => simp [affineCoeff_input, Pi.single_apply, ite_mul]
  | gate k ih =>
    simp only [trace_gate, affineInterpretation, affineCoeff_gate, ih, mul_add, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, add_assoc]

end Program

/-- Over a ring, the change from zero to the `j`th unit vector reads out coefficient `j`. -/
theorem Program.affineCoeff_eq_trace_sub [Ring R] (p : Program (affineSignature R) n g)
    (w : Wire n g) (j : Fin n) :
    p.affineCoeff w j =
      p.trace (affineInterpretation R) (Pi.single j 1) w -
        p.trace (affineInterpretation R) 0 w := by
  rw [p.trace_eq_affine (Pi.single j 1)]
  simp [Pi.single_apply, mul_ite]

/-- A circuit computing multiplication by `M` has the rows of `M` as output coefficients. -/
theorem Circuit.Computes.affineCoeff_outputs [Semiring R] {c : Circuit (affineSignature R) n m}
    {M : Matrix (Fin m) (Fin n) R} (hc : c.Computes (affineInterpretation R) (M *ᵥ ·))
    (i : Fin m) : c.program.affineCoeff (c.outputs i) = M i := by
  have h0 : c.program.trace (affineInterpretation R) 0 (c.outputs i) = 0 := by
    simpa [Circuit.eval] using congrFun (hc 0) i
  funext j
  have h := congrFun (hc (Pi.single j 1)) i
  rw [Circuit.eval, Function.comp_apply, Program.trace_eq_affine, h0] at h
  simpa [Pi.single_apply, mul_ite, Matrix.mulVec_single_one] using h

end Cslib.Circuits
