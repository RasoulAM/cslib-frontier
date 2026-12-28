/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Signature
public import CslibFrontier.Foundations.Data.BitString.Affine

/-!
# Counting nonaffine operations

The weight `nonlinearCost` depends only on the truth table of an operation.
For fan-in at most two the nonaffine operations are exactly the conjunctions
with optional input and output negations. A circuit pays for each such gate
once, independently of its fan-out.
-/

public section

namespace Cslib.Circuits.Boolean

open BitString

universe u

variable {σ : Signature.{u}}

/-- Charge one for a nonaffine Boolean operation, and zero for an affine operation.
For fan-in at most two this is the number of AND-type gates, with XOR and negation free. -/
@[expose] def nonlinearCost (I : Interpretation σ Bool) (op : σ.Op) : ℕ :=
  if IsAffine (I op) then 0 else 1

/-- Exactly the affine operations have zero nonlinear cost. -/
@[simp] theorem nonlinearCost_eq_zero_iff (I : Interpretation σ Bool) (op : σ.Op) :
    nonlinearCost I op = 0 ↔ IsAffine (I op) := by
  simp [nonlinearCost]

/-- The nonlinear cost of a binary truth table is its product coefficient. -/
theorem nonlinearCost_fullBinary (f : (Fin 2 → Bool) → Bool) :
    nonlinearCost (fullInterpretation (k := 2)) (.fn f) =
      (f ![false, false] ^^ f ![false, true] ^^ f ![true, false] ^^ f ![true, true]).toNat := by
  change (if IsAffine f then 0 else 1) = _
  split
  · next h => rw [h.fin2_xor]; rfl
  · next h => rw [Bool.eq_true_of_not_eq_false (mt isAffine_of_fin2_xor h)]; rfl

/-- Constant gates have zero nonlinear cost at any fan-in. -/
theorem nonlinearCost_full_con {k : ℕ} (b : Bool) :
    nonlinearCost (fullInterpretation (k := k)) (.con b) = 0 :=
  (nonlinearCost_eq_zero_iff _ _).mpr (isAffine_const (BooleanRing.add_self b))

/-- A binary XOR gate in the full Boolean signature has zero nonlinear cost. -/
theorem nonlinearCost_fullBinaryXor :
    nonlinearCost (fullInterpretation (k := 2)) (.fn fun v => xor (v 0) (v 1)) = 0 :=
  nonlinearCost_fullBinary _

/-- A binary conjunction in the full Boolean signature costs one nonlinear gate. -/
theorem nonlinearCost_fullBinaryAnd :
    nonlinearCost (fullInterpretation (k := 2)) (.fn fun v => v 0 && v 1) = 1 :=
  nonlinearCost_fullBinary _

end Cslib.Circuits.Boolean
