/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.PolyTransfer
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Determinant

/-!
# Dense Cramer numerators

The same list algorithm works for both orientations of the port graph.
The forward entries are padded to the same width as the reverse entries.

## Main results

* `Cslib.Complexity.OCT.Transfer.denseNumerator_rep` certifies the computed coefficients.
* `Cslib.Complexity.OCT.Transfer.denseNumerator_length` gives the exact padded length.

## References

Adapted from SiliconRaven's [OCT/DenseTransfer.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/DenseTransfer.lean
-/

public section

namespace Cslib.Complexity.OCT.Transfer

variable {U P : Type*} {n : ℕ} [DecidableEq U]

/-- Store each label in the constant or linear position of a two-entry list. -/
@[expose] def denseSystem (rev : Bool) (M : Input U P) : Matrix U (U ⊕ P) (List ℤ) :=
  fun i j => if power rev i j = 0 then [M i j, 0] else [0, M i j]

/-- Reading both positions gives the intended monomial. -/
theorem denseSystem_rep (rev : Bool) (M : Input U P) (i : U) (j : U ⊕ P) :
    Polynomial.ofCoeffList (denseSystem rev M i j) = system rev M i j := by
  have h := power_le rev i j
  rcases Nat.eq_zero_or_pos (power rev i j) with he | he
  · simp [denseSystem, system, he, Polynomial.ofCoeffList_cons]
  · have he' : power rev i j = 1 := by omega
    simp [denseSystem, system, he', Polynomial.ofCoeffList_cons,
      ← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]

/-- Compute a transfer numerator in the row order specified by the equivalence. -/
def denseNumerator (ρ : Fin n ≃ U) (rev : Bool) (M : Input U P) (i : U) (p : P) : List ℤ :=
  Determinant.det ρ 1 ((denseSystem rev M).submatrix id (Function.update Sum.inl i (.inr p)))

/-- The computed list represents the Cramer determinant in either orientation. -/
theorem denseNumerator_rep [Fintype U] (ρ : Fin n ≃ U) (rev : Bool)
    (M : Input U P) (i : U) (p : P) :
    Polynomial.ofCoeffList (denseNumerator ρ rev M i p) = numerator rev M i p :=
  Determinant.rep_det ρ (fun j k => denseSystem_rep rev M j (Function.update Sum.inl i (.inr p) k))
    (fun j k => (Polynomial.natDegree_monomial_le _).trans
      (power_le rev j (Function.update Sum.inl i (.inr p) k)))

/-- The list has one more coefficient than the number of rows, even for a zero minor. -/
@[simp] theorem denseNumerator_length (ρ : Fin n ≃ U) (rev : Bool)
    (M : Input U P) (i : U) (p : P) : (denseNumerator ρ rev M i p).length = n + 1 := by
  simp [denseNumerator, Determinant.length_det]

end Cslib.Complexity.OCT.Transfer
