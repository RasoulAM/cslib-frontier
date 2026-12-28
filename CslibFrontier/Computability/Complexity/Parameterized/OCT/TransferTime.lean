/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.DenseTransfer
public import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Computability.Complexity.Parameterized.OCT.MatrixTime
import CslibFrontier.Tactic.PolyTime

/-!
# Computing transfer numerators from indexed labels

A label reader accepts two unary indices and returns a signed binary integer. The first
columns are indexed like the rows. Replacing one of them by a port column gives a Cramer
matrix. Only unreplaced off-diagonal entries in the reverse direction carry a factor of
the indeterminate. The determinant computation retains all trailing zeros.

## Main results

* `Cslib.Complexity.OCT.Transfer.indexedNumerator_eq` relates the numeric computation
  to the ordered list of coefficients for a typed transfer.
* `Cslib.Complexity.OCT.Transfer.computableInPolyTime_indexedNumerator` computes that list
  in polynomial time given polynomial-time access to the labels and unary indices.
-/

public section

namespace Cslib.Complexity.OCT.Transfer

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private def entry (rev : Bool) (label : ℕ → ℕ → ℤ) (i port r c : ℕ) : List ℤ :=
  if c = i then [label r port, 0]
  else if rev && r != c then [0, label r c] else [label r c, 0]

/-- Compute a padded transfer numerator with numeric coordinates. The port index is
an absolute column number. If the column to replace is out of range, no column changes. -/
def indexedNumerator (n : ℕ) (rev : Bool) (label : ℕ → ℕ → ℤ) (i port : ℕ) : List ℤ :=
  Determinant.det (Equiv.refl (Fin n)) 1 (Matrix.of fun r c => entry rev label i port r c)

/-- Agreement on the interior block and the selected port suffices for equality of the
whole coefficient lists, including their padding. No other port column is queried. -/
theorem indexedNumerator_eq {n : ℕ} {U P : Type*} [DecidableEq U] (ρ : Fin n ≃ U)
    (rev : Bool) (M : Input U P) (i : Fin n) (p : P) {label : ℕ → ℕ → ℤ} {port : ℕ}
    (hU : ∀ r c : Fin n, label r c = M (ρ r) (.inl (ρ c)))
    (hP : ∀ r : Fin n, label r port = M (ρ r) (.inr p)) :
    indexedNumerator n rev label i port = denseNumerator ρ rev M (ρ i) p := by
  let _ := Fintype.ofEquiv _ ρ
  let col := Function.update Sum.inl (ρ i) (.inr p)
  have he (r c : Fin n) : entry rev label i port r c =
      denseSystem rev M (ρ r) (col (ρ c)) := by
    by_cases h : c = i
    · subst c
      simp [entry, col, denseSystem, power, hP]
    · have hv : c.val ≠ i.val := fun h' => h (Fin.ext h')
      rw [show col (ρ c) = .inl (ρ c) from Function.update_of_ne (ρ.injective.ne h) _ _]
      cases rev <;> simp [entry, hv, hU, denseSystem, power, Fin.ext_iff]
  apply Polynomial.ofCoeffList_injective_of_length_eq
  · rw [indexedNumerator, Determinant.length_det, denseNumerator_length, mul_one]
  rw [denseNumerator_rep, numerator, ← Matrix.det_submatrix_equiv_self ρ]
  apply Determinant.rep_det
  · intro r c
    rw [Matrix.of_apply, he]
    exact denseSystem_rep rev M (ρ r) (col (ρ c))
  · intro r c
    exact Polynomial.natDegree_monomial_le _ |>.trans (power_le rev (ρ r) (col (ρ c)))

/-- Compute a padded transfer numerator from a signed label reader, unary dimension
and column indices, and a bit selecting the direction. -/
theorem computableInPolyTime_indexedNumerator {α : Type} {enc : α ↪ List Bool}
    {n i port : α → ℕ} {rev : α → Bool} {label : α → ℕ → ℕ → ℤ}
    (hn : ComputableInPolyTime n enc encUnary) (hr : ComputableInPolyTime rev enc encBool)
    (hl : ComputableInPolyTime (fun p : TableIndex α => label p.ctx p.row p.col)
      (encTableIndex enc) encIntBin)
    (hi : ComputableInPolyTime i enc encUnary) (hp : ComputableInPolyTime port enc encUnary) :
    ComputableInPolyTime (fun x => indexedNumerator (n x) (rev x) (label x) (i x) (port x))
      enc (encList encIntBin) := by
  let cell (x : α) := entry (rev x) (label x) (i x) (port x)
  have hport : ComputableInPolyTime
      (fun p : TableIndex α => label p.ctx p.row (port p.ctx)) (encTableIndex enc) encIntBin := by
    apply hl.comp' (g := fun p : TableIndex α => ⟨p.ctx, p.row, port p.ctx⟩)
    polytime
  have hc : ComputableInPolyTime (fun p : TableIndex α => cell p.ctx p.row p.col)
      (encTableIndex enc) (encList encIntBin) := by
    polytime [cell, entry]
  exact computableInPolyTime_det
    (fun x => Matrix.of fun r c : Fin (n x) => cell x r c)
    (fun _ => Equiv.refl _) hn (const 1) (cell := cell) hc (fun _ _ _ => rfl)

end Cslib.Complexity.OCT.Transfer
