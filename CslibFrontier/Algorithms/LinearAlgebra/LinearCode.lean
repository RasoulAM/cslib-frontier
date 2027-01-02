/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.FieldElimination
public import CslibFrontier.Foundations.Data.Code.ErasureDistance

/-!
# Message recovery and decoding erasures by elimination

Functional parts of Exercises 2.16 and 2.25 of [GuruswamiRudraSudan2025].
A missing coordinate contributes a trivial equation.
The Word-RAM bounds are in Algorithms.WordRAM.LinearCode.
-/

public section

namespace Cslib.Code

open LinearAlgebra Matrix Finset

variable {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}

/-- Elimination inverts a full-row-rank generator on its image. -/
theorem solveField_encode {G : Matrix (Fin k) (Fin n) F} (h : LinearIndependent F G.row)
    (x : Fin k → F) : solveField Gᵀ (x ᵥ* G) = some x := by
  rw [← mulVec_transpose]
  apply solveField_mulVec
  simpa only [funext (mulVec_transpose G)] using vecMul_injective_iff.mpr h

private def observedRows (G : Matrix (Fin k) (Fin n) F) (y : Fin n → Option F) :
    Matrix (Fin n) (Fin k) F := Matrix.of fun i => if y i = none then 0 else Gᵀ i

/-- Solve the observed coordinate equations and re-encode the recovered message. -/
noncomputable def decodeErasures (G : Matrix (Fin k) (Fin n) F) (y : Fin n → Option F) :
    Option (Fin n → F) :=
  (solveField (observedRows G y) (fun i => (y i).getD 0)).map fun x => x ᵥ* G

omit [DecidableEq F] in
private theorem observedRows_iff (G : Matrix (Fin k) (Fin n) F) (y : Fin n → Option F)
    (x : Fin k → F) :
    observedRows G y *ᵥ x = (fun i => (y i).getD 0) ↔
      ∀ i a, y i = some a → (x ᵥ* G) i = a := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [← mulVec_transpose]
  cases h : y i <;> simp [observedRows, mulVec, h]

/-- Below minimum distance the output is precisely the unique compatible word.
In particular inconsistent observations produce failure. -/
theorem decodeErasures_eq_some_iff (G : Matrix (Fin k) (Fin n) F) (y : Fin n → Option F)
    (hd : ((erasedCoordinates y).card : ℕ∞) < minDist (Set.range (fun x => x ᵥ* G)))
    (w : Fin n → F) :
    decodeErasures G y = some w ↔ w ∈ Set.range (fun x => x ᵥ* G) ∧
      ∀ i a, y i = some a → w i = a := by
  rw [decodeErasures, Option.map_eq_some_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, (observedRows_iff G y x).mp (solveField_sound hx)⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    cases h : solveField (observedRows G y) (fun i => (y i).getD 0) with
    | none =>
      exact False.elim ((solveField_eq_none_iff _ _).mp h x ((observedRows_iff G y x).mpr hx))
    | some z =>
      refine ⟨z, rfl, ?_⟩
      by_contra hn
      have hz := (observedRows_iff G y z).mp (solveField_sound h)
      apply (natCast_lt_minDist_iff.mp hd _ ⟨z, rfl⟩ _ ⟨x, rfl⟩ hn).not_ge
      refine card_le_card fun i hi => (mem_erasedCoordinates y i).mpr ?_
      cases he : y i with
      | none => rfl
      | some a => exact False.elim ((mem_filter.mp hi).2 ((hz i a he).trans (hx i a he).symm))

end Cslib.Code
