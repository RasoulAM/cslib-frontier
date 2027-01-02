/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.GeneratorMatrix

/-!
# Systematic generator of the binary Hamming code

Index the data columns by nonzero vectors other than the unit vectors. Appending the
identity gives every nonzero column exactly once. This is the systematic ordering in
[GuruswamiRudraSudan2025, Exercises 2.17(c) and 2.26].
-/

public section

namespace Cslib.Code

open Matrix

/-- Data positions of a binary Hamming code with `r` parity checks. -/
abbrev HammingData (r : ℕ) :=
  {v : Fin r → Bool // v ≠ 0 ∧ ∀ i, v ≠ Pi.single i 1}

/-- The non-identity block of the systematic Hamming check matrix. -/
def hammingDataBlock (r : ℕ) : Matrix (Fin r) (HammingData r) Bool :=
  Matrix.of fun i v => v.val i

/-- Each nonzero column occurs once, with the unit columns last. -/
theorem existsUnique_hamming_column {r : ℕ} (v : Fin r → Bool) (hv : v ≠ 0) :
    ∃! j, (fromCols (hammingDataBlock r) (1 : Matrix (Fin r) (Fin r) Bool)).col j = v := by
  have hl (x : HammingData r) :
      (fromCols (hammingDataBlock r) (1 : Matrix (Fin r) (Fin r) Bool)).col (.inl x) = x.val := rfl
  have hr (i : Fin r) :
      (fromCols (hammingDataBlock r) (1 : Matrix (Fin r) (Fin r) Bool)).col (.inr i) =
        Pi.single i 1 := by
    ext j
    simp [Matrix.col, Matrix.one_apply, Pi.single_apply]
  by_cases h : ∀ i, v ≠ Pi.single i 1
  · refine ⟨.inl ⟨v, hv, h⟩, rfl, ?_⟩
    rintro (x | i) he
    · exact congrArg Sum.inl (Subtype.ext ((hl x).symm.trans he))
    · exact (h i (he.symm.trans (hr i))).elim
  · push Not at h
    obtain ⟨i, rfl⟩ := h
    refine ⟨.inr i, hr i, ?_⟩
    rintro (x | j) he
    · exact (x.property.2 i ((hl x).symm.trans he)).elim
    · rw [hr] at he
      by_cases hij : j = i
      · rw [hij]
      · have := congrFun he j
        simp [hij] at this

/-- The systematic ordering has exactly the required number of data positions. -/
theorem card_hammingData_add (r : ℕ) : Fintype.card (HammingData r) + r = 2 ^ r - 1 := by
  let H := fromCols (hammingDataBlock r) (1 : Matrix (Fin r) (Fin r) Bool)
  have hn (j) : H.col j ≠ 0 := by
    cases j with
    | inl x => exact x.property.1
    | inr i =>
      intro h
      have := congrFun h i
      simp [H, Matrix.col] at this
  let f : HammingData r ⊕ Fin r → {v : Fin r → Bool // v ≠ 0} := fun j => ⟨H.col j, hn j⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j he
      exact (existsUnique_hamming_column _ (hn j)).unique (congrArg Subtype.val he) rfl
    · intro x
      obtain ⟨j, hj, _⟩ := existsUnique_hamming_column _ x.property
      exact ⟨j, Subtype.ext hj⟩
  have hc := Fintype.card_congr (Equiv.ofBijective f hf)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
  exact hc

/-- The generator has the data identity on the left and the transposed data block
on the right. -/
theorem range_hamming_generator (r : ℕ) :
    LinearMap.range (fromCols (1 : Matrix (HammingData r) (HammingData r) Bool)
      (hammingDataBlock r)ᵀ).vecMulLinear =
      parityCheckCode (fromCols (hammingDataBlock r) 1) := by
  rw [range_fromCols_one_eq_parityCheckCode, transpose_transpose]
  have hn : -hammingDataBlock r = hammingDataBlock r := by
    ext i j
    exact (by decide : ∀ b : Bool, -b = b) _
  rw [hn]

/-- In systematic order the message is obtained by one read per data position. -/
theorem recover_hamming_message {r : ℕ} (x : HammingData r → Bool) :
    (x ᵥ* fromCols (1 : Matrix (HammingData r) (HammingData r) Bool)
      (hammingDataBlock r)ᵀ) ∘ Sum.inl = x := by
  rw [vecMul_fromCols, vecMul_one]
  rfl

end Cslib.Code
