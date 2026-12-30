/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import Mathlib.Data.Matrix.Block
import CslibFrontier.Foundations.Data.Code.RandomLinear
import CslibFrontier.Foundations.Data.Code.HammingBound
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Minimum distance of systematic parity-check codes

For the parity-check ensemble `[A | I]`, nonzero low-weight kernel words
must have a nonzero first block. Counting the possible words removes the
ball on the second block from the whole Hamming ball. Each bad check
matrix accounts for at least `q - 1` witnesses, by nonzero scalar multiplication.
-/

public section

namespace Cslib.Code

open Finset Matrix

open Classical in
/-- The systematic parity-check ensemble bound [Roth2006], Problem 4.15(2), p. 124.
Write `q` for the field size and `V(n,s)` for the volume of a radius-`s` Hamming ball.
At most a fraction `(V(k+r,s)-V(r,s))/((q-1)*q^r)` of the matrices `[A | I]`
have a nonzero kernel word of weight at most `s`. The denominators are cleared. -/
theorem card_filter_systematic_minDist_le_mul_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (k r s : ℕ) :
    #{A : Matrix (Fin r) (Fin k) F |
        minDist (parityCheckCode (Matrix.fromCols A (1 : Matrix (Fin r) (Fin r) F)) :
          Set (Fin k ⊕ Fin r → F)) ≤ (s : ℕ∞)} *
        (Fintype.card F - 1) * Fintype.card F ^ r ≤
      ((∑ j ∈ range (s + 1), (k + r).choose j * (Fintype.card F - 1) ^ j) -
        ∑ j ∈ range (s + 1), r.choose j * (Fintype.card F - 1) ^ j) *
        Fintype.card F ^ (k * r) := by
  classical
  let q := Fintype.card F
  let H (A : Matrix (Fin r) (Fin k) F) := A.fromCols (1 : Matrix (Fin r) (Fin r) F)
  let R (y : Fin k ⊕ Fin r → F) (A : Matrix (Fin r) (Fin k) F) := H A *ᵥ y = 0
  let X : Finset (Fin k ⊕ Fin r → F) := {y | y ∘ Sum.inl ≠ 0 ∧ hammingNorm y ≤ s}
  let bad : Finset (Matrix (Fin r) (Fin k) F) :=
    {A | minDist (parityCheckCode (H A) : Set (Fin k ⊕ Fin r → F)) ≤ (s : ℕ∞)}
  change #bad * (q - 1) * q ^ r ≤ _
  have hbad (A : Matrix (Fin r) (Fin k) F) (hA : A ∈ bad) :
      q - 1 ≤ #(X.bipartiteBelow R A) := by
    have nh := not_lt_of_ge (mem_filter.mp hA).2
    rw [lt_minDist_parityCheckCode_iff] at nh
    push Not at nh
    obtain ⟨y, hy, hAy, hwt⟩ := nh
    have hleft : y ∘ Sum.inl ≠ 0 := by
      intro hz
      have hr : y ∘ Sum.inr = 0 := by
        simpa only [H, fromCols_mulVec, hz, mulVec_zero, one_mulVec, zero_add] using hAy
      apply hy
      funext i
      cases i with
      | inl i => exact congrFun hz i
      | inr i => exact congrFun hr i
    let T := (univ.erase (0 : F)).image (fun a : F => a • y)
    have hsub : T ⊆ X.bipartiteBelow R A := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      have ha0 := (mem_erase.mp ha).1
      have hl : (a • y) ∘ Sum.inl ≠ 0 := by
        intro h
        exact (smul_ne_zero ha0 hleft) h
      have hz : hammingNorm (a • y) ≤ s := hammingNorm_smul_le_hammingNorm.trans hwt
      exact (mem_bipartiteBelow R).mpr ⟨mem_filter.mpr ⟨mem_univ _, hl, hz⟩, by
        change H A *ᵥ (a • y) = 0
        rw [mulVec_smul, hAy, smul_zero]⟩
    convert card_le_card hsub using 1
    rw [card_image_of_injective _ (smul_left_injective F hy), card_erase_of_mem (mem_univ _),
      card_univ]
  have hone (y : Fin k ⊕ Fin r → F) (hy : y ∈ X) :
      #(univ.bipartiteAbove R y) * q ^ r = q ^ (k * r) := by
    have hl := (mem_filter.mp hy).2.1
    change y ∘ Sum.inl ≠ 0 at hl
    have hparts : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by
      funext i
      cases i <;> rfl
    have h := card_filter_systematic_mulVec_eq_zero_mul_pow (y ∘ Sum.inl) (y ∘ Sum.inr)
      (Or.inl hl)
    simpa only [bipartiteAbove, R, H, hparts, hl, ite_false] using h
  have hcount : #bad * (q - 1) ≤ ∑ y ∈ X, #(univ.bipartiteAbove R y) := by
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, ← smul_eq_mul, ← sum_const]
    exact (sum_le_sum hbad).trans (sum_le_sum_of_subset (subset_univ _))
  calc
    _ ≤ (∑ y ∈ X, #(univ.bipartiteAbove R y)) * q ^ r := Nat.mul_le_mul_right _ hcount
    _ = #X * q ^ (k * r) := by rw [sum_mul, sum_congr rfl hone, sum_const, smul_eq_mul]
    _ = _ := by rw [card_filter_comp_inl_ne_zero_hammingNorm_le, Fintype.card_fin,
        Fintype.card_fin]

open Classical in
/-- The fraction bound of Roth's Problem 4.15(2) for the event as phrased in the
book: the systematic parity-check matrix contains a dependent set of `s` columns. -/
theorem card_filter_systematic_dependent_columns_mul_le {F : Type*} [Field F] [Fintype F]
    (k r s : ℕ) :
    #{A : Matrix (Fin r) (Fin k) F | ∃ S : Finset (Fin k ⊕ Fin r), S.card = s ∧
        ¬ LinearIndependent F (fun i : S => (A.fromCols (1 : Matrix (Fin r) (Fin r) F)).col i)} *
        (Fintype.card F - 1) * Fintype.card F ^ r ≤
      ((∑ j ∈ range (s + 1), (k + r).choose j * (Fintype.card F - 1) ^ j) -
        ∑ j ∈ range (s + 1), r.choose j * (Fintype.card F - 1) ^ j) *
        Fintype.card F ^ (k * r) := by
  by_cases hs : s ≤ k + r
  swap
  · rw [filter_false_of_mem, card_empty, zero_mul, zero_mul]
    · exact Nat.zero_le _
    rintro A - ⟨S, rfl, -⟩
    exact hs (S.card_le_univ.trans_eq (by simp))
  rw [filter_congr fun A _ => (minDist_parityCheckCode_le_iff_exists_dependent_columns
    (A.fromCols (1 : Matrix (Fin r) (Fin r) F)) (by simpa only [Fintype.card_sum,
      Fintype.card_fin] using hs)).symm]
  exact card_filter_systematic_minDist_le_mul_le k r s

/-- The systematic parity-check matrix `[A | I]` is uniquely determined by its
code, since the code contains precisely one word extending each first block. -/
theorem parityCheckCode_systematic_injective {F : Type*} [Field F] (k r : ℕ) :
    Function.Injective (fun A : Matrix (Fin r) (Fin k) F =>
      parityCheckCode (A.fromCols (1 : Matrix (Fin r) (Fin r) F))) := by
  classical
  intro A B hAB
  change parityCheckCode (A.fromCols (1 : Matrix (Fin r) (Fin r) F)) =
    parityCheckCode (B.fromCols (1 : Matrix (Fin r) (Fin r) F)) at hAB
  apply Matrix.ext_of_mulVec_single
  intro j
  let u : Fin k → F := Pi.single j 1
  have hm : Sum.elim u (-(A *ᵥ u)) ∈
      parityCheckCode (B.fromCols (1 : Matrix (Fin r) (Fin r) F)) := by
    rw [← hAB, mem_parityCheckCode, fromCols_mulVec_sumElim, one_mulVec, add_neg_cancel]
  rw [mem_parityCheckCode, fromCols_mulVec_sumElim, one_mulVec, add_neg_eq_zero] at hm
  exact hm.symm

/-- The code of the parity-check matrix `[A | I]` has dimension `k`. -/
theorem finrank_parityCheckCode_systematic {F : Type*} [Field F] {k r : ℕ}
    (A : Matrix (Fin r) (Fin k) F) :
    Module.finrank F (parityCheckCode (A.fromCols (1 : Matrix (Fin r) (Fin r) F))) = k := by
  let H := A.fromCols (1 : Matrix (Fin r) (Fin r) F)
  have hsurj : Function.Surjective H.mulVec := by
    intro y
    refine ⟨Sum.elim 0 y, ?_⟩
    rw [show H = A.fromCols (1 : Matrix (Fin r) (Fin r) F) from rfl,
      fromCols_mulVec_sumElim, mulVec_zero, one_mulVec, zero_add]
  have hd := finrank_parityCheckCode_add_rank H
  rw [mulVec_surjective_iff_rank_eq_card.mp hsurj, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hd
  change Module.finrank F (parityCheckCode H) = k
  omega

open Classical in
/-- The distance bound of Roth's Problem 4.15(2) for uniform systematic
`[k+r,k]` codes, obtained by their unique parity-check presentation `[A | I]`. -/
theorem card_filter_systematic_codes_minDist_le_mul_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (k r s : ℕ) :
    (((univ : Finset (Matrix (Fin r) (Fin k) F)).image
        (fun A => parityCheckCode (A.fromCols (1 : Matrix (Fin r) (Fin r) F)))).filter
        (fun C : Submodule F (Fin k ⊕ Fin r → F) =>
          minDist (C : Set (Fin k ⊕ Fin r → F)) ≤ (s : ℕ∞))).card *
        (Fintype.card F - 1) * Fintype.card F ^ r ≤
      ((∑ j ∈ range (s + 1), (k + r).choose j * (Fintype.card F - 1) ^ j) -
        ∑ j ∈ range (s + 1), r.choose j * (Fintype.card F - 1) ^ j) *
        Fintype.card F ^ (k * r) := by
  rw [filter_image, card_image_of_injective _ (parityCheckCode_systematic_injective k r)]
  exact card_filter_systematic_minDist_le_mul_le k r s

open Classical in
-- For binary length two and target distance two the bound excludes at least one
-- of the two parity checks in the ensemble.
example :
    #{A : Matrix (Fin 1) (Fin 1) (ZMod 2) |
      ∃ S : Finset (Fin 1 ⊕ Fin 1), S.card = 1 ∧
        ¬ LinearIndependent (ZMod 2) (fun i : S =>
          (A.fromCols (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))).col i)} ≤ 1 := by
  have h := card_filter_systematic_dependent_columns_mul_le (F := ZMod 2) 1 1 1
  norm_num [ZMod.card, sum_range_succ] at h
  omega

end Cslib.Code
