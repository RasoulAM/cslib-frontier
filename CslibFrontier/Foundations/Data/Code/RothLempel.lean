/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ParityCheckMinors
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Code.Singleton

/-!
# The Roth–Lempel determinant

The last column of the Roth–Lempel check matrix is supported on the last two rows.
Replacing the final row by the coefficients of the nodal polynomial times the old
rows kills the finite columns and leaves the determinant unchanged.

## Main results

* `Cslib.Code.det_rothLempelCheckMinor`: the determinant factors as the Vandermonde
  determinant times the difference between the special parameter and the sum of the nodes.
* `Cslib.Code.det_rothLempelCheckMinor_ne_zero_iff`: for distinct nodes, the
  difference is exactly the test for nonsingularity.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 5.3, pp. 164–165][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial Matrix

variable {F : Type*} [Field F]

/-- The Roth–Lempel check matrix with a distinguished column for `none`.
The other columns are indexed by their finite locators. -/
def rothLempelChecks {ι : Type*} (r : ℕ) (α : ι → F) (δ : F) :
    Matrix (Fin (r + 2)) (Option ι) F :=
  Matrix.of fun i j =>
    j.elim (if (i : ℕ) = r then 1 else if (i : ℕ) = r + 1 then δ else 0)
      (fun l => α l ^ (i : ℕ))

/-- A square Roth–Lempel parity-check minor consisting of `r+1` finite columns
and the distinguished last column from [Roth2006], Problem 5.3. -/
def rothLempelCheckMinor {r : ℕ} (β : Fin (r + 1) → F) (δ : F) :
    Matrix (Fin (r + 2)) (Fin (r + 2)) F :=
  (rothLempelChecks r β δ).submatrix id (Fin.lastCases none some)

/-- The determinant of the special minor of the Roth–Lempel check matrix.
In Problem 5.3(1), the special parameter is zero. -/
theorem det_rothLempelCheckMinor {r : ℕ} (β : Fin (r + 1) → F) (δ : F) :
    (rothLempelCheckMinor β δ).det = (δ - ∑ i, β i) * (Matrix.vandermonde β).det := by
  classical
  let p := Lagrange.nodal univ β
  let A := rothLempelCheckMinor β δ
  let c (i : Fin (r + 2)) := p.coeff i
  let R : Fin (r + 2) → F := ∑ i, c i • A i
  let B := A.updateRow (Fin.last (r + 1)) R
  have hdeg : p.natDegree = r + 1 := by
    rw [show p = Lagrange.nodal univ β from rfl, Lagrange.natDegree_nodal,
      card_univ, Fintype.card_fin]
  have hc : c (Fin.last (r + 1)) = 1 := by
    change p.coeff (r + 1) = 1
    rw [← hdeg, ← leadingCoeff]
    exact monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (β i))
  have hnext : p.coeff r = -(∑ i, β i) := by
    rw [← show p.nextCoeff = p.coeff r by simp only [nextCoeff, hdeg, Nat.succ_ne_zero,
      ite_false, Nat.add_sub_cancel]]
    simp only [p, Lagrange.nodal, Monic.nextCoeff_prod _ _ (fun i _ => monic_X_sub_C (β i)),
      nextCoeff_X_sub_C, sum_neg_distrib]
  have hfinite (j : Fin (r + 1)) : R j.castSucc = 0 := by
    have he := eval_eq_sum_range' (show p.natDegree < r + 2 by omega) (β j)
    rw [← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * β j ^ i)] at he
    change (∑ i, c i • A i) j.castSucc = 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, A,
      rothLempelCheckMinor, rothLempelChecks, Matrix.submatrix_apply, id_eq,
      Matrix.of_apply, Fin.lastCases_castSucc, Option.elim_some]
    rw [← he]
    exact Lagrange.eval_nodal_at_node (mem_univ j)
  have hlast : R (Fin.last (r + 1)) = δ - ∑ i, β i := by
    change (∑ i, c i • A i) (Fin.last (r + 1)) = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc]
    have htop : A (Fin.last (r + 1)) (Fin.last (r + 1)) = δ := by
      simp only [A, rothLempelCheckMinor, rothLempelChecks, Matrix.submatrix_apply, id_eq,
        Matrix.of_apply, Fin.lastCases_last, Option.elim_none, Fin.val_last,
        Nat.succ_ne_self, ite_false, ite_true]
    have htest (i : Fin (r + 1)) : A i.castSucc (Fin.last (r + 1)) =
        if i = Fin.last r then 1 else 0 := by
      have hi : (i : ℕ) = r ↔ i = Fin.last r := by
        exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      simp only [A, rothLempelCheckMinor, rothLempelChecks, Matrix.submatrix_apply, id_eq,
        Matrix.of_apply, Fin.lastCases_last, Option.elim_none, Fin.val_castSucc,
        hi, i.isLt.ne, ite_false]
    rw [hc, htop, one_mul]
    simp only [htest, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    change p.coeff r + δ = _
    rw [hnext]
    ring
  have hdet : B.det = A.det := by
    rw [show B = A.updateRow (Fin.last (r + 1)) (∑ i, c i • A i) from rfl,
      det_updateRow_sum, hc, one_smul]
  have hminor : B.submatrix (Fin.last (r + 1)).succAbove (Fin.last (r + 1)).succAbove =
      (Matrix.vandermonde β).transpose := by
    ext i j
    change B ((Fin.last (r + 1)).succAbove i) ((Fin.last (r + 1)).succAbove j) = _
    simp only [Fin.succAbove_last]
    have hrow : B i.castSucc = A i.castSucc := updateRow_ne (Fin.castSucc_ne_last i)
    rw [congrFun hrow]
    simp only [A, rothLempelCheckMinor, rothLempelChecks, Matrix.submatrix_apply, id_eq,
      Matrix.of_apply, Fin.lastCases_castSucc, Option.elim_some,
      Fin.val_castSucc, transpose_apply, Matrix.vandermonde_apply]
  change A.det = _
  rw [← hdet, det_succ_row B (Fin.last (r + 1)), Fin.sum_univ_castSucc]
  have hzero (j : Fin (r + 1)) : B (Fin.last (r + 1)) j.castSucc = 0 := by
    rw [show B (Fin.last (r + 1)) j.castSucc = R j.castSucc from
      congrFun (updateRow_self (M := A) (b := R)) j.castSucc, hfinite]
  have hsign : (-1 : F) ^ ((r + 1) + (r + 1)) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  simp only [hzero, mul_zero, zero_mul, sum_const_zero, zero_add, hminor, det_transpose,
    B, updateRow_self, hlast, Fin.val_last, hsign, one_mul]

/-- The special square minor is nonsingular precisely when its nodes do not
sum to the parameter, provided that the nodes are distinct. -/
theorem det_rothLempelCheckMinor_ne_zero_iff {r : ℕ} {β : Fin (r + 1) → F}
    (hβ : Function.Injective β) (δ : F) :
    (rothLempelCheckMinor β δ).det ≠ 0 ↔ δ ≠ ∑ i, β i := by
  rw [det_rothLempelCheckMinor, mul_ne_zero_iff, sub_ne_zero]
  exact and_iff_left (Matrix.det_vandermonde_ne_zero_iff.mpr hβ)

private theorem det_rothLempelChecks_submatrix_ne_zero {ι : Type*} {r : ℕ}
    {α : ι → F} (hα : Function.Injective α) {δ : F}
    (hδ : ∀ g : Fin (r + 1) ↪ ι, δ ≠ ∑ i, α (g i))
    (e : Fin (r + 2) ↪ Option ι) : ((rothLempelChecks r α δ).submatrix id e).det ≠ 0 := by
  classical
  let A := (rothLempelChecks r α δ).submatrix id e
  by_cases he : ∃ i, e i = none
  · obtain ⟨j, hj⟩ := he
    let σ := Equiv.swap (Fin.last (r + 1)) j
    have hLast : e (σ (Fin.last (r + 1))) = none := by
      simpa only [σ, Equiv.swap_apply_left] using hj
    have hSome (i : Fin (r + 1)) : ∃ k, e (σ i.castSucc) = some k := by
      cases h : e (σ i.castSucc) with
      | none => exact (Fin.castSucc_ne_last i (σ.injective (e.injective (h.trans hLast.symm)))).elim
      | some k => exact ⟨k, rfl⟩
    choose β hβ using hSome
    have hβinj : Function.Injective β := fun i l h =>
      Fin.castSucc_injective _ (σ.injective (e.injective ((hβ i).trans
        ((congrArg some h).trans (hβ l).symm))))
    let g : Fin (r + 1) ↪ ι := ⟨β, hβinj⟩
    have hMat : A.submatrix id σ = rothLempelCheckMinor (α ∘ g) δ := by
      ext i l
      cases l using Fin.lastCases with
      | last =>
        simp only [A, rothLempelCheckMinor, Matrix.submatrix_apply, id_eq,
          Fin.lastCases_last, hLast]
        rfl
      | cast i' =>
        simp only [A, rothLempelCheckMinor, Matrix.submatrix_apply, id_eq, Fin.lastCases_castSucc,
          hβ, rothLempelChecks, Matrix.of_apply, Option.elim_some, Function.comp_apply, g,
          Function.Embedding.coeFn_mk]
    have h := (det_rothLempelCheckMinor_ne_zero_iff (hα.comp hβinj) δ).mpr (hδ g)
    change (rothLempelCheckMinor (α ∘ g) δ).det ≠ 0 at h
    rw [← hMat, Matrix.det_permute'] at h
    exact (mul_ne_zero_iff.mp h).2
  · have hSome (i : Fin (r + 2)) : ∃ k, e i = some k := by
      cases h : e i with
      | none => exact (he ⟨i, h⟩).elim
      | some k => exact ⟨k, rfl⟩
    choose β hβ using hSome
    have hβinj : Function.Injective β := fun i j h =>
      e.injective ((hβ i).trans ((congrArg some h).trans (hβ j).symm))
    have hMat : A = (Matrix.vandermonde (α ∘ β)).transpose := by
      ext i j
      simp only [A, Matrix.submatrix_apply, id_eq, hβ, rothLempelChecks, Matrix.of_apply,
        Option.elim_some, Matrix.transpose_apply, Matrix.vandermonde_apply, Function.comp_apply]
    rw [show ((rothLempelChecks r α δ).submatrix id e).det = A.det from rfl,
      hMat, det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (hα.comp hβinj)

/-- The Roth–Lempel check matrix has minimum distance at least one more than
its number of rows exactly when the parameter avoids the sums of all
`r+1` distinct finite locators [Roth2006], Problem 5.3(2). -/
theorem le_minDist_rothLempelChecks_iff {ι : Type*} [Fintype ι] [DecidableEq F] {r : ℕ}
    {α : ι → F} (hα : Function.Injective α) (hr : r + 1 ≤ Fintype.card ι) (δ : F) :
    ((r + 3 : ℕ) : ℕ∞) ≤
      minDist (parityCheckCode (rothLempelChecks r α δ) : Set (Option ι → F)) ↔
        ∀ g : Fin (r + 1) ↪ ι, δ ≠ ∑ i, α (g i) := by
  classical
  have hr' : r + 2 ≤ Fintype.card (Option ι) := by
    rw [Fintype.card_option]
    exact Nat.add_le_add_right hr 1
  rw [le_minDist_parityCheckCode_iff_det _ hr']
  refine ⟨?_, fun h => det_rothLempelChecks_submatrix_ne_zero hα h⟩
  intro h g
  let f : Fin (r + 2) → Option ι := Fin.lastCases none (some ∘ g)
  have hf : Function.Injective f := by
    intro i j hij
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · rfl
    · simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc,
        Function.comp_apply, reduceCtorEq] at hij
    · simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc,
        Function.comp_apply, reduceCtorEq] at hij
    · simp only [f, Fin.lastCases_castSucc, Function.comp_apply, Option.some.injEq] at hij
      exact congrArg Fin.castSucc (g.injective hij)
  have he := h ⟨f, hf⟩
  have heq : (rothLempelChecks r α δ).submatrix id f = rothLempelCheckMinor (α ∘ g) δ := by
    ext i j
    cases j using Fin.lastCases <;>
      simp only [rothLempelCheckMinor, rothLempelChecks, Matrix.submatrix_apply, id_eq,
        Matrix.of_apply, f, Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply,
        Option.elim_none, Option.elim_some]
  change ((rothLempelChecks r α δ).submatrix id f).det ≠ 0 at he
  rw [heq] at he
  exact (det_rothLempelCheckMinor_ne_zero_iff (hα.comp g.injective) δ).mp he

/-- The full-rank Roth–Lempel check matrix defines an MDS code exactly when no
`r+1` distinct finite locators sum to the special parameter [Roth2006], Problem 5.3(2).
The parameter range gives a positive code dimension. -/
theorem rothLempel_parameters_iff {ι : Type*} [Fintype ι] [DecidableEq F] {r : ℕ}
    {α : ι → F} (hα : Function.Injective α) (hr : r + 2 ≤ Fintype.card ι) (δ : F) :
    (Module.finrank F (parityCheckCode (rothLempelChecks r α δ)) = Fintype.card ι - (r + 1) ∧
      minDist (parityCheckCode (rothLempelChecks r α δ) : Set (Option ι → F)) =
        ((r + 3 : ℕ) : ℕ∞)) ↔
      ∀ g : Fin (r + 1) ↪ ι, δ ≠ ∑ i, α (g i) := by
  let C := parityCheckCode (rothLempelChecks r α δ)
  have hlen : Fintype.card (Option ι) ≤ Module.finrank F C + (r + 2) := by
    simpa only [Fintype.card_fin] using card_le_finrank_parityCheckCode_add (rothLempelChecks r α δ)
  have hn : Fintype.card (Option ι) = Fintype.card ι + 1 := Fintype.card_option
  have hC : C ≠ ⊥ := by
    intro h
    rw [h, finrank_bot, zero_add, hn] at hlen
    omega
  have hm := le_minDist_rothLempelChecks_iff hα (show r + 1 ≤ Fintype.card ι by omega) δ
  constructor
  · intro h
    rw [← hm, h.2]
  · intro h
    have hl := hm.mpr h
    have hdim := finrank_add_le_card_add_one hC hl
    rw [hn] at hdim hlen
    refine ⟨by change Module.finrank F C = _; omega, le_antisymm ?_ hl⟩
    by_contra! ht
    have hs : ((r + 4 : ℕ) : ℕ∞) ≤ minDist (C : Set (Option ι → F)) := by
      exact ENat.natCast_add_one_le_iff.mpr ht
    have hu := finrank_add_le_card_add_one hC hs
    rw [hn] at hu
    omega

/-- Three check rows with a finite column `(1,x,x²)` at each field element and
two extra columns `(0,1,0)` and `(0,0,1)`, in that order after the finite columns. -/
def triplyExtendedRSChecks (F : Type*) [Field F] :
    Matrix (Fin 3) (Option (Option F)) F :=
  Matrix.of fun i j => j.elim (![0, 0, 1] i) (rothLempelChecks 1 id 0 i)

private theorem det_triplyExtendedRSChecks_cols_ne_zero [CharP F 2]
    {a b c : Option (Option F)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((triplyExtendedRSChecks F).submatrix id ![a, b, c]).det ≠ 0 := by
  have sqsub (x y : F) (h : x ≠ y) : x ^ 2 - y ^ 2 ≠ 0 := by
    rw [← sub_pow_char (p := 2) x y]
    exact pow_ne_zero _ (sub_ne_zero.mpr h)
  rcases a with _ | (_ | a) <;> rcases b with _ | (_ | b) <;> rcases c with _ | (_ | c)
  all_goals try contradiction
  all_goals simp only [ne_eq, Option.some.injEq] at hab hac hbc
  all_goals rw [Matrix.det_fin_three]
  all_goals simp only [triplyExtendedRSChecks, rothLempelChecks, Matrix.submatrix_apply,
    Function.id_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Option.elim_none, Option.elim_some,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_one, pow_zero, Nat.reduceEqDiff, ite_true,
    ite_false, Nat.reduceAdd, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
    sub_zero, zero_sub, neg_add_eq_sub]
  all_goals try
    first
    | exact one_ne_zero
    | exact neg_ne_zero.mpr one_ne_zero
    | exact sub_ne_zero.mpr hac
    | exact sub_ne_zero.mpr (Ne.symm hab)
    | exact sub_ne_zero.mpr (Ne.symm hbc)
    | exact sqsub _ _ hab
    | exact sqsub _ _ hbc
    | exact sqsub _ _ (Ne.symm hac)
  convert mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hab)) (sub_ne_zero.mpr (Ne.symm hac)))
    (sub_ne_zero.mpr (Ne.symm hbc)) using 1
  ring

/-- Over an even finite field, the triply extended code has length `q+2`,
dimension `q-1`, and distance four [Roth2006], Problem 5.3(5). -/
theorem triplyExtendedRS_parameters [CharP F 2] [Fintype F] [DecidableEq F] :
    Module.finrank F (parityCheckCode (triplyExtendedRSChecks F)) = Fintype.card F - 1 ∧
      minDist (parityCheckCode (triplyExtendedRSChecks F) : Set (Option (Option F) → F)) =
        (4 : ℕ∞) := by
  let C := parityCheckCode (triplyExtendedRSChecks F)
  have hlen : Fintype.card (Option (Option F)) = Fintype.card F + 2 := by
    rw [Fintype.card_option, Fintype.card_option]
  have hq := Fintype.one_lt_card (α := F)
  have hdim : Fintype.card F + 2 ≤ Module.finrank F C + 3 := by
    simpa only [hlen, Fintype.card_fin] using card_le_finrank_parityCheckCode_add
      (triplyExtendedRSChecks F)
  have hC : C ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim
    omega
  have hdist : ((4 : ℕ) : ℕ∞) ≤ minDist (C : Set (Option (Option F) → F)) := by
    apply (le_minDist_parityCheckCode_iff_det (triplyExtendedRSChecks F)
      (show 3 ≤ Fintype.card (Option (Option F)) by rw [hlen]; omega)).mpr
    intro e
    have he : (e : Fin 3 → Option (Option F)) = ![e 0, e 1, e 2] := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact det_triplyExtendedRSChecks_cols_ne_zero
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  have hSingleton := finrank_add_le_card_add_one hC hdist
  rw [hlen] at hSingleton
  refine ⟨by change Module.finrank F C = _; omega, le_antisymm ?_ hdist⟩
  by_contra! ht
  have hs : ((5 : ℕ) : ℕ∞) ≤ minDist (C : Set (Option (Option F) → F)) :=
    ENat.natCast_add_one_le_iff.mpr ht
  have hu := finrank_add_le_card_add_one hC hs
  rw [hlen] at hu
  omega

end Cslib.Code
