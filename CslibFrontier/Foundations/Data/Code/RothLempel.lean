/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ParityCheckMinors
public import Mathlib.LinearAlgebra.Vandermonde
import CslibFrontier.Foundations.Data.Code.ExtendedGeneralizedReedSolomon
import CslibFrontier.Foundations.Data.Hamming

/-!
# Roth–Lempel codes

The last column of the Roth–Lempel check matrix is supported on the last two rows.
Replacing the final row by the coefficients of the nodal polynomial times the old
rows kills the finite columns and leaves the determinant unchanged. The determinant decides when
the code is MDS. Without its last row the matrix gives the checks of a doubly extended
Reed–Solomon code, which settles the remaining distances.

## Main results

* `Cslib.Code.det_rothLempelCheckMinor`: the determinant factors as the Vandermonde
  determinant times the difference between the special parameter and the sum of the nodes.
* `Cslib.Code.det_rothLempelCheckMinor_ne_zero_iff`: for distinct nodes, the
  difference is exactly the test for nonsingularity.
* `Cslib.Code.rothLempel_parameters_iff`, `Cslib.Code.rothLempelInfinity_parameters_iff`: the code
  is MDS exactly when no `r + 1` distinct locators sum to the parameter, also after the column
  `(0, …, 0, 1)` is appended.
* `Cslib.Code.minDist_rothLempelChecks_of_eq_sum`: if some do, the code without that column has
  minimum distance equal to the number of checks.
* `Cslib.Code.triplyExtendedRS_parameters`: the triply extended code over an even field.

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

/-- All rows but the last are the checks of a doubly extended Reed–Solomon code. -/
private theorem le_hammingNorm_of_rothLempelChecks_castSucc {ι : Type*} [Fintype ι]
    [DecidableEq F] {r : ℕ} {α : ι → F} (hα : Function.Injective α) {δ : F} {x : Option ι → F}
    (hx : ∀ i : Fin (r + 1), rothLempelChecks r α δ i.castSucc ⬝ᵥ x = 0) (hx0 : x ≠ 0) :
    r + 2 ≤ hammingNorm x := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card ι) ≃ ι) := ⟨(Fintype.equivFin ι).symm⟩
  obtain ⟨e', he'⟩ : ∃ e' : Option (Fin (Fintype.card ι)) ≃ Option ι, ∀ j, e' j = j.map e :=
    ⟨Equiv.optionCongr e, fun _ => rfl⟩
  have hmem : x ∘ e' ∈ parityCheckCode (grsParityCheckAtInfinity (α ∘ e) 1 (r + 1)) := by
    refine mem_parityCheckCode_iff_forall_dotProduct.mpr fun i => ?_
    rw [← hx i, dotProduct, dotProduct, ← e'.sum_comp]
    refine sum_congr rfl fun j _ => ?_
    cases j <;> simp [he', rothLempelChecks, i.isLt.ne, eq_comm]
  have hne : x ∘ e' ≠ 0 := fun h0 => hx0 (e'.surjective.injective_comp_right h0)
  have hd := le_minDist_parityCheckCode_grsParityCheckAtInfinity (r := r + 1)
    (v := 1) (hα.comp e.injective) fun _ => one_ne_zero
  have h := (le_minDist_iff_hammingNorm _).mp hd _ hmem hne
  rw [Cslib.ForMathlib.hammingNorm_comp_equiv] at h
  exact Nat.cast_le.mp h

/-- The Roth–Lempel check matrix has minimum distance at least one more than
its number of rows exactly when the parameter avoids the sums of all
`r+1` distinct finite locators [Roth2006], Problem 5.3(2). -/
theorem le_minDist_rothLempelChecks_iff {ι : Type*} [Fintype ι] [DecidableEq F] {r : ℕ}
    {α : ι → F} (hα : Function.Injective α) (δ : F) :
    ((r + 3 : ℕ) : ℕ∞) ≤
      minDist (parityCheckCode (rothLempelChecks r α δ) : Set (Option ι → F)) ↔
        ∀ g : Fin (r + 1) ↪ ι, δ ≠ ∑ i, α (g i) := by
  classical
  by_cases hr : r + 1 ≤ Fintype.card ι
  swap
  · refine iff_of_true ((le_minDist_iff_hammingNorm _).mpr fun x hx hx0 => ?_) fun g => ?_
    · have h := le_hammingNorm_of_rothLempelChecks_castSucc hα
        (fun i => mem_parityCheckCode_iff_forall_dotProduct.mp hx i.castSucc) hx0
      have hn := h.trans hammingNorm_le_card_fintype
      rw [Fintype.card_option] at hn
      omega
    · exact absurd (by simpa using Fintype.card_le_of_embedding g) hr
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
  rw [← le_minDist_rothLempelChecks_iff hα δ]
  refine ⟨fun h => h.2.ge, fun h => ?_⟩
  have hn : Fintype.card (Option ι) = Fintype.card ι + 1 := Fintype.card_option
  have hp := finrank_minDist_parityCheckCode_of_le _ (by omega) h
  exact ⟨by omega, hp.2⟩

/-- The Roth–Lempel check matrix with the column `(0, …, 0, 1)` appended at `none`. -/
def rothLempelInfinityChecks {ι : Type*} (r : ℕ) (α : ι → F) (δ : F) :
    Matrix (Fin (r + 2)) (Option (Option ι)) F :=
  Matrix.of fun i j => j.elim (if (i : ℕ) = r + 1 then 1 else 0) (rothLempelChecks r α δ i)

/-- When some `r + 1` distinct locators sum to the parameter, so that the code is not MDS,
its minimum distance is exactly its number of checks [Roth2006], Problem 5.3(4). -/
theorem minDist_rothLempelChecks_of_eq_sum {ι : Type*} [Fintype ι] [DecidableEq F] {r : ℕ}
    {α : ι → F} (hα : Function.Injective α) {δ : F} (g : Fin (r + 1) ↪ ι)
    (hδ : δ = ∑ i, α (g i)) :
    minDist (parityCheckCode (rothLempelChecks r α δ) : Set (Option ι → F)) =
      ((r + 2 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ((le_minDist_iff_hammingNorm _).mpr fun x hx hx0 =>
    Nat.cast_le.mpr <| le_hammingNorm_of_rothLempelChecks_castSucc hα
      (fun i => mem_parityCheckCode_iff_forall_dotProduct.mp hx i.castSucc) hx0)
  by_contra! h
  exact (le_minDist_rothLempelChecks_iff hα δ).mp (ENat.natCast_add_one_le_iff.mpr h) g hδ

/-- Appending the infinity column does not change the subset-sum criterion for the distance. -/
private theorem le_minDist_rothLempelInfinityChecks_iff {ι : Type*} [Fintype ι] [DecidableEq F]
    {r : ℕ} {α : ι → F} (hα : Function.Injective α) (δ : F) :
    ((r + 3 : ℕ) : ℕ∞) ≤
      minDist (parityCheckCode (rothLempelInfinityChecks r α δ) :
        Set (Option (Option ι) → F)) ↔
      ∀ g : Fin (r + 1) ↪ ι, δ ≠ ∑ i, α (g i) := by
  classical
  rw [← le_minDist_rothLempelChecks_iff hα δ, le_minDist_iff_hammingNorm,
    le_minDist_iff_hammingNorm]
  have hrow (i : Fin (r + 2)) (x : Option (Option ι) → F) :
      rothLempelInfinityChecks r α δ i ⬝ᵥ x =
        (if (i : ℕ) = r + 1 then 1 else 0) * x none +
          rothLempelChecks r α δ i ⬝ᵥ (x ∘ some) := by
    simp [dotProduct, Fintype.sum_option, rothLempelInfinityChecks]
  have hnorm (x : Option (Option ι) → F) :
      hammingNorm x = (if x none = 0 then 0 else 1) + hammingNorm (x ∘ some) := by
    simp [hammingNorm, card_filter, Fintype.sum_option]
  constructor
  · intro h x hx hx0
    have := h (fun j => j.elim 0 x) (mem_parityCheckCode_iff_forall_dotProduct.mpr fun i => by
      rw [hrow]
      simpa [Function.comp_def] using mem_parityCheckCode_iff_forall_dotProduct.mp hx i)
      fun h0 => hx0 (funext fun j => congrFun h0 (some j))
    rw [hnorm] at this
    simpa [Function.comp_def] using this
  · intro h x hx hx0
    have hc := mem_parityCheckCode_iff_forall_dotProduct.mp hx
    simp only [hrow] at hc
    by_cases hn : x none = 0
    · rw [hnorm, ite_eq_left hn, zero_add]
      refine h _ (mem_parityCheckCode_iff_forall_dotProduct.mpr fun i => ?_) fun h0 => hx0 ?_
      · simpa [hn] using hc i
      · funext j
        cases j with
        | none => exact hn
        | some j => exact congrFun h0 j
    · have hs : x ∘ some ≠ 0 := fun h0 => hn (by simpa [h0] using hc (Fin.last (r + 1)))
      have hrows (i : Fin (r + 1)) : rothLempelChecks r α δ i.castSucc ⬝ᵥ (x ∘ some) = 0 := by
        have hi := hc i.castSucc
        rwa [Fin.val_castSucc, ite_eq_right i.isLt.ne, zero_mul, zero_add] at hi
      have := le_hammingNorm_of_rothLempelChecks_castSucc hα hrows hs
      rw [hnorm, ite_eq_right hn]
      exact_mod_cast (by omega : r + 3 ≤ 1 + hammingNorm (x ∘ some))

/-- With the infinity column appended, the code is MDS exactly when no `r + 1` distinct
finite locators sum to the parameter [Roth2006], Problem 5.3(3). -/
theorem rothLempelInfinity_parameters_iff {ι : Type*} [Fintype ι] [DecidableEq F] {r : ℕ}
    {α : ι → F} (hα : Function.Injective α) (hr : r + 1 ≤ Fintype.card ι) (δ : F) :
    (Module.finrank F (parityCheckCode (rothLempelInfinityChecks r α δ)) = Fintype.card ι - r ∧
      minDist (parityCheckCode (rothLempelInfinityChecks r α δ) :
        Set (Option (Option ι) → F)) = ((r + 3 : ℕ) : ℕ∞)) ↔
      ∀ g : Fin (r + 1) ↪ ι, δ ≠ ∑ i, α (g i) := by
  rw [← le_minDist_rothLempelInfinityChecks_iff hα δ]
  refine ⟨fun h => h.2.ge, fun h => ?_⟩
  have hn : Fintype.card (Option (Option ι)) = Fintype.card ι + 2 := by
    rw [Fintype.card_option, Fintype.card_option]
  have hp := finrank_minDist_parityCheckCode_of_le _ (by omega) h
  exact ⟨by omega, hp.2⟩

/-- Over an even finite field, appending the columns `(0,1,0)` and `(0,0,1)` to the columns
`(1,x,x²)` gives the check matrix of a code of length `q+2`, dimension `q-1`, and distance four
[Roth2006], Problem 5.3(5). -/
theorem triplyExtendedRS_parameters [CharP F 2] [Fintype F] [DecidableEq F] :
    Module.finrank F (parityCheckCode (rothLempelInfinityChecks 1 (id : F → F) 0)) =
        Fintype.card F - 1 ∧
      minDist (parityCheckCode (rothLempelInfinityChecks 1 (id : F → F) 0) :
        Set (Option (Option F) → F)) = (4 : ℕ∞) := by
  refine (rothLempelInfinity_parameters_iff Function.injective_id Fintype.one_lt_card 0).mpr
    fun g h => g.injective.ne (zero_ne_one : (0 : Fin 2) ≠ 1) ?_
  rw [Fin.sum_univ_two] at h
  exact CharTwo.add_eq_zero.mp h.symm
end Cslib.Code
