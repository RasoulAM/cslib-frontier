/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.AlternantCode
import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS
import CslibFrontier.Foundations.Algebra.Polynomial.Div

/-!
# Polynomial residue checks for GRS and alternant codes

The divided differences of a polynomial at the locators give polynomial-valued
syndromes. Their coefficients are triangular combinations of the usual
Vandermonde syndromes with a nonzero diagonal.

* `Cslib.Code.mem_grsParityCheck_iff_residueCheck_eq_zero` identifies the two checks.
* `Cslib.Code.mem_alternantCode_iff_residueCheck_eq_zero` specializes to the subfield.
* `Cslib.Code.dvd_sub_mul_grsResidueColumn` identifies the modular inverses.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 5.11, pp. 169–171][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial

variable {F ι : Type*} [Field F] [Fintype ι]

/-- There is a constant term avoiding roots at any list shorter than the field.
Applied to a polynomial with zero constant term, this is [Roth2006], Problem 5.11(1). -/
theorem exists_constant_eval_ne_zero [Fintype F] (p : F[X]) (α : ι → F)
    (hn : Fintype.card ι < Fintype.card F) :
    ∃ b : F, ∀ i, (p + C b).eval (α i) ≠ 0 := by
  classical
  obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card (s := univ.image fun i => -p.eval (α i))
    (t := univ) (card_image_le.trans_lt (by simpa only [card_univ] using hn))
  refine ⟨b, fun i hi => hb (mem_image.mpr ⟨i, mem_univ _, ?_⟩)⟩
  rw [eval_add, eval_C] at hi
  exact (eq_neg_of_add_eq_zero_right hi).symm

/-- The polynomial check column at a finite locator. Its negative inverts
`X - C a` modulo `f` when `f.eval a ≠ 0`. -/
noncomputable def grsResidueColumn (f : F[X]) (a : F) : F[X] :=
  C (f.eval a)⁻¹ * (f /ₘ (X - C a))

/-- The sum of residue check columns weighted by the received word. -/
noncomputable def grsResidueCheck (f : F[X]) (α w : ι → F) : F[X] :=
  ∑ i, C (w i) * grsResidueColumn f (α i)

/-- In the residue field polynomial presentation, the negative check column
is the inverse of the linear factor [Roth2006], Problem 5.11(3). -/
theorem dvd_sub_mul_grsResidueColumn (f : F[X]) {a : F} (ha : f.eval a ≠ 0) :
    f ∣ (X - C a) * (-grsResidueColumn f a) - 1 := by
  simpa only [grsResidueColumn, neg_mul] using
    Cslib.ForMathlib.Polynomial.dvd_mul_X_sub_C_inv_sub_one f ha

private theorem coeff_grsResidueCheck (f : F[X]) (α w : ι → F) (n : ℕ) :
    (grsResidueCheck f α w).coeff n =
      ∑ j ∈ Icc (n + 1) f.natDegree, f.coeff j *
        (∑ i, w i * (f.eval (α i))⁻¹ * α i ^ (j - (n + 1))) := by
  simp only [grsResidueCheck, grsResidueColumn, finsetSum_coeff, coeff_C_mul,
    coeff_divByMonic_X_sub_C, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  exact sum_congr rfl fun i _ => by ring

/-- The normalized polynomial residue sum is zero exactly when the ordinary
GRS syndromes with multipliers `1 / f.eval (α i)` vanish
[Roth2006], Problem 5.11(4), with inverse-evaluation multipliers. -/
theorem mem_grsParityCheck_iff_residueCheck_eq_zero (f : F[X]) (α w : ι → F) :
    w ∈ parityCheckCode (grsParityCheck α (fun i => (f.eval (α i))⁻¹) f.natDegree) ↔
      grsResidueCheck f α w = 0 := by
  rw [mem_parityCheckCode_grsParityCheck]
  simp only [Pi.mul_apply]
  constructor
  · intro h
    ext n
    simp only [coeff_zero, coeff_grsResidueCheck]
    refine sum_eq_zero fun j hj => ?_
    obtain ⟨_, htop⟩ := mem_Icc.mp hj
    rw [h _ (by omega), mul_zero]
  · intro h j hj
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      let n := f.natDegree - (j + 1)
      have ht : f.natDegree ∈ Icc (n + 1) f.natDegree := mem_Icc.mpr ⟨by dsimp [n]; omega, le_rfl⟩
      have hc := congrArg (fun p : F[X] => p.coeff n) h
      simp only [coeff_grsResidueCheck, coeff_zero] at hc
      rw [← sum_erase_add _ _ ht] at hc
      have hz : (∑ l ∈ (Icc (n + 1) f.natDegree).erase f.natDegree, f.coeff l *
          (∑ i, w i * (f.eval (α i))⁻¹ * α i ^ (l - (n + 1)))) = 0 := by
        refine sum_eq_zero fun l hl => ?_
        obtain ⟨hlo, hhi⟩ := mem_Icc.mp (mem_erase.mp hl).2
        have hlt := lt_of_le_of_ne hhi (mem_erase.mp hl).1
        rw [ih _ (by dsimp [n]; omega) (by dsimp [n]; omega), mul_zero]
      rw [hz, zero_add, show f.natDegree - (n + 1) = j by dsimp [n]; omega] at hc
      exact (mul_eq_zero.mp hc).resolve_left (leadingCoeff_ne_zero.mpr fun hz => by
        rw [hz, natDegree_zero] at hj
        exact Nat.not_lt_zero j hj)

/-- Arbitrary check multipliers are obtained by weighting the residue columns
by the corresponding evaluation of `f` [Roth2006], Problem 5.11(4). -/
theorem mem_grsParityCheck_iff_weighted_residueCheck_eq_zero (f : F[X]) (α v w : ι → F)
    (hf : ∀ i, f.eval (α i) ≠ 0) :
    w ∈ parityCheckCode (grsParityCheck α v f.natDegree) ↔
      grsResidueCheck f α (fun i => w i * v i * f.eval (α i)) = 0 := by
  rw [← mem_grsParityCheck_iff_residueCheck_eq_zero,
    mem_parityCheckCode_grsParityCheck, mem_parityCheckCode_grsParityCheck]
  simp only [Pi.mul_apply, mul_assoc (w _ * v _), mul_inv_cancel₀ (hf _), mul_one]

/-- The weighted polynomial residue check can equivalently be tested modulo
`f` [Roth2006], Problem 5.11(5). Its degree is already below that of `f`. -/
theorem mem_grsParityCheck_iff_dvd_weighted_residueCheck (f : F[X]) (α v w : ι → F)
    (hf : ∀ i, f.eval (α i) ≠ 0) :
    w ∈ parityCheckCode (grsParityCheck α v f.natDegree) ↔
      f ∣ grsResidueCheck f α (fun i => w i * v i * f.eval (α i)) := by
  rw [mem_grsParityCheck_iff_weighted_residueCheck_eq_zero f α v w hf]
  let p := grsResidueCheck f α (fun i => w i * v i * f.eval (α i))
  change p = 0 ↔ f ∣ p
  refine ⟨fun hp => hp ▸ dvd_zero f, fun h => ?_⟩
  by_contra hne
  have hdeg := natDegree_le_of_dvd h hne
  have hc := coeff_grsResidueCheck f α (fun i => w i * v i * f.eval (α i)) p.natDegree
  rw [Icc_eq_empty (by omega : ¬ p.natDegree + 1 ≤ f.natDegree), sum_empty] at hc
  exact leadingCoeff_ne_zero.mpr hne hc

/-- With the barycentric check weights divided by the evaluations of `f`, a
word belongs to the GRS code iff its interpolating polynomial is divisible by
`f` [Roth2006], Problem 5.11(7). -/
theorem mem_grsParityCheck_iff_dvd_interpolate {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (f : F[X])
    (hf : ∀ i, f.eval (α i) ≠ 0) (w : Fin n → F) :
    w ∈ parityCheckCode (grsParityCheck α
      (fun i => Lagrange.nodalWeight univ α i / f.eval (α i)) f.natDegree) ↔
      f ∣ Lagrange.interpolate univ α w := by
  let v (i : Fin n) := Lagrange.nodalWeight univ α i / f.eval (α i)
  have hweight (i : Fin n) := Lagrange.nodalWeight_ne_zero hα.injOn (mem_univ i)
  have hv (i : Fin n) : v i ≠ 0 := div_ne_zero (hweight i) (hf i)
  by_cases hn : n ≤ f.natDegree
  · change w ∈ parityCheckCode (grsParityCheck α v f.natDegree) ↔ _
    rw [parityCheckCode_grsParityCheck_eq_bot hα hv hn, Submodule.mem_bot]
    constructor
    · rintro rfl
      exact (map_zero (Lagrange.interpolate univ α)).symm ▸ dvd_zero f
    · intro hdvd
      have hz : Lagrange.interpolate univ α w = 0 := by
        by_contra hp
        have hdeg := Lagrange.degree_interpolate_lt (s := univ) w hα.injOn
        rw [degree_eq_natDegree hp, card_univ, Fintype.card_fin] at hdeg
        exact (hn.trans (natDegree_le_of_dvd hdvd hp)).not_gt (by exact_mod_cast hdeg)
      funext i
      simpa only [hz, eval_zero, Pi.zero_apply] using
        (Lagrange.eval_interpolate_at_node w hα.injOn (mem_univ i)).symm
  have h0 : f ≠ 0 := by
    intro h
    let i : Fin n := ⟨0, by omega⟩
    exact hf i ((congrArg (eval (α i)) h).trans eval_zero)
  have hCheck := parityCheckCode_grsParityCheck (k := n - f.natDegree) (Nat.sub_le _ _)
    hα hv
  rw [Nat.sub_sub_self (by omega : f.natDegree ≤ n)] at hCheck
  change w ∈ parityCheckCode (grsParityCheck α v f.natDegree) ↔ _
  rw [hCheck, mem_generalizedReedSolomon]
  have hScale (i : Fin n) : Lagrange.nodalWeight univ α i / v i = f.eval (α i) := by
    dsimp only [v]
    field_simp [hweight i]
  simp only [hScale]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hu
    have hdeg : (f * p).degree < (univ : Finset (Fin n)).card := by
      rw [card_univ, Fintype.card_fin]
      rcases eq_or_ne p 0 with rfl | hp0
      · rw [mul_zero, degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [degree_mul, degree_eq_natDegree h0, degree_eq_natDegree hp0]
        have hp' := (natDegree_lt_iff_degree_lt hp0).mpr hp
        exact_mod_cast (by omega : f.natDegree + p.natDegree < n)
    exact ⟨p, (Lagrange.eq_interpolate_of_eval_eq _ hα.injOn hdeg
      (fun i _ => eval_mul)).symm⟩
  · rintro ⟨p, hp⟩
    have hdeg : p.degree < n - f.natDegree := by
      rcases eq_or_ne p 0 with rfl | hp0
      · rw [degree_zero]
        exact WithBot.bot_lt_coe _
      have h := Lagrange.degree_interpolate_lt (s := univ) w hα.injOn
      rw [hp, degree_mul, degree_eq_natDegree h0, degree_eq_natDegree hp0, card_univ,
        Fintype.card_fin] at h
      have hd : f.natDegree + p.natDegree < n := by exact_mod_cast h
      exact (natDegree_lt_iff_degree_lt hp0).mp (by omega)
    refine ⟨_, eval_mem_reedSolomon α hdeg, funext fun i => ?_⟩
    have hw := Lagrange.eval_interpolate_at_node w hα.injOn (mem_univ i)
    rw [hp, eval_mul] at hw
    exact hw

/-- For inverse-evaluation check multipliers, a word belongs to the code iff
`f` divides the sum of its symbols times the corresponding nodal products with
one factor omitted [Roth2006], Problem 5.11(6). -/
theorem mem_grsParityCheck_iff_dvd_sum_nodal_erase {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (f : F[X])
    (hf : ∀ i, f.eval (α i) ≠ 0) (w : Fin n → F) :
    w ∈ parityCheckCode (grsParityCheck α (fun i => (f.eval (α i))⁻¹) f.natDegree) ↔
      f ∣ ∑ i, C (w i) * Lagrange.nodal (univ.erase i) α := by
  classical
  let w' (i : Fin n) := w i / Lagrange.nodalWeight univ α i
  have hww (i : Fin n) := Lagrange.nodalWeight_ne_zero hα.injOn (mem_univ i)
  have hEq : Lagrange.interpolate univ α w' =
      ∑ i, C (w i) * Lagrange.nodal (univ.erase i) α := by
    rw [Lagrange.interpolate_apply]
    refine sum_congr rfl fun i hi => ?_
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi, ← Lagrange.nodal_erase_eq_nodal_div hi,
      ← mul_assoc, ← C_mul, show w' i * Lagrange.nodalWeight univ α i = w i from
        div_mul_cancel₀ _ (hww i)]
  rw [← hEq, ← mem_grsParityCheck_iff_dvd_interpolate hα f hf,
    mem_parityCheckCode_grsParityCheck, mem_parityCheckCode_grsParityCheck]
  simp only [Pi.mul_apply]
  refine forall_congr' fun j => forall_congr' fun _ => Eq.congr_left (sum_congr rfl fun i _ => ?_)
  change w i * (f.eval (α i))⁻¹ * α i ^ j =
    (w i / Lagrange.nodalWeight univ α i) *
      (Lagrange.nodalWeight univ α i / f.eval (α i)) * α i ^ j
  field_simp [hww i, hf i]

variable {E : Type*} [Field E] [Algebra F E]

/-- Restricting the weighted residue check to base-field words gives the
alternant version of [Roth2006], Problem 5.11. -/
theorem mem_alternantCode_iff_residueCheck_eq_zero (f : E[X]) (α : ι → E) (w : ι → F) :
    w ∈ alternantCode F α (fun i => (f.eval (α i))⁻¹) (f.natDegree + 1) ↔
      grsResidueCheck f α (fun i => algebraMap F E (w i)) = 0 := by
  rw [alternantCode, Nat.add_sub_cancel_right, mem_subfieldSubcode,
    mem_grsParityCheck_iff_residueCheck_eq_zero]

end Cslib.Code
