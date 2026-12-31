/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Euclid
public import CslibFrontier.Foundations.Data.Code.GRSResidueChecks
import Mathlib.Tactic.LinearCombination

/-!
# Decoding generalized Reed–Solomon codes modulo a polynomial

The checks of a generalized Reed–Solomon code can be written modulo any polynomial `f` that is
nonzero at the locators and has degree equal to the number of checks. The received word then has a
key equation modulo `f`, which Euclid's algorithm solves. No inverse of a locator is needed, so a
zero locator is allowed. The choice `f = X ^ r` returns the negated usual syndrome in reverse order.

## Main definitions

* `Cslib.Code.grsResidueSyndrome`: the syndrome polynomial modulo `f`.
* `Cslib.Code.grsResidueEvaluator`: the evaluator that belongs to the monic error locator.

## Main results

* `Cslib.Code.grsResidue_key`: the key equation modulo `f`.
* `Cslib.Code.isCoprime_grsResidueEvaluator`, `Cslib.Code.degree_grsResidueEvaluator_lt`: the pair
  is coprime, and the evaluator has lower degree.
* `Cslib.Code.grsResidue_euclid`: Euclid's algorithm finds the locator and the evaluator.
* `Cslib.Code.eval_grsResidueEvaluator`: the error values.
* `Cslib.Code.coeff_grsResidueSyndrome_X_pow`: the case `f = X ^ r`.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Problem 6.12, pp. 208–209.
-/

public section

namespace Cslib.Code

open Polynomial Finset PolynomialEuclid

variable {F ι : Type*} [Field F] [Fintype ι] {α v c e : ι → F} {f : F[X]}

/-- The polynomial `Z_f` of [Roth2006], Problem 6.12, p. 209, for the received word `y`. -/
@[expose] noncomputable def grsResidueSyndrome (f : F[X]) (α v y : ι → F) : F[X] :=
  -grsResidueCheck f α fun i => y i * v i * f.eval (α i)

/-- The polynomial `L` of [Roth2006], Problem 6.12(2), p. 209, for errors `e` located in `J`. -/
@[expose] noncomputable def grsResidueEvaluator [DecidableEq ι] (f : F[X]) (α v e : ι → F)
    (J : Finset ι) : F[X] :=
  ∑ i ∈ J, C (e i * v i * f.eval (α i)) * Lagrange.nodal (J.erase i) α

/-- A codeword does not change `Z_f`, so it depends only on the error word. -/
theorem grsResidueSyndrome_add (hf : ∀ i, f.eval (α i) ≠ 0)
    (hc : c ∈ parityCheckCode (grsParityCheck α v f.natDegree)) :
    grsResidueSyndrome f α v (c + e) = grsResidueSyndrome f α v e := by
  have h := (mem_grsParityCheck_iff_weighted_residueCheck_eq_zero f α v c hf).mp hc
  rw [grsResidueSyndrome, grsResidueSyndrome, neg_inj]
  refine Eq.trans ?_ (zero_add _)
  rw [← h]
  simp only [grsResidueCheck, Pi.add_apply, add_mul, map_add, sum_add_distrib]

/-- [Roth2006], Problem 6.12, p. 209. `Z_f` has degree below that of `f`. -/
theorem degree_grsResidueSyndrome_lt (hf : f ≠ 0) (y : ι → F) :
    (grsResidueSyndrome f α v y).degree < f.degree := by
  rw [grsResidueSyndrome, degree_neg, grsResidueCheck]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff
    (bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hf))).mpr fun i _ => ?_)
  rw [grsResidueColumn, ← mul_assoc, ← C_mul]
  rw [← smul_eq_C_mul]
  refine (degree_smul_le _ _).trans_lt ?_
  exact degree_divByMonic_lt _ (X - C (α i)) hf (by rw [degree_X_sub_C]; exact one_pos)

/-- [Roth2006], Problem 6.12(2)(c), p. 209. The key equation modulo `f`. The locator is the monic
polynomial whose roots are the error locations. -/
theorem grsResidue_key [DecidableEq ι] {J : Finset ι}
    (hJ : ∀ i, e i ≠ 0 → i ∈ J) :
    f ∣ Lagrange.nodal J α * grsResidueSyndrome f α v e - grsResidueEvaluator f α v e J := by
  have hs : grsResidueSyndrome f α v e =
      ∑ i ∈ J, C (e i * v i * f.eval (α i)) * -grsResidueColumn f (α i) := by
    rw [grsResidueSyndrome, grsResidueCheck, ← sum_neg_distrib]
    refine (sum_subset (subset_univ J) fun i _ hi => ?_).symm.trans ?_
    · simp [not_not.mp (mt (hJ i) hi)]
    · simp only [mul_neg]
  rw [hs, grsResidueEvaluator, mul_sum, ← sum_sub_distrib]
  refine dvd_sum fun i hi => ?_
  by_cases h0 : f.eval (α i) = 0
  · simp [h0]
  obtain ⟨q, hq⟩ := dvd_sub_mul_grsResidueColumn f h0
  refine ⟨C (e i * v i * f.eval (α i)) * Lagrange.nodal (J.erase i) α * q, ?_⟩
  rw [Lagrange.nodal_eq_mul_nodal_erase hi]
  linear_combination C (e i * v i * f.eval (α i)) * Lagrange.nodal (J.erase i) α * hq

omit [Fintype ι] in
/-- [Roth2006], Problem 6.12(4), p. 209, before division. The evaluator and the derivative of the
locator give the error values. -/
theorem eval_grsResidueEvaluator [DecidableEq ι] {J : Finset ι} {i : ι} (hi : i ∈ J) :
    (grsResidueEvaluator f α v e J).eval (α i) =
      e i * v i * f.eval (α i) * (Lagrange.nodal J α).derivative.eval (α i) := by
  rw [Lagrange.eval_nodal_derivative_eval_node_eq hi, grsResidueEvaluator, eval_finsetSum,
    sum_eq_single i]
  · rw [eval_mul, eval_C]
  · intro j _ hj
    rw [eval_mul, Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨hj.symm, hi⟩), mul_zero]
  · exact fun h => (h hi).elim

omit [Fintype ι] in
/-- [Roth2006], Problem 6.12(2)(a), p. 209. The locator and the evaluator of the errors are
coprime. -/
theorem isCoprime_grsResidueEvaluator [DecidableEq ι] {J : Finset ι} (hα : Set.InjOn α J)
    (hf : ∀ i ∈ J, f.eval (α i) ≠ 0) (he : ∀ i ∈ J, e i ≠ 0) (hv : ∀ i ∈ J, v i ≠ 0) :
    IsCoprime (Lagrange.nodal J α) (grsResidueEvaluator f α v e J) := by
  refine IsCoprime.prod_left fun i hi => ?_
  refine (irreducible_X_sub_C (α i)).coprime_iff_not_dvd.mpr fun h => ?_
  rw [dvd_iff_isRoot, IsRoot, eval_grsResidueEvaluator hi] at h
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (he i hi) (hv i hi)) (hf i hi)) ?_ h
  rw [Lagrange.eval_nodal_derivative_eval_node_eq hi, Lagrange.eval_nodal, prod_ne_zero_iff]
  exact fun j hj => sub_ne_zero.mpr
    (hα.ne hi (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)

omit [Fintype ι] in
/-- [Roth2006], Problem 6.12(2)(b), p. 209. The evaluator has lower degree than the locator. -/
theorem degree_grsResidueEvaluator_lt [DecidableEq ι] (f : F[X]) (α v e : ι → F) (J : Finset ι) :
    (grsResidueEvaluator f α v e J).degree < (Lagrange.nodal J α).degree := by
  rw [Lagrange.degree_nodal, grsResidueEvaluator]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
    fun i hi => ?_)
  rw [← smul_eq_C_mul]
  refine (degree_smul_le _ _).trans_lt ?_
  rw [Lagrange.degree_nodal]
  exact_mod_cast card_erase_lt_of_mem hi

/-- [Roth2006], Problem 6.12(3), p. 209. Euclid's algorithm on `f` and `Z_f` returns the locator
and the evaluator up to a common nonzero scalar. -/
theorem grsResidue_euclid [DecidableEq ι] {J : Finset ι} (hα : Set.InjOn α J)
    (hf : ∀ i, f.eval (α i) ≠ 0) (hc : c ∈ parityCheckCode (grsParityCheck α v f.natDegree))
    (hJ : ∀ i, i ∈ J ↔ e i ≠ 0) (hv : ∀ i ∈ J, v i ≠ 0) (hr : 2 * J.card ≤ f.natDegree) :
    let Z := grsResidueSyndrome f α v (c + e)
    let z := row f Z (stopIndex f Z ((f.natDegree + 1) / 2) + 1)
    ∃ a : F, a ≠ 0 ∧ Lagrange.nodal J α = C a * z.t ∧
      grsResidueEvaluator f α v e J = C a * z.r := by
  intro Z z
  rcases eq_or_ne f 0 with rfl | hf0
  · have : IsEmpty ι := ⟨fun i => hf i eval_zero⟩
    have hs (k : ℕ) : stopIndex (0 : F[X]) Z k = 0 :=
      Nat.le_zero.mp (by simpa using stopIndex_le (0 : F[X]) Z k)
    have hz : z = ⟨Z, 0, 1⟩ := by
      simp only [z, hs, zero_add]
      rw [row]
    exact ⟨1, one_ne_zero, by simp [hz, J.eq_empty_of_isEmpty],
      by simp [hz, Z, J.eq_empty_of_isEmpty, grsResidueEvaluator, grsResidueSyndrome,
        grsResidueCheck]⟩
  refine approximation_at_half (degree_grsResidueSyndrome_lt hf0 _)
    (isCoprime_grsResidueEvaluator hα (fun i _ => hf i) (fun i => (hJ i).mp) hv) ?_ ?_ ?_
  · dsimp only [Z]
    rw [grsResidueSyndrome_add hf hc]
    exact grsResidue_key fun i => (hJ i).mpr
  · rw [Lagrange.natDegree_nodal]
    omega
  · refine (degree_grsResidueEvaluator_lt f α v e J).trans_le ?_
    rw [Lagrange.degree_nodal]
    exact_mod_cast (by omega : J.card ≤ (f.natDegree + 1) / 2)

/-- [Roth2006], Problem 6.12(5), p. 209. For `f = X ^ r` the coefficients of `Z_f` are the negated
syndrome entries in reverse order. -/
theorem coeff_grsResidueSyndrome_X_pow (hα : ∀ i, α i ≠ 0) (y : ι → F) {r j : ℕ} (hj : j < r) :
    (grsResidueSyndrome (X ^ r) α v y).coeff j = -∑ i, (y * v) i * α i ^ (r - 1 - j) := by
  rw [grsResidueSyndrome, coeff_neg, grsResidueCheck, finsetSum_coeff]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [grsResidueColumn, coeff_C_mul, coeff_C_mul, coeff_divByMonic_X_sub_C, natDegree_X_pow,
    sum_eq_single r (fun l _ hl => by rw [coeff_X_pow, ite_eq_right hl, mul_zero])
      (fun h => (h (mem_Icc.mpr ⟨hj, le_rfl⟩)).elim), coeff_X_pow_self, eval_pow, eval_X,
    show r - 1 - j = r - (j + 1) by omega, Pi.mul_apply]
  field_simp [hα i]

end Cslib.Code
