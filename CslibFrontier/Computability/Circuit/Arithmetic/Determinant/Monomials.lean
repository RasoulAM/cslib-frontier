/-
Copyright (c) 2026 Swarat Chaudhuri, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd

/-!
# Permutation monomials and support cardinality of the generic determinant and permanent

This module extracts the permutation exponent vector `permExp` and exact monomial expansions of
`(genericMatrix K n).det` and `(genericMatrix K n).permanent`, together with their exact support
cardinality `n.factorial` over any nontrivial commutative ring or semiring `K`.

## Main definitions

* `Cslib.Circuits.Arithmetic.permExp`: exponent vector of a permutation `σ : Equiv.Perm (Fin n)`
  inside `Fin (n * n) →₀ ℕ`.

## Main results

* `Cslib.Circuits.Arithmetic.permExp_apply`, `Cslib.Circuits.Arithmetic.permExp_injective`:
  coordinate formula and injectivity of `permExp`.
* `Cslib.Circuits.Arithmetic.genericMatrix_det_eq_sum`,
  `Cslib.Circuits.Arithmetic.genericMatrix_permanent_eq_sum`: exact monomial sums for the generic
  determinant and permanent.
* `Cslib.Circuits.Arithmetic.coeff_sum_permExp`,
  `Cslib.Circuits.Arithmetic.coeff_sum_permExp_eq_zero`: coefficient extraction for weighted sums
  over permutation monomials.
* `Cslib.Circuits.Arithmetic.card_support_permanent_genericMatrix`,
  `Cslib.Circuits.Arithmetic.card_support_det_genericMatrix`: exact `= n.factorial` support
  cardinality of the generic permanent and determinant over any nontrivial `K`.

## References

* Builds on `genericMatrix` from `CslibFrontier/Computability/Circuit/Arithmetic/Determinant.lean`
  (authors: Paul Cadman, Samuel Schlesinger, Aviv Bar Natan) and `MvPolynomial.prod_X_eq_monomial`
  from `CslibFrontier/Foundations/Data/MvPolynomial/MonomialProd.lean` (authors: Phillipp
  Schoppmann, Samuel Schlesinger).
* `permExp`, `genericMatrix_det_eq_sum`, `genericMatrix_permanent_eq_sum`, and the
  `coeff_sum_permExp` lemmas were extracted from
  `CslibFrontier/Computability/Circuit/Arithmetic/Waring/ApolarityAndBorder.lean` (author: Swarat
  Chaudhuri).
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

universe u

/-- Exponent vector of a permutation `σ : Equiv.Perm (Fin n)` inside `Fin (n * n) →₀ ℕ`, placing
exponent `1` at each entry `(i, σ i)`. -/
@[expose] noncomputable def permExp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin (n * n) →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (finProdFinEquiv (i, σ i)) 1

/-- Coordinate evaluation of `permExp σ` at matrix entry `(i, j)`. -/
@[simp, scoped grind =]
theorem permExp_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permExp σ (finProdFinEquiv (i, j)) = if σ i = j then 1 else 0 := by
  rw [permExp, sum_apply, Finset.sum_eq_single i]
  · simp [Finsupp.single_apply, eq_comm]
  · intro i' _ hne
    simp [hne.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Distinct permutations have distinct exponent vectors. -/
theorem permExp_injective {n : ℕ} : Function.Injective (@permExp n) := by
  intro σ₁ σ₂ h
  ext i
  have hi := DFunLike.congr_fun h (finProdFinEquiv (i, σ₁ i))
  rw [permExp_apply, permExp_apply, ite_eq_left rfl] at hi
  by_cases hEq : σ₂ i = σ₁ i
  · exact congrArg Fin.val hEq.symm
  · rw [ite_eq_right hEq] at hi
    exact absurd hi one_ne_zero

private theorem genericMatrix_perm_prod {K : Type u} [CommSemiring K] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    ∏ i : Fin n, genericMatrix K n (σ i) i = monomial (permExp σ⁻¹) (1 : K) := by
  have h1 : ∏ i : Fin n, genericMatrix K n (σ i) i =
      ∏ i : Fin n, genericMatrix K n i (σ⁻¹ i) := by
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    rw [Equiv.Perm.inv_def, σ.symm_apply_apply]
  rw [h1]
  simpa only [genericMatrix, Matrix.of_apply, permExp] using
    MvPolynomial.prod_X_eq_monomial (R := K) Finset.univ
      (fun i : Fin n => finProdFinEquiv (i, σ⁻¹ i))

/-- Monomial expansion of the generic `n × n` determinant over any commutative ring `K`. -/
theorem genericMatrix_det_eq_sum {K : Type u} [CommRing K] (n : ℕ) :
    (genericMatrix K n).det =
      ∑ σ : Equiv.Perm (Fin n), monomial (permExp σ) ((Equiv.Perm.sign σ : ℤ) : K) := by
  rw [Matrix.det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  rw [genericMatrix_perm_prod, Equiv.inv_apply,
    ← map_intCast (C : K →+* MvPolynomial (Fin (n * n)) K), ← smul_eq_C_mul, smul_monomial,
    smul_eq_mul, mul_one, Equiv.Perm.sign_inv]

/-- Monomial expansion of the generic `n × n` permanent over any commutative semiring `K`. -/
theorem genericMatrix_permanent_eq_sum {K : Type u} [CommSemiring K] (n : ℕ) :
    (genericMatrix K n).permanent =
      ∑ σ : Equiv.Perm (Fin n), monomial (permExp σ) (1 : K) := by
  rw [Matrix.permanent]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  rw [genericMatrix_perm_prod, Equiv.inv_apply]

/-- Extracting the coefficient of `permExp σ` from a weighted sum over permutation monomials. -/
theorem coeff_sum_permExp {K : Type u} [CommSemiring K] {n : ℕ}
    (w : Equiv.Perm (Fin n) → K) (σ : Equiv.Perm (Fin n)) :
    (∑ τ : Equiv.Perm (Fin n), monomial (permExp τ) (w τ)).coeff (permExp σ) = w σ := by
  rw [coeff_sum, Finset.sum_eq_single σ]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro τ _ hne
    rw [coeff_monomial, ite_eq_right (fun h => hne (permExp_injective h.symm))]
  · intro h
    exact (h (Finset.mem_univ σ)).elim

/-- Any exponent vector not of the form `permExp σ` has coefficient `0` in a sum over permutation
monomials. -/
theorem coeff_sum_permExp_eq_zero {K : Type u} [CommSemiring K] {n : ℕ}
    (w : Equiv.Perm (Fin n) → K) {μ : Fin (n * n) →₀ ℕ}
    (h : ∀ σ : Equiv.Perm (Fin n), permExp σ ≠ μ) :
    (∑ τ : Equiv.Perm (Fin n), monomial (permExp τ) (w τ)).coeff μ = 0 := by
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun σ _ => by rw [coeff_monomial, ite_eq_right (h σ).symm]

private theorem card_support_sum_permExp {K : Type u} [CommSemiring K] {n : ℕ}
    (w : Equiv.Perm (Fin n) → K) (hw : ∀ σ, w σ ≠ 0) :
    (∑ τ : Equiv.Perm (Fin n), monomial (permExp τ) (w τ)).support.card = n.factorial := by
  classical
  have hsupp : (∑ τ : Equiv.Perm (Fin n), monomial (permExp τ) (w τ)).support =
      Finset.univ.image (@permExp n) := by
    ext μ
    simp only [MvPolynomial.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hne
      by_contra hnot
      push Not at hnot
      exact hne (coeff_sum_permExp_eq_zero w hnot)
    · rintro ⟨σ, rfl⟩
      rw [coeff_sum_permExp]
      exact hw σ
  rw [hsupp, Finset.card_image_of_injective _ permExp_injective, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]

/-- Over any nontrivial commutative semiring `K`, the `n × n` generic permanent has exactly `n!`
monomials in its support. -/
theorem card_support_permanent_genericMatrix {K : Type u} [CommSemiring K] [Nontrivial K]
    (n : ℕ) : (genericMatrix K n).permanent.support.card = n.factorial := by
  rw [genericMatrix_permanent_eq_sum]
  exact card_support_sum_permExp (fun _ => (1 : K)) (fun _ => one_ne_zero)

/-- Over any nontrivial commutative ring `K`, the `n × n` generic determinant has exactly `n!`
monomials in its support. -/
theorem card_support_det_genericMatrix {K : Type u} [CommRing K] [Nontrivial K] (n : ℕ) :
    (genericMatrix K n).det.support.card = n.factorial := by
  rw [genericMatrix_det_eq_sum]
  exact card_support_sum_permExp (fun σ => ((Equiv.Perm.sign σ : ℤ) : K)) fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end Cslib.Circuits.Arithmetic
