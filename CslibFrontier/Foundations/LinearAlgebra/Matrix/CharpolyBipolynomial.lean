/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Tactic.FinCases

/-!
# The characteristic bipolynomial and Cayley–Hamilton over commutative semirings

Over a commutative ring the coefficient of `X ^ (n - k)` in the characteristic polynomial of an
`n × n` matrix is `(-1) ^ k` times the sum of its `k × k` principal minors. Over a commutative
semiring there is no subtraction, so the even and odd parts of each minor have to be kept
apart. Mathlib's `Matrix.detp` does this for the determinant: `A.detp 1` sums the products of
even permutations, `A.detp (-1)` those of odd ones. This file does the same for the
characteristic polynomial and proves that a matrix satisfies its characteristic
bipolynomial, i.e. `P⁺_A(A) = P⁻_A(A)`.

The pair `(charpolyp 1 A, charpolyp (-1) A)` is Gondran and Minoux's characteristic
bipolynomial `(P⁺_A, P⁻_A)` ([GondranMinoux2008], Chapter 2, Definition 4.3.1, p. 60). Its
coefficient of `X ^ (n - k)` collects the partial permutations of characteristic `±1` on `k`
points. A partial permutation with domain `t` and permutation `σ` of `t` has characteristic
`(-1) ^ |t| * sign σ`, so this coefficient is `detp (±(-1) ^ |t|)` of the principal submatrix
on `t`, summed over `|t| = k`. The empty partial permutation contributes the leading `X ^ n` to
`charpolyp 1 A` only, as in the source.

Rutherford (1964) generalized the theorem to semirings; combinatorial proofs are due to Straubing
(1983) and Zeilberger (1985), whose ideas the source's proof follows, as recounted in
[GondranMinoux2008]. Gondran and Minoux prove it for commutative pre-semirings, where `0` need not
be absorbing ([GondranMinoux2008], Chapter 2, Theorem 2, p. 65). This file assumes a commutative
semiring, so `0` is absorbing. The proof is not the source's bijection on path-and-circuit graphs:
both sides are polynomials with natural-number coefficients in the entries of `A` (evaluate at the
generic matrix `Matrix.mvPolynomialX`), they agree over `ℤ` by `Matrix.aeval_self_charpoly`, and
`ℕ`-coefficient polynomials embed in `ℤ`-coefficient ones.

## Main definitions

* `Cslib.ForMathlib.Matrix.charpolyp`: the even (`s = 1`) or odd (`s = -1`) half of the
  characteristic bipolynomial.

## Main results

* `Cslib.ForMathlib.Matrix.charpoly_eq_charpolyp_sub_charpolyp`: over a commutative ring the
  characteristic polynomial is the difference of the two halves.
* `Cslib.ForMathlib.Matrix.charpolyp_map`: the bipolynomial commutes with semiring maps.
* `Cslib.ForMathlib.Matrix.aeval_self_charpolyp`: Cayley–Hamilton over a commutative semiring,
  `aeval A (charpolyp 1 A) = aeval A (charpolyp (-1) A)`.

## References

* [M. Gondran, M. Minoux, *Graphs, Dioids and Semirings*][GondranMinoux2008]
-/

public section

open Polynomial Finset

namespace Cslib.ForMathlib.Matrix

variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommSemiring R] [CommSemiring S]

/-- One half of the characteristic bipolynomial of `A`. The principal submatrix on `t`
contributes its `detp` of sign `s * (-1) ^ |t|` to the coefficient of `X ^ (card n - |t|)`.
`charpolyp 1 A` is `P⁺_A` and `charpolyp (-1) A` is `P⁻_A` of [GondranMinoux2008]. -/
noncomputable def charpolyp (s : ℤˣ) (A : Matrix n n R) : R[X] :=
  ∑ t : Finset n,
    C ((A.submatrix ((↑) : t → n) (↑)).detp (s * (-1) ^ t.card)) * X ^ (Fintype.card n - t.card)

/-- The defining formula of `charpolyp`. -/
theorem charpolyp_def (s : ℤˣ) (A : Matrix n n R) :
    charpolyp s A = ∑ t : Finset n,
      C ((A.submatrix ((↑) : t → n) (↑)).detp (s * (-1) ^ t.card)) *
        X ^ (Fintype.card n - t.card) := by
  simp only [charpolyp]

/-- Each half of the characteristic bipolynomial commutes with semiring homomorphisms applied
to the entries. -/
theorem charpolyp_map (f : R →+* S) (s : ℤˣ) (A : Matrix n n R) :
    (charpolyp s A).map f = charpolyp s (A.map f) := by
  simp only [charpolyp, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
    Matrix.submatrix_map, Matrix.detp_map]

private theorem detp_sub_detp_neg {m : Type*} [Fintype m] [DecidableEq m] {K : Type*}
    [CommRing K] (B : Matrix m m K) (k : ℕ) :
    B.detp ((-1) ^ k) - B.detp (-(-1) ^ k) = (-1) ^ k * B.det := by
  rw [Matrix.det_eq_detp_sub_detp]
  rcases Nat.even_or_odd k with h | h <;> simp [h.neg_one_pow]

/-- Over a commutative ring the characteristic polynomial is the difference of the two halves
of the characteristic bipolynomial. -/
theorem charpoly_eq_charpolyp_sub_charpolyp {K : Type*} [CommRing K] (A : Matrix n n K) :
    A.charpoly = charpolyp 1 A - charpolyp (-1) A := by
  nontriviality K
  have h : charpolyp 1 A - charpolyp (-1) A = ∑ t : Finset n,
      C ((-1) ^ t.card * (A.submatrix ((↑) : t → n) (↑)).det) * X ^ (Fintype.card n - t.card) := by
    simp only [charpolyp, ← sum_sub_distrib, ← sub_mul, ← C_sub, one_mul, neg_one_mul,
      detp_sub_detp_neg]
  rw [h]
  symm
  ext j
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hj : j ≤ Fintype.card n
  · obtain ⟨k, hk, rfl⟩ : ∃ k ≤ Fintype.card n, j = Fintype.card n - k :=
      ⟨Fintype.card n - j, by omega, by omega⟩
    rw [Matrix.charpoly_coeff_eq_sum_minors _ _ hk, mul_sum, ← sum_filter]
    refine sum_congr ?_ fun t ht => ?_
    · ext t
      have := card_le_univ t
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      omega
    · rw [(mem_powersetCard.mp ht).2]
  · rw [coeff_eq_zero_of_natDegree_lt (p := A.charpoly)
      (by rw [Matrix.charpoly_natDegree_eq_dim]; omega)]
    exact sum_eq_zero fun t _ => ite_eq_right_iff.2 fun h => absurd h (by omega)

/-- Applying a semiring homomorphism entrywise commutes with the scalar embedding into square
matrices: the compatibility hypothesis of `Polynomial.map_aeval_eq_aeval_map` for
`f.mapMatrix`. -/
private theorem algebraMap_comp_eq_mapMatrix_comp (f : R →+* S) :
    (algebraMap S (Matrix n n S)).comp f = f.mapMatrix.comp (algebraMap R (Matrix n n R)) := by
  ext r i j
  by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]

/-- **Cayley–Hamilton over a commutative semiring** ([GondranMinoux2008], Chapter 2,
Theorem 2, stated there for commutative pre-semirings; here for commutative semirings): a square
matrix satisfies its characteristic bipolynomial. -/
theorem aeval_self_charpolyp (A : Matrix n n R) :
    aeval A (charpolyp 1 A) = aeval A (charpolyp (-1) A) := by
  let U := Matrix.mvPolynomialX n n ℕ
  let φ : MvPolynomial (n × n) ℕ →+* MvPolynomial (n × n) ℤ :=
    MvPolynomial.map (Nat.castRingHom ℤ)
  let ψ : MvPolynomial (n × n) ℕ →+* R :=
    MvPolynomial.eval₂Hom (Nat.castRingHom R) fun p => A p.1 p.2
  have hU : U.map ψ = A := Matrix.mvPolynomialX_map_eval₂ _ A
  have key : aeval U (charpolyp 1 U) = aeval U (charpolyp (-1) U) := by
    refine Matrix.map_injective (f := φ)
      (MvPolynomial.map_injective _ (Nat.cast_injective (R := ℤ))) ?_
    change φ.mapMatrix _ = φ.mapMatrix _
    rw [map_aeval_eq_aeval_map (algebraMap_comp_eq_mapMatrix_comp φ),
      map_aeval_eq_aeval_map (algebraMap_comp_eq_mapMatrix_comp φ), RingHom.mapMatrix_apply,
      charpolyp_map, charpolyp_map, ← sub_eq_zero, ← map_sub,
      ← charpoly_eq_charpolyp_sub_charpolyp, Matrix.aeval_self_charpoly]
  have := congrArg ψ.mapMatrix key
  rwa [map_aeval_eq_aeval_map (algebraMap_comp_eq_mapMatrix_comp ψ),
    map_aeval_eq_aeval_map (algebraMap_comp_eq_mapMatrix_comp ψ), RingHom.mapMatrix_apply, hU,
    charpolyp_map, charpolyp_map, hU] at this

/-! ### The `2 × 2` case

A check of the definition against the source: for `A = (aᵢⱼ)` of size `2`, Gondran and Minoux's
formulas (8)–(9) give `P⁺_A = λ² + a₀₀ a₁₁` and `P⁻_A = (a₀₀ + a₁₁) λ + a₀₁ a₁₀`, the two halves of
`λ² - tr A · λ + det A`. -/

section TwoByTwo

open Equiv

private example (A : Matrix (Fin 2) (Fin 2) R) :
    charpolyp 1 A = X ^ 2 + C (A 0 0 * A 1 1) ∧
      charpolyp (-1) A = C (A 0 0 + A 1 1) * X + C (A 0 1 * A 1 0) := by
  have hsubsets : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hempty (s : ℤˣ) :
      (Perm.ofSign s : Finset (Perm (∅ : Finset (Fin 2)))) = if s = 1 then {1} else ∅ := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> decide
  have hsingleton (i : Fin 2) (s : ℤˣ) :
      (Perm.ofSign s : Finset (Perm ({i} : Finset (Fin 2)))) = if s = 1 then {1} else ∅ := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases i <;> decide
  have hpair (s : ℤˣ) :
      (Perm.ofSign s : Finset (Perm ({0, 1} : Finset (Fin 2)))) =
        if s = 1 then {1} else {swap ⟨0, by decide⟩ ⟨1, by decide⟩} := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> decide
  have hpoints :
      (univ : Finset ({0, 1} : Finset (Fin 2))) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    decide
  rw [charpolyp, charpolyp, hsubsets]
  simp only [sum_insert (by decide : (∅ : Finset (Fin 2)) ∉ ({{0}, {1}, {0, 1}} : Finset _)),
    sum_insert (by decide : ({0} : Finset (Fin 2)) ∉ ({{1}, {0, 1}} : Finset _)),
    sum_insert (by decide : ({1} : Finset (Fin 2)) ∉ ({{0, 1}} : Finset _)),
    sum_singleton, Matrix.detp, hempty, hsingleton, hpair, hpoints,
    prod_pair (show (⟨0, by decide⟩ : ({0, 1} : Finset (Fin 2))) ≠ ⟨1, by decide⟩ by decide)]
  simp [Units.ext_iff, add_mul, add_assoc]

end TwoByTwo

end Cslib.ForMathlib.Matrix
