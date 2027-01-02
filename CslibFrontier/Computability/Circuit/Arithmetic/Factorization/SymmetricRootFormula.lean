/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Foundations.Algebra.LargeChar
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import CslibFrontier.Computability.Circuit.Arithmetic.FormulaInterpolation
import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuitOps
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Andrews--Wigderson Symmetric Polynomials of Rational Root Evaluations

This module provides an intermediate building-block construction for `#14351` (constant-depth
closure under polynomial factorization) inside `namespace Cslib.Circuits.Arithmetic`, inspired by
the constant-depth symmetric rational-root evaluation technique of Andrews and Wigderson
[AndrewsWigderson2024]; it does not formalize the full constant-depth GCD or linear-algebra
theorems of that paper, internal theorem/page locators were not verified against the full paper
text, and the explicit `awPhiPoly` encoding, characteristic threshold, complexity bounds, and
`SPFormula`/`SPCircuit` realizations are original.

Given polynomials `f, g, h` with `deg(f) = m` and `deg(g), deg(h) ≤ d`:

* **Algebraic identity (`coeff_awPhiPoly_map`):** whenever `(m.factorial : F) ≠ 0`, the generating
  polynomial `awPhiPoly F m d a g h` produces a numerator-denominator pair `(N_r, D_0)` over the
  base field `F` (without taking the roots `α_i` as inputs) such that
  `D_0 = a_m ^ (m * d) * ∏ i, h(α_i)` and
  `N_r = D_0 * esymm_r(g(α_1) / h(α_1), ..., g(α_m) / h(α_m))`.
* **Constant-depth realizations (`awUniversalFormula`, `awGeneralFormula`, `awGeneralCircuit`):**
  under the scalar-interpolation characteristic bound
  `CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m))`, unbounded-fan-in formulas and circuits compute
  `(N_r, D_0)` in product-depth `≤ 5` (`Δ + 5`), depth `≤ 15` (`D + 15`), and node count
  `≤ 4 * (m + d + 3) ^ 18` (`* S`).

## Main definitions

* `Cslib.Circuits.Arithmetic.monicEsymmToPsumPoly`,
  `Cslib.Circuits.Arithmetic.esymmToPsumPoly`,
  `Cslib.Circuits.Arithmetic.psumToEsymmPoly`,
  `Cslib.Circuits.Arithmetic.awPhiPoly`: generating-function polynomials for power-sum and
  elementary symmetric conversions.
* `Cslib.Circuits.Arithmetic.awInputs`,
  `Cslib.Circuits.Arithmetic.awUniversalCost`,
  `Cslib.Circuits.Arithmetic.awUniversalFormula`,
  `Cslib.Circuits.Arithmetic.awGeneralFormula`,
  `Cslib.Circuits.Arithmetic.awGeneralCircuit`: universal and composed constant-depth
  realizations of Andrews--Wigderson rational root symmetric polynomials (`awUniversalFormula` and
  `awInputs` are directly consumed by downstream border factor closure in `#14351`).

## Main results

* `Cslib.Circuits.Arithmetic.coeff_monicEsymmToPsumPoly`,
  `Cslib.Circuits.Arithmetic.coeff_esymmToPsumPoly`,
  `Cslib.Circuits.Arithmetic.coeff_psumToEsymmPoly`,
  `Cslib.Circuits.Arithmetic.coeff_awPhiPoly_map`: exact algebraic identities for power sums,
  elementary symmetric polynomials, and rational root evaluations.
* `Cslib.Circuits.Arithmetic.polynomial_awUniversalFormula`,
  `Cslib.Circuits.Arithmetic.aeval_awInputs_awUniversal`,
  `Cslib.Circuits.Arithmetic.polynomial_awGeneralFormula`,
  `Cslib.Circuits.Arithmetic.polynomial_awGeneralCircuit`,
  `Cslib.Circuits.Arithmetic.productDepth_awGeneralFormula_le`,
  `Cslib.Circuits.Arithmetic.nodeCount_awGeneralFormula_le`,
  `Cslib.Circuits.Arithmetic.productDepth_awGeneralCircuit_le`,
  `Cslib.Circuits.Arithmetic.depth_awGeneralCircuit_le`,
  `Cslib.Circuits.Arithmetic.wireSize_awGeneralCircuit_le`: correctness and complexity bounds.

## References

* [R. Andrews and A. Wigderson, *Constant-depth arithmetic circuits for linear algebra
  problems*][AndrewsWigderson2024].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.Circuits

/-! ### Andrews--Wigderson symmetric polynomials of rational root evaluations -/

section AndrewsWigderson

private theorem coeff_prod_one_add_C_mul_X {R : Type*} [CommSemiring R] {m : ℕ}
    (γ : Fin m → R) (r : ℕ) :
    (∏ i : Fin m, (1 + Polynomial.C (γ i) * Polynomial.X)).coeff r =
      (univ.val.map γ).esymm r := by
  classical
  simp_rw [add_comm (1 : Polynomial R)]
  rw [prod_add, Polynomial.finsetSum_coeff, Finset.esymm_map_val]
  simp only [prod_const_one, mul_one, prod_mul_distrib, ← map_prod, prod_const,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    eq_comm (a := r), ← sum_filter, ← powersetCard_eq_filter]

private theorem newton_esymm_psum {R : Type*} [CommRing R] {m : ℕ} (β : Fin m → R) (d : ℕ) :
    ∑ uv ∈ antidiagonal d,
      (-1) ^ uv.1 * (univ.val.map β).esymm uv.1 * (∑ i : Fin m, β i ^ (uv.2 + 1)) =
      (-1) ^ d * ((d + 1 : ℕ) : R) * (univ.val.map β).esymm (d + 1) := by
  have hid := congrArg (aeval β) (MvPolynomial.mul_esymm_eq_sum (Fin m) R (d + 1))
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, aeval_X,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, Nat.lt_succ_iff,
    Finset.Nat.antidiagonal_filter_fst_le_of_le (Nat.le_succ d), sum_map,
    Function.Embedding.prodMap, Function.Embedding.refl, Function.Embedding.coeFn_mk,
    Prod.map, id_eq, Nat.succ_eq_add_one, Nat.add_sub_cancel_left] at hid
  have := congrArg ((-1 : R) ^ d * ·) hid
  rw [← mul_assoc, ← mul_assoc, ← pow_add,
    Even.neg_one_pow (show Even (d + (d + 1 + 1)) from ⟨d + 1, by omega⟩), one_mul] at this
  exact this.symm

/-- Generating polynomial `-A'(t) * ∑_{ℓ < k} E(t)^ℓ` converting monic elementary symmetric values
`e_1, …, e_m` into the `k`-th power sum at coefficient `k - 1`. -/
noncomputable def monicEsymmToPsumPoly {R : Type*} [CommRing R] (m : ℕ) (e : ℕ → R) (k : ℕ) :
    Polynomial R :=
  let E : Polynomial R := ∑ j ∈ Icc 1 m, Polynomial.C ((-1) ^ (j - 1) * e j) * Polynomial.X ^ j
  let A : Polynomial R := 1 - E
  (-A.derivative) * ∑ ℓ ∈ range k, E ^ ℓ

/-- Cleared-denominator generating polynomial converting general degree-`m` coefficients
`a_0, …, a_m` (`a(z) = a_m ∏ (z - α_i)`) into `a_m ^ k * ∑ α_i ^ k` at coefficient `k - 1`. -/
noncomputable def esymmToPsumPoly {R : Type*} [CommRing R] (m : ℕ) (a : ℕ → R) (k : ℕ) :
    Polynomial R :=
  monicEsymmToPsumPoly m (fun j => (-1) ^ j * a m ^ (j - 1) * a (m - j)) k

theorem coeff_monicEsymmToPsumPoly {R : Type*} [CommRing R] {m : ℕ} (β : Fin m → R)
    {e : ℕ → R} (he : ∀ j, 1 ≤ j → j ≤ m → e j = (univ.val.map β).esymm j)
    {k : ℕ} (hk : 1 ≤ k) :
    (monicEsymmToPsumPoly m e k).coeff (k - 1) = ∑ i : Fin m, β i ^ k := by
  set E : Polynomial R := ∑ j ∈ Icc 1 m, Polynomial.C ((-1) ^ (j - 1) * e j) * Polynomial.X ^ j
  set A : Polynomial R := 1 - E
  set G : Polynomial R := ∑ ℓ ∈ range k, E ^ ℓ
  set P : Polynomial R :=
    ∑ b ∈ range k, Polynomial.C (∑ i : Fin m, β i ^ (b + 1)) * Polynomial.X ^ b
  have hE0 : E.coeff 0 = 0 := by simp [E, Polynomial.coeff_X_pow]
  have hAcoeff (j : ℕ) : A.coeff j = (-1) ^ j * (univ.val.map β).esymm j := by
    cases j with
    | zero => simp [A, hE0]
    | succ j =>
      simp only [A, E, Polynomial.coeff_sub, Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
        zero_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, sum_ite_eq, mem_Icc, Nat.succ_le_succ_iff, Nat.zero_le,
        true_and]
      split_ifs with hjm
      · rw [he _ (Nat.succ_pos _) hjm, Nat.add_sub_cancel, pow_succ', neg_one_mul, neg_mul]
      · rw [neg_zero, Multiset.esymm_of_card_lt (by simpa using not_le.1 hjm), mul_zero]
  have hPcoeff {d : ℕ} (hd : d < k) : P.coeff d = ∑ i : Fin m, β i ^ (d + 1) := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range, hd, ↓reduceIte]
  have hAP_add_deriv (d : ℕ) (hd : d < k) : (A * P + A.derivative).coeff d = 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_derivative, hAcoeff (d + 1),
      sum_congr rfl fun uv huv => by
        rw [hAcoeff uv.1, hPcoeff ((Nat.le_add_left uv.2 uv.1).trans_lt
          ((mem_antidiagonal.1 huv).symm ▸ hd))],
      newton_esymm_psum β d, pow_succ (-1 : R) d]
    push_cast
    ring
  have hmul_zero {Q₁ Q₂ : Polynomial R} (hQ : ∀ d < k, Q₁.coeff d = 0) :
      (Q₁ * Q₂).coeff (k - 1) = 0 :=
    (Polynomial.coeff_mul ..).trans <| sum_eq_zero fun uv huv => by
      rw [hQ uv.1 ((Nat.le_add_right uv.1 uv.2).trans_lt
        ((mem_antidiagonal.1 huv).symm ▸ Nat.sub_lt hk Nat.zero_lt_one)), zero_mul]
  have hpoly : -A.derivative * G = P - E ^ k * P - (A * P + A.derivative) * G := by
    rw [show P - E ^ k * P = (1 - E ^ k) * P by ring,
      ← (by simpa [A, G, mul_comm] using mul_neg_geom_sum E k : A * G = 1 - E ^ k)]
    ring
  change (-A.derivative * G).coeff (k - 1) = _
  rw [hpoly, Polynomial.coeff_sub, Polynomial.coeff_sub, hmul_zero hAP_add_deriv,
    hmul_zero (Polynomial.X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.2 hE0) k)),
    sub_zero, sub_zero, hPcoeff (by omega), Nat.sub_add_cancel hk]

theorem coeff_esymmToPsumPoly {R : Type*} [CommRing R] {m : ℕ} (α : Fin m → R)
    {a : ℕ → R}
    (ha : ∀ r ≤ m, a r = (Polynomial.C (a m) *
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))).coeff r)
    {k : ℕ} (hk : 1 ≤ k) :
    (esymmToPsumPoly m a k).coeff (k - 1) = a m ^ k * ∑ i : Fin m, α i ^ k := by
  let β : Fin m → R := fun i => a m * α i
  have he : ∀ j, 1 ≤ j → j ≤ m → (-1) ^ j * a m ^ (j - 1) * a (m - j) = (univ.val.map β).esymm j :=
    fun j hj1 hjm => by
      have hv := Multiset.prod_X_sub_C_coeff (univ.val.map α) (k := m - j) (by simp)
      rw [Multiset.card_map, Finset.card_val, card_fin, Nat.sub_sub_self hjm] at hv
      have hprod : (∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))).coeff (m - j) =
          (-1) ^ j * (univ.val.map α).esymm j := by simpa [Finset.prod, Function.comp_def] using hv
      have hβe : (univ.val.map β).esymm j = a m ^ j * (univ.val.map α).esymm j := by
        rw [Finset.esymm_map_val, Finset.esymm_map_val, mul_sum]
        exact sum_congr rfl fun t ht => by
          simp only [β, prod_mul_distrib, prod_const, (mem_powersetCard.1 ht).2]
      rw [ha (m - j) (Nat.sub_le m j), Polynomial.coeff_C_mul, hprod, hβe,
        mul_left_comm (a m) ((-1 : R) ^ j), ← mul_assoc _ ((-1 : R) ^ j),
        mul_right_comm ((-1 : R) ^ j) (a m ^ (j - 1)), ← pow_add, Even.neg_one_pow ⟨j, rfl⟩,
        one_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hj1]
  rw [esymmToPsumPoly, coeff_monicEsymmToPsumPoly β he hk, mul_sum]
  exact sum_congr rfl fun i _ => mul_pow (a m) (α i) k

/-- Truncated exponential generating polynomial `∑_{ℓ=0}^m (1 / ℓ!) L(u)^ℓ` converting power sums
`p_1, …, p_m` into elementary symmetric polynomials `e_0, …, e_m` when `(m! : F) ≠ 0`. -/
noncomputable def psumToEsymmPoly (F : Type*) [Field F] {R : Type*} [CommRing R] [Algebra F R]
    (m : ℕ) (p : ℕ → R) : Polynomial R :=
  let L : Polynomial R :=
    ∑ k ∈ Icc 1 m,
      Polynomial.C (algebraMap F R ((-1 : F) ^ (k - 1) * (k : F)⁻¹) * p k) * Polynomial.X ^ k
  ∑ ℓ ∈ range (m + 1), Polynomial.C (algebraMap F R (ℓ.factorial : F)⁻¹) * L ^ ℓ

theorem natDegree_psumToEsymmPoly_le (F : Type*) [Field F] {R : Type*} [CommRing R]
    [Algebra F R] (m : ℕ) (p : ℕ → R) :
    (psumToEsymmPoly F m p).natDegree ≤ m ^ 2 := by
  unfold psumToEsymmPoly
  have hLdeg : (∑ k ∈ Icc 1 m,
      Polynomial.C (algebraMap F R ((-1 : F) ^ (k - 1) * (k : F)⁻¹) * p k) *
        Polynomial.X ^ k).natDegree ≤ m := by
    nat_degree
    exact (mem_Icc.1 ‹_›).2
  nat_degree
  exact (Nat.mul_le_mul_right m (mem_range_succ_iff.1 ‹_›)).trans_eq (sq m).symm

theorem coeff_psumToEsymmPoly (F : Type*) [Field F] {R : Type*} [CommRing R] [Algebra F R]
    {m : ℕ} (hm : (m.factorial : F) ≠ 0) (β : Fin m → R)
    {p : ℕ → R} (hp : ∀ k, 1 ≤ k → k ≤ m → p k = ∑ i : Fin m, β i ^ k)
    {r : ℕ} (hr : r ≤ m) :
    (psumToEsymmPoly F m p).coeff r = (univ.val.map β).esymm r := by
  have hk_ne {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) : (k : F) ≠ 0 := fun hk0 => hm <|
    let ⟨c, hc⟩ := Nat.dvd_factorial hk1 hkm
    by rw [hc, Nat.cast_mul, hk0, zero_mul]
  set L : Polynomial R := ∑ k ∈ Icc 1 m,
    Polynomial.C (algebraMap F R ((-1 : F) ^ (k - 1) * (k : F)⁻¹) * p k) * Polynomial.X ^ k
  set S : Polynomial R :=
    ∑ ℓ ∈ range (m + 1), Polynomial.C (algebraMap F R (ℓ.factorial : F)⁻¹) * L ^ ℓ
  set A : Polynomial R :=
    ∑ j ∈ range (m + 1), Polynomial.C ((univ.val.map β).esymm j) * Polynomial.X ^ j
  have hLpow0 {k n : ℕ} (h : n < k) : (L ^ k).coeff n = 0 := Polynomial.X_pow_dvd_iff.1
    (pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.2 (by simp [L, Polynomial.coeff_X_pow])) k) n h
  have hAcoeff {j : ℕ} (hj : j ≤ m) : A.coeff j = (univ.val.map β).esymm j := by
    simp [A, Polynomial.coeff_X_pow, Nat.lt_succ_of_le hj]
  have hLderiv {b : ℕ} (hb : b < m) :
      L.derivative.coeff b = (-1 : R) ^ b * ∑ i : Fin m, β i ^ (b + 1) := by
    rw [Polynomial.coeff_derivative]
    simp only [L, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_Icc, Nat.succ_le_succ_iff, Nat.zero_le,
      true_and, Nat.succ_le_of_lt hb, ↓reduceIte, Nat.add_sub_cancel, hp _ (Nat.succ_pos b) hb]
    rw [mul_right_comm, ← Nat.cast_succ, ← map_natCast (algebraMap F R), ← map_mul, mul_assoc,
      inv_mul_cancel₀ (hk_ne (Nat.succ_pos b) hb), mul_one, map_pow, map_neg, map_one]
  have hSderiv : S.derivative =
      (∑ r ∈ range m, Polynomial.C (algebraMap F R (r.factorial : F)⁻¹) * L ^ r) *
        L.derivative := by
    simp only [S, sum_range_succ', map_add, map_sum, sum_mul, Nat.factorial_zero, Nat.cast_one,
      inv_one, map_one, pow_zero, one_mul, Polynomial.derivative_one, add_zero]
    refine sum_congr rfl fun r hr => ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Nat.add_sub_cancel, ← mul_assoc,
      ← mul_assoc, ← Polynomial.C_mul, ← map_natCast (algebraMap F R), ← map_mul,
      Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm ((r + 1 : ℕ) : F)⁻¹,
      mul_assoc (r.factorial : F)⁻¹, inv_mul_cancel₀ (hk_ne (Nat.succ_pos r) (mem_range.1 hr)),
      mul_one]
  suffices ∀ j ≤ m, S.coeff j = A.coeff j from (this r hr).trans (hAcoeff hr)
  refine fun j => Nat.strongRecOn (motive := fun j => j ≤ m → S.coeff j = A.coeff j) j
    fun j ih hjm => ?_
  cases j with
  | zero =>
    simp only [S, hAcoeff (Nat.zero_le m), sum_range_succ', Polynomial.coeff_add,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Nat.factorial_zero, Nat.cast_one,
      inv_one, map_one, pow_zero, AddMonoidAlgebra.coeff_one_zero, mul_one, Multiset.esymm_zero,
      add_eq_right]
    exact sum_eq_zero fun ℓ _ => by rw [hLpow0 (Nat.succ_pos ℓ), mul_zero]
  | succ d =>
    have hS_rec : ((d + 1 : ℕ) : R) * S.coeff (d + 1) = (S * L.derivative).coeff d := by
      rw [show S * L.derivative = S.derivative +
          Polynomial.C (algebraMap F R (m.factorial : F)⁻¹) * (L ^ m * L.derivative) by
            rw [hSderiv, ← mul_assoc, ← add_mul, ← sum_range_succ],
        Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul,
        sum_eq_zero fun uv huv => by
          rw [hLpow0 ((Nat.le_add_right uv.1 uv.2).trans_lt
            ((mem_antidiagonal.1 huv).symm ▸ hjm)), zero_mul],
        mul_zero, add_zero, Polynomial.coeff_derivative, mul_comm, Nat.cast_add, Nat.cast_one]
    have hA_rec : ((d + 1 : ℕ) : R) * A.coeff (d + 1) = (A * L.derivative).coeff d := by
      rw [hAcoeff hjm, Polynomial.coeff_mul,
        show ∑ uv ∈ antidiagonal d, A.coeff uv.1 * L.derivative.coeff uv.2 = (-1 : R) ^ d *
            ∑ uv ∈ antidiagonal d,
              (-1) ^ uv.1 * (univ.val.map β).esymm uv.1 * (∑ i : Fin m, β i ^ (uv.2 + 1)) by
          rw [mul_sum]
          refine sum_congr rfl fun uv huv => ?_
          have := mem_antidiagonal.1 huv
          rw [hAcoeff (by omega), hLderiv (by omega),
            show (-1 : R) ^ uv.2 = (-1 : R) ^ d * (-1 : R) ^ uv.1 by
              rw [← pow_add, show d + uv.1 = 2 * uv.1 + uv.2 by omega, pow_add,
                Even.neg_one_pow (even_two_mul _), one_mul]]
          ring,
        newton_esymm_psum β d, ← mul_assoc, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨d, rfl⟩,
        one_mul]
    have hinv := congrArg (algebraMap F R) (inv_mul_cancel₀ (hk_ne (Nat.succ_pos d) hjm))
    simp only [map_mul, map_natCast, map_one] at hinv
    have hmul_eq : (S * L.derivative).coeff d = (A * L.derivative).coeff d :=
      (Polynomial.coeff_mul ..).trans <| (sum_congr rfl fun uv huv => by
        have hle : uv.1 ≤ d := (Nat.le_add_right uv.1 uv.2).trans_eq (mem_antidiagonal.1 huv)
        rw [ih uv.1 (Nat.lt_succ_of_le hle) (hle.trans (Nat.le_of_succ_le hjm))]).trans
        (Polynomial.coeff_mul ..).symm
    rw [← one_mul (S.coeff (d + 1)), ← hinv, mul_assoc, hS_rec, hmul_eq, ← hA_rec, ← mul_assoc,
      hinv, one_mul]

private theorem map_psumToEsymmPoly (F : Type*) [Field F] {R S : Type*} [CommRing R] [Algebra F R]
    [CommRing S] [Algebra F S] (ψ : R →ₐ[F] S) (m : ℕ) (p : ℕ → R) :
    (psumToEsymmPoly F m p).map ψ.toRingHom = psumToEsymmPoly F m (fun k => ψ (p k)) := by
  simp [psumToEsymmPoly, Polynomial.map_sum, Polynomial.map_pow]

/-- The Andrews--Wigderson generating polynomial `Φ(w) ∈ R[w]` whose coefficients recover
`Φ(0) = a_m ^ (m * d) * ∏ h(α_i)` and `[w ^ r] Φ(w) = Φ(0) * esymm_r(g(α_i) / h(α_i))`. -/
noncomputable def awPhiPoly (F : Type*) [Field F] {R : Type*} [CommRing R] [Algebra F R]
    (m d : ℕ) (a g h : ℕ → R) : Polynomial R :=
  let rootPsum (j : ℕ) : R :=
    if j = 0 then (m : R) else (esymmToPsumPoly m a j).coeff (j - 1)
  let qPoly : Polynomial (Polynomial R) :=
    ∑ i ∈ range (d + 1),
      Polynomial.C (Polynomial.C (h i) + Polynomial.C (g i) * Polynomial.X) * Polynomial.X ^ i
  let Q (k : ℕ) : Polynomial R :=
    ∑ j ∈ range (k * d + 1),
      (qPoly ^ k).coeff j * Polynomial.C (a m ^ (k * d - j) * rootPsum j)
  (psumToEsymmPoly F (R := Polynomial R) m Q).coeff m

private theorem map_awPhiPoly_algHom (F : Type*) [Field F] {R S : Type*} [CommRing R]
    [Algebra F R] [CommRing S] [Algebra F S] (ψ : R →ₐ[F] S) (m d : ℕ) (a g h : ℕ → R) :
    (awPhiPoly F m d a g h).map ψ.toRingHom =
      awPhiPoly F m d (fun j => ψ (a j)) (fun i => ψ (g i)) (fun i => ψ (h i)) := by
  let ψP := Polynomial.mapAlgHom ψ
  unfold awPhiPoly
  dsimp only
  change ψP.toRingHom ((psumToEsymmPoly F (R := Polynomial R) m _).coeff m) = _
  rw [← Polynomial.coeff_map, map_psumToEsymmPoly]
  refine congrArg (fun p : Polynomial _ => p.coeff m) <| congrArg (psumToEsymmPoly F m) <|
    funext fun k => (map_sum ..).trans <| sum_congr rfl fun j _ => (map_mul ..).trans <|
      congrArg₂ (· * ·) (by
        rw [show (∑ i ∈ range (d + 1),
              Polynomial.C (Polynomial.C (ψ (h i)) + Polynomial.C (ψ (g i)) * Polynomial.X) *
                Polynomial.X ^ i) =
            (∑ i ∈ range (d + 1),
              Polynomial.C (Polynomial.C (h i) + Polynomial.C (g i) * Polynomial.X) *
                Polynomial.X ^ i).map ψP.toRingHom by
              simp [ψP, Polynomial.map_sum, Polynomial.map_pow],
          ← Polynomial.map_pow, Polynomial.coeff_map]
        rfl) (by
        have hr : ψ (if j = 0 then (m : R) else (esymmToPsumPoly m a j).coeff (j - 1)) =
            if j = 0 then (m : S) else (esymmToPsumPoly m (fun r => ψ (a r)) j).coeff (j - 1) := by
          split_ifs
          · exact map_natCast ψ m
          · rw [← AlgHom.coe_toRingHom, ← Polynomial.coeff_map]
            congr 1
            simp [esymmToPsumPoly, monicEsymmToPsumPoly, Polynomial.map_sum, Polynomial.map_pow,
              ← Polynomial.derivative_map]
        rw [show ψP (Polynomial.C _) = Polynomial.C (ψ _) from Polynomial.map_C ψ.toRingHom,
          map_mul, map_pow, hr])

theorem coeff_awPhiPoly_map (F : Type*) [Field F] {R A : Type*} [CommRing R] [Algebra F R]
    [CommRing A] [Algebra F A] (φ : R →ₐ[F] A)
    {m d : ℕ} (hm : (m.factorial : F) ≠ 0)
    {a g h : ℕ → R} (α u : Fin m → A)
    (ha : ∀ r ≤ m, φ (a r) = (Polynomial.C (φ (a m)) *
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))).coeff r)
    (hu : ∀ i : Fin m, (∑ s ∈ range (d + 1), φ (h s) * α i ^ s) * u i = 1) :
    let den0 : A := φ (a m) ^ (m * d) * ∏ i : Fin m, ∑ s ∈ range (d + 1), φ (h s) * α i ^ s
    let val (i : Fin m) : A := (∑ s ∈ range (d + 1), φ (g s) * α i ^ s) * u i
    φ ((awPhiPoly F m d a g h).coeff 0) = den0 ∧
      ∀ r : ℕ, φ ((awPhiPoly F m d a g h).coeff r) = den0 * (univ.val.map val).esymm r := by
  let hval (i : Fin m) := ∑ s ∈ range (d + 1), φ (h s) * α i ^ s
  let gval (i : Fin m) := ∑ s ∈ range (d + 1), φ (g s) * α i ^ s
  let β (i : Fin m) : Polynomial A :=
    Polynomial.C (φ (a m) ^ d) * (Polynomial.C (hval i) + Polynomial.C (gval i) * Polynomial.X)
  let qPolyA : Polynomial (Polynomial A) := ∑ s ∈ range (d + 1),
    Polynomial.C (Polynomial.C (φ (h s)) + Polynomial.C (φ (g s)) * Polynomial.X) *
      Polynomial.X ^ s
  have hQ_eq (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ m) :
      (∑ j ∈ range (k * d + 1), (qPolyA ^ k).coeff j * Polynomial.C (φ (a m) ^ (k * d - j) *
        if j = 0 then (m : A) else (esymmToPsumPoly m (fun r => φ (a r)) j).coeff (j - 1))) =
      ∑ i : Fin m, β i ^ k := by
    trans ∑ j ∈ range (k * d + 1), ∑ i : Fin m,
        Polynomial.C (φ (a m) ^ (k * d)) * ((qPolyA ^ k).coeff j * Polynomial.C (α i) ^ j)
    · refine sum_congr rfl fun j hj => ?_
      rw [show (if j = 0 then (m : A) else
              (esymmToPsumPoly m (fun r => φ (a r)) j).coeff (j - 1)) =
            φ (a m) ^ j * ∑ i : Fin m, α i ^ j from
          Nat.casesOn j (by simp) fun j => coeff_esymmToPsumPoly α ha (Nat.succ_pos j),
        ← mul_assoc, ← pow_add, Nat.sub_add_cancel (mem_range_succ_iff.1 hj), Polynomial.C_mul,
        map_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun i _ => by
        simp only [Polynomial.C_pow]
        ring
    · rw [sum_comm]
      have hq_deg : (qPolyA ^ k).natDegree ≤ k * d := Polynomial.natDegree_pow_le.trans <|
        Nat.mul_le_mul_left k <| by
          dsimp only [qPolyA]
          nat_degree
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum,
        ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq_deg) (Polynomial.C (α i)),
        Polynomial.eval_pow, show qPolyA.eval (Polynomial.C (α i)) =
          Polynomial.C (hval i) + Polynomial.C (gval i) * Polynomial.X by
            simp only [qPolyA, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X, hval, gval, map_sum, Polynomial.C_mul,
              Polynomial.C_pow]
            simp_rw [add_mul, mul_right_comm _ Polynomial.X _, sum_add_distrib, ← sum_mul],
        mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm d k]
  have hPhiA : awPhiPoly F m d (fun j => φ (a j)) (fun i => φ (g i)) (fun i => φ (h i)) =
      Polynomial.C (φ (a m) ^ (m * d) * ∏ i : Fin m, hval i) *
        ∏ i : Fin m, (1 + Polynomial.C (gval i * u i) * Polynomial.X) := by
    change (psumToEsymmPoly F (R := Polynomial A) m _).coeff m = _
    rw [coeff_psumToEsymmPoly F hm β hQ_eq le_rfl, Finset.esymm_map_val,
      show powersetCard m (univ : Finset (Fin m)) = {univ} by
        simpa only [card_univ, Fintype.card_fin] using powersetCard_self (univ : Finset (Fin m)),
      sum_singleton, prod_congr rfl fun i _ => (show β i =
        Polynomial.C (φ (a m) ^ d * hval i) * (1 + Polynomial.C (gval i * u i) * Polynomial.X) by
          dsimp only [β]
          rw [Polynomial.C_mul, mul_assoc, mul_add (Polynomial.C (hval i)), mul_one,
            ← mul_assoc (Polynomial.C (hval i)), ← Polynomial.C_mul, mul_left_comm (hval i),
            hu i, mul_one]),
      prod_mul_distrib, ← map_prod, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm d m]
  have hcoeff_all (r : ℕ) : φ ((awPhiPoly F m d a g h).coeff r) =
      (φ (a m) ^ (m * d) * ∏ i : Fin m, hval i) *
        (univ.val.map (fun i => gval i * u i)).esymm r := by
    change φ.toRingHom ((awPhiPoly F m d a g h).coeff r) = _
    rw [← Polynomial.coeff_map, map_awPhiPoly_algHom F φ, hPhiA, Polynomial.coeff_C_mul,
      coeff_prod_one_add_C_mul_X]
  exact ⟨by simpa using hcoeff_all 0, hcoeff_all⟩

/-! #### Universal constant-depth Andrews--Wigderson gadget and composed realizations -/

/-- Pack coefficient vectors `(a, g, h)` into `Fin ((m + 1) + (d + 1) + (d + 1))`. -/
@[expose]
def awInputs {α : Type*} {m d : ℕ} (a : Fin (m + 1) → α) (g h : Fin (d + 1) → α) :
    Fin ((m + 1) + (d + 1) + (d + 1)) → α :=
  Fin.append (Fin.append a g) h

@[simp] theorem awInputs_left_left {α : Type*} {m d : ℕ} (a : Fin (m + 1) → α)
    (g h : Fin (d + 1) → α) (j : Fin (m + 1)) :
    awInputs a g h ((Fin.castAdd (d + 1) j).castAdd (d + 1)) = a j := by
  simp [awInputs]

@[simp] theorem awInputs_left_right {α : Type*} {m d : ℕ} (a : Fin (m + 1) → α)
    (g h : Fin (d + 1) → α) (s : Fin (d + 1)) :
    awInputs a g h ((Fin.natAdd (m + 1) s).castAdd (d + 1)) = g s := by
  simp [awInputs]

@[simp] theorem awInputs_right {α : Type*} {m d : ℕ} (a : Fin (m + 1) → α)
    (g h : Fin (d + 1) → α) (s : Fin (d + 1)) :
    awInputs a g h (Fin.natAdd ((m + 1) + (d + 1)) s) = h s := by
  simp [awInputs]

/-- Node-count upper bound for the universal Andrews--Wigderson formula. -/
@[expose] def awUniversalCost (m d : ℕ) : ℕ :=
  4 * (m + d + 3) ^ 18

private theorem natDegree_monicEsymmToPsumPoly_le {R : Type*} [CommRing R] (m : ℕ)
    (e : ℕ → R) (k : ℕ) :
    (monicEsymmToPsumPoly m e k).natDegree ≤ m * k + m := by
  unfold monicEsymmToPsumPoly
  set E : Polynomial R := ∑ j ∈ Icc 1 m, Polynomial.C ((-1) ^ (j - 1) * e j) * Polynomial.X ^ j
  have hEdeg : E.natDegree ≤ m := by
    nat_degree
    exact (mem_Icc.1 ‹_›).2
  have hGdeg : (∑ ℓ ∈ range k, E ^ ℓ).natDegree ≤ m * k := by
    nat_degree
    exact (Nat.mul_le_mul_right m (mem_range.1 ‹_›).le).trans_eq (mul_comm _ _)
  nat_degree

/-- Degree bound on the Andrews--Wigderson generating polynomial:
`(awPhiPoly F m d a g h).natDegree ≤ m`. -/
theorem natDegree_awPhiPoly_le (F : Type*) [Field F] {R : Type*} [CommRing R]
    [Algebra F R] (m d : ℕ) (a g h : ℕ → R) :
    (awPhiPoly F m d a g h).natDegree ≤ m := by
  have hpow_deg {p : Polynomial (Polynomial R)} {c₁ c₂ : ℕ}
      (hp : ∀ u, (p.coeff u).natDegree ≤ c₁ * u + c₂) (k : ℕ) :
      ∀ u, ((p ^ k).coeff u).natDegree ≤ c₁ * u + k * c₂ := by
    induction k with
    | zero =>
      intro u
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs <;> simp
    | succ k ih =>
      intro u
      rw [pow_succ, Polynomial.coeff_mul]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun uv huv =>
        Polynomial.natDegree_mul_le.trans <| (Nat.add_le_add (ih uv.1) (hp uv.2)).trans_eq <| by
          rw [← mem_antidiagonal.1 huv]
          ring
  have halg (x : F) : (algebraMap F (Polynomial R) x).natDegree = 0 := by
    simp [IsScalarTower.algebraMap_apply F R (Polynomial R), Polynomial.algebraMap_eq]
  unfold awPhiPoly psumToEsymmPoly
  dsimp only
  set qPoly : Polynomial (Polynomial R) := ∑ i ∈ range (d + 1),
    Polynomial.C (Polynomial.C (h i) + Polynomial.C (g i) * Polynomial.X) * Polynomial.X ^ i
  have hqX_deg (k j : ℕ) : ((qPoly ^ k).coeff j).natDegree ≤ k := by
    simpa using hpow_deg (p := qPoly) (c₁ := 0) (c₂ := 1) (fun u => by
      simp only [qPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, sum_ite_eq]
      split_ifs
      · nat_degree
      · simp) k j
  set L : Polynomial (Polynomial R) := ∑ k ∈ Icc 1 m,
    Polynomial.C (algebraMap F (Polynomial R) ((-1 : F) ^ (k - 1) * (k : F)⁻¹) *
      ∑ j ∈ range (k * d + 1), (qPoly ^ k).coeff j * Polynomial.C (a m ^ (k * d - j) *
        if j = 0 then (m : R) else (esymmToPsumPoly m a j).coeff (j - 1))) * Polynomial.X ^ k
  have hL1 (u : ℕ) : (L.coeff u).natDegree ≤ 1 * u + 0 := by
    simp only [L, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, sum_ite_eq, one_mul, add_zero]
    split_ifs
    · exact Polynomial.natDegree_mul_le.trans <| (Nat.add_le_add (halg _).le
        (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => Polynomial.natDegree_mul_le.trans
          ((Nat.add_le_add (hqX_deg u j) (Polynomial.natDegree_C _).le).trans_eq (add_zero _)))
        ).trans_eq (zero_add _)
    · simp
  rw [Polynomial.finsetSum_coeff]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun ℓ _ => by
    rw [Polynomial.coeff_C_mul]
    exact Polynomial.natDegree_mul_le.trans <|
      (Nat.add_le_add (halg _).le (by simpa using hpow_deg hL1 ℓ m)).trans_eq (zero_add _)

private noncomputable def awInA {F : Type*} (m d j : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if hj : j < m + 1 then .input ((Fin.castAdd (d + 1) ⟨j, hj⟩).castAdd (d + 1)) else SPFormula.zero

private noncomputable def awInG {F : Type*} (m d s : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if hs : s < d + 1 then .input ((Fin.natAdd (m + 1) ⟨s, hs⟩).castAdd (d + 1)) else SPFormula.zero

private noncomputable def awInH {F : Type*} (m d s : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if hs : s < d + 1 then .input (Fin.natAdd ((m + 1) + (d + 1)) ⟨s, hs⟩) else SPFormula.zero

private noncomputable def awETilde {F : Type*} [Ring F] (m d j : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if j = 0 then SPFormula.const 1
  else if j ≤ m then
    SPFormula.add ![(-1 : F) ^ j] ![SPFormula.prodOn (range (j - 1 + 1)) fun s =>
      if s = 0 then awInA m d (m - j) else awInA m d m]
  else SPFormula.zero

private noncomputable def awRootPsumF {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m))) (j : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if j = 0 then SPFormula.const (m : F)
  else if hj : j ≤ m * d then
    let nodes := hchar.natNodes (r := m * j + m)
      (le_trans (Nat.add_le_add_right ((Nat.mul_le_mul_left m hj).trans_eq (by ring)) m)
        (le_max_right _ _))
    SPFormula.interpScalar nodes (j - 1) fun idx =>
      let τ := nodes idx
      SPFormula.mul ![SPFormula.sumOn (Icc 1 m)
          (fun b => (-1 : F) ^ (b - 1) * (b : F) * τ ^ (b - 1)) (awETilde m d),
        SPFormula.sumOn (range j) (fun _ => 1) fun ℓ =>
          SPFormula.prodOn (range ℓ) fun _ =>
            SPFormula.sumOn (Icc 1 m) (fun b => (-1 : F) ^ (b - 1) * τ ^ b) (awETilde m d)]
  else SPFormula.zero

private noncomputable def awQkCoeff {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m))) (w : F) (k j : ℕ)
    (hk : k ≤ m) : SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  let nodes := hchar.natNodes (r := k * d)
    (le_trans (Nat.mul_le_mul_right d (hk.trans (sq m ▸ Nat.le_mul_self m)))
      (le_trans (Nat.le_add_right _ m) (le_max_right _ _)))
  SPFormula.interpScalar nodes j fun idx =>
    let ζ := nodes idx
    SPFormula.prodOn (range k) fun _ => SPFormula.add ![1, w]
      ![SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInH m d),
        SPFormula.sumOn (range (d + 1)) (fun s => ζ ^ s) (awInG m d)]

private noncomputable def awQkAt {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m))) (w : F) (k : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  if hk : k ≤ m then
    SPFormula.sumOn (range (k * d + 1)) (fun _ => 1) fun j =>
      SPFormula.prodOn (range (k * d - j + 2)) fun idx =>
        if idx = 0 then awQkCoeff m d hchar w k j hk
        else if idx = 1 then awRootPsumF m d hchar j else awInA m d m
  else SPFormula.zero

/-- Universal `SPFormula` over the `(m + 1) + 2(d + 1)` formal coefficient variables computing
`[w ^ r] awPhiPoly` in product-depth at most `5`, depth at most `15`, and polynomial node count. -/
noncomputable def awUniversalFormula {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m))) (r : ℕ) :
    SPFormula F ((m + 1) + (d + 1) + (d + 1)) :=
  let wNodes := hchar.natNodes (r := m)
    (le_trans (sq m ▸ Nat.le_mul_self m) (le_max_left _ _))
  let γNodes := hchar.natNodes (r := m ^ 2) (le_max_left _ _)
  SPFormula.interpScalar wNodes r fun iw =>
    let w := wNodes iw
    SPFormula.interpScalar γNodes m fun iγ =>
      let γ := γNodes iγ
      SPFormula.sumOn (range (m + 1)) (fun ℓ => (ℓ.factorial : F)⁻¹) fun ℓ =>
        SPFormula.prodOn (range ℓ) fun _ =>
          SPFormula.sumOn (Icc 1 m) (fun k => (-1 : F) ^ (k - 1) * (k : F)⁻¹ * γ ^ k)
            (awQkAt m d hchar w)

theorem polynomial_awUniversalFormula {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m))) (r : ℕ) :
    (awUniversalFormula m d hchar r).polynomial =
      (awPhiPoly F m d
        (fun j => if hj : j < m + 1 then X ((Fin.castAdd (d + 1) ⟨j, hj⟩).castAdd (d + 1)) else 0)
        (fun s => if hs : s < d + 1 then X ((Fin.natAdd (m + 1) ⟨s, hs⟩).castAdd (d + 1)) else 0)
        (fun s => if hs : s < d + 1 then X (Fin.natAdd ((m + 1) + (d +
          1)) ⟨s, hs⟩) else 0)).coeff r := by
  let K_in := (m + 1) + (d + 1) + (d + 1)
  set aP : ℕ → MvPolynomial (Fin K_in) F := fun j =>
    if hj : j < m + 1 then X ((Fin.castAdd (d + 1) ⟨j, hj⟩).castAdd (d + 1)) else 0
  set gP : ℕ → MvPolynomial (Fin K_in) F := fun s =>
    if hs : s < d + 1 then X ((Fin.natAdd (m + 1) ⟨s, hs⟩).castAdd (d + 1)) else 0
  set hP : ℕ → MvPolynomial (Fin K_in) F := fun s =>
    if hs : s < d + 1 then X (Fin.natAdd ((m + 1) + (d + 1)) ⟨s, hs⟩) else 0
  have hin {p : Prop} [Decidable p] (i : p → Fin K_in) :
      ((if h : p then Formula.input (i h) else SPFormula.zero) : SPFormula F K_in).polynomial =
        if h : p then X (i h) else 0 := by split_ifs <;> simp
  have heTilde {b : ℕ} (hb : b ∈ Icc 1 m) :
      (awETilde m d b : SPFormula F K_in).polynomial = (-1) ^ b * aP m ^ (b - 1) * aP (m - b) := by
    simp only [awETilde, awInA, aP, hin, ite_eq_right (Nat.ne_of_gt (mem_Icc.1 hb).1),
      ite_eq_left (mem_Icc.1 hb).2, SPFormula.polynomial_add, Fin.sum_univ_one,
      Matrix.cons_val_zero, SPFormula.polynomial_prodOn, prod_range_succ', ↓reduceIte,
      Nat.succ_ne_zero, prod_const, card_range, map_pow, map_neg, map_one]
    ring
  have hrootPsumF (j : ℕ) (hj : j ≤ m * d) : (awRootPsumF m d hchar j).polynomial =
      if j = 0 then (m : MvPolynomial (Fin K_in) F)
      else (esymmToPsumPoly m aP j).coeff (j - 1) := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [awRootPsumF]
    · simp only [awRootPsumF, ite_eq_right hj0, dite_eq_left hj]
      refine SPFormula.polynomial_interpScalar _ (j - 1)
        (natDegree_monicEsymmToPsumPoly_le m _ j) fun idx => ?_
      simp only [esymmToPsumPoly, monicEsymmToPsumPoly, SPFormula.polynomial_mul, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, SPFormula.polynomial_sumOn,
        SPFormula.polynomial_prodOn, prod_const, card_range, Polynomial.eval_mul,
        Polynomial.eval_finsetSum, Polynomial.eval_pow, map_one, one_mul, Polynomial.derivative_sub,
        Polynomial.derivative_one, zero_sub, neg_neg, map_sum, Polynomial.derivative_C_mul_X_pow]
      refine congrArg₂ (· * ·) (sum_congr rfl fun b hb => ?_)
        (sum_congr rfl fun ℓ _ => congrArg (· ^ ℓ) (sum_congr rfl fun b hb => ?_))
      all_goals
        rw [heTilde hb]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_natCast, map_mul, map_pow,
          map_neg, map_one, map_natCast]
        ring
  refine SPFormula.polynomial_interpScalar _ r (natDegree_awPhiPoly_le F m d aP gP hP) fun iw => ?_
  set w := hchar.natNodes (r := m) (le_trans (sq m ▸ Nat.le_mul_self m) (le_max_left _ _)) iw
  let evW : Polynomial (MvPolynomial (Fin K_in) F) →ₐ[F] MvPolynomial (Fin K_in) F :=
    (Polynomial.aeval (C w : MvPolynomial (Fin K_in) F)).restrictScalars F
  let qPolyR : Polynomial (Polynomial (MvPolynomial (Fin K_in) F)) := ∑ s ∈ range (d + 1),
    Polynomial.C (Polynomial.C (hP s) + Polynomial.C (gP s) * Polynomial.X) * Polynomial.X ^ s
  rw [show (awPhiPoly F m d aP gP hP).eval (C w) =
      (psumToEsymmPoly F m (fun k => evW (∑ j ∈ range (k * d + 1), (qPolyR ^ k).coeff j *
        Polynomial.C (aP m ^ (k * d - j) * if j = 0 then (m : MvPolynomial (Fin K_in) F)
          else (esymmToPsumPoly m aP j).coeff (j - 1))))).coeff m by
    change evW.toRingHom ((psumToEsymmPoly F (R := Polynomial _) m _).coeff m) = _
    rw [← Polynomial.coeff_map, map_psumToEsymmPoly]]
  refine SPFormula.polynomial_interpScalar _ m (natDegree_psumToEsymmPoly_le F m _) fun iγ => ?_
  simp only [psumToEsymmPoly, SPFormula.polynomial_sumOn, SPFormula.polynomial_prodOn, prod_const,
    card_range, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, algebraMap_eq]
  refine sum_congr rfl fun ℓ _ => congrArg (C (ℓ.factorial : F)⁻¹ * ·)
    (congrArg (· ^ ℓ) (sum_congr rfl fun k hk => ?_))
  have hkm : k ≤ m := (mem_Icc.1 hk).2
  suffices hQk : (awQkAt m d hchar w k).polynomial = evW _ by
    rw [hQk, map_mul, map_pow]
    ring
  simp only [awQkAt, dite_eq_left hkm, SPFormula.polynomial_sumOn, SPFormula.polynomial_prodOn,
    evW, map_sum, map_mul, AlgHom.coe_restrictScalars', Polynomial.aeval_C, map_one, one_mul]
  refine sum_congr rfl fun j hj => ?_
  have hcoeff_j : (awQkCoeff m d hchar w k j hkm).polynomial = evW ((qPolyR ^ k).coeff j) := by
    rw [← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, Polynomial.map_pow]
    refine SPFormula.polynomial_interpScalar _ j (Polynomial.natDegree_pow_le.trans <|
      Nat.mul_le_mul_left k <| Polynomial.natDegree_map_le.trans (by
        dsimp only [qPolyR]
        nat_degree)) fun iζ => ?_
    simp only [qPolyR, evW, awInH, awInG, hP, gP, hin, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_pow,
      Polynomial.eval_finsetSum, SPFormula.polynomial_prodOn, prod_const, card_range,
      SPFormula.polynomial_add, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      SPFormula.polynomial_sumOn, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      map_one, one_mul, mul_sum, ← sum_add_distrib]
    exact congrArg (· ^ k) (sum_congr rfl fun s _ => by
      simp only [AlgHom.coe_toRingHom, AlgHom.coe_restrictScalars', map_add, map_mul,
        Polynomial.aeval_C, Polynomial.aeval_X, map_pow, Algebra.algebraMap_self, RingHom.id_apply]
      ring)
  rw [prod_range_succ', prod_range_succ', prod_congr rfl fun _ _ => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), awInA, hin],
    prod_const, card_range]
  simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte, hcoeff_j, aP, evW,
    AlgHom.coe_restrictScalars', Algebra.algebraMap_self, RingHom.id_apply,
    hrootPsumF j ((mem_range_succ_iff.1 hj).trans (Nat.mul_le_mul_right d hkm))]
  ring

theorem productDepth_awUniversalFormula_le {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m))) (r : ℕ) :
    (awUniversalFormula m d hchar r).productDepth ≤ 5 := by
  have hin {p : Prop} [Decidable p] (i : p → Fin ((m + 1) + (d + 1) + (d + 1))) :
      ((if h : p then Formula.input (i h) else SPFormula.zero) :
        SPFormula F ((m + 1) + (d + 1) + (d + 1))).productDepth = 0 := by split_ifs <;> simp
  have heTilde (j : ℕ) : (awETilde (F := F) m d j).productDepth ≤ 1 := by
    unfold awETilde
    split_ifs
    · simp
    · simpa [SPFormula.productDepth_add] using SPFormula.productDepth_prodOn_le fun _ _ => by
        split_ifs <;> simp only [awInA, hin, le_rfl]
    · simp
  refine SPFormula.productDepth_interpScalar_le _ r fun _ =>
    SPFormula.productDepth_interpScalar_le _ m fun _ =>
      SPFormula.productDepth_sumOn_le _ fun _ _ => SPFormula.productDepth_prodOn_le fun _ _ =>
        SPFormula.productDepth_sumOn_le _ fun _ _ => ?_
  unfold awQkAt
  split_ifs with hk
  · refine SPFormula.productDepth_sumOn_le _ fun j _ =>
      SPFormula.productDepth_prodOn_le fun _ _ => ?_
    split_ifs
    · exact (SPFormula.productDepth_interpScalar_le _ j (Δ := 1) fun _ =>
        SPFormula.productDepth_prodOn_le fun _ _ => (SPFormula.productDepth_add ..).le.trans <|
          Finset.sup_le fun
            | ⟨0, _⟩, _ => SPFormula.productDepth_sumOn_le _ fun _ _ => (hin _).le
            | ⟨1, _⟩, _ => SPFormula.productDepth_sumOn_le _ fun _ _ => (hin _).le
        ).trans (by omega)
    · unfold awRootPsumF
      split_ifs
      · simp
      · refine SPFormula.productDepth_interpScalar_le _ (j - 1) fun _ =>
          (SPFormula.productDepth_mul _).le.trans <| Nat.add_le_add_right ?_ 1
        simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨(SPFormula.productDepth_sumOn_le _ fun b _ => heTilde b).trans (by omega),
          SPFormula.productDepth_sumOn_le _ fun _ _ => SPFormula.productDepth_prodOn_le fun _ _ =>
            SPFormula.productDepth_sumOn_le _ fun b _ => heTilde b⟩
      · simp
    · simp only [awInA, hin, Nat.zero_le]
  · simp

theorem depth_awUniversalFormula_le {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m))) (r : ℕ) :
    (awUniversalFormula m d hchar r).depth ≤ 15 := by
  have hin {p : Prop} [Decidable p] (i : p → Fin ((m + 1) + (d + 1) + (d + 1))) :
      ((if h : p then Formula.input (i h) else SPFormula.zero) :
        SPFormula F ((m + 1) + (d + 1) + (d + 1))).depth ≤ 1 := by
    split_ifs <;> simp [SPFormula.zero, Formula.depth_gate]
  have heTilde (j : ℕ) : (awETilde (F := F) m d j).depth ≤ 3 := by
    unfold awETilde
    split_ifs
    · simp [SPFormula.const, Formula.depth_gate]
    · rw [SPFormula.add, Formula.depth_gate]
      refine Nat.add_le_add_right ?_ 1
      simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_one,
        Matrix.cons_val_zero]
      exact SPFormula.depth_prodOn_le (D := 1) fun _ _ => by split_ifs <;> exact hin _
    · simp [SPFormula.zero, Formula.depth_gate]
  refine SPFormula.depth_interpScalar_le _ r (B := 14) fun _ =>
    SPFormula.depth_interpScalar_le _ m (B := 13) fun _ =>
      SPFormula.depth_sumOn_le _ (D := 12) fun _ _ => SPFormula.depth_prodOn_le (D := 11)
        fun _ _ => SPFormula.depth_sumOn_le _ (D := 10) fun _ _ => ?_
  unfold awQkAt
  split_ifs with hk
  · refine SPFormula.depth_sumOn_le _ (D := 9) fun j _ =>
      SPFormula.depth_prodOn_le (D := 8) fun _ _ => ?_
    split_ifs
    · exact (SPFormula.depth_interpScalar_le _ j (B := 4) fun _ =>
        SPFormula.depth_prodOn_le (D := 3) fun _ _ => (Formula.depth_gate ..).le.trans <|
          Nat.add_le_add_right (Finset.sup_le fun
            | ⟨0, _⟩, _ => SPFormula.depth_sumOn_le _ (D := 1) fun _ _ => hin _
            | ⟨1, _⟩, _ => SPFormula.depth_sumOn_le _ (D := 1) fun _ _ => hin _) 1).trans (by omega)
    · unfold awRootPsumF
      split_ifs
      · simp [SPFormula.const, Formula.depth_gate]
      · refine SPFormula.depth_interpScalar_le _ (j - 1) (B := 7) fun _ =>
          (Formula.depth_gate ..).le.trans <| Nat.add_le_add_right ?_ 1
        simp only [Finset.sup_le_iff, mem_univ, forall_true_left, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨(SPFormula.depth_sumOn_le _ (D := 3) fun b _ => heTilde b).trans (by omega),
          SPFormula.depth_sumOn_le _ (D := 5) fun _ _ => SPFormula.depth_prodOn_le (D := 4)
            fun _ _ => SPFormula.depth_sumOn_le _ (D := 3) fun b _ => heTilde b⟩
      · simp [SPFormula.zero, Formula.depth_gate]
    · exact (hin _).trans (by omega)
  · simp [SPFormula.zero, Formula.depth_gate]

private theorem nodeCount_dite_input {F : Type*} {n : ℕ} {p : Prop} [Decidable p]
    (i : p → Fin n) :
    (if h : p then Formula.input (i h) else SPFormula.zero (K := F)).nodeCount = 1 := by
  split_ifs <;> simp

private theorem nodeCount_sumOn_le {F ι : Type*} {n : ℕ} (s : Finset ι) (c : ι → F)
    (f : ι → SPFormula F n) {B : ℕ} (hf : ∀ i ∈ s, (f i).nodeCount ≤ B) :
    (SPFormula.sumOn s c f).nodeCount ≤ #s * B + 1 :=
  (SPFormula.nodeCount_sumOn ..).le.trans <|
    Nat.add_le_add_right ((sum_le_card_nsmul s _ B hf).trans_eq (smul_eq_mul _ _)) 1

private theorem nodeCount_prodOn_range_le {F : Type*} {n : ℕ} (k : ℕ)
    (f : ℕ → SPFormula F n) {B : ℕ} (hf : ∀ i < k, (f i).nodeCount ≤ B) :
    (SPFormula.prodOn (range k) f).nodeCount ≤ k * B + 1 :=
  (SPFormula.nodeCount_prodOn ..).le.trans <| Nat.add_le_add_right
    ((sum_le_card_nsmul (range k) _ B fun i hi => hf i (mem_range.1 hi)).trans_eq (by simp)) 1

theorem nodeCount_awUniversalFormula_le {F : Type*} [Field F] (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m))) (r : ℕ) :
    (awUniversalFormula m d hchar r).nodeCount ≤ awUniversalCost m d := by
  unfold awUniversalCost
  generalize hM_eq : m + d + 3 = M
  have ⟨hM3, hM1, hmM, hdM⟩ : 3 ≤ M ∧ 1 ≤ M ∧ m + 1 ≤ M ∧ d + 1 ≤ M := by omega
  have h1 (k : ℕ) : 1 ≤ M ^ k := Nat.one_le_pow k M hM1
  have hsub (c a b : ℕ) (hc : 1 ≤ c) (ha : a ≤ M - 1) : a * (c * M ^ b) + 1 ≤ c * M ^ (b + 1) :=
    (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (hc.trans (Nat.le_mul_of_pos_right c (h1 b)))
      ).trans_eq (by rw [← Nat.add_one_mul, Nat.sub_add_cancel hM1, mul_left_comm, ← pow_succ'])
  have hM3p (a' : ℕ) {c a k : ℕ} (ha : a + k = a') (hc : c ≤ 3 ^ k) : c * M ^ a ≤ M ^ a' :=
    ha ▸ (Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hM3 k))).trans_eq
      (by rw [mul_comm, ← pow_add])
  have hpow {c k b a : ℕ} (ha : a ≤ M ^ k) : a * (c * M ^ b) + 1 ≤ (c + 1) * M ^ (b + k) :=
    (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (h1 (b + k))).trans_eq
      (by rw [mul_left_comm, ← pow_add, add_comm k b, add_mul, one_mul])
  have hmdM2 : m * d + 1 ≤ M ^ 2 :=
    (Nat.add_le_add_right (Nat.mul_le_mul (by omega : m ≤ M - 1) (by omega : d ≤ M)) 1).trans
      (by simpa [sq] using hsub 1 (M - 1) 1 le_rfl le_rfl)
  have heTilde (j : ℕ) : (awETilde (F := F) m d j).nodeCount ≤ M := by
    unfold awETilde
    split_ifs <;> try simpa using hM1
    rw [SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_one, Matrix.cons_val_zero]
    exact (Nat.add_le_add_right (nodeCount_prodOn_range_le _ (B := 1) _ fun _ _ => by
      split_ifs <;> simp only [awInA, nodeCount_dite_input, le_rfl]) 1).trans (by omega)
  have hroot (j : ℕ) : (awRootPsumF m d hchar j).nodeCount ≤ M ^ 10 := by
    unfold awRootPsumF
    split_ifs with h0 hj <;> try simpa using h1 10
    have hlin (c : ℕ → F) : (SPFormula.sumOn (Icc 1 m) c (awETilde m d)).nodeCount ≤ M ^ 2 :=
      (nodeCount_sumOn_le _ _ _ fun b _ => heTilde b).trans
        (by simpa [sq] using hsub 1 m 1 le_rfl (by omega))
    have hjM2 : j ≤ M ^ 2 := hj.trans (by omega)
    refine (SPFormula.nodeCount_interpScalar_le _ (j - 1) (S := 2 * M ^ 6) fun _ => ?_).trans
      ((hpow (k := 3) ((Nat.add_le_add (Nat.mul_le_mul (by omega : m ≤ M - 1) hjM2)
          (hmM.trans (Nat.le_self_pow (n := 2) (by decide) M))).trans_eq (by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hM1]
            ring))).trans (hM3p 10 (a := 9) (k := 1) rfl (by norm_num)))
    simp only [SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine (Nat.add_le_add_right (Nat.add_le_add (hlin _) (d := M ^ 6 + M ^ 2 + 1)
      (((nodeCount_sumOn_le (range j) _ _ (B := M ^ 4 + 1) fun ℓ hℓ =>
        (nodeCount_prodOn_range_le ℓ _ fun _ _ => hlin _).trans <| Nat.add_le_add_right
          ((Nat.mul_le_mul_right (M ^ 2) ((mem_range.1 hℓ).le.trans hjM2)).trans_eq (by ring))
          1).trans_eq (by rw [card_range])).trans <|
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hjM2) 1).trans_eq (by ring))) 1).trans
      (by linarith [hM3p 6 (c := 4) (a := 2) (k := 4) rfl (by norm_num), h1 2])
  unfold awUniversalFormula
  refine (SPFormula.nodeCount_interpScalar_le _ r (S := 4 * M ^ 17) fun iw => ?_).trans
    (hsub 4 (m + 1) 17 (by omega) (by omega))
  set w := hchar.natNodes (r := m) (le_trans (sq m ▸ Nat.le_mul_self m) (le_max_left _ _)) iw
  have hQk (k : ℕ) : (awQkAt m d hchar w k).nodeCount ≤ 2 * M ^ 12 := by
    unfold awQkAt
    split_ifs with hk <;>
      try simpa using (h1 12).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2))
    have hkdM2 : k * d + 1 ≤ M ^ 2 :=
      (Nat.add_le_add_right (Nat.mul_le_mul_right d hk) 1).trans hmdM2
    refine ((nodeCount_sumOn_le (range (k * d + 1)) _ _ (B := M ^ 10 + 5 * M ^ 4) fun j _ => ?_
        ).trans_eq (by rw [card_range])).trans ?_
    · rw [SPFormula.nodeCount_prodOn, sum_range_succ', sum_range_succ']
      simp only [↓reduceIte, Nat.succ_ne_zero]
      rw [sum_congr rfl fun _ _ => by rw [ite_eq_right (by omega), awInA, nodeCount_dite_input]]
      simp only [sum_const, card_range, smul_eq_mul, mul_one]
      have hqkC : (awQkCoeff m d hchar w k j hk).nodeCount ≤ 4 * M ^ 4 :=
        (SPFormula.nodeCount_interpScalar_le _ _ (S := 3 * M ^ 2) fun _ =>
          (nodeCount_prodOn_range_le k _ (B := 2 * M) fun _ _ => by
            simp only [SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, SPFormula.nodeCount_sumOn, awInH, awInG,
              nodeCount_dite_input, sum_const, card_range, smul_eq_mul, mul_one]
            omega).trans (by
              simpa only [pow_one] using hpow (c := 2) (b := 1) (k := 1)
                ((by omega : k ≤ M).trans_eq (pow_one M).symm))).trans
          (hpow (c := 3) (b := 2) hkdM2)
      linarith [Nat.sub_le (k * d) j, hroot j,
        hM3p 4 (c := 2) (a := 2) (k := 2) rfl (by norm_num), h1 2]
    · linarith [(Nat.mul_le_mul_right (M ^ 10 + 5 * M ^ 4) hkdM2).trans_eq
          (show M ^ 2 * (M ^ 10 + 5 * M ^ 4) = M ^ 12 + 5 * M ^ 6 by ring),
        hM3p 12 (c := 6) (a := 6) (k := 6) rfl (by norm_num), h1 6]
  refine (SPFormula.nodeCount_interpScalar_le _ m (S := 3 * M ^ 15) fun _ => ?_).trans
    (hpow ((Nat.add_le_add_left (by omega : 1 ≤ 2 * m + 1) (m ^ 2)).trans
      ((show m ^ 2 + (2 * m + 1) = (m + 1) ^ 2 by ring) ▸ Nat.pow_le_pow_left hmM 2)))
  exact ((nodeCount_sumOn_le (range (m + 1)) _ _ (B := 2 * M ^ 14) fun ℓ hℓ =>
    (nodeCount_prodOn_range_le ℓ _ fun _ _ =>
      (nodeCount_sumOn_le (Icc 1 m) _ _ fun k _ => hQk k).trans
        (by simpa using hsub 2 m 12 (by omega) (by omega))).trans
      ((Nat.add_le_add_right (Nat.mul_le_mul ((mem_range.1 hℓ).le.trans (by omega : m + 1 ≤ M - 1))
        le_rfl) 1).trans (hsub 2 (M - 1) 13 (by omega) le_rfl))).trans_eq
    (by rw [card_range])).trans <| (hsub 2 (m + 1) 14 (by omega) (by omega)).trans
      (Nat.mul_le_mul_right (M ^ 15) (by omega : 2 ≤ 3))

/-- `SPFormula` computing `[w ^ r] awPhiPoly` by substituting `(aF, gF, hF)` into
`awUniversalFormula`. -/
noncomputable def awGeneralFormula {F : Type*} [Field F] {N : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m)))
    (aF : Fin (m + 1) → SPFormula F N)
    (gF hF : Fin (d + 1) → SPFormula F N) (r : ℕ) : SPFormula F N :=
  SPFormula.substFormula (awInputs aF gF hF) (awUniversalFormula m d hchar r)

/-- `SPCircuit` computing `[w ^ r] awPhiPoly` by DAG-composing `(aC, gC, hC)` into
`(awUniversalFormula ...).toCircuit` without unfolding `(aC, gC, hC)`. -/
noncomputable def awGeneralCircuit {F : Type*} [Field F] {N : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m)))
    (aC : Fin (m + 1) → SPCircuit F N)
    (gC hC : Fin (d + 1) → SPCircuit F N) (r : ℕ) : SPCircuit F N :=
  SPCircuit.substCircuit (awInputs aC gC hC) (awUniversalFormula m d hchar r).toCircuit

/-- Evaluating `awUniversalFormula` at packed polynomial inputs `awInputs aP gP hP` yields
`[w ^ r] awPhiPoly F m d aP gP hP` (used directly by border factor closure in `#14351`). -/
theorem aeval_awInputs_awUniversal {F : Type*} [Field F] {N : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m)))
    (aP : Fin (m + 1) → MvPolynomial (Fin N) F) (gP hP : Fin (d + 1) → MvPolynomial (Fin N) F)
    (r : ℕ) :
    aeval (awInputs aP gP hP) (awUniversalFormula m d hchar r).polynomial =
      (awPhiPoly F m d
        (fun j => if hj : j < m + 1 then aP ⟨j, hj⟩ else 0)
        (fun s => if hs : s < d + 1 then gP ⟨s, hs⟩ else 0)
        (fun s => if hs : s < d + 1 then hP ⟨s, hs⟩ else 0)).coeff r := by
  rw [polynomial_awUniversalFormula]
  change (aeval (awInputs aP gP hP)).toRingHom ((awPhiPoly F m d _ _ _).coeff r) = _
  rw [← Polynomial.coeff_map, map_awPhiPoly_algHom F (aeval (awInputs aP gP hP))]
  exact congrArg (fun p : Polynomial _ => p.coeff r)
    (congr (congr (congrArg (awPhiPoly F m d)
      (funext fun _ => by split_ifs <;> simp only [aeval_X, awInputs_left_left, map_zero]))
      (funext fun _ => by split_ifs <;> simp only [aeval_X, awInputs_left_right, map_zero]))
      (funext fun _ => by split_ifs <;> simp only [aeval_X, awInputs_right, map_zero]))

private theorem awInputs_comp {α β : Type*} {m d : ℕ} (f : α → β)
    (a : Fin (m + 1) → α) (g h : Fin (d + 1) → α) :
    (fun i => f (awInputs a g h i)) = awInputs (f ∘ a) (f ∘ g) (f ∘ h) :=
  funext (Fin.addCases (Fin.addCases (fun _ => by simp) (fun _ => by simp)) fun _ => by simp)

theorem polynomial_awGeneralFormula {F : Type*} [Field F] {N : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m)))
    (aF : Fin (m + 1) → SPFormula F N) (gF hF : Fin (d + 1) → SPFormula F N) (r : ℕ) :
    (awGeneralFormula m d hchar aF gF hF r).polynomial =
      (awPhiPoly F m d (fun j => if hj : j < m + 1 then (aF ⟨j, hj⟩).polynomial else 0)
        (fun s => if hs : s < d + 1 then (gF ⟨s, hs⟩).polynomial else 0)
        (fun s => if hs : s < d + 1 then (hF ⟨s, hs⟩).polynomial else 0)).coeff r := by
  rw [awGeneralFormula, SPFormula.polynomial_substFormula, awInputs_comp SPFormula.polynomial]
  exact aeval_awInputs_awUniversal m d hchar _ _ _ r

theorem polynomial_awGeneralCircuit {F : Type*} [Field F] {N : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m)))
    (aC : Fin (m + 1) → SPCircuit F N) (gC hC : Fin (d + 1) → SPCircuit F N) (r : ℕ) :
    (awGeneralCircuit m d hchar aC gC hC r).polynomial =
      (awPhiPoly F m d (fun j => if hj : j < m + 1 then (aC ⟨j, hj⟩).polynomial else 0)
        (fun s => if hs : s < d + 1 then (gC ⟨s, hs⟩).polynomial else 0)
        (fun s => if hs : s < d + 1 then (hC ⟨s, hs⟩).polynomial else 0)).coeff r := by
  rw [awGeneralCircuit, SPCircuit.polynomial_substCircuit, SPCircuit.polynomial_toCircuit,
    awInputs_comp SPCircuit.polynomial]
  exact aeval_awInputs_awUniversal m d hchar _ _ _ r

private theorem awInputs_forall_bound {α : Type*} {m d B : ℕ} (cost : α → ℕ)
    {a : Fin (m + 1) → α} {g h : Fin (d + 1) → α}
    (ha : ∀ j, cost (a j) ≤ B) (hg : ∀ s, cost (g s) ≤ B) (hh : ∀ s, cost (h s) ≤ B) :
    ∀ i, cost (awInputs a g h i) ≤ B :=
  Fin.addCases (Fin.addCases (fun j => by simpa using ha j) (fun s => by simpa using hg s))
    (fun s => by simpa using hh s)

theorem productDepth_awGeneralFormula_le {F : Type*} [Field F] {N Δ : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m)))
    {aF : Fin (m + 1) → SPFormula F N} {gF hF : Fin (d + 1) → SPFormula F N}
    (ha : ∀ j, (aF j).productDepth ≤ Δ) (hg : ∀ s, (gF s).productDepth ≤ Δ)
    (hh : ∀ s, (hF s).productDepth ≤ Δ) (r : ℕ) :
    (awGeneralFormula m d hchar aF gF hF r).productDepth ≤ Δ + 5 :=
  (SPFormula.productDepth_substFormula_le
    (awInputs_forall_bound SPFormula.productDepth ha hg hh) _).trans <|
    (Nat.add_le_add_right (productDepth_awUniversalFormula_le m d hchar r) Δ).trans_eq
      (add_comm _ _)

theorem nodeCount_awGeneralFormula_le {F : Type*} [Field F] {N S : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m)))
    {aF : Fin (m + 1) → SPFormula F N} {gF hF : Fin (d + 1) → SPFormula F N}
    (ha : ∀ j, (aF j).nodeCount ≤ S) (hg : ∀ s, (gF s).nodeCount ≤ S)
    (hh : ∀ s, (hF s).nodeCount ≤ S) (r : ℕ) :
    (awGeneralFormula m d hchar aF gF hF r).nodeCount ≤ awUniversalCost m d * S :=
  (SPFormula.nodeCount_substFormula_le (awInputs_forall_bound Formula.nodeCount ha hg hh)
      ((Formula.nodeCount_pos (aF 0)).trans_le (ha 0)) _).trans
    (Nat.mul_le_mul_right S (nodeCount_awUniversalFormula_le m d hchar r))

theorem productDepth_awGeneralCircuit_le {F : Type*} [Field F] {N Δ : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m)))
    {aC : Fin (m + 1) → SPCircuit F N} {gC hC : Fin (d + 1) → SPCircuit F N}
    (ha : ∀ j, (aC j).productDepth ≤ Δ) (hg : ∀ s, (gC s).productDepth ≤ Δ)
    (hh : ∀ s, (hC s).productDepth ≤ Δ) (r : ℕ) :
    (awGeneralCircuit m d hchar aC gC hC r).productDepth ≤ Δ + 5 :=
  (SPCircuit.productDepth_substCircuit_le
    (awInputs_forall_bound SPCircuit.productDepth ha hg hh) _).trans <|
    (Nat.add_le_add_right ((SPCircuit.productDepth_toCircuit_le _).trans
      (productDepth_awUniversalFormula_le m d hchar r)) Δ).trans_eq (add_comm _ _)

theorem depth_awGeneralCircuit_le {F : Type*} [Field F] {N D : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m)))
    {aC : Fin (m + 1) → SPCircuit F N} {gC hC : Fin (d + 1) → SPCircuit F N}
    (ha : ∀ j, (aC j).depth ≤ D) (hg : ∀ s, (gC s).depth ≤ D)
    (hh : ∀ s, (hC s).depth ≤ D) (r : ℕ) :
    (awGeneralCircuit m d hchar aC gC hC r).depth ≤ D + 15 :=
  (SPCircuit.depth_substCircuit_le (awInputs_forall_bound Circuit.depth ha hg hh) _).trans <|
    (Nat.add_le_add_right ((Formula.depth_toCircuit_le _).trans
      (depth_awUniversalFormula_le m d hchar r)) D).trans_eq (add_comm _ _)

theorem wireSize_awGeneralCircuit_le {F : Type*} [Field F] {N S : ℕ} (m d : ℕ)
    (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * d + m)))
    {aC : Fin (m + 1) → SPCircuit F N} {gC hC : Fin (d + 1) → SPCircuit F N}
    (ha : ∀ j, (aC j).wireSize ≤ S) (hg : ∀ s, (gC s).wireSize ≤ S)
    (hh : ∀ s, (hC s).wireSize ≤ S) (r : ℕ) :
    (awGeneralCircuit m d hchar aC gC hC r).wireSize ≤
      ((m + 1) + 2 * (d + 1)) * S + 3 * awUniversalCost m d + N := by
  have hsum : ∑ i, (awInputs aC gC hC i).wireSize ≤ ((m + 1) + 2 * (d + 1)) * S :=
    (sum_le_card_nsmul univ _ S fun i _ =>
      awInputs_forall_bound SPCircuit.wireSize ha hg hh i).trans_eq <| by
      simp only [card_univ, Fintype.card_fin, smul_eq_mul]
      ring
  have hU := (SPCircuit.wireSize_toCircuit_le (awUniversalFormula m d hchar r)).trans <|
    Nat.add_le_add (Nat.mul_le_mul_left 2 (nodeCount_awUniversalFormula_le m d hchar r)) <|
      ((show (m + 1) + (d + 1) + (d + 1) ≤ 4 * (m + d + 3) by omega).trans
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 17 (m + d + 3) (by omega)))).trans_eq
        (show _ = awUniversalCost m d by rw [awUniversalCost, mul_assoc, ← pow_succ'])
  exact (SPCircuit.wireSize_substCircuit_le _ _).trans (by omega)

end AndrewsWigderson

/-- Concrete evaluated witness for `coeff_awPhiPoly_map`: for `f(y) = (y - 2)(y - 3)`,
`g(y) = y + 1`, `h(y) = y + 2` over `ℚ`, the roots are `α = ![2, 3]`, giving
`D_0 = h(2) h(3) = 20`, `N_1 = 20 (3/4 + 4/5) = 31`, and `N_2 = 20 (3/4 · 4/5) = 12`. -/
private example :
    let a : ℕ → ℚ := fun r => match r with | 0 => 6 | 1 => -5 | 2 => 1 | _ => 0
    let g : ℕ → ℚ := fun s => match s with | 0 => 1 | 1 => 1 | _ => 0
    let h : ℕ → ℚ := fun s => match s with | 0 => 2 | 1 => 1 | _ => 0
    (awPhiPoly ℚ 2 1 a g h).coeff 0 = 20 ∧
      (awPhiPoly ℚ 2 1 a g h).coeff 1 = 31 ∧
      (awPhiPoly ℚ 2 1 a g h).coeff 2 = 12 := by
  intro a g h
  let α : Fin 2 → ℚ := ![2, 3]
  let u : Fin 2 → ℚ := ![(4 : ℚ)⁻¹, (5 : ℚ)⁻¹]
  have hprod : Polynomial.C (a 2) * ∏ i : Fin 2, (Polynomial.X - Polynomial.C (α i)) =
      Polynomial.C 6 + Polynomial.C (-5) * Polynomial.X + Polynomial.X ^ 2 := by
    simp only [a, α, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul]
    rw [show (6 : ℚ) = 2 * 3 by norm_num, show (-5 : ℚ) = -(2 + 3) by norm_num,
      map_mul, map_neg, map_add]
    ring
  obtain ⟨h0, hall⟩ := coeff_awPhiPoly_map ℚ (AlgHom.id ℚ ℚ) (m := 2) (d := 1) (a := a) (g := g)
    (h := h) (by norm_num) α u (fun r hr => by
      simp only [AlgHom.coe_id, id_eq, hprod]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
        simp [a, Polynomial.coeff_X, Polynomial.coeff_X_pow])
    fun i => by fin_cases i <;> norm_num [h, α, u, Finset.sum_range_succ]
  have hden : (a 2) ^ (2 * 1) * ∏ i : Fin 2, ∑ s ∈ range 2, h s * α i ^ s = 20 := by
    norm_num [a, h, α, Fin.prod_univ_two, Finset.sum_range_succ]
  have hv0 : (∑ s ∈ range 2, g s * α 0 ^ s) * u 0 = 3 / 4 := by
    norm_num [g, α, u, Finset.sum_range_succ]
  have hv1 : (∑ s ∈ range 2, g s * α 1 ^ s) * u 1 = 4 / 5 := by
    norm_num [g, α, u, Finset.sum_range_succ]
  refine ⟨h0.trans hden, ?_, ?_⟩
  · have h1 := hall 1
    simp only [AlgHom.coe_id, id_eq, hden, Finset.esymm_map_val, powersetCard_one, sum_map,
      Function.Embedding.coeFn_mk, prod_singleton, Fin.sum_univ_two, hv0, hv1] at h1
    rw [h1]
    norm_num
  · have h2 := hall 2
    simp only [AlgHom.coe_id, id_eq, hden, Finset.esymm_map_val] at h2
    rw [h2, show powersetCard 2 (univ : Finset (Fin 2)) = {univ} by
      simpa only [card_univ, Fintype.card_fin] using powersetCard_self (univ : Finset (Fin 2)),
      sum_singleton, Fin.prod_univ_two, hv0, hv1]
    norm_num

end Cslib.Circuits.Arithmetic
