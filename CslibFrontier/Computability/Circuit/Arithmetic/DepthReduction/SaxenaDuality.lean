/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthReduction.DepthFivePowering
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeFiniteField.RankSplitting
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.List.SumWeighted
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Saxena duality, depth-five powering to depth-three compilation, and bounded splitting extensions

Formalizes Saxena's duality identity and the depth-five-powering-to-depth-three stage of the
Gupta-Kamath-Kayal-Saptharishi depth-three chasm over arbitrary characteristic-zero fields
([Saxena2008], [GuptaKamathKayalSaptharishi2013], ECCC TR13-026 Revision 1, §4.3 Lemmas 4.6-4.7,
pp. 9-11, and §4.3.1 Lemma 4.8, p. 11):

1. **Truncated exponential polynomial (`truncExpPoly K d`)**:
   `E_d(X) = ∑_{k=0}^d (k!)⁻¹ X^k ∈ K[X]` with full `@[simp, scoped grind =]` API and the
   multiplicative truncated-coefficient identity
   `coeff k (∏ j, E_d(u_j * Z)) = (k!)⁻¹ • (∑ j, u_j)^k` for all `k ≤ d`.
2. **Saxena's duality identity (`saxena_duality`, GKKS Lemma 4.6)**:
   over any `[Field K] [CharZero K]` and any commutative `K`-algebra `A`, for any `m * d + 1`
   distinct points `α : Fin (m * d + 1) → K`, explicit Lagrange interpolation weights
   `saxenaWeight α d r : K` satisfy
   `∑ r, saxenaWeight α d r • ∏ j, Polynomial.aeval (α r • u j) (truncExpPoly K d)` equals
   `(∑ j, u j) ^ d`.
3. **Splitting-field compilation & GKKS Lemma 4.7**
   (`exists_depthThreeCircuit_of_depthFivePowering`): compiling `DepthFivePoweringCircuit K n`
   over any algebraically closed characteristic-zero extension `L` into an explicit
   `DepthThreeCircuit L (Fin n)` with
   `topFanIn ≤ C.size * (C.size * C.outerDeg + 1)` and max product fan-in
   `≤ max 1 (C.size * C.outerDeg * C.innerDeg)`.
4. **Bounded-degree splitting extension (GKKS §4.3.1 Lemma 4.8)**:
   choosing `α_i = ((i + 1 : ℕ) : K) ^ b`, all linear-factor roots of
   `E_a(± α_i * t^b)` lie inside a single finite intermediate field
   `L : IntermediateField K (AlgebraicClosure K)` with `Module.finrank K L ≤ (a * b) ^ a * b`
   (`exists_splittingField_truncExpPoly_pow`), yielding direct compilation of uniform unit-sign
   `DepthFivePoweringCircuit`s into `DepthThreeCircuit L (Fin n)` over `L`
   (`exists_finite_extension_depthThreeCircuit_of_depthFive`).

## Main definitions

* `Cslib.Circuits.Arithmetic.DepthReduction.truncExpPoly`: truncated exponential polynomial `E_d`.
* `Cslib.Circuits.Arithmetic.DepthReduction.saxenaWeight`: universal Lagrange weights for Saxena
  duality.

## Main results

* `Cslib.Circuits.Arithmetic.DepthReduction.saxena_duality`:
  Saxena's duality identity ([Saxena2008], GKKS §4.3 Lemma 4.6, p. 10).
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_of_depthFivePowering`:
  GKKS §4.3 Lemma 4.7 compiling `DepthFivePoweringCircuit` into `DepthThreeCircuit` over any
  algebraically closed extension `L / K` (`[Field L] [IsAlgClosed L] [Algebra K L]`).
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_splittingField_truncExpPoly_pow`:
  GKKS §4.3.1 Lemma 4.8 bounding `[L : K] ≤ (a * b) ^ a * b` for all `E_a(± ((i + 1)^b) t^b)`.
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_finite_extension_depthThreeCircuit_of_depthFive`:
  compiling a uniform unit-sign `DepthFivePoweringCircuit` into a `DepthThreeCircuit` over that
  finite extension `L / K`.

## References

* [A. Gupta, P. Kamath, N. Kayal, R. Saptharishi, *Arithmetic Circuits: A Chasm at Depth
  Three*][GuptaKamathKayalSaptharishi2013], ECCC TR13-026 Revision 1, §4.3 Lemmas 4.6-4.7
  (pp. 9-11) and §4.3.1 Lemma 4.8 (p. 11).
* [N. Saxena, *Diagonal Circuit Identity Testing and Lower Bounds*][Saxena2008].
* Reuses `DepthThreeTerm` and `DepthThreeCircuit` from
  `CslibFrontier/Computability/Circuit/Arithmetic/DepthThreeFiniteField/RankSplitting.lean`
  (authors: Karn Seth, Sam Schlesinger), `Cslib.Circuits.DepthThree.Term` and
  `Lagrange.coeff_eq_sum_coeff_basis_smul_eval` from
  `CslibFrontier/Foundations/Data/Polynomial/InterpolationCoeff.lean` (author: Aviv Bar Natan),
  `Cslib.ForMathlib.List.sum_map_smul_eq_sum_filter` from
  `CslibFrontier/Foundations/Data/List/SumWeighted.lean`, and `DepthFivePoweringCircuit` from
  `CslibFrontier/Computability/Circuit/Arithmetic/DepthReduction/DepthFivePowering.lean`
  (Samuel Schlesinger).
-/

public section

namespace Cslib.Circuits.Arithmetic.DepthReduction

open Finset MvPolynomial Cslib.Circuits.Arithmetic
open scoped BigOperators

universe u v

/-! ### 1. Truncated exponential polynomial `truncExpPoly` -/

section TruncExp

variable {K : Type u}

/-- The degree-`d` truncated exponential polynomial `E_d(X) = ∑_{k=0}^d (k!)⁻¹ X^k`
([Saxena2008], [GuptaKamathKayalSaptharishi2013, §4.3 Lemma 4.6, p. 10]). -/
@[expose] noncomputable def truncExpPoly (K : Type u) [Field K] (d : ℕ) : Polynomial K :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C ((k.factorial : K)⁻¹) * Polynomial.X ^ k

/-- Coefficient formula for `truncExpPoly K d`. -/
@[simp, scoped grind =] theorem coeff_truncExpPoly [Field K] (d k : ℕ) :
    (truncExpPoly K d).coeff k = if k ≤ d then (k.factorial : K)⁻¹ else 0 := by
  simp only [truncExpPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (d + 1)) k fun j => (j.factorial : K)⁻¹]
  simp

/-- `truncExpPoly K 0 = 1`. -/
@[simp, scoped grind =] theorem truncExpPoly_zero [Field K] : truncExpPoly K 0 = 1 := by
  simp [truncExpPoly]

/-- `truncExpPoly K d` evaluates to `1` at `0`. -/
@[simp, scoped grind =] theorem eval_zero_truncExpPoly [Field K] (d : ℕ) :
    (truncExpPoly K d).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_truncExpPoly]
  simp

/-- Mapping `truncExpPoly K d` along a field homomorphism `φ : K →+* L` gives `truncExpPoly L d`. -/
@[simp, scoped grind =] theorem map_truncExpPoly {L : Type*} [Field K] [Field L]
    (φ : K →+* L) (d : ℕ) : (truncExpPoly K d).map φ = truncExpPoly L d := by
  ext k
  rw [Polynomial.coeff_map, coeff_truncExpPoly, coeff_truncExpPoly]
  split_ifs <;> simp

/-- In characteristic zero, `truncExpPoly K d` has exact degree `d`. -/
@[simp, scoped grind =] theorem natDegree_truncExpPoly [Field K] [CharZero K] (d : ℕ) :
    (truncExpPoly K d).natDegree = d := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      rw [coeff_truncExpPoly, ite_eq_right (by omega)]
  · rw [coeff_truncExpPoly, ite_eq_left le_rfl]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))

/-- In characteristic zero, `truncExpPoly K d` has leading coefficient `(d!)⁻¹`. -/
@[simp, scoped grind =] theorem leadingCoeff_truncExpPoly [Field K] [CharZero K] (d : ℕ) :
    (truncExpPoly K d).leadingCoeff = (d.factorial : K)⁻¹ := by
  rw [Polynomial.leadingCoeff, natDegree_truncExpPoly, coeff_truncExpPoly, ite_eq_left le_rfl]

/-- `truncExpPoly K d` is nonzero over every field `K`. -/
theorem truncExpPoly_ne_zero [Field K] (d : ℕ) : truncExpPoly K d ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : Polynomial K => p.eval 0) h
  simp at h1

scoped grind_pattern truncExpPoly_ne_zero => truncExpPoly K d

/-- `0` is never a root of `truncExpPoly K d`. -/
theorem root_truncExpPoly_ne_zero {L : Type*} [Field K] [Field L] (φ : K →+* L) (d : ℕ)
    {r : L} (hr : ((truncExpPoly K d).map φ).IsRoot r) : r ≠ 0 := by
  rintro rfl
  rw [Polynomial.IsRoot.def, map_truncExpPoly, eval_zero_truncExpPoly] at hr
  exact one_ne_zero hr

end TruncExp

/-! ### 2. Saxena's duality identity (GKKS Lemma 4.6) -/

section SaxenaLemma46

/-- Universal Lagrange weights `d! * coeff d (Lagrange.basis univ α r)` for Saxena's duality
identity at `m * d + 1` interpolation nodes `α`. -/
@[expose] noncomputable def saxenaWeight {K : Type u} [Field K] {N : ℕ}
    (α : Fin N → K) (d : ℕ) (r : Fin N) : K :=
  (d.factorial : K) * (Lagrange.basis Finset.univ α r).coeff d

/-- Formal univariate polynomial `E_d(u * Z) ∈ A[Z]` for `u` in a `K`-algebra `A`. -/
private noncomputable def truncExpScale (K : Type u) [Field K] {A : Type*} [CommRing A]
    [Algebra K A] (d : ℕ) (u : A) : Polynomial A :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (((k.factorial : K)⁻¹) • u ^ k) * Polynomial.X ^ k

private theorem coeff_truncExpScale (K : Type u) [Field K] {A : Type*} [CommRing A]
    [Algebra K A] (d : ℕ) (u : A) (k : ℕ) :
    (truncExpScale K d u).coeff k = if k ≤ d then ((k.factorial : K)⁻¹) • u ^ k else 0 := by
  simp only [truncExpScale, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (d + 1)) k fun j => ((j.factorial : K)⁻¹) • u ^ j]
  simp

private theorem natDegree_truncExpScale_le (K : Type u) [Field K] {A : Type*} [CommRing A]
    [Algebra K A] (d : ℕ) (u : A) : (truncExpScale K d u).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
    rw [coeff_truncExpScale, ite_eq_right (by omega)]

private theorem eval_truncExpScale (K : Type u) [Field K] {A : Type*} [CommRing A]
    [Algebra K A] (d : ℕ) (u : A) (α : K) :
    (truncExpScale K d u).eval (algebraMap K A α) =
      Polynomial.aeval (α • u) (truncExpPoly K d) := by
  simp only [truncExpScale, truncExpPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, map_pow,
    Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def, mul_pow]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Multiplicative coefficient identity for `∏ j ∈ s, E_d(u_j * Z)` in degrees `k ≤ d`. -/
private theorem coeff_prod_truncExpScale {K A ι : Type*} [Field K] [CharZero K] [CommRing A]
    [Algebra K A] (d : ℕ) (s : Finset ι) (u : ι → A) :
    ∀ k ≤ d, (∏ j ∈ s, truncExpScale K d (u j)).coeff k =
      ((k.factorial : K)⁻¹) • (∑ j ∈ s, u j) ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k _
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_one, zero_pow (Nat.succ_ne_zero k)]
  | @insert x s hxs ih =>
    intro k hk
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs, Polynomial.coeff_mul]
    refine (Finset.sum_congr rfl
      (g := fun p : ℕ × ℕ =>
        ((k.factorial : K)⁻¹) • ((k.choose p.1 : A) * u x ^ p.1 * (∑ j ∈ s, u j) ^ p.2))
      fun p hp => ?_).trans ?_
    · have hp_eq : p.1 + p.2 = k := by simpa using hp
      rw [coeff_truncExpScale, ite_eq_left (by omega), ih p.2 (by omega)]
      have hfac : ((p.1.factorial : K)⁻¹ * (p.2.factorial : K)⁻¹) =
          (k.factorial : K)⁻¹ * (k.choose p.1 : K) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show p.1 ≤ k by omega)
        rw [show k - p.1 = p.2 by omega, mul_assoc, mul_comm] at h
        have h1 : (p.1.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : (p.2.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
        exact_mod_cast h.symm
      simp only [Algebra.smul_def]
      rw [mul_mul_mul_comm, ← map_mul, hfac, map_mul, map_natCast]
      ring
    · rw [← Finset.smul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (k.choose a : A) * u x ^ a * (∑ j ∈ s, u j) ^ b), add_pow]
      exact congrArg _ (Finset.sum_congr rfl fun r _ => by ring)

/-- **Saxena's duality identity** ([Saxena2008],
[GuptaKamathKayalSaptharishi2013, §4.3 Lemma 4.6, p. 10]): over any `[Field K] [CharZero K]` and
any commutative `K`-algebra `A`, for any `m * d + 1` distinct interpolation points
`α : Fin (m * d + 1) → K`,
`∑ r, saxenaWeight α d r • ∏ j, E_d(α r • u j) = (∑ j, u j)^d`. -/
theorem saxena_duality {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    {m d : ℕ} {α : Fin (m * d + 1) → K} (hα : Function.Injective α) (u : Fin m → A) :
    ∑ r : Fin (m * d + 1),
      saxenaWeight α d r • ∏ j : Fin m, Polynomial.aeval (α r • u j) (truncExpPoly K d) =
    (∑ j : Fin m, u j) ^ d := by
  let P : Polynomial A := ∏ j : Fin m, truncExpScale K d (u j)
  have hPdeg : P.natDegree < m * d + 1 := by
    have hle := (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => natDegree_truncExpScale_le K d (u j))
    simpa [Finset.sum_const, smul_eq_mul] using Nat.lt_succ_of_le hle
  have heval (r : Fin (m * d + 1)) :
      P.eval (algebraMap K A (α r)) =
        ∏ j : Fin m, Polynomial.aeval (α r • u j) (truncExpPoly K d) := by
    simpa only [P, Polynomial.eval_prod] using
      Finset.prod_congr rfl fun j _ => eval_truncExpScale K d (u j) (α r)
  have hfact_ne : (d.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [show (∑ r : Fin (m * d + 1), saxenaWeight α d r •
        ∏ j : Fin m, Polynomial.aeval (α r • u j) (truncExpPoly K d)) =
      (d.factorial : K) • ∑ r : Fin (m * d + 1),
        ((Lagrange.basis Finset.univ α r).coeff d) • P.eval (algebraMap K A (α r)) from by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [saxenaWeight, mul_smul, heval r],
    ← Lagrange.coeff_eq_sum_coeff_basis_smul_eval (s := Finset.univ) hα.injOn
      (by simpa using hPdeg) d, coeff_prod_truncExpScale d Finset.univ u d le_rfl,
    smul_smul, mul_inv_cancel₀ hfact_ne, one_smul]

end SaxenaLemma46

/-! ### 3. Splitting-field compilation and GKKS Lemma 4.7 -/

section Lemma47

/-- Build a `DepthThreeTerm` computing `C μ * ∏ (c, d) ∈ factors, (∑ v, c v • X v + C d)` with
fan-in `max 1 factors.length`. -/
private def scaledProdTerm {L : Type v} [CommRing L] {n : ℕ} (μ : L)
    (factors : List ((Fin n → L) × L)) : DepthThreeTerm L (Fin n) :=
  match factors with
  | [] =>
    { fanIn := 1
      term := { coefficients := fun _ _ => 0, constants := fun _ => μ } }
  | hd :: tl =>
    let scaled := (fun v => μ * hd.1 v, μ * hd.2) :: tl
    { fanIn := scaled.length
      term :=
        { coefficients := fun k => scaled[k].1
          constants := fun k => scaled[k].2 } }

private theorem fanIn_scaledProdTerm {L : Type v} [CommRing L] {n : ℕ} (μ : L)
    (factors : List ((Fin n → L) × L)) :
    (scaledProdTerm μ factors).fanIn = max 1 factors.length := by
  cases factors with
  | nil => rfl
  | cons hd tl =>
    simp only [scaledProdTerm, List.length_cons]
    omega

private theorem polynomial_scaledProdTerm {L : Type v} [CommRing L] {n : ℕ} (μ : L)
    (factors : List ((Fin n → L) × L)) :
    (scaledProdTerm μ factors).polynomial =
      MvPolynomial.C μ *
        (factors.map fun f => (∑ v : Fin n, f.1 v • X v) + MvPolynomial.C f.2).prod := by
  cases factors with
  | nil =>
    rw [DepthThreeTerm.polynomial, scaledProdTerm, Cslib.Circuits.DepthThree.Term.polynomial,
      Fin.prod_univ_one]
    simp
  | cons hd tl =>
    rw [DepthThreeTerm.polynomial, scaledProdTerm, Cslib.Circuits.DepthThree.Term.polynomial]
    dsimp only [List.length_cons]
    rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ]
    have hhd : (∑ v : Fin n, (μ * hd.1 v) • X v) + MvPolynomial.C (μ * hd.2) =
        MvPolynomial.C μ * ((∑ v : Fin n, hd.1 v • X v) + MvPolynomial.C hd.2) := by
      simp_rw [smul_eq_C_mul, map_mul, mul_assoc, ← Finset.mul_sum, ← mul_add]
    have htl : (∏ i : Fin tl.length,
          ((∑ v : Fin n, tl[i.val].1 v • X v) + MvPolynomial.C tl[i.val].2)) =
        (tl.map fun f => (∑ v : Fin n, f.1 v • X v) + MvPolynomial.C f.2).prod := by
      rw [← List.prod_ofFn]
      exact congrArg List.prod (List.ext_getElem (by simp) fun a _ _ => by simp)
    rw [hhd, htl, mul_assoc]

/-- Factor a splitting univariate polynomial `p ∈ L[X]` evaluated at an affine linear form into a
list of `p.natDegree` affine factors and leading scalar `p.leadingCoeff`. -/
private theorem aeval_affine_of_splits {L : Type v} [Field L] {n : ℕ}
    {p : Polynomial L} (hp : p.Splits) (c₀ : L) (coeff : Fin n → L) :
    Polynomial.aeval (MvPolynomial.C c₀ + ∑ v : Fin n, MvPolynomial.C (coeff v) * X v) p =
      MvPolynomial.C p.leadingCoeff *
        ((p.roots.toList.map fun r => (coeff, c₀ - r)).map fun f =>
          (∑ v : Fin n, f.1 v • X v) + MvPolynomial.C f.2).prod := by
  conv_lhs => rw [hp.eq_prod_roots]
  rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_multiset_prod, Multiset.map_map]
  congr 1
  rw [List.map_map, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
  simp only [Function.comp_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq, smul_eq_C_mul]
  ring

/-- Compile a single weighted powering sum `c * (∑ j : Fin m, γ j * (L j) ^ b j) ^ a` into a
`DepthThreeCircuit L (Fin n)` given interpolation nodes `α` such that each
`E_a(α r * γ j * t ^ (b j))` splits over `L`. -/
private theorem exists_depthThreeCircuit_of_power_sum {K : Type u} {L : Type v}
    [Field K] [CharZero K] [Field L] [Algebra K L] {n m a : ℕ}
    (c : L) (γ : Fin m → L) (b : Fin m → ℕ) (c₀ : Fin m → L) (coeff : Fin m → Fin n → L)
    {α : Fin (m * a + 1) → K} (hα : Function.Injective α)
    (hsplit : ∀ (r : Fin (m * a + 1)) (j : Fin m),
      ((truncExpPoly L a).comp
        (Polynomial.C (algebraMap K L (α r) * γ j) * Polynomial.X ^ b j)).Splits) :
    ∃ D : DepthThreeCircuit L (Fin n),
      D.polynomial = MvPolynomial.C c *
        (∑ j : Fin m, MvPolynomial.C (γ j) *
          (MvPolynomial.C (c₀ j) + ∑ v : Fin n, MvPolynomial.C (coeff j v) * X v) ^ b j) ^ a ∧
      D.topFanIn = m * a + 1 ∧
      ∀ T ∈ D.terms, T.fanIn ≤ max 1 (∑ j : Fin m, a * b j) := by
  classical
  let q (r : Fin (m * a + 1)) (j : Fin m) : Polynomial L :=
    (truncExpPoly L a).comp (Polynomial.C (algebraMap K L (α r) * γ j) * Polynomial.X ^ b j)
  let factorsOf (r : Fin (m * a + 1)) : List ((Fin n → L) × L) :=
    (List.finRange m).flatMap fun j => (q r j).roots.toList.map fun rt => (coeff j, c₀ j - rt)
  let μ (r : Fin (m * a + 1)) : L :=
    c * algebraMap K L (saxenaWeight α a r) * ∏ j : Fin m, (q r j).leadingCoeff
  let D : DepthThreeCircuit L (Fin n) :=
    { terms := List.ofFn fun r : Fin (m * a + 1) => scaledProdTerm (μ r) (factorsOf r) }
  refine ⟨D, ?_, by simp [D, DepthThreeCircuit.topFanIn], ?_⟩
  · let lin (j : Fin m) : MvPolynomial (Fin n) L :=
      MvPolynomial.C (c₀ j) + ∑ v : Fin n, MvPolynomial.C (coeff j v) * X v
    rw [← saxena_duality (K := K) (A := MvPolynomial (Fin n) L) (m := m) (d := a) hα
      (fun j => MvPolynomial.C (γ j) * lin j ^ b j), Finset.mul_sum]
    simp only [D, DepthThreeCircuit.polynomial, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Function.comp_apply, polynomial_scaledProdTerm, factorsOf,
      List.flatMap_def, List.map_flatten, List.prod_flatten, List.map_map,
      Function.comp_def, ← Fin.prod_univ_def]
    have hprod_eval :
        ∏ j : Fin m, Polynomial.aeval (α r • (MvPolynomial.C (γ j) * lin j ^ b j))
          (truncExpPoly K a) =
        ∏ j : Fin m, MvPolynomial.C (q r j).leadingCoeff *
          ((q r j).roots.toList.map fun rt =>
            (∑ v : Fin n, coeff j v • X v) + MvPolynomial.C (c₀ j - rt)).prod := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have harg : Polynomial.aeval (lin j)
          (Polynomial.C (algebraMap K L (α r) * γ j) * Polynomial.X ^ b j) =
          α r • (MvPolynomial.C (γ j) * lin j ^ b j) := by
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq,
          map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply K L (MvPolynomial (Fin n) L),
          MvPolynomial.algebraMap_eq, mul_assoc]
      have hq : Polynomial.aeval (lin j) (q r j) =
          Polynomial.aeval (α r • (MvPolynomial.C (γ j) * lin j ^ b j)) (truncExpPoly K a) := by
        rw [show q r j = _ from rfl, Polynomial.aeval_comp, harg,
          (map_truncExpPoly (algebraMap K L) a).symm, Polynomial.aeval_map_algebraMap]
      simpa only [← hq, List.map_map, Function.comp_def] using
        aeval_affine_of_splits (hsplit r j) (c₀ j) (coeff j)
    rw [hprod_eval, Finset.prod_mul_distrib, Algebra.smul_def,
      IsScalarTower.algebraMap_apply K L (MvPolynomial (Fin n) L), MvPolynomial.algebraMap_eq]
    simp only [μ, map_mul, map_prod]
    ring
  · intro T hT
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hT
    rw [fanIn_scaledProdTerm]
    refine max_le_max_left 1 ?_
    simp only [factorsOf, List.length_flatMap, List.length_map, Multiset.length_toList,
      ← Fin.sum_univ_def]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← (hsplit r j).natDegree_eq_card_roots]
    have h2 : (truncExpPoly L a).natDegree ≤ a :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
        rw [coeff_truncExpPoly, ite_eq_right (by omega)]
    exact Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul h2
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le (b j))))

/-- Combine per-summand `DepthThreeCircuit`s for a `DepthFivePoweringCircuit` by concatenation. -/
private theorem compileDepthFiveToDepthThree {K : Type u} {L : Type v} [CommSemiring K]
    [CommRing L] [Algebra K L] {n : ℕ} (C : DepthFivePoweringCircuit K n) (Btop Bfan : ℕ)
    (hex : ∀ i : Fin C.outerFanIn,
      ∃ Di : DepthThreeCircuit L (Fin n),
        Di.polynomial =
          MvPolynomial.map (algebraMap K L) (MvPolynomial.C (C.outerCoeff i) * C.outerPowPoly i) ∧
        Di.topFanIn ≤ Btop ∧ ∀ T ∈ Di.terms, T.fanIn ≤ Bfan) :
    ∃ D : DepthThreeCircuit L (Fin n),
      D.polynomial = MvPolynomial.map (algebraMap K L) C.polynomial ∧
      D.topFanIn ≤ C.outerFanIn * Btop ∧
      ∀ T ∈ D.terms, T.fanIn ≤ Bfan := by
  classical
  choose Ds hDpoly hDtop hDfan using hex
  refine ⟨⟨(List.finRange C.outerFanIn).flatMap fun i => (Ds i).terms⟩, ?_, ?_, ?_⟩
  · simp only [DepthThreeCircuit.polynomial, List.flatMap_def, List.map_flatten,
      List.sum_flatten, List.map_map, Function.comp_def, ← Fin.sum_univ_def,
      DepthFivePoweringCircuit.polynomial, map_sum]
    exact Finset.sum_congr rfl fun i _ => hDpoly i
  · simp only [DepthThreeCircuit.topFanIn, List.length_flatMap, ← Fin.sum_univ_def]
    exact (Finset.sum_le_sum fun i _ => hDtop i).trans (by simp)
  · intro T hT
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hT
    exact hDfan i T hi

/-- **GKKS Lemma 4.7** ([GuptaKamathKayalSaptharishi2013, §4.3 Lemma 4.7, pp. 10-11]):
every `DepthFivePoweringCircuit K n` over `[Field K] [CharZero K]` compiles over any algebraically
closed extension `L / K` into an explicit `DepthThreeCircuit L (Fin n)` computing
`MvPolynomial.map (algebraMap K L) C.polynomial`, with
`D.topFanIn ≤ C.size * (C.size * C.outerDeg + 1)` and every product gate having
`T.fanIn ≤ max 1 (C.size * C.outerDeg * C.innerDeg)`. -/
theorem exists_depthThreeCircuit_of_depthFivePowering {K : Type u} {L : Type v}
    [Field K] [CharZero K] [Field L] [IsAlgClosed L] [Algebra K L] {n : ℕ}
    (C : DepthFivePoweringCircuit K n) :
    ∃ D : DepthThreeCircuit L (Fin n),
      D.polynomial = MvPolynomial.map (algebraMap K L) C.polynomial ∧
      D.topFanIn ≤ C.size * (C.size * C.outerDeg + 1) ∧
      ∀ T ∈ D.terms, T.fanIn ≤ max 1 (C.size * C.outerDeg * C.innerDeg) := by
  classical
  obtain ⟨D, hpoly, htop, hfan⟩ :=
    compileDepthFiveToDepthThree (L := L) C (C.size * C.outerDeg + 1)
      (max 1 (C.size * C.outerDeg * C.innerDeg)) fun i => by
    let α : Fin (C.numInner * C.outerExp i + 1) → K := fun r => (r.val : K)
    have hα : Function.Injective α := fun _ _ h => Fin.ext (Nat.cast_injective h)
    let w : Fin C.numInner → K := fun j =>
      ((C.middleTerms i).filter fun t => decide (t.2 = j)).map Prod.fst |>.sum
    obtain ⟨Di, hpoly, htop, hfan⟩ := exists_depthThreeCircuit_of_power_sum (K := K) (L := L)
      (c := algebraMap K L (C.outerCoeff i)) (γ := fun j => algebraMap K L (w j))
      (b := C.innerExp) (c₀ := fun j => algebraMap K L (C.linearConst j))
      (coeff := fun j v => algebraMap K L (C.linearCoeff j v))
      hα (fun _ _ => IsAlgClosed.splits _)
    refine ⟨Di, ?_, htop.le.trans (Nat.add_le_add_right
      (Nat.mul_le_mul C.numInner_le_size (C.outerExp_le_outerDeg i)) 1),
      fun T hT => (hfan T hT).trans (max_le_max_left 1 ?_)⟩
    · have hmid : C.middlePoly i =
          ∑ j : Fin C.numInner, MvPolynomial.C (w j) * C.innerPowPoly j := by
        simpa only [DepthFivePoweringCircuit.middlePoly, w, ← MvPolynomial.smul_eq_C_mul] using
          Cslib.ForMathlib.List.sum_map_smul_eq_sum_filter (C.middleTerms i) C.innerPowPoly
      rw [hpoly, DepthFivePoweringCircuit.outerPowPoly, hmid]
      simp only [map_mul, map_pow, map_sum, map_add, MvPolynomial.map_C, MvPolynomial.map_X,
        DepthFivePoweringCircuit.innerPowPoly, DepthFivePoweringCircuit.linearPoly]
    · exact (Finset.sum_le_sum fun j _ =>
        Nat.mul_le_mul (C.outerExp_le_outerDeg i) (C.innerExp_le_innerDeg j)).trans <| by
        simpa [Finset.sum_const, smul_eq_mul, mul_assoc] using
          Nat.mul_le_mul_right (C.outerDeg * C.innerDeg) C.numInner_le_size
  exact ⟨D, hpoly, htop.trans (Nat.mul_le_mul_right _ C.outerFanIn_le_size), hfan⟩

end Lemma47

/-! ### 4. Bounded-degree splitting extension (GKKS §4.3.1 Lemma 4.8) -/

section Lemma48

/-- Product bound on the `finrank` of a finite `iSup` of intermediate fields. -/
private theorem finrank_iSup_fin_le {K E : Type*} [Field K] [Field E] [Algebra K E] :
    ∀ {m : ℕ} (F : Fin m → IntermediateField K E) (d : ℕ),
      (∀ i, Module.finrank K (F i) ≤ d) →
      Module.finrank K (⨆ i : Fin m, F i : IntermediateField K E) ≤ d ^ m
  | 0, F, _, _ => by
    rw [bot_unique (iSup_le fun i => i.elim0 : (⨆ i : Fin 0, F i : IntermediateField K E) ≤ ⊥),
      pow_zero]
    exact (IntermediateField.finrank_bot (F := K) (E := E)).le
  | m + 1, F, d, hF => by
    rw [show (⨆ i : Fin (m + 1), F i : IntermediateField K E) = F 0 ⊔ ⨆ i : Fin m, F i.succ from
      le_antisymm (iSup_le (Fin.cases le_sup_left fun j =>
          le_trans (le_iSup (fun k => F k.succ) j) le_sup_right))
        (sup_le (le_iSup F 0) (iSup_le fun i => le_iSup F i.succ)), pow_succ']
    exact (IntermediateField.finrank_sup_le _ _).trans
      (Nat.mul_le_mul (hF 0) (finrank_iSup_fin_le _ d fun j => hF j.succ))

/-- Adjoining a root of a nonzero degree-`≤ d` polynomial gives `[K(x) : K] ≤ d`. -/
private theorem finrank_adjoin_simple_le_of_aeval_zero {K E : Type*} [Field K] [Field E]
    [Algebra K E] {p : Polynomial K} (hp : p ≠ 0) {x : E} (hx : Polynomial.aeval x p = 0) :
    Module.finrank K (IntermediateField.adjoin K ({x} : Set E)) ≤ p.natDegree := by
  rw [IntermediateField.adjoin.finrank (isAlgebraic_iff_isIntegral.mp ⟨p, hp, hx⟩)]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K x hx) hp

/-- In `AlgebraicClosure K`, there exists a primitive `2b`-th root of unity `η` with `η ^ b = -1`,
`IsPrimitiveRoot (η ^ 2) b`, and `[K(η) : K] ≤ b`. -/
private theorem exists_root_neg_one_and_primitive {K : Type u} [Field K] [CharZero K]
    {b : ℕ} (hb : 1 ≤ b) :
    ∃ η : AlgebraicClosure K,
      η ^ b = -1 ∧ IsPrimitiveRoot (η ^ 2) b ∧
      Module.finrank K (IntermediateField.adjoin K ({η} : Set (AlgebraicClosure K))) ≤ b := by
  obtain ⟨η, hη_root⟩ := IsAlgClosed.exists_root _
    (ne_of_gt (Polynomial.degree_cyclotomic_pos (2 * b) (AlgebraicClosure K) (by omega)))
  have hη : IsPrimitiveRoot η (2 * b) :=
    (Polynomial.isRoot_cyclotomic_iff_charZero (by omega)).mp hη_root
  have hηb : η ^ b = -1 := (sq_eq_one_iff.mp (by
      rw [← pow_mul, mul_comm b 2]
      exact hη.pow_eq_one)).resolve_left fun h1 => by
    have := Nat.le_of_dvd hb ((hη.pow_eq_one_iff_dvd b).mp h1)
    omega
  refine ⟨η, hηb, by simpa using hη.pow_of_dvd (by decide : 2 ≠ 0) (dvd_mul_right 2 b),
    (finrank_adjoin_simple_le_of_aeval_zero (p := Polynomial.X ^ b + 1)
      (fun h0 => by
        simpa [show 0 ≠ b by omega] using congrArg (fun p : Polynomial K => p.coeff 0) h0)
      (by simp [hηb])).trans (by compute_degree!)⟩

/-- Every root in `AlgebraicClosure K` of `E_a(s * (i + 1)^b * t^b)` (`s ∈ {1, -1}`) lies in the
intermediate field generated by one `b`-th root `β p` of each root of `E_a` and a primitive
`2b`-th root of unity `η`. -/
private theorem root_mem_splittingField_truncExpPoly {K : Type u} [Field K] [CharZero K]
    {a b : ℕ} (hb : 1 ≤ b)
    {β : Fin a → AlgebraicClosure K} {η : AlgebraicClosure K}
    (hηb : η ^ b = -1) (hζ : IsPrimitiveRoot (η ^ 2) b)
    (hroots : ∀ ρ ∈ ((truncExpPoly K a).map (algebraMap K (AlgebraicClosure K))).roots,
      ∃ p : Fin a, β p ^ b = ρ)
    (L : IntermediateField K (AlgebraicClosure K))
    (hβL : ∀ p : Fin a, β p ∈ L) (hηL : η ∈ L)
    (i : ℕ) {s : K} (hs : s = 1 ∨ s = -1)
    {r : AlgebraicClosure K}
    (hr : r ∈ (((truncExpPoly K a).comp
      (Polynomial.C (s * ((i + 1 : ℕ) : K) ^ b) * Polynomial.X ^ b)).map
        (algebraMap K (AlgebraicClosure K))).roots) : r ∈ L := by
  classical
  let Kbar := AlgebraicClosure K
  have hρ_val : ((truncExpPoly K a).map (algebraMap K Kbar)).IsRoot
      (algebraMap K Kbar (s * ((i + 1 : ℕ) : K) ^ b) * r ^ b) := by
    simpa [Polynomial.IsRoot.def, Polynomial.map_comp, Polynomial.eval_comp] using
      (Polynomial.mem_roots fun h0 => one_ne_zero ((eval_zero_truncExpPoly (K := Kbar) a).symm.trans
        (by simpa [-eval_zero_truncExpPoly, Polynomial.map_comp, Polynomial.eval_comp,
          zero_pow (by omega : b ≠ 0)] using
          congrArg (fun p : Polynomial Kbar => p.eval 0) h0))).mp hr
  obtain ⟨p, hβp⟩ := hroots _
    ((Polynomial.mem_roots ((map_truncExpPoly (algebraMap K Kbar) a).symm ▸
      truncExpPoly_ne_zero a)).mpr hρ_val)
  have hβp_ne : β p ≠ 0 := fun h0 => root_truncExpPoly_ne_zero (algebraMap K Kbar) a hρ_val
    (by rw [← hβp, h0, zero_pow (by omega : b ≠ 0)])
  let cSign : Kbar := if s = 1 then 1 else η
  have hcSign_pow : cSign ^ b = algebraMap K Kbar s := by
    rcases hs with rfl | rfl <;> simp [cSign, show (-1 : K) ≠ 1 by norm_num, hηb]
  have hcSign_ne : cSign ≠ 0 := fun h0 => by
    rcases hs with rfl | rfl <;> simp [h0, zero_pow (by omega : b ≠ 0)] at hcSign_pow
  let u : Kbar := cSign * ((i + 1 : ℕ) : Kbar) * r / β p
  have : NeZero b := ⟨by omega⟩
  obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one (show u ^ b = 1 by
    simp only [u, div_pow, mul_pow, hcSign_pow, div_eq_one_iff_eq (pow_ne_zero b hβp_ne)]
    simpa [map_mul, map_pow, map_natCast, mul_assoc] using hβp.symm)
  rw [show r = u * β p / (cSign * ((i + 1 : ℕ) : Kbar)) from
    (eq_div_iff (mul_ne_zero hcSign_ne (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)))).mpr
      (by simp [u, div_mul_cancel₀ _ hβp_ne, mul_comm])]
  exact L.div_mem (L.mul_mem (hk ▸ pow_mem (pow_mem hηL 2) k) (hβL p))
    (L.mul_mem (by by_cases h : s = 1 <;> simp [cSign, h, L.one_mem, hηL])
      (L.algebraMap_mem ((i + 1 : ℕ) : K)))

/-- **GKKS Lemma 4.8** ([GuptaKamathKayalSaptharishi2013, §4.3.1 Lemma 4.8, p. 11]):
over any `[Field K] [CharZero K]` and any `a : ℕ`, `b ≥ 1`, choosing `α_i = ((i + 1 : ℕ) : K) ^ b`,
there exists a single finite intermediate field `L : IntermediateField K (AlgebraicClosure K)` with
`Module.finrank K L ≤ (a * b) ^ a * b` over which every polynomial
`E_a(s * ((i + 1 : ℕ) : K) ^ b * t ^ b)` (`i : ℕ`, `s ∈ {1, -1}`) splits completely into linear
factors. -/
theorem exists_splittingField_truncExpPoly_pow (K : Type u) [Field K] [CharZero K]
    {a b : ℕ} (hb : 1 ≤ b) :
    ∃ L : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K L ∧
      Module.finrank K L ≤ (a * b) ^ a * b ∧
      ∀ (i : ℕ) (s : K), s = 1 ∨ s = -1 →
        (((truncExpPoly K a).comp
          (Polynomial.C (s * ((i + 1 : ℕ) : K) ^ b) * Polynomial.X ^ b)).map
            (algebraMap K L)).Splits := by
  classical
  let Kbar := AlgebraicClosure K
  let adj (x : Kbar) : IntermediateField K Kbar := IntermediateField.adjoin K ({x} : Set Kbar)
  let Ebar : Polynomial Kbar := (truncExpPoly K a).map (algebraMap K Kbar)
  have hRcard : Ebar.roots.card = a := by
    rw [← (IsAlgClosed.splits Ebar).natDegree_eq_card_roots, Polynomial.natDegree_map,
      natDegree_truncExpPoly]
  choose β hβ using fun p : Fin a => IsAlgClosed.exists_pow_nat_eq
    (Ebar.roots.toList[p.val]'(by simpa [Multiset.length_toList] using p.isLt.trans_eq hRcard.symm))
    hb
  have hβ_rank (p : Fin a) : Module.finrank K (adj (β p)) ≤ a * b :=
    (finrank_adjoin_simple_le_of_aeval_zero (p := (truncExpPoly K a).comp (Polynomial.X ^ b))
      (fun h0 => by
        simpa [Polynomial.eval_comp, zero_pow (by omega : b ≠ 0)] using
          congrArg (fun q : Polynomial K => q.eval 0) h0)
      (by
        rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hβ p, Polynomial.aeval_def,
          Polynomial.eval₂_eq_eval_map]
        exact (Polynomial.mem_roots ((map_truncExpPoly (algebraMap K Kbar) a).symm ▸
          truncExpPoly_ne_zero a)).mp (Multiset.mem_toList.mp (List.getElem_mem _))))
      |>.trans (Polynomial.natDegree_comp_le.trans (by simp [natDegree_truncExpPoly]))
  obtain ⟨η, hηb, hζ, hη_rank⟩ := exists_root_neg_one_and_primitive (K := K) hb
  let L : IntermediateField K Kbar := (⨆ p : Fin a, adj (β p)) ⊔ adj η
  have (x : Kbar) : FiniteDimensional K (adj x) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : FiniteDimensional K (⨆ p : Fin a, adj (β p) : IntermediateField K Kbar) :=
    IntermediateField.finiteDimensional_iSup_of_finite
  refine ⟨L, IntermediateField.finiteDimensional_sup _ _,
    (IntermediateField.finrank_sup_le _ _).trans
      (Nat.mul_le_mul (finrank_iSup_fin_le _ (a * b) hβ_rank) hη_rank), fun i s hs => ?_⟩
  let q := (truncExpPoly K a).comp (Polynomial.C (s * ((i + 1 : ℕ) : K) ^ b) * Polynomial.X ^ b)
  refine Polynomial.Splits.of_splits_map_of_injective Subtype.val_injective
    (Polynomial.map_map (algebraMap K L) L.val.toRingHom q ▸ IsAlgClosed.splits _)
    fun r hr => ⟨⟨r, root_mem_splittingField_truncExpPoly hb hηb hζ
      (fun z hz => (List.getElem_of_mem (Multiset.mem_toList.mpr hz)).elim fun idx hidx =>
        ⟨⟨idx, (Multiset.length_toList _ ▸ hidx.1).trans_eq hRcard⟩, (hβ _).trans hidx.2⟩)
      L (fun p => le_iff_mem_imp_mem.mp (le_trans (le_iSup (fun j => adj (β j)) p) le_sup_left)
        (IntermediateField.mem_adjoin_simple_self K (β p)))
      (le_iff_mem_imp_mem.mp le_sup_right (IntermediateField.mem_adjoin_simple_self K η)) i hs
      (Polynomial.map_map (algebraMap K L) L.val.toRingHom q ▸ hr)⟩, rfl⟩

/-- **GKKS Lemma 4.8 (circuit compilation over the bounded splitting extension)**:
every uniform unit-sign `DepthFivePoweringCircuit K n` of degrees `(a, b)` (`1 ≤ b`) over
`[Field K] [CharZero K]` compiles into a `DepthThreeCircuit L (Fin n)` over a single finite
intermediate field `L : IntermediateField K (AlgebraicClosure K)` of degree
`Module.finrank K L ≤ (a * b) ^ a * b`, with `D.topFanIn ≤ C.outerFanIn * (C.innerFanIn * a + 1)`
and every product gate having `T.fanIn ≤ max 1 (C.innerFanIn * a * b)`. -/
theorem exists_finite_extension_depthThreeCircuit_of_depthFive {K : Type u}
    [Field K] [CharZero K] {n a b : ℕ} (C : DepthFivePoweringCircuit K n)
    (hb : 1 ≤ b) (hunit : C.HasUnitSignWeights) (hunif : C.HasUniformDeg a b) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)),
      FiniteDimensional K L ∧
      Module.finrank K L ≤ (a * b) ^ a * b ∧
      ∃ D : DepthThreeCircuit L (Fin n),
        D.polynomial = MvPolynomial.map (algebraMap K L) C.polynomial ∧
        D.topFanIn ≤ C.outerFanIn * (C.innerFanIn * a + 1) ∧
        ∀ T ∈ D.terms, T.fanIn ≤ max 1 (C.innerFanIn * a * b) := by
  classical
  obtain ⟨L, hfd, hrank, hsplitL⟩ := exists_splittingField_truncExpPoly_pow K (a := a) hb
  refine ⟨L, hfd, hrank, compileDepthFiveToDepthThree (L := L) C (C.innerFanIn * a + 1)
    (max 1 (C.innerFanIn * a * b)) fun i => ?_⟩
  let m := (C.middleTerms i).length
  let α : Fin (m * a + 1) → K := fun r => ((r.val + 1 : ℕ) : K) ^ b
  have hα : Function.Injective α := fun r₁ r₂ h => by
    have hpow : (r₁.val + 1) ^ b = (r₂.val + 1) ^ b :=
      Nat.cast_injective (by simpa [α, Nat.cast_pow] using h :
        (((r₁.val + 1) ^ b : ℕ) : K) = (((r₂.val + 1) ^ b : ℕ) : K))
    have hval := Nat.pow_left_injective (by omega : b ≠ 0) hpow
    exact Fin.ext (by omega)
  have hsp : ∀ (r : Fin (m * a + 1)) (j : Fin m),
      ((truncExpPoly L a).comp
        (Polynomial.C (algebraMap K L (α r) * algebraMap K L (C.middleTerms i)[j].1) *
          Polynomial.X ^ b)).Splits := fun r j => by
    have hq := hsplitL r.val (C.middleTerms i)[j].1 (hunit i _ (List.getElem_mem j.isLt))
    simpa [α, Polynomial.map_comp, map_truncExpPoly, mul_comm] using hq
  obtain ⟨Di, hpoly, htop, hfan⟩ := exists_depthThreeCircuit_of_power_sum (K := K) (L := L)
    (c := algebraMap K L (C.outerCoeff i))
    (γ := fun j : Fin m => algebraMap K L (C.middleTerms i)[j].1) (b := fun _ : Fin m => b)
    (c₀ := fun j : Fin m => algebraMap K L (C.linearConst (C.middleTerms i)[j].2))
    (coeff := fun j v => algebraMap K L (C.linearCoeff (C.middleTerms i)[j].2 v)) hα hsp
  refine ⟨Di, ?_, htop.le.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right a (C.length_middleTerms_le_innerFanIn i)) 1),
    fun T hT => (hfan T hT).trans (max_le_max_left 1 <| by
      simpa [Finset.sum_const, smul_eq_mul, ← mul_assoc] using
        Nat.mul_le_mul_right b (Nat.mul_le_mul_right a (C.length_middleTerms_le_innerFanIn i)))⟩
  rw [hpoly, DepthFivePoweringCircuit.outerPowPoly, hunif.1 i, DepthFivePoweringCircuit.middlePoly,
    map_mul, map_pow, MvPolynomial.map_C]
  congr 2
  conv_rhs =>
    rw [← List.ofFn_getElem (xs := C.middleTerms i), List.map_ofFn, List.sum_ofFn, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [Function.comp_apply, DepthFivePoweringCircuit.innerPowPoly,
      DepthFivePoweringCircuit.linearPoly, hunif.2, Fin.getElem_fin, map_mul, map_pow,
      map_add, map_sum, MvPolynomial.map_C, MvPolynomial.map_X]

end Lemma48

/-! ### 5. Concrete non-vacuity and boundary witnesses -/

section Witnesses

/-- Degenerate `n = 0, a = 0, b = 0` boundary witness for `truncExpPoly`, `saxena_duality`, and
GKKS Lemma 4.7 over `AlgebraicClosure ℚ`. -/
private example :
    (truncExpPoly ℚ 0 = 1) ∧
    ∃ D : DepthThreeCircuit (AlgebraicClosure ℚ) (Fin 0),
      D.polynomial = MvPolynomial.C 5 ∧ D.topFanIn ≤ 3 := by
  let C : DepthFivePoweringCircuit ℚ 0 :=
    { numInner := 0
      linearConst := Fin.elim0
      linearCoeff := Fin.elim0
      innerExp := Fin.elim0
      outerFanIn := 1
      middleTerms := fun _ => []
      outerExp := fun _ => 0
      outerCoeff := fun _ => 5 }
  obtain ⟨D, hpoly, htop, _⟩ :=
    exists_depthThreeCircuit_of_depthFivePowering (L := AlgebraicClosure ℚ) C
  have hC : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) C.polynomial =
      MvPolynomial.C (5 : AlgebraicClosure ℚ) := by
    simp [C, DepthFivePoweringCircuit.polynomial, DepthFivePoweringCircuit.outerPowPoly]
  have hC0 : C.outerDeg = 0 := by decide
  have hsz : C.size = 3 := rfl
  refine ⟨truncExpPoly_zero, D, hpoly.trans hC, ?_⟩
  simpa [hC0, hsz] using htop

/-- Non-trivial `a = 2, b = 2` witness over `ℚ`: compiles `X 0 * X 1` via GKKS Lemma 4.4 and
Lemma 4.8 into a `DepthThreeCircuit` over a finite extension `L / ℚ` of degree `≤ 32`. -/
private example :
    ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)),
      FiniteDimensional ℚ L ∧
      Module.finrank ℚ L ≤ 32 ∧
      ∃ D : DepthThreeCircuit L (Fin 2),
        D.polynomial = (X 0 : MvPolynomial (Fin 2) L) * X 1 := by
  let D4 : HomogDepthFourCircuit ℚ 2 :=
    { numBottomProd := 2
      bottomInputs := fun j => if j = 0 then [0] else [1]
      numBottomSum := 2
      bottomSumTerms := fun q => if q = 0 then [(1, 0)] else [(1, 1)]
      topFanIn := 1
      topCoeff := fun _ => 1
      topFactors := fun _ => [0, 1] }
  have hD4 : D4.polynomial = (X 0 : MvPolynomial (Fin 2) ℚ) * X 1 := by
    simp [D4, HomogDepthFourCircuit.polynomial, HomogDepthFourCircuit.topProdPoly,
      HomogDepthFourCircuit.bottomSumPoly, HomogDepthFourCircuit.bottomProdPoly]
  obtain ⟨C, hCpoly, hunit, hunif, _, _, _, _⟩ :=
    exists_depthFivePoweringCircuit_of_homogDepthFour D4 (a := 2) (b := 2)
      (D4.topProdFanIn_le_iff.mpr fun i => by
        fin_cases i
        decide)
      (D4.bottomDeg_le_iff.mpr fun j => by fin_cases j <;> decide)
  obtain ⟨L, hfd, hrank, D3, hD3poly, _, _⟩ :=
    exists_finite_extension_depthThreeCircuit_of_depthFive C (by decide) hunit hunif
  refine ⟨L, hfd, by simpa using hrank, D3, ?_⟩
  rw [hD3poly, hCpoly, hD4, map_mul, MvPolynomial.map_X, MvPolynomial.map_X]

end Witnesses

end Cslib.Circuits.Arithmetic.DepthReduction
