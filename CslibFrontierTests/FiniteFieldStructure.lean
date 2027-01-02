/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringTrace
import CslibFrontier.Foundations.Data.Code.RootGenerator
import CslibFrontier.Foundations.Data.ZMod.PowerOrder
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryIrreducible
import CslibFrontier.Foundations.FieldTheory.Finite.ConjugateRoots
import CslibFrontier.Foundations.FieldTheory.Finite.CyclotomicCosets
import CslibFrontier.Foundations.FieldTheory.Finite.ElementOrder
import CslibFrontier.Foundations.FieldTheory.Finite.ExponentSplittingField
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusRoots
import CslibFrontier.Foundations.FieldTheory.Finite.GeomSumIrreducible
import CslibFrontier.Foundations.FieldTheory.Finite.LegendreTraceSequence
import CslibFrontier.Foundations.FieldTheory.Finite.MinpolyReciprocal
import CslibFrontier.Foundations.FieldTheory.Finite.PolynomialExponent
import CslibFrontier.Foundations.FieldTheory.Finite.PrimitiveElementPowers
import CslibFrontier.Foundations.FieldTheory.Finite.PrimitivePolynomial
import CslibFrontier.Foundations.FieldTheory.Finite.RootOrderDegree
import CslibFrontier.Foundations.FieldTheory.OreLinearizedStickelbergerAndRabin
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Tests for the structure of finite fields

The examples follow [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Chapter 7. The first
part derives numbered results from the library theorems in the form in which the book states them.
The second part checks the worked examples, the tables and the numerical problems.
-/

namespace CslibFrontierTests.FiniteFieldStructure

open Cslib Cslib.Code Cslib.FieldTheory.OreStickelberger Polynomial Module

/-! ### Numbered results -/

/-- Proposition 7.1: conjugacy, defined by any iterate of Frobenius, is an equivalence. -/
example {F L : Type*} [Field F] [Fintype F] [Field L] [Finite L] [Algebra F L] :
    Equivalence (fun x y : L => ∃ i : ℕ, x ^ Fintype.card F ^ i = y) := by
  have h (x y : L) : (∃ i : ℕ, x ^ Fintype.card F ^ i = y) ↔ IsConjRoot F x y := by
    have hx : IsIntegral F x := .of_finite F x
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨i, rfl⟩
      exact (isConjRoot_iff_aeval_eq_zero hx).mpr
        (eval₂_pow_card_pow_eq_zero (algebraMap F L) (minpoly.aeval F x) i)
    · obtain ⟨i, _, hi⟩ := (isConjRoot_iff_exists_pow_card_pow hx).mp hy
      exact ⟨i, hi⟩
  simp_rw [h]
  exact ⟨fun _ => .refl, fun h => h.symm, fun h k => h.trans k⟩

/-- Proposition 7.3: the product over a conjugacy class has coefficients in the ground field. -/
example {F L : Type*} [Field F] [Fintype F] [Field L] [Finite L] [Algebra F L] (x : L) :
    (minpoly F x).map (algebraMap F L) = ((Multiset.range (minpoly F x).natDegree).map
      fun i => X - C (x ^ Fintype.card F ^ i)).prod := by
  have hx : IsIntegral F x := .of_finite F x
  rw [(Normal.splits (inferInstance : Normal F L) x).eq_prod_roots_of_monic
    ((minpoly.monic hx).map (algebraMap F L))]
  change (((minpoly F x).aroots L).map _).prod = _
  rw [aroots_eq_map_pow_card_pow (minpoly.irreducible hx) (minpoly.aeval F x), Multiset.map_map]
  rfl

/-- Proposition 7.8: `X ^ q ^ n - X` is the product of the distinct minimal polynomials. -/
example (F L : Type*) [Field F] [Field L] [Fintype L] [Algebra F L] :
    rootGenerator F (Finset.univ : Finset L) = X ^ Fintype.card L - X := by
  let g := (X ^ Fintype.card L - X : F[X])
  have hm : g.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast Fintype.one_lt_card)
  have hr : (g.rootSet L).toFinset = Finset.univ := by
    ext x
    simp [mem_rootSet_of_ne hm.ne_zero, show aeval x g = 0 by simp [g, FiniteField.pow_card]]
  have : CharP L (ringChar F) := charP_of_injective_algebraMap' F _
  rw [← hr]
  exact rootGenerator_rootSet F hm (galois_poly_separable (ringChar F) _
    ((CharP.cast_eq_zero_iff L _ _).mp (Nat.cast_card_eq_zero L))) (IsSplittingField.splits L g)

/-- Proposition 7.15: the degree is the least positive `m` with `orderOf x ∣ q ^ m - 1`. -/
example {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] {x : L}
    (hx : IsOfFinOrder x) :
    IsLeast {m : ℕ | 0 < m ∧ orderOf x ∣ Fintype.card F ^ m - 1} (minpoly F x).natDegree := by
  have hi : IsIntegral F x := (IsPrimitiveRoot.orderOf x).isIntegral hx.orderOf_pos
  have h (m : ℕ) := natDegree_minpoly_dvd_iff_orderOf_dvd (F := F) hx (m := m)
  exact ⟨⟨minpoly.natDegree_pos hi, (h _).mp dvd_rfl⟩,
    fun m hm => Nat.le_of_dvd hm.1 ((h m).mpr hm.2)⟩

/-- Proposition 7.16: the same relation for the exponent of an irreducible polynomial. -/
example {F : Type*} [Field F] [Fintype F] {p : F[X]} (hp : Irreducible p) (hc : IsCoprime p X) :
    IsLeast {m : ℕ | 0 < m ∧ orderOf (AdjoinRoot.root p) ∣ Fintype.card F ^ m - 1}
      p.natDegree := by
  have : Fact (Irreducible p) := ⟨hp⟩
  have h0 : AdjoinRoot.root p ≠ 0 := fun h => by
    have ho := orderOf_root_pos_iff.mpr hc
    rw [h, orderOf_zero] at ho
    exact ho.false
  have h (m : ℕ) := natDegree_dvd_iff_orderOf_dvd hp (by simp) h0 (m := m)
  exact ⟨⟨hp.natDegree_pos, (h _).mp dvd_rfl⟩, fun m hm => Nat.le_of_dvd hm.1 ((h m).mpr hm.2)⟩

open scoped Classical in
/-- Propositions 7.19 and 7.20: the splitting field and the factorization of `X ^ e - 1`. -/
example (F L : Type*) [Field F] [Fintype F] [Field L] [Fintype L] [Algebra F L] {e : ℕ}
    (he : 0 < e) (hc : e.Coprime (Fintype.card F)) [IsSplittingField F L (X ^ e - 1)] :
    (X ^ e - 1 : F[X]).Separable ∧
      IsLeast {m : ℕ | 0 < m ∧ e ∣ Fintype.card F ^ m - 1} (finrank F L) ∧
      rootGenerator F {x : L | orderOf x ∣ e} = X ^ e - 1 := by
  let g := (X ^ e - 1 : F[X])
  have hg : orderOf (AdjoinRoot.root g) = e := orderOf_root_X_pow_sub_one F e
  have ho : (orderOf (AdjoinRoot.root g)).Coprime (Fintype.card F) := by rwa [hg]
  have hd := isLeast_finrank_of_isSplittingField L ho
  rw [hg] at hd
  have hm : g.Monic := by simpa [g] using (monic_X_pow_sub_C (1 : F) he.ne')
  have hr : (g.rootSet L).toFinset = ({x : L | orderOf x ∣ e} : Finset L) := by
    ext x
    rw [Set.mem_toFinset, mem_rootSet_of_ne hm.ne_zero]
    simp [g, orderOf_dvd_iff_pow_eq_one, sub_eq_zero]
  rw [← hr]
  exact ⟨separable_of_coprime_orderOf_root ho, hd, rootGenerator_rootSet F hm
    (separable_of_coprime_orderOf_root ho) (IsSplittingField.splits L g)⟩

/-! ### Problems on isomorphisms and conjugacy classes -/

/-- Problem 7.6: evaluation at an element of full degree is a bijection from the polynomials of
degree less than `n`. -/
example {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] {α : L}
    (hα : (minpoly F α).natDegree = finrank F L) :
    Set.BijOn (fun u : F[X] => aeval α u) {u | u.degree < finrank F L} Set.univ := by
  have hi : IsIntegral F α := .of_finite F α
  have hdeg : (minpoly F α).degree = finrank F L := by
    rw [degree_eq_natDegree (minpoly.ne_zero hi), hα]
  refine ⟨fun _ _ => trivial, fun u hu v hv h => ?_, fun y _ => ?_⟩
  · have hd := minpoly.dvd F α (p := u - v) (by simpa [sub_eq_zero] using h)
    exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hd
      (hdeg ▸ (degree_sub_le u v).trans_lt (max_lt hu hv)))
  · have htop : Algebra.adjoin F {α} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
        (Field.primitive_element_iff_minpoly_natDegree_eq F α).mpr hα]
      rfl
    have hy : y ∈ Algebra.adjoin F {α} := htop ▸ Algebra.mem_top
    obtain ⟨u, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval F α ▸ hy :)
    refine ⟨u %ₘ minpoly F α, hdeg ▸ degree_modByMonic_lt u (minpoly.monic hi), ?_⟩
    exact aeval_modByMonic_eq_self_of_root (minpoly.aeval F α)

/-- Problem 7.7(1)–(3): isomorphisms keep minimal polynomials, are determined by the image of one
generating element, and there are `n` of them. -/
example {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra (ZMod p) K]
    [Algebra (ZMod p) L] [Fintype K] [Fintype L] (h : Fintype.card K = Fintype.card L) :
    (∀ (ψ : K ≃ₐ[ZMod p] L) (β : K), minpoly (ZMod p) (ψ β) = minpoly (ZMod p) β) ∧
      (∀ (ψ ψ' : K ≃ₐ[ZMod p] L) (β : K),
        (minpoly (ZMod p) β).natDegree = finrank (ZMod p) K → ψ β = ψ' β → ψ = ψ') ∧
      Nat.card (K ≃ₐ[ZMod p] L) = finrank (ZMod p) K := by
  refine ⟨fun ψ β => minpoly.algEquiv_eq ψ β, fun ψ ψ' β hβ he => ?_, ?_⟩
  · have hi : IsAlgebraic (ZMod p) β := .of_finite _ β
    have htop : Algebra.adjoin (ZMod p) {β} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi,
        (Field.primitive_element_iff_minpoly_natDegree_eq _ β).mpr hβ]
      rfl
    have := AlgHom.ext_of_adjoin_eq_top (φ₁ := ψ.toAlgHom) (φ₂ := ψ'.toAlgHom) htop (by
      rintro x rfl
      exact he)
    ext x
    exact DFunLike.congr_fun this x
  · let e := FiniteField.algEquivOfCardEq p h
    rw [← IsGalois.card_aut_eq_finrank (ZMod p) K]
    exact Nat.card_congr ⟨fun ψ => ψ.trans e.symm, fun σ => σ.trans e, fun ψ => by ext; simp,
      fun σ => by ext; simp⟩

/-- Problem 7.7(4): the automorphisms are the powers of Frobenius. -/
example {F L : Type*} [Field F] [Fintype F] [Field L] [Finite L] [Algebra F L] (σ : L ≃ₐ[F] L) :
    ∃ i < finrank F L, ∀ x, σ x = x ^ Fintype.card F ^ i := by
  obtain ⟨i, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F L).2 σ
  exact ⟨i, i.isLt, fun x => by
    simp [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]⟩

/-- Problem 7.11(5)–(6), with the corrected orbit size `2 * 3 ^ n`. -/
example {L : Type*} [Field L] [Algebra (ZMod 2) L] {n : ℕ} {x : L}
    (hx : aeval x (trinomial n) = 0) :
    orderOf x = 3 ^ (n + 1) ∧ {y : L | IsConjRoot (ZMod 2) x y}.ncard = 2 * 3 ^ n := by
  refine ⟨(orderOf_eq_orderOf_root (irreducible_trinomial n) hx).trans
    (TrinomialField.orderOf_root n), ?_⟩
  rw [ncard_isConjRoot,
    ← minpoly.eq_of_irreducible_of_monic (irreducible_trinomial n) hx (monic_trinomial n),
    natDegree_trinomial]

/-! ### Worked examples and tables -/

/-- Example 7.2: the minimal polynomial of a complex number that is not real. -/
example (z : ℂ) (hz : z.im ≠ 0) :
    minpoly ℝ z = X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) := by
  have hd : (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) : ℝ[X]).natDegree = 2 := by
    compute_degree!
  have hm : (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) : ℝ[X]).Monic := by monicity!
  symm
  refine minpoly.eq_of_irreducible_of_monic ?_ ?_ hm
  · refine (Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hm (by omega) (by omega)).mpr
      (Multiset.eq_zero_of_forall_notMem fun t ht => ?_)
    have h0 := (mem_roots'.mp ht).2
    simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h0
    nlinarith [sq_nonneg (t - z.re), sq_pos_of_ne_zero hz]
  · apply Complex.ext <;> simp [pow_two] <;> ring

/-- Examples 7.1, 7.3–7.5 and 7.9: the irreducible factors over the field with two elements. Bit
`i` of a code is the coefficient of `X ^ i`. -/
example :
    (∀ b ∈ [2, 3, 7, 11, 13, 19, 25, 31, 0x57, 0x75], Irreducible (polyOfCode b)) ∧
    (X ^ 8 - X : (ZMod 2)[X]) = polyOfCode 2 * polyOfCode 3 * polyOfCode 11 * polyOfCode 13 ∧
    (X ^ 16 - X : (ZMod 2)[X]) = polyOfCode 2 * polyOfCode 3 * polyOfCode 7 * polyOfCode 19 *
      polyOfCode 25 * polyOfCode 31 ∧
    (X ^ 21 - 1 : (ZMod 2)[X]) = polyOfCode 3 * polyOfCode 7 * polyOfCode 11 *
      polyOfCode 13 * polyOfCode 0x57 * polyOfCode 0x75 := by
  have hX (n : ℕ) : (X ^ n : (ZMod 2)[X]) = polyOfCode (1 <<< n) := by
    rw [polyOfCode_shiftLeft, polyOfCode_one, mul_one]
  refine ⟨fun b hb => ?_, ?_, ?_, ?_⟩
  · have h : ∀ i ∈ [2, 3, 7, 11, 13, 19, 25, 31, 0x57, 0x75], isIrreducibleCode i = true := by
      decide +kernel
    exact (isIrreducibleCode_iff b).mp (h b hb)
  · rw [CharTwo.sub_eq_add, hX, ← pow_one X, hX]
    simp only [← polyOfCode_mulCode, ← polyOfCode_xor]
    congr 1
  · rw [CharTwo.sub_eq_add, hX, ← pow_one X, hX]
    simp only [← polyOfCode_mulCode, ← polyOfCode_xor]
    congr 1
  · rw [CharTwo.sub_eq_add, hX, ← polyOfCode_one]
    simp only [← polyOfCode_mulCode, ← polyOfCode_xor]
    congr 1

/-- Table 7.1 and Example 7.6: the numbers of irreducible binary polynomials. -/
example : (monicIrredOfDeg (ZMod 2) 1).card = 2 ∧ (monicIrredOfDeg (ZMod 2) 2).card = 1 ∧
    (monicIrredOfDeg (ZMod 2) 3).card = 2 ∧ (monicIrredOfDeg (ZMod 2) 4).card = 3 ∧
    (monicIrredOfDeg (ZMod 2) 6).card = 9 := by
  have h (n : ℕ) (hn : 1 ≤ n) := (mul_card_monicIrredOfDeg_eq_sum_moebius (ZMod 2) hn).1
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h6 := h 6 (by decide)
  rw [ZMod.card] at h1 h2 h3 h4 h6
  rw [show Nat.divisors 2 = {1, 2} by decide] at h2
  rw [show Nat.divisors 3 = {1, 3} by decide] at h3
  rw [show Nat.divisors 4 = {1, 2, 4} by decide] at h4
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at h6
  have m2 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have m3 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have m4 : ArithmeticFunction.moebius 4 = 0 :=
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree (by decide)
  have m6 : ArithmeticFunction.moebius 6 = 1 := by
    rw [show 6 = 2 * 3 by decide, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (by decide : Nat.Coprime 2 3), m2, m3, neg_mul_neg, one_mul]
  norm_num [m2, m3, m4, m6] at h1 h2 h3 h4 h6
  omega

/-- Table 7.3: the numbers of binary primitive polynomials of degrees one to four. -/
example (N : ℕ → ℕ) (hN : ∀ n, N n = {p : (ZMod 2)[X] | IsPrimitivePolynomial p ∧
    p.natDegree = n}.ncard) : N 1 = 1 ∧ N 2 = 1 ∧ N 3 = 2 ∧ N 4 = 2 := by
  have h (n : ℕ) (hn : 0 < n) : (2 ^ n - 1).totient = n * N n := by
    simpa [Nat.card_eq_fintype_card, ← hN] using
      totient_eq_mul_ncard_isPrimitivePolynomial (ZMod 2) hn
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  rw [show Nat.totient (2 ^ 1 - 1) = 1 by decide] at h1
  rw [show Nat.totient (2 ^ 2 - 1) = 2 by decide] at h2
  rw [show Nat.totient (2 ^ 3 - 1) = 6 by decide] at h3
  rw [show Nat.totient (2 ^ 4 - 1) = 8 by decide] at h4
  omega

/-- Tables 7.2, 7.4 and 7.5: the rows are cyclotomic cosets, they partition the residues, and the
last entry is the order of the elements of the row. -/
example :
    let table (e : ℕ) (rows : List (List ℕ × ℕ)) :=
      (rows.map Prod.fst).flatten.length == e &&
        (List.range e).all (fun i => (rows.map Prod.fst).flatten.contains i) &&
        rows.all (fun row => !row.1.isEmpty &&
          row.1.head! * 2 ^ row.1.length % e == row.1.head! &&
          row.1 == (List.range row.1.length).map (fun i => row.1.head! * 2 ^ i % e) &&
          row.1.all fun s => e / e.gcd s == row.2)
    table 15 [([0], 1), ([1, 2, 4, 8], 15), ([3, 6, 12, 9], 5), ([5, 10], 3),
      ([7, 14, 13, 11], 15)] = true ∧
    table 21 [([0], 1), ([1, 2, 4, 8, 16, 11], 21), ([3, 6, 12], 7), ([5, 10, 20, 19, 17, 13], 21),
      ([7, 14], 3), ([9, 18, 15], 7)] = true := by
  decide +kernel

/-! ### Numerical problems -/

section Order9

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L] {β : L}

/-- Problem 7.4(1): a nonzero root of `X ^ q - a X` in the ground field forces `a = 1`. -/
example {F : Type*} [Field F] [Fintype F] {a x : F} (hx : x ≠ 0)
    (h : x ^ Fintype.card F = a * x) : a = 1 := by
  rwa [FiniteField.pow_card, eq_comm, mul_eq_right₀ hx] at h

/-- Problem 7.5(1)–(2): the conjugacy classes are `{1}` and `{βⁱ, β⁻ⁱ}`. -/
example (hK : Fintype.card K = 8) (hβ : orderOf β = 9) :
    (∀ s < 9, (minpoly K (β ^ s)).natDegree = if s = 0 then 1 else 2) ∧
      ∀ s < 9, ∀ t < 9, IsConjRoot K (β ^ s) (β ^ t) ↔ s = t ∨ s + t = 9 := by
  have hf : IsOfFinOrder β := orderOf_pos_iff.mp (by omega)
  have hd (s i : ℕ) := natDegree_minpoly_pow_dvd_iff_modEq (F := K) hf (s := s) (i := i)
  simp only [hK, hβ] at hd
  have h1 : ∀ s < 9, (minpoly K (β ^ s)).natDegree = if s = 0 then 1 else 2 := by
    intro s hs
    have h2 := (Nat.dvd_prime Nat.prime_two).mp ((hd s 2).mpr (by interval_cases s <;> decide))
    have h3 := hd s 1
    rw [Nat.dvd_one] at h3
    split_ifs with h
    · exact h3.mpr (by subst h; decide)
    · exact h2.resolve_left fun h4 => by
        have := h3.mp h4
        interval_cases s <;> revert this <;> first | exact absurd rfl h | decide
  refine ⟨h1, fun s hs t ht => ?_⟩
  rw [isConjRoot_pow_iff_modEq hf, h1 s hs, hK, hβ]
  interval_cases s <;> interval_cases t <;> decide

/-- Problem 7.5(3)–(6): `βⁱ + β⁻ⁱ` lies in the subfield, the constant coefficients are one, the
value at `i = 3` is one, and the other values are roots of `X ^ 3 + X + 1`. -/
example (hK : Fintype.card K = 8) {x : L} (hx : x ^ 9 = 1) :
    (∃ t : K, algebraMap K L t = x + x⁻¹ ∧
      (x ≠ 1 → minpoly K x = X ^ 2 - C t * X + 1)) ∧
      (x ^ 3 = 1 → x ≠ 1 → x + x⁻¹ = 1) ∧
      (x ^ 3 ≠ 1 → (x + x⁻¹) ^ 3 + (x + x⁻¹) + 1 = 0) := by
  have hc : CharP K 2 := by
    obtain ⟨p, hc, n, hp, h⟩ := FiniteField.card' K
    have : p ∣ 2 ^ 3 := by
      rw [show 2 ^ 3 = Fintype.card K by omega, h]
      exact dvd_pow_self p n.ne_zero
    rwa [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)] at hc
  have : CharP L 2 := charP_of_injective_algebraMap' K 2
  have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  have h1 (y : L) (hy : y ^ 3 = 1) (hy1 : y ≠ 1) : y + y⁻¹ = 1 := by
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy
    have h3 : (y - 1) * (y ^ 2 + y + 1) = 0 := by linear_combination hy
    have h4 := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hy1)
    field_simp
    linear_combination h4 - y * h2
  have hF : (x + x⁻¹) ^ Fintype.card K = x + x⁻¹ := by
    rw [hK, show 8 = 2 ^ 3 by norm_num, add_pow_char_pow, inv_pow]
    have h8 : x ^ 2 ^ 3 = x⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hx]; ring)
    rw [h8, inv_inv, add_comm]
  have hint : IsIntegral K (x + x⁻¹) := by
    refine ⟨X ^ Fintype.card K - X, monic_X_pow_sub ?_, by simp [hF]⟩
    rw [degree_X]
    exact_mod_cast Fintype.one_lt_card
  obtain ⟨t, ht⟩ := minpoly.natDegree_eq_one_iff.mp (Nat.dvd_one.mp
    ((pow_card_pow_eq_self_iff (minpoly.irreducible hint) (minpoly.aeval K _) (s := 1)).mp
      (by rwa [pow_one])))
  refine ⟨⟨t, ht, fun hne => ?_⟩, h1 x, fun h3 => ?_⟩
  · have hm : (X ^ 2 - C t * X + 1 : K[X]).Monic := by monicity!
    have hdeg : (X ^ 2 - C t * X + 1 : K[X]).natDegree = 2 := by compute_degree!
    have hr : aeval x (X ^ 2 - C t * X + 1 : K[X]) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one, ht]
      linear_combination -hinv
    have hi : IsIntegral K x := ⟨_, hm, hr⟩
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm (minpoly.dvd K x hr) ?_).symm
    rw [hdeg]
    by_contra! hlt
    have h1 := minpoly.natDegree_eq_one_iff.mp
      (by have := minpoly.natDegree_pos hi; omega : (minpoly K x).natDegree = 1)
    obtain ⟨y, rfl⟩ := h1
    have hy : y ^ 8 = y := hK ▸ FiniteField.pow_card y
    rw [← map_pow, ← map_one (algebraMap K L), (algebraMap K L).injective.eq_iff] at hx
    have hy2 : (y - 1) ^ 2 = 0 := by
      have : (2 : K) = 0 := CharTwo.two_eq_zero
      linear_combination hx - y * hy - y * this + this
    exact hne (by rw [sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hy2), map_one])
  · have h4 := h1 (x ^ 3) (by rw [← pow_mul, hx]) h3
    rw [← inv_pow] at h4
    linear_combination h4 + (3 * x + 3 * x⁻¹) * hinv + (2 * x + 2 * x⁻¹ + 1) * h2

end Order9

/-- Problem 7.13: the two solutions for the sextic factors in Example 7.9. -/
example : ∀ a : Fin 7 → ZMod 2,
    (∀ k : Fin 13, ∑ i : Fin 7, ∑ j : Fin 7,
      (if i.val + (6 - j.val) = k.val then a i * a j else 0) =
      if k.val ∈ [12, 11, 9, 8, 6, 4, 3, 1, 0] then 1 else 0) ↔
      a = ![1, 1, 1, 0, 1, 0, 1] ∨ a = ![1, 0, 1, 0, 1, 1, 1] := by
  decide +kernel

/-- Problem 7.14(1), the splitting fields of `X ^ 7 - 1` and `X ^ 11 - 1`. The case `17` is
`Cslib.finrank_splittingField_X_pow_17_sub_one`. -/
example (L M : Type*) [Field L] [Algebra (ZMod 2) L] [IsSplittingField (ZMod 2) L (X ^ 7 - 1)]
    [Field M] [Algebra (ZMod 2) M] [IsSplittingField (ZMod 2) M (X ^ 11 - 1)] :
    finrank (ZMod 2) L = 3 ∧ finrank (ZMod 2) M = 10 := by
  have h7 := isLeast_finrank_of_isSplittingField L (a := (X ^ 7 - 1 : (ZMod 2)[X]))
    (by rw [orderOf_root_X_pow_sub_one, ZMod.card]; decide)
  have h11 := isLeast_finrank_of_isSplittingField M (a := (X ^ 11 - 1 : (ZMod 2)[X]))
    (by rw [orderOf_root_X_pow_sub_one, ZMod.card]; decide)
  rw [orderOf_root_X_pow_sub_one, ZMod.card] at h7 h11
  constructor
  · refine h7.unique ⟨by decide, fun m hm => ?_⟩
    by_contra! h
    have := hm.1
    have := hm.2
    interval_cases m <;> revert this <;> decide
  · refine h11.unique ⟨by decide, fun m hm => ?_⟩
    by_contra! h
    have := hm.1
    have := hm.2
    interval_cases m <;> revert this <;> decide

/-- Problem 7.14(2)–(3): a prime number `n` of roots, of which one has order one and the others
have order `n`. -/
example {L : Type*} [Field L] [Fintype L] [DecidableEq L] {n : ℕ} (hn : n.Prime)
    (hL : n ∣ Fintype.card L - 1) :
    (Finset.univ.filter fun x : L => orderOf x = 1).card = 1 ∧
      (Finset.univ.filter fun x : L => orderOf x = n).card = n - 1 := by
  have h {d : ℕ} (hd0 : 0 < d) (hd : d ∣ Fintype.card L - 1) :
      (Finset.univ.filter fun x : L => orderOf x = d).card = d.totient := by
    obtain ⟨α, hα⟩ := exists_orderOf_eq_of_dvd_natCard_sub_one (E := L) (d := d)
      (by rwa [Nat.card_eq_fintype_card])
    have hp : IsPrimitiveRoot α d := by
      rw [← hα]
      exact .orderOf α
    rw [← hp.card_primitiveRoots]
    congr 1
    ext x
    rw [Finset.mem_filter, mem_primitiveRoots hd0, IsPrimitiveRoot.iff_orderOf]
    simp
  exact ⟨by simpa using h one_pos (one_dvd _), by rw [h hn.pos hL, Nat.totient_prime hn]⟩

/-- Problem 7.14(4)–(5): the cosets of `1` and `3`. For `n = 11` they agree. -/
example : (List.range 3).map (2 ^ · % 7) = [1, 2, 4] ∧
    (List.range 3).map (3 * 2 ^ · % 7) = [3, 6, 5] ∧
    ((List.range 10).map (2 ^ · % 11)).Perm (List.range' 1 10) ∧
    ((List.range 10).map (3 * 2 ^ · % 11)).Perm (List.range' 1 10) ∧
    (List.range 8).map (2 ^ · % 17) = [1, 2, 4, 8, 16, 15, 13, 9] ∧
    (List.range 8).map (3 * 2 ^ · % 17) = [3, 6, 12, 7, 14, 11, 5, 10] := by
  decide +kernel

/-- Problem 7.14(6): only `n = 11` gives an irreducible polynomial. -/
example : ¬ Irreducible (∑ j ∈ Finset.range 7, (X : (ZMod 2)[X]) ^ j) ∧
    Irreducible (∑ j ∈ Finset.range 11, (X : (ZMod 2)[X]) ^ j) ∧
    ¬ Irreducible (∑ j ∈ Finset.range 17, (X : (ZMod 2)[X]) ^ j) := by
  have h7 : orderOf (2 : ZMod 7) = 3 := orderOf_eq_prime (by decide) (by decide)
  have h17 : orderOf (2 : ZMod 17) = 8 :=
    orderOf_eq_prime_pow (p := 2) (n := 2) (by decide) (by decide)
  have h11 : orderOf (2 : ZMod 11) = 10 := by
    rw [orderOf_eq_iff (by decide)]
    decide
  rw [irreducible_geom_sum_iff, irreducible_geom_sum_iff, irreducible_geom_sum_iff, ZMod.card,
    Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, h7, h11, h17]
  decide

/-- The omitted case of Problem 7.15(2): `1 + X` is irreducible although `4` is zero modulo two. -/
example {K : Type*} [Field K] [Fintype K] (hK : Fintype.card K = 4) :
    Irreducible (∑ j ∈ Finset.range 2, (X : K[X]) ^ j) ∧ orderOf (Fintype.card K : ZMod 2) = 0 := by
  refine ⟨irreducible_geom_sum_iff.mpr ⟨Nat.prime_two, .inl rfl⟩, ?_⟩
  rw [hK, show ((4 : ℕ) : ZMod 2) = 0 by decide, orderOf_zero]

/-- Problem 7.9 at degrees four and five. -/
example : (∃ p : (ZMod 2)[X], Irreducible p ∧ p.natDegree = 4 ∧
    ¬ IsPrimitivePolynomial p) ∧
    ∀ p : (ZMod 2)[X], Irreducible p → p.natDegree = 5 → IsPrimitivePolynomial p := by
  refine ⟨?_, (forall_isPrimitivePolynomial_iff_prime (ZMod.card 2) (by decide)).mpr (by norm_num)⟩
  have h := (forall_isPrimitivePolynomial_iff_prime (ZMod.card 2) (m := 4) (by decide)).not.mpr
    (by norm_num)
  push Not at h
  exact h

/-! ### Trace sequences -/

section TraceSequences

open Cslib.LinearRecurringSeq

/-- Problem 7.12(1): the recurrence in the book's form, for a root `α` of `σ` with `σ₀ = 1`. -/
example {F E : Type*} [Field F] [Field E] [Algebra F E] {α η : E} {σ : F[X]}
    (h0 : σ.coeff 0 = 1) (hα : aeval α σ = 0) {i : ℕ} (hi : σ.natDegree ≤ i) :
    traceSeq F α⁻¹ η i =
      -∑ j ∈ Finset.range σ.natDegree, σ.coeff (j + 1) * traceSeq F α⁻¹ η (i - (j + 1)) := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_aeval_zero', h0, map_one] at hα
    exact one_ne_zero hα
  have h : ∑ j ∈ Finset.range (σ.natDegree + 1),
      σ.coeff j * traceSeq F α⁻¹ η (i - j) = 0 := by
    have hj {j : ℕ} (hj : j ∈ Finset.range (σ.natDegree + 1)) :
        σ.coeff j * traceSeq F α⁻¹ η (i - j) =
          Algebra.trace F E (η * α⁻¹ ^ i * (σ.coeff j • α ^ j)) := by
      have hji : j ≤ i := by have := Finset.mem_range.mp hj; omega
      rw [traceSeq_apply, ← smul_eq_mul, ← map_smul, mul_smul_comm, mul_assoc]
      congr 3
      rw [inv_pow, inv_pow, ← div_eq_inv_mul, eq_div_iff (pow_ne_zero _ hα0),
        inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hα0), ← pow_add, Nat.sub_add_cancel hji]
    rw [Finset.sum_congr rfl fun j h => hj h, ← map_sum, ← Finset.mul_sum,
      ← aeval_eq_sum_range, hα, mul_zero, map_zero]
  rw [Finset.sum_range_succ', h0, one_mul, Nat.sub_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Problem 7.12(2): the recurrence of `σ` is that of the minimal polynomial of `α⁻¹`, which is the
reverse of `σ`. -/
example {F E : Type*} [Field F] [Field E] [Algebra F E] {α : E} {σ : F[X]} (hi : Irreducible σ)
    (h0 : σ.coeff 0 = 1) (hα : aeval α σ = 0) : minpoly F α⁻¹ = σ.reverse := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_aeval_zero', h0, map_one] at hα
    exact one_ne_zero hα
  have hc : σ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hi.ne_zero
  have hm : minpoly F α = σ * C σ.leadingCoeff⁻¹ := (minpoly.eq_of_irreducible hi hα).symm
  have hint : IsIntegral F α := isAlgebraic_iff_isIntegral.mp ⟨σ, hi.ne_zero, hα⟩
  rw [(minpoly_inv_eq_C_mul_reverse hint hα0).1, hm, reverse_mul_of_domain, reverse_C,
    coeff_mul_C, h0, one_mul, inv_inv, mul_comm, mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1,
    mul_one]

/-- Problem 7.12: in the setting of the book, `α⁻¹` generates the extension. -/
example {F E : Type*} [Field F] [Field E] [Algebra F E] {α : E} {σ : F[X]} (hi : Irreducible σ)
    (h0 : σ.coeff 0 = 1) (hα : aeval α σ = 0) (hE : Module.finrank F E = σ.natDegree) :
    Algebra.adjoin F {α⁻¹} = ⊤ := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_aeval_zero', h0, map_one] at hα
    exact one_ne_zero hα
  have : FiniteDimensional F E := .of_finrank_pos (hE ▸ hi.natDegree_pos)
  have hc : σ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hi.ne_zero
  have hd : (minpoly F α⁻¹).natDegree = Module.finrank F E := by
    rw [(minpoly_inv_eq_C_mul_reverse (Algebra.IsIntegral.isIntegral α) hα0).2,
      ← minpoly.eq_of_irreducible hi hα, natDegree_mul_C (inv_ne_zero hc), hE]
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (.of_finite F α⁻¹),
    (Field.primitive_element_iff_minpoly_natDegree_eq F α⁻¹).mpr hd,
    IntermediateField.top_toSubalgebra]

/-- Problem 7.12(8): the coefficients of `ω`, which has degree less than `m`, are the coordinates
of `-η α σ'(α)` in the basis `1, α, …, α ^ (m - 1)`. -/
example {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    {α η : E} (hα : Algebra.adjoin F {α⁻¹} = ⊤) {σ ω : F[X]} (hσ : aeval α σ = 0)
    (hd : ω.degree < Module.finrank F E)
    (hω : (σ : PowerSeries F) * PowerSeries.mk (traceSeq F α⁻¹ η) = ω) :
    ∑ i ∈ Finset.range (Module.finrank F E), ω.coeff i • α ^ i =
      -(η * α * aeval α (derivative σ)) := by
  have h : aeval α ω = -(η * α * aeval α (derivative σ)) := by
    simpa using aeval_inv_of_mul_mk_traceSeq hα (by simpa using hσ) hω
  rw [← h]
  obtain rfl | h0 := eq_or_ne ω 0
  · simp
  · rw [aeval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).mpr hd)]

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Algebra (ZMod 2) E]

/-- Problem 7.16: the field has an element of order `p`, and it can be chosen so that its inverse
has trace zero. -/
example (h2 : orderOf (2 : ZMod p) = p / 2) (hE : finrank (ZMod 2) E = p / 2) :
    ∃ α : E, orderOf α = p ∧ Algebra.trace (ZMod 2) E α⁻¹ = 0 := by
  have hp := (Fact.out : p.Prime)
  have hp2 := hp.two_le
  have : FiniteDimensional (ZMod 2) E := .of_finrank_pos (by omega)
  have : Finite E := Module.finite_of_finite (ZMod 2)
  have hd : p ∣ Nat.card E - 1 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hE,
      ForMathlib.ZMod.dvd_pow_sub_one_iff two_pos]
    exact_mod_cast h2.dvd
  obtain ⟨u, ha⟩ := exists_orderOf_eq_of_dvd_natCard_sub_one hd
  obtain ⟨j, hj⟩ : ∃ j : ZMod p, ¬ IsSquare j := by
    refine FiniteField.exists_nonsquare fun h => ?_
    rw [ZMod.ringChar_zmod_n] at h
    subst h
    have h0 : (2 : ZMod 2) = 0 := rfl
    rw [h0, orderOf_zero] at h2
    omega
  have hjp : ¬ p ∣ j.val := fun h => hj (by
    rw [← ZMod.natCast_zmod_val j, (ZMod.natCast_eq_zero_iff _ _).mpr h]
    exact IsSquare.zero)
  have h1p : ¬ p ∣ 1 := hp.one_lt.ne' ∘ Nat.dvd_one.mp
  have hs := trace_pow_add_trace_pow_of_orderOf h2 hE ha h1p hjp (by simp [hj])
  have hz : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  have hinv (v : E) : orderOf v⁻¹ = orderOf v := by simp [orderOf_eq_orderOf_iff]
  rcases hz (Algebra.trace (ZMod 2) E (u ^ 1)) with h | h
  · exact ⟨u⁻¹, (hinv u).trans ha, by rwa [inv_inv, ← pow_one u]⟩
  · refine ⟨(u ^ j.val)⁻¹, ?_, ?_⟩
    · rw [hinv, Nat.Coprime.orderOf_pow, ha]
      rwa [ha, hp.coprime_iff_not_dvd]
    · rw [inv_inv]
      rw [h] at hs
      exact add_eq_left.mp hs

/-- The hypothesis of Problem 7.16 holds for `p = 7` and `p = 17`, with `m` odd and even. -/
example : orderOf (2 : ZMod 7) = 7 / 2 ∧ orderOf (2 : ZMod 17) = 17 / 2 := by
  constructor <;> exact (orderOf_eq_iff (by norm_num)).mpr (by decide)

/-- Problem 7.16(5) for `p = 7`: the period is `1, 0, 0, 1, 0, 1, 1`. -/
example (hE : finrank (ZMod 2) E = 3) {α : E} (ha : orderOf α = 7)
    (h0 : Algebra.trace (ZMod 2) E α⁻¹ = 0) :
    (List.range 7).map (traceSeq (ZMod 2) α⁻¹ 1) = [1, 0, 0, 1, 0, 1, 1] := by
  have h2 : orderOf (2 : ZMod 7) = 7 / 2 := (orderOf_eq_iff (by norm_num)).mpr (by decide)
  have ha' : orderOf α⁻¹ = 7 := by
    rw [← ha]
    exact orderOf_eq_orderOf_iff.mpr fun n => by rw [inv_pow, inv_eq_one]
  have h : traceSeq (ZMod 2) α⁻¹ 1 = fun i : ℕ =>
      if 7 ∣ i then ((7 / 2 : ℕ) : ZMod 2) else if IsSquare (i : ZMod 7) then 0 else 1 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    ext i
    rw [traceSeq_apply, one_mul, trace_pow_eq_ite_of_orderOf h2 hE ha' h0]
  rw [h]
  decide

end TraceSequences

end CslibFrontierTests.FiniteFieldStructure
