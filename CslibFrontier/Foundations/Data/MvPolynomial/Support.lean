/-
Copyright (c) 2026 Vincent Palma, Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, polynomial support bounds)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Support bounds for multivariate polynomials

The support size of a sum is at most the sum of the support sizes, and the support size of
a product is at most their product. In particular,
multiplication by a monomial does not increase support size, and neither does substituting a
variable or a constant for each variable. Every monomial in the support of a finite product
decomposes as a sum of monomials from the supports of the factors
(`Cslib.ForMathlib.MvPolynomial.exists_sum_of_mem_support_prod`,
`Cslib.ForMathlib.MvPolynomial.exists_mem_support_of_mem_support_prod`). These bounds hold over any
commutative semiring, allowing zero coefficients, zero divisors and cancellation.
-/

public section

namespace MvPolynomial

variable {V R : Type*} [CommSemiring R]

/-- A sum has at most as many supported monomials as its two summands together. -/
theorem card_support_add_le (p q : MvPolynomial V R) :
    (p + q).support.card ≤ p.support.card + q.support.card := by
  classical
  exact (Finset.card_le_card support_add).trans (Finset.card_union_le _ _)

/-- A monomial has at most one support element, including when the coefficient is zero. -/
theorem card_support_monomial_le_one (m : V →₀ ℕ) (a : R) :
    (monomial m a).support.card ≤ 1 :=
  (Finset.card_le_card support_monomial_subset).trans_eq (Finset.card_singleton _)

/-- A single variable has at most one support element (zero in the trivial semiring). -/
theorem card_support_X_le_one (v : V) :
    (X v : MvPolynomial V R).support.card ≤ 1 :=
  card_support_monomial_le_one (Finsupp.single v 1) 1

/-- A product has at most as many supported monomials as pairs from the two supports. -/
theorem card_support_mul_le (p q : MvPolynomial V R) :
    (p * q).support.card ≤ p.support.card * q.support.card := by
  classical
  exact (Finset.card_le_card (support_mul p q)).trans Finset.card_add_le

/-- Multiplication by a monomial does not increase support size, regardless of its coefficient. -/
theorem card_support_monomial_mul_le (m : V →₀ ℕ) (a : R) (p : MvPolynomial V R) :
    (monomial m a * p).support.card ≤ p.support.card := by
  classical
  calc
    _ ≤ (monomial m a).support.card * p.support.card := card_support_mul_le _ _
    _ ≤ 1 * p.support.card := Nat.mul_le_mul_right _ (card_support_monomial_le_one m a)
    _ = _ := one_mul _

end MvPolynomial

open MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- Substituting a variable or a constant for each variable does not increase the number of
monomials: the image of a polynomial has at most as many supported monomials as the polynomial. -/
theorem card_support_aeval_le {σ τ : Type*} {g : σ → MvPolynomial τ R}
    (hg : ∀ v, (∃ w, g v = X w) ∨ ∃ c, g v = C c) (p : MvPolynomial σ R) :
    (aeval g p).support.card ≤ p.support.card := by
  classical
  have hC : ∀ c : R, (C c : MvPolynomial τ R).support.card ≤ 1 := fun c => by
    rw [C_apply]; exact card_support_monomial_le_one _ _
  have hone : ∀ v, (g v).support.card ≤ 1 := fun v => (hg v).elim
    (fun ⟨w, hw⟩ => hw ▸ card_support_monomial_le_one _ _) fun ⟨c, hc⟩ => hc ▸ hC c
  have hpow : ∀ (v : σ) (k : ℕ), (g v ^ k).support.card ≤ 1 := by
    intro v k
    induction k with
    | zero => rw [pow_zero, ← C_1]; exact hC 1
    | succ k ih =>
      rw [pow_succ]
      exact (card_support_mul_le _ _).trans (by simpa using Nat.mul_le_mul ih (hone v))
  have hprod : ∀ (T : Finset σ) (f : σ → ℕ), (∏ i ∈ T, g i ^ f i).support.card ≤ 1 := by
    intro T f
    induction T using Finset.induction_on with
    | empty => rw [Finset.prod_empty, ← C_1]; exact hC 1
    | insert a T ha ih =>
      rw [Finset.prod_insert ha]
      exact (card_support_mul_le _ _).trans (by simpa using Nat.mul_le_mul (hpow a (f a)) ih)
  have hterm : ∀ (s : σ →₀ ℕ) (a : R), (aeval g (monomial s a)).support.card ≤ 1 := by
    intro s a
    rw [aeval_monomial, algebraMap_eq]
    exact (card_support_mul_le _ _).trans (by
      simpa [Finsupp.prod] using Nat.mul_le_mul (hC a) (hprod s.support s))
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (Finset.card_le_card support_sum).trans (Finset.card_biUnion_le.trans ?_)
  simpa using Finset.sum_le_card_nsmul _ _ 1 fun s _ => hterm s _

/-- Every monomial in the support of a finite product of polynomials is a sum of monomials from
the supports of the factors. -/
theorem exists_sum_of_mem_support_prod {V ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial V R) {e : V →₀ ℕ} (he : e ∈ (∏ j ∈ s, f j).support) :
    ∃ y : ι → V →₀ ℕ, (∀ j ∈ s, y j ∈ (f j).support) ∧ ∑ j ∈ s, y j = e := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty =>
    rw [Finset.prod_empty] at he
    have he0 : e = 0 := by
      rw [mem_support_iff, coeff_one] at he
      by_contra h
      exact he (ite_eq_right h)
    exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), he0.symm⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at he
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
    obtain ⟨y, hy, rfl⟩ := ih hm₂
    refine ⟨Function.update y a m₁, fun j hj => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hjs
      · simpa only [Function.update_self] using hm₁
      · have hja : j ≠ a := fun h => ha (h ▸ hjs)
        simpa only [Function.update_of_ne hja] using hy j hjs
    · rw [Finset.sum_insert ha, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hjs => ?_
      have hja : j ≠ a := fun h => ha (h ▸ hjs)
      exact Function.update_of_ne hja _ _

/-- Every variable appearing in a monomial in the support of a finite product of polynomials
appears in some monomial in the support of one of the factors. -/
theorem exists_mem_support_of_mem_support_prod {V ι : Type*} {s : Finset ι}
    {f : ι → MvPolynomial V R} {e : V →₀ ℕ} {v : V}
    (he : e ∈ (∏ j ∈ s, f j).support) (hv : v ∈ e.support) :
    ∃ j ∈ s, ∃ a ∈ (f j).support, v ∈ a.support := by
  classical
  obtain ⟨y, hy, rfl⟩ := exists_sum_of_mem_support_prod s f he
  clear he
  induction s using Finset.induction_on with
  | empty => simp at hv
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj] at hv
    rcases Finset.mem_union.mp (Finsupp.support_add hv) with hvj | hvs
    · exact ⟨j, Finset.mem_insert_self j s, y j, hy j (Finset.mem_insert_self j s), hvj⟩
    · obtain ⟨j', hj', a, ha, hva⟩ := ih (fun k hk => hy k (Finset.mem_insert_of_mem hk)) hvs
      exact ⟨j', Finset.mem_insert_of_mem hj', a, ha, hva⟩

end Cslib.ForMathlib.MvPolynomial
