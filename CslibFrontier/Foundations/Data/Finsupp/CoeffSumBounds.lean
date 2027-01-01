/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, additive monoid algebras)

public import CslibFrontier.Init
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weighted coefficient sums of additive monoid algebras

A finitely supported function on an additive monoid carries the usual convolution product.
If a coefficient weight is subadditive, its sum over the support is subadditive. If the weight
is also submultiplicative, the support sum is submultiplicative under convolution. Polynomial
and multivariate-polynomial coefficient norms are instances of these two facts.

## Main results

* `Cslib.ForMathlib.AddMonoidAlgebra.sum_add_le_of_subadditive`: weighted support sums are
  subadditive.
* `Cslib.ForMathlib.AddMonoidAlgebra.sum_mul_le_of_submultiplicative`: weighted support sums
  are submultiplicative under convolution.
-/

public section

open Finset

namespace Cslib.ForMathlib.AddMonoidAlgebra

variable {M R S : Type*} [Semiring R]

/-- The weighted support sum of a subadditive coefficient weight is subadditive. -/
theorem sum_add_le_of_subadditive [AddCommMonoid S] [Preorder S] [IsOrderedAddMonoid S]
    {ν : R → S} (h0 : ν 0 = 0) (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (p q : AddMonoidAlgebra R M) :
    ((p + q).coeff.sum fun _ a => ν a) ≤
      (p.coeff.sum fun _ a => ν a) + q.coeff.sum fun _ a => ν a := by
  classical
  have hs (r : AddMonoidAlgebra R M) (s : Finset M) (h : r.coeff.support ⊆ s) :
      (r.coeff.sum fun _ a => ν a) = ∑ i ∈ s, ν (r.coeff i) :=
    Finsupp.sum_of_support_subset r.coeff h (fun _ a => ν a) (fun _ _ => h0)
  let s := p.coeff.support ∪ q.coeff.support
  rw [hs (p + q) s (by simpa only [AddMonoidAlgebra.coeff_add] using Finsupp.support_add),
    hs p s subset_union_left, hs q s subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    simpa only [AddMonoidAlgebra.coeff_add, add_apply] using
      hadd (p.coeff i) (q.coeff i)

/-- The weighted support sum of a subadditive, submultiplicative coefficient weight is
submultiplicative under convolution. -/
theorem sum_mul_le_of_submultiplicative [Add M] [NonUnitalNonAssocSemiring S] [Preorder S]
    [IsOrderedAddMonoid S]
    {ν : R → S} (h0 : ν 0 = 0) (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hmul : ∀ a b, ν (a * b) ≤ ν a * ν b) (p q : AddMonoidAlgebra R M) :
    ((p * q).coeff.sum fun _ a => ν a) ≤
      (p.coeff.sum fun _ a => ν a) * q.coeff.sum fun _ a => ν a := by
  classical
  let N : AddMonoidAlgebra R M → S := fun r => r.coeff.sum fun _ a => ν a
  have hN0 : N 0 = 0 := by simp [N]
  have hNadd : ∀ r s, N (r + s) ≤ N r + N s := sum_add_le_of_subadditive h0 hadd
  change N (p * q) ≤ N p * N q
  rw [AddMonoidAlgebra.mul_def]
  simp only [Finsupp.sum]
  calc
    _ ≤ ∑ i ∈ p.coeff.support, ∑ j ∈ q.coeff.support,
        N (AddMonoidAlgebra.single (i + j) (p.coeff i * q.coeff j)) :=
      (le_sum_of_subadditive N hN0.le hNadd _ _).trans
        (sum_le_sum fun i _ => le_sum_of_subadditive N hN0.le hNadd _ _)
    _ ≤ ∑ i ∈ p.coeff.support, ∑ j ∈ q.coeff.support,
        ν (p.coeff i) * ν (q.coeff j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => by
        simpa only [N, AddMonoidAlgebra.coeff_single] using
          (Finsupp.sum_single_index (h := fun _ a => ν a) h0).trans_le (hmul _ _)
    _ = N p * N q := by
      simp only [N, Finsupp.sum]
      exact (sum_mul_sum _ _ _ _).symm

end Cslib.ForMathlib.AddMonoidAlgebra
