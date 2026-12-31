/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, chain rule for derivations of multivariate polynomials)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Chain Rule for Derivations on Multivariate Polynomials

This module proves the general chain rule for any `R`-derivation `D : Derivation R A M` composed
with polynomial evaluation `MvPolynomial.aeval f`
(`Cslib.ForMathlib.MvPolynomial.derivation_aeval_eq_sum`): for any finite set `s` containing
`g.vars`,
`D (MvPolynomial.aeval f g) = ∑ i ∈ s, MvPolynomial.aeval f (MvPolynomial.pderiv i g) • D (f i)`.

Specializing `D` to `MvPolynomial.pderiv` yields the chain rule for formal partial derivatives,
and specializing `f := MvPolynomial.X` yields the derivation expansion on `MvPolynomial`.

## Main results

* `Cslib.ForMathlib.MvPolynomial.derivation_aeval_eq_sum`: general chain rule for any
  `R`-derivation composed with `MvPolynomial.aeval`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

open scoped BigOperators

namespace Cslib.ForMathlib.MvPolynomial

/-- **Chain rule** for any `R`-derivation `D : Derivation R A M` composed with
`MvPolynomial.aeval f`: for any finite set `s` containing `g.vars`,
`D (aeval f g) = ∑ i ∈ s, aeval f (pderiv i g) • D (f i)`. -/
theorem derivation_aeval_eq_sum {R A M ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M]
    (D : Derivation R A M) (f : ι → A) (s : Finset ι) (g : MvPolynomial ι R)
    (hg : g.vars ⊆ s) :
    D (MvPolynomial.aeval f g) =
      ∑ i ∈ s, MvPolynomial.aeval f (MvPolynomial.pderiv i g) • D (f i) := by
  classical
  induction g using MvPolynomial.induction_on generalizing s with
  | C r =>
    simp only [MvPolynomial.aeval_C, Derivation.map_algebraMap, MvPolynomial.pderiv_C, map_zero,
      zero_smul, Finset.sum_const_zero]
  | add p q hp hq =>
    have hstep := calc
      D (MvPolynomial.aeval f (p + q))
          = D (MvPolynomial.aeval f p) + D (MvPolynomial.aeval f q) := by rw [map_add, map_add]
      _ = ∑ i ∈ s ∪ p.vars ∪ q.vars,
            MvPolynomial.aeval f (MvPolynomial.pderiv i (p + q)) • D (f i) := by
          rw [hp _ (fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)),
            hq _ (fun x hx => Finset.mem_union_right _ hx), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_add, map_add, add_smul]
    rw [hstep]
    refine (Finset.sum_subset (fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_left _ hx)) fun i _ hi => ?_).symm
    simp [MvPolynomial.pderiv_eq_zero_of_notMem_vars fun h => hi (hg h)]
  | mul_X p j hp =>
    let t := insert j (s ∪ p.vars)
    have hstep :
        D (MvPolynomial.aeval f (p * MvPolynomial.X j)) =
          ∑ i ∈ t,
            MvPolynomial.aeval f (MvPolynomial.pderiv i (p * MvPolynomial.X j)) • D (f i) := by
      rw [map_mul, MvPolynomial.aeval_X, D.leibniz,
        hp t (fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)), Finset.smul_sum]
      have hsingle : MvPolynomial.aeval f p • D (f j) =
          ∑ i ∈ t, (if i = j then MvPolynomial.aeval f p else 0) • D (f i) := by
        rw [Finset.sum_eq_single j] <;> simp [t]
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, map_mul,
        MvPolynomial.aeval_X, add_smul, smul_smul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Pi.single_eq_same, map_one, mul_one,
          mul_comm (f i), add_comm]
      · simp only [hij, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hij), map_zero, mul_zero,
          zero_smul, add_zero, zero_add, mul_comm (f j)]
    rw [hstep]
    refine (Finset.sum_subset (fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)) fun i _ hi => ?_).symm
    simp [MvPolynomial.pderiv_eq_zero_of_notMem_vars fun h => hi (hg h)]

end Cslib.ForMathlib.MvPolynomial
