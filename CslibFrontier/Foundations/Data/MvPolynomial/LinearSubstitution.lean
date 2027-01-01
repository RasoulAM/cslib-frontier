/-
Copyright (c) 2026 Aviv Bar Natan, 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, linear substitutions in multivariate polynomials)

public import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Tactic.TotalDegree

/-!
# Linear substitutions

`Cslib.ForMathlib.MvPolynomial.linearSubst A` is the substitution `f ↦ f (A x)` of the linear forms
`∑ j, A i j * X j` for the variables. Substitutions compose as matrices multiply, so the
substitution of an invertible matrix is injective. By the chain rule, a linear substitution maps
a space of polynomials closed under partial derivatives to such a space.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.linearSubst`: the algebra homomorphism `f ↦ f (A x)`.

## Main results

* `MvPolynomial.linearSubst_linearSubst`: substitutions compose as matrices multiply.
* `Cslib.ForMathlib.MvPolynomial.eval_linearSubst`: evaluating `linearSubst A p` at `v` evaluates
  `p` at `A.mulVec v`.
* `Cslib.ForMathlib.MvPolynomial.totalDegree_linearSubst_le`: linear substitution does not
  increase total degree.
* `Cslib.ForMathlib.MvPolynomial.linearSubst_injective`: the substitution of an invertible matrix
  is injective.
* `Cslib.ForMathlib.MvPolynomial.pderiv_linearSubst`: the chain rule.
* `MvPolynomial.pderiv_mem_map_linearSubst`: the image of a derivative-closed space is
  derivative-closed.
-/

@[expose] public section

open MvPolynomial

variable {σ τ υ R : Type*}

namespace Cslib.ForMathlib.MvPolynomial

variable [CommSemiring R] [Fintype τ]

/-- The linear substitution `f ↦ f (A x)`, replacing the variable `X i` by `∑ j, A i j * X j`. -/
noncomputable def linearSubst (A : Matrix σ τ R) : MvPolynomial σ R →ₐ[R] MvPolynomial τ R :=
  aeval fun i => ∑ j, C (A i j) * X j

end Cslib.ForMathlib.MvPolynomial

open Cslib.ForMathlib.MvPolynomial

namespace MvPolynomial

variable [CommSemiring R] [Fintype τ]

/-- Linear substitutions compose as matrices multiply. -/
theorem linearSubst_linearSubst [Fintype υ] (A : Matrix σ τ R) (B : Matrix τ υ R)
    (p : MvPolynomial σ R) : linearSubst B (linearSubst A p) = linearSubst (A * B) p := by
  rw [linearSubst, linearSubst, linearSubst, comp_aeval_apply]
  refine congrArg (fun L => aeval L p) (funext fun i => ?_)
  simp only [map_sum, map_mul, algHom_C, aeval_X, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

end MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

variable [CommSemiring R] [Fintype τ]

/-- The substitution of the identity matrix is the identity. -/
theorem linearSubst_one [DecidableEq τ] (p : MvPolynomial τ R) :
    linearSubst (1 : Matrix τ τ R) p = p := by
  rw [linearSubst]
  simpa [Matrix.one_apply] using aeval_X_left_apply p

/-- Evaluating `linearSubst A p` at `v` equals evaluating `p` at `A.mulVec v`. -/
@[simp, scoped grind =]
theorem eval_linearSubst (A : Matrix σ τ R) (p : MvPolynomial σ R) (v : τ → R) :
    eval v (linearSubst A p) = eval (A.mulVec v) p := by
  rw [linearSubst, ← aeval_eq_eval, ← aeval_eq_eval, comp_aeval_apply]
  refine congrArg (fun L => aeval L p) (funext fun i => ?_)
  simp [Matrix.mulVec, dotProduct]

/-- Linear substitution does not increase total degree. -/
theorem totalDegree_linearSubst_le (A : Matrix σ τ R) (p : MvPolynomial σ R) :
    (linearSubst A p).totalDegree ≤ p.totalDegree := by
  refine totalDegree_aeval_le (fun i => ?_) p
  total_degree

/-- The chain rule for a linear substitution. -/
theorem pderiv_linearSubst [Fintype σ] (A : Matrix σ τ R) (p : MvPolynomial σ R) (j : τ) :
    pderiv j (linearSubst A p) = ∑ i, A i j • linearSubst A (pderiv i p) := by
  classical
  have hd (i : σ) : pderiv j (∑ k, C (A i k) * X k) = C (A i j) := by
    simp only [map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp
  rw [linearSubst, Cslib.ForMathlib.MvPolynomial.pderiv_aeval]
  exact Finset.sum_congr rfl fun i _ => by rw [hd i, smul_eq_C_mul, mul_comm]

end Cslib.ForMathlib.MvPolynomial

namespace MvPolynomial

variable [CommSemiring R] [Fintype τ]

/-- A linear substitution maps a space closed under partial derivatives to such a space. -/
theorem pderiv_mem_map_linearSubst [Finite σ] (A : Matrix σ τ R)
    {V : Submodule R (MvPolynomial σ R)} (hV : ∀ i, ∀ p ∈ V, pderiv i p ∈ V) (j : τ)
    {q : MvPolynomial τ R} (hq : q ∈ V.map (linearSubst A).toLinearMap) :
    pderiv j q ∈ V.map (linearSubst A).toLinearMap := by
  have := Fintype.ofFinite σ
  obtain ⟨p, hp, rfl⟩ := hq
  rw [AlgHom.toLinearMap_apply, pderiv_linearSubst]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (hV i p hp))

end MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

/-- The linear substitution of an invertible matrix is injective. -/
theorem linearSubst_injective [CommRing R] [Fintype τ] [DecidableEq τ] {A : Matrix τ τ R}
    (hA : IsUnit A.det) : Function.Injective (linearSubst A) :=
  Function.LeftInverse.injective (g := linearSubst A⁻¹) fun p => by
    rw [linearSubst_linearSubst, Matrix.mul_nonsing_inv _ hA, linearSubst_one]

end Cslib.ForMathlib.MvPolynomial
