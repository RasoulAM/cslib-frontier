/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.FinDist
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import CslibFrontier.Foundations.Probability.ReverseHypercontractivity.WeightedReverseHolder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite Reversible Markov Semigroups and `p`-Log-Sobolev Monotonicity

This module formalizes Sections 1.2-1.3, 2, and 3 of Mossel, Oleszkiewicz, and Sen,
*On Reverse Hypercontractivity* [MosselOleszkiewiczSen2013] (arXiv:1108.1210v5; GAFA 23(3), 2013):
finite reversible Markov semigroups, generalized Stroock-Varopoulos Dirichlet-form comparison
inequalities, and `p`-log-Sobolev duality and monotonicity on `[0, 2]`.

## Main definitions

* `Cslib.Probability.ReverseHypercontractivity.FiniteMarkovSemigroup`: a finite reversible
  continuous-time Markov semigroup `(T_t)_{t ≥ 0} = (exp(-t L))_{t ≥ 0}` with strictly positive
  stationary law `dist : FinDist ℝ α` and self-adjoint generator `gen` satisfying `L 1 = 0` and the
  positive-maximum principle [MosselOleszkiewiczSen2013, Section 1.2, p. 3].
* `FiniteMarkovSemigroup.dirichlet`, `FiniteMarkovSemigroup.variance`,
  `FiniteMarkovSemigroup.entropy`, `FiniteMarkovSemigroup.semigroup`: the Dirichlet form
  `E(f, g) = E[f · L g]`, variance, entropy, and semigroup action `T_t = exp(-t L)`.
* `FiniteMarkovSemigroup.SatisfiesPLogSob`: the `p`-log-Sobolev inequality for all `p ∈ ℝ`
  (including `p = 1` modified LSI and `p = 0`) [MosselOleszkiewiczSen2013, Definition 1.3, p. 4].

## Main results

* `FiniteMarkovSemigroup.dirichlet_eq_neg_half_sum` (equation (2.1), p. 8) and
  `FiniteMarkovSemigroup.dirichlet_self_nonneg`: edge-difference formula and positive
  semidefiniteness of the Dirichlet form.
* `FiniteMarkovSemigroup.dirichlet_le_of_mul_sub_le` (Lemma 2.3, p. 8),
  `FiniteMarkovSemigroup.dirichlet_le_of_hasDerivAt_le` (Lemma 2.4, pp. 8-9),
  `FiniteMarkovSemigroup.dirichlet_rpow_comparison` (Theorem 2.1, p. 8),
  `FiniteMarkovSemigroup.dirichlet_rpow_le_log` / `dirichlet_log_le_rpow` (Remark 2.2, p. 8), and
  `FiniteMarkovSemigroup.dirichlet_log_le_neg_dirichlet_inv` (Corollary 2.5, p. 9):
  generalized Stroock-Varopoulos Dirichlet-form comparison inequalities.
* `FiniteMarkovSemigroup.satisfiesPLogSob_zero_iff_poincare` (Lemma 3.1, pp. 9-10),
  `FiniteMarkovSemigroup.SatisfiesPLogSob.conjExponent` (Lemma 3.2, p. 10),
  `FiniteMarkovSemigroup.SatisfiesPLogSob.mono` (Theorem 1.7, pp. 4, 10), and
  `FiniteMarkovSemigroup.SatisfiesPLogSob.of_le_two` (Proposition 3.3, pp. 10-11): equivalence of
  `0`-logSob with Poincaré, Hölder duality, monotonicity of `p`-logSob on `[0, 2]`, and comparison
  on `(1, 2]`.

## References

* [E. Mossel, K. Oleszkiewicz, A. Sen, *On Reverse Hypercontractivity*][MosselOleszkiewiczSen2013]
-/

public section

namespace Cslib.Probability.ReverseHypercontractivity

open Finset Filter NormedSpace
open scoped BigOperators Topology

/-! ### Finite reversible Markov semigroups -/

/-- Real-algebra exponential addition law for commuting continuous linear operators. -/
private theorem exp_add_of_commute_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A B : E →L[ℝ] E} (hAB : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hAB
    ((expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)

/-- A finite reversible continuous-time Markov semigroup `(T_t)_{t ≥ 0} = (exp(-t L))_{t ≥ 0}` on
a finite state space `α` with strictly positive stationary distribution `dist`
[MosselOleszkiewiczSen2013, Section 1.2, p. 3]. Positive semidefiniteness `E[f · L f] ≥ 0` is
derived from `gen_one`, `gen_selfAdjoint`, and `gen_pos_max` (`dirichlet_self_nonneg`). -/
@[ext]
structure FiniteMarkovSemigroup (α : Type*) [Fintype α] where
  /-- Strictly positive stationary probability distribution `μ`. -/
  dist : FinDist ℝ α
  /-- Every state has strictly positive mass (`μ{x} > 0`). -/
  pmf_pos : ∀ x, 0 < dist.pmf x
  /-- Linear generator `L : (α → ℝ) →ₗ[ℝ] (α → ℝ)`. -/
  gen : (α → ℝ) →ₗ[ℝ] (α → ℝ)
  /-- Constants lie in the kernel of `L` (`L 1 = 0`). -/
  gen_one : gen (fun _ => 1) = 0
  /-- `L` is self-adjoint in `L²(α, μ)`: `E[f · L g] = E[g · L f]`. -/
  gen_selfAdjoint : ∀ f g, dist.expect (fun x => f x * gen g x) =
    dist.expect (fun x => g x * gen f x)
  /-- Positive-maximum principle: if `f` attains a global maximum at `x`, then `(L f) x ≥ 0`. -/
  gen_pos_max : ∀ f x, (∀ y, f y ≤ f x) → 0 ≤ gen f x

namespace FiniteMarkovSemigroup

section Basics

variable {α : Type*} [Fintype α]
variable (S : FiniteMarkovSemigroup α)

/-- The **Dirichlet form** `E(f, g) = E[f · L g]` associated with `S`
[MosselOleszkiewiczSen2013, Section 1.2, p. 3]. -/
def dirichlet (f g : α → ℝ) : ℝ :=
  S.dist.expect fun x => f x * S.gen g x

/-- The **variance** `Var(f) = E[f²] - (E[f])²` under `S.dist`
[MosselOleszkiewiczSen2013, Section 1.2, p. 3]. -/
def variance (f : α → ℝ) : ℝ :=
  S.dist.expect (fun x => f x ^ 2) - S.dist.expect f ^ 2

/-- The **entropy** `Ent(f) = E[f log f] - E[f] log(E[f])` under `S.dist`
[MosselOleszkiewiczSen2013, Section 1.2, p. 3]. -/
noncomputable def entropy (f : α → ℝ) : ℝ :=
  S.dist.expect (fun x => f x * Real.log (f x)) - S.dist.expect f * Real.log (S.dist.expect f)

/-- The **Markov semigroup** `T_t f = exp(-t L) f` generated by `S.gen`
[MosselOleszkiewiczSen2013, Section 1.2, p. 3]. -/
noncomputable def semigroup (t : ℝ) (f : α → ℝ) : α → ℝ :=
  NormedSpace.exp (t • (-S.gen.toContinuousLinearMap)) f

/-- Defining equation for `dirichlet`. -/
@[scoped grind =]
theorem dirichlet_def (f g : α → ℝ) : S.dirichlet f g = S.dist.expect fun x => f x * S.gen g x := by
  rfl

/-- Expectation of a strictly positive function under `S.dist` is strictly positive. -/
theorem expect_pos {f : α → ℝ} (hf : ∀ x, 0 < f x) : 0 < S.dist.expect f :=
  let ⟨x₀⟩ := S.dist.nonempty
  Finset.sum_pos' (fun x _ => mul_nonneg (S.dist.nonneg x) (hf x).le)
    ⟨x₀, Finset.mem_univ x₀, mul_pos (S.pmf_pos x₀) (hf x₀)⟩

/-- Defining equation for `variance`. -/
@[scoped grind =]
theorem variance_def (f : α → ℝ) :
    S.variance f = S.dist.expect (fun x => f x ^ 2) - S.dist.expect f ^ 2 := by rfl

/-- Defining equation for `entropy`. -/
@[scoped grind =]
theorem entropy_def (f : α → ℝ) :
    S.entropy f = S.dist.expect (fun x => f x * Real.log (f x)) -
      S.dist.expect f * Real.log (S.dist.expect f) := by rfl

/-- Defining equation for `semigroup`. -/
@[scoped grind =]
theorem semigroup_def (t : ℝ) (f : α → ℝ) :
    S.semigroup t f = NormedSpace.exp (t • (-S.gen.toContinuousLinearMap)) f := by rfl

/-- `S.gen` annihilates constant functions. -/
@[simp]
theorem gen_const (c : ℝ) : S.gen (fun _ => c) = 0 := by
  rw [show (fun _ : α => c) = c • fun _ : α => (1 : ℝ) from funext fun _ => by simp, map_smul,
    S.gen_one, smul_zero]

/-- Symmetry of the Dirichlet form: `E(f, g) = E(g, f)`. -/
theorem dirichlet_comm (f g : α → ℝ) : S.dirichlet f g = S.dirichlet g f := S.gen_selfAdjoint f g

/-- `E(f, const c) = 0`. -/
@[simp]
theorem dirichlet_const_right (f : α → ℝ) (c : ℝ) : S.dirichlet f (fun _ => c) = 0 := by
  simp [dirichlet, S.gen_const, FinDist.expect]

/-- `E(const c, g) = 0`. -/
@[simp]
theorem dirichlet_const_left (c : ℝ) (g : α → ℝ) : S.dirichlet (fun _ => c) g = 0 := by
  rw [S.dirichlet_comm, S.dirichlet_const_right]

/-- Expectation of `L g` is `0`. -/
@[simp, scoped grind =]
theorem expect_gen (g : α → ℝ) : S.dist.expect (S.gen g) = 0 := by
  simpa only [dirichlet, one_mul] using S.dirichlet_const_left 1 g

/-- Left additivity of the Dirichlet form. -/
theorem dirichlet_add_left (f₁ f₂ g : α → ℝ) :
    S.dirichlet (fun x => f₁ x + f₂ x) g = S.dirichlet f₁ g + S.dirichlet f₂ g := by
  simp only [dirichlet, add_mul, S.dist.expect_add]

/-- Right additivity of the Dirichlet form. -/
theorem dirichlet_add_right (f g₁ g₂ : α → ℝ) :
    S.dirichlet f (fun x => g₁ x + g₂ x) = S.dirichlet f g₁ + S.dirichlet f g₂ := by
  rw [S.dirichlet_comm, S.dirichlet_add_left, S.dirichlet_comm, S.dirichlet_comm g₂]

/-- Left homogeneity of the Dirichlet form. -/
theorem dirichlet_smul_left (c : ℝ) (f g : α → ℝ) :
    S.dirichlet (fun x => c * f x) g = c * S.dirichlet f g := by
  simp only [dirichlet, mul_assoc, S.dist.expect_const_mul]

/-- Right homogeneity of the Dirichlet form. -/
theorem dirichlet_smul_right (c : ℝ) (f g : α → ℝ) :
    S.dirichlet f (fun x => c * g x) = c * S.dirichlet f g := by
  rw [S.dirichlet_comm, S.dirichlet_smul_left, S.dirichlet_comm]

/-- Left negation of the Dirichlet form. -/
theorem dirichlet_neg_left (f g : α → ℝ) : S.dirichlet (fun x => -f x) g = -S.dirichlet f g := by
  simpa only [neg_one_mul] using S.dirichlet_smul_left (-1) f g

/-- Right negation of the Dirichlet form. -/
theorem dirichlet_neg_right (f g : α → ℝ) : S.dirichlet f (fun x => -g x) = -S.dirichlet f g := by
  rw [S.dirichlet_comm, S.dirichlet_neg_left, S.dirichlet_comm]

/-- Off-diagonal generator entries are nonpositive: `L(1_y)(x) ≤ 0` for `x ≠ y`. -/
theorem gen_single_nonpos [DecidableEq α] {x y : α} (hxy : x ≠ y) :
    S.gen (Pi.single y 1) x ≤ 0 := by
  have hmax : ∀ z : α, (-Pi.single (M := fun _ => ℝ) y (1 : ℝ)) z ≤
      (-Pi.single (M := fun _ => ℝ) y (1 : ℝ)) x := fun z => by
    simp only [Pi.neg_apply, Pi.single_apply, hxy, ↓reduceIte, neg_zero]
    split_ifs <;> norm_num
  have h0 := S.gen_pos_max (-Pi.single y 1) x hmax
  rw [map_neg, Pi.neg_apply] at h0
  linarith

/-- Decomposition of any function on a finite type into indicator basis vectors. -/
private theorem fun_eq_sum_single [DecidableEq α] (f : α → ℝ) :
    f = ∑ x : α, f x • Pi.single (M := fun _ => ℝ) x (1 : ℝ) := by
  simp [← Pi.single_smul, Finset.univ_sum_single]

/-- Bilinear expansion of the Dirichlet form in the indicator basis. -/
theorem dirichlet_eq_sum_single [DecidableEq α] (f g : α → ℝ) :
    S.dirichlet f g =
      ∑ x : α, ∑ y : α, S.dirichlet (Pi.single x 1) (Pi.single y 1) * (f x * g y) := by
  conv_lhs => rw [fun_eq_sum_single f, fun_eq_sum_single g]
  simp only [dirichlet, FinDist.expect, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
    map_smul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

/-- **Dirichlet form edge-difference identity** [MosselOleszkiewiczSen2013, equation (2.1), p. 8]:
`E(f, g) = -(1/2) ∑_{x, y} E[1_x · L 1_y] (f x - f y) (g x - g y)`. -/
theorem dirichlet_eq_neg_half_sum [DecidableEq α] (f g : α → ℝ) :
    S.dirichlet f g =
      -(1 / 2 : ℝ) * ∑ x : α, ∑ y : α,
        S.dirichlet (Pi.single x 1) (Pi.single y 1) * ((f x - f y) * (g x - g y)) := by
  have hrow (x : α) : ∑ y : α, S.dirichlet (Pi.single x 1) (Pi.single y 1) = 0 := by
    have hsum : (∑ y : α, Pi.single (M := fun _ => ℝ) y (1 : ℝ)) = fun _ => 1 := by
      funext z
      simp [Finset.sum_apply, Pi.single_apply]
    simp only [dirichlet, FinDist.expect]
    rw [Finset.sum_comm]
    have hlin (z : α) :
        ∑ y : α, S.dist.pmf z *
            (Pi.single (M := fun _ => ℝ) x (1 : ℝ) z * S.gen (Pi.single y 1) z) =
          S.dist.pmf z * (Pi.single (M := fun _ => ℝ) x (1 : ℝ) z *
            S.gen (∑ y : α, Pi.single (M := fun _ => ℝ) y (1 : ℝ)) z) := by
      rw [map_sum, Finset.sum_apply, Finset.mul_sum, Finset.mul_sum]
    simp_rw [hlin, hsum, S.gen_one, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hcol (y : α) : ∑ x : α, S.dirichlet (Pi.single x 1) (Pi.single y 1) = 0 := by
    simp_rw [S.dirichlet_comm _ (Pi.single y 1)]
    exact hrow y
  have hexpand :
      (∑ x : α, ∑ y : α,
          S.dirichlet (Pi.single x 1) (Pi.single y 1) * ((f x - f y) * (g x - g y))) =
      (∑ x : α, (f x * g x) * ∑ y : α, S.dirichlet (Pi.single x 1) (Pi.single y 1)) -
      (∑ x : α, ∑ y : α, S.dirichlet (Pi.single x 1) (Pi.single y 1) * (f x * g y)) -
      (∑ x : α, ∑ y : α, S.dirichlet (Pi.single x 1) (Pi.single y 1) * (g x * f y)) +
      (∑ y : α, (f y * g y) * ∑ x : α, S.dirichlet (Pi.single x 1) (Pi.single y 1)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun y x => f y * g y * S.dirichlet (Pi.single x 1) (Pi.single y 1))]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hexpand]
  simp only [hrow, hcol, mul_zero, Finset.sum_const_zero, zero_sub, add_zero,
    ← S.dirichlet_eq_sum_single, S.dirichlet_comm g f]
  ring

/-- Every off-diagonal Dirichlet weight `-E[1_x · L 1_y]` is nonnegative. -/
theorem dirichlet_single_nonpos [DecidableEq α] {x y : α} (hxy : x ≠ y) :
    S.dirichlet (Pi.single x 1) (Pi.single y 1) ≤ 0 := by
  have hval : S.dirichlet (Pi.single x 1) (Pi.single y 1) =
      S.dist.pmf x * S.gen (Pi.single y 1) x := by
    simp only [dirichlet, FinDist.expect]
    rw [Finset.sum_eq_single x (fun _ _ hz => by simp [hz]) (fun h => absurd (Finset.mem_univ x) h)]
    simp
  rw [hval]
  exact mul_nonpos_of_nonneg_of_nonpos (S.dist.nonneg x) (S.gen_single_nonpos hxy)

/-- The Dirichlet form is positive semidefinite: `0 ≤ E(f, f)`. -/
theorem dirichlet_self_nonneg (f : α → ℝ) : 0 ≤ S.dirichlet f f := by
  classical
  rw [S.dirichlet_eq_neg_half_sum]
  have hsum : ∑ x : α, ∑ y : α,
      S.dirichlet (Pi.single x 1) (Pi.single y 1) * ((f x - f y) * (f x - f y)) ≤ 0 := by
    refine Finset.sum_nonpos fun x _ => Finset.sum_nonpos fun y _ => ?_
    by_cases hxy : x = y
    · simp [hxy]
    · exact mul_nonpos_of_nonpos_of_nonneg (S.dirichlet_single_nonpos hxy) (mul_self_nonneg _)
  linarith

scoped grind_pattern dirichlet_self_nonneg => S.dirichlet f f

/-- Variance equals `E[(f - E[f])²]`. -/
theorem variance_eq_expect_sub_sq (f : α → ℝ) :
    S.variance f = S.dist.expect fun x => (f x - S.dist.expect f) ^ 2 := by
  set m := S.dist.expect f
  have h : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - 2 * m * f x + m ^ 2 :=
    funext fun x => by ring
  rw [h, S.dist.expect_add, S.dist.expect_sub, S.dist.expect_const_mul, S.dist.expect_const,
    variance]
  ring

/-- Variance is nonnegative. -/
theorem variance_nonneg (f : α → ℝ) : 0 ≤ S.variance f := by
  rw [S.variance_eq_expect_sub_sq]
  exact S.dist.expect_nonneg fun _ => sq_nonneg _

scoped grind_pattern variance_nonneg => S.variance f

/-- Variance of a constant is `0`. -/
@[simp]
theorem variance_const (c : ℝ) : S.variance (fun _ => c) = 0 := by
  simp [variance, S.dist.expect_const]

/-- Variance scales quadratically: `Var(c * f) = c² * Var(f)`. -/
theorem variance_const_mul (c : ℝ) (f : α → ℝ) :
    S.variance (fun x => c * f x) = c ^ 2 * S.variance f := by
  simp only [variance, mul_pow, S.dist.expect_const_mul]
  ring

/-- Variance is invariant under additive constants: `Var(f + c) = Var(f)`. -/
theorem variance_add_const (f : α → ℝ) (c : ℝ) :
    S.variance (fun x => f x + c) = S.variance f := by
  rw [S.variance_eq_expect_sub_sq, S.variance_eq_expect_sub_sq, S.dist.expect_add,
    S.dist.expect_const]
  exact S.dist.expect_congr fun x => by ring

/-- Entropy of a constant is `0`. -/
@[simp]
theorem entropy_const (c : ℝ) : S.entropy (fun _ => c) = 0 := by
  simp [entropy, S.dist.expect_const]

/-- Entropy is positively homogeneous of degree `1`: `Ent(c * f) = c * Ent(f)` for `c > 0`,
`f > 0`. -/
theorem entropy_const_mul {c : ℝ} (hc : 0 < c) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    S.entropy (fun x => c * f x) = c * S.entropy f := by
  have hEf : 0 < S.dist.expect f := S.expect_pos hf
  have h1 : (fun x => (c * f x) * Real.log (c * f x)) =
      fun x => (c * Real.log c) * f x + c * (f x * Real.log (f x)) := funext fun x => by
    rw [Real.log_mul hc.ne' (hf x).ne']
    ring
  rw [entropy, h1, S.dist.expect_add, S.dist.expect_const_mul, S.dist.expect_const_mul,
    S.dist.expect_const_mul, Real.log_mul hc.ne' hEf.ne', entropy]
  ring

/-- Entropy of a strictly positive function is nonnegative. -/
theorem entropy_nonneg {f : α → ℝ} (hf : ∀ x, 0 < f x) : 0 ≤ S.entropy f := by
  set m := S.dist.expect f
  have hm : 0 < m := S.expect_pos hf
  have hpt : ∀ x, f x - m ≤ f x * Real.log (f x) - f x * Real.log m := fun x => by
    have h := Real.log_le_sub_one_of_pos (div_pos hm (hf x))
    rw [Real.log_div hm.ne' (hf x).ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h (hf x).le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ (hf x).ne', mul_one] at hmul
    linarith
  have hle := S.dist.expect_mono hpt
  rw [S.dist.expect_sub, S.dist.expect_const, sub_self, S.dist.expect_sub,
    S.dist.expect_mul_const] at hle
  rwa [entropy]

scoped grind_pattern entropy_nonneg => S.entropy f

/-! ### Semigroup properties -/

/-- At `t = 0`, the semigroup is the identity: `T_0 f = f`. -/
@[simp, scoped grind =]
theorem semigroup_zero (f : α → ℝ) : S.semigroup 0 f = f := by
  simp [semigroup]

/-- Semigroup composition law: `T_{s + t} f = T_s (T_t f)`. -/
theorem semigroup_add (s t : ℝ) (f : α → ℝ) :
    S.semigroup (s + t) f = S.semigroup s (S.semigroup t f) := by
  set A := -S.gen.toContinuousLinearMap
  have hcomm : Commute (s • A) (t • A) := (Commute.refl A).smul_left s |>.smul_right t
  rw [semigroup, semigroup, semigroup, add_smul, exp_add_of_commute_clm hcomm]
  rfl

/-- Additivity of `T_t` in the function argument. -/
theorem semigroup_add_fun (t : ℝ) (f g : α → ℝ) :
    S.semigroup t (fun x => f x + g x) = fun x => S.semigroup t f x + S.semigroup t g x :=
  map_add (NormedSpace.exp (t • (-S.gen.toContinuousLinearMap))) f g

/-- Homogeneity of `T_t` in the function argument. -/
theorem semigroup_smul (t c : ℝ) (f : α → ℝ) :
    S.semigroup t (fun x => c * f x) = fun x => c * S.semigroup t f x :=
  map_smul (NormedSpace.exp (t • (-S.gen.toContinuousLinearMap))) c f

/-- Derivative of `t ↦ T_t f`: `d/dt (T_t f) = -L (T_t f)`. -/
theorem hasDerivAt_semigroup (t : ℝ) (f : α → ℝ) :
    HasDerivAt (fun u => S.semigroup u f) (-(S.gen (S.semigroup t f))) t := by
  set A := -S.gen.toContinuousLinearMap
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).clm_apply (hasDerivAt_const t f)
  simpa [semigroup, A] using h

/-- Coordinatewise derivative `d/dt (T_t f x) = -(L (T_t f)) x`. -/
theorem hasDerivAt_semigroup_apply (t : ℝ) (f : α → ℝ) (x : α) :
    HasDerivAt (fun u => S.semigroup u f x) (-(S.gen (S.semigroup t f) x)) t := by
  have h := (ContinuousLinearMap.proj (R := ℝ) x).hasFDerivAt.comp_hasDerivAt t
    (S.hasDerivAt_semigroup t f)
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, Pi.neg_apply] using h

/-- `T_t` fixes constant functions: `T_t (const c) = const c`. -/
@[simp]
theorem semigroup_const (t c : ℝ) : S.semigroup t (fun _ => c) = fun _ => c := by
  set A := -S.gen.toContinuousLinearMap
  have hderiv : ∀ u : ℝ, HasDerivAt (fun s => S.semigroup s (fun _ => c)) 0 u := fun u => by
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A u).clm_apply (hasDerivAt_const u (fun _ => c))
    have hzero : (NormedSpace.exp (u • A) * A) (fun _ => c) = 0 := by
      change NormedSpace.exp (u • A) (A (fun _ => c)) = 0
      simp [A, S.gen_const]
    simpa only [semigroup, hzero, map_zero, add_zero] using h
  have hconst := is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
    (fun u => (hderiv u).deriv) t 0
  simpa only [semigroup_zero] using hconst

/-- `T_t` is self-adjoint in `L²(α, μ)`: `E[f · T_t g] = E[g · T_t f]`. -/
theorem semigroup_selfAdjoint (t : ℝ) (f g : α → ℝ) :
    S.dist.expect (fun x => f x * S.semigroup t g x) =
      S.dist.expect (fun x => g x * S.semigroup t f x) := by
  set φ : ℝ → ℝ := fun u => S.dist.expect fun x => S.semigroup u f x * S.semigroup (t - u) g x
  have hderiv : ∀ u : ℝ, HasDerivAt φ 0 u := fun u => by
    have hterm (x : α) (_ : x ∈ Finset.univ) :
        HasDerivAt (fun s => S.dist.pmf x * (S.semigroup s f x * S.semigroup (t - s) g x))
          (S.dist.pmf x * (-(S.gen (S.semigroup u f) x) * S.semigroup (t - u) g x +
            S.semigroup u f x * S.gen (S.semigroup (t - u) g) x)) u := by
      have h1 := S.hasDerivAt_semigroup_apply u f x
      have h2 : HasDerivAt (fun s => S.semigroup (t - s) g x)
          (S.gen (S.semigroup (t - u) g) x) u := by
        have hsub : HasDerivAt (fun s : ℝ => t - s) (-1) u := by
          simpa using (hasDerivAt_const u t).fun_sub (hasDerivAt_id' u)
        have hcomp := (S.hasDerivAt_semigroup_apply (t - u) g x).comp u hsub
        simpa only [Function.comp_def, mul_neg_one, neg_neg] using hcomp
      exact (h1.fun_mul h2).const_mul (S.dist.pmf x)
    have hsum := HasDerivAt.fun_sum hterm
    have hzero : (∑ x : α, S.dist.pmf x *
        (-(S.gen (S.semigroup u f) x) * S.semigroup (t - u) g x +
          S.semigroup u f x * S.gen (S.semigroup (t - u) g) x)) = 0 := by
      have hsub : S.dirichlet (S.semigroup u f) (S.semigroup (t - u) g) -
          S.dirichlet (S.semigroup (t - u) g) (S.semigroup u f) = 0 := by
        rw [S.dirichlet_comm, sub_self]
      rw [← hsub, dirichlet, dirichlet, FinDist.expect, FinDist.expect, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rwa [hzero] at hsum
  have hconst := is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
    (fun u => (hderiv u).deriv) 0 t
  simpa only [φ, semigroup_zero, sub_zero, sub_self, mul_comm (g _)] using hconst

/-- `T_t` preserves expectation: `E[T_t f] = E[f]`. -/
@[simp, scoped grind =]
theorem expect_semigroup (t : ℝ) (f : α → ℝ) :
    S.dist.expect (S.semigroup t f) = S.dist.expect f := by
  have h := S.semigroup_selfAdjoint t (fun _ => 1) f
  simpa only [one_mul, S.semigroup_const, mul_one] using h

/-- For `M = 1 + ∑ x, |L(1_x)(x)|`, the shifted operator `P = M • 1 - L` and all its powers
preserve nonnegativity. -/
private theorem shifted_gen_pow_nonneg [DecidableEq α] (k : ℕ) {f : α → ℝ} (hf : ∀ y, 0 ≤ f y)
    (x : α) :
    0 ≤ (((1 + ∑ z : α, |S.gen (Pi.single z 1) z|) • (1 : (α → ℝ) →L[ℝ] (α → ℝ)) -
      S.gen.toContinuousLinearMap) ^ k) f x := by
  set M : ℝ := 1 + ∑ z : α, |S.gen (Pi.single z 1) z|
  set P : (α → ℝ) →L[ℝ] (α → ℝ) := M • 1 - S.gen.toContinuousLinearMap
  have hP : ∀ {g : α → ℝ}, (∀ y, 0 ≤ g y) → ∀ z, 0 ≤ P g z := fun {g} hg z => by
    have hLz : S.gen g z = ∑ y : α, g y * S.gen (Pi.single y 1) z := by
      conv_lhs => rw [fun_eq_sum_single g]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hPval : P g z = (M - S.gen (Pi.single z 1) z) * g z +
        ∑ y ∈ Finset.univ.erase z, g y * (-S.gen (Pi.single y 1) z) := by
      change M * g z - S.gen g z = _
      rw [hLz, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
      simp only [mul_neg, Finset.sum_neg_distrib]
      ring
    rw [hPval]
    have hdiag : S.gen (Pi.single z 1) z ≤ M := by
      linarith [le_abs_self (S.gen (Pi.single z 1) z),
        Finset.single_le_sum (f := fun y => |S.gen (Pi.single y 1) y|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ z)]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hdiag) (hg z))
      (Finset.sum_nonneg fun y hy =>
        mul_nonneg (hg y) (neg_nonneg.mpr (S.gen_single_nonpos (Finset.ne_of_mem_erase hy).symm)))
  induction k generalizing f with
  | zero => exact hf x
  | succ k ih =>
    rw [pow_succ]
    exact ih (hP hf)

/-- Pointwise exponential lower bound on `T_t f` for `t ≥ 0` and `f ≥ 0`: there exists `M > 0`
such that `exp(-t M) * f x ≤ T_t f x` for all `x`. -/
private theorem exists_exp_mul_le_semigroup :
    ∃ M : ℝ, 0 < M ∧ ∀ {t : ℝ}, 0 ≤ t → ∀ {f : α → ℝ}, (∀ y, 0 ≤ f y) →
      ∀ x, Real.exp (-(t * M)) * f x ≤ S.semigroup t f x := by
  classical
  set M : ℝ := 1 + ∑ x : α, |S.gen (Pi.single x 1) x|
  have hMpos : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  set L := S.gen.toContinuousLinearMap
  set P : (α → ℝ) →L[ℝ] (α → ℝ) := M • 1 - L
  refine ⟨M, hMpos, fun {t} ht {f} hf x => ?_⟩
  have hsplit : t • (-L) = algebraMap ℝ ((α → ℝ) →L[ℝ] (α → ℝ)) (-(t * M)) + t • P := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext g z
    simp [P]
    ring
  have hcomm : Commute (algebraMap ℝ ((α → ℝ) →L[ℝ] (α → ℝ)) (-(t * M))) (t • P) :=
    Algebra.commute_algebraMap_left _ _
  have hexp : S.semigroup t f x = Real.exp (-(t * M)) * (NormedSpace.exp (t • P) f x) := by
    rw [semigroup, hsplit, exp_add_of_commute_clm hcomm, ← NormedSpace.algebraMap_exp_comm,
      ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one]
    rfl
  rw [hexp]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hsum := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • P)).map
    (ContinuousLinearMap.apply ℝ (α → ℝ) f) (ContinuousLinearMap.continuous _)).map
    (ContinuousLinearMap.proj (R := ℝ) x) (ContinuousLinearMap.continuous _)
  have hsingle : HasSum (fun k : ℕ => if k = 0 then f x else 0) (f x) := hasSum_ite_eq 0 (f x)
  refine hasSum_le (fun k => ?_) hsingle hsum
  split_ifs with hk
  · subst hk
    simp
  · change 0 ≤ ((k.factorial : ℝ)⁻¹ • (t • P) ^ k) f x
    rw [smul_pow]
    change 0 ≤ (k.factorial : ℝ)⁻¹ * (t ^ k * (P ^ k) f x)
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg ht k) (S.shifted_gen_pow_nonneg k hf x))

/-- `T_t` preserves nonnegativity for `t ≥ 0` [MosselOleszkiewiczSen2013, Section 1.2, p. 3]. -/
theorem semigroup_nonneg {t : ℝ} (ht : 0 ≤ t) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (x : α) :
    0 ≤ S.semigroup t f x := by
  obtain ⟨M, _, hM⟩ := S.exists_exp_mul_le_semigroup
  exact (mul_nonneg (Real.exp_pos _).le (hf x)).trans (hM ht hf x)

/-- `T_t` preserves strict positivity for `t ≥ 0`
[MosselOleszkiewiczSen2013, Section 1.2, p. 3]. -/
theorem semigroup_pos {t : ℝ} (ht : 0 ≤ t) {f : α → ℝ} (hf : ∀ x, 0 < f x) (x : α) :
    0 < S.semigroup t f x := by
  obtain ⟨M, _, hM⟩ := S.exists_exp_mul_le_semigroup
  exact (mul_pos (Real.exp_pos _) (hf x)).trans_le (hM ht (fun y => (hf y).le) x)

/-- Kernel expansion of `T_t` in the indicator basis: `T_t f x = ∑ y, T_t (1_y) x * f y`. -/
theorem semigroup_eq_sum_single [DecidableEq α] (t : ℝ) (f : α → ℝ) (x : α) :
    S.semigroup t f x = ∑ y : α, S.semigroup t (Pi.single y 1) x * f y := by
  conv_lhs => rw [fun_eq_sum_single f]
  change NormedSpace.exp (t • (-S.gen.toContinuousLinearMap))
    (∑ y : α, f y • Pi.single y (1 : ℝ)) x = _
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- `T_t` is order-preserving for `t ≥ 0`. -/
theorem semigroup_mono {t : ℝ} (ht : 0 ≤ t) {f g : α → ℝ} (hfg : ∀ x, f x ≤ g x) (x : α) :
    S.semigroup t f x ≤ S.semigroup t g x := by
  have h := S.semigroup_nonneg ht (f := fun y => g y - f y) (fun y => sub_nonneg.mpr (hfg y)) x
  have hsub : S.semigroup t (fun y => g y - f y) x = S.semigroup t g x - S.semigroup t f x := by
    change NormedSpace.exp (t • (-S.gen.toContinuousLinearMap)) (g - f) x = _
    rw [map_sub]
    rfl
  linarith

/-! ### Section 2: Comparison of Dirichlet forms (MOS13 pp. 8-9) -/

/-- **Dirichlet-form comparison by pointwise product differences**
[MosselOleszkiewiczSen2013, Lemma 2.3, p. 8]: if `(φ₁ a - φ₁ b)(φ₂ a - φ₂ b) ≤
(ψ₁ a - ψ₁ b)(ψ₂ a - ψ₂ b)` for all `a, b ∈ I`, then `E(φ₁ ∘ f, φ₂ ∘ f) ≤ E(ψ₁ ∘ f, ψ₂ ∘ f)` for
every `f` valued in `I`. -/
theorem dirichlet_le_of_mul_sub_le {I : Set ℝ} {φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ}
    (h : ∀ a ∈ I, ∀ b ∈ I, (φ₁ a - φ₁ b) * (φ₂ a - φ₂ b) ≤ (ψ₁ a - ψ₁ b) * (ψ₂ a - ψ₂ b))
    {f : α → ℝ} (hf : ∀ x, f x ∈ I) :
    S.dirichlet (φ₁ ∘ f) (φ₂ ∘ f) ≤ S.dirichlet (ψ₁ ∘ f) (ψ₂ ∘ f) := by
  classical
  rw [S.dirichlet_eq_neg_half_sum, S.dirichlet_eq_neg_half_sum]
  simp only [Function.comp_apply]
  suffices hsum : ∑ x : α, ∑ y : α,
      S.dirichlet (Pi.single x 1) (Pi.single y 1) *
        ((ψ₁ (f x) - ψ₁ (f y)) * (ψ₂ (f x) - ψ₂ (f y))) ≤
      ∑ x : α, ∑ y : α,
        S.dirichlet (Pi.single x 1) (Pi.single y 1) *
          ((φ₁ (f x) - φ₁ (f y)) * (φ₂ (f x) - φ₂ (f y))) by
    linarith
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases hxy : x = y
  · simp [hxy]
  · exact mul_le_mul_of_nonpos_left (h (f x) (hf x) (f y) (hf y)) (S.dirichlet_single_nonpos hxy)

/-- **Dirichlet-form comparison by derivatives** [MosselOleszkiewiczSen2013, Lemma 2.4, pp. 8-9]:
for convex `I ⊆ ℝ`, if `φ₁' a * φ₂' b + φ₁' b * φ₂' a ≤ ψ₁' a * ψ₂' b + ψ₁' b * ψ₂' a` on `I`,
then `E(φ₁ ∘ f, φ₂ ∘ f) ≤ E(ψ₁ ∘ f, ψ₂ ∘ f)` for every `f` valued in `I`. -/
theorem dirichlet_le_of_hasDerivAt_le {I : Set ℝ} (hI : Convex ℝ I)
    {φ₁ φ₂ ψ₁ ψ₂ φ₁' φ₂' ψ₁' ψ₂' : ℝ → ℝ}
    (hφ₁ : ∀ x ∈ I, HasDerivAt φ₁ (φ₁' x) x) (hφ₂ : ∀ x ∈ I, HasDerivAt φ₂ (φ₂' x) x)
    (hψ₁ : ∀ x ∈ I, HasDerivAt ψ₁ (ψ₁' x) x) (hψ₂ : ∀ x ∈ I, HasDerivAt ψ₂ (ψ₂' x) x)
    (h : ∀ a ∈ I, ∀ b ∈ I, φ₁' a * φ₂' b + φ₁' b * φ₂' a ≤ ψ₁' a * ψ₂' b + ψ₁' b * ψ₂' a)
    {f : α → ℝ} (hf : ∀ x, f x ∈ I) :
    S.dirichlet (φ₁ ∘ f) (φ₂ ∘ f) ≤ S.dirichlet (ψ₁ ∘ f) (ψ₂ ∘ f) := by
  refine S.dirichlet_le_of_mul_sub_le (fun a ha b hb => ?_) hf
  set Φ : ℝ → ℝ → ℝ := fun u v => (ψ₁ u - ψ₁ v) * (ψ₂ u - ψ₂ v) - (φ₁ u - φ₁ v) * (φ₂ u - φ₂ v)
  set Φ' : ℝ → ℝ → ℝ := fun u v =>
    ψ₁' u * (ψ₂ u - ψ₂ v) + (ψ₁ u - ψ₁ v) * ψ₂' u -
      (φ₁' u * (φ₂ u - φ₂ v) + (φ₁ u - φ₁ v) * φ₂' u)
  have hΦ_deriv (v : ℝ) : ∀ u ∈ I, HasDerivAt (fun t => Φ t v) (Φ' u v) u := fun u hu =>
    (((hψ₁ u hu).sub_const (ψ₁ v)).mul ((hψ₂ u hu).sub_const (ψ₂ v))).sub
      (((hφ₁ u hu).sub_const (φ₁ v)).mul ((hφ₂ u hu).sub_const (φ₂ v)))
  have hΦ'_deriv (u : ℝ) (v : ℝ) (hv : v ∈ I) :
      HasDerivAt (fun t => Φ' u t)
        (-(ψ₁' u * ψ₂' v + ψ₁' v * ψ₂' u - (φ₁' u * φ₂' v + φ₁' v * φ₂' u))) v := by
    have h1 := ((hψ₂ v hv).const_sub (ψ₂ u)).const_mul (ψ₁' u)
    have h2 := ((hψ₁ v hv).const_sub (ψ₁ u)).mul_const (ψ₂' u)
    have h3 := ((hφ₂ v hv).const_sub (φ₂ u)).const_mul (φ₁' u)
    have h4 := ((hφ₁ v hv).const_sub (φ₁ u)).mul_const (φ₂' u)
    convert (h1.add h2).sub (h3.add h4) using 1
    ring
  have hΦ'_anti (u : ℝ) (hu : u ∈ I) : AntitoneOn (fun v => Φ' u v) I :=
    antitoneOn_of_hasDerivWithinAt_nonpos hI
      (fun v hv => (hΦ'_deriv u v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hΦ'_deriv u v (interior_subset hv)).hasDerivWithinAt)
      (fun v hv => by linarith [h u hu v (interior_subset hv)])
  have hΦ_nonneg : ∀ a ∈ I, ∀ b ∈ I, b ≤ a → 0 ≤ Φ a b := fun a ha b hb hba => by
    have hmono : MonotoneOn (fun u => Φ u b) (Set.Icc b a) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b a)
        (fun u hu =>
          (hΦ_deriv b u (hI.ordConnected.out hb ha hu)).continuousAt.continuousWithinAt)
        (fun u hu =>
          (hΦ_deriv b u (hI.ordConnected.out hb ha (interior_subset hu))).hasDerivWithinAt)
        (fun u hu => ?_)
      have huI : u ∈ I := hI.ordConnected.out hb ha (interior_subset hu)
      have h0 : Φ' u u = 0 := by simp [Φ']
      linarith [hΦ'_anti u huI hb huI (interior_subset hu).1]
    have h0 : Φ b b = 0 := by simp [Φ]
    simpa [h0] using hmono ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩ hba
  have hsymm : Φ a b = Φ b a := by
    dsimp only [Φ]
    ring
  rcases le_total b a with hba | hab
  · linarith [hΦ_nonneg a ha b hb hba]
  · linarith [hΦ_nonneg b hb a ha hab, hsymm]

/-- Elementary monotonicity of `w ↦ s^w + s^{-w}` on `[0, ∞)` for `s > 0`. -/
private theorem rpow_add_rpow_neg_mono {s u v : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (huv : u ≤ v) :
    s ^ u + s ^ (-u) ≤ s ^ v + s ^ (-v) := by
  let a := (v + u) / 2
  let b := (v - u) / 2
  have ha : 0 ≤ a := div_nonneg (by linarith) two_pos.le
  have hb : 0 ≤ b := div_nonneg (by linarith) two_pos.le
  have hmul (x y z : ℝ) (h : x + y = z) : s ^ x * s ^ y = s ^ z := by rw [← Real.rpow_add hs, h]
  have hnn : 0 ≤ (s ^ a - s ^ (-a)) * (s ^ b - s ^ (-b)) := by
    rcases le_total 1 s with hs1 | hs1
    · exact mul_nonneg
        (sub_nonneg.mpr ((Real.rpow_le_one_of_one_le_of_nonpos hs1 (neg_nonpos.mpr ha)).trans
          (Real.one_le_rpow hs1 ha)))
        (sub_nonneg.mpr ((Real.rpow_le_one_of_one_le_of_nonpos hs1 (neg_nonpos.mpr hb)).trans
          (Real.one_le_rpow hs1 hb)))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr ((Real.rpow_le_one hs.le hs1 ha).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1 (neg_nonpos.mpr ha))))
        (sub_nonpos.mpr ((Real.rpow_le_one hs.le hs1 hb).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1 (neg_nonpos.mpr hb))))
  nlinarith [hmul a b v (by ring), hmul (-a) (-b) (-v) (by ring),
    hmul a (-b) u (by ring), hmul (-a) b (-u) (by ring)]

/-- Symmetric derivative kernel identity for `p x^{1/p}` and `p' x^{1/p'}`:
`a^{1/p - 1} b^{-1/p} + b^{1/p - 1} a^{-1/p}` equals
`(a b)^{-1/2} ((a/b)^{1/p - 1/2} + (a/b)^{-(1/p - 1/2)})`. -/
private theorem rpow_deriv_symm_eq {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ (p⁻¹ - 1) * b ^ (-p⁻¹) + b ^ (p⁻¹ - 1) * a ^ (-p⁻¹) =
      (a * b) ^ (-(1 / 2 : ℝ)) * ((a / b) ^ (p⁻¹ - 1 / 2) + (a / b) ^ (-(p⁻¹ - 1 / 2))) := by
  simp only [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb,
    Real.rpow_def_of_pos (mul_pos ha hb), Real.rpow_def_of_pos (div_pos ha hb),
    Real.log_mul ha.ne' hb.ne', Real.log_div ha.ne' hb.ne', mul_add, ← Real.exp_add]
  congr 1 <;> congr 1 <;> ring

/-- Specialization of `rpow_deriv_symm_eq` at `p = 1`. -/
private theorem inv_symm_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a⁻¹ * 1 + b⁻¹ * 1 =
      (a * b) ^ (-(1 / 2 : ℝ)) * ((a / b) ^ (1 / 2 : ℝ) + (a / b) ^ (-(1 / 2 : ℝ))) := by
  have h1 := rpow_deriv_symm_eq (p := 1) ha hb
  norm_num [Real.rpow_neg_one] at h1
  linarith

/-- Scaled power-function derivatives `(r * t^{1/r})' = t^{1/r - 1}` and
`(r' * t^{1/r'})' = t^{-1/r}` on `(0, ∞)`. -/
private theorem hasDerivAt_rpow_scaled {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    (∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t => r * t ^ r⁻¹) (x ^ (r⁻¹ - 1)) x) ∧
    (∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t => Real.conjExponent r * t ^ (Real.conjExponent r)⁻¹) (x ^ (-r⁻¹)) x) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simpa only [← mul_assoc, mul_inv_cancel₀ hr0, one_mul] using
      (Real.hasDerivAt_rpow_const (p := r⁻¹) (Or.inl hx.ne')).const_mul r
  · have hexp : (Real.conjExponent r)⁻¹ - 1 = -r⁻¹ := by
      linarith [inv_add_inv_conjExponent hr0 hr1]
    simpa only [← mul_assoc, mul_inv_cancel₀ (conjExponent_ne_zero hr0 hr1), one_mul, hexp] using
      (Real.hasDerivAt_rpow_const (p := (Real.conjExponent r)⁻¹) (Or.inl hx.ne')).const_mul
        (Real.conjExponent r)

/-- **Generalized Stroock-Varopoulos inequality** [MosselOleszkiewiczSen2013, Theorem 2.1, p. 8]:
for `0 < q ≤ p ≤ 2` with `p, q ≠ 1` and strictly positive `g`,
`p p' E(g^{1/p}, g^{1/p'}) ≤ q q' E(g^{1/q}, g^{1/q'})`. -/
theorem dirichlet_rpow_comparison {p q : ℝ} (hq0 : 0 < q) (hqp : q ≤ p) (hp2 : p ≤ 2)
    (hp1 : p ≠ 1) (hq1 : q ≠ 1) {g : α → ℝ} (hg : ∀ x, 0 < g x) :
    p * Real.conjExponent p *
        S.dirichlet (fun x => g x ^ p⁻¹) (fun x => g x ^ (Real.conjExponent p)⁻¹) ≤
      q * Real.conjExponent q *
        S.dirichlet (fun x => g x ^ q⁻¹) (fun x => g x ^ (Real.conjExponent q)⁻¹) := by
  have hp0 : 0 < p := hq0.trans_le hqp
  have hmain := S.dirichlet_le_of_hasDerivAt_le (convex_Ioi (0 : ℝ))
    (hasDerivAt_rpow_scaled hp0.ne' hp1).1 (hasDerivAt_rpow_scaled hp0.ne' hp1).2
    (hasDerivAt_rpow_scaled hq0.ne' hq1).1 (hasDerivAt_rpow_scaled hq0.ne' hq1).2
    (fun a ha b hb => by
      rw [rpow_deriv_symm_eq ha hb, rpow_deriv_symm_eq ha hb]
      refine mul_le_mul_of_nonneg_left (rpow_add_rpow_neg_mono (div_pos ha hb) ?_ ?_)
        (Real.rpow_nonneg (mul_pos ha hb).le _)
      · linarith [show (1 / 2 : ℝ) ≤ p⁻¹ from (one_div (2 : ℝ)).symm ▸ inv_anti₀ hp0 hp2]
      · exact sub_le_sub_right (inv_anti₀ hq0 hqp) _) hg
  simpa only [Function.comp_def, S.dirichlet_smul_left, S.dirichlet_smul_right, mul_assoc] using
    hmain

/-- Endpoint `q = 1` of the generalized Stroock-Varopoulos inequality
[MosselOleszkiewiczSen2013, Remark 2.2, p. 8]: for `1 < p ≤ 2` and positive `g`,
`p p' E(g^{1/p}, g^{1/p'}) ≤ E(log g, g)`. -/
theorem dirichlet_rpow_le_log {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {g : α → ℝ}
    (hg : ∀ x, 0 < g x) :
    p * Real.conjExponent p *
        S.dirichlet (fun x => g x ^ p⁻¹) (fun x => g x ^ (Real.conjExponent p)⁻¹) ≤
      S.dirichlet (fun x => Real.log (g x)) g := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hmain := S.dirichlet_le_of_hasDerivAt_le (convex_Ioi (0 : ℝ))
    (hasDerivAt_rpow_scaled hp0.ne' hp1.ne').1 (hasDerivAt_rpow_scaled hp0.ne' hp1.ne').2
    (fun x hx => Real.hasDerivAt_log hx.ne') (fun x _ => hasDerivAt_id x)
    (fun a ha b hb => by
      rw [rpow_deriv_symm_eq ha hb, inv_symm_eq ha hb]
      refine mul_le_mul_of_nonneg_left (rpow_add_rpow_neg_mono (div_pos ha hb) ?_ ?_)
        (Real.rpow_nonneg (mul_pos ha hb).le _)
      · linarith [show (1 / 2 : ℝ) ≤ p⁻¹ from (one_div (2 : ℝ)).symm ▸ inv_anti₀ hp0 hp2]
      · have : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
        linarith) hg
  simpa only [Function.comp_def, id_eq, S.dirichlet_smul_left, S.dirichlet_smul_right, mul_assoc]
    using hmain

/-- Endpoint `p = 1` of the generalized Stroock-Varopoulos inequality
[MosselOleszkiewiczSen2013, Remark 2.2, p. 8]: for `0 < q < 1` and positive `g`,
`E(log g, g) ≤ q q' E(g^{1/q}, g^{1/q'})`. -/
theorem dirichlet_log_le_rpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {g : α → ℝ}
    (hg : ∀ x, 0 < g x) :
    S.dirichlet (fun x => Real.log (g x)) g ≤
      q * Real.conjExponent q *
        S.dirichlet (fun x => g x ^ q⁻¹) (fun x => g x ^ (Real.conjExponent q)⁻¹) := by
  have hmain := S.dirichlet_le_of_hasDerivAt_le (convex_Ioi (0 : ℝ))
    (fun x hx => Real.hasDerivAt_log hx.ne') (fun x _ => hasDerivAt_id x)
    (hasDerivAt_rpow_scaled hq0.ne' hq1.ne).1 (hasDerivAt_rpow_scaled hq0.ne' hq1.ne).2
    (fun a ha b hb => by
      rw [rpow_deriv_symm_eq ha hb, inv_symm_eq ha hb]
      refine mul_le_mul_of_nonneg_left (rpow_add_rpow_neg_mono (div_pos ha hb) (by norm_num) ?_)
        (Real.rpow_nonneg (mul_pos ha hb).le _)
      have : (1 : ℝ) ≤ q⁻¹ := (one_le_inv₀ hq0).mpr hq1.le
      linarith) hg
  simpa only [Function.comp_def, id_eq, S.dirichlet_smul_left, S.dirichlet_smul_right, mul_assoc]
    using hmain

/-- **Logarithmic Dirichlet-form bound** [MosselOleszkiewiczSen2013, Corollary 2.5, p. 9]:
for every positive `f`, `E(log f, log f) ≤ -E(f, f⁻¹)`. -/
theorem dirichlet_log_le_neg_dirichlet_inv {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    S.dirichlet (fun x => Real.log (f x)) (fun x => Real.log (f x)) ≤
      -S.dirichlet f (fun x => (f x)⁻¹) := by
  have hmain := S.dirichlet_le_of_hasDerivAt_le (convex_Ioi (0 : ℝ))
    (φ₁ := Real.log) (φ₂ := Real.log) (ψ₁ := id) (ψ₂ := fun t => -t⁻¹)
    (fun x hx => Real.hasDerivAt_log hx.ne') (fun x hx => Real.hasDerivAt_log hx.ne')
    (fun x _ => hasDerivAt_id x)
    (fun x hx => by simpa only [neg_neg] using (hasDerivAt_inv hx.ne').fun_neg)
    (fun a ha b hb => by
      have hsq : 0 ≤ (a⁻¹ - b⁻¹) ^ 2 := sq_nonneg _
      nlinarith [show 1 * (b ^ 2)⁻¹ + 1 * (a ^ 2)⁻¹ = (a⁻¹) ^ 2 + (b⁻¹) ^ 2 by ring]) hf
  simpa only [Function.comp_def, id_eq, S.dirichlet_neg_right] using hmain

/-! ### Section 3: `p`-Log-Sobolev inequalities and monotonicity (MOS13 pp. 4, 9-11) -/

/-- The **`p`-log-Sobolev inequality** with constant `C`
[MosselOleszkiewiczSen2013, Definition 1.3, p. 4]:
* for `p = 1` (modified LSI): `Ent(f) ≤ (C / 4) E(f, log f)`;
* for `p = 0`: `Var(log f) ≤ -(C / 2) E(f, f⁻¹)`;
* for `p ≠ 0, 1`: `Ent(f^p) ≤ (C p² / (4(p - 1))) E(f^{p - 1}, f)`. -/
def SatisfiesPLogSob (p C : ℝ) : Prop :=
  if p = 1 then
    ∀ f : α → ℝ, (∀ x, 0 < f x) →
      S.entropy f ≤ (C / 4) * S.dirichlet f (fun x => Real.log (f x))
  else if p = 0 then
    ∀ f : α → ℝ, (∀ x, 0 < f x) →
      S.variance (fun x => Real.log (f x)) ≤ -(C / 2) * S.dirichlet f (fun x => (f x)⁻¹)
  else
    ∀ f : α → ℝ, (∀ x, 0 < f x) →
      S.entropy (fun x => f x ^ p) ≤
        (C * p ^ 2 / (4 * (p - 1))) * S.dirichlet (fun x => f x ^ (p - 1)) f

/-- Characterization of `1`-logSob (modified log-Sobolev inequality). -/
theorem satisfiesPLogSob_one_iff (C : ℝ) :
    S.SatisfiesPLogSob 1 C ↔
      ∀ f : α → ℝ, (∀ x, 0 < f x) →
        S.entropy f ≤ (C / 4) * S.dirichlet f (fun x => Real.log (f x)) := by
  simp [SatisfiesPLogSob]

/-- Characterization of `0`-logSob. -/
theorem satisfiesPLogSob_zero_iff (C : ℝ) :
    S.SatisfiesPLogSob 0 C ↔
      ∀ f : α → ℝ, (∀ x, 0 < f x) →
        S.variance (fun x => Real.log (f x)) ≤ -(C / 2) * S.dirichlet f (fun x => (f x)⁻¹) := by
  simp [SatisfiesPLogSob]

/-- Characterization of `p`-logSob for `p ≠ 0, 1`. -/
theorem satisfiesPLogSob_of_ne_zero_ne_one_iff {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) (C : ℝ) :
    S.SatisfiesPLogSob p C ↔
      ∀ f : α → ℝ, (∀ x, 0 < f x) →
        S.entropy (fun x => f x ^ p) ≤
          (C * p ^ 2 / (4 * (p - 1))) * S.dirichlet (fun x => f x ^ (p - 1)) f := by
  simp [SatisfiesPLogSob, hp0, hp1]

/-- **Self-dual reformulation of `p`-logSob** [MosselOleszkiewiczSen2013, equation (3.1), p. 10]:
for `p ≠ 0, 1`, `p`-logSob with constant `C` holds iff
`Ent(g) ≤ (C p p' / 4) E(g^{1/p}, g^{1/p'})` for all positive `g`. -/
theorem satisfiesPLogSob_selfDual_iff {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) (C : ℝ) :
    S.SatisfiesPLogSob p C ↔
      ∀ g : α → ℝ, (∀ x, 0 < g x) →
        S.entropy g ≤
          (C * p * Real.conjExponent p / 4) *
            S.dirichlet (fun x => g x ^ p⁻¹) (fun x => g x ^ (Real.conjExponent p)⁻¹) := by
  have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have hcoeff : C * p ^ 2 / (4 * (p - 1)) = C * p * Real.conjExponent p / 4 := by
    rw [Real.conjExponent]
    field_simp [hp1']
  have hexp : p⁻¹ * (p - 1) = (Real.conjExponent p)⁻¹ := by
    rw [Real.conjExponent]
    field_simp [hp0, hp1']
  rw [S.satisfiesPLogSob_of_ne_zero_ne_one_iff hp0 hp1]
  constructor
  · intro h g hg
    have h1 := h (fun x => g x ^ p⁻¹) fun x => Real.rpow_pos_of_pos (hg x) _
    rw [show (fun x => (g x ^ p⁻¹) ^ p) = g from funext fun x => Real.rpow_inv_rpow (hg x).le hp0,
      show (fun x => (g x ^ p⁻¹) ^ (p - 1)) = fun x => g x ^ (Real.conjExponent p)⁻¹ from
        funext fun x => by rw [← Real.rpow_mul (hg x).le, hexp],
      hcoeff, S.dirichlet_comm] at h1
    exact h1
  · intro h f hf
    have h1 := h (fun x => f x ^ p) fun x => Real.rpow_pos_of_pos (hf x) p
    rw [show (fun x => (f x ^ p) ^ p⁻¹) = f from funext fun x => Real.rpow_rpow_inv (hf x).le hp0,
      show (fun x => (f x ^ p) ^ (Real.conjExponent p)⁻¹) = fun x => f x ^ (p - 1) from
        funext fun x => by
          rw [← Real.rpow_mul (hf x).le, Real.conjExponent]
          congr 1
          field_simp [hp0, hp1'],
      ← hcoeff, S.dirichlet_comm] at h1
    exact h1

/-- Second-derivative test at a global minimum `0`: if `D 0 = 0`, `D' 0 = 0`, `HasDerivAt D D' δ`
for all `δ`, `HasDerivAt D' d'' 0`, and `0 ≤ D δ` for all `δ`, then `0 ≤ d''`. -/
private theorem nonneg_second_deriv_of_nonneg {D D' : ℝ → ℝ} {d'' : ℝ}
    (hD0 : D 0 = 0) (hD'0 : D' 0 = 0) (hD : ∀ δ, HasDerivAt D (D' δ) δ)
    (hD' : HasDerivAt D' d'' 0) (hnn : ∀ δ, 0 ≤ D δ) : 0 ≤ d'' := by
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), D' δ / δ < 0 := by
    filter_upwards [hD'.tendsto_slope_zero_right.eventually (gt_mem_nhds hlt)] with δ hδ
    simpa only [zero_add, hD'0, sub_zero, smul_eq_mul, inv_mul_eq_div] using hδ
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  have hhalf : 0 < r / 2 := half_pos hr
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope D D' hhalf
    (fun x _ => (hD x).continuousAt.continuousWithinAt) fun x _ => hD x
  have hmem : c ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
    linarith [hc.2]
  have hc_lt : D' c < 0 :=
    ((div_neg_iff.mp (hball hmem hc.1)).resolve_left (fun h => by linarith [hc.1, h.2])).1
  have hc_nn : 0 ≤ D' c := by
    rw [hc_eq, hD0, sub_zero, sub_zero]
    exact div_nonneg (hnn (r / 2)) hhalf.le
  linarith

/-- Derivative of `s ↦ E[u · exp(s c)]`. -/
private theorem hasDerivAt_expect_mul_exp (u c : α → ℝ) (δ : ℝ) :
    HasDerivAt (fun s => S.dist.expect fun x => u x * Real.exp (s * c x))
      (S.dist.expect fun x => u x * c x * Real.exp (δ * c x)) δ :=
  HasDerivAt.fun_sum fun x _ => by
    have hexp : HasDerivAt (fun s => Real.exp (s * c x)) (Real.exp (δ * c x) * c x) δ := by
      simpa using ((hasDerivAt_id' δ).mul_const (c x)).exp
    convert (hexp.const_mul (u x)).const_mul (S.dist.pmf x) using 1
    ring

/-- Second derivative of `δ ↦ Ent(e^{δ h})` at `δ = 0` is `Var(h)`. -/
private theorem hasDerivAt_entropy_exp (h : α → ℝ) :
    let φ : ℝ → ℝ := fun δ => S.entropy (fun x => Real.exp (δ * h x))
    let φ' : ℝ → ℝ := fun δ =>
      (S.dist.expect fun x => δ * h x ^ 2 * Real.exp (δ * h x)) -
        (S.dist.expect fun x => h x * Real.exp (δ * h x)) *
          Real.log (S.dist.expect fun x => Real.exp (δ * h x))
    φ 0 = 0 ∧ φ' 0 = 0 ∧ (∀ δ, HasDerivAt φ (φ' δ) δ) ∧ HasDerivAt φ' (S.variance h) 0 := by
  intro φ φ'
  have hEpos (δ : ℝ) : 0 < S.dist.expect fun x => Real.exp (δ * h x) :=
    S.expect_pos fun _ => Real.exp_pos _
  have hE0 : (S.dist.expect fun x => Real.exp (0 * h x)) = 1 := by simp [S.dist.expect_const]
  have hE_deriv (δ : ℝ) :
      HasDerivAt (fun s => S.dist.expect fun x => Real.exp (s * h x))
        (S.dist.expect fun x => h x * Real.exp (δ * h x)) δ := by
    simpa only [one_mul] using S.hasDerivAt_expect_mul_exp (fun _ => 1) h δ
  refine ⟨by simp [φ, S.dist.expect_const, entropy], by simp [φ', S.dist.expect_const], fun δ => ?_,
    ?_⟩
  · have hA : HasDerivAt (fun s => S.dist.expect fun x => Real.exp (s * h x) * (s * h x))
        ((S.dist.expect fun x => h x * Real.exp (δ * h x)) +
          (S.dist.expect fun x => δ * h x ^ 2 * Real.exp (δ * h x))) δ := by
      have hterm (x : α) (_ : x ∈ Finset.univ) :
          HasDerivAt (fun s => S.dist.pmf x * (Real.exp (s * h x) * (s * h x)))
            (S.dist.pmf x * (h x * Real.exp (δ * h x)) +
              S.dist.pmf x * (δ * h x ^ 2 * Real.exp (δ * h x))) δ := by
        have h1 : HasDerivAt (fun s => Real.exp (s * h x)) (Real.exp (δ * h x) * h x) δ := by
          simpa using ((hasDerivAt_id' δ).mul_const (h x)).exp
        have h2 : HasDerivAt (fun s => s * h x) (h x) δ := by
          simpa using (hasDerivAt_id' δ).mul_const (h x)
        convert (h1.fun_mul h2).const_mul (S.dist.pmf x) using 1
        ring
      simpa only [FinDist.expect, Finset.sum_add_distrib] using HasDerivAt.fun_sum hterm
    have hB := (hE_deriv δ).fun_mul ((hE_deriv δ).log (hEpos δ).ne')
    have hφ_eq : φ = fun s => (S.dist.expect fun x => Real.exp (s * h x) * (s * h x)) -
        (S.dist.expect fun x => Real.exp (s * h x)) *
          Real.log (S.dist.expect fun x => Real.exp (s * h x)) := funext fun s => by
      simp only [φ, entropy, Real.log_exp]
    rw [hφ_eq]
    convert hA.fun_sub hB using 1
    rw [mul_div_cancel₀ _ (hEpos δ).ne']
    dsimp only [φ']
    ring
  · have h1 : HasDerivAt (fun s => S.dist.expect fun x => s * h x ^ 2 * Real.exp (s * h x))
        (S.dist.expect fun x => h x ^ 2) 0 := by
      have hfac : (fun s => S.dist.expect fun x => s * h x ^ 2 * Real.exp (s * h x)) =
          fun s => s * S.dist.expect fun x => h x ^ 2 * Real.exp (s * h x) := funext fun s => by
        rw [← S.dist.expect_const_mul]
        exact S.dist.expect_congr fun x => by ring
      rw [hfac]
      simpa only [zero_mul, Real.exp_zero, mul_one, one_mul, add_zero] using
        (hasDerivAt_id' (0 : ℝ)).fun_mul (S.hasDerivAt_expect_mul_exp (fun x => h x ^ 2) h 0)
    have h2 : HasDerivAt (fun s => S.dist.expect fun x => h x * Real.exp (s * h x))
        (S.dist.expect fun x => h x ^ 2) 0 := by
      simpa only [zero_mul, Real.exp_zero, mul_one, sq] using S.hasDerivAt_expect_mul_exp h h 0
    have hlog := (hE_deriv 0).log (hE0.symm ▸ one_ne_zero)
    convert h1.fun_sub (h2.fun_mul hlog) using 1
    simp [variance, S.dist.expect_const, sq]

/-- Derivative of `s ↦ E(u · exp(s c), v · exp(s d))`. -/
private theorem hasDerivAt_dirichlet_mul_exp (u v c d : α → ℝ) (δ : ℝ) :
    HasDerivAt (fun s => S.dirichlet (fun x => u x * Real.exp (s * c x))
        (fun x => v x * Real.exp (s * d x)))
      (S.dirichlet (fun x => u x * c x * Real.exp (δ * c x))
          (fun x => v x * Real.exp (δ * d x)) +
        S.dirichlet (fun x => u x * Real.exp (δ * c x))
          (fun x => v x * d x * Real.exp (δ * d x))) δ := by
  classical
  have hrew (s : ℝ) :
      S.dirichlet (fun x => u x * Real.exp (s * c x)) (fun x => v x * Real.exp (s * d x)) =
      ∑ x : α, ∑ y : α, S.dirichlet (Pi.single x 1) (Pi.single y 1) *
        ((u x * Real.exp (s * c x)) * (v y * Real.exp (s * d y))) :=
    S.dirichlet_eq_sum_single _ _
  simp_rw [hrew]
  have hsum := HasDerivAt.fun_sum fun x (_ : x ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) => by
      have h1 : HasDerivAt (fun s => u x * Real.exp (s * c x))
          (u x * c x * Real.exp (δ * c x)) δ := by
        convert (((hasDerivAt_id' δ).mul_const (c x)).exp).const_mul (u x) using 1
        ring
      have h2 : HasDerivAt (fun s => v y * Real.exp (s * d y))
          (v y * d y * Real.exp (δ * d y)) δ := by
        convert (((hasDerivAt_id' δ).mul_const (d y)).exp).const_mul (v y) using 1
        ring
      exact (h1.fun_mul h2).const_mul (S.dirichlet (Pi.single x 1) (Pi.single y 1))
  rw [S.dirichlet_eq_sum_single, S.dirichlet_eq_sum_single]
  convert hsum using 1
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Second derivative of `δ ↦ E(e^{δ a g}, e^{δ b g})` at `δ = 0` is `2 a b E(g, g)`. -/
private theorem hasDerivAt_dirichlet_exp (a b : ℝ) (g : α → ℝ) :
    let ψ : ℝ → ℝ := fun δ => S.dirichlet (fun x => Real.exp (δ * (a * g x)))
      (fun x => Real.exp (δ * (b * g x)))
    let ψ' : ℝ → ℝ := fun δ =>
      S.dirichlet (fun x => (a * g x) * Real.exp (δ * (a * g x)))
        (fun x => Real.exp (δ * (b * g x))) +
      S.dirichlet (fun x => Real.exp (δ * (a * g x)))
        (fun x => (b * g x) * Real.exp (δ * (b * g x)))
    ψ 0 = 0 ∧ ψ' 0 = 0 ∧ (∀ δ, HasDerivAt ψ (ψ' δ) δ) ∧
      HasDerivAt ψ' (2 * a * b * S.dirichlet g g) 0 := by
  intro ψ ψ'
  refine ⟨by simp [ψ, S.dirichlet_const_right], by simp [ψ', S.dirichlet_const_left,
      S.dirichlet_const_right], fun δ => ?_, ?_⟩
  · simpa only [one_mul] using S.hasDerivAt_dirichlet_mul_exp (fun _ => 1) (fun _ => 1)
      (fun x => a * g x) (fun x => b * g x) δ
  · have h1 := S.hasDerivAt_dirichlet_mul_exp (fun x => a * g x) (fun _ => 1)
      (fun x => a * g x) (fun x => b * g x) 0
    have h2 := S.hasDerivAt_dirichlet_mul_exp (fun _ => 1) (fun x => b * g x)
      (fun x => a * g x) (fun x => b * g x) 0
    have h12 := h1.fun_add h2
    simp only [one_mul, zero_mul, Real.exp_zero, mul_one, S.dirichlet_const_right,
      S.dirichlet_const_left, zero_add, add_zero] at h12
    convert h12 using 1
    rw [S.dirichlet_smul_left, S.dirichlet_smul_right]
    ring

/-- Under strictly positive stationary weights, vanishing variance on all observables forces a
subsingleton state space. -/
private theorem subsingleton_of_variance_le_zero (h : ∀ g : α → ℝ, S.variance g ≤ 0) :
    Subsingleton α := by
  classical
  refine ⟨fun x y => by_contra fun hxy => ?_⟩
  set g : α → ℝ := Pi.single x 1
  have hEg : S.dist.expect g = S.dist.pmf x := by
    simp only [FinDist.expect, g]
    rw [Finset.sum_eq_single x (fun _ _ hz => by simp [hz]) (fun h => absurd (Finset.mem_univ x) h)]
    simp
  have hEg2 : S.dist.expect (fun z => g z ^ 2) = S.dist.pmf x := by
    rw [show (fun z => g z ^ 2) = g from funext fun z => by by_cases hz : z = x <;> simp [g, hz],
      hEg]
  have hlt1 : S.dist.pmf x < 1 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({x, y} : Finset α))
      fun z _ _ => S.dist.nonneg z
    rw [Finset.sum_pair hxy, S.dist.sum_eq_one] at hle
    linarith [S.pmf_pos y]
  have hv := h g
  rw [variance, hEg2, hEg] at hv
  nlinarith [S.pmf_pos x]

/-- Every `FiniteMarkovSemigroup` on a subsingleton state space satisfies `p`-logSob for all `p`
and `C`. -/
theorem satisfiesPLogSob_of_subsingleton [Subsingleton α] (p C : ℝ) : S.SatisfiesPLogSob p C := by
  obtain ⟨x₀⟩ := S.dist.nonempty
  have hconst (f : α → ℝ) : f = fun _ => f x₀ := funext fun x => congrArg f (Subsingleton.elim x x₀)
  unfold SatisfiesPLogSob
  split_ifs <;> intro f _ <;>
    rw [hconst f] <;>
    simp only [S.entropy_const, S.variance_const, S.dirichlet_const_left, mul_zero, le_rfl]

/-- **Equivalence of `0`-logSob and Poincaré inequality**
[MosselOleszkiewiczSen2013, Lemma 3.1, pp. 9-10]: `0`-logSob holds with constant `C` iff
`Var(g) ≤ (C / 2) E(g, g)` for every `g : α → ℝ`. -/
theorem satisfiesPLogSob_zero_iff_poincare (C : ℝ) :
    S.SatisfiesPLogSob 0 C ↔ ∀ g : α → ℝ, S.variance g ≤ (C / 2) * S.dirichlet g g := by
  constructor
  · rw [S.satisfiesPLogSob_zero_iff]
    intro h g
    obtain ⟨_, _, hψ, hψ''⟩ := S.hasDerivAt_dirichlet_exp 1 (-1) g
    set D : ℝ → ℝ := fun δ => -(C / 2) * S.dirichlet (fun x => Real.exp (δ * (1 * g x)))
        (fun x => Real.exp (δ * (-1 * g x))) - δ ^ 2 * S.variance g
    set D' : ℝ → ℝ := fun δ => -(C / 2) *
        (S.dirichlet (fun x => 1 * g x * Real.exp (δ * (1 * g x)))
          (fun x => Real.exp (δ * (-1 * g x))) +
        S.dirichlet (fun x => Real.exp (δ * (1 * g x)))
          (fun x => -1 * g x * Real.exp (δ * (-1 * g x)))) - 2 * δ * S.variance g
    have hnn (δ : ℝ) : 0 ≤ D δ := by
      have h1 := h (fun x => Real.exp (δ * g x)) fun _ => Real.exp_pos _
      have hinv : (fun x => (Real.exp (δ * g x))⁻¹) = fun x => Real.exp (δ * (-1 * g x)) :=
        funext fun x => by
          rw [← Real.exp_neg]
          congr 1
          ring
      have hlog : (fun x => Real.log (Real.exp (δ * g x))) = fun x => δ * g x :=
        funext fun _ => Real.log_exp _
      rw [hlog, S.variance_const_mul, hinv] at h1
      simpa only [D, one_mul] using sub_nonneg.mpr h1
    have h2 := nonneg_second_deriv_of_nonneg (D := D) (D' := D') (by simp [D]) (by simp [D'])
      (fun δ => ((hψ δ).const_mul (-(C / 2))).fun_sub
        (((hasDerivAt_pow 2 δ).mul_const (S.variance g)).congr_deriv (by ring)))
      ((hψ''.const_mul (-(C / 2))).fun_sub
        (by simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (S.variance g))) hnn
    linarith
  · intro hPoinc
    rcases le_or_gt 0 C with hC | hC
    · rw [S.satisfiesPLogSob_zero_iff]
      intro f hf
      have h2 := mul_le_mul_of_nonneg_left (S.dirichlet_log_le_neg_dirichlet_inv hf)
        (by linarith : 0 ≤ C / 2)
      linarith [hPoinc (fun x => Real.log (f x))]
    · have : Subsingleton α := S.subsingleton_of_variance_le_zero fun g =>
        (hPoinc g).trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (S.dirichlet_self_nonneg g))
      exact S.satisfiesPLogSob_of_subsingleton 0 C

/-- **Hölder duality of `p`-logSob** [MosselOleszkiewiczSen2013, Lemma 3.2, p. 10]:
for `p ≠ 1`, if `p`-logSob holds with constant `C`, then `p'`-logSob holds with constant `C`. -/
theorem SatisfiesPLogSob.conjExponent {S : FiniteMarkovSemigroup α} {p C : ℝ} (hp1 : p ≠ 1)
    (h : S.SatisfiesPLogSob p C) : S.SatisfiesPLogSob (Real.conjExponent p) C := by
  by_cases hp0 : p = 0
  · subst hp0
    simpa only [conjExponent_zero] using h
  · rw [S.satisfiesPLogSob_selfDual_iff (conjExponent_ne_zero hp0 hp1) (conjExponent_ne_one hp1)]
    rw [S.satisfiesPLogSob_selfDual_iff hp0 hp1] at h
    intro g hg
    simpa only [conjExponent_involutive hp1, mul_comm p, mul_assoc, S.dirichlet_comm] using h g hg

/-- `1`-logSob implies `0`-logSob (equivalently Poincaré with constant `C / 2`)
[MosselOleszkiewiczSen2013, proof of Theorem 1.7, p. 10]. -/
private theorem SatisfiesPLogSob.zero_of_one {S : FiniteMarkovSemigroup α} {C : ℝ}
    (h : S.SatisfiesPLogSob 1 C) : S.SatisfiesPLogSob 0 C := by
  rw [S.satisfiesPLogSob_zero_iff_poincare]
  rw [S.satisfiesPLogSob_one_iff] at h
  intro g
  obtain ⟨_, _, hφ, hφ''⟩ := S.hasDerivAt_entropy_exp g
  have hE (u : α → ℝ) (δ : ℝ) :
      HasDerivAt (fun s => S.dirichlet (fun x => u x * Real.exp (s * g x)) g)
        (S.dirichlet (fun x => u x * g x * Real.exp (δ * g x)) g) δ := by
    simpa only [mul_zero, Real.exp_zero, mul_one, zero_mul, S.dirichlet_const_right, add_zero] using
      S.hasDerivAt_dirichlet_mul_exp u g g (fun _ => 0) δ
  have hψ_d (δ : ℝ) :
      HasDerivAt (fun s => s * S.dirichlet (fun x => Real.exp (s * g x)) g)
        (S.dirichlet (fun x => Real.exp (δ * g x)) g +
          δ * S.dirichlet (fun x => g x * Real.exp (δ * g x)) g) δ := by
    simpa only [one_mul] using (hasDerivAt_id' δ).fun_mul (hE (fun _ => 1) δ)
  have hψ'' : HasDerivAt (fun s => S.dirichlet (fun x => Real.exp (s * g x)) g +
      s * S.dirichlet (fun x => g x * Real.exp (s * g x)) g) (2 * S.dirichlet g g) 0 := by
    simpa only [one_mul, zero_mul, Real.exp_zero, mul_one, add_zero, two_mul] using
      (hE (fun _ => 1) 0).fun_add ((hasDerivAt_id' (0 : ℝ)).fun_mul (hE g 0))
  have hnn (δ : ℝ) : 0 ≤ (C / 4) * (δ * S.dirichlet (fun x => Real.exp (δ * g x)) g) -
      S.entropy (fun x => Real.exp (δ * g x)) := by
    have h1 := h (fun x => Real.exp (δ * g x)) fun _ => Real.exp_pos _
    rw [show (fun x => Real.log (Real.exp (δ * g x))) = fun x => δ * g x from
      funext fun _ => Real.log_exp _, S.dirichlet_smul_right] at h1
    linarith
  have h2 := nonneg_second_deriv_of_nonneg (by simp) (by simp [S.dist.expect_const])
    (fun δ => ((hψ_d δ).const_mul (C / 4)).fun_sub (hφ δ))
    ((hψ''.const_mul (C / 4)).fun_sub hφ'') hnn
  linarith

/-- Any `p`-logSob inequality implies `0`-logSob with the same constant `C`, and hence Poincaré
with constant `C / 2` [MosselOleszkiewiczSen2013, proof of Theorem 1.7, p. 10]. -/
theorem SatisfiesPLogSob.zero {S : FiniteMarkovSemigroup α} {p C : ℝ}
    (h : S.SatisfiesPLogSob p C) : S.SatisfiesPLogSob 0 C := by
  by_cases hp0 : p = 0
  · rwa [hp0] at h
  by_cases hp1 : p = 1
  · subst hp1
    exact h.zero_of_one
  rw [S.satisfiesPLogSob_zero_iff_poincare]
  rw [S.satisfiesPLogSob_of_ne_zero_ne_one_iff hp0 hp1] at h
  intro g
  obtain ⟨_, _, hφ, hφ''⟩ := S.hasDerivAt_entropy_exp (fun x => p * g x)
  obtain ⟨_, _, hψ, hψ''⟩ := S.hasDerivAt_dirichlet_exp (p - 1) 1 g
  set K := C * p ^ 2 / (4 * (p - 1))
  have hnn (δ : ℝ) : 0 ≤ K * S.dirichlet (fun x => Real.exp (δ * ((p - 1) * g x)))
      (fun x => Real.exp (δ * (1 * g x))) - S.entropy (fun x => Real.exp (δ * (p * g x))) := by
    have h1 := h (fun x => Real.exp (δ * g x)) fun _ => Real.exp_pos _
    have he (c : ℝ) : (fun x => Real.exp (δ * g x) ^ c) = fun x => Real.exp (δ * (c * g x)) :=
      funext fun x => by
        rw [← Real.exp_mul]
        congr 1
        ring
    rw [he p, he (p - 1)] at h1
    simpa only [one_mul, K] using sub_nonneg.mpr h1
  have h2 := nonneg_second_deriv_of_nonneg (by simp) (by simp [S.dist.expect_const])
    (fun δ => ((hψ δ).const_mul K).fun_sub (hφ δ)) ((hψ''.const_mul K).fun_sub hφ'') hnn
  rw [S.variance_const_mul] at h2
  have hKsimp : K * (2 * (p - 1) * 1 * S.dirichlet g g) = p ^ 2 * ((C / 2) * S.dirichlet g g) := by
    dsimp only [K]
    field_simp [sub_ne_zero.mpr hp1]
    ring
  rw [hKsimp] at h2
  nlinarith [sq_pos_of_ne_zero hp0]

/-- If `S` satisfies `p`-logSob with a nonpositive constant `C ≤ 0`, its state space is a
subsingleton. -/
theorem SatisfiesPLogSob.subsingleton_of_nonpos {S : FiniteMarkovSemigroup α} {p C : ℝ}
    (hC : C ≤ 0) (h : S.SatisfiesPLogSob p C) : Subsingleton α := by
  have hPoinc := (S.satisfiesPLogSob_zero_iff_poincare C).mp h.zero
  exact S.subsingleton_of_variance_le_zero fun g =>
    (hPoinc g).trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (S.dirichlet_self_nonneg g))

/-- **Monotonicity of `p`-log-Sobolev inequalities** [MosselOleszkiewiczSen2013, Theorem 1.7,
pp. 4, 10]: for `0 ≤ q ≤ p ≤ 2`, if `p`-logSob holds with constant `C`, then `q`-logSob also holds
with constant `C`. -/
theorem SatisfiesPLogSob.mono {S : FiniteMarkovSemigroup α} {p q C : ℝ} (hq0 : 0 ≤ q)
    (hqp : q ≤ p) (hp2 : p ≤ 2) (h : S.SatisfiesPLogSob p C) :
    S.SatisfiesPLogSob q C := by
  rcases le_or_gt 0 C with hC | hC
  · rcases hqp.eq_or_lt with rfl | hlt
    · exact h
    rcases hq0.eq_or_lt with rfl | hqpos
    · exact h.zero
    have hppos : 0 < p := hqpos.trans hlt
    have hC4 : 0 ≤ C / 4 := by linarith
    by_cases hp1 : p = 1
    · subst hp1
      rw [S.satisfiesPLogSob_one_iff] at h
      rw [S.satisfiesPLogSob_selfDual_iff hqpos.ne' hlt.ne]
      intro g hg
      exact (h g hg).trans <| by
        rw [S.dirichlet_comm g]
        simpa only [mul_assoc, div_mul_eq_mul_div] using
          mul_le_mul_of_nonneg_left (S.dirichlet_log_le_rpow hqpos hlt hg) hC4
    · by_cases hq1 : q = 1
      · subst hq1
        rw [S.satisfiesPLogSob_selfDual_iff hppos.ne' hp1] at h
        rw [S.satisfiesPLogSob_one_iff]
        intro g hg
        exact (h g hg).trans <| by
          rw [S.dirichlet_comm g]
          simpa only [mul_assoc, div_mul_eq_mul_div] using
            mul_le_mul_of_nonneg_left (S.dirichlet_rpow_le_log hlt hp2 hg) hC4
      · rw [S.satisfiesPLogSob_selfDual_iff hppos.ne' hp1] at h
        rw [S.satisfiesPLogSob_selfDual_iff hqpos.ne' hq1]
        intro g hg
        exact (h g hg).trans <| by
          simpa only [mul_assoc, div_mul_eq_mul_div] using
            mul_le_mul_of_nonneg_left (S.dirichlet_rpow_comparison hqpos hlt.le hp2 hp1 hq1 hg) hC4
  · have : Subsingleton α := h.subsingleton_of_nonpos hC.le
    exact S.satisfiesPLogSob_of_subsingleton q C

/-- Pointwise symmetric identity for `(a^{1/r} - b^{1/r})(a^{1/r'} - b^{1/r'})`. -/
private theorem rpow_diff_symm_eq {r a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hr0 : r ≠ 0)
    (hr1 : r ≠ 1) :
    (a ^ r⁻¹ - b ^ r⁻¹) * (a ^ (Real.conjExponent r)⁻¹ - b ^ (Real.conjExponent r)⁻¹) =
      a + b - (a * b) ^ (1 / 2 : ℝ) *
        ((a / b) ^ (r⁻¹ - 1 / 2) + (a / b) ^ (-(r⁻¹ - 1 / 2))) := by
  have hr' : (Real.conjExponent r)⁻¹ = 1 - r⁻¹ := by linarith [inv_add_inv_conjExponent hr0 hr1]
  rw [hr']
  have hprod (c : ℝ) (hc : 0 < c) : c ^ r⁻¹ * c ^ (1 - r⁻¹) = c := by
    rw [← Real.rpow_add hc, add_sub_cancel, Real.rpow_one]
  have hcross (w u v : ℝ) (hu : u = 1 / 2 + w) (hv : v = 1 / 2 - w) :
      (a * b) ^ (1 / 2 : ℝ) * (a / b) ^ w = a ^ u * b ^ v := by
    simp only [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb,
      Real.rpow_def_of_pos (mul_pos ha hb), Real.rpow_def_of_pos (div_pos ha hb),
      Real.log_mul ha.ne' hb.ne', Real.log_div ha.ne' hb.ne', ← Real.exp_add, hu, hv]
    congr 1
    ring
  nlinarith [hprod a ha, hprod b hb, hcross (r⁻¹ - 1 / 2) r⁻¹ (1 - r⁻¹) (by ring) (by ring),
    hcross (-(r⁻¹ - 1 / 2)) (1 - r⁻¹) r⁻¹ (by ring) (by ring)]

/-- **Equivalence of `p`-logSob on `(1, 2]` up to explicit constant**
[MosselOleszkiewiczSen2013, Proposition 3.3, pp. 10-11]: for `1 < q ≤ p ≤ 2`,
`q`-logSob with constant `C` implies `p`-logSob with constant
`((p - 1) * q ^ 2 / ((q - 1) * p ^ 2)) * C`. -/
theorem SatisfiesPLogSob.of_le_two {S : FiniteMarkovSemigroup α} {p q C : ℝ} (hq1 : 1 < q)
    (hqp : q ≤ p) (hp2 : p ≤ 2) (h : S.SatisfiesPLogSob q C) :
    S.SatisfiesPLogSob p (((p - 1) * q ^ 2 / ((q - 1) * p ^ 2)) * C) := by
  by_cases hC : C ≤ 0
  · have : Subsingleton α := h.subsingleton_of_nonpos hC
    exact S.satisfiesPLogSob_of_subsingleton p _
  push Not at hC
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hp1 : 1 < p := hq1.trans_le hqp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rw [S.satisfiesPLogSob_selfDual_iff hq0.ne' hq1.ne'] at h
  rw [S.satisfiesPLogSob_selfDual_iff hp0.ne' hp1.ne']
  intro g hg
  have hdir : S.dirichlet (fun x => g x ^ q⁻¹) (fun x => g x ^ (Real.conjExponent q)⁻¹) ≤
      S.dirichlet (fun x => g x ^ p⁻¹) (fun x => g x ^ (Real.conjExponent p)⁻¹) := by
    refine S.dirichlet_le_of_mul_sub_le (I := Set.Ioi 0) (φ₁ := fun t => t ^ q⁻¹)
      (φ₂ := fun t => t ^ (Real.conjExponent q)⁻¹)
      (ψ₁ := fun t => t ^ p⁻¹) (ψ₂ := fun t => t ^ (Real.conjExponent p)⁻¹)
      (fun a ha b hb => ?_) hg
    rw [rpow_diff_symm_eq ha hb hq0.ne' hq1.ne', rpow_diff_symm_eq ha hb hp0.ne' hp1.ne']
    have hmono := rpow_add_rpow_neg_mono (div_pos ha hb)
      (by linarith [show (1 / 2 : ℝ) ≤ p⁻¹ from (one_div (2 : ℝ)).symm ▸ inv_anti₀ hp0 hp2])
      (sub_le_sub_right (inv_anti₀ hq0 hqp) (1 / 2 : ℝ))
    nlinarith [Real.rpow_nonneg (mul_pos ha hb).le (1 / 2 : ℝ)]
  have hcoeff : (((p - 1) * q ^ 2 / ((q - 1) * p ^ 2)) * C) * p * Real.conjExponent p / 4 =
      C * q * Real.conjExponent q / 4 := by
    rw [Real.conjExponent, Real.conjExponent]
    field_simp [hp0.ne', hq0.ne', sub_ne_zero.mpr hp1.ne', sub_ne_zero.mpr hq1.ne']
  rw [hcoeff]
  have hnn : 0 ≤ C * q * Real.conjExponent q / 4 := by
    have := (Real.HolderConjugate.conjExponent hq1).symm.lt
    positivity
  exact (h g hg).trans (mul_le_mul_of_nonneg_left hdir hnn)

end Basics

/-! ### Non-vacuity and boundary examples -/

section Examples

/-- Uniform two-point simple semigroup `L f x = f x - E[f]` on `Bool`. -/
private noncomputable def unifBoolSemigroup : FiniteMarkovSemigroup Bool where
  dist := FinDist.uniform ℝ Bool
  pmf_pos _ := by simp [FinDist.uniform_pmf]
  gen :=
    { toFun := fun f x => f x - (FinDist.uniform ℝ Bool).expect f
      map_add' := fun f g => funext fun x => by
        change f x + g x - (FinDist.uniform ℝ Bool).expect (fun y => f y + g y) =
          (f x - (FinDist.uniform ℝ Bool).expect f) + (g x - (FinDist.uniform ℝ Bool).expect g)
        rw [(FinDist.uniform ℝ Bool).expect_add]
        ring
      map_smul' := fun c f => funext fun x => by
        change c * f x - (FinDist.uniform ℝ Bool).expect (fun y => c * f y) =
          c * (f x - (FinDist.uniform ℝ Bool).expect f)
        rw [(FinDist.uniform ℝ Bool).expect_const_mul]
        ring }
  gen_one := funext fun _ => by simp [(FinDist.uniform ℝ Bool).expect_const]
  gen_selfAdjoint f g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_sub, (FinDist.uniform ℝ Bool).expect_sub,
      (FinDist.uniform ℝ Bool).expect_mul_const]
    rw [(FinDist.uniform ℝ Bool).expect_congr fun _ => mul_comm _ _]
    ring
  gen_pos_max f x hx := by
    change 0 ≤ f x - (FinDist.uniform ℝ Bool).expect f
    linarith [(FinDist.uniform ℝ Bool).expect_mono hx,
      (FinDist.uniform ℝ Bool).expect_const (f x)]

private theorem unifBoolSemigroup_dirichlet_eq_variance (g : Bool → ℝ) :
    unifBoolSemigroup.dirichlet g g = unifBoolSemigroup.variance g := by
  simp only [FiniteMarkovSemigroup.dirichlet, FiniteMarkovSemigroup.variance, unifBoolSemigroup,
    LinearMap.coe_mk, AddHom.coe_mk, mul_sub, (FinDist.uniform ℝ Bool).expect_sub,
    (FinDist.uniform ℝ Bool).expect_mul_const, sq]

private example : unifBoolSemigroup.SatisfiesPLogSob 0 2 := by
  rw [unifBoolSemigroup.satisfiesPLogSob_zero_iff_poincare]
  intro g
  rw [unifBoolSemigroup_dirichlet_eq_variance]
  norm_num

private example : ¬ unifBoolSemigroup.SatisfiesPLogSob 0 1 := by
  rw [unifBoolSemigroup.satisfiesPLogSob_zero_iff_poincare]
  intro h
  have h1 := h (fun b => if b then (1 : ℝ) else 0)
  rw [unifBoolSemigroup_dirichlet_eq_variance] at h1
  simp [FiniteMarkovSemigroup.variance, unifBoolSemigroup, FinDist.expect_uniform] at h1
  norm_num at h1

end Examples

end FiniteMarkovSemigroup

end Cslib.Probability.ReverseHypercontractivity
