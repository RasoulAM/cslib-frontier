/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Softplus
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Logistic Regression Separation, Albert–Anderson Characterization, and Konis LP

Formalizes the deterministic foundations for the existence and uniqueness of the maximum
likelihood estimate (MLE) in logistic regression, following Albert and Anderson
[AlbertAnderson1984], Konis [Konis2007], and Candès and Sur [CandesSur2020, Sections 1.1 and 2.4]:

* **Logistic log-likelihoods** (`logisticLoss`, `logisticLogLik`, `logisticLogLikNoIntercept`),
  built on `Real.softplus` and `Real.sigmoid`.
* **Albert–Anderson (1984) exact existence and uniqueness characterizations** (unconditional for
  all `n, p : ℕ`, including rank-deficient designs, both with and without intercept):
  an MLE exists iff `signedDesignSpan x y ∩ nonnegOrthant n = {0}`, and a unique MLE exists iff
  the dataset satisfies `IsOverlap` (under which `logisticLogLik` is strictly concave).
* **Complete and quasi-complete separation** (`IsCompletelySeparated`, `IsQuasiSeparated`):
  for `n ≥ 1`, non-existence of an MLE is equivalent to the disjoint union of complete separation
  and non-degenerate quasi-complete separation.
* **Konis (2007) separation linear program** (`konisFeasible`, `konisLPValue`): compactness of the
  feasible polytope, unconditional attainment of the maximum, and equivalence between MLE
  existence and `konisLPValue x y = 0`.

## Main definitions

* `Cslib.MachineLearning.LogisticRegression.nonnegOrthant`: the closed nonnegative orthant
  `ℝ₊ⁿ = {u : Fin n → ℝ | ∀ i, 0 ≤ u i}`.
* `Cslib.MachineLearning.LogisticRegression.logisticLoss`: per-sample negative log-likelihood
  `Real.softplus (-t) = log (1 + exp (-t))`.
* `Cslib.MachineLearning.LogisticRegression.logisticLogLik`,
  `Cslib.MachineLearning.LogisticRegression.logisticLogLikNoIntercept`: logistic log-likelihood
  with and without intercept.
* `Cslib.MachineLearning.LogisticRegression.HasLogisticMLE`,
  `Cslib.MachineLearning.LogisticRegression.HasUniqueLogisticMLE`,
  `Cslib.MachineLearning.LogisticRegression.HasLogisticMLENoIntercept`,
  `Cslib.MachineLearning.LogisticRegression.HasUniqueLogisticMLENoIntercept`: MLE existence and
  uniqueness predicates.
* `Cslib.MachineLearning.LogisticRegression.IsCompletelySeparated`,
  `Cslib.MachineLearning.LogisticRegression.IsQuasiSeparated`,
  `Cslib.MachineLearning.LogisticRegression.IsOverlap`,
  `Cslib.MachineLearning.LogisticRegression.IsOverlapNoIntercept`: separation and overlap
  predicates ([AlbertAnderson1984], [CandesSur2020, Section 1.1]).
* `Cslib.MachineLearning.LogisticRegression.signedDesignSpan`,
  `Cslib.MachineLearning.LogisticRegression.signedDesignSpanNoIntercept`: linear subspaces of
  signed margin vectors.
* `Cslib.MachineLearning.LogisticRegression.konisFeasible`,
  `Cslib.MachineLearning.LogisticRegression.konisLPValue`: feasible polytope and optimal value of
  the Konis separation LP ([Konis2007], [CandesSur2020, Section 2.4]).

## Main results

* `Cslib.MachineLearning.LogisticRegression.logisticLogLik_eq_sum_log_prob`: agreement of
  `logisticLogLik` with the sum of log Bernoulli probabilities for `y_i ∈ {-1, 1}`.
* `Cslib.MachineLearning.LogisticRegression.hasLogisticMLE_iff_span_inter`,
  `Cslib.MachineLearning.LogisticRegression.hasUniqueLogisticMLE_iff_isOverlap`,
  `Cslib.MachineLearning.LogisticRegression.strictConcaveOn_logisticLogLik_of_isOverlap`:
  Albert–Anderson characterization with intercept ([AlbertAnderson1984],
  [CandesSur2020, Section 1.1]).
* `Cslib.MachineLearning.LogisticRegression.not_hasLogisticMLE_iff_separated`,
  `Cslib.MachineLearning.LogisticRegression.hasLogisticMLE_iff_isOverlap_of_fullRank`:
  separation trichotomy and full-rank equivalence.
* `Cslib.MachineLearning.LogisticRegression.hasLogisticMLENoIntercept_iff_span_inter`,
  `Cslib.MachineLearning.LogisticRegression.hasUniqueLogisticMLENoIntercept_iff_isOverlap`:
  Albert–Anderson characterization without intercept.
* `Cslib.MachineLearning.LogisticRegression.exists_mem_konisFeasible_eq_konisLPValue`,
  `Cslib.MachineLearning.LogisticRegression.not_hasLogisticMLE_iff_konisLPValue_pos`,
  `Cslib.MachineLearning.LogisticRegression.hasLogisticMLE_iff_konisLPValue_eq_zero`:
  Konis LP attainment and exact separation equivalence ([Konis2007],
  [CandesSur2020, Section 2.4]).

## References

* [A. Albert and J. A. Anderson, *On the existence of maximum likelihood estimates in logistic
  regression models*][AlbertAnderson1984], Biometrika 71(1), 1–10.
* [K. Konis, *Linear programming algorithms for detecting separated data in binary logistic
  regression models*][Konis2007], PhD thesis, University of Oxford.
* [E. J. Candès and P. Sur, *The phase transition for the existence of the maximum likelihood
  estimate in high-dimensional logistic regression*][CandesSur2020], Ann. Statist. 48(1), 27–42.
-/

public noncomputable section

open Real Set Matrix
open scoped BigOperators

namespace Cslib.MachineLearning.LogisticRegression

section LogisticLoss

/-- Per-sample logistic negative log-likelihood `ρ(t) = Real.softplus (-t) = log (1 + exp (-t))`.
Defined for all `t : ℝ`. -/
def logisticLoss (t : ℝ) : ℝ :=
  Real.softplus (-t)

/-- Defining formula for `logisticLoss`. -/
theorem logisticLoss_def (t : ℝ) : logisticLoss t = Real.softplus (-t) := by
  rw [logisticLoss]

/-- `logisticLoss t` is strictly positive for all `t : ℝ`. -/
theorem logisticLoss_pos (t : ℝ) : 0 < logisticLoss t :=
  Real.softplus_pos (-t)

/-- Lower bound `max (-t) 0 ≤ logisticLoss t` for all `t : ℝ`. -/
theorem max_neg_zero_le_logisticLoss (t : ℝ) : max (-t) 0 ≤ logisticLoss t := by
  refine max_le ?_ (logisticLoss_pos t).le
  rw [logisticLoss_def, Real.softplus_eq_add_softplus_neg, neg_neg]
  linarith [Real.softplus_pos t]

private theorem continuous_logisticLoss : Continuous logisticLoss := by
  have h : logisticLoss = fun t => Real.log (1 + Real.exp (-t)) := by
    funext t
    rfl
  rw [h]
  exact Continuous.log
    (continuous_const.add (Real.continuous_exp.comp continuous_neg))
    (fun t => by positivity)

private theorem hasDerivAt_logisticLoss (t : ℝ) :
    HasDerivAt logisticLoss (-Real.sigmoid (-t)) t := by
  have h := (Real.hasDerivAt_softplus (-t)).comp t (hasDerivAt_neg t)
  change HasDerivAt (fun x => Real.softplus (-x)) (-Real.sigmoid (-t)) t
  simpa only [Function.comp_def, mul_neg_one] using h

private theorem strictAnti_logisticLoss : StrictAnti logisticLoss :=
  strictAnti_of_deriv_neg fun t => by
    rw [(hasDerivAt_logisticLoss t).deriv]
    linarith [Real.sigmoid_pos (-t)]

private theorem strictConvexOn_logisticLoss : StrictConvexOn ℝ univ logisticLoss := by
  refine strictConvexOn_of_deriv2_pos convex_univ continuous_logisticLoss.continuousOn ?_
  intro t _
  have hd1 : deriv logisticLoss = fun s => Real.sigmoid s - 1 := by
    funext s
    rw [(hasDerivAt_logisticLoss s).deriv, Real.sigmoid_neg]
    ring
  change 0 < deriv (deriv logisticLoss) t
  rw [hd1, ((Real.hasDerivAt_sigmoid t).sub_const 1).deriv]
  exact mul_pos (Real.sigmoid_pos t) (sub_pos.mpr (Real.sigmoid_lt_one t))

private theorem neg_logisticLoss_eq_log_prob {y : ℝ} (hy : y = 1 ∨ y = -1) (η : ℝ) :
    -logisticLoss (y * η) =
      Real.log (if y = 1 then Real.sigmoid η else 1 - Real.sigmoid η) := by
  rcases hy with rfl | rfl
  · simp only [one_mul, ↓reduceIte, logisticLoss, Real.softplus, Real.sigmoid_def, Real.log_inv]
  · simp only [neg_one_mul, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
    rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg, Real.log_inv, logisticLoss, Real.softplus,
      neg_neg]

end LogisticLoss

section Definitions

/-- Closed nonnegative orthant `ℝ₊ⁿ = {u : Fin n → ℝ | ∀ i, 0 ≤ u i}`. -/
@[expose] def nonnegOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  {u | ∀ i, 0 ≤ u i}

/-- Negative logistic log-likelihood with intercept:
`∑ i, logisticLoss (y i * (b₀ + x i ⬝ᵥ b))`.
Intended domain: binary labels `y i ∈ {-1, 1}` (evaluates the same formula for all `y`, returning
`0` when `n = 0`). -/
private def logisticNegLogLik {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (b₀ : ℝ) (b : Fin p → ℝ) : ℝ :=
  ∑ i : Fin n, logisticLoss (y i * (b₀ + x i ⬝ᵥ b))

/-- Logistic log-likelihood with intercept:
`ℓ(b₀, b) = -∑ i, logisticLoss (y i * (b₀ + x i ⬝ᵥ b))`. -/
def logisticLogLik {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (b₀ : ℝ) (b : Fin p → ℝ) : ℝ :=
  -logisticNegLogLik x y b₀ b

/-- Defining equation for `logisticLogLik`. -/
theorem logisticLogLik_def {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (b₀ : ℝ) (b : Fin p → ℝ) :
    logisticLogLik x y b₀ b = -∑ i : Fin n, logisticLoss (y i * (b₀ + x i ⬝ᵥ b)) := by
  rfl

/-- Negative logistic log-likelihood without intercept:
`∑ i, logisticLoss (y i * (x i ⬝ᵥ b))`. -/
private def logisticNegLogLikNoIntercept {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (b : Fin p → ℝ) : ℝ :=
  ∑ i : Fin n, logisticLoss (y i * (x i ⬝ᵥ b))

/-- Logistic log-likelihood without intercept:
`ℓ(b) = -∑ i, logisticLoss (y i * (x i ⬝ᵥ b))`. -/
def logisticLogLikNoIntercept {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (b : Fin p → ℝ) : ℝ :=
  -logisticNegLogLikNoIntercept x y b

/-- Defining equation for `logisticLogLikNoIntercept`. -/
theorem logisticLogLikNoIntercept_def {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (b : Fin p → ℝ) :
    logisticLogLikNoIntercept x y b = -∑ i : Fin n, logisticLoss (y i * (x i ⬝ᵥ b)) := by
  rfl

/-- For binary labels `y i ∈ {-1, 1}`, `logisticLogLik` equals the sum of log Bernoulli
probabilities `∑ i, log ℙ(Y_i = y_i | x_i)`. -/
theorem logisticLogLik_eq_sum_log_prob {n p : ℕ} (x : Fin n → Fin p → ℝ) {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) (b₀ : ℝ) (b : Fin p → ℝ) :
    logisticLogLik x y b₀ b =
      ∑ i : Fin n, Real.log (if y i = 1 then Real.sigmoid (b₀ + x i ⬝ᵥ b)
        else 1 - Real.sigmoid (b₀ + x i ⬝ᵥ b)) := by
  simp only [logisticLogLik, logisticNegLogLik, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => neg_logisticLoss_eq_log_prob (hy i) _

/-- Existence of a global maximizer (MLE) of `logisticLogLik x y` (with intercept). -/
@[expose] def HasLogisticMLE {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : Prop :=
  ∃ θ : ℝ × (Fin p → ℝ), ∀ θ' : ℝ × (Fin p → ℝ),
    logisticLogLik x y θ'.1 θ'.2 ≤ logisticLogLik x y θ.1 θ.2

/-- Existence and uniqueness of a global maximizer (MLE) of `logisticLogLik x y`
(with intercept). -/
@[expose] def HasUniqueLogisticMLE {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : Prop :=
  ∃! θ : ℝ × (Fin p → ℝ), ∀ θ' : ℝ × (Fin p → ℝ),
    logisticLogLik x y θ'.1 θ'.2 ≤ logisticLogLik x y θ.1 θ.2

/-- Existence of a global maximizer (MLE) of `logisticLogLikNoIntercept x y`
(without intercept). -/
@[expose] def HasLogisticMLENoIntercept {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : Prop :=
  ∃ b : Fin p → ℝ, ∀ b' : Fin p → ℝ,
    logisticLogLikNoIntercept x y b' ≤ logisticLogLikNoIntercept x y b

/-- Existence and uniqueness of a global maximizer (MLE) of `logisticLogLikNoIntercept x y`
(without intercept). -/
@[expose] def HasUniqueLogisticMLENoIntercept {n p : ℕ}
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : Prop :=
  ∃! b : Fin p → ℝ, ∀ b' : Fin p → ℝ,
    logisticLogLikNoIntercept x y b' ≤ logisticLogLikNoIntercept x y b

/-- Complete separation with intercept ([AlbertAnderson1984], [CandesSur2020, Section 1.1]):
there exists `(b₀, b)` with `y i * (b₀ + x i ⬝ᵥ b) > 0` for all `i`. Intended domain: `n ≥ 1`,
`y i ∈ {-1, 1}` (vacuously true when `n = 0`). -/
@[expose] def IsCompletelySeparated {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : Prop :=
  ∃ (b₀ : ℝ) (b : Fin p → ℝ), ∀ i : Fin n, 0 < y i * (b₀ + x i ⬝ᵥ b)

/-- Non-degenerate quasi-complete separation with intercept ([AlbertAnderson1984, Section 2.2],
[CandesSur2020, Section 1.1]): the data are not completely separated, and there exists `(b₀, b)`
with `y i * (b₀ + x i ⬝ᵥ b) ≥ 0` for all `i`, equality for some `i`, and strict inequality for
some `j`. -/
@[expose] def IsQuasiSeparated {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : Prop :=
  ¬ IsCompletelySeparated x y ∧
    ∃ (b₀ : ℝ) (b : Fin p → ℝ),
      (∀ i : Fin n, 0 ≤ y i * (b₀ + x i ⬝ᵥ b)) ∧
      (∃ i : Fin n, y i * (b₀ + x i ⬝ᵥ b) = 0) ∧
      (∃ j : Fin n, 0 < y j * (b₀ + x j ⬝ᵥ b))

/-- Data overlap with intercept ([CandesSur2020, Section 1.1]): every nonzero `(b₀, b)` has at
least one strictly negative signed margin `y i * (b₀ + x i ⬝ᵥ b) < 0`. -/
@[expose] def IsOverlap {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : Prop :=
  ∀ (b₀ : ℝ) (b : Fin p → ℝ), (b₀, b) ≠ (0, 0) → ∃ i : Fin n, y i * (b₀ + x i ⬝ᵥ b) < 0

/-- Data overlap without intercept: every nonzero `b` has `∃ i, y i * (x i ⬝ᵥ b) < 0`. -/
@[expose] def IsOverlapNoIntercept {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : Prop :=
  ∀ b : Fin p → ℝ, b ≠ 0 → ∃ i : Fin n, y i * (x i ⬝ᵥ b) < 0

private def signedDesignMap {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    (ℝ × (Fin p → ℝ)) →ₗ[ℝ] (Fin n → ℝ) where
  toFun θ i := y i * (θ.1 + x i ⬝ᵥ θ.2)
  map_add' θ₁ θ₂ := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, Pi.add_apply]
    ring
  map_smul' c θ := by
    ext i
    simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul, RingHom.id_apply,
      Pi.smul_apply]
    ring

private def signedDesignMapNoIntercept {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    (Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun b i := y i * (x i ⬝ᵥ b)
  map_add' b₁ b₂ := by
    ext i
    simp only [dotProduct_add, Pi.add_apply]
    ring
  map_smul' c b := by
    ext i
    simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
    ring

/-- Linear subspace of signed margin vectors `{i ↦ y i * (b₀ + x i ⬝ᵥ b) | b₀ ∈ ℝ, b ∈ ℝᵖ}`. -/
def signedDesignSpan {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range (signedDesignMap x y)

/-- Membership characterization for `signedDesignSpan`. -/
theorem mem_signedDesignSpan {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    {u : Fin n → ℝ} :
    u ∈ signedDesignSpan x y ↔ ∃ b₀ : ℝ, ∃ b : Fin p → ℝ, ∀ i : Fin n,
      y i * (b₀ + x i ⬝ᵥ b) = u i := by
  simp only [signedDesignSpan, LinearMap.mem_range, signedDesignMap, LinearMap.coe_mk,
    AddHom.coe_mk, Prod.exists, funext_iff]

/-- Linear subspace of signed margin vectors without intercept
`{i ↦ y i * (x i ⬝ᵥ b) | b ∈ ℝᵖ}`. -/
def signedDesignSpanNoIntercept {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range (signedDesignMapNoIntercept x y)

/-- Membership characterization for `signedDesignSpanNoIntercept`. -/
theorem mem_signedDesignSpanNoIntercept {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    {u : Fin n → ℝ} :
    u ∈ signedDesignSpanNoIntercept x y ↔ ∃ b : Fin p → ℝ, ∀ i : Fin n,
      y i * (x i ⬝ᵥ b) = u i := by
  simp only [signedDesignSpanNoIntercept, LinearMap.mem_range, signedDesignMapNoIntercept,
    LinearMap.coe_mk, AddHom.coe_mk, funext_iff]

end Definitions

section AlbertAnderson

private theorem span_inter_of_exists_min_logistic {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (T : E →ₗ[ℝ] (Fin n → ℝ))
    (hmin : ∃ b : E, ∀ b' : E,
      ∑ i : Fin n, logisticLoss (T b i) ≤ ∑ i : Fin n, logisticLoss (T b' i)) :
    (LinearMap.range T : Set (Fin n → ℝ)) ∩ nonnegOrthant n = {0} := by
  rcases hmin with ⟨b, hb⟩
  ext u
  simp only [mem_inter_iff, SetLike.mem_coe, LinearMap.mem_range, nonnegOrthant,
    mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨v, rfl⟩, hnn⟩
    by_contra hne
    have ⟨i₀, hi₀⟩ : ∃ i, T v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    have hpos : 0 < T v i₀ := lt_of_le_of_ne (hnn i₀) (Ne.symm hi₀)
    have hlt : ∑ i : Fin n, logisticLoss (T (b + v) i) < ∑ i : Fin n, logisticLoss (T b i) := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · rw [map_add, Pi.add_apply]
        exact strictAnti_logisticLoss.antitone (by linarith [hnn i])
      · rw [map_add, Pi.add_apply]
        exact strictAnti_logisticLoss (by linarith)
    exact hlt.not_ge (hb (b + v))
  · rintro rfl
    exact ⟨⟨0, map_zero T⟩, fun _ => le_rfl⟩

private theorem logistic_coercive_of_span_inter {n : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (hS0 : S ≠ ⊥) (hinter : (S : Set (Fin n → ℝ)) ∩ nonnegOrthant n = {0}) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ S, c * ‖u‖ ≤ ∑ i : Fin n, logisticLoss (u i) := by
  have hS_cl : IsClosed (S : Set (Fin n → ℝ)) := S.isClosed_of_finiteDimensional
  have ⟨u₁, hu₁S, hu₁ne⟩ : ∃ u ∈ S, u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hS0 (Submodule.eq_bot_iff S |>.mpr hall)
  let K : Set (Fin n → ℝ) := (S : Set (Fin n → ℝ)) ∩ Metric.sphere 0 1
  have hK_c : IsCompact K := (isCompact_sphere 0 1).inter_left hS_cl
  have hK_ne : K.Nonempty := by
    have hp : 0 < ‖u₁‖ := norm_pos_iff.mpr hu₁ne
    refine ⟨‖u₁‖⁻¹ • u₁, S.smul_mem _ hu₁S, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']
  let ψ : (Fin n → ℝ) → ℝ := fun u => ∑ i : Fin n, max (-u i) 0
  have hψ_cont : Continuous ψ :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).neg.max continuous_const
  obtain ⟨u₀, hu₀K, hu₀_min⟩ := hK_c.exists_isMinOn hK_ne hψ_cont.continuousOn
  refine ⟨ψ u₀, ?_, fun u hu => ?_⟩
  · have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      have h1 := mem_sphere_zero_iff_norm.mp hu₀K.2
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hnot : u₀ ∉ nonnegOrthant n := fun hnn => by
      have hmem : u₀ ∈ ({0} : Set (Fin n → ℝ)) := hinter ▸ ⟨hu₀K.1, hnn⟩
      exact hu₀_ne hmem
    simp only [nonnegOrthant, mem_ofPred_eq, not_forall, not_le] at hnot
    rcases hnot with ⟨i₀, hi₀⟩
    have hterm : 0 < max (-u₀ i₀) 0 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun i _ => le_max_right (-u₀ i) 0) (Finset.mem_univ i₀))
  · by_cases hu0 : u = 0
    · rw [hu0, norm_zero, mul_zero]
      exact Finset.sum_nonneg fun i _ => (logisticLoss_pos _).le
    · have hp : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hvK : ‖u‖⁻¹ • u ∈ K := ⟨S.smul_mem _ hu, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
          inv_mul_cancel₀ hp.ne']⟩
      have h2 : ψ (‖u‖⁻¹ • u) * ‖u‖ = ψ u := by
        dsimp only [ψ]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [max_mul_of_nonneg _ _ hp.le, zero_mul]
        congr 1
        field_simp [hp.ne']
      have h3 : ψ u₀ * ‖u‖ ≤ ψ u := h2 ▸ mul_le_mul_of_nonneg_right (hu₀_min hvK) hp.le
      exact h3.trans (Finset.sum_le_sum fun i _ => max_neg_zero_le_logisticLoss (u i))

private theorem exists_min_logistic_linearMap_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (T : E →ₗ[ℝ] (Fin n → ℝ)) :
    (∃ b : E, ∀ b' : E, ∑ i : Fin n, logisticLoss (T b i) ≤ ∑ i : Fin n, logisticLoss (T b' i)) ↔
      (LinearMap.range T : Set (Fin n → ℝ)) ∩ nonnegOrthant n = {0} := by
  refine ⟨span_inter_of_exists_min_logistic T, fun hinter => ?_⟩
  let Φ : (Fin n → ℝ) → ℝ := fun u => ∑ i : Fin n, logisticLoss (u i)
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun i _ => continuous_logisticLoss.comp (continuous_apply i)
  let S : Submodule ℝ (Fin n → ℝ) := LinearMap.range T
  by_cases hS0 : S = ⊥
  · refine ⟨0, fun b' => ?_⟩
    have h1 : T b' = 0 := Submodule.mem_bot ℝ |>.mp (hS0 ▸ ⟨b', rfl⟩)
    rw [map_zero, h1]
  · obtain ⟨c, hc_pos, hcoerc⟩ := logistic_coercive_of_span_inter S hS0 hinter
    let R : ℝ := Φ 0 / c + 1
    have hR_nn : 0 ≤ R := by
      have hΦ0 : 0 ≤ Φ 0 := Finset.sum_nonneg fun _ _ => (logisticLoss_pos _).le
      positivity
    let B : Set (Fin n → ℝ) := (S : Set (Fin n → ℝ)) ∩ Metric.closedBall 0 R
    have hB_c : IsCompact B :=
      (isCompact_closedBall 0 R).inter_left S.isClosed_of_finiteDimensional
    have hB_ne : B.Nonempty := ⟨0, S.zero_mem, mem_closedBall_zero_iff.mpr (by simpa using hR_nn)⟩
    obtain ⟨uStar, huStarB, huStar_min⟩ := hB_c.exists_isMinOn hB_ne hΦ_cont.continuousOn
    rcases huStarB.1 with ⟨bStar, rfl⟩
    refine ⟨bStar, fun b' => ?_⟩
    by_cases hle : ‖T b'‖ ≤ R
    · exact huStar_min ⟨⟨b', rfl⟩, mem_closedBall_zero_iff.mpr hle⟩
    · have hgt : R < ‖T b'‖ := not_le.mp hle
      have h0 : Φ (T bStar) ≤ Φ 0 :=
        huStar_min ⟨S.zero_mem, mem_closedBall_zero_iff.mpr (by simpa using hR_nn)⟩
      have h1 : Φ 0 < c * ‖T b'‖ := by
        have hcR : c * R = Φ 0 + c := by
          dsimp only [R]
          field_simp [hc_pos.ne']
        nlinarith
      exact h0.trans (h1.le.trans (hcoerc (T b') ⟨b', rfl⟩))

private theorem overlap_of_unique_min_logistic {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (T : E →ₗ[ℝ] (Fin n → ℝ))
    (huniq : ∃! b : E, ∀ b' : E,
      ∑ i : Fin n, logisticLoss (T b i) ≤ ∑ i : Fin n, logisticLoss (T b' i)) :
    ∀ b : E, b ≠ 0 → ∃ i : Fin n, T b i < 0 := by
  let L : E → ℝ := fun b => ∑ i : Fin n, logisticLoss (T b i)
  rcases huniq with ⟨b₀, hb₀, hu⟩
  intro b hb_ne
  by_contra hall
  push Not at hall
  have hinter := (exists_min_logistic_linearMap_iff T).mp ⟨b₀, hb₀⟩
  have hmem : T b ∈ ({0} : Set (Fin n → ℝ)) := hinter ▸ ⟨⟨b, rfl⟩, hall⟩
  have hTb0 : T b = 0 := hmem
  have hb1 : ∀ b' : E, L (b₀ + b) ≤ L b' := fun b' => by
    have hEq : L (b₀ + b) = L b₀ := by
      dsimp only [L]
      rw [map_add, hTb0, add_zero]
    rw [hEq]
    exact hb₀ b'
  exact hb_ne (add_left_cancel ((hu (b₀ + b) hb1).trans (add_zero b₀).symm))

private theorem unique_min_logistic_linearMap_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (T : E →ₗ[ℝ] (Fin n → ℝ)) :
    (∃! b : E, ∀ b' : E,
      ∑ i : Fin n, logisticLoss (T b i) ≤ ∑ i : Fin n, logisticLoss (T b' i)) ↔
      ∀ b : E, b ≠ 0 → ∃ i : Fin n, T b i < 0 := by
  refine ⟨overlap_of_unique_min_logistic T, fun hov => ?_⟩
  let L : E → ℝ := fun b => ∑ i : Fin n, logisticLoss (T b i)
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    by_contra hne
    obtain ⟨i, hi⟩ := hov b hne
    rw [hb] at hi
    exact lt_irrefl 0 hi
  have hinter : (LinearMap.range T : Set (Fin n → ℝ)) ∩ nonnegOrthant n = {0} := by
    ext u
    simp only [mem_inter_iff, SetLike.mem_coe, LinearMap.mem_range, nonnegOrthant,
      mem_ofPred_eq, mem_singleton_iff]
    refine ⟨?_, fun h => h ▸ ⟨⟨0, map_zero T⟩, fun _ => le_rfl⟩⟩
    rintro ⟨⟨b, rfl⟩, hnn⟩
    by_cases hb : b = 0
    · rw [hb, map_zero]
    · obtain ⟨i, hi⟩ := hov b hb
      exact absurd (hnn i) (not_le.mpr hi)
  obtain ⟨b₀, hb₀⟩ := (exists_min_logistic_linearMap_iff T).mpr hinter
  refine ⟨b₀, hb₀, fun b₁ hb₁ => ?_⟩
  by_contra hne
  have ⟨i₀, hi₀⟩ : ∃ i, T b₁ i ≠ T b₀ i := by
    by_contra hall
    push Not at hall
    exact hne (hinj (funext hall))
  let bm : E := (1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • b₀
  have hmid (i : Fin n) : T bm i = (1 / 2 : ℝ) * T b₁ i + (1 / 2 : ℝ) * T b₀ i := by
    simp [bm, map_add, map_smul]
  have hlt : L bm < (1 / 2 : ℝ) * L b₁ + (1 / 2 : ℝ) * L b₀ := by
    have hrhs : (1 / 2 : ℝ) * L b₁ + (1 / 2 : ℝ) * L b₀ =
        ∑ i : Fin n, ((1 / 2 : ℝ) * logisticLoss (T b₁ i) +
          (1 / 2 : ℝ) * logisticLoss (T b₀ i)) := by
      simp only [L, Finset.mul_sum, Finset.sum_add_distrib]
    rw [hrhs]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [hmid i]
      simpa [smul_eq_mul] using strictConvexOn_logisticLoss.convexOn.2
        (mem_univ (T b₁ i)) (mem_univ (T b₀ i))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by norm_num)
    · rw [hmid i₀]
      simpa [smul_eq_mul] using strictConvexOn_logisticLoss.2
        (mem_univ (T b₁ i₀)) (mem_univ (T b₀ i₀)) hi₀
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num)
  linarith [hb₀ bm, hb₁ b₀]

/-- **Albert–Anderson (1984) exact existence theorem (with intercept):** for every finite dataset
`(x, y)` (including rank-deficient designs), a logistic MLE exists iff
`signedDesignSpan x y ∩ nonnegOrthant n = {0}` ([AlbertAnderson1984],
[CandesSur2020, Section 1.1]). -/
theorem hasLogisticMLE_iff_span_inter {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    HasLogisticMLE x y ↔
      (signedDesignSpan x y : Set (Fin n → ℝ)) ∩ nonnegOrthant n = {0} := by
  have hiff : HasLogisticMLE x y ↔
      ∃ θ, ∀ θ', ∑ i, logisticLoss (signedDesignMap x y θ i) ≤
        ∑ i, logisticLoss (signedDesignMap x y θ' i) := by
    simp only [HasLogisticMLE, logisticLogLik, logisticNegLogLik, neg_le_neg_iff,
      signedDesignMap, LinearMap.coe_mk, AddHom.coe_mk]
  exact hiff.trans (exists_min_logistic_linearMap_iff (signedDesignMap x y))

/-- Non-existence form of Albert–Anderson (with intercept): no MLE exists iff some `(b₀, b)` has
all signed margins `≥ 0` and at least one signed margin `> 0`. -/
theorem not_hasLogisticMLE_iff {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    ¬ HasLogisticMLE x y ↔
      ∃ (b₀ : ℝ) (b : Fin p → ℝ),
        (∀ i : Fin n, 0 ≤ y i * (b₀ + x i ⬝ᵥ b)) ∧
        (∃ i : Fin n, 0 < y i * (b₀ + x i ⬝ᵥ b)) := by
  rw [hasLogisticMLE_iff_span_inter]
  constructor
  · intro hne
    have h0 : (0 : Fin n → ℝ) ∈ (signedDesignSpan x y : Set (Fin n → ℝ)) ∩ nonnegOrthant n :=
      ⟨(signedDesignSpan x y).zero_mem, fun _ => le_rfl⟩
    have ⟨u, hu, hu0⟩ : ∃ u ∈ (signedDesignSpan x y : Set (Fin n → ℝ)) ∩ nonnegOrthant n,
        u ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Set.eq_singleton_iff_unique_mem.mpr ⟨h0, hall⟩)
    rcases hu.1 with ⟨⟨b₀, b⟩, rfl⟩
    refine ⟨b₀, b, hu.2, ?_⟩
    by_contra hnp
    push Not at hnp
    exact hu0 (funext fun i => le_antisymm (hnp i) (hu.2 i))
  · rintro ⟨b₀, b, hnn, i₀, hpos⟩ heq
    let u : Fin n → ℝ := fun i => y i * (b₀ + x i ⬝ᵥ b)
    have hmem : u ∈ (signedDesignSpan x y : Set (Fin n → ℝ)) ∩ nonnegOrthant n :=
      ⟨⟨(b₀, b), rfl⟩, hnn⟩
    rw [heq, mem_singleton_iff] at hmem
    have hi := congrFun hmem i₀
    simp only [u, Pi.zero_apply] at hi
    linarith

/-- **Albert–Anderson (1984) unique-MLE theorem (with intercept):** a unique logistic MLE exists
iff the data overlap ([AlbertAnderson1984], [CandesSur2020, Section 1.1]). -/
theorem hasUniqueLogisticMLE_iff_isOverlap {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    HasUniqueLogisticMLE x y ↔ IsOverlap x y := by
  have hiff : HasUniqueLogisticMLE x y ↔
      ∃! θ, ∀ θ', ∑ i, logisticLoss (signedDesignMap x y θ i) ≤
        ∑ i, logisticLoss (signedDesignMap x y θ' i) := by
    simp only [HasUniqueLogisticMLE, logisticLogLik, logisticNegLogLik, neg_le_neg_iff,
      signedDesignMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hiff, unique_min_logistic_linearMap_iff]
  exact ⟨fun h b₀ b hne => h (b₀, b) hne, fun h ⟨b₀, b⟩ hne => h b₀ b hne⟩

/-- Under overlap, `logisticLogLik` is strictly concave on `ℝ × ℝᵖ`. -/
theorem strictConcaveOn_logisticLogLik_of_isOverlap {n p : ℕ} {x : Fin n → Fin p → ℝ}
    {y : Fin n → ℝ} (hov : IsOverlap x y) :
    StrictConcaveOn ℝ univ (fun θ : ℝ × (Fin p → ℝ) => logisticLogLik x y θ.1 θ.2) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ hne a b ha hb hab => ?_⟩
  have hdiff : (θ₁.1 - θ₂.1, θ₁.2 - θ₂.2) ≠ (0, 0) := fun h => by
    apply hne
    ext
    · exact sub_eq_zero.mp (congrArg Prod.fst h)
    · exact congrFun (sub_eq_zero.mp (congrArg Prod.snd h)) _
  obtain ⟨i₀, hi₀⟩ := hov (θ₁.1 - θ₂.1) (θ₁.2 - θ₂.2) hdiff
  have hmne : y i₀ * (θ₁.1 + x i₀ ⬝ᵥ θ₁.2) ≠ y i₀ * (θ₂.1 + x i₀ ⬝ᵥ θ₂.2) := by
    intro heq
    have hz : y i₀ * (θ₁.1 - θ₂.1 + x i₀ ⬝ᵥ (θ₁.2 - θ₂.2)) = 0 := by
      rw [dotProduct_sub]
      linarith
    linarith
  have hlt : logisticNegLogLik x y (a • θ₁ + b • θ₂).1 (a • θ₁ + b • θ₂).2 <
      a * logisticNegLogLik x y θ₁.1 θ₁.2 + b * logisticNegLogLik x y θ₂.1 θ₂.2 := by
    simp only [logisticNegLogLik, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hlin (i : Fin n) :
        y i * ((a • θ₁ + b • θ₂).1 + x i ⬝ᵥ (a • θ₁ + b • θ₂).2) =
          a * (y i * (θ₁.1 + x i ⬝ᵥ θ₁.2)) + b * (y i * (θ₂.1 + x i ⬝ᵥ θ₂.2)) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        dotProduct_add, dotProduct_smul]
      ring
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [hlin i]
      simpa [smul_eq_mul] using strictConvexOn_logisticLoss.convexOn.2
        (mem_univ _) (mem_univ _) ha.le hb.le hab
    · rw [hlin i₀]
      simpa [smul_eq_mul] using strictConvexOn_logisticLoss.2
        (mem_univ _) (mem_univ _) hmne ha hb hab
  simp only [logisticLogLik, smul_eq_mul]
  linarith

/-- For `n ≥ 1`, no logistic MLE (with intercept) exists iff the dataset is either completely
separated or (non-degenerately) quasi-completely separated ([AlbertAnderson1984],
[CandesSur2020, Section 1.1]). -/
theorem not_hasLogisticMLE_iff_separated {n p : ℕ} (hn : 0 < n)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    ¬ HasLogisticMLE x y ↔ IsCompletelySeparated x y ∨ IsQuasiSeparated x y := by
  constructor
  · intro hno
    by_cases hc : IsCompletelySeparated x y
    · exact Or.inl hc
    · obtain ⟨b₀, b, hnn, hpos⟩ := (not_hasLogisticMLE_iff x y).mp hno
      refine Or.inr ⟨hc, b₀, b, hnn, ?_, hpos⟩
      by_contra hnz
      push Not at hnz
      exact hc ⟨b₀, b, fun i => lt_of_le_of_ne (hnn i) (Ne.symm (hnz i))⟩
  · rintro (⟨b₀, b, hpos⟩ | ⟨_, b₀, b, hnn, _, hpos⟩)
    · exact (not_hasLogisticMLE_iff x y).mpr
        ⟨b₀, b, fun i => (hpos i).le, ⟨0, hn⟩, hpos ⟨0, hn⟩⟩
    · exact (not_hasLogisticMLE_iff x y).mpr ⟨b₀, b, hnn, hpos⟩

/-- When the augmented design `[1, X]` has full column rank and all `y i ≠ 0`, existence of an
MLE is equivalent to overlap (and hence to uniqueness of the MLE). -/
theorem hasLogisticMLE_iff_isOverlap_of_fullRank {n p : ℕ} {x : Fin n → Fin p → ℝ}
    {y : Fin n → ℝ} (hy : ∀ i, y i ≠ 0)
    (hrank : ∀ (b₀ : ℝ) (b : Fin p → ℝ), (∀ i, b₀ + x i ⬝ᵥ b = 0) → b₀ = 0 ∧ b = 0) :
    HasLogisticMLE x y ↔ IsOverlap x y := by
  constructor
  · intro hmle b₀ b hne
    by_contra hall
    push Not at hall
    have hnot : ¬ ∃ i, 0 < y i * (b₀ + x i ⬝ᵥ b) := fun hpos =>
      (not_hasLogisticMLE_iff x y).mpr ⟨b₀, b, hall, hpos⟩ hmle
    push Not at hnot
    have hz : ∀ i, b₀ + x i ⬝ᵥ b = 0 := fun i =>
      (mul_eq_zero.mp (le_antisymm (hnot i) (hall i))).resolve_left (hy i)
    obtain ⟨rfl, rfl⟩ := hrank b₀ b hz
    exact hne rfl
  · intro hov
    exact ((hasUniqueLogisticMLE_iff_isOverlap x y).mpr hov).exists

/-- **Albert–Anderson (1984) exact existence theorem (without intercept):** an MLE exists iff
`signedDesignSpanNoIntercept x y ∩ nonnegOrthant n = {0}`. -/
theorem hasLogisticMLENoIntercept_iff_span_inter {n p : ℕ}
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    HasLogisticMLENoIntercept x y ↔
      (signedDesignSpanNoIntercept x y : Set (Fin n → ℝ)) ∩ nonnegOrthant n = {0} := by
  have hiff : HasLogisticMLENoIntercept x y ↔
      ∃ b, ∀ b', ∑ i, logisticLoss (signedDesignMapNoIntercept x y b i) ≤
        ∑ i, logisticLoss (signedDesignMapNoIntercept x y b' i) := by
    simp only [HasLogisticMLENoIntercept, logisticLogLikNoIntercept, logisticNegLogLikNoIntercept,
      neg_le_neg_iff, signedDesignMapNoIntercept, LinearMap.coe_mk, AddHom.coe_mk]
  exact hiff.trans (exists_min_logistic_linearMap_iff (signedDesignMapNoIntercept x y))

/-- **Albert–Anderson (1984) unique-MLE theorem (without intercept):** a unique MLE exists iff
the data overlap without intercept. -/
theorem hasUniqueLogisticMLENoIntercept_iff_isOverlap {n p : ℕ}
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    HasUniqueLogisticMLENoIntercept x y ↔ IsOverlapNoIntercept x y := by
  have hiff : HasUniqueLogisticMLENoIntercept x y ↔
      ∃! b, ∀ b', ∑ i, logisticLoss (signedDesignMapNoIntercept x y b i) ≤
        ∑ i, logisticLoss (signedDesignMapNoIntercept x y b' i) := by
    simp only [HasUniqueLogisticMLENoIntercept, logisticLogLikNoIntercept,
      logisticNegLogLikNoIntercept, neg_le_neg_iff, signedDesignMapNoIntercept,
      LinearMap.coe_mk, AddHom.coe_mk]
  exact hiff.trans (unique_min_logistic_linearMap_iff (signedDesignMapNoIntercept x y))

end AlbertAnderson

section KonisLP

/-- Feasible polytope of the Konis (2007) separation LP ([Konis2007],
[CandesSur2020, Section 2.4]):
`{(b₀, b) ∈ [-1, 1] × [-1, 1]ᵖ | ∀ i, y i * (b₀ + x i ⬝ᵥ b) ≥ 0}`. -/
@[expose] def konisFeasible {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    Set (ℝ × (Fin p → ℝ)) :=
  {θ | (∀ i : Fin n, 0 ≤ y i * (θ.1 + x i ⬝ᵥ θ.2)) ∧
    θ.1 ∈ Icc (-1 : ℝ) 1 ∧ ∀ j : Fin p, θ.2 j ∈ Icc (-1 : ℝ) 1}

/-- Optimal value of the Konis (2007) separation LP ([Konis2007], [CandesSur2020, Section 2.4]):
`sup_{(b₀, b) ∈ konisFeasible x y} ∑ i, y i * (b₀ + x i ⬝ᵥ b)`.
Always finite and attained because `konisFeasible x y` is nonempty and compact. -/
def konisLPValue {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : ℝ :=
  sSup ((fun θ : ℝ × (Fin p → ℝ) => ∑ i : Fin n, y i * (θ.1 + x i ⬝ᵥ θ.2)) ''
    konisFeasible x y)

/-- Defining equation for `konisLPValue`. -/
theorem konisLPValue_def {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    konisLPValue x y =
      sSup ((fun θ : ℝ × (Fin p → ℝ) => ∑ i : Fin n, y i * (θ.1 + x i ⬝ᵥ θ.2)) ''
        konisFeasible x y) := by
  rfl

/-- `konisFeasible x y` is compact. -/
theorem isCompact_konisFeasible {n p : ℕ} (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    IsCompact (konisFeasible x y) := by
  let box : Set (ℝ × (Fin p → ℝ)) :=
    Icc (-1 : ℝ) 1 ×ˢ Set.univ.pi (fun _ : Fin p => Icc (-1 : ℝ) 1)
  have hbox : IsCompact box := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hcl : IsClosed (konisFeasible x y) := by
    have heq : konisFeasible x y =
        (⋂ i : Fin n, {θ : ℝ × (Fin p → ℝ) | 0 ≤ y i * (θ.1 + x i ⬝ᵥ θ.2)}) ∩ box := by
      ext θ
      simp only [konisFeasible, box, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_prod,
        Set.mem_pi, mem_univ, forall_true_left]
    rw [heq]
    refine (isClosed_iInter fun i => isClosed_le continuous_const ?_).inter hbox.isClosed
    simp only [dotProduct]
    fun_prop
  exact hbox.of_isClosed_subset hcl fun θ hθ => ⟨hθ.2.1, fun j _ => hθ.2.2 j⟩

/-- The Konis LP always attains its maximum on `konisFeasible x y`. -/
theorem exists_mem_konisFeasible_eq_konisLPValue {n p : ℕ}
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    ∃ θ ∈ konisFeasible x y,
      (∑ i : Fin n, y i * (θ.1 + x i ⬝ᵥ θ.2) = konisLPValue x y) ∧
      ∀ θ' ∈ konisFeasible x y, ∑ i : Fin n, y i * (θ'.1 + x i ⬝ᵥ θ'.2) ≤ konisLPValue x y := by
  let f : ℝ × (Fin p → ℝ) → ℝ := fun θ => ∑ i : Fin n, y i * (θ.1 + x i ⬝ᵥ θ.2)
  have hf : Continuous f := by
    dsimp only [f]
    simp only [dotProduct]
    fun_prop
  have hne : (konisFeasible x y).Nonempty :=
    ⟨(0, 0), fun _ => by simp, by norm_num, fun _ => by norm_num⟩
  obtain ⟨θ, hθ, hmax⟩ := (isCompact_konisFeasible x y).exists_isMaxOn hne hf.continuousOn
  have heq : f θ = konisLPValue x y := le_antisymm
    (le_csSup ((isCompact_konisFeasible x y).image_of_continuousOn hf.continuousOn).bddAbove
      ⟨θ, hθ, rfl⟩)
    (csSup_le (hne.image f) (by
      rintro _ ⟨θ', hθ', rfl⟩
      exact hmax hθ'))
  exact ⟨θ, hθ, heq, fun θ' hθ' => heq ▸ hmax hθ'⟩

private theorem konisFeasible_unit_smul {n p : ℕ} {x : Fin n → Fin p → ℝ} {y : Fin n → ℝ}
    {θ : ℝ × (Fin p → ℝ)} (hθ_ne : θ ≠ 0)
    (hnn : ∀ i : Fin n, 0 ≤ y i * (θ.1 + x i ⬝ᵥ θ.2)) :
    (‖θ‖⁻¹ • θ) ∈ konisFeasible x y := by
  have hr : 0 < ‖θ‖ := norm_pos_iff.mpr hθ_ne
  have hnorm : ‖‖θ‖⁻¹ • θ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  refine ⟨fun i => ?_, ?_, fun j => ?_⟩
  · have hm : y i * ((‖θ‖⁻¹ • θ).1 + x i ⬝ᵥ (‖θ‖⁻¹ • θ).2) =
        ‖θ‖⁻¹ * (y i * (θ.1 + x i ⬝ᵥ θ.2)) := by
      simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
      ring
    rw [hm]
    exact mul_nonneg (inv_nonneg.mpr hr.le) (hnn i)
  · have h1 : |(‖θ‖⁻¹ • θ).1| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_fst_le (‖θ‖⁻¹ • θ)).trans_eq hnorm
    exact abs_le.mp h1
  · have h2 : |(‖θ‖⁻¹ • θ).2 j| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (‖θ‖⁻¹ • θ).2 j).trans ((norm_snd_le (‖θ‖⁻¹ • θ)).trans_eq hnorm)
    exact abs_le.mp h2

/-- **Konis (2007) LP characterization:** no logistic MLE exists iff `konisLPValue x y > 0`
([Konis2007], [CandesSur2020, Section 2.4]). -/
theorem not_hasLogisticMLE_iff_konisLPValue_pos {n p : ℕ}
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    ¬ HasLogisticMLE x y ↔ 0 < konisLPValue x y := by
  rw [not_hasLogisticMLE_iff]
  let f : ℝ × (Fin p → ℝ) → ℝ := fun θ => ∑ i : Fin n, y i * (θ.1 + x i ⬝ᵥ θ.2)
  have hf : Continuous f := by
    dsimp only [f]
    simp only [dotProduct]
    fun_prop
  have hba : BddAbove (f '' konisFeasible x y) :=
    ((isCompact_konisFeasible x y).image_of_continuousOn hf.continuousOn).bddAbove
  constructor
  · rintro ⟨b₀, b, hnn, i₀, hpos⟩
    let θ : ℝ × (Fin p → ℝ) := (b₀, b)
    have hθ_ne : θ ≠ 0 := by
      intro hz
      have hb0 : b₀ = 0 := congrArg Prod.fst hz
      have hb : b = 0 := congrArg Prod.snd hz
      simp [hb0, hb] at hpos
    have hr : 0 < ‖θ‖ := norm_pos_iff.mpr hθ_ne
    have hθ'_feas : (‖θ‖⁻¹ • θ) ∈ konisFeasible x y := konisFeasible_unit_smul hθ_ne hnn
    have hi₀ : 0 < y i₀ * ((‖θ‖⁻¹ • θ).1 + x i₀ ⬝ᵥ (‖θ‖⁻¹ • θ).2) := by
      have hm : y i₀ * ((‖θ‖⁻¹ • θ).1 + x i₀ ⬝ᵥ (‖θ‖⁻¹ • θ).2) =
          ‖θ‖⁻¹ * (y i₀ * (b₀ + x i₀ ⬝ᵥ b)) := by
        simp only [θ, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
        ring
      rw [hm]
      exact mul_pos (inv_pos.mpr hr) hpos
    have hfp : 0 < f (‖θ‖⁻¹ • θ) :=
      lt_of_lt_of_le hi₀ (Finset.single_le_sum (fun i _ => hθ'_feas.1 i) (Finset.mem_univ i₀))
    exact lt_of_lt_of_le hfp (le_csSup hba ⟨‖θ‖⁻¹ • θ, hθ'_feas, rfl⟩)
  · intro hpos
    obtain ⟨⟨b₀, b⟩, hfeas, heq, _⟩ := exists_mem_konisFeasible_eq_konisLPValue x y
    refine ⟨b₀, b, hfeas.1, ?_⟩
    by_contra hall
    push Not at hall
    have hle : ∑ i : Fin n, y i * (b₀ + x i ⬝ᵥ b) ≤ 0 := Finset.sum_nonpos fun i _ => hall i
    linarith

/-- Equivalent existence form of the Konis LP: a logistic MLE exists iff `konisLPValue x y = 0`
([Konis2007], [CandesSur2020, Section 2.4]). -/
theorem hasLogisticMLE_iff_konisLPValue_eq_zero {n p : ℕ}
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    HasLogisticMLE x y ↔ konisLPValue x y = 0 := by
  have hnn : 0 ≤ konisLPValue x y := by
    obtain ⟨θ, hθ, heq, _⟩ := exists_mem_konisFeasible_eq_konisLPValue x y
    rw [← heq]
    exact Finset.sum_nonneg fun i _ => hθ.1 i
  have h := not_iff_not.mpr (not_hasLogisticMLE_iff_konisLPValue_pos x y)
  rw [not_not, not_lt] at h
  exact h.trans ⟨fun hle => le_antisymm hle hnn, fun heq => heq.le⟩

end KonisLP

/-- Concrete non-vacuity check: with `n = 2`, `p = 0`, balanced labels `y = ![1, -1]` yield a
unique logistic MLE with `konisLPValue = 0`, whereas identical labels `y = ![1, 1]` are
completely separated and admit no MLE. -/
example :
    HasUniqueLogisticMLE (fun (_ : Fin 2) => (Fin.elim0 : Fin 0 → ℝ)) ![1, -1] ∧
      konisLPValue (fun (_ : Fin 2) => (Fin.elim0 : Fin 0 → ℝ)) ![1, -1] = 0 ∧
      IsCompletelySeparated (fun (_ : Fin 2) => (Fin.elim0 : Fin 0 → ℝ)) ![1, 1] ∧
      ¬ HasLogisticMLE (fun (_ : Fin 2) => (Fin.elim0 : Fin 0 → ℝ)) ![1, 1] := by
  have hov : IsOverlap (fun (_ : Fin 2) => (Fin.elim0 : Fin 0 → ℝ)) ![1, -1] := by
    intro b₀ b hne
    have hb0 : b₀ ≠ 0 := fun h => hne (Prod.ext h (funext fun i => i.elim0))
    rcases lt_or_gt_of_ne hb0 with hlt | hgt
    · exact ⟨0, by simp [hlt]⟩
    · exact ⟨1, by simp [hgt]⟩
  have huniq := (hasUniqueLogisticMLE_iff_isOverlap _ _).mpr hov
  have hex : HasLogisticMLE (fun (_ : Fin 2) => (Fin.elim0 : Fin 0 → ℝ)) ![1, -1] := by
    rcases huniq with ⟨θ, hθ, _⟩
    exact ⟨θ, hθ⟩
  have hsep : IsCompletelySeparated (fun (_ : Fin 2) => (Fin.elim0 : Fin 0 → ℝ)) ![1, 1] :=
    ⟨1, 0, fun i => match i with
      | 0 => by simp
      | 1 => by simp⟩
  have hno : ¬ HasLogisticMLE (fun (_ : Fin 2) => (Fin.elim0 : Fin 0 → ℝ)) ![1, 1] :=
    (not_hasLogisticMLE_iff_separated (by omega) _ _).mpr (Or.inl hsep)
  exact ⟨huniq, (hasLogisticMLE_iff_konisLPValue_eq_zero _ _).mp hex, hsep, hno⟩

end Cslib.MachineLearning.LogisticRegression

end
