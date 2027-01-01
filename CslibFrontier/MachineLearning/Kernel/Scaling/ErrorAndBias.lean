/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Kernel.Scaling.Basic
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Predicted error formulas, spectral bias, and task-model alignment for kernel ridge regression

Upper layer built on `CslibFrontier.MachineLearning.Kernel.Scaling.Basic`, formalizing the
finite-mode analytical predicted error formulas, training-error bounds, Simon–CBP dictionary,
spectral bias ordering, and task-model alignment from:

* **Canatar, Bordelon, and Pehlevan (2021)** [CanatarBordelonPehlevan2021], Eqs. (4)–(6) and
  Methods: predicted excess generalization error `E_g`, modewise errors `E_ρ`, bias monotonicity
  in sample count `P`, spectral bias ordering (`η_{ρ'} < η_ρ → E_ρ < E_{ρ'}`), and task-model
  alignment via Abel summation by parts on the cumulative target power `C(ρ)`.
* **Simon, Dickens, Karkada, and DeWeese (2023)** [SimonDickensKarkadaDeWeese2023], Section 4.1
  (Eqs. (9)–(12)): predicted test bias `B`, test MSE `e`, variance `V`, and noisy-label training
  MSE `e_tr`, exact risk identities (`B = e / e_0`, `V = ((e_0 - 1) / e_0) * e`,
  `e_tr = (δ / κ_CBP)² * e`), training-error bounds (`0 ≤ e_tr ≤ e` and ridgeless `e_tr = 0`),
  and exact equivalence with Canatar–Bordelon–Pehlevan (`e(b) - σ² = E_g` for `b_i = √(η_i) w̄_i`).

**Scope:** All results in this module are unconditional finite-mode analytical theorems about the
deterministic fixed-point error formulas; they do not make claims about the empirical or expected
risk of a random-sample trained KRR estimator, and no replica trick or Gaussian-universality
hypothesis is assumed.

## Main definitions

* `Cslib.MachineLearning.Kernel.Scaling.eigenBias`,
  `Cslib.MachineLearning.Kernel.Scaling.eigenTestMSE`,
  `Cslib.MachineLearning.Kernel.Scaling.eigenVar`,
  `Cslib.MachineLearning.Kernel.Scaling.eigenTrainMSE`: Simon et al.'s predicted risk quantities.
* `Cslib.MachineLearning.Kernel.Scaling.cbpGenErr`,
  `Cslib.MachineLearning.Kernel.Scaling.cbpModeErr`,
  `Cslib.MachineLearning.Kernel.Scaling.cbpBias`,
  `Cslib.MachineLearning.Kernel.Scaling.cbpVar`,
  `Cslib.MachineLearning.Kernel.Scaling.cbpCumPower`: Canatar–Bordelon–Pehlevan's predicted excess
  generalization error, mode errors, bias/variance, and cumulative target power.

## Main results

* `Cslib.MachineLearning.Kernel.Scaling.eigenlearning_identities`,
  `Cslib.MachineLearning.Kernel.Scaling.cbpGenErr_eq_eigenTestMSE_sub_sq`,
  `Cslib.MachineLearning.Kernel.Scaling.eigenTrainMSE_bounds`: exact risk identities, training
  MSE bounds, and Simon ↔ Canatar–Bordelon–Pehlevan dictionary.
* `Cslib.MachineLearning.Kernel.Scaling.cbpModeErr_lt_of_eig_gt`,
  `Cslib.MachineLearning.Kernel.Scaling.cbpBias_anti_P`,
  `Cslib.MachineLearning.Kernel.Scaling.cbpGenErr_norm_le_of_cumPower_ge`,
  `Cslib.MachineLearning.Kernel.Scaling.cbpGenErr_norm_lt_of_cumPower_gt`: spectral bias,
  bias monotonicity, and task-model alignment ([CanatarBordelonPehlevan2021, Eqs. (5)–(6)]).

## References

* [A. Canatar, B. Bordelon, C. Pehlevan, *Spectral bias and task-model alignment explain
  generalization in kernel regression and infinitely wide neural
  networks*][CanatarBordelonPehlevan2021], Eqs. (4)–(6) and Methods.
* [J. B. Simon, M. Dickens, D. Karkada, M. R. DeWeese, *The Eigenlearning Framework: A
  Conservation Law Perspective on Kernel Regression and Wide Neural
  Networks*][SimonDickensKarkadaDeWeese2023], Section 4.1 (Eqs. (9)–(12)).
-/

public noncomputable section

open scoped BigOperators

namespace Cslib.MachineLearning.Kernel.Scaling

/-! ### Predicted risk and generalization-error definitions -/

section ErrorDefinitions

/-- Predicted test-MSE bias `B(v) = ∑_i (1 - L_i)² v_i² + σ²` (including test-label noise
variance `σ²`; [SimonDickensKarkadaDeWeese2023, Section 4.1, Eq. (10)]). -/
def eigenBias {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) (v : Fin M → ℝ) (σ : ℝ) : ℝ :=
  (∑ i : Fin M, (1 - eigenModeLrn lam δ n i) ^ 2 * (v i) ^ 2) + σ ^ 2

/-- Defining equation of `eigenBias`. -/
theorem eigenBias_def {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) (v : Fin M → ℝ) (σ : ℝ) :
    eigenBias lam δ n v σ =
      (∑ i : Fin M, (1 - eigenModeLrn lam δ n i) ^ 2 * (v i) ^ 2) + σ ^ 2 := by
  rw [eigenBias]

/-- Predicted total test MSE `e(v) = e_0 * B(v)` (including test-label noise variance `σ²`;
[SimonDickensKarkadaDeWeese2023, Section 4.1, Eq. (9)]). -/
def eigenTestMSE {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) (v : Fin M → ℝ) (σ : ℝ) : ℝ :=
  eigenOverfit lam δ n * eigenBias lam δ n v σ

/-- Defining equation of `eigenTestMSE`. -/
theorem eigenTestMSE_def {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) (v : Fin M → ℝ) (σ : ℝ) :
    eigenTestMSE lam δ n v σ = eigenOverfit lam δ n * eigenBias lam δ n v σ := by
  rw [eigenTestMSE]

/-- Predicted test-MSE variance `V(v) = e(v) - B(v)`
([SimonDickensKarkadaDeWeese2023, Section 4.1, Eq. (11)]). -/
def eigenVar {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) (v : Fin M → ℝ) (σ : ℝ) : ℝ :=
  eigenTestMSE lam δ n v σ - eigenBias lam δ n v σ

/-- Defining equation of `eigenVar`. -/
theorem eigenVar_def {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) (v : Fin M → ℝ) (σ : ℝ) :
    eigenVar lam δ n v σ = eigenTestMSE lam δ n v σ - eigenBias lam δ n v σ := by
  rw [eigenVar]

/-- Predicted noisy-label training MSE `e_tr(v) = (δ / (n * κ))² * e(v)`
([SimonDickensKarkadaDeWeese2023, Section 4.1, Eq. (12)]). -/
def eigenTrainMSE {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) (v : Fin M → ℝ) (σ : ℝ) : ℝ :=
  (δ / (n * eigenKappa lam δ n)) ^ 2 * eigenTestMSE lam δ n v σ

/-- Defining equation of `eigenTrainMSE`. -/
theorem eigenTrainMSE_def {M : ℕ} (lam : Fin M → ℝ) (δ n : ℝ) (v : Fin M → ℝ) (σ : ℝ) :
    eigenTrainMSE lam δ n v σ =
      (δ / (n * eigenKappa lam δ n)) ^ 2 * eigenTestMSE lam δ n v σ := by
  rw [eigenTrainMSE]

/-- Predicted excess generalization error
`E_g = (1 - γ)⁻¹ ∑_ρ η_ρ / (κ_CBP + P η_ρ)² * (κ_CBP² w̄_ρ² + σ² P η_ρ)`
([CanatarBordelonPehlevan2021, Eq. (4)]). -/
def cbpGenErr {M : ℕ} (η : Fin M → ℝ) (reg P : ℝ) (wbar : Fin M → ℝ) (σ : ℝ) : ℝ :=
  let κ := cbpKappa η reg P
  (1 / (1 - cbpGamma η reg P)) *
    ∑ ρ : Fin M, η ρ / (κ + P * η ρ) ^ 2 * (κ ^ 2 * (wbar ρ) ^ 2 + σ ^ 2 * P * η ρ)

/-- Defining equation of `cbpGenErr`. -/
theorem cbpGenErr_def {M : ℕ} (η : Fin M → ℝ) (reg P : ℝ) (wbar : Fin M → ℝ) (σ : ℝ) :
    cbpGenErr η reg P wbar σ =
      (1 / (1 - cbpGamma η reg P)) *
        ∑ ρ : Fin M,
          η ρ / (cbpKappa η reg P + P * η ρ) ^ 2 *
            (cbpKappa η reg P ^ 2 * (wbar ρ) ^ 2 + σ ^ 2 * P * η ρ) := by
  rw [cbpGenErr]

/-- Normalized mode error `E_ρ = (1 - γ)⁻¹ * κ_CBP² / (κ_CBP + P η_ρ)²`
([CanatarBordelonPehlevan2021, Eq. (5) and Methods]). -/
def cbpModeErr {M : ℕ} (η : Fin M → ℝ) (reg P : ℝ) (ρ : Fin M) : ℝ :=
  let κ := cbpKappa η reg P
  (1 / (1 - cbpGamma η reg P)) * (κ ^ 2 / (κ + P * η ρ) ^ 2)

/-- Defining equation of `cbpModeErr`. -/
theorem cbpModeErr_def {M : ℕ} (η : Fin M → ℝ) (reg P : ℝ) (ρ : Fin M) :
    cbpModeErr η reg P ρ =
      (1 / (1 - cbpGamma η reg P)) *
        (cbpKappa η reg P ^ 2 / (cbpKappa η reg P + P * η ρ) ^ 2) := by
  rw [cbpModeErr]

/-- Predicted noiseless-target bias `B = ∑_ρ η_ρ w̄_ρ² * (κ_CBP / (κ_CBP + P η_ρ))²`
([CanatarBordelonPehlevan2021, Results]). -/
def cbpBias {M : ℕ} (η : Fin M → ℝ) (reg P : ℝ) (wbar : Fin M → ℝ) : ℝ :=
  let κ := cbpKappa η reg P
  ∑ ρ : Fin M, η ρ * (wbar ρ) ^ 2 * (κ / (κ + P * η ρ)) ^ 2

/-- Defining equation of `cbpBias`. -/
theorem cbpBias_def {M : ℕ} (η : Fin M → ℝ) (reg P : ℝ) (wbar : Fin M → ℝ) :
    cbpBias η reg P wbar =
      ∑ ρ : Fin M,
        η ρ * (wbar ρ) ^ 2 * (cbpKappa η reg P / (cbpKappa η reg P + P * η ρ)) ^ 2 := by
  rw [cbpBias]

/-- Predicted estimator variance `V = E_g - B` ([CanatarBordelonPehlevan2021, Results]). -/
def cbpVar {M : ℕ} (η : Fin M → ℝ) (reg P : ℝ) (wbar : Fin M → ℝ) (σ : ℝ) : ℝ :=
  cbpGenErr η reg P wbar σ - cbpBias η reg P wbar

/-- Defining equation of `cbpVar`. -/
theorem cbpVar_def {M : ℕ} (η : Fin M → ℝ) (reg P : ℝ) (wbar : Fin M → ℝ) (σ : ℝ) :
    cbpVar η reg P wbar σ = cbpGenErr η reg P wbar σ - cbpBias η reg P wbar := by
  rw [cbpVar]

/-- Cumulative target power `C(ρ) = (∑_{i ≤ ρ} η_i w̄_i²) / (∑_i η_i w̄_i²)`
([CanatarBordelonPehlevan2021, Eq. (6)]). -/
def cbpCumPower {M : ℕ} (η wbar : Fin M → ℝ) (ρ : Fin M) : ℝ :=
  (∑ i ∈ Finset.Iic ρ, η i * (wbar i) ^ 2) / (∑ i : Fin M, η i * (wbar i) ^ 2)

/-- Defining equation of `cbpCumPower`. -/
theorem cbpCumPower_def {M : ℕ} (η wbar : Fin M → ℝ) (ρ : Fin M) :
    cbpCumPower η wbar ρ =
      (∑ i ∈ Finset.Iic ρ, η i * (wbar i) ^ 2) / (∑ i : Fin M, η i * (wbar i) ^ 2) := by
  rw [cbpCumPower]

end ErrorDefinitions

/-! ### Risk identities, Simon–CBP dictionary, and training-error bounds -/

section RiskIdentities

/-- Risk identities ([SimonDickensKarkadaDeWeese2023, Section 4.1, Eqs. (9)–(12)]):
`B = e / e_0`, `V = ((e_0 - 1) / e_0) * e`, and `e_tr = (δ / κ_CBP)² * e`. -/
theorem eigenlearning_identities {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ}
    (hv : EigenValid lam δ n) (v : Fin M → ℝ) (σ : ℝ) :
    eigenBias lam δ n v σ = eigenTestMSE lam δ n v σ / eigenOverfit lam δ n ∧
      eigenVar lam δ n v σ =
        (eigenOverfit lam δ n - 1) / eigenOverfit lam δ n * eigenTestMSE lam δ n v σ ∧
      eigenTrainMSE lam δ n v σ = (δ / cbpKappa lam δ n) ^ 2 * eigenTestMSE lam δ n v σ := by
  have he0 : 0 < eigenOverfit lam δ n :=
    lt_of_lt_of_le zero_lt_one (eigenOverfit_eq_and_bounds hv).2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [eigenTestMSE_def, mul_div_cancel_left₀ _ he0.ne']
  · rw [eigenVar_def, eigenTestMSE_def]
    field_simp [he0.ne']
  · rw [eigenTrainMSE_def, cbpKappa_def]

/-- **Exact dictionary between [CanatarBordelonPehlevan2021, Eq. (4)] and
[SimonDickensKarkadaDeWeese2023, Eq. (9)]**: with `b_i = √(η_i) * w̄_i`, Simon's total test MSE
equals CBP's excess generalization error plus `σ²`, CBP's noiseless bias matches Simon's
`∑_ρ (1 - L_ρ)² b_ρ²` (`eigenBias` at `σ = 0`), and their variances coincide. -/
theorem cbpGenErr_eq_eigenTestMSE_sub_sq {M : ℕ} {η : Fin M → ℝ} {reg P : ℝ}
    (hv : EigenValid η reg P) (wbar : Fin M → ℝ) (σ : ℝ) :
    let b : Fin M → ℝ := fun ρ => √(η ρ) * wbar ρ
    cbpGenErr η reg P wbar σ =
        (1 / (1 - cbpGamma η reg P)) *
          (∑ ρ : Fin M, (1 - eigenModeLrn η reg P ρ) ^ 2 * (b ρ) ^ 2) +
          (cbpGamma η reg P / (1 - cbpGamma η reg P)) * σ ^ 2 ∧
      eigenTestMSE η reg P b σ - σ ^ 2 = cbpGenErr η reg P wbar σ ∧
      cbpBias η reg P wbar = ∑ ρ : Fin M, (1 - eigenModeLrn η reg P ρ) ^ 2 * (b ρ) ^ 2 ∧
      cbpVar η reg P wbar σ = eigenVar η reg P b σ := by
  intro b
  have hP := hv.samples_pos
  have hκ := eigenKappa_pos hv
  have h1γ : 0 < 1 - cbpGamma η reg P := sub_pos.mpr (cbpGamma_bounds hv).2
  have hratio : ∀ ρ : Fin M,
      cbpKappa η reg P / (cbpKappa η reg P + P * η ρ) = 1 - eigenModeLrn η reg P ρ := fun ρ => by
    rw [(eigenModeLrn_bounds hv ρ).2.2, cbpKappa_def,
      show P * eigenKappa η reg P + P * η ρ = P * (η ρ + eigenKappa η reg P) by ring]
    have hd : 0 < η ρ + eigenKappa η reg P := add_pos_of_nonneg_of_pos (hv.nonneg ρ) hκ
    field_simp [hP.ne', hd.ne']
  have hbsq : ∀ ρ : Fin M, (b ρ) ^ 2 = η ρ * (wbar ρ) ^ 2 := fun ρ => by
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (hv.nonneg ρ)]
  have hbias : cbpBias η reg P wbar =
      ∑ ρ : Fin M, (1 - eigenModeLrn η reg P ρ) ^ 2 * (b ρ) ^ 2 := by
    rw [cbpBias_def]
    refine Finset.sum_congr rfl fun ρ _ => by
      rw [hratio ρ, hbsq ρ, mul_comm]
  have hsplit : cbpGenErr η reg P wbar σ =
      (1 / (1 - cbpGamma η reg P)) *
        (∑ ρ : Fin M, (1 - eigenModeLrn η reg P ρ) ^ 2 * (b ρ) ^ 2) +
        (cbpGamma η reg P / (1 - cbpGamma η reg P)) * σ ^ 2 := by
    rw [cbpGenErr_def]
    have hsum : ∑ ρ : Fin M, η ρ / (cbpKappa η reg P + P * η ρ) ^ 2 *
          (cbpKappa η reg P ^ 2 * (wbar ρ) ^ 2 + σ ^ 2 * P * η ρ) =
        (∑ ρ : Fin M, (1 - eigenModeLrn η reg P ρ) ^ 2 * (b ρ) ^ 2) +
          σ ^ 2 * cbpGamma η reg P := by
      rw [cbpGamma_eq_cbp_form hv, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← hratio ρ, hbsq ρ, div_pow]
      ring
    rw [hsum]
    ring
  have heq_mse : eigenTestMSE η reg P b σ - σ ^ 2 = cbpGenErr η reg P wbar σ := by
    rw [hsplit, eigenTestMSE_def, (eigenOverfit_eq_and_bounds hv).1, eigenBias_def]
    field_simp [h1γ.ne']
    ring
  have hvar : cbpVar η reg P wbar σ = eigenVar η reg P b σ := by
    rw [cbpVar_def, eigenVar_def, ← heq_mse, hbias, eigenBias_def]
    ring
  exact ⟨hsplit, heq_mse, hbias, hvar⟩


/-- Training MSE bounds and ridgeless interpolation under `EigenValid`:
`0 ≤ eigenTrainMSE lam δ n v σ ≤ eigenTestMSE lam δ n v σ`, and when `δ = 0` (with `EigenValid`
ensuring `0 < n * eigenKappa lam 0 n`), `eigenTrainMSE lam δ n v σ = 0`. -/
theorem eigenTrainMSE_bounds {M : ℕ} {lam : Fin M → ℝ} {δ n : ℝ} (hv : EigenValid lam δ n)
    (v : Fin M → ℝ) (σ : ℝ) :
    0 ≤ eigenTrainMSE lam δ n v σ ∧
      eigenTrainMSE lam δ n v σ ≤ eigenTestMSE lam δ n v σ ∧
      (δ = 0 → eigenTrainMSE lam δ n v σ = 0) := by
  have he0_pos : 0 < eigenOverfit lam δ n :=
    lt_of_lt_of_le zero_lt_one (eigenOverfit_eq_and_bounds hv).2.1
  have hbias_nn : 0 ≤ eigenBias lam δ n v σ := by
    rw [eigenBias_def]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg σ)
  have htest_nn : 0 ≤ eigenTestMSE lam δ n v σ := by
    rw [eigenTestMSE_def]
    exact mul_nonneg he0_pos.le hbias_nn
  have hκ_pos : 0 < eigenKappa lam δ n := eigenKappa_pos hv
  have hratio_le : δ / (n * eigenKappa lam δ n) ≤ 1 := by
    rw [div_le_one (mul_pos hv.samples_pos hκ_pos)]
    have hge := (div_le_iff₀ hv.samples_pos).mp (eigenKappa_ge_ridge_div hv)
    linarith
  have hratio_nn : 0 ≤ δ / (n * eigenKappa lam δ n) :=
    div_nonneg hv.ridge_nonneg (mul_pos hv.samples_pos hκ_pos).le
  refine ⟨?_, ?_, ?_⟩
  · rw [eigenTrainMSE_def]
    exact mul_nonneg (sq_nonneg _) htest_nn
  · rw [eigenTrainMSE_def]
    have hsq_le : (δ / (n * eigenKappa lam δ n)) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · intro hδ
    rw [hδ, eigenTrainMSE_def, zero_div, zero_pow two_ne_zero, zero_mul]

end RiskIdentities

/-! ### Spectral bias and task-model alignment -/

section SpectralBiasAndAlignment

/-- Noiseless modal decomposition `E_g = ∑_ρ η_ρ w̄_ρ² E_ρ`
([CanatarBordelonPehlevan2021, Eq. (5) and Methods]). -/
theorem cbpGenErr_noiseless_eq_sum_modeErr {M : ℕ} (η : Fin M → ℝ) (reg P : ℝ)
    (wbar : Fin M → ℝ) :
    cbpGenErr η reg P wbar 0 = ∑ ρ : Fin M, η ρ * (wbar ρ) ^ 2 * cbpModeErr η reg P ρ := by
  rw [cbpGenErr_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [cbpModeErr_def]
  ring

/-- **Spectral bias (strict modal error ordering)** ([CanatarBordelonPehlevan2021, Eq. (5)]):
under `EigenValid η reg P`, `η_{ρ'} < η_ρ` implies `E_ρ < E_{ρ'}`. -/
theorem cbpModeErr_lt_of_eig_gt {M : ℕ} {η : Fin M → ℝ} {reg P : ℝ}
    (hv : EigenValid η reg P) {ρ ρ' : Fin M} (hgt : η ρ' < η ρ) :
    cbpModeErr η reg P ρ < cbpModeErr η reg P ρ' := by
  have hP := hv.samples_pos
  have hκ := cbpKappa_pos hv
  have h1γ : 0 < 1 - cbpGamma η reg P := sub_pos.mpr (cbpGamma_bounds hv).2
  have hd1 : 0 < cbpKappa η reg P + P * η ρ' := by
    have := hv.nonneg ρ'
    positivity
  have hd2 : cbpKappa η reg P + P * η ρ' < cbpKappa η reg P + P * η ρ := by nlinarith
  have hsq : (cbpKappa η reg P + P * η ρ') ^ 2 < (cbpKappa η reg P + P * η ρ) ^ 2 := by nlinarith
  rw [cbpModeErr_def, cbpModeErr_def]
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_left (sq_pos_of_pos hκ) (sq_pos_of_pos hd1) hsq) (one_div_pos.mpr h1γ)

/-- Weak modal error ordering: `η_{ρ'} ≤ η_ρ → E_ρ ≤ E_{ρ'}`. -/
theorem cbpModeErr_le_of_eig_ge {M : ℕ} {η : Fin M → ℝ} {reg P : ℝ}
    (hv : EigenValid η reg P) {ρ ρ' : Fin M} (hge : η ρ' ≤ η ρ) :
    cbpModeErr η reg P ρ ≤ cbpModeErr η reg P ρ' := by
  rcases eq_or_lt_of_le hge with heq | hlt
  · simp only [cbpModeErr_def, heq, le_refl]
  · exact (cbpModeErr_lt_of_eig_gt hv hlt).le

/-- Monotonicity of predicted modewise learnability in `n` (strict when `λ_i > 0`). -/
theorem eigenModeLrn_mono_n {M : ℕ} {lam : Fin M → ℝ} {δ n₁ n₂ : ℝ}
    (hn₁ : 0 < n₁) (hv₂ : EigenValid lam δ n₂) (hlt : n₁ < n₂) (i : Fin M) :
    eigenModeLrn lam δ n₁ i ≤ eigenModeLrn lam δ n₂ i ∧
      (0 < lam i → eigenModeLrn lam δ n₁ i < eigenModeLrn lam δ n₂ i) := by
  have hv₁ : EigenValid lam δ n₁ :=
    ⟨hv₂.nonneg, hn₁, hv₂.ridge_or_underdetermined.imp id fun ⟨hδ, hlt₂⟩ => ⟨hδ, hlt.trans hlt₂⟩⟩
  have hκ_lt : eigenKappa lam δ n₂ < eigenKappa lam δ n₁ := eigenKappa_lt_of_n_gt hv₁ hv₂ hlt
  have hd₂ : 0 < lam i + eigenKappa lam δ n₂ :=
    add_pos_of_nonneg_of_pos (hv₂.nonneg i) (eigenKappa_pos hv₂)
  rw [eigenModeLrn_def, eigenModeLrn_def]
  refine ⟨div_le_div_of_nonneg_left (hv₂.nonneg i) hd₂ (by linarith), fun hi =>
    div_lt_div_of_pos_left hi hd₂ (by linarith)⟩

/-- **Bias monotonicity in sample count `P`** ([CanatarBordelonPehlevan2021, Results]):
`cbpBias` is nonincreasing in `P`, and strictly decreasing when some mode has `η_ρ > 0` and
`w̄_ρ ≠ 0`. -/
theorem cbpBias_anti_P {M : ℕ} {η : Fin M → ℝ} {reg P₁ P₂ : ℝ}
    (hP₁ : 0 < P₁) (hv₂ : EigenValid η reg P₂) (hlt : P₁ < P₂)
    (wbar : Fin M → ℝ) :
    cbpBias η reg P₂ wbar ≤ cbpBias η reg P₁ wbar ∧
      ((∃ ρ : Fin M, 0 < η ρ ∧ wbar ρ ≠ 0) →
        cbpBias η reg P₂ wbar < cbpBias η reg P₁ wbar) := by
  have hv₁ : EigenValid η reg P₁ :=
    ⟨hv₂.nonneg, hP₁, hv₂.ridge_or_underdetermined.imp id fun ⟨hδ, hlt₂⟩ => ⟨hδ, hlt.trans hlt₂⟩⟩
  have hb₁ := (cbpGenErr_eq_eigenTestMSE_sub_sq hv₁ wbar 0).2.2.1
  have hb₂ := (cbpGenErr_eq_eigenTestMSE_sub_sq hv₂ wbar 0).2.2.1
  rw [hb₁, hb₂]
  have hterm_le : ∀ ρ : Fin M,
      (1 - eigenModeLrn η reg P₂ ρ) ^ 2 * (√(η ρ) * wbar ρ) ^ 2 ≤
        (1 - eigenModeLrn η reg P₁ ρ) ^ 2 * (√(η ρ) * wbar ρ) ^ 2 := fun ρ => by
    have hL := (eigenModeLrn_mono_n hP₁ hv₂ hlt ρ).1
    have h2 : 0 ≤ 1 - eigenModeLrn η reg P₂ ρ := (sub_pos.mpr (eigenModeLrn_bounds hv₂ ρ).2.1).le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2 (by linarith) 2) (sq_nonneg _)
  refine ⟨Finset.sum_le_sum fun ρ _ => hterm_le ρ, fun ⟨ρ₀, hη₀, hw₀⟩ => ?_⟩
  refine Finset.sum_lt_sum (fun ρ _ => hterm_le ρ) ⟨ρ₀, Finset.mem_univ ρ₀, ?_⟩
  have hL_lt := (eigenModeLrn_mono_n hP₁ hv₂ hlt ρ₀).2 hη₀
  have h2 : 0 < 1 - eigenModeLrn η reg P₂ ρ₀ := sub_pos.mpr (eigenModeLrn_bounds hv₂ ρ₀).2.1
  have hsq_pos : 0 < (√(η ρ₀) * wbar ρ₀) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hη₀).ne' hw₀)
  exact mul_lt_mul_of_pos_right (by nlinarith) hsq_pos

/-- Exact Abel summation-by-parts identity for normalized noiseless generalization error
([CanatarBordelonPehlevan2021, Eq. (6) and Methods]). -/
theorem cbpGenErr_norm_sub_eq {m : ℕ} (η : Fin (m + 1) → ℝ) (reg P : ℝ)
    {w₁ w₂ : Fin (m + 1) → ℝ}
    (hT₁ : ∑ ρ, η ρ * (w₁ ρ) ^ 2 ≠ 0) (hT₂ : ∑ ρ, η ρ * (w₂ ρ) ^ 2 ≠ 0) :
    cbpGenErr η reg P w₁ 0 / (∑ ρ, η ρ * (w₁ ρ) ^ 2) -
        cbpGenErr η reg P w₂ 0 / (∑ ρ, η ρ * (w₂ ρ) ^ 2) =
      -(∑ k : Fin m, (cbpCumPower η w₁ k.castSucc - cbpCumPower η w₂ k.castSucc) *
        (cbpModeErr η reg P k.succ - cbpModeErr η reg P k.castSucc)) := by
  let p₁ : Fin (m + 1) → ℝ := fun ρ => η ρ * (w₁ ρ) ^ 2 / ∑ i, η i * (w₁ i) ^ 2
  let p₂ : Fin (m + 1) → ℝ := fun ρ => η ρ * (w₂ ρ) ^ 2 / ∑ i, η i * (w₂ i) ^ 2
  let E : Fin (m + 1) → ℝ := cbpModeErr η reg P
  have hp₁_sum : ∑ i, p₁ i = 1 := by
    simp only [p₁, ← Finset.sum_div, div_self hT₁]
  have hp₂_sum : ∑ i, p₂ i = 1 := by
    simp only [p₂, ← Finset.sum_div, div_self hT₂]
  have hE₁ : cbpGenErr η reg P w₁ 0 / (∑ ρ, η ρ * (w₁ ρ) ^ 2) = ∑ i, p₁ i • E i := by
    rw [cbpGenErr_noiseless_eq_sum_modeErr, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by
      dsimp only [p₁, E]
      rw [smul_eq_mul]
      ring
  have hE₂ : cbpGenErr η reg P w₂ 0 / (∑ ρ, η ρ * (w₂ ρ) ^ 2) = ∑ i, p₂ i • E i := by
    rw [cbpGenErr_noiseless_eq_sum_modeErr, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by
      dsimp only [p₂, E]
      rw [smul_eq_mul]
      ring
  have hC₁ : ∀ r, ∑ i ∈ Finset.Iic r, p₁ i = cbpCumPower η w₁ r := fun r => by
    simp only [p₁, cbpCumPower_def, Finset.sum_div]
  have hC₂ : ∀ r, ∑ i ∈ Finset.Iic r, p₂ i = cbpCumPower η w₂ r := fun r => by
    simp only [p₂, cbpCumPower_def, Finset.sum_div]
  rw [hE₁, hE₂, Fin.sum_univ_smul_by_parts_prefix p₁ E, Fin.sum_univ_smul_by_parts_prefix p₂ E,
    hp₁_sum, hp₂_sum]
  simp_rw [hC₁, hC₂, smul_eq_mul]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **Task-model alignment theorem** ([CanatarBordelonPehlevan2021, Eq. (6) and Methods]):
if `η` is antitone and `C₁(ρ) ≥ C₂(ρ)` for all `ρ`, then `E_g(w₁) / T₁ ≤ E_g(w₂) / T₂` in the
noiseless regime. -/
theorem cbpGenErr_norm_le_of_cumPower_ge {M : ℕ} {η : Fin M → ℝ} {reg P : ℝ}
    (hv : EigenValid η reg P) (hanti : Antitone η) {w₁ w₂ : Fin M → ℝ}
    (hT₁ : 0 < ∑ ρ, η ρ * (w₁ ρ) ^ 2) (hT₂ : 0 < ∑ ρ, η ρ * (w₂ ρ) ^ 2)
    (hC : ∀ ρ : Fin M, cbpCumPower η w₂ ρ ≤ cbpCumPower η w₁ ρ) :
    cbpGenErr η reg P w₁ 0 / (∑ ρ, η ρ * (w₁ ρ) ^ 2) ≤
      cbpGenErr η reg P w₂ 0 / (∑ ρ, η ρ * (w₂ ρ) ^ 2) := by
  cases M with
  | zero => simp at hT₁
  | succ m =>
    have hsub := cbpGenErr_norm_sub_eq η reg P hT₁.ne' hT₂.ne'
    have hnn : 0 ≤ ∑ k : Fin m, (cbpCumPower η w₁ k.castSucc - cbpCumPower η w₂ k.castSucc) *
        (cbpModeErr η reg P k.succ - cbpModeErr η reg P k.castSucc) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (sub_nonneg.mpr (hC k.castSucc))
        (sub_nonneg.mpr (cbpModeErr_le_of_eig_ge hv (hanti (Fin.castSucc_le_succ k))))
    linarith

/-- **Task-model alignment theorem (strict form)** ([CanatarBordelonPehlevan2021, Methods]):
if additionally `C₂(k) < C₁(k)` and `η_{k+1} < η_k` at some `k : Fin m`, then
`E_g(w₁) / T₁ < E_g(w₂) / T₂`. -/
theorem cbpGenErr_norm_lt_of_cumPower_gt {m : ℕ} {η : Fin (m + 1) → ℝ} {reg P : ℝ}
    (hv : EigenValid η reg P) (hanti : Antitone η) {w₁ w₂ : Fin (m + 1) → ℝ}
    (hT₁ : 0 < ∑ ρ, η ρ * (w₁ ρ) ^ 2) (hT₂ : 0 < ∑ ρ, η ρ * (w₂ ρ) ^ 2)
    (hC : ∀ ρ : Fin (m + 1), cbpCumPower η w₂ ρ ≤ cbpCumPower η w₁ ρ)
    {k₀ : Fin m} (hC_lt : cbpCumPower η w₂ k₀.castSucc < cbpCumPower η w₁ k₀.castSucc)
    (hη_lt : η k₀.succ < η k₀.castSucc) :
    cbpGenErr η reg P w₁ 0 / (∑ ρ, η ρ * (w₁ ρ) ^ 2) <
      cbpGenErr η reg P w₂ 0 / (∑ ρ, η ρ * (w₂ ρ) ^ 2) := by
  have hsub := cbpGenErr_norm_sub_eq η reg P hT₁.ne' hT₂.ne'
  have hpos : 0 < ∑ k : Fin m, (cbpCumPower η w₁ k.castSucc - cbpCumPower η w₂ k.castSucc) *
      (cbpModeErr η reg P k.succ - cbpModeErr η reg P k.castSucc) :=
    Finset.sum_pos' (fun k _ => mul_nonneg (sub_nonneg.mpr (hC k.castSucc))
      (sub_nonneg.mpr (cbpModeErr_le_of_eig_ge hv (hanti (Fin.castSucc_le_succ k)))))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (sub_pos.mpr hC_lt)
        (sub_pos.mpr (cbpModeErr_lt_of_eig_gt hv hη_lt))⟩
  linarith

end SpectralBiasAndAlignment


end Cslib.MachineLearning.Kernel.Scaling
