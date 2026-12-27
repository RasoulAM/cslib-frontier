/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.SigmoidApprox
public import CslibFrontier.Crypto.Computational.RLWE.TotalSums
public import CslibFrontier.Init

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Encrypted Mini-Batch Logistic Regression Training in Leveled CKKS

Defines exact real mini-batch logistic regression gradient descent (`logRegGrad`, `logRegStep`,
`logRegGD`), its polynomial-sigmoid counterpart built directly on `sigmoidApprox` from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/SigmoidApprox.lean`, and a leveled homomorphic CKKS
trainer (`ckksLogRegStep`, `ckksLogRegGD`) where weights, features, and binary labels are all
encrypted (background: [CheonKimKimSong2017], [CheonHanKimKimSong2018]):

1. **Exact real training and Lipschitz drift analysis** (`abs_sigmoid_sub_sigmoid_le`,
   `abs_sigmoidApprox_sub_sigmoid_le_uniform`, `abs_logRegGDApprox_sub_logRegGD_le`): proves that
   `Real.sigmoid` is `1 / 4`-Lipschitz via `lipschitzWith_of_nnNorm_deriv_le` and
   `Real.hasDerivAt_sigmoid`, bounds `sigmoidApprox` uniformly over `|z| ≤ B_z`, and derives an
   inductive `T`-step analytic drift bound `logRegGDDrift` relating `logRegGDApprox` to exact
   `logRegGD`.
2. **Fully encrypted mini-batch gradient step (`ckksLogRegStep`, `ckksLogRegStepErr`,
   `ckksLogRegStep_phase_and_error_le`)**: consumes `r_exp + r_inv + 6` levels per batch (`1` for
   `ct_w * ct_X b`, `0` for `totalSumsCt`, `r_exp + r_inv + 3` for `ckksSigmoid`, `0` for
   subtracting level-aligned `ct_y b`, `1` for multiplying by level-aligned `ct_X b`, `1` for
   scaling the mini-batch sum by `-η / n_b` via `ckksLinCombRescale`, and `0` for adding to
   level-aligned `ct_w`). Materializes intermediate ciphertexts via `RLWE.materializeCiphertext`
   and the gradient batch via `Vector.ofFn`.
3. **Multi-step encrypted training (`ckksLogRegGD`, `ckksLogRegGDErr`,
   `ckksLogRegGD_phase_and_error_le`, `decrypt_ckksLogRegGD_error_le`)**: iterates `T` batches
   from level `ℓ + T * (r_exp + r_inv + 6)` down to level `ℓ` and bounds slotwise decryption error
   against the exact real weights `logRegGD T η X y w₀ j`, splitting cleanly into tracked CKKS
   error `ckksLogRegGDErr / P.Δ ℓ` and analytic drift `logRegGDDrift`.

## Scope

* All bounds are deterministic worst-case canonical-embedding `ℓ_∞` bounds on real slots
  `Fin (2 ^ m / 2) → ℝ`. No asymptotic runtime or complexity claim is proved.
* `logRegGrad`, `logRegStep`, `logRegGD`, `logRegStepApprox`, `logRegGDApprox`,
  `sigmoidUniformErr`, `logRegLipFactor`, `logRegGDDrift`, `ckksLogRegStepErr`, and
  `ckksLogRegGDErr` are marked `@[expose]` so ordinary `module` clients can unfold and evaluate
  concrete budgets. `ckksLogRegStep` and `ckksLogRegGD` are kept unexposed (matching
  `ckksSigmoid`, `ckksExp`, `ckksInv`, and `ckksSoftmax`).
* On `ckksLogRegStep`, `n_b = 0` skips the entire inner-product, rotation, sigmoid, gradient, and
  linear-combination pipeline and returns only level-aligned `ct_w` (requiring only the secret-key
  bound `hs : n_b = 0 →` for `ckksDropLevels`, with zero gradient error; dropping `ct_w` across
  `r_exp + r_inv + 6` levels still incurs `dropLevelsErr`). On `ckksLogRegGD`, `T = 0` returns
  `ct_w` unchanged at zero added error (so `hs` is guarded by `T ≠ 0 → n_b = 0 →`). On both
  theorems, `hrlk` is guarded by `n_b ≠ 0 →` (and `T ≠ 0 →`), and `hrot` is guarded by `r_inv ≠ 0 →`
  as well because `r_inv = 0` short-circuits the sigmoid branch to `ckksScalar P (ℓ + 2) c`. On
  `ckksLogRegGD_phase_and_error_le`, `hM_y` is likewise guarded by
  `T ≠ 0 → n_b ≠ 0 → r_inv ≠ 0 →`; on `decrypt_ckksLogRegGD_error_le`, `hM_y` is guarded by
  `T ≠ 0 → n_b ≠ 0 →` (without `r_inv ≠ 0 →`) because the analytic bound against exact
  `Real.sigmoid` uses `M_y ^ (2 ^ 0) = M_y` at `r_inv = 0`. On `abs_logRegGDApprox_sub_logRegGD_le`,
  `hw₀` is guarded by `T ≠ 0 → n_b ≠ 0 →`; on `ckksLogRegGD_phase_and_error_le`, `hw₀` is guarded
  by `T ≠ 0 →` (it remains unguarded on `decrypt_ckksLogRegGD_error_le` because `hnowrap` uses it
  at `T = 0`). On all three multi-step theorems, `hMy_nn` is guarded by
  `1 < T → n_b ≠ 0 → r_inv ≠ 0 →` (at `T = 1`, `(T - 1 : ℕ) = 0`, so `0 ≤ M_y` is derivable from
  `hM_y` at `z = 0`).
* Each feature vector `X t b` occupies all `2 ^ m / 2` slots, and each label `y t b` is replicated
  across all `2 ^ m / 2` slots; `totalSumsCt` places the inner product `∑ k, w k * X t b k` in
  every slot.
* `ct_X` and `ct_y` are supplied at the input level `ℓ + (T - t.val) * (r_exp + r_inv + 6)` of
  step `t`; probabilistic RLWE noise models, RNS scaling, bootstrapping between epochs, bias
  folding beyond adding a constant feature coordinate, Hessian/Nesterov updates, and range
  reduction outside `[-2 ^ r_exp, 2 ^ r_exp]` are out of scope.
* The closed concrete `m = 2`, `n_b = 2`, `T = 2` witness (reusing the test suite's dyadic
  leveled-parameter fixture and `Pow2ErrCfg`) lives in `CslibFrontierTests.Crypto.CKKS`; this
  module retains only the closed `T = 0` and `n_b = 0` boundary witness.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.logRegGrad`, `Cslib.Crypto.RLWE.CKKS.logRegStep`,
  `Cslib.Crypto.RLWE.CKKS.logRegGD`: exact real mini-batch logistic regression gradient, step, and
  `T`-step gradient descent (with `@[simp]` boundary lemmas `logRegGrad_zero_batch`,
  `logRegStep_zero_batch`, `logRegGD_zero`, `logRegGD_zero_batch`).
* `Cslib.Crypto.RLWE.CKKS.logRegStepApprox`, `Cslib.Crypto.RLWE.CKKS.logRegGDApprox`:
  polynomial-sigmoid counterparts using `sigmoidApprox` (with `@[simp]` boundary lemmas
  `logRegStepApprox_zero_batch`, `logRegGDApprox_zero`, `logRegGDApprox_zero_batch`).
* `Cslib.Crypto.RLWE.CKKS.sigmoidUniformErr`, `Cslib.Crypto.RLWE.CKKS.logRegLipFactor`,
  `Cslib.Crypto.RLWE.CKKS.logRegGDDrift`: uniform sigmoid approximation bound, single-step
  Lipschitz growth factor, and `T`-step analytic drift recurrence.
* `Cslib.Crypto.RLWE.CKKS.ckksLogRegStepErr`, `Cslib.Crypto.RLWE.CKKS.ckksLogRegGDErr`:
  `@[expose]` canonical-embedding `ℓ_∞` error recurrences.
* `Cslib.Crypto.RLWE.CKKS.ckksLogRegStep`, `Cslib.Crypto.RLWE.CKKS.ckksLogRegGD`: fully encrypted
  mini-batch logistic regression step and `T`-step gradient descent in leveled CKKS.

## Main results

* `Cslib.Crypto.RLWE.CKKS.abs_sigmoid_sub_sigmoid_le`: `Real.sigmoid` is `1 / 4`-Lipschitz.
* `Cslib.Crypto.RLWE.CKKS.abs_sigmoidApprox_sub_sigmoid_le_uniform`: uniform approximation bound
  for `sigmoidApprox` on `|z| ≤ B_z ≤ 2 ^ r_exp`.
* `Cslib.Crypto.RLWE.CKKS.abs_logRegGDApprox_sub_logRegGD_le`: `T`-step analytic drift bound
  between `logRegGDApprox` and exact `logRegGD`.
* `Cslib.Crypto.RLWE.CKKS.ckksLogRegStep_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksLogRegGD_phase_and_error_le`: phase identities and
  canonical-embedding `ℓ_∞` error bounds against `logRegStepApprox` and `logRegGDApprox`.
* `Cslib.Crypto.RLWE.CKKS.decrypt_ckksLogRegGD_error_le`: end-to-end slotwise decryption error
  bound against the exact real weights `logRegGD T η X y w₀ j`.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624,
  pp. 409–437, Springer, 2017 (background on leveled approximate CKKS arithmetic and rescaling).
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, LNCS,
  pp. 360–384, Springer, 2018 (background on approximate nonlinear evaluation in leveled CKKS).
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE

/-! ### 1. Exact Real Mini-Batch Logistic Regression and Lipschitz Analysis -/

/-- Exact mini-batch logistic regression gradient over `n_b` examples in `ℝ ^ d` (evaluates to `0`
when `n_b = 0`). -/
@[expose] noncomputable def logRegGrad {d n_b : ℕ}
    (X : Fin n_b → Fin d → ℝ) (y : Fin n_b → ℝ) (w : Fin d → ℝ) (j : Fin d) : ℝ :=
  (1 / (n_b : ℝ)) * ∑ b : Fin n_b, (Real.sigmoid (∑ k : Fin d, w k * X b k) - y b) * X b j

@[simp] theorem logRegGrad_zero_batch {d : ℕ}
    (X : Fin 0 → Fin d → ℝ) (y : Fin 0 → ℝ) (w : Fin d → ℝ) (j : Fin d) :
    logRegGrad X y w j = 0 := by
  simp [logRegGrad]

/-- One exact mini-batch gradient descent step for logistic regression with learning rate `η`. -/
@[expose] noncomputable def logRegStep {d n_b : ℕ} (η : ℝ)
    (X : Fin n_b → Fin d → ℝ) (y : Fin n_b → ℝ) (w : Fin d → ℝ) (j : Fin d) : ℝ :=
  w j - η * logRegGrad X y w j

@[simp] theorem logRegStep_zero_batch {d : ℕ} (η : ℝ)
    (X : Fin 0 → Fin d → ℝ) (y : Fin 0 → ℝ) (w : Fin d → ℝ) :
    logRegStep η X y w = w := by
  ext j
  simp [logRegStep]

/-- `T`-step exact real mini-batch logistic regression gradient descent over batches `X, y`. -/
@[expose] noncomputable def logRegGD {d n_b : ℕ} : (T : ℕ) → ℝ →
    (Fin T → Fin n_b → Fin d → ℝ) → (Fin T → Fin n_b → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, _, _, _, w₀ => w₀
  | T + 1, η, X, y, w₀ =>
      logRegStep η (X (Fin.last T)) (y (Fin.last T))
        (logRegGD T η (fun t => X t.castSucc) (fun t => y t.castSucc) w₀)

@[simp] theorem logRegGD_zero {d n_b : ℕ} (η : ℝ)
    (X : Fin 0 → Fin n_b → Fin d → ℝ) (y : Fin 0 → Fin n_b → ℝ) (w₀ : Fin d → ℝ) :
    logRegGD 0 η X y w₀ = w₀ := rfl

@[simp] theorem logRegGD_zero_batch {d : ℕ} (T : ℕ) (η : ℝ)
    (X : Fin T → Fin 0 → Fin d → ℝ) (y : Fin T → Fin 0 → ℝ) (w₀ : Fin d → ℝ) :
    logRegGD T η X y w₀ = w₀ := by
  induction T with
  | zero => rfl
  | succ T ih => simp [logRegGD, ih]

/-- One mini-batch gradient descent step using the polynomial approximation `sigmoidApprox`. -/
@[expose] noncomputable def logRegStepApprox {d n_b : ℕ} (r_exp r_inv : ℕ) (c η : ℝ)
    (X : Fin n_b → Fin d → ℝ) (y : Fin n_b → ℝ) (w : Fin d → ℝ) (j : Fin d) : ℝ :=
  w j + ∑ b : Fin n_b, (-η / (n_b : ℝ)) *
    ((sigmoidApprox r_exp r_inv c (∑ k : Fin d, w k * X b k) - y b) * X b j)

@[simp] theorem logRegStepApprox_zero_batch {d : ℕ} (r_exp r_inv : ℕ) (c η : ℝ)
    (X : Fin 0 → Fin d → ℝ) (y : Fin 0 → ℝ) (w : Fin d → ℝ) :
    logRegStepApprox r_exp r_inv c η X y w = w := by
  ext j
  simp [logRegStepApprox]

/-- `T`-step polynomial-sigmoid mini-batch logistic regression gradient descent. -/
@[expose] noncomputable def logRegGDApprox {d n_b : ℕ} (r_exp r_inv : ℕ) (c : ℝ) : (T : ℕ) → ℝ →
    (Fin T → Fin n_b → Fin d → ℝ) → (Fin T → Fin n_b → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, _, _, _, w₀ => w₀
  | T + 1, η, X, y, w₀ =>
      logRegStepApprox r_exp r_inv c η (X (Fin.last T)) (y (Fin.last T))
        (logRegGDApprox r_exp r_inv c T η (fun t => X t.castSucc) (fun t => y t.castSucc) w₀)

@[simp] theorem logRegGDApprox_zero {d n_b : ℕ} (r_exp r_inv : ℕ) (c η : ℝ)
    (X : Fin 0 → Fin n_b → Fin d → ℝ) (y : Fin 0 → Fin n_b → ℝ) (w₀ : Fin d → ℝ) :
    logRegGDApprox r_exp r_inv c 0 η X y w₀ = w₀ := rfl

@[simp] theorem logRegGDApprox_zero_batch {d : ℕ} (r_exp r_inv : ℕ) (c : ℝ) (T : ℕ) (η : ℝ)
    (X : Fin T → Fin 0 → Fin d → ℝ) (y : Fin T → Fin 0 → ℝ) (w₀ : Fin d → ℝ) :
    logRegGDApprox r_exp r_inv c T η X y w₀ = w₀ := by
  induction T with
  | zero => rfl
  | succ T ih => simp [logRegGDApprox, ih]

/-- Uniform analytic error bound for `sigmoidApprox r_exp r_inv c z` on `|z| ≤ B_z ≤ 2 ^ r_exp`
with reciprocal radius bound `|1 - c * (1 + expApprox r_exp (-z))| ≤ M_y`. -/
@[expose] noncomputable def sigmoidUniformErr (r_exp r_inv : ℕ) (M_y B_z : ℝ) : ℝ :=
  M_y ^ (2 ^ r_inv) + Real.exp B_z * B_z ^ 2 / 2 ^ r_exp

/-- Single-step `ℓ_∞` Lipschitz growth factor for logistic regression gradient descent. -/
@[expose] noncomputable def logRegLipFactor (d : ℕ) (η B_X : ℝ) : ℝ :=
  1 + |η| * (d : ℝ) * B_X ^ 2 / 4

/-- `T`-step inductive analytic drift bound between `logRegGDApprox` and exact `logRegGD`
(equals `0` when `T = 0` or `n_b = 0`). -/
@[expose] noncomputable def logRegGDDrift (d n_b : ℕ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 0
  | T + 1, η, B_X, ε_sig =>
      if n_b = 0 then 0
      else logRegLipFactor d η B_X * logRegGDDrift d n_b T η B_X ε_sig + |η| * ε_sig * B_X

/-- `Real.sigmoid` is `1 / 4`-Lipschitz on `ℝ`. -/
theorem abs_sigmoid_sub_sigmoid_le (a b : ℝ) :
    |Real.sigmoid a - Real.sigmoid b| ≤ |a - b| / 4 := by
  have hlip : LipschitzWith (1 / 4 : NNReal) Real.sigmoid := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun x => (Real.hasDerivAt_sigmoid x).differentiableAt)
      fun x => ?_
    rw [Real.deriv_sigmoid]
    have hpos := Real.sigmoid_pos x
    have hlt := Real.sigmoid_lt_one x
    have hnn : 0 ≤ Real.sigmoid x * (1 - Real.sigmoid x) := mul_nonneg hpos.le (by linarith)
    have hle : Real.sigmoid x * (1 - Real.sigmoid x) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]
    exact_mod_cast (show ‖Real.sigmoid x * (1 - Real.sigmoid x)‖ ≤ 1 / 4 by
      rwa [Real.norm_eq_abs, abs_of_nonneg hnn])
  have hd := hlip.dist_le_mul a b
  simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hd
  linarith

/-- Uniform analytic bound for `sigmoidApprox r_exp r_inv c z` against `Real.sigmoid z` on
`|z| ≤ B_z` whenever `B_z ≤ 2 ^ r_exp` and `|1 - c * (1 + expApprox r_exp (-z))| ≤ M_y`. -/
theorem abs_sigmoidApprox_sub_sigmoid_le_uniform (r_exp r_inv : ℕ) (c : ℝ) {z B_z M_y : ℝ}
    (hz : |z| ≤ B_z) (hB : B_z ≤ (2 ^ r_exp : ℝ))
    (hM_y : |1 - c * (1 + expApprox r_exp (-z))| ≤ M_y) :
    |sigmoidApprox r_exp r_inv c z - Real.sigmoid z| ≤ sigmoidUniformErr r_exp r_inv M_y B_z := by
  have hz_le : z ≤ (2 ^ r_exp : ℝ) := (le_abs_self z).trans (hz.trans hB)
  have hneg_le : -z ≤ B_z := (neg_le_abs z).trans hz
  have hd_app : 1 ≤ 1 + expApprox r_exp (-z) := by
    linarith [expApprox_nonneg (show -(2 ^ r_exp : ℝ) ≤ -z by linarith)]
  have hd_ex : 1 ≤ 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  have h1 : |1 - c * (1 + expApprox r_exp (-z))| ^ (2 ^ r_inv) / (1 + expApprox r_exp (-z)) ≤
      M_y ^ (2 ^ r_inv) :=
    (div_le_self (by positivity) hd_app).trans (pow_le_pow_left₀ (abs_nonneg _) hM_y _)
  have hsq : z ^ 2 ≤ B_z ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hnum : Real.exp (-z) * z ^ 2 / 2 ^ r_exp ≤ Real.exp B_z * B_z ^ 2 / 2 ^ r_exp :=
    div_le_div_of_nonneg_right
      (mul_le_mul (Real.exp_le_exp.mpr hneg_le) hsq (sq_nonneg z) (Real.exp_pos B_z).le)
      (by positivity)
  have h2 : Real.exp (-z) * z ^ 2 / 2 ^ r_exp /
      ((1 + expApprox r_exp (-z)) * (1 + Real.exp (-z))) ≤
      Real.exp B_z * B_z ^ 2 / 2 ^ r_exp :=
    (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hd_app hd_ex)).trans hnum
  exact (abs_sigmoidApprox_sub_sigmoid_le r_exp r_inv c hz_le).trans (add_le_add h1 h2)

private theorem abs_dot_le_mul {d : ℕ} {a b : Fin d → ℝ} {B_a B_b : ℝ}
    (ha : ∀ k, |a k| ≤ B_a) (hb : ∀ k, |b k| ≤ B_b) :
    |∑ k : Fin d, a k * b k| ≤ (d : ℝ) * (B_a * B_b) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · have hBa : 0 ≤ B_a := (abs_nonneg _).trans (ha ⟨0, Nat.pos_of_ne_zero hd0⟩)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin d, |a k * b k|
        ≤ ∑ _k : Fin d, B_a * B_b := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact mul_le_mul (ha k) (hb k) (abs_nonneg _) hBa
      _ = (d : ℝ) * (B_a * B_b) := by simp

private theorem abs_sigmoidApprox_le {r_exp r_inv : ℕ} {c z M_y : ℝ}
    (hM_y : r_inv ≠ 0 → |1 - c * (1 + expApprox r_exp (-z))| ≤ M_y) :
    |sigmoidApprox r_exp r_inv c z| ≤ |c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) := by
  rw [sigmoidApprox, abs_mul]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [Real.norm_eq_abs] using norm_invApprox_le_of_le (K := ℝ) (r := r_inv)
      (fun hr => by simpa only [Real.norm_eq_abs] using hM_y hr)) (abs_nonneg c)

private theorem logReg_hM_y_prev {d n_b r_exp r_inv T : ℕ} {c η B_w0 B_X B_y M_y : ℝ}
    (hBX : 0 ≤ B_X) (hBy : 0 ≤ B_y)
    (hMy_nn : 0 < T → n_b ≠ 0 → r_inv ≠ 0 → 0 ≤ M_y)
    (hM_y : T.succ ≠ 0 → n_b ≠ 0 → r_inv ≠ 0 → ∀ z : ℝ,
      |z| ≤ (d : ℝ) * ((B_w0 + ((T + 1 - 1 : ℕ) : ℝ) *
        (|η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X)) * B_X) →
      |1 - c * (1 + expApprox r_exp (-z))| ≤ M_y) :
    T ≠ 0 → n_b ≠ 0 → r_inv ≠ 0 → ∀ z : ℝ,
      |z| ≤ (d : ℝ) * ((B_w0 + ((T - 1 : ℕ) : ℝ) *
        (|η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X)) * B_X) →
      |1 - c * (1 + expApprox r_exp (-z))| ≤ M_y := fun hT hne hr z hz =>
  hM_y T.succ_ne_zero hne hr z (hz.trans (by
    have hMsig : 0 ≤ |c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) :=
      mul_nonneg (abs_nonneg c) (Finset.prod_nonneg fun _ _ => by
        have := hMy_nn (Nat.pos_of_ne_zero hT) hne hr
        positivity)
    have hinc : 0 ≤ |η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X := by
      positivity
    have hle : ((T - 1 : ℕ) : ℝ) ≤ ((T + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_right hle hinc) B_w0) hBX)
      (Nat.cast_nonneg d)))

private theorem abs_logRegStepApprox_le {d n_b r_exp r_inv : ℕ} {c η B_w B_X B_y M_y : ℝ}
    {X : Fin n_b → Fin d → ℝ} {y : Fin n_b → ℝ} {w : Fin d → ℝ}
    (hw : ∀ j, |w j| ≤ B_w) (hX : ∀ b j, |X b j| ≤ B_X) (hy : ∀ b, |y b| ≤ B_y)
    (hM_y : n_b ≠ 0 → r_inv ≠ 0 → ∀ b,
      |1 - c * (1 + expApprox r_exp (-(∑ k : Fin d, w k * X b k)))| ≤ M_y) (j : Fin d) :
    |logRegStepApprox r_exp r_inv c η X y w j| ≤
      if n_b = 0 then B_w
      else B_w + |η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X := by
  by_cases hn : n_b = 0
  · subst hn
    simpa [logRegStepApprox] using hw j
  · simp only [ite_eq_right hn, logRegStepApprox]
    have hnb_pos : (0 : ℝ) < n_b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hBy : 0 ≤ B_y := (abs_nonneg _).trans (hy ⟨0, Nat.pos_of_ne_zero hn⟩)
    set M_sig := |c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))
    have hMsig : 0 ≤ M_sig := mul_nonneg (abs_nonneg c) (Finset.prod_nonneg fun i _ => by
      have hMy : 0 ≤ M_y := by
        by_cases hr : r_inv = 0
        · subst hr
          exact i.elim0
        · exact (abs_nonneg _).trans (hM_y hn hr ⟨0, Nat.pos_of_ne_zero hn⟩)
      positivity)
    have hsum : |∑ b : Fin n_b, (-η / (n_b : ℝ)) *
        ((sigmoidApprox r_exp r_inv c (∑ k : Fin d, w k * X b k) - y b) * X b j)| ≤
        |η| * (M_sig + B_y) * B_X := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ b : Fin n_b, |(-η / (n_b : ℝ)) *
              ((sigmoidApprox r_exp r_inv c (∑ k : Fin d, w k * X b k) - y b) * X b j)|
          ≤ ∑ _b : Fin n_b, (|η| / (n_b : ℝ)) * ((M_sig + B_y) * B_X) := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul, abs_div, abs_neg, abs_of_pos hnb_pos, abs_mul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul ((abs_sub _ _).trans (add_le_add
                (abs_sigmoidApprox_le fun hr => hM_y hn hr b) (hy b)))
                (hX b j) (abs_nonneg _) (by linarith))
              (div_nonneg (abs_nonneg η) hnb_pos.le)
        _ = |η| * (M_sig + B_y) * B_X := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hnb_pos.ne']
    exact (abs_add_le _ _).trans (add_le_add (hw j) hsum)

private theorem abs_logRegGDApprox_le {d n_b r_exp r_inv : ℕ} {c η B_w0 B_X B_y M_y : ℝ} :
    ∀ (T : ℕ) (X : Fin T → Fin n_b → Fin d → ℝ) (y : Fin T → Fin n_b → ℝ) (w₀ : Fin d → ℝ),
      (∀ j, |w₀ j| ≤ B_w0) → (∀ t b j, |X t b j| ≤ B_X) → (∀ t b, |y t b| ≤ B_y) →
      (1 < T → n_b ≠ 0 → r_inv ≠ 0 → 0 ≤ M_y) →
      (T ≠ 0 → n_b ≠ 0 → r_inv ≠ 0 → ∀ z : ℝ,
        |z| ≤ (d : ℝ) * ((B_w0 + ((T - 1 : ℕ) : ℝ) *
          (|η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X)) * B_X) →
        |1 - c * (1 + expApprox r_exp (-z))| ≤ M_y) →
      ∀ j, |logRegGDApprox r_exp r_inv c T η X y w₀ j| ≤
        if n_b = 0 then B_w0
        else B_w0 + (T : ℝ) *
          (|η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X)
  | 0, _, _, w₀, hw₀, _, _, _, _, j => by simpa [logRegGDApprox] using hw₀ j
  | T + 1, X, y, w₀, hw₀, hX, hy, hMy_nn, hM_y, j => by
    by_cases hn : n_b = 0
    · subst hn
      simpa [logRegGDApprox] using hw₀ j
    · simp only [ite_eq_right hn, logRegGDApprox]
      have hBy : 0 ≤ B_y := (abs_nonneg _).trans (hy (Fin.last T) ⟨0, Nat.pos_of_ne_zero hn⟩)
      have hBX : 0 ≤ B_X := (abs_nonneg _).trans (hX (Fin.last T) ⟨0, Nat.pos_of_ne_zero hn⟩ j)
      have hM_y_prev := logReg_hM_y_prev hBX hBy (fun hT => hMy_nn (Nat.succ_lt_succ hT)) hM_y
      have hprev := abs_logRegGDApprox_le T (fun t => X t.castSucc) (fun t => y t.castSucc) w₀
        hw₀ (fun t => hX t.castSucc) (fun t => hy t.castSucc)
        (fun hT => hMy_nn (Nat.lt_trans hT (Nat.lt_succ_self T))) hM_y_prev
      simp only [ite_eq_right hn] at hprev
      have hstep := abs_logRegStepApprox_le (r_exp := r_exp) (r_inv := r_inv) (c := c) (η := η)
        hprev (hX (Fin.last T)) (hy (Fin.last T))
        (fun hne hr b => hM_y T.succ_ne_zero hne hr _ (by
          simpa only [Nat.add_sub_cancel] using abs_dot_le_mul hprev (hX (Fin.last T) b))) j
      simp only [ite_eq_right hn] at hstep
      exact hstep.trans_eq (by
        push_cast
        ring)

private theorem abs_logRegStepApprox_sub_logRegStep_le {d n_b r_exp r_inv : ℕ}
    {c η B_X ε_sig δ : ℝ}
    {X : Fin n_b → Fin d → ℝ} {y : Fin n_b → ℝ} {w_app w_ex : Fin d → ℝ}
    (hX : ∀ b j, |X b j| ≤ B_X) (hw : ∀ j, |w_app j - w_ex j| ≤ δ)
    (hsig : ∀ b, |sigmoidApprox r_exp r_inv c (∑ k : Fin d, w_app k * X b k) -
      Real.sigmoid (∑ k : Fin d, w_app k * X b k)| ≤ ε_sig) (j : Fin d) :
    |logRegStepApprox r_exp r_inv c η X y w_app j - logRegStep η X y w_ex j| ≤
      if n_b = 0 then δ else logRegLipFactor d η B_X * δ + |η| * ε_sig * B_X := by
  by_cases hn : n_b = 0
  · subst hn
    simpa [logRegStepApprox, logRegStep, logRegGrad] using hw j
  · simp only [ite_eq_right hn, logRegStepApprox, logRegStep, logRegGrad]
    have hnb_pos : (0 : ℝ) < n_b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [show w_app j + ∑ b : Fin n_b, (-η / (n_b : ℝ)) *
          ((sigmoidApprox r_exp r_inv c (∑ k, w_app k * X b k) - y b) * X b j) -
        (w_ex j - η * (1 / (n_b : ℝ) * ∑ b : Fin n_b,
          (Real.sigmoid (∑ k, w_ex k * X b k) - y b) * X b j)) =
        (w_app j - w_ex j) - (η / (n_b : ℝ)) * ∑ b : Fin n_b,
          (sigmoidApprox r_exp r_inv c (∑ k, w_app k * X b k) -
            Real.sigmoid (∑ k, w_ex k * X b k)) * X b j by
      simp only [← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
      ring]
    have hterm (b : Fin n_b) :
        |(sigmoidApprox r_exp r_inv c (∑ k, w_app k * X b k) -
          Real.sigmoid (∑ k, w_ex k * X b k)) * X b j| ≤
        (ε_sig + (d : ℝ) * (δ * B_X) / 4) * B_X := by
      have hzdiff := abs_dot_le_mul hw (hX b)
      simp only [sub_mul, Finset.sum_sub_distrib] at hzdiff
      have h0 : 0 ≤ δ := (abs_nonneg _).trans (hw j)
      rw [abs_mul]
      exact mul_le_mul ((abs_sub_le _ (Real.sigmoid (∑ k, w_app k * X b k)) _).trans
        (add_le_add (hsig b) ((abs_sigmoid_sub_sigmoid_le _ _).trans
          (div_le_div_of_nonneg_right hzdiff (by norm_num))))) (hX b j) (abs_nonneg _)
        (add_nonneg ((abs_nonneg _).trans (hsig b)) (div_nonneg (mul_nonneg (Nat.cast_nonneg d)
          (mul_nonneg h0 ((abs_nonneg _).trans (hX b j)))) (by norm_num)))
    have hsum := mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun b _ => hterm b).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])))
      (div_nonneg (abs_nonneg η) hnb_pos.le)
    rw [← mul_assoc (|η| / (n_b : ℝ)) (n_b : ℝ), div_mul_cancel₀ _ hnb_pos.ne'] at hsum
    exact (abs_sub _ _).trans (by
      rw [abs_mul, abs_div, abs_of_pos hnb_pos]
      exact (add_le_add (hw j) hsum).trans_eq (by
        simp only [logRegLipFactor]
        ring))

private theorem sigmoidUniformErr_mono {r_exp r_inv : ℕ} {M_y a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    sigmoidUniformErr r_exp r_inv M_y a ≤ sigmoidUniformErr r_exp r_inv M_y b :=
  add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul (Real.exp_le_exp.mpr hab) (pow_le_pow_left₀ ha hab 2) (sq_nonneg _)
      (Real.exp_pos _).le) (by positivity)) _

private theorem logRegGDDrift_mono {d n_b : ℕ} {η B_X ε₁ ε₂ : ℝ}
    (hBX : 0 ≤ B_X) (hε : ε₁ ≤ ε₂) :
    ∀ k, logRegGDDrift d n_b k η B_X ε₁ ≤ logRegGDDrift d n_b k η B_X ε₂
  | 0 => by simp [logRegGDDrift]
  | k + 1 => by
      by_cases hn : n_b = 0
      · simp [logRegGDDrift, hn]
      · simp only [logRegGDDrift, ite_eq_right hn]
        have hL : 0 ≤ logRegLipFactor d η B_X := by
          unfold logRegLipFactor
          positivity
        exact add_le_add (mul_le_mul_of_nonneg_left (logRegGDDrift_mono hBX hε k) hL)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε (abs_nonneg η)) hBX)

/-- `T`-step analytic drift bound comparing `logRegGDApprox` against exact `logRegGD` under
uniform bounds on the input weights, features, labels, and reciprocal radius. -/
theorem abs_logRegGDApprox_sub_logRegGD_le {d n_b r_exp r_inv : ℕ} {c η B_w0 B_X B_y M_y : ℝ} :
    ∀ (T : ℕ) (X : Fin T → Fin n_b → Fin d → ℝ) (y : Fin T → Fin n_b → ℝ) (w₀ : Fin d → ℝ),
      (T ≠ 0 → n_b ≠ 0 → ∀ j, |w₀ j| ≤ B_w0) →
      (∀ t b j, |X t b j| ≤ B_X) → (∀ t b, |y t b| ≤ B_y) →
      (1 < T → n_b ≠ 0 → r_inv ≠ 0 → 0 ≤ M_y) →
      (T ≠ 0 → n_b ≠ 0 → ∀ z : ℝ,
        |z| ≤ (d : ℝ) * ((B_w0 + ((T - 1 : ℕ) : ℝ) *
          (|η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X)) * B_X) →
        |1 - c * (1 + expApprox r_exp (-z))| ≤ M_y) →
      (T ≠ 0 → n_b ≠ 0 →
        (d : ℝ) * ((B_w0 + ((T - 1 : ℕ) : ℝ) *
          (|η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X)) * B_X) ≤
          (2 ^ r_exp : ℝ)) →
      ∀ j, |logRegGDApprox r_exp r_inv c T η X y w₀ j - logRegGD T η X y w₀ j| ≤
        logRegGDDrift d n_b T η B_X
          (sigmoidUniformErr r_exp r_inv M_y
            ((d : ℝ) * ((B_w0 + ((T - 1 : ℕ) : ℝ) *
              (|η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X)) * B_X)))
  | 0, _, _, _, _, _, _, _, _, _, j => by simp [logRegGDApprox, logRegGD, logRegGDDrift]
  | T + 1, X, y, w₀, hw₀, hX, hy, hMy_nn, hM_y, hB_z, j => by
    by_cases hn : n_b = 0
    · subst hn
      simp [logRegGDApprox, logRegGD, logRegGDDrift]
    · set inc := |η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X
      set BzT := (d : ℝ) * ((B_w0 + ((T - 1 : ℕ) : ℝ) * inc) * B_X)
      set BzS := (d : ℝ) * ((B_w0 + (T : ℝ) * inc) * B_X)
      have hBX : 0 ≤ B_X := (abs_nonneg _).trans (hX (Fin.last T) ⟨0, Nat.pos_of_ne_zero hn⟩ j)
      have hBy : 0 ≤ B_y := (abs_nonneg _).trans (hy (Fin.last T) ⟨0, Nat.pos_of_ne_zero hn⟩)
      have hBw0 : 0 ≤ B_w0 := (abs_nonneg _).trans (hw₀ T.succ_ne_zero hn j)
      have hBz : 0 ≤ BzT ∧ BzT ≤ BzS := by
        cases T with
        | zero => exact ⟨by simpa [BzT] using mul_nonneg (Nat.cast_nonneg d) (mul_nonneg hBw0 hBX),
            by simp [BzT, BzS]⟩
        | succ T' =>
          have hinc : 0 ≤ inc := mul_nonneg (mul_nonneg (abs_nonneg η) (add_nonneg
            (mul_nonneg (abs_nonneg c) (Finset.prod_nonneg fun i _ =>
              if hr : r_inv = 0 then (hr ▸ i).elim0
              else add_nonneg zero_le_one (pow_nonneg (hMy_nn (by omega) hn hr) _))) hBy)) hBX
          exact ⟨by positivity, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (add_le_add_right (mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.sub_le (T' + 1) 1) hinc) B_w0) hBX) (Nat.cast_nonneg d)⟩
      have hprev_eq := abs_logRegGDApprox_sub_logRegGD_le T (fun t => X t.castSucc)
        (fun t => y t.castSucc) w₀ (fun _ hne => hw₀ T.succ_ne_zero hne)
        (fun t => hX t.castSucc) (fun t => hy t.castSucc)
        (fun hT => hMy_nn (Nat.lt_trans hT (Nat.lt_succ_self T)))
        (fun _ hne z hz => hM_y T.succ_ne_zero hne z (hz.trans (by simpa [BzS] using hBz.2)))
        (fun _ hne => hBz.2.trans (by simpa [BzS] using hB_z T.succ_ne_zero hne))
      have hprev_abs := abs_logRegGDApprox_le (r_exp := r_exp) (r_inv := r_inv) (c := c) (η := η)
        T (fun t => X t.castSucc) (fun t => y t.castSucc) w₀ (hw₀ T.succ_ne_zero hn)
        (fun t => hX t.castSucc) (fun t => hy t.castSucc)
        (fun hT => hMy_nn (Nat.lt_trans hT (Nat.lt_succ_self T)))
        (logReg_hM_y_prev hBX hBy (fun hT => hMy_nn (Nat.succ_lt_succ hT))
          fun hT hne _ => hM_y hT hne)
      simp only [ite_eq_right hn] at hprev_abs
      have hdot (b : Fin n_b) := abs_dot_le_mul hprev_abs (hX (Fin.last T) b)
      have hε_mono := sigmoidUniformErr_mono (r_exp := r_exp) (r_inv := r_inv) (M_y := M_y)
        hBz.1 hBz.2
      simpa only [logRegGDApprox, logRegGD, logRegGDDrift, ite_eq_right hn, Nat.add_sub_cancel]
        using abs_logRegStepApprox_sub_logRegStep_le (η := η) (y := y (Fin.last T))
          (hX (Fin.last T)) (fun j' => (hprev_eq j').trans (logRegGDDrift_mono hBX hε_mono T))
          (fun b => abs_sigmoidApprox_sub_sigmoid_le_uniform r_exp r_inv c
            (by simpa [BzS] using hdot b) (by simpa [BzS] using hB_z T.succ_ne_zero hn)
            (hM_y T.succ_ne_zero hn _ (by simpa [BzS] using hdot b))) j

/-! ### 2. Fully Encrypted Mini-Batch Logistic Regression in Leveled CKKS -/

/-- Canonical-embedding `ℓ_∞` error bound for one encrypted mini-batch logistic regression step
`ckksLogRegStep` from level `ℓ + r_exp + r_inv + 6` to level `ℓ`. -/
@[expose] noncomputable def ckksLogRegStepErr {m : ℕ} (P : LeveledParams m)
    (n_b r_exp r_inv : ℕ) (c η B_w B_X B_y B_z M_y : ℝ) (ℓ : ℕ)
    (E_w E_X E_y : ℝ) : ℝ :=
  let E_w_al := dropLevelsErr P B_w (r_exp + r_inv + 6) ℓ E_w
  if n_b = 0 then E_w_al
  else
    let ℓ_prod := ℓ + r_exp + r_inv + 5
    let M_sig := |c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))
    let E_p :=
      if r_inv = 0 then (1 / 2 : ℝ)
      else
        let E_prod := mulRescaleErr P ℓ_prod B_w B_X E_w E_X
        let E_z := ckksTotalSumsErr m (m - 1) P.b (P.ksLen ℓ_prod) P.kskBound E_prod
        ckksSigmoidErr P r_exp r_inv c B_z M_y (ℓ + 2) E_z
    let E_y_al := dropLevelsErr P B_y (r_exp + r_inv + 4) (ℓ + 2) E_y
    let E_X_al := dropLevelsErr P B_X (r_exp + r_inv + 4) (ℓ + 2) E_X
    let E_g := mulRescaleErr P (ℓ + 1) (M_sig + B_y) B_X (E_p + E_y_al) E_X_al
    let E_upd := linCombErr P ℓ (fun _ : Fin n_b => -η / (n_b : ℝ)) ((M_sig + B_y) * B_X) E_g
    E_w_al + E_upd

/-- Canonical-embedding `ℓ_∞` error bound for `T`-step encrypted mini-batch logistic regression
`ckksLogRegGD` from level `ℓ + T * (r_exp + r_inv + 6)` to level `ℓ`. -/
@[expose] noncomputable def ckksLogRegGDErr {m : ℕ} (P : LeveledParams m)
    (n_b r_exp r_inv : ℕ) (c η B_w0 B_X B_y M_y : ℝ) :
    ℕ → ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, E_w0, _, _ => E_w0
  | T + 1, ℓ, E_w0, E_X, E_y =>
      let D := r_exp + r_inv + 6
      let M_sig := |c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))
      let B_w := if n_b = 0 then B_w0 else B_w0 + (T : ℝ) * (|η| * (M_sig + B_y) * B_X)
      let B_z := ((2 ^ m / 2 : ℕ) : ℝ) * (B_w * B_X)
      let E_prev := ckksLogRegGDErr P n_b r_exp r_inv c η B_w0 B_X B_y M_y T (ℓ + D) E_w0 E_X E_y
      ckksLogRegStepErr P n_b r_exp r_inv c η B_w B_X B_y B_z M_y ℓ E_prev E_X E_y

/-- One fully encrypted mini-batch logistic regression gradient descent step consuming
`r_exp + r_inv + 6` levels. When `n_b = 0`, returns only level-aligned `ct_w`; when `r_inv = 0`,
short-circuits the sigmoid branch to `ckksScalar P (ℓ + 2) c`. -/
noncomputable def ckksLogRegStep {m n_b : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r_exp r_inv ℓ : ℕ)
    (rotKeys : Fin (m - 1) →
      KeySwitchKey (2 ^ m) (P.q (ℓ + r_exp + r_inv + 5)) (P.ksLen (ℓ + r_exp + r_inv + 5)))
    (c η : ℝ)
    (ct_X ct_y : Fin n_b → Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 6)))
    (ct_w : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 6))) :
    Ciphertext (2 ^ m) (P.q ℓ) :=
  let ct_w_al := RLWE.materializeCiphertext (ckksDropLevels P (r_exp + r_inv + 6) ℓ
    (congrArg P.q (show ℓ + r_exp + r_inv + 6 = ℓ + (r_exp + r_inv + 6) by omega) ▸ ct_w))
  if n_b = 0 then ct_w_al
  else
    let ℓ_prod := ℓ + r_exp + r_inv + 5
    let ct_g := (Vector.ofFn fun b : Fin n_b =>
      let ct_p : Ciphertext (2 ^ m) (P.q (ℓ + 2)) :=
        if r_inv = 0 then
          RLWE.materializeCiphertext (ckksScalar P (ℓ + 2) c)
        else
          let ct_prod := RLWE.materializeCiphertext (mulRescale P rlk ℓ_prod ct_w (ct_X b))
          let ct_z := RLWE.materializeCiphertext (totalSumsCt P.b (P.ksLen ℓ_prod) rotKeys ct_prod)
          RLWE.materializeCiphertext (ckksSigmoid P rlk r_exp r_inv c (ℓ + 2)
            (congrArg P.q (show ℓ_prod = (ℓ + 2) + r_exp + r_inv + 3 by omega) ▸ ct_z))
      let ct_y_al := RLWE.materializeCiphertext (ckksDropLevels P (r_exp + r_inv + 4) (ℓ + 2)
        (congrArg P.q (show ℓ + r_exp + r_inv + 6 = (ℓ + 2) + (r_exp + r_inv + 4) by omega) ▸
          ct_y b))
      let ct_X_al := RLWE.materializeCiphertext (ckksDropLevels P (r_exp + r_inv + 4) (ℓ + 2)
        (congrArg P.q (show ℓ + r_exp + r_inv + 6 = (ℓ + 2) + (r_exp + r_inv + 4) by omega) ▸
          ct_X b))
      let ct_resid := RLWE.materializeCiphertext (ct_p - ct_y_al)
      RLWE.materializeCiphertext (mulRescale P rlk (ℓ + 1) ct_resid ct_X_al)).get
    let ct_upd := RLWE.materializeCiphertext
      (ckksLinCombRescale P ℓ (fun _ : Fin n_b => -η / (n_b : ℝ)) ct_g)
    RLWE.materializeCiphertext (ct_w_al + ct_upd)

/-- Multi-step fully encrypted mini-batch logistic regression gradient descent over `T` batches,
consuming `T * (r_exp + r_inv + 6)` levels from `ℓ + T * (r_exp + r_inv + 6)` to `ℓ`. -/
noncomputable def ckksLogRegGD {m n_b : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (rotKeys : (k : ℕ) → Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (r_exp r_inv : ℕ) (c η : ℝ) :
    (T ℓ : ℕ) →
    ((t : Fin T) → Fin n_b →
      Ciphertext (2 ^ m) (P.q (ℓ + (T - t.val) * (r_exp + r_inv + 6)))) →
    ((t : Fin T) → Fin n_b →
      Ciphertext (2 ^ m) (P.q (ℓ + (T - t.val) * (r_exp + r_inv + 6)))) →
    Ciphertext (2 ^ m) (P.q (ℓ + T * (r_exp + r_inv + 6))) →
    Ciphertext (2 ^ m) (P.q ℓ)
  | 0, ℓ, _, _, ct_w =>
      congrArg P.q (show ℓ + 0 * (r_exp + r_inv + 6) = ℓ by simp) ▸ ct_w
  | T + 1, ℓ, ct_X, ct_y, ct_w =>
      let D := r_exp + r_inv + 6
      let castBatch (cts : (t : Fin (T + 1)) → Fin n_b →
          Ciphertext (2 ^ m) (P.q (ℓ + (T + 1 - t.val) * D))) :
          (t : Fin T) → Fin n_b →
            Ciphertext (2 ^ m) (P.q ((ℓ + D) + (T - t.val) * D)) := fun t b =>
        congrArg P.q (show ℓ + (T + 1 - t.castSucc.val) * D = (ℓ + D) + (T - t.val) * D by
          have hsub : T + 1 - t.val = (T - t.val) + 1 := by omega
          simp only [Fin.val_castSucc, hsub, add_mul, one_mul]
          omega) ▸ cts t.castSucc b
      let ct_w_prev := RLWE.materializeCiphertext
        (ckksLogRegGD P rlk rotKeys r_exp r_inv c η T (ℓ + D) (castBatch ct_X) (castBatch ct_y)
          (congrArg P.q (show ℓ + (T + 1) * D = (ℓ + D) + T * D by
            rw [Nat.succ_mul]
            omega) ▸ ct_w))
      let castLast (cts : (t : Fin (T + 1)) → Fin n_b →
          Ciphertext (2 ^ m) (P.q (ℓ + (T + 1 - t.val) * D))) :
          Fin n_b → Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 6)) := fun b =>
        congrArg P.q (show ℓ + (T + 1 - (Fin.last T).val) * D = ℓ + r_exp + r_inv + 6 by
          simp [D]
          omega) ▸ cts (Fin.last T) b
      RLWE.materializeCiphertext
        (ckksLogRegStep P rlk r_exp r_inv ℓ (rotKeys (ℓ + r_exp + r_inv + 5)) c η
          (castLast ct_X) (castLast ct_y)
          (congrArg P.q (show ℓ + D = ℓ + r_exp + r_inv + 6 by omega) ▸ ct_w_prev))

private theorem ckksLogRegPred_phase_and_error_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk)
    (rotKeys : Fin (m - 1) →
      KeySwitchKey (2 ^ m) (P.q (ℓ + r_exp + r_inv + 5)) (P.ksLen (ℓ + r_exp + r_inv + 5)))
    (e_rot : Fin (m - 1) → Fin (P.ksLen (ℓ + r_exp + r_inv + 5)) → Negacyclic ℤ (2 ^ m))
    (hrot : r_inv ≠ 0 → ∀ r : Fin (m - 1),
      IsKSK P.b (castPoly (q := P.q (ℓ + r_exp + r_inv + 5)) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q (ℓ + r_exp + r_inv + 5)) s_key))
        (rotKeys r) (e_rot r))
    (he_rot : r_inv ≠ 0 → ∀ r j i, |(e_rot r j).coeffs i| ≤ P.kskBound)
    (c : ℝ) (ct_x ct_w : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 6)))
    (v_x v_w : Negacyclic ℤ (2 ^ m)) (x w : Fin (2 ^ m / 2) → ℝ)
    {B_w B_X B_z M_y E_w E_X : ℝ}
    (hph_w : ct_w.phase (castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) s_key) =
      castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) v_w)
    (hph_x : ct_x.phase (castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) s_key) =
      castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) v_x)
    (hw : ∀ j, |w j| ≤ B_w) (hx : ∀ j, |x j| ≤ B_X)
    (hz : r_inv ≠ 0 → |∑ k, w k * x k| ≤ B_z)
    (hM_y : r_inv ≠ 0 → |1 - c * (1 + expApprox r_exp (-(∑ k, w k * x k)))| ≤ M_y)
    (hE_w : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_w j -
      (P.Δ (ℓ + r_exp + r_inv + 6) : ℂ) * (w j : ℂ)‖ ≤ E_w)
    (hE_x : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_x j -
      (P.Δ (ℓ + r_exp + r_inv + 6) : ℂ) * (x j : ℂ)‖ ≤ E_X) :
    let ct_p : Ciphertext (2 ^ m) (P.q (ℓ + 2)) :=
      if r_inv = 0 then RLWE.materializeCiphertext (ckksScalar P (ℓ + 2) c)
      else
        let ℓ_prod := ℓ + r_exp + r_inv + 5
        let ct_prod := RLWE.materializeCiphertext (mulRescale P rlk ℓ_prod ct_w ct_x)
        let ct_z := RLWE.materializeCiphertext (totalSumsCt P.b (P.ksLen ℓ_prod) rotKeys ct_prod)
        RLWE.materializeCiphertext (ckksSigmoid P rlk r_exp r_inv c (ℓ + 2)
          (congrArg P.q (show ℓ_prod = (ℓ + 2) + r_exp + r_inv + 3 by omega) ▸ ct_z))
    ∃ v_p : Negacyclic ℤ (2 ^ m),
      ct_p.phase (castPoly (q := P.q (ℓ + 2)) s_key) = castPoly (q := P.q (ℓ + 2)) v_p ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_p j -
        (P.Δ (ℓ + 2) : ℂ) * (sigmoidApprox r_exp r_inv c (∑ k, w k * x k) : ℂ)‖ ≤
        if r_inv = 0 then (1 / 2 : ℝ)
        else ckksSigmoidErr P r_exp r_inv c B_z M_y (ℓ + 2)
          (ckksTotalSumsErr m (m - 1) P.b (P.ksLen (ℓ + r_exp + r_inv + 5)) P.kskBound
            (mulRescaleErr P (ℓ + r_exp + r_inv + 5) B_w B_X E_w E_X)) := by
  by_cases hr : r_inv = 0
  · subst hr
    obtain ⟨v_c, hp_c, he_c⟩ := ckksScalar_phase_and_error_le P (ℓ := ℓ + 2) s_key c
    exact ⟨v_c, by simpa only [↓reduceIte, RLWE.materializeCiphertext_eq] using hp_c,
      fun j => by simpa only [↓reduceIte, sigmoidApprox_zero_right] using he_c j⟩
  · have hℓ_prod : (ℓ + 2) + r_exp + r_inv + 3 = ℓ + r_exp + r_inv + 5 := by omega
    obtain ⟨v_pr, hp_pr, he_pr⟩ := mulRescale_phase_and_error_le_of_validRelinKeys P hrlk
      (ℓ := ℓ + r_exp + r_inv + 5) ct_w ct_x v_w v_x (fun j => (w j : ℂ)) (fun j => (x j : ℂ))
      (fun j => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hw j)
      (fun j => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hx j)
      hph_w hph_x hE_w hE_x
    rw [← RLWE.materializeCiphertext_eq (mulRescale P rlk _ ct_w ct_x)] at hp_pr
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨v_p, hp_p, _⟩ := ckksSigmoid_phase_and_error_le P (ℓ := ℓ + 2) (fun _ => hrlk) c _
        v_pr (fun _ => ∑ k, w k * x k) (B := B_z) (M_y := M_y) (E_in := 0)
        (fun _ => (phase_cast_level P hℓ_prod.symm (t := fun _ => ∑ k, w k * x k) (E := 0)
          (by simpa only [RLWE.materializeCiphertext_eq, Nat.zero_sub, totalSumsCt_zero]
            using hp_pr)
          (fun j => j.elim0)).1) (fun _ j => j.elim0) (fun _ j => j.elim0) (fun _ j => j.elim0)
      exact ⟨v_p, by simpa only [ite_eq_right hr, RLWE.materializeCiphertext_eq,
        Nat.zero_sub, totalSumsCt_zero] using hp_p, fun j => j.elim0⟩
    · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
      obtain ⟨v_z, hp_z, he_z⟩ := ckksTotalSums_phase_and_error_le hm P.b _ P.kskBound
        (fun _ => P.q_pos _) (fun _ => P.q_le_gadget _) (castPoly s_key) rotKeys e_rot
        (hrot hr) (he_rot hr) _ v_pr (fun j => ((w j * x j : ℝ) : ℂ)) hp_pr
        (fun j => by simpa only [Complex.ofReal_mul] using he_pr j)
      rw [← RLWE.materializeCiphertext_eq (totalSumsCt P.b _ rotKeys _)] at hp_z
      obtain ⟨hp_zc, he_zc⟩ := phase_cast_level P hℓ_prod.symm hp_z fun j => by
        simpa only [← Complex.ofReal_sum, sum_rot_eq_sum hm (fun i => ((w i * x i : ℝ) : ℂ)) j]
          using he_z j
      obtain ⟨v_p, hp_p, he_p⟩ := ckksSigmoid_phase_and_error_le P (ℓ := ℓ + 2) (fun _ => hrlk) c
        _ v_z (fun _ => ∑ k, w k * x k) (fun _ => hp_zc) (fun _ _ => hz hr) (fun _ => he_zc)
        (fun _ _ => hM_y hr)
      exact ⟨v_p, by simpa only [ite_eq_right hr, RLWE.materializeCiphertext_eq] using hp_p,
        fun j => by simpa only [ite_eq_right hr] using he_p j⟩

private theorem ckksLogRegSample_phase_and_error_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hvalid : P.ValidRelinKeys s_key rlk)
    (rotKeys : Fin (m - 1) →
      KeySwitchKey (2 ^ m) (P.q (ℓ + r_exp + r_inv + 5)) (P.ksLen (ℓ + r_exp + r_inv + 5)))
    (hrot : r_inv ≠ 0 → ∀ r : Fin (m - 1),
      ∃ e_rot : Fin (P.ksLen (ℓ + r_exp + r_inv + 5)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly (q := P.q (ℓ + r_exp + r_inv + 5)) s_key)
          (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
            (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q (ℓ + r_exp + r_inv + 5)) s_key))
          (rotKeys r) e_rot ∧
        ∀ j i, |(e_rot j).coeffs i| ≤ P.kskBound)
    (c : ℝ) (ct_x ct_y ct_w : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 6)))
    (v_x v_y v_w : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) (y : ℝ)
    (w : Fin (2 ^ m / 2) → ℝ) {B_w B_X B_y B_z M_y E_w E_X E_y : ℝ}
    (hph_w : ct_w.phase (castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) s_key) =
      castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) v_w)
    (hph_x : ct_x.phase (castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) s_key) =
      castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) v_x)
    (hph_y : ct_y.phase (castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) s_key) =
      castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) v_y)
    (hw : ∀ j, |w j| ≤ B_w) (hx : ∀ j, |x j| ≤ B_X) (hy : |y| ≤ B_y)
    (hz : r_inv ≠ 0 → |∑ k, w k * x k| ≤ B_z)
    (hM_y : r_inv ≠ 0 → |1 - c * (1 + expApprox r_exp (-(∑ k, w k * x k)))| ≤ M_y)
    (hE_w : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_w j -
      (P.Δ (ℓ + r_exp + r_inv + 6) : ℂ) * (w j : ℂ)‖ ≤ E_w)
    (hE_x : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_x j -
      (P.Δ (ℓ + r_exp + r_inv + 6) : ℂ) * (x j : ℂ)‖ ≤ E_X)
    (hE_y : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_y j -
      (P.Δ (ℓ + r_exp + r_inv + 6) : ℂ) * (y : ℂ)‖ ≤ E_y) :
    let hℓ_al : ℓ + r_exp + r_inv + 6 = (ℓ + 2) + (r_exp + r_inv + 4) := by omega
    let M_sig := |c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))
    let E_p : ℝ :=
      if r_inv = 0 then (1 / 2 : ℝ)
      else ckksSigmoidErr P r_exp r_inv c B_z M_y (ℓ + 2)
        (ckksTotalSumsErr m (m - 1) P.b (P.ksLen (ℓ + r_exp + r_inv + 5)) P.kskBound
          (mulRescaleErr P (ℓ + r_exp + r_inv + 5) B_w B_X E_w E_X))
    let E_g := mulRescaleErr P (ℓ + 1) (M_sig + B_y) B_X
      (E_p + dropLevelsErr P B_y (r_exp + r_inv + 4) (ℓ + 2) E_y)
      (dropLevelsErr P B_X (r_exp + r_inv + 4) (ℓ + 2) E_X)
    let ct_p := if r_inv = 0 then RLWE.materializeCiphertext (ckksScalar P (ℓ + 2) c)
      else RLWE.materializeCiphertext (ckksSigmoid P rlk r_exp r_inv c (ℓ + 2)
        (congrArg P.q (show ℓ + r_exp + r_inv + 5 = (ℓ + 2) + r_exp + r_inv + 3 by omega) ▸
          RLWE.materializeCiphertext (totalSumsCt P.b _ rotKeys
            (RLWE.materializeCiphertext (mulRescale P rlk _ ct_w ct_x)))))
    let ct_y_al := RLWE.materializeCiphertext (ckksDropLevels P (r_exp + r_inv + 4) (ℓ + 2)
      (congrArg P.q hℓ_al ▸ ct_y))
    let ct_x_al := RLWE.materializeCiphertext (ckksDropLevels P (r_exp + r_inv + 4) (ℓ + 2)
      (congrArg P.q hℓ_al ▸ ct_x))
    ∃ v_g : Negacyclic ℤ (2 ^ m),
      (RLWE.materializeCiphertext (mulRescale P rlk (ℓ + 1)
        (RLWE.materializeCiphertext (ct_p - ct_y_al)) ct_x_al)).phase (castPoly s_key) =
        castPoly v_g ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_g j -
        (P.Δ (ℓ + 1) : ℂ) * (((sigmoidApprox r_exp r_inv c (∑ k, w k * x k) - y) *
          x j : ℝ) : ℂ)‖ ≤ E_g := by
  intro hℓ_al M_sig E_p E_g ct_p ct_y_al ct_x_al
  let e_rot r := if hr : r_inv = 0 then fun _ => 0 else (hrot hr r).choose
  obtain ⟨v_p, hp_p, he_p⟩ := ckksLogRegPred_phase_and_error_le P hvalid rotKeys e_rot
    (fun hr r => by simpa only [e_rot, dite_eq_right hr] using (hrot hr r).choose_spec.1)
    (fun hr r j i => by simpa only [e_rot, dite_eq_right hr] using (hrot hr r).choose_spec.2 j i)
    c ct_x ct_w v_x v_w x w hph_w hph_x hw hx hz hM_y hE_w hE_x
  obtain ⟨hp_y0, he_y0⟩ := phase_cast_level P hℓ_al hph_y hE_y
  obtain ⟨v_ya, hp_ya, he_ya⟩ := ckksDropLevels_phase_and_error_le P _ (ℓ + 2)
    (fun _ => hvalid.secret_le) _ v_y (fun _ => y) (fun _ _ => hy) hp_y0 he_y0
  obtain ⟨hp_x0, he_x0⟩ := phase_cast_level P hℓ_al hph_x hE_x
  obtain ⟨v_xa, hp_xa, he_xa⟩ := ckksDropLevels_phase_and_error_le P _ (ℓ + 2)
    (fun _ => hvalid.secret_le) _ v_x x (fun _ => hx) hp_x0 he_x0
  have hM_res (_ : Fin (2 ^ m / 2)) :
      ‖((sigmoidApprox r_exp r_inv c (∑ k, w k * x k) - y : ℝ) : ℂ)‖ ≤ M_sig + B_y := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (abs_sigmoidApprox_le hM_y) hy)
  obtain ⟨v_g, hp_g, he_g⟩ := mulRescale_phase_and_error_le_of_validRelinKeys P hvalid
    (ℓ := ℓ + 1) (RLWE.materializeCiphertext (ct_p - ct_y_al)) ct_x_al (v_p - v_ya) v_xa
    _ (fun j => (x j : ℂ)) hM_res (fun j => by simpa [Complex.norm_real] using hx j)
    (by rw [RLWE.materializeCiphertext_eq, Ciphertext.phase_sub, hp_p,
          show ct_y_al.phase (castPoly s_key) = castPoly v_ya from by
            simpa only [ct_y_al, RLWE.materializeCiphertext_eq] using hp_ya, map_sub])
    (by simpa only [ct_x_al, RLWE.materializeCiphertext_eq] using hp_xa)
    (fun j => by rw [map_sub, Pi.sub_apply, Complex.ofReal_sub, mul_sub, sub_sub_sub_comm]
                 exact (norm_sub_le _ _).trans (add_le_add (he_p j) (he_ya j))) he_xa
  exact ⟨v_g, by simpa only [RLWE.materializeCiphertext_eq] using hp_g,
    fun j => by simpa only [Complex.ofReal_mul] using he_g j⟩

/-- Phase identity and canonical-embedding `ℓ_∞` error bound for one fully encrypted mini-batch
logistic regression step `ckksLogRegStep` against `logRegStepApprox`. -/
theorem ckksLogRegStep_phase_and_error_le {m n_b r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hs : n_b = 0 → ∀ i, |s_key.coeffs i| ≤ P.secretBound)
    (hrlk : n_b ≠ 0 → P.ValidRelinKeys s_key rlk)
    (rotKeys : Fin (m - 1) →
      KeySwitchKey (2 ^ m) (P.q (ℓ + r_exp + r_inv + 5)) (P.ksLen (ℓ + r_exp + r_inv + 5)))
    (hrot : n_b ≠ 0 → r_inv ≠ 0 → ∀ r : Fin (m - 1),
      ∃ e_rot : Fin (P.ksLen (ℓ + r_exp + r_inv + 5)) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly (q := P.q (ℓ + r_exp + r_inv + 5)) s_key)
          (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
            (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q (ℓ + r_exp + r_inv + 5)) s_key))
          (rotKeys r) e_rot ∧
        ∀ j i, |(e_rot j).coeffs i| ≤ P.kskBound)
    (c η : ℝ) (ct_X ct_y : Fin n_b → Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 6)))
    (ct_w : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + r_inv + 6)))
    (v_X v_y : Fin n_b → Negacyclic ℤ (2 ^ m)) (v_w : Negacyclic ℤ (2 ^ m))
    (X : Fin n_b → Fin (2 ^ m / 2) → ℝ) (y : Fin n_b → ℝ) (w : Fin (2 ^ m / 2) → ℝ)
    {B_w B_X B_y B_z M_y E_w E_X E_y : ℝ}
    (hph_w : ct_w.phase (castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) s_key) =
      castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) v_w)
    (hph_X : ∀ b, (ct_X b).phase (castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) s_key) =
      castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) (v_X b))
    (hph_y : ∀ b, (ct_y b).phase (castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) s_key) =
      castPoly (q := P.q (ℓ + r_exp + r_inv + 6)) (v_y b))
    (hw : ∀ j, |w j| ≤ B_w) (hX : ∀ b j, |X b j| ≤ B_X) (hy : ∀ b, |y b| ≤ B_y)
    (hz : r_inv ≠ 0 → ∀ b, |∑ k, w k * X b k| ≤ B_z)
    (hM_y : n_b ≠ 0 → r_inv ≠ 0 → ∀ b,
      |1 - c * (1 + expApprox r_exp (-(∑ k, w k * X b k)))| ≤ M_y)
    (hE_w : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_w j -
      (P.Δ (ℓ + r_exp + r_inv + 6) : ℂ) * (w j : ℂ)‖ ≤ E_w)
    (hE_X : ∀ b j, ‖embedInt (pow_ne_zero m two_ne_zero) (v_X b) j -
      (P.Δ (ℓ + r_exp + r_inv + 6) : ℂ) * (X b j : ℂ)‖ ≤ E_X)
    (hE_y : ∀ b j, ‖embedInt (pow_ne_zero m two_ne_zero) (v_y b) j -
      (P.Δ (ℓ + r_exp + r_inv + 6) : ℂ) * (y b : ℂ)‖ ≤ E_y) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksLogRegStep P rlk r_exp r_inv ℓ rotKeys c η ct_X ct_y ct_w).phase
        (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * (logRegStepApprox r_exp r_inv c η X y w j : ℂ)‖ ≤
        ckksLogRegStepErr P n_b r_exp r_inv c η B_w B_X B_y B_z M_y ℓ E_w E_X E_y := by
  have hs_all : ∀ i, |s_key.coeffs i| ≤ P.secretBound :=
    if hn : n_b = 0 then hs hn else (hrlk hn).secret_le
  have hℓ_w : ℓ + r_exp + r_inv + 6 = ℓ + (r_exp + r_inv + 6) := by omega
  obtain ⟨hp_w0, he_w0⟩ := phase_cast_level P hℓ_w hph_w hE_w
  obtain ⟨v_w_al, hp_w_al, he_w_al⟩ := ckksDropLevels_phase_and_error_le P (r_exp + r_inv + 6) ℓ
    (fun _ => hs_all) (congrArg P.q hℓ_w ▸ ct_w) v_w w (fun _ => hw) hp_w0 he_w0
  rw [← RLWE.materializeCiphertext_eq (ckksDropLevels P _ ℓ _)] at hp_w_al
  by_cases hn : n_b = 0
  · subst hn
    exact ⟨v_w_al, by simpa only [ckksLogRegStep, ↓reduceIte] using hp_w_al,
      fun j => by
        simpa only [ckksLogRegStepErr, ↓reduceIte, logRegStepApprox_zero_batch] using he_w_al j⟩
  · have hvalid := hrlk hn
    choose v_g hp_g he_g using fun b => ckksLogRegSample_phase_and_error_le P hvalid rotKeys
      (hrot hn) c (ct_X b) (ct_y b) ct_w (v_X b) (v_y b) v_w (X b) (y b) w hph_w (hph_X b)
      (hph_y b) hw (hX b) (hy b) (fun hr => hz hr b) (fun hr => hM_y hn hr b) hE_w (hE_X b) (hE_y b)
    have hM_g (b : Fin n_b) (j : Fin (2 ^ m / 2)) :
        |(sigmoidApprox r_exp r_inv c (∑ k, w k * X b k) - y b) * X b j| ≤
        (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X := by
      have hs_b := abs_sigmoidApprox_le fun hr => hM_y hn hr b
      rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add hs_b (hy b))) (hX b j) (abs_nonneg _)
        (add_nonneg ((abs_nonneg _).trans hs_b) ((abs_nonneg _).trans (hy b)))
    obtain ⟨v_upd, hp_upd, he_upd⟩ := ckksLinCombRescale_phase_and_error_le P
      (fun _ => hvalid.secret_le) (fun _ : Fin n_b => -η / (n_b : ℝ)) _ v_g
      (fun b j => (sigmoidApprox r_exp r_inv c (∑ k, w k * X b k) - y b) * X b j) hM_g hp_g he_g
    exact ⟨v_w_al + v_upd, by
      rw [ckksLogRegStep, ite_eq_right hn, RLWE.materializeCiphertext_eq, Ciphertext.phase_add,
        hp_w_al, RLWE.materializeCiphertext_eq,
        show (Vector.ofFn _).get = _ from funext fun b => Vector.getElem_ofFn b.isLt, hp_upd,
        map_add], fun j => by
      rw [map_add, Pi.add_apply, logRegStepApprox, Complex.ofReal_add, mul_add, add_sub_add_comm]
      exact (norm_add_le _ _).trans (by
        simpa only [ckksLogRegStepErr, ite_eq_right hn] using add_le_add (he_w_al j) (he_upd j))⟩

/-- Phase identity and canonical-embedding `ℓ_∞` error bound for `T`-step encrypted mini-batch
logistic regression `ckksLogRegGD` against `logRegGDApprox`. -/
theorem ckksLogRegGD_phase_and_error_le {m n_b r_exp r_inv : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    {rotKeys : (k : ℕ) → Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (c η : ℝ) {B_w0 B_X B_y M_y E_w0 E_X E_y : ℝ} :
    ∀ (T ℓ : ℕ)
      (ct_X ct_y : (t : Fin T) → Fin n_b →
        Ciphertext (2 ^ m) (P.q (ℓ + (T - t.val) * (r_exp + r_inv + 6))))
      (ct_w : Ciphertext (2 ^ m) (P.q (ℓ + T * (r_exp + r_inv + 6))))
      (v_X v_y : Fin T → Fin n_b → Negacyclic ℤ (2 ^ m)) (v_w : Negacyclic ℤ (2 ^ m))
      (X : Fin T → Fin n_b → Fin (2 ^ m / 2) → ℝ) (y : Fin T → Fin n_b → ℝ)
      (w₀ : Fin (2 ^ m / 2) → ℝ),
      (T ≠ 0 → n_b = 0 → ∀ i, |s_key.coeffs i| ≤ P.secretBound) →
      (T ≠ 0 → n_b ≠ 0 → P.ValidRelinKeys s_key rlk) →
      (T ≠ 0 → n_b ≠ 0 → r_inv ≠ 0 → ∀ (t : Fin T) (r : Fin (m - 1)),
        let k := ℓ + (T - 1 - t.val) * (r_exp + r_inv + 6) + (r_exp + r_inv + 5)
        ∃ e_rot : Fin (P.ksLen k) → Negacyclic ℤ (2 ^ m),
          IsKSK P.b (castPoly (q := P.q k) s_key)
            (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
              (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q k) s_key))
            (rotKeys k r) e_rot ∧
          ∀ j i, |(e_rot j).coeffs i| ≤ P.kskBound) →
      (ct_w.phase (castPoly (q := P.q (ℓ + T * (r_exp + r_inv + 6))) s_key) =
        castPoly (q := P.q (ℓ + T * (r_exp + r_inv + 6))) v_w) →
      (∀ t b, (ct_X t b).phase (castPoly (q := P.q (ℓ + (T - t.val) * (r_exp + r_inv + 6))) s_key) =
        castPoly (q := P.q (ℓ + (T - t.val) * (r_exp + r_inv + 6))) (v_X t b)) →
      (∀ t b, (ct_y t b).phase (castPoly (q := P.q (ℓ + (T - t.val) * (r_exp + r_inv + 6))) s_key) =
        castPoly (q := P.q (ℓ + (T - t.val) * (r_exp + r_inv + 6))) (v_y t b)) →
      (T ≠ 0 → ∀ j, |w₀ j| ≤ B_w0) → (∀ t b j, |X t b j| ≤ B_X) → (∀ t b, |y t b| ≤ B_y) →
      (1 < T → n_b ≠ 0 → r_inv ≠ 0 → 0 ≤ M_y) →
      (T ≠ 0 → n_b ≠ 0 → r_inv ≠ 0 → ∀ z : ℝ,
        |z| ≤ ((2 ^ m / 2 : ℕ) : ℝ) * ((B_w0 + ((T - 1 : ℕ) : ℝ) *
          (|η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X)) * B_X) →
        |1 - c * (1 + expApprox r_exp (-z))| ≤ M_y) →
      (∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_w j -
        (P.Δ (ℓ + T * (r_exp + r_inv + 6)) : ℂ) * (w₀ j : ℂ)‖ ≤ E_w0) →
      (∀ t b j, ‖embedInt (pow_ne_zero m two_ne_zero) (v_X t b) j -
        (P.Δ (ℓ + (T - t.val) * (r_exp + r_inv + 6)) : ℂ) * (X t b j : ℂ)‖ ≤ E_X) →
      (∀ t b j, ‖embedInt (pow_ne_zero m two_ne_zero) (v_y t b) j -
        (P.Δ (ℓ + (T - t.val) * (r_exp + r_inv + 6)) : ℂ) * (y t b : ℂ)‖ ≤ E_y) →
      ∃ v' : Negacyclic ℤ (2 ^ m),
        (ckksLogRegGD P rlk rotKeys r_exp r_inv c η T ℓ ct_X ct_y ct_w).phase
          (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v' ∧
        ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
          (P.Δ ℓ : ℂ) * (logRegGDApprox r_exp r_inv c T η X y w₀ j : ℂ)‖ ≤
          ckksLogRegGDErr P n_b r_exp r_inv c η B_w0 B_X B_y M_y T ℓ E_w0 E_X E_y
  | 0, ℓ, _, _, ct_w, _, _, v_w, _, _, w₀, _, _, _, hph_w, _, _, _, _, _, _, _, hE_w, _, _ => by
      have h0 := phase_cast_level P (show ℓ + 0 * (r_exp + r_inv + 6) = ℓ by simp) hph_w hE_w
      exact ⟨v_w, h0.1, fun j => by simpa only [ckksLogRegGDErr, logRegGDApprox] using h0.2 j⟩
  | T + 1, ℓ, ct_X, ct_y, ct_w, v_X, v_y, v_w, X, y, w₀,
      hs, hrlk, hrot, hph_w, hph_X, hph_y, hw₀, hX, hy, hMy_nn, hM_y, hE_w, hE_X, hE_y => by
    let D := r_exp + r_inv + 6
    have hD_t (t : Fin T) : ℓ + (T + 1 - t.castSucc.val) * D = (ℓ + D) + (T - t.val) * D := by
      rw [Fin.val_castSucc, Nat.succ_sub t.isLt.le, Nat.succ_mul, add_left_comm, add_comm]
    have hD_l : ℓ + (T + 1 - (Fin.last T).val) * D = ℓ + r_exp + r_inv + 6 := by
      rw [Fin.val_last, Nat.add_sub_cancel_left, one_mul, ← add_assoc, ← add_assoc]
    have hD_r (t : Fin T) : ℓ + (T + 1 - 1 - t.castSucc.val) * D + (r_exp + r_inv + 5) =
        (ℓ + D) + (T - 1 - t.val) * D + (r_exp + r_inv + 5) := by
      rw [Fin.val_castSucc, Nat.add_sub_cancel, show T - t.val = (T - 1 - t.val) + 1 by omega]
      simp only [Nat.add_mul, Nat.one_mul, add_assoc, add_comm, add_left_comm]
    have hD_rl : ℓ + (T + 1 - 1 - (Fin.last T).val) * D + (r_exp + r_inv + 5) =
        ℓ + r_exp + r_inv + 5 := by
      simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, zero_mul, add_zero, ← add_assoc]
    have hM_y_prev := fun hT hne hr z hz =>
      if hm0 : m = 0 then hM_y T.succ_ne_zero hne hr z (hz.trans (by simp [hm0]))
      else logReg_hM_y_prev ((abs_nonneg _).trans (hX (Fin.last T) ⟨0, Nat.pos_of_ne_zero hne⟩
        ⟨0, halfDim_pos (Nat.pos_of_ne_zero hm0)⟩)) ((abs_nonneg _).trans
        (hy (Fin.last T) ⟨0, Nat.pos_of_ne_zero hne⟩)) (fun hTp => hMy_nn (Nat.succ_lt_succ hTp))
        hM_y hT hne hr z hz
    have hwc := phase_cast_level P (show ℓ + (T + 1) * D = (ℓ + D) + T * D by
      rw [Nat.succ_mul, add_left_comm, add_comm]) hph_w hE_w
    have hcX t b := phase_cast_level P (hD_t t) (hph_X t.castSucc b) (hE_X t.castSucc b)
    have hcY t b := phase_cast_level P (hD_t t) (hph_y t.castSucc b) (hE_y t.castSucc b)
    obtain ⟨v_prev, hp_prev, he_prev⟩ := ckksLogRegGD_phase_and_error_le P c η T (ℓ + D)
      (fun t b => congrArg P.q (hD_t t) ▸ ct_X t.castSucc b)
      (fun t b => congrArg P.q (hD_t t) ▸ ct_y t.castSucc b) _ _ _ v_w _ _ w₀
      (fun _ => hs T.succ_ne_zero) (fun _ => hrlk T.succ_ne_zero)
      (fun _ hne hr t r => hD_r t ▸ hrot T.succ_ne_zero hne hr t.castSucc r)
      hwc.1 (fun t b => (hcX t b).1) (fun t b => (hcY t b).1) (fun _ => hw₀ T.succ_ne_zero)
      (fun t => hX t.castSucc) (fun t => hy t.castSucc) (fun hT => hMy_nn (Nat.lt_succ_of_lt hT))
      hM_y_prev hwc.2 (fun t b => (hcX t b).2) (fun t b => (hcY t b).2)
    have hpp := phase_cast_level P (show ℓ + D = ℓ + r_exp + r_inv + 6 by omega)
      (by simpa only [RLWE.materializeCiphertext_eq] using hp_prev) he_prev
    have hprev_abs := abs_logRegGDApprox_le (r_exp := r_exp) (r_inv := r_inv) (c := c) (η := η) T
      (fun t => X t.castSucc) (fun t => y t.castSucc) w₀ (hw₀ T.succ_ne_zero)
      (fun t => hX t.castSucc) (fun t => hy t.castSucc)
      (fun hT => hMy_nn (Nat.lt_succ_of_lt hT)) hM_y_prev
    have hlX b := phase_cast_level P hD_l (hph_X (Fin.last T) b) (hE_X (Fin.last T) b)
    have hlY b := phase_cast_level P hD_l (hph_y (Fin.last T) b) (hE_y (Fin.last T) b)
    let B_wp := if n_b = 0 then B_w0
      else B_w0 + (T : ℝ) * (|η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X)
    obtain ⟨v', hp', he'⟩ := ckksLogRegStep_phase_and_error_le P (hs T.succ_ne_zero)
      (hrlk T.succ_ne_zero) (rotKeys (ℓ + r_exp + r_inv + 5))
      (fun hne hr r => hD_rl ▸ hrot T.succ_ne_zero hne hr (Fin.last T) r) c η
      (fun b => congrArg P.q hD_l ▸ ct_X (Fin.last T) b)
      (fun b => congrArg P.q hD_l ▸ ct_y (Fin.last T) b) _ _ _ v_prev _ _ _
      (B_w := B_wp) (B_z := ((2 ^ m / 2 : ℕ) : ℝ) * (B_wp * B_X)) hpp.1 (fun b => (hlX b).1)
      (fun b => (hlY b).1) hprev_abs (hX (Fin.last T)) (hy (Fin.last T))
      (fun _ b => abs_dot_le_mul hprev_abs (hX (Fin.last T) b)) (fun hne hr b =>
        hM_y T.succ_ne_zero hne hr _ (by
          simpa only [B_wp, ite_eq_right hne, Nat.add_sub_cancel] using
            abs_dot_le_mul hprev_abs (hX (Fin.last T) b))) hpp.2 (fun b => (hlX b).2)
      (fun b => (hlY b).2)
    exact ⟨v', by simpa only [ckksLogRegGD, RLWE.materializeCiphertext_eq] using hp',
      fun j => by simpa only [ckksLogRegGDErr, logRegGDApprox] using he' j⟩

/-- End-to-end slotwise decryption error bound for `ckksLogRegGD` against the exact real weights
`logRegGD T η X y w₀ j`, combining tracked CKKS error `ckksLogRegGDErr / P.Δ ℓ` and `T`-step
analytic drift `logRegGDDrift`. Derives `1 ≤ m` internally from `j`. -/
theorem decrypt_ckksLogRegGD_error_le {m n_b r_exp r_inv T ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    {rotKeys : (k : ℕ) → Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (c η : ℝ) {B_w0 B_X B_y M_y E_w0 E_X E_y : ℝ}
    (ct_X ct_y : (t : Fin T) → Fin n_b →
      Ciphertext (2 ^ m) (P.q (ℓ + (T - t.val) * (r_exp + r_inv + 6))))
    (ct_w : Ciphertext (2 ^ m) (P.q (ℓ + T * (r_exp + r_inv + 6))))
    (v_X v_y : Fin T → Fin n_b → Negacyclic ℤ (2 ^ m)) (v_w : Negacyclic ℤ (2 ^ m))
    (X : Fin T → Fin n_b → Fin (2 ^ m / 2) → ℝ) (y : Fin T → Fin n_b → ℝ)
    (w₀ : Fin (2 ^ m / 2) → ℝ)
    (hs : T ≠ 0 → n_b = 0 → ∀ i, |s_key.coeffs i| ≤ P.secretBound)
    (hrlk : T ≠ 0 → n_b ≠ 0 → P.ValidRelinKeys s_key rlk)
    (hrot : T ≠ 0 → n_b ≠ 0 → r_inv ≠ 0 → ∀ (t : Fin T) (r : Fin (m - 1)),
      let k := ℓ + (T - 1 - t.val) * (r_exp + r_inv + 6) + (r_exp + r_inv + 5)
      ∃ e_rot : Fin (P.ksLen k) → Negacyclic ℤ (2 ^ m),
        IsKSK P.b (castPoly (q := P.q k) s_key)
          (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
            (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q k) s_key))
          (rotKeys k r) e_rot ∧
        ∀ j i, |(e_rot j).coeffs i| ≤ P.kskBound)
    (hph_w : ct_w.phase (castPoly (q := P.q (ℓ + T * (r_exp + r_inv + 6))) s_key) =
      castPoly (q := P.q (ℓ + T * (r_exp + r_inv + 6))) v_w)
    (hph_X : ∀ t b, (ct_X t b).phase (castPoly (q := P.q (ℓ + (T - t.val) * (r_exp + r_inv + 6)))
      s_key) = castPoly (q := P.q (ℓ + (T - t.val) * (r_exp + r_inv + 6))) (v_X t b))
    (hph_y : ∀ t b, (ct_y t b).phase (castPoly (q := P.q (ℓ + (T - t.val) * (r_exp + r_inv + 6)))
      s_key) = castPoly (q := P.q (ℓ + (T - t.val) * (r_exp + r_inv + 6))) (v_y t b))
    (hw₀ : ∀ j', |w₀ j'| ≤ B_w0) (hX : ∀ t b j', |X t b j'| ≤ B_X) (hy : ∀ t b, |y t b| ≤ B_y)
    (hMy_nn : 1 < T → n_b ≠ 0 → r_inv ≠ 0 → 0 ≤ M_y)
    (hM_y : T ≠ 0 → n_b ≠ 0 → ∀ z : ℝ,
      |z| ≤ ((2 ^ m / 2 : ℕ) : ℝ) * ((B_w0 + ((T - 1 : ℕ) : ℝ) *
        (|η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X)) * B_X) →
      |1 - c * (1 + expApprox r_exp (-z))| ≤ M_y)
    (hB_z_le : T ≠ 0 → n_b ≠ 0 →
      ((2 ^ m / 2 : ℕ) : ℝ) * ((B_w0 + ((T - 1 : ℕ) : ℝ) *
        (|η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X)) * B_X) ≤
        (2 ^ r_exp : ℝ))
    (hE_w : ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) v_w j' -
      (P.Δ (ℓ + T * (r_exp + r_inv + 6)) : ℂ) * (w₀ j' : ℂ)‖ ≤ E_w0)
    (hE_X : ∀ t b j', ‖embedInt (pow_ne_zero m two_ne_zero) (v_X t b) j' -
      (P.Δ (ℓ + (T - t.val) * (r_exp + r_inv + 6)) : ℂ) * (X t b j' : ℂ)‖ ≤ E_X)
    (hE_y : ∀ t b j', ‖embedInt (pow_ne_zero m two_ne_zero) (v_y t b) j' -
      (P.Δ (ℓ + (T - t.val) * (r_exp + r_inv + 6)) : ℂ) * (y t b : ℂ)‖ ≤ E_y)
    (hnowrap :
      let B_w_out := if n_b = 0 then B_w0
        else B_w0 + (T : ℝ) * (|η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X)
      P.Δ ℓ * B_w_out +
        ckksLogRegGDErr P n_b r_exp r_inv c η B_w0 B_X B_y M_y T ℓ E_w0 E_X E_y <
        (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    let B_z_max := ((2 ^ m / 2 : ℕ) : ℝ) * ((B_w0 + ((T - 1 : ℕ) : ℝ) *
      (|η| * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)) + B_y) * B_X)) * B_X)
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksLogRegGD P rlk rotKeys r_exp r_inv c η T ℓ ct_X ct_y ct_w) j -
        (logRegGD T η X y w₀ j : ℂ)‖ ≤
      ckksLogRegGDErr P n_b r_exp r_inv c η B_w0 B_X B_y M_y T ℓ E_w0 E_X E_y / P.Δ ℓ +
        logRegGDDrift (2 ^ m / 2) n_b T η B_X (sigmoidUniformErr r_exp r_inv M_y B_z_max) := by
  have hph := ckksLogRegGD_phase_and_error_le P c η T ℓ ct_X ct_y ct_w v_X v_y v_w X y w₀
    hs hrlk hrot hph_w hph_X hph_y (fun _ => hw₀) hX hy hMy_nn (fun hT hn _ => hM_y hT hn)
    hE_w hE_X hE_y
  have hM_out := abs_logRegGDApprox_le (r_exp := r_exp) (r_inv := r_inv) (c := c) (η := η)
    T X y w₀ hw₀ hX hy hMy_nn (fun hT hn _ => hM_y hT hn)
  have hana := abs_logRegGDApprox_sub_logRegGD_le (r_exp := r_exp) (r_inv := r_inv) (c := c)
    (η := η) T X y w₀ (fun _ _ => hw₀) hX hy hMy_nn hM_y hB_z_le j
  exact decrypt_real_approx_le P hph hM_out hnowrap j (by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hana)

/-! ### 3. Boundary Witnesses -/

-- W2: Closed boundary witness quantifying only over `P : LeveledParams 2` (zero uninstantiated
-- hypotheses), invoking `ckksLogRegGD_phase_and_error_le` directly at both `T = 0` (identity,
-- `hw₀` vacuous) and `n_b = 0` (empty mini-batch, `hrlk`/`hrot`/`hMy_nn`/`hM_y` vacuous).
private example (P : LeveledParams 2) :
    let rlk : (k : ℕ) → KeySwitchKey (2 ^ 2) (P.q k) (P.ksLen k) :=
      fun _ => ⟨fun _ => ⟨0, 0⟩⟩
    let rotKeys : (k : ℕ) → Fin (2 - 1) → KeySwitchKey (2 ^ 2) (P.q k) (P.ksLen k) :=
      fun _ _ => ⟨fun _ => ⟨0, 0⟩⟩
    let ct_w0 : Ciphertext (2 ^ 2) (P.q (0 + 0 * (1 + 1 + 6))) := ⟨0, 0⟩
    let ct_w1 : Ciphertext (2 ^ 2) (P.q (0 + 1 * (1 + 1 + 6))) := ⟨0, 0⟩
    ckksLogRegGD (n_b := 1) P rlk rotKeys 1 1 (1 / 2) (1 / 2) 0 0
        (fun t => t.elim0) (fun t => t.elim0) ct_w0 = ct_w0 ∧
      (∃ v₀ : Negacyclic ℤ (2 ^ 2),
        (ckksLogRegGD (n_b := 1) P rlk rotKeys 1 1 (1 / 2) (1 / 2) 0 0
          (fun t => t.elim0) (fun t => t.elim0) ct_w0).phase (castPoly 0) = castPoly v₀ ∧
        ∀ j, ‖embedInt (pow_ne_zero 2 two_ne_zero) v₀ j -
          (P.Δ 0 : ℂ) * (logRegGDApprox (n_b := 1) 1 1 (1 / 2) 0 (1 / 2)
            (fun t => t.elim0) (fun t => t.elim0) (fun _ => 0) j : ℂ)‖ ≤
          ckksLogRegGDErr P 1 1 1 (1 / 2) (1 / 2) 0 0 0 0 0 0 0 0 0) ∧
      ∃ v₁ : Negacyclic ℤ (2 ^ 2),
        (ckksLogRegGD (n_b := 0) P rlk rotKeys 1 1 (1 / 2) (1 / 2) 1 0
          (fun _ b => b.elim0) (fun _ b => b.elim0) ct_w1).phase (castPoly 0) = castPoly v₁ ∧
        ∀ j, ‖embedInt (pow_ne_zero 2 two_ne_zero) v₁ j -
          (P.Δ 0 : ℂ) * (logRegGD (n_b := 0) 1 (1 / 2)
            (fun _ b => b.elim0) (fun _ b => b.elim0) (fun _ => 0) j : ℂ)‖ ≤
          ckksLogRegGDErr P 0 1 1 (1 / 2) (1 / 2) 0 0 0 0 1 0 0 0 0 := by
  intro rlk rotKeys ct_w0 ct_w1
  have hph {k : ℕ} : (⟨0, 0⟩ : Ciphertext (2 ^ 2) (P.q k)).phase (castPoly 0) = castPoly 0 := by
    simp [Ciphertext.phase]
  have hE {k : ℕ} (j : Fin (2 ^ 2 / 2)) :
      ‖embedInt (pow_ne_zero 2 two_ne_zero) 0 j - (P.Δ k : ℂ) * ((0 : ℝ) : ℂ)‖ ≤ 0 := by
    simp
  exact ⟨rfl,
    ckksLogRegGD_phase_and_error_le (n_b := 1) (r_exp := 1) (r_inv := 1)
      P (1 / 2) (1 / 2) (B_w0 := 0) (B_X := 0) (B_y := 0) (M_y := 0)
      (E_w0 := 0) (E_X := 0) (E_y := 0) 0 0 (fun t => t.elim0) (fun t => t.elim0) ct_w0
      (fun t => t.elim0) (fun t => t.elim0) 0 (fun t => t.elim0) (fun t => t.elim0)
      (fun _ => 0) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      hph (fun t => t.elim0) (fun t => t.elim0) (fun h => absurd rfl h)
      (fun t => t.elim0) (fun t => t.elim0) (fun h => absurd h (by decide))
      (fun h => absurd rfl h) hE (fun t => t.elim0) (fun t => t.elim0),
    by
      simpa only [logRegGDApprox_zero_batch, logRegGD_zero_batch] using
        ckksLogRegGD_phase_and_error_le (n_b := 0) (r_exp := 1) (r_inv := 1)
          P (1 / 2) (1 / 2) (B_w0 := 0) (B_X := 0) (B_y := 0) (M_y := 0)
          (E_w0 := 0) (E_X := 0) (E_y := 0) 1 0 (fun _ b => b.elim0) (fun _ b => b.elim0) ct_w1
          (fun _ b => b.elim0) (fun _ b => b.elim0) 0 (fun _ b => b.elim0) (fun _ b => b.elim0)
          (fun _ => 0) (fun _ _ _ => by simp) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
          hph (fun _ b => b.elim0) (fun _ b => b.elim0) (fun _ _ => by simp)
          (fun _ b => b.elim0) (fun _ b => b.elim0) (fun h => absurd h (by decide))
          (fun _ h => absurd rfl h) hE (fun _ b => b.elim0) (fun _ b => b.elim0)⟩

end Cslib.Crypto.RLWE.CKKS
