/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign.Rounding
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogEstimates
import CslibFrontier.Foundations.Data.Finset.Expect.Bounds
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Probability.BitString.Rademacher.PowerMGF
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# `n`-spin polynomial Hebbian associative memory

Independent formulation of the `n`-spin polynomial Hebbian associative memory model and
single-pattern storage capacity bound, crediting Demircigil, Heusel, Löwe, Upgang, and Vermet
[Demircigil2017] for the model and proof ideas (no specific theorem number or locator claimed).
Patterns are uniform i.i.d. Rademacher matrices `ξ : Fin M → Fin N → Bool` (averaged via
`Fintype.expect` `𝔼`, with spins read via `Cslib.BitString.signVal`, `false ↦ +1`, `true ↦ -1`).
Concretely, this formulation uses integer-valued loads `M(N) ≤ N^{n-1} / (c * log N)` below the
threshold, deterministic selection of one row `μ N : Fin (M N)` before sampling, and the explicit
`0 ↦ +1` tie rule (`signRound`) in `nSpinUpdate`:

* **`n`-spin couplings and update (`nSpinWeight`, `nSpinField`, `nSpinUpdate`):** the order-`n`
  Hebbian tensor `W_{i_1, …, i_n} = N^{-(n-1)} ∑_μ ∏_{a=1}^n ξ^μ_{i_a}` (including repeated /
  diagonal indices; note this differs from `DenseAM.Dynamics.denseUpdate (· ^ n)` which uses a
  discrete-derivative energy difference) and its exact overlap factorization
  `nSpinField n ξ σ i = N^{-(n-1)} ∑_μ ξ^μ_i ⟨ξ^μ, σ⟩^{n-1}` (`nSpinField_eq`).
* **Finite-`N` instability bounds (`nSpin_neuron_flip_prob_le`,
  `nSpin_single_stability_error_le`):** non-asymptotic Chernoff and union bounds on single-pattern
  fixed-point failure, built on `Cslib.BitString.expect_exp_neg_signVal_mul_pow_le` and
  `Cslib.BitString.expect_cosh_rademacher_pow_le`.
* **Single-pattern stability (`nSpin_single_stability_tendsto_zero`):** for `n ≥ 2`,
  `c > 2 * (2 n - 3)‼`, and `M(N) ≤ N^{n-1} / (c * log N)` eventually, any fixed pattern
  `ξ^{μ_N}` is a fixed point of `nSpinUpdate n` with probability tending to `1` as `N → ∞`.

## Main definitions

* `Cslib.MachineLearning.Hopfield.DenseAM.nSpinWeight`: `n`-spin Hebbian coupling tensor.
* `Cslib.MachineLearning.Hopfield.DenseAM.nSpinField`: `n`-spin polynomial Hebbian local field.
* `Cslib.MachineLearning.Hopfield.DenseAM.nSpinUpdate`: `n`-spin threshold update (`0 ↦ +1`).

## Main results

* `Cslib.MachineLearning.Hopfield.DenseAM.nSpinField_eq`: exact overlap factorization of
  `nSpinField` for `n ≥ 1`.
* `Cslib.MachineLearning.Hopfield.DenseAM.nSpin_neuron_flip_prob_le`: single-neuron Chernoff
  bound for `n`-spin Hebbian memory.
* `Cslib.MachineLearning.Hopfield.DenseAM.nSpin_single_stability_error_le`: finite-`N` union bound
  on single-pattern instability.
* `Cslib.MachineLearning.Hopfield.DenseAM.nSpin_single_stability_tendsto_zero`: asymptotic
  single-pattern stability for `M(N) ≤ N^{n-1} / (c * log N)` with `c > 2 * (2 n - 3)‼`.

## References

* [M. Demircigil, J. Heusel, M. Löwe, S. Upgang, and F. Vermet, *On a model of associative memory
  with huge storage capacity*][Demircigil2017], J. Stat. Phys. 168 (2017), 288–299.
-/

public noncomputable section

namespace Cslib.MachineLearning.Hopfield.DenseAM

open Cslib.BitString Filter
open scoped BigOperators Nat Topology

/-! ### `n`-spin Hebbian coupling tensor, local field, and update -/

/-- `n`-spin Hebbian coupling tensor (following [Demircigil2017]):
`W_{i_1, …, i_n} = N^{-(n-1)} ∑_μ ∏_{a=1}^n ξ^μ_{i_a}` (including all repeated/diagonal indices).
Intended domain: `n ≥ 2`, `N ≥ 1`. -/
def nSpinWeight {M N : ℕ} (n : ℕ) (ξ : Fin M → Fin N → Bool) (idx : Fin n → Fin N) : ℝ :=
  (1 / (N : ℝ) ^ (n - 1)) * ∑ μ : Fin M, ∏ a : Fin n, signVal (ξ μ (idx a))

/-- Defining formula for `nSpinWeight`. -/
theorem nSpinWeight_def {M N : ℕ} (n : ℕ) (ξ : Fin M → Fin N → Bool) (idx : Fin n → Fin N) :
    nSpinWeight n ξ idx =
      (1 / (N : ℝ) ^ (n - 1)) * ∑ μ : Fin M, ∏ a : Fin n, signVal (ξ μ (idx a)) := by
  rw [nSpinWeight]

/-- `n`-spin polynomial Hebbian local field at neuron `i` (following [Demircigil2017]):
`∑_{j_1, …, j_{n-1}} σ_{j_1} ⋯ σ_{j_{n-1}} W_{i, j_1, …, j_{n-1}}`.
Intended domain: `n ≥ 2`, `N ≥ 1` (returns `0` when `n = 0`). -/
def nSpinField {M N : ℕ} (n : ℕ) (ξ : Fin M → Fin N → Bool)
    (σ : Fin N → Bool) (i : Fin N) : ℝ :=
  match n with
  | 0 => 0
  | k + 1 =>
      ∑ j : Fin k → Fin N,
        (∏ a : Fin k, signVal (σ (j a))) * nSpinWeight (k + 1) ξ (Fin.cons i j)

/-- Zero-order fallback for `nSpinField`. -/
theorem nSpinField_zero {M N : ℕ} (ξ : Fin M → Fin N → Bool) (σ : Fin N → Bool) (i : Fin N) :
    nSpinField 0 ξ σ i = 0 := by
  rw [nSpinField]

/-- Defining formula for `nSpinField` at positive order `k + 1`. -/
theorem nSpinField_succ {M N : ℕ} (k : ℕ) (ξ : Fin M → Fin N → Bool)
    (σ : Fin N → Bool) (i : Fin N) :
    nSpinField (k + 1) ξ σ i =
      ∑ j : Fin k → Fin N,
        (∏ a : Fin k, signVal (σ (j a))) * nSpinWeight (k + 1) ξ (Fin.cons i j) := by
  rw [nSpinField]

/-- `n`-spin polynomial Hebbian update `T̂_i(σ) = signRound (nSpinField n ξ σ) i`
(following [Demircigil2017], with tie-breaking `0 ↦ +1`, i.e. `false`; differs from
`DenseAM.Dynamics.denseUpdate (· ^ n)`, which uses a discrete-derivative energy difference
rather than the full-diagonal polynomial field). -/
def nSpinUpdate {M N : ℕ} (n : ℕ) (ξ : Fin M → Fin N → Bool)
    (σ : Fin N → Bool) (i : Fin N) : Bool :=
  signRound (nSpinField n ξ σ) i

/-- Defining formula for `nSpinUpdate`. -/
theorem nSpinUpdate_def {M N : ℕ} (n : ℕ) (ξ : Fin M → Fin N → Bool)
    (σ : Fin N → Bool) (i : Fin N) :
    nSpinUpdate n ξ σ i = signRound (nSpinField n ξ σ) i := by
  rw [nSpinUpdate]

/-- Exact overlap factorization of `nSpinField` for `n ≥ 1`:
`nSpinField n ξ σ i = N^{-(n-1)} ∑_μ ξ^μ_i ⟨ξ^μ, σ⟩^{n-1}`. -/
theorem nSpinField_eq {M N n : ℕ} (hn : 1 ≤ n)
    (ξ : Fin M → Fin N → Bool) (σ : Fin N → Bool) (i : Fin N) :
    nSpinField n ξ σ i =
      (1 / (N : ℝ) ^ (n - 1)) *
        ∑ μ : Fin M,
          signVal (ξ μ i) * (∑ j : Fin N, signVal (ξ μ j) * signVal (σ j)) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [nSpinField_succ, nSpinWeight_def, Nat.add_sub_cancel]
  have hterm (j : Fin k → Fin N) :
      (∏ a : Fin k, signVal (σ (j a))) *
          ((1 / (N : ℝ) ^ k) *
            ∑ μ : Fin M, ∏ a : Fin (k + 1),
              signVal (ξ μ (Fin.cons (α := fun _ => Fin N) i j a))) =
        (1 / (N : ℝ) ^ k) * ∑ μ : Fin M,
          signVal (ξ μ i) *
            ∏ a : Fin k, (signVal (ξ μ (j a)) * signVal (σ (j a))) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp_rw [Fin.cons_succ]
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hps := (Fintype.prod_sum (f := fun (_ : Fin k) (r : Fin N) =>
    signVal (ξ μ r) * signVal (σ r))).symm
  simpa using hps

/-! ### Finite-`N` instability bounds -/

/-- **Deterministic flip criterion for `n`-spin Hebbian memory:** if `n ≥ 1` and neuron `i` flips
under `nSpinUpdate n (μ.insertNth x η) x`, then the interfering patterns satisfy
`N^{n-1} ≤ ∑_ν (-signVal (x i) * signVal (η ν i) * ⟨η ν, x⟩^{n-1})`. -/
theorem nSpin_pow_le_noise_of_update_ne {m N n : ℕ} (hn : 1 ≤ n)
    (μ : Fin (m + 1)) (x : Fin N → Bool) (η : Fin m → Fin N → Bool) (i : Fin N)
    (hne : nSpinUpdate n (μ.insertNth x η) x i ≠ x i) :
    (N : ℝ) ^ (n - 1) ≤
      ∑ ν : Fin m, -signVal (x i) * signVal (η ν i) *
        (∑ j : Fin N, signVal (η ν j) * signVal (x j)) ^ (n - 1) := by
  have hNk_pos : 0 < (N : ℝ) ^ (n - 1) := pow_pos (Nat.cast_pos.mpr i.pos) (n - 1)
  have hle : signVal (x i) * nSpinField n (μ.insertNth x η) x i ≤ 0 := by
    by_contra hpos
    push Not at hpos
    apply hne
    rw [nSpinUpdate_def]
    exact signRound_eq_of_mul_pos hpos
  rw [nSpinField_eq hn] at hle
  let ξ : Fin (m + 1) → Fin N → Bool := μ.insertNth x η
  have hsum_le : signVal (x i) *
      ∑ ν : Fin (m + 1),
        signVal (ξ ν i) * (∑ j : Fin N, signVal (ξ ν j) * signVal (x j)) ^ (n - 1) ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hle hNk_pos.le
    rw [mul_zero] at hmul
    have hrew : (N : ℝ) ^ (n - 1) * (signVal (x i) * ((1 / (N : ℝ) ^ (n - 1)) *
        ∑ ν : Fin (m + 1),
          signVal (ξ ν i) * (∑ j : Fin N, signVal (ξ ν j) * signVal (x j)) ^ (n - 1))) =
        signVal (x i) *
          ∑ ν : Fin (m + 1),
            signVal (ξ ν i) * (∑ j : Fin N, signVal (ξ ν j) * signVal (x j)) ^ (n - 1) := by
      field_simp [hNk_pos.ne']
    rwa [hrew] at hmul
  dsimp only [ξ] at hsum_le
  rw [Fin.sum_univ_succAbove _ μ, Fin.insertNth_apply_same] at hsum_le
  have hself : (∑ j : Fin N, signVal (x j) * signVal (x j)) = (N : ℝ) := by
    simp [signVal_mul_self]
  rw [hself] at hsum_le
  simp_rw [Fin.insertNth_apply_succAbove] at hsum_le
  rw [mul_add, ← mul_assoc, ← sq, signVal_sq, one_mul, Finset.mul_sum] at hsum_le
  have hY : (∑ ν : Fin m, -signVal (x i) * signVal (η ν i) *
      (∑ j : Fin N, signVal (η ν j) * signVal (x j)) ^ (n - 1)) =
      -∑ ν : Fin m, signVal (x i) *
        (signVal (η ν i) * (∑ j : Fin N, signVal (η ν j) * signVal (x j)) ^ (n - 1)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ => by ring
  linarith

/-- **Single-neuron Chernoff bound for `n`-spin Hebbian memory:** for `n ≥ 1`, any stored
pattern index `μ : Fin M`, neuron `i : Fin N`, and real `t`,
`ℙ(nSpinUpdate n ξ (ξ μ) i ≠ ξ μ i) ≤
exp (-t * N^{n-1}) * (𝔼[cosh (t * (∑_j η_j)^{n-1})])^{M - 1}`. -/
theorem nSpin_neuron_flip_prob_le {M N n : ℕ} (hn : 1 ≤ n)
    (μ : Fin M) (i : Fin N) (t : ℝ) :
    (𝔼 ξ : Fin M → Fin N → Bool,
      if nSpinUpdate n ξ (ξ μ) i ≠ ξ μ i then (1 : ℝ) else 0) ≤
      Real.exp (-(t * (N : ℝ) ^ (n - 1))) *
        (𝔼 η : Fin N → Bool,
          Real.cosh (t * (∑ j : Fin N, signVal (η j)) ^ (n - 1))) ^ (M - 1) := by
  by_cases ht : 0 ≤ t
  · cases M with
    | zero => exact Fin.elim0 μ
    | succ m =>
      rw [Nat.add_sub_cancel, Cslib.ForMathlib.Fin.expect_univ_insertNth μ]
      refine (Finset.expect_le_expect fun x _ => ?_).trans_eq
        (Finset.expect_const Finset.univ_nonempty _)
      simp only [Fin.insertNth_apply_same]
      let Y : (Fin m → Fin N → Bool) → ℝ := fun η =>
        ∑ ν : Fin m, -signVal (x i) * signVal (η ν i) *
          (∑ j : Fin N, signVal (η ν j) * signVal (x j)) ^ (n - 1)
      have hchernoff :
          (𝔼 η : Fin m → Fin N → Bool, if (N : ℝ) ^ (n - 1) ≤ Y η then (1 : ℝ) else 0) ≤
            Real.exp (-(t * (N : ℝ) ^ (n - 1))) *
              𝔼 η : Fin m → Fin N → Bool, Real.exp (t * Y η) := by
        have hmarkov := Fintype.mul_dens_filter_le_expect
          (f := fun η => Real.exp (t * Y η)) (fun _ => (Real.exp_pos _).le)
          (Real.exp (t * (N : ℝ) ^ (n - 1)))
        rw [← Fintype.expect_boole] at hmarkov
        have hmono :
            (𝔼 η : Fin m → Fin N → Bool, if (N : ℝ) ^ (n - 1) ≤ Y η then (1 : ℝ) else 0) ≤
              𝔼 η : Fin m → Fin N → Bool,
                if Real.exp (t * (N : ℝ) ^ (n - 1)) ≤ Real.exp (t * Y η) then (1 : ℝ) else 0 :=
          Cslib.ForMathlib.Fintype.expect_boole_mono fun η hη =>
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hη ht)
        rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans hmarkov
      refine (Cslib.ForMathlib.Fintype.expect_boole_mono fun η hη =>
        nSpin_pow_le_noise_of_update_ne hn μ x η i hη).trans (hchernoff.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hfac (η : Fin m → Fin N → Bool) :
          Real.exp (t * Y η) = ∏ ν : Fin m,
            Real.exp (t * (-signVal (x i) * signVal (η ν i) *
              (∑ j : Fin N, signVal (η ν j) * signVal (x j)) ^ (n - 1))) := by
        dsimp only [Y]
        rw [Finset.mul_sum, Real.exp_sum]
      simp_rw [hfac]
      rw [← Cslib.ForMathlib.Fintype.prod_expect (fun (_ : Fin m) (y : Fin N → Bool) =>
        Real.exp (t * (-signVal (x i) * signVal (y i) *
          (∑ j : Fin N, signVal (y j) * signVal (x j)) ^ (n - 1)))),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hrow_eq :
          (𝔼 y : Fin N → Bool,
            Real.exp (t * (-signVal (x i) * signVal (y i) *
              (∑ j : Fin N, signVal (y j) * signVal (x j)) ^ (n - 1)))) =
          𝔼 y : Fin N → Bool,
            Real.exp (-t * signVal (y i) * (∑ j : Fin N, signVal (y j)) ^ (n - 1)) := by
        rw [← Fintype.expect_add_left (fun y : Fin N → Bool =>
          Real.exp (t * (-signVal (x i) * signVal (y i) *
            (∑ j : Fin N, signVal (y j) * signVal (x j)) ^ (n - 1)))) x]
        refine Finset.expect_congr rfl fun y _ => ?_
        have hov : (∑ j : Fin N, signVal ((x + y) j) * signVal (x j)) =
            ∑ j : Fin N, signVal (y j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          change signVal (x j ^^ y j) * signVal (x j) = signVal (y j)
          rw [signVal_xor, mul_right_comm, signVal_mul_self, one_mul]
        rw [hov]
        change Real.exp (t * (-signVal (x i) * signVal (x i ^^ y i) * _)) = _
        rw [signVal_xor]
        congr 1
        have hs := signVal_sq (x i)
        calc t * (-signVal (x i) * (signVal (x i) * signVal (y i)) *
              (∑ j : Fin N, signVal (y j)) ^ (n - 1))
            = -t * signVal (x i) ^ 2 * signVal (y i) *
                (∑ j : Fin N, signVal (y j)) ^ (n - 1) := by ring
          _ = -t * signVal (y i) * (∑ j : Fin N, signVal (y j)) ^ (n - 1) := by rw [hs, mul_one]
      rw [hrow_eq]
      refine pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ => (Real.exp_pos _).le)
        (expect_exp_neg_signVal_mul_pow_le (n - 1) i ht) m
  · have h1 := Cslib.ForMathlib.Fintype.expect_boole_le_one (𝕜 := ℝ)
      (fun ξ : Fin M → Fin N → Bool => nSpinUpdate n ξ (ξ μ) i ≠ ξ μ i)
    have hexp : 1 ≤ Real.exp (-(t * (N : ℝ) ^ (n - 1))) :=
      Real.one_le_exp (by nlinarith [pow_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (n - 1)])
    have hcosh : 1 ≤ (𝔼 η : Fin N → Bool,
        Real.cosh (t * (∑ j : Fin N, signVal (η j)) ^ (n - 1))) ^ (M - 1) :=
      one_le_pow₀ ((Finset.expect_const Finset.univ_nonempty (1 : ℝ)).symm.trans_le
        (Finset.expect_le_expect fun _ _ => Real.one_le_cosh _))
    exact h1.trans (one_le_mul_of_one_le_of_one_le hexp hcosh)

/-- **Finite-`N` single-pattern instability bound for `n`-spin Hebbian memory:** for `n ≥ 1`,
`μ : Fin M`, and any `t B : ℝ`,
`ℙ(∃ i, nSpinUpdate n ξ (ξ μ) i ≠ ξ μ i) ≤
N * exp (-t * N^{n-1} + (M - 1) * (t^2 * N^{n-1} * (2*(n-1) - 1)‼ / 2 +
(t^2 * B^(2*(n-1)) / 2)^2 + 2 * exp (t * N^{n-1} - B^2 / (2 * N))))`. -/
theorem nSpin_single_stability_error_le {M N n : ℕ} (hn : 1 ≤ n)
    (μ : Fin M) (t B : ℝ) :
    (𝔼 ξ : Fin M → Fin N → Bool,
      if ∃ i : Fin N, nSpinUpdate n ξ (ξ μ) i ≠ ξ μ i then (1 : ℝ) else 0) ≤
      (N : ℝ) * Real.exp (-(t * (N : ℝ) ^ (n - 1)) +
        ((M - 1 : ℕ) : ℝ) * (t ^ 2 * (N : ℝ) ^ (n - 1) * ((2 * (n - 1) - 1)‼ : ℝ) / 2 +
          (t ^ 2 * B ^ (2 * (n - 1)) / 2) ^ 2 +
          2 * Real.exp (t * (N : ℝ) ^ (n - 1) - B ^ 2 / (2 * (N : ℝ))))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  by_cases ht : 0 ≤ t
  · refine (Cslib.ForMathlib.Fintype.expect_boole_exists_le _).trans ?_
    have hcosh := expect_cosh_rademacher_pow_le (N := N) (n - 1) (B := B) ht
    have hpow :
        (𝔼 η : Fin N → Bool,
          Real.cosh (t * (∑ j : Fin N, signVal (η j)) ^ (n - 1))) ^ (M - 1) ≤
        Real.exp (((M - 1 : ℕ) : ℝ) *
          (t ^ 2 * (N : ℝ) ^ (n - 1) * ((2 * (n - 1) - 1)‼ : ℝ) / 2 +
            (t ^ 2 * B ^ (2 * (n - 1)) / 2) ^ 2 +
            2 * Real.exp (t * (N : ℝ) ^ (n - 1) - B ^ 2 / (2 * (N : ℝ))))) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ => (Real.cosh_pos _).le) hcosh (M - 1)
    calc (∑ i : Fin N, 𝔼 ξ : Fin M → Fin N → Bool,
            if nSpinUpdate n ξ (ξ μ) i ≠ ξ μ i then (1 : ℝ) else 0)
        ≤ ∑ _i : Fin N, Real.exp (-(t * (N : ℝ) ^ (n - 1))) *
            Real.exp (((M - 1 : ℕ) : ℝ) *
              (t ^ 2 * (N : ℝ) ^ (n - 1) * ((2 * (n - 1) - 1)‼ : ℝ) / 2 +
                (t ^ 2 * B ^ (2 * (n - 1)) / 2) ^ 2 +
                2 * Real.exp (t * (N : ℝ) ^ (n - 1) - B ^ 2 / (2 * (N : ℝ))))) :=
          Finset.sum_le_sum fun i _ => (nSpin_neuron_flip_prob_le hn μ i t).trans
            (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Real.exp_add]
  · have h1 := Cslib.ForMathlib.Fintype.expect_boole_le_one (𝕜 := ℝ)
      (fun ξ : Fin M → Fin N → Bool => ∃ i : Fin N, nSpinUpdate n ξ (ξ μ) i ≠ ξ μ i)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hexp : 1 ≤ Real.exp (-(t * (N : ℝ) ^ (n - 1)) +
        ((M - 1 : ℕ) : ℝ) * (t ^ 2 * (N : ℝ) ^ (n - 1) * ((2 * (n - 1) - 1)‼ : ℝ) / 2 +
          (t ^ 2 * B ^ (2 * (n - 1)) / 2) ^ 2 +
          2 * Real.exp (t * (N : ℝ) ^ (n - 1) - B ^ 2 / (2 * (N : ℝ))))) := by
      refine Real.one_le_exp ?_
      have hterm1 : 0 ≤ -(t * (N : ℝ) ^ (n - 1)) := by
        nlinarith [pow_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (n - 1)]
      have hterm2 : 0 ≤ ((M - 1 : ℕ) : ℝ) *
          (t ^ 2 * (N : ℝ) ^ (n - 1) * ((2 * (n - 1) - 1)‼ : ℝ) / 2 +
            (t ^ 2 * B ^ (2 * (n - 1)) / 2) ^ 2 +
            2 * Real.exp (t * (N : ℝ) ^ (n - 1) - B ^ 2 / (2 * (N : ℝ)))) := by positivity
      linarith
    exact h1.trans (one_le_mul_of_one_le_of_one_le hN1 hexp)

/-! ### Asymptotic `n`-spin single-pattern stability -/

private theorem nSpin_exponent_bound {M N k : ℕ} {c : ℝ}
    (hNpos : (0 : ℝ) < N) (hc_gt : 2 * ((2 * k - 1)‼ : ℝ) < c)
    (hMN : (M : ℝ) ≤ (N : ℝ) ^ k / (c * Real.log (N : ℝ)))
    (hlog_tail : 2 * (((2 * k - 1)‼ : ℝ)⁻¹ * c + (k : ℝ) + 1) ≤ Real.log (N : ℝ))
    (hremSm : (Real.log (N : ℝ)) ^ (4 * k + 3) / (N : ℝ) ^ k <
      4 / ((((2 * k - 1)‼ : ℝ)⁻¹) ^ 4 * c ^ 3)) :
    let κ : ℝ := ((2 * k - 1)‼ : ℝ)
    let t : ℝ := κ⁻¹ * c * Real.log (N : ℝ) / (N : ℝ) ^ k
    let B : ℝ := Real.sqrt (N : ℝ) * Real.log (N : ℝ)
    (N : ℝ) * Real.exp (-(t * (N : ℝ) ^ k) +
      ((M - 1 : ℕ) : ℝ) * (t ^ 2 * (N : ℝ) ^ k * κ / 2 +
        (t ^ 2 * B ^ (2 * k) / 2) ^ 2 +
        2 * Real.exp (t * (N : ℝ) ^ k - B ^ 2 / (2 * (N : ℝ))))) ≤
      Real.exp (-((c / (2 * κ) - 1) * Real.log (N : ℝ)) + 2) := by
  intro κ t B
  have hNk_pos : 0 < (N : ℝ) ^ k := pow_pos hNpos k
  have hκ_ge1 : (1 : ℝ) ≤ κ := Nat.one_le_cast.mpr (Nat.doubleFactorial_pos (2 * k - 1))
  have hκ_pos : 0 < κ := by linarith
  have hc_pos : 0 < c := by linarith
  have hlog2 : 2 ≤ Real.log (N : ℝ) := by
    have : 0 ≤ κ⁻¹ * c := by positivity
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hclog : 1 ≤ c * Real.log (N : ℝ) := by nlinarith
  have htNk : t * (N : ℝ) ^ k = κ⁻¹ * c * Real.log (N : ℝ) := by
    dsimp only [t]
    field_simp [hNk_pos.ne']
  have hB_sq : B ^ 2 = (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    dsimp only [B]
    rw [mul_pow, Real.sq_sqrt hNpos.le]
  conv_lhs =>
    arg 1
    rw [← Real.exp_log hNpos]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm_le : ((M - 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ k / (c * Real.log (N : ℝ)) :=
    (by exact_mod_cast Nat.sub_le M 1 : ((M - 1 : ℕ) : ℝ) ≤ M).trans hMN
  have hA : ((M - 1 : ℕ) : ℝ) * (t ^ 2 * (N : ℝ) ^ k * κ / 2) ≤
      (c / (2 * κ)) * Real.log (N : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hm_le (by positivity)).trans_eq ?_
    dsimp only [t]
    field_simp [hNk_pos.ne', hc_pos.ne', hlog_pos.ne', hκ_pos.ne']
  have hB : ((M - 1 : ℕ) : ℝ) * (t ^ 2 * B ^ (2 * k) / 2) ^ 2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hm_le (by positivity)).trans ?_
    have heq : (N : ℝ) ^ k / (c * Real.log (N : ℝ)) * (t ^ 2 * B ^ (2 * k) / 2) ^ 2 =
        ((κ⁻¹) ^ 4 * c ^ 3 / 4) * ((Real.log (N : ℝ)) ^ (4 * k + 3) / (N : ℝ) ^ k) := by
      rw [pow_mul, hB_sq, mul_pow, ← pow_mul]
      dsimp only [t]
      field_simp [hNk_pos.ne', hc_pos.ne', hlog_pos.ne']
      ring
    rw [heq]
    refine (mul_le_mul_of_nonneg_left hremSm.le (by positivity)).trans_eq ?_
    dsimp only [κ]
    field_simp [(inv_pos.mpr hκ_pos).ne', hc_pos.ne']
  have hC : ((M - 1 : ℕ) : ℝ) *
      (2 * Real.exp (t * (N : ℝ) ^ k - B ^ 2 / (2 * (N : ℝ)))) ≤ 1 := by
    have hm_Nk : ((M - 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ k :=
      hm_le.trans ((div_le_iff₀ (mul_pos hc_pos hlog_pos)).mpr (by nlinarith))
    refine (mul_le_mul_of_nonneg_right hm_Nk (by positivity)).trans ?_
    rw [htNk, show B ^ 2 / (2 * (N : ℝ)) = (Real.log (N : ℝ)) ^ 2 / 2 by
      rw [hB_sq]; field_simp [hNpos.ne']]
    calc (N : ℝ) ^ k * (2 * Real.exp (κ⁻¹ * c * Real.log (N : ℝ) - (Real.log (N : ℝ)) ^ 2 / 2))
        ≤ Real.exp ((k : ℝ) * Real.log (N : ℝ)) *
            (Real.exp 1 * Real.exp (κ⁻¹ * c * Real.log (N : ℝ) - (Real.log (N : ℝ)) ^ 2 / 2)) := by
          rw [Real.exp_natCast_mul, Real.exp_log hNpos]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)])
              (Real.exp_pos _).le) hNk_pos.le
      _ = Real.exp ((k : ℝ) * Real.log (N : ℝ) + 1 +
            (κ⁻¹ * c * Real.log (N : ℝ) - (Real.log (N : ℝ)) ^ 2 / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hlead : t * (N : ℝ) ^ k = (c / κ) * Real.log (N : ℝ) := by rw [htNk]; ring
  have hγ_eq : Real.log (N : ℝ) - c / κ * Real.log (N : ℝ) + c / (2 * κ) * Real.log (N : ℝ) =
      -((c / (2 * κ) - 1) * Real.log (N : ℝ)) := by field_simp [hκ_pos.ne']; ring
  rw [hlead] at hC
  rw [hlead, mul_add, mul_add]
  linarith

/-- Asymptotic single-pattern stability for the `n`-spin polynomial Hebbian model (independent
formulation crediting [Demircigil2017] for the model and proof ideas): for every `n ≥ 2` and
`c > 2 * (2 n - 3)‼`, given integer-valued loads `M(N) ≤ N^{n-1} / (c * log N)` eventually and a
deterministic row index `μ : ∀ N, Fin (M N)` chosen before sampling (requiring `M(N) ≥ 1`), the
pattern `ξ^{μ_N}` is a fixed point of `nSpinUpdate n` (with tie rule `0 ↦ +1`) with probability
tending to `1` as `N → ∞`. -/
theorem nSpin_single_stability_tendsto_zero {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : 2 * ((2 * n - 3)‼ : ℝ) < c) {M : ℕ → ℕ}
    (hM : ∀ᶠ N : ℕ in atTop,
      (M N : ℝ) ≤ (N : ℝ) ^ (n - 1) / (c * Real.log (N : ℝ)))
    (μ : ∀ N, Fin (M N)) :
    Tendsto (fun N : ℕ =>
      𝔼 ξ : Fin (M N) → Fin N → Bool,
        if ∃ i : Fin N, nSpinUpdate n ξ (ξ (μ N)) i ≠ ξ (μ N) i then (1 : ℝ) else 0)
      atTop (𝓝 0) := by
  set k : ℕ := n - 1
  have hk : 1 ≤ k := by omega
  have h2k : 2 * k - 1 = 2 * n - 3 := by omega
  set κ : ℝ := ((2 * k - 1)‼ : ℝ)
  have hκ_pos : 0 < κ := Nat.cast_pos.mpr (Nat.doubleFactorial_pos (2 * k - 1))
  have hc_gt : 2 * κ < c := by rwa [show κ = ((2 * n - 3)‼ : ℝ) by rw [← h2k]]
  have hc_pos : 0 < c := by linarith
  have hγ_pos : 0 < c / (2 * κ) - 1 := sub_pos.mpr ((one_lt_div (by positivity)).mpr hc_gt)
  have hub_lim : Tendsto (fun N : ℕ =>
      Real.exp (-((c / (2 * κ) - 1) * Real.log (N : ℝ)) + 2)) atTop (𝓝 0) := by
    simpa only [Real.exp_add, neg_mul, zero_mul] using
      (Cslib.ForMathlib.Real.tendsto_exp_neg_mul_log_natCast hγ_pos).mul_const (Real.exp 2)
  refine squeeze_zero'
    (Eventually.of_forall fun _ => Cslib.ForMathlib.Fintype.expect_boole_nonneg _) ?_ hub_lim
  have h_log_big : ∀ᶠ N : ℕ in atTop, 2 * (κ⁻¹ * c + (k : ℝ) + 1) ≤ Real.log (N : ℝ) :=
    Cslib.ForMathlib.Real.tendsto_log_natCast_atTop.eventually (eventually_ge_atTop _)
  have h_rem_small : ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ (4 * k + 3) / (N : ℝ) ^ k < 4 / ((κ⁻¹) ^ 4 * c ^ 3) := by
    have hlim : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (4 * k + 3) / (N : ℝ) ^ k)
        atTop (𝓝 0) := by
      have h := ((isLittleO_log_rpow_rpow_atTop ((4 * k + 3 : ℕ) : ℝ)
        (by positivity : (0 : ℝ) < (k : ℝ))).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
      exact h.congr fun N => by simp only [Function.comp_apply, Real.rpow_natCast]
    exact hlim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop 2, hM, h_log_big, h_rem_small] with N hN2 hMN hlogB hremSm
  exact (nSpin_single_stability_error_le (by omega) (μ N)
      (κ⁻¹ * c * Real.log (N : ℝ) / (N : ℝ) ^ k) (Real.sqrt (N : ℝ) * Real.log (N : ℝ))).trans
    (nSpin_exponent_bound (Nat.cast_pos.mpr (by omega)) hc_gt hMN hlogB hremSm)

/-! ### Non-vacuity and boundary witnesses -/

/-- Tie-boundary witness: for `n = 3`, `N = 1`, and two opposite stored bits, the local field on
the negative row (`true`, sign `-1`) vanishes, so the `0 ↦ +1` tie rule flips it to `false`. This
shows why the weak inequality in `nSpin_pow_le_noise_of_update_ne` is tight. -/
private example :
    let ξ : Fin 2 → Fin 1 → Bool := ![fun _ => false, fun _ => true]
    nSpinField 3 ξ (ξ 1) 0 = 0 ∧ nSpinUpdate 3 ξ (ξ 1) 0 = false ∧
      nSpinUpdate 3 ξ (ξ 1) 0 ≠ ξ 1 0 := by
  intro ξ
  have hf : nSpinField 3 ξ (ξ 1) 0 = 0 := by
    rw [nSpinField_eq (by omega)]
    simp [ξ, Fin.sum_univ_two, signVal]
  have hupd : nSpinUpdate 3 ξ (ξ 1) 0 = false := by
    simp [nSpinUpdate_def, hf, signRound]
  exact ⟨hf, hupd, by rw [hupd]; simp [ξ]⟩

/-- Witness: for `n = 2`, `c = 3 > 2 * 1‼`, and `M(N) = 1`, the hypotheses of
`nSpin_single_stability_tendsto_zero` are simultaneously satisfied and the instability probability
vanishes as `N → ∞`. -/
private example :
    Tendsto (fun N : ℕ =>
      𝔼 ξ : Fin 1 → Fin N → Bool,
        if ∃ i : Fin N, nSpinUpdate 2 ξ (ξ 0) i ≠ ξ 0 i then (1 : ℝ) else 0)
      atTop (𝓝 0) := by
  refine nSpin_single_stability_tendsto_zero (n := 2) le_rfl (c := 3) ?_ (M := fun _ => 1) ?_
    (fun _ => 0)
  · norm_num [Nat.doubleFactorial]
  · have hlim : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) / (N : ℝ) < 1 / 3 := by
      have h := (Cslib.ForMathlib.Real.tendsto_log_pow_div_natCast 1).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
      filter_upwards [h] with N hN
      simpa only [pow_one] using hN
    filter_upwards [eventually_ge_atTop 2, hlim] with N hN2 hlt
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    simp only [Nat.cast_one, Nat.reduceSub, pow_one]
    rw [le_div_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hNpos).mp hlt
    linarith

end Cslib.MachineLearning.Hopfield.DenseAM
