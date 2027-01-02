/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.Hopfield.DenseAM.Dynamics
public import CslibFrontier.Probability.BinaryKL
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Expect.Bounds
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Foundations.Probability.CoordinateExpectation
import CslibFrontier.Probability.BitString.Rademacher.Cramer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential storage capacity of dense associative memory (Demircigil et al. 2017)

Formalizes Theorem 1.3 and Remarks 1.4–1.5 of Demircigil, Heusel, Löwe, Upgang, and Vermet
[Demircigil2017] for the exponential-interaction Krotov–Hopfield dense associative memory
(`F = Real.exp`):

* **Rademacher Cramér rate function (`rademacherRate`):**
  `I(x) = binaryKL ((1 + x) / 2) (1 / 2)` (equivalently
  `((1 + x) * log (1 + x) + (1 - x) * log (1 - x)) / 2` on `[-1, 1]`), reusing
  `Cslib.Probability.binaryKL` and the exact Cramér–Chernoff upper tail
  `Cslib.BitString.expect_sum_signVal_ge_le`.
* **Exponential storage capacity (`demircigil_exp_uniform_bound`,
  `demircigil_exp_recovery_tendsto_zero`, `demircigil_exp_all_stability_tendsto_zero`):**
  for any corruption radius `ρ ∈ [0, 1/2)`, `α < I(1 - 2 ρ) / 2`, and
  `M(N) ≤ exp (α N) + 1` eventually (covering `⌊exp (α N)⌋₊ + 1`), all `M(N)` corrupted probes
  `g μ (ξ μ)` within Hamming radius `ρ N` (depending only on the target pattern `ξ μ`) are
  simultaneously recovered in one synchronous step `denseUpdate Real.exp` with probability tending
  to `1` as `N → ∞`. Averaging over independent corruption randomness immediately yields
  Demircigil's random-sphere (Theorem 1.3) and random-ball (Remark 1.5) statements; setting
  `ρ = 0` (`α < log 2 / 2`) yields simultaneous fixed-point stability (Remark 1.4).

## Main definitions

* `Cslib.MachineLearning.Hopfield.DenseAM.rademacherRate`: Rademacher Cramér rate function
  `binaryKL ((1 + x) / 2) (1 / 2)`.

## Main results

* `Cslib.MachineLearning.Hopfield.DenseAM.denseUpdate_exp_eq_of_sum_lt`: deterministic
  signal-vs-noise recovery criterion for `denseUpdate Real.exp`.
* `Cslib.MachineLearning.Hopfield.DenseAM.demircigil_exp_uniform_bound`: uniform vanishing bound
  over all pattern counts `M ≤ exp (α N) + 1` and all corruption maps within Hamming radius `ρ N`.
* `Cslib.MachineLearning.Hopfield.DenseAM.demircigil_exp_recovery_tendsto_zero`: simultaneous
  one-step recovery of exponentially many patterns ([Demircigil2017], Theorem 1.3).
* `Cslib.MachineLearning.Hopfield.DenseAM.demircigil_exp_all_stability_tendsto_zero`: simultaneous
  fixed-point stability of `exp (α N)` patterns for `α < log 2 / 2` ([Demircigil2017], Remark 1.4).

## References

* [M. Demircigil, J. Heusel, M. Löwe, S. Upgang, and F. Vermet, *On a model of associative memory
  with huge storage capacity*][Demircigil2017], J. Stat. Phys. 168 (2017), 288–299.
-/

public noncomputable section

namespace Cslib.MachineLearning.Hopfield.DenseAM

open Cslib.BitString Cslib.ForMathlib.Real Cslib.MachineLearning.Hopfield.Classical
  Cslib.Probability Filter Set
open scoped BigOperators Topology

/-! ### Rademacher Cramér rate function via `binaryKL` -/

/-- Cramér rate function of a fair `±1` Rademacher random variable ([Demircigil2017],
Theorem 1.3): `I(x) = binaryKL ((1 + x) / 2) (1 / 2)`. -/
def rademacherRate (x : ℝ) : ℝ := binaryKL ((1 + x) / 2) (1 / 2)

/-- Defining formula for `rademacherRate`. -/
theorem rademacherRate_def (x : ℝ) :
    rademacherRate x = binaryKL ((1 + x) / 2) (1 / 2) := by
  rw [rademacherRate]

/-- `rademacherRate 0 = 0`. -/
@[simp] theorem rademacherRate_zero : rademacherRate 0 = 0 := by
  norm_num [rademacherRate_def]

/-- `rademacherRate 1 = log 2`. -/
@[simp] theorem rademacherRate_one : rademacherRate 1 = Real.log 2 := by
  rw [rademacherRate_def, binaryKL_eq_mul_log (by norm_num) (by norm_num)]
  norm_num

/-- `rademacherRate` is even. -/
theorem rademacherRate_neg (x : ℝ) : rademacherRate (-x) = rademacherRate x := by
  rw [rademacherRate_def, rademacherRate_def, ← binaryKL_complement]
  congr 1 <;> ring

/-- `rademacherRate` is continuous on `ℝ`. -/
theorem continuous_rademacherRate : Continuous rademacherRate := by
  have h : rademacherRate = fun x => binaryKL ((1 + x) / 2) (1 / 2) := funext rademacherRate_def
  rw [h]
  fun_prop

/-- `rademacherRate` is nonnegative on `[-1, 1]`. -/
theorem rademacherRate_nonneg {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ rademacherRate x :=
  binaryKL_nonneg ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by norm_num)

/-- `rademacherRate` is strictly increasing on `[0, 1]`. -/
theorem rademacherRate_strictMonoOn : StrictMonoOn rademacherRate (Icc 0 1) := by
  intro x hx y hy hxy
  rw [rademacherRate_def, rademacherRate_def]
  rcases hx.1.eq_or_lt with rfl | hx0
  · have htan := binaryKL_tangent_lt (p := 1 / 2) (θ := 1 / 2) (x := (1 + y) / 2)
      (by norm_num) (by norm_num) ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
    rw [(hasDerivAt_binaryKL_left (by norm_num) (by norm_num) (by norm_num) (by norm_num)).deriv]
      at htan
    norm_num at htan ⊢
    linarith
  · have htan := binaryKL_tangent_lt (p := 1 / 2) (θ := (1 + x) / 2) (x := (1 + y) / 2)
      (by norm_num) ⟨by linarith, by linarith [hy.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
    rw [(hasDerivAt_binaryKL_left (by linarith) (by linarith [hy.2]) (by norm_num)
      (by norm_num)).deriv] at htan
    have hlog : Real.log ((1 - ((1 + x) / 2)) / (1 - 1 / 2)) <
        Real.log (((1 + x) / 2) / (1 / 2)) :=
      Real.log_lt_log (by norm_num; linarith [hy.2, hxy]) (by norm_num; linarith [hx0])
    nlinarith

private theorem one_add_sub_tanh_eq (θ : ℝ) :
    1 + Real.tanh θ = Real.exp θ / Real.cosh θ ∧
      1 - Real.tanh θ = Real.exp (-θ) / Real.cosh θ := by
  have hc : 0 < Real.cosh θ := Real.cosh_pos θ
  constructor
  · rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp [hc.ne']
    ring
  · rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp [hc.ne']
    ring

private theorem fenchel_rademacherRate_eq (θ : ℝ) :
    θ * Real.tanh θ - rademacherRate (Real.tanh θ) = Real.log (Real.cosh θ) := by
  have hc : 0 < Real.cosh θ := Real.cosh_pos θ
  obtain ⟨h1p, h1m⟩ := one_add_sub_tanh_eq θ
  rw [rademacherRate_def, binaryKL_eq_mul_log (by norm_num) (by norm_num),
    show (1 + Real.tanh θ) / 2 / (1 / 2) = Real.exp θ / Real.cosh θ by rw [← h1p]; ring,
    show (1 - (1 + Real.tanh θ) / 2) / (1 - 1 / 2) = Real.exp (-θ) / Real.cosh θ by
      rw [← h1m]; ring,
    show 1 - (1 + Real.tanh θ) / 2 = (1 - Real.tanh θ) / 2 by ring,
    Real.log_div (Real.exp_pos _).ne' hc.ne', Real.log_div (Real.exp_pos _).ne' hc.ne',
    Real.log_exp, Real.log_exp]
  ring

private theorem fenchel_rademacherRate_le {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (θ : ℝ) :
    θ * x - rademacherRate x ≤ Real.log (Real.cosh θ) := by
  have htanh_lt : Real.tanh θ < 1 := Real.tanh_lt_one θ
  have htanh_gt : -1 < Real.tanh θ := by
    have := Real.tanh_lt_one (-θ)
    rw [Real.tanh_neg] at this
    linarith
  rcases eq_or_ne x (Real.tanh θ) with rfl | hne
  · exact (fenchel_rademacherRate_eq θ).le
  · have htan := binaryKL_tangent_lt (p := 1 / 2) (θ := (1 + Real.tanh θ) / 2) (x := (1 + x) / 2)
      (by norm_num) ⟨by linarith, by linarith⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      (by intro h; exact hne (by linarith))
    have hderiv : deriv (fun z => binaryKL z (1 / 2)) ((1 + Real.tanh θ) / 2) = 2 * θ := by
      rw [(hasDerivAt_binaryKL_left (by linarith) (by linarith) (by norm_num) (by norm_num)).deriv]
      obtain ⟨h1p, h1m⟩ := one_add_sub_tanh_eq θ
      rw [show (1 + Real.tanh θ) / 2 / (1 / 2) = Real.exp θ / Real.cosh θ by rw [← h1p]; ring,
        show (1 - (1 + Real.tanh θ) / 2) / (1 - 1 / 2) = Real.exp (-θ) / Real.cosh θ by
          rw [← h1m]; ring,
        Real.log_div (Real.exp_pos _).ne' (Real.cosh_pos _).ne',
        Real.log_div (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp, Real.log_exp]
      ring
    rw [hderiv, ← rademacherRate_def, ← rademacherRate_def] at htan
    linarith [fenchel_rademacherRate_eq θ]

/-- Key variational inequality for Theorem 1.3: for all `0 ≤ x ≤ s ≤ 1`,
`x - rademacherRate x ≤ s - rademacherRate s / 2`. -/
private theorem sub_rademacherRate_le {x s : ℝ} (hx0 : 0 ≤ x) (hxs : x ≤ s) (hs1 : s ≤ 1) :
    x - rademacherRate x ≤ s - rademacherRate s / 2 := by
  set t₁ : ℝ := Real.tanh 1
  have ht1_pos : 0 < t₁ := by
    rw [show t₁ = Real.tanh 1 from rfl, Real.tanh_eq_sinh_div_cosh]
    refine div_pos ?_ (Real.cosh_pos 1)
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)]
  have ht1_lt : t₁ < 1 := Real.tanh_lt_one 1
  by_cases hst : s ≤ t₁
  · rcases hxs.eq_or_lt with rfl | hlt
    · linarith [rademacherRate_nonneg ⟨by linarith, hs1⟩]
    · have htan := binaryKL_tangent_lt (p := 1 / 2) (θ := (1 + s) / 2) (x := (1 + x) / 2)
        (by norm_num) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      rw [(hasDerivAt_binaryKL_left (by linarith) (by linarith) (by norm_num) (by norm_num)).deriv,
        ← rademacherRate_def, ← rademacherRate_def] at htan
      have hratio : ((1 + s) / 2 / (1 / 2)) / ((1 - (1 + s) / 2) / (1 - 1 / 2)) ≤ Real.exp 2 := by
        rw [show ((1 + s) / 2 / (1 / 2)) / ((1 - (1 + s) / 2) / (1 - 1 / 2)) =
            (1 + s) / (1 - s) by ring]
        have ht_eq : (1 + t₁) / (1 - t₁) = Real.exp 2 := by
          have hth := Real.tanh_half_eq_exp_sub_one_div 2
          norm_num at hth
          rw [show t₁ = Real.tanh 1 from rfl, hth]
          have : Real.exp 2 + 1 ≠ 0 := by positivity
          field_simp [this]
          ring
        rw [← ht_eq, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hlog : Real.log ((1 + s) / 2 / (1 / 2)) - Real.log ((1 - (1 + s) / 2) / (1 - 1 / 2)) ≤
          2 := by
        have hpos1 : (0 : ℝ) < (1 + s) / 2 / (1 / 2) := by norm_num; linarith
        have hpos2 : (0 : ℝ) < (1 - (1 + s) / 2) / (1 - 1 / 2) := by norm_num; linarith
        rw [← Real.log_div hpos1.ne' hpos2.ne']
        exact (Real.log_le_log (div_pos hpos1 hpos2) hratio).trans_eq (Real.log_exp 2)
      have hIs : 0 ≤ rademacherRate s := rademacherRate_nonneg ⟨by linarith, hs1⟩
      nlinarith
  · push Not at hst
    have hfy : x - rademacherRate x ≤ Real.log (Real.cosh 1) := by
      simpa using fenchel_rademacherRate_le ⟨by linarith, hxs.trans hs1⟩ 1
    refine hfy.trans ?_
    have hden : 0 < 1 - t₁ := sub_pos.mpr ht1_lt
    set a : ℝ := (1 - s) / (1 - t₁)
    set b : ℝ := (s - t₁) / (1 - t₁)
    have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hden.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp [hden.ne']
      ring
    have hs_eq : a * ((1 + t₁) / 2) + b * 1 = (1 + s) / 2 := by
      dsimp [a, b]
      field_simp [hden.ne']
      ring
    have hconv := (convexOn_binaryKL (p := 1 / 2) (by norm_num)).2
      (show (1 + t₁) / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) ha hb hab
    simp only [smul_eq_mul, hs_eq] at hconv
    have h1 : binaryKL 1 (1 / 2) = Real.log 2 := by
      rw [binaryKL_eq_mul_log (by norm_num) (by norm_num)]
      norm_num
    rw [← rademacherRate_def, ← rademacherRate_def, h1] at hconv
    have hend1 : Real.log (Real.cosh 1) ≤ t₁ - rademacherRate t₁ / 2 := by
      linarith [fenchel_rademacherRate_eq 1, rademacherRate_nonneg ⟨by linarith, ht1_lt.le⟩]
    have hend2 : Real.log (Real.cosh 1) ≤ 1 - Real.log 2 / 2 := by
      have hc1 : Real.log (Real.cosh 1) ≤ 1 / 2 := by
        have := Real.log_le_log (Real.cosh_pos 1) (Real.cosh_le_exp_half_sq 1)
        rwa [one_pow, Real.log_exp] at this
      linarith [Real.log_two_lt_d9]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hend1 ha)
      (mul_le_mul_of_nonneg_left hend2 hb)
    have hst_eq : a * t₁ + b * 1 = s := by
      dsimp [a, b]
      field_simp [hden.ne']
      ring
    rw [← add_mul, hab, one_mul] at hcomb
    linarith

/-! ### Bucket Chernoff bound and exponential-overlap tail -/

private theorem expect_row_count_ge_le {m N : ℕ} (P : (Fin N → Bool) → Prop) [DecidablePred P]
    (r : ℝ) :
    (𝔼 η : Fin m → Fin N → Bool,
      if r ≤ ∑ ν : Fin m, (if P (η ν) then (1 : ℝ) else 0) then (1 : ℝ) else 0) ≤
      Real.exp (-r + Real.exp 1 * (m : ℝ) * 𝔼 y : Fin N → Bool, if P y then (1 : ℝ) else 0) := by
  set p : ℝ := 𝔼 y : Fin N → Bool, if P y then (1 : ℝ) else 0
  have hch :
      (𝔼 η : Fin m → Fin N → Bool,
        if r ≤ ∑ ν : Fin m, (if P (η ν) then (1 : ℝ) else 0) then (1 : ℝ) else 0) ≤
        Real.exp (-r) * 𝔼 η : Fin m → Fin N → Bool,
          ∏ ν : Fin m, Real.exp (if P (η ν) then (1 : ℝ) else 0) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun η _ => ?_
    rw [← Real.exp_sum, ← Real.exp_add]
    split_ifs with h
    · exact Real.one_le_exp (by linarith)
    · exact (Real.exp_pos _).le
  have hprod :
      (𝔼 η : Fin m → Fin N → Bool, ∏ ν : Fin m, Real.exp (if P (η ν) then (1 : ℝ) else 0)) =
      (𝔼 y : Fin N → Bool, Real.exp (if P y then (1 : ℝ) else 0)) ^ m := by
    rw [← Cslib.ForMathlib.Fintype.prod_expect (fun (_ : Fin m) (y : Fin N → Bool) =>
      Real.exp (if P y then (1 : ℝ) else 0)), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrow : (𝔼 y : Fin N → Bool, Real.exp (if P y then (1 : ℝ) else 0)) ≤
      Real.exp (Real.exp 1 * p) := by
    calc (𝔼 y : Fin N → Bool, Real.exp (if P y then (1 : ℝ) else 0))
        ≤ 𝔼 y : Fin N → Bool, (1 + Real.exp 1 * if P y then (1 : ℝ) else 0) :=
          Finset.expect_le_expect fun y _ => by split_ifs <;> simp [Real.exp_zero]
      _ = 1 + Real.exp 1 * p := by
          rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
            ← Finset.mul_expect]
      _ ≤ Real.exp (Real.exp 1 * p) := by linarith [Real.add_one_le_exp (Real.exp 1 * p)]
  rw [hprod] at hch
  refine hch.trans ?_
  calc Real.exp (-r) * (𝔼 y : Fin N → Bool, Real.exp (if P y then (1 : ℝ) else 0)) ^ m
      ≤ Real.exp (-r) * (Real.exp (Real.exp 1 * p)) ^ m := by gcongr
    _ = Real.exp (-r + Real.exp 1 * (m : ℝ) * p) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        ring

private theorem exp_overlap_bucket_exists {m N : ℕ} (hN : 0 < N) {s α ε : ℝ}
    (hα_le : α ≤ s - 3 * ε) (hε0 : 0 < ε)
    (hm : (m : ℝ) ≤ Real.exp (α * (N : ℝ)))
    (hN_sum : ((N : ℝ) + 2) * Real.exp 2 < Real.exp ((N : ℝ) * (ε / 2)))
    {η : Fin m → Fin N → Bool}
    (hη : Real.exp ((N : ℝ) * s - 2) ≤ ∑ ν : Fin m, Real.exp (∑ j : Fin N, signVal (η ν j))) :
    let xk : Fin (N + 1) → ℝ := fun k => (2 * (k : ℝ) - (N : ℝ)) / (N : ℝ)
    let C : Fin (N + 1) → ℝ := fun k =>
      ∑ ν : Fin m, if countPos (η ν) = k.val then (1 : ℝ) else 0
    ∃ k : Fin (N + 1),
      (s - ε < xk k ∧ 1 ≤ C k) ∨
        (0 ≤ xk k ∧ xk k ≤ s - ε ∧ Real.exp ((N : ℝ) * (s - xk k - ε / 2)) ≤ C k) := by
  intro xk C
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hspin_eq (y : Fin N → Bool) :
      ∑ j : Fin N, signVal (y j) = 2 * (countPos y : ℝ) - (N : ℝ) := by
    have h1 := sum_signVal_mul_signVal_eq_two_mul_card_sub y (fun _ => false)
    simpa [countPos_def, signVal_false, mul_one] using h1
  have hcnt_le (y : Fin N → Bool) : countPos y ≤ N := by
    rw [countPos_def]
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have hpart_fn (f : Fin (N + 1) → ℝ) (ν : Fin m) :
      ∑ k : Fin (N + 1), (if countPos (η ν) = k.val then (1 : ℝ) else 0) * f k =
        f ⟨countPos (η ν), Nat.lt_succ_of_le (hcnt_le (η ν))⟩ := by
    let k₀ : Fin (N + 1) := ⟨countPos (η ν), Nat.lt_succ_of_le (hcnt_le (η ν))⟩
    rw [Finset.sum_eq_single k₀ (fun k _ hk => by
        simp [show countPos (η ν) ≠ k.val from fun h => hk (Fin.ext h.symm)])
      (fun h => (h (Finset.mem_univ k₀)).elim)]
    simp [k₀]
  by_contra hnone
  push Not at hnone
  have hC_sum : ∑ k : Fin (N + 1), C k = (m : ℝ) := by
    dsimp [C]
    rw [Finset.sum_comm]
    have h1 (ν : Fin m) :
        ∑ k : Fin (N + 1), (if countPos (η ν) = k.val then (1 : ℝ) else 0) = 1 := by
      simpa only [mul_one] using hpart_fn (fun _ => 1) ν
    simp [h1]
  have hdecomp : ∑ ν : Fin m, Real.exp (∑ j : Fin N, signVal (η ν j)) =
      ∑ k : Fin (N + 1), C k * Real.exp ((N : ℝ) * xk k) := by
    have hrow (ν : Fin m) : Real.exp (∑ j : Fin N, signVal (η ν j)) =
        ∑ k : Fin (N + 1), (if countPos (η ν) = k.val then (1 : ℝ) else 0) *
          Real.exp ((N : ℝ) * xk k) := by
      rw [hpart_fn]
      congr 1
      dsimp [xk]
      rw [hspin_eq]
      field_simp [hNpos.ne']
    simp_rw [hrow]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
  have hterm (k : Fin (N + 1)) :
      C k * Real.exp ((N : ℝ) * xk k) ≤ C k + Real.exp ((N : ℝ) * (s - ε / 2)) := by
    have hC_nn : 0 ≤ C k := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    by_cases hneg : xk k < 0
    · have hexp : Real.exp ((N : ℝ) * xk k) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith [mul_le_mul_of_nonneg_left hexp hC_nn, Real.exp_pos ((N : ℝ) * (s - ε / 2))]
    · push Not at hneg
      by_cases hhi : s - ε < xk k
      · have hlt1 : C k < 1 := (hnone k).1 hhi
        have hC0 : C k = 0 := by
          have hcast : ((Finset.univ.filter fun ν : Fin m => countPos (η ν) = k.val).card : ℝ) <
              1 := by simpa [C, Finset.sum_boole] using hlt1
          simpa [C, Finset.sum_boole] using Nat.cast_lt_one.mp hcast
        rw [hC0, zero_mul, zero_add]
        exact (Real.exp_pos _).le
      · push Not at hhi
        have hlt' : C k < Real.exp ((N : ℝ) * (s - xk k - ε / 2)) := (hnone k).2 hneg hhi
        have hmul : C k * Real.exp ((N : ℝ) * xk k) ≤ Real.exp ((N : ℝ) * (s - ε / 2)) :=
          (mul_le_mul_of_nonneg_right hlt'.le (Real.exp_pos _).le).trans_eq <| by
            rw [← Real.exp_add]
            congr 1
            ring
        linarith
  have htot : ∑ k : Fin (N + 1), C k * Real.exp ((N : ℝ) * xk k) ≤
      (m : ℝ) + ((N : ℝ) + 1) * Real.exp ((N : ℝ) * (s - ε / 2)) := by
    refine (Finset.sum_le_sum fun k _ => hterm k).trans_eq ?_
    rw [Finset.sum_add_distrib, hC_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hm_le : (m : ℝ) ≤ Real.exp ((N : ℝ) * (s - ε / 2)) :=
    hm.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hmul := mul_lt_mul_of_pos_right hN_sum (Real.exp_pos ((N : ℝ) * (s - ε / 2) - 2))
  rw [mul_assoc, ← Real.exp_add, ← Real.exp_add] at hmul
  rw [show (2 : ℝ) + ((N : ℝ) * (s - ε / 2) - 2) = (N : ℝ) * (s - ε / 2) by ring,
    show (N : ℝ) * (ε / 2) + ((N : ℝ) * (s - ε / 2) - 2) = (N : ℝ) * s - 2 by ring] at hmul
  linarith [hdecomp]

private theorem expect_sum_exp_overlap_ge_le {m N : ℕ} (hN : 0 < N)
    (τ : Fin N → Bool) {s α ε : ℝ} (hs1 : s ≤ 1) (hε0 : 0 < ε) (hεs : ε < s)
    (hgap : 3 * ε ≤ rademacherRate s / 2 - α)
    (hm : (m : ℝ) ≤ Real.exp (α * (N : ℝ)))
    (hN_emp : Real.exp (1 - (N : ℝ) * ε) ≤ 1 / 2)
    (hN_sum : ((N : ℝ) + 2) * Real.exp 2 < Real.exp ((N : ℝ) * (ε / 2))) :
    (𝔼 η : Fin m → Fin N → Bool,
      if Real.exp ((N : ℝ) * s - 2) ≤
          ∑ ν : Fin m, Real.exp (∑ j : Fin N, signVal (η ν j) * signVal (τ j))
      then (1 : ℝ) else 0) ≤
      ((N : ℝ) + 1) * Real.exp ((N : ℝ) * (α - rademacherRate (s - ε))) +
        ((N : ℝ) + 1) * Real.exp (-(Real.exp ((N : ℝ) * (ε / 2))) / 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let eg : (Fin m → Fin N → Bool) ≃ (Fin m → Fin N → Bool) :=
    { toFun := fun η ν j => τ j ^^ η ν j
      invFun := fun η ν j => τ j ^^ η ν j
      left_inv := fun η => by funext ν j; dsimp only; cases τ j <;> cases η ν j <;> rfl
      right_inv := fun η => by funext ν j; dsimp only; cases τ j <;> cases η ν j <;> rfl }
  have hgauge :
      (𝔼 η : Fin m → Fin N → Bool,
        if Real.exp ((N : ℝ) * s - 2) ≤
            ∑ ν : Fin m, Real.exp (∑ j : Fin N, signVal (η ν j) * signVal (τ j))
        then (1 : ℝ) else 0) =
      𝔼 η : Fin m → Fin N → Bool,
        if Real.exp ((N : ℝ) * s - 2) ≤ ∑ ν : Fin m, Real.exp (∑ j : Fin N, signVal (η ν j))
        then (1 : ℝ) else 0 := by
    rw [← Fintype.expect_equiv eg
      (fun η => if Real.exp ((N : ℝ) * s - 2) ≤
          ∑ ν : Fin m, Real.exp (∑ j : Fin N, signVal (eg η ν j) * signVal (τ j))
        then (1 : ℝ) else 0)
      (fun η => if Real.exp ((N : ℝ) * s - 2) ≤
          ∑ ν : Fin m, Real.exp (∑ j : Fin N, signVal (η ν j) * signVal (τ j))
        then (1 : ℝ) else 0) (fun _ => rfl)]
    refine Finset.expect_congr rfl fun η _ => ?_
    congr 2
    refine Finset.sum_congr rfl fun ν _ => congrArg Real.exp (Finset.sum_congr rfl fun j _ => ?_)
    simp only [eg, Equiv.coe_fn_mk, signVal_xor]
    rw [mul_right_comm, signVal_mul_self, one_mul]
  rw [hgauge]
  let xk : Fin (N + 1) → ℝ := fun k => (2 * (k : ℝ) - (N : ℝ)) / (N : ℝ)
  let C : Fin (N + 1) → (Fin m → Fin N → Bool) → ℝ := fun k η =>
    ∑ ν : Fin m, if countPos (η ν) = k.val then (1 : ℝ) else 0
  have hxk_le1 (k : Fin (N + 1)) : xk k ≤ 1 := by
    dsimp [xk]
    rw [div_le_one hNpos]
    have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    linarith
  have hα_le : α ≤ s - 3 * ε := by
    have h0 := sub_rademacherRate_le (x := 0) (s := s) le_rfl (by linarith) hs1
    simp only [rademacherRate_zero, sub_zero] at h0
    linarith
  have hpk (k : Fin (N + 1)) (hk0 : 0 ≤ xk k) :
      (𝔼 y : Fin N → Bool, if countPos y = k.val then (1 : ℝ) else 0) ≤
        Real.exp (-((N : ℝ) * rademacherRate (xk k))) := by
    refine (Cslib.ForMathlib.Fintype.expect_boole_mono fun y hy => ?_).trans
      (by simpa [rademacherRate_def, Fintype.card_fin] using
        expect_sum_signVal_ge_le (ι := Fin N) hk0 (hxk_le1 k))
    have h1 := sum_signVal_mul_signVal_eq_two_mul_card_sub y (fun _ => false)
    simp only [signVal_false, mul_one, Fintype.card_fin] at h1
    rw [h1, ← countPos_def, hy]
    dsimp [xk]
    field_simp [hNpos.ne']
    exact le_rfl
  have hHi (k : Fin (N + 1)) :
      (𝔼 η : Fin m → Fin N → Bool, if s - ε < xk k ∧ 1 ≤ C k η then (1 : ℝ) else 0) ≤
        Real.exp ((N : ℝ) * (α - rademacherRate (s - ε))) := by
    by_cases hhi : s - ε < xk k
    · have hmk : (𝔼 η : Fin m → Fin N → Bool,
          if s - ε < xk k ∧ 1 ≤ C k η then (1 : ℝ) else 0) ≤
          (m : ℝ) * 𝔼 y : Fin N → Bool, if countPos y = k.val then (1 : ℝ) else 0 := by
        have h1 : (𝔼 η : Fin m → Fin N → Bool,
            if s - ε < xk k ∧ 1 ≤ C k η then (1 : ℝ) else 0) ≤
            𝔼 η : Fin m → Fin N → Bool, C k η :=
          Finset.expect_le_expect fun η _ => by
            by_cases h : s - ε < xk k ∧ 1 ≤ C k η
            · simp [h]
            · simp only [h, ↓reduceIte]
              exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        refine h1.trans_eq ?_
        dsimp [C]
        rw [Finset.expect_sum_comm]
        simp_rw [Finset.expect_pi_eval
          (F := fun y : Fin N → Bool => if countPos y = k.val then (1 : ℝ) else 0)]
        simp
      have hk0 : 0 ≤ xk k := by linarith
      have hI := rademacherRate_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩
        ⟨hk0, hxk_le1 k⟩ hhi.le
      calc _ ≤ Real.exp (α * (N : ℝ)) * Real.exp (-((N : ℝ) * rademacherRate (xk k))) :=
            hmk.trans (mul_le_mul hm (hpk k hk0)
              (Cslib.ForMathlib.Fintype.expect_boole_nonneg _) (Real.exp_pos _).le)
        _ ≤ Real.exp ((N : ℝ) * (α - rademacherRate (s - ε))) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by nlinarith)
    · simp only [hhi, false_and, ↓reduceIte, Finset.expect_const Finset.univ_nonempty]
      exact (Real.exp_pos _).le
  have hMid (k : Fin (N + 1)) :
      (𝔼 η : Fin m → Fin N → Bool, if 0 ≤ xk k ∧ xk k ≤ s - ε ∧
        Real.exp ((N : ℝ) * (s - xk k - ε / 2)) ≤ C k η then (1 : ℝ) else 0) ≤
        Real.exp (-(Real.exp ((N : ℝ) * (ε / 2))) / 2) := by
    by_cases hmid : 0 ≤ xk k ∧ xk k ≤ s - ε
    · simp only [hmid.1, hmid.2, true_and]
      refine (expect_row_count_ge_le (fun y => countPos y = k.val) _).trans
        (Real.exp_le_exp.mpr ?_)
      have hvar := sub_rademacherRate_le hmid.1 (by linarith [hmid.2]) hs1
      have hemp : Real.exp 1 * (m : ℝ) *
          (𝔼 y : Fin N → Bool, if countPos y = k.val then (1 : ℝ) else 0) ≤
          Real.exp ((N : ℝ) * (s - xk k - ε / 2)) / 2 := by
        calc _ ≤ Real.exp 1 * Real.exp (α * (N : ℝ)) *
                Real.exp (-((N : ℝ) * rademacherRate (xk k))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hm (Real.exp_pos 1).le) (hpk k hmid.1)
                (Cslib.ForMathlib.Fintype.expect_boole_nonneg _) (by positivity)
          _ ≤ Real.exp (1 - (N : ℝ) * ε) * Real.exp ((N : ℝ) * (s - xk k - ε / 2)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith)
          _ ≤ (1 / 2) * Real.exp ((N : ℝ) * (s - xk k - ε / 2)) :=
              mul_le_mul_of_nonneg_right hN_emp (Real.exp_pos _).le
          _ = Real.exp ((N : ℝ) * (s - xk k - ε / 2)) / 2 := by ring
      have hrk_ge : Real.exp ((N : ℝ) * (ε / 2)) ≤ Real.exp ((N : ℝ) * (s - xk k - ε / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [hmid.2])
      linarith
    · have hzero (η : Fin m → Fin N → Bool) :
          (if 0 ≤ xk k ∧ xk k ≤ s - ε ∧
            Real.exp ((N : ℝ) * (s - xk k - ε / 2)) ≤ C k η then (1 : ℝ) else 0) = 0 := by
        rw [ite_eq_right]
        exact fun h => hmid ⟨h.1, h.2.1⟩
      simp only [hzero, Finset.expect_const Finset.univ_nonempty]
      exact (Real.exp_pos _).le
  calc (𝔼 η : Fin m → Fin N → Bool,
          if Real.exp ((N : ℝ) * s - 2) ≤ ∑ ν : Fin m, Real.exp (∑ j : Fin N, signVal (η ν j))
          then (1 : ℝ) else 0)
      ≤ ∑ k : Fin (N + 1), 𝔼 η : Fin m → Fin N → Bool,
          if (s - ε < xk k ∧ 1 ≤ C k η) ∨
            (0 ≤ xk k ∧ xk k ≤ s - ε ∧ Real.exp ((N : ℝ) * (s - xk k - ε / 2)) ≤ C k η)
          then (1 : ℝ) else 0 :=
        (Cslib.ForMathlib.Fintype.expect_boole_mono fun η hη =>
          exp_overlap_bucket_exists hN hα_le hε0 hm hN_sum hη).trans
          (Cslib.ForMathlib.Fintype.expect_boole_exists_le _)
    _ ≤ ∑ k : Fin (N + 1),
          (Real.exp ((N : ℝ) * (α - rademacherRate (s - ε))) +
            Real.exp (-(Real.exp ((N : ℝ) * (ε / 2))) / 2)) :=
        Finset.sum_le_sum fun k _ => by
          by_cases hhi : s - ε < xk k
          · have hnot : ¬(xk k ≤ s - ε) := not_le.mpr hhi
            have hle := hHi k
            have heq : (𝔼 η : Fin m → Fin N → Bool,
                if (s - ε < xk k ∧ 1 ≤ C k η) ∨
                  (0 ≤ xk k ∧ xk k ≤ s - ε ∧ Real.exp ((N : ℝ) * (s - xk k - ε / 2)) ≤ C k η)
                then (1 : ℝ) else 0) =
                𝔼 η : Fin m → Fin N → Bool,
                  if s - ε < xk k ∧ 1 ≤ C k η then (1 : ℝ) else 0 :=
              Finset.expect_congr rfl fun η _ => by simp [hhi, hnot]
            rw [heq]
            linarith [Real.exp_pos (-(Real.exp ((N : ℝ) * (ε / 2))) / 2)]
          · have hle := hMid k
            have heq : (𝔼 η : Fin m → Fin N → Bool,
                if (s - ε < xk k ∧ 1 ≤ C k η) ∨
                  (0 ≤ xk k ∧ xk k ≤ s - ε ∧ Real.exp ((N : ℝ) * (s - xk k - ε / 2)) ≤ C k η)
                then (1 : ℝ) else 0) =
                𝔼 η : Fin m → Fin N → Bool,
                  if 0 ≤ xk k ∧ xk k ≤ s - ε ∧
                    Real.exp ((N : ℝ) * (s - xk k - ε / 2)) ≤ C k η
                  then (1 : ℝ) else 0 :=
              Finset.expect_congr rfl fun η _ => by simp [hhi]
            rw [heq]
            linarith [Real.exp_pos ((N : ℝ) * (α - rademacherRate (s - ε)))]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one, mul_add]

/-! ### Deterministic recovery criterion and Theorem 1.3 -/

/-- Deterministic signal-vs-noise criterion for `F = Real.exp` ([Demircigil2017]): if
`∑ j, signVal (x j) * signVal (τ j) ≥ N * s` and
`∑ ν, exp (∑ j, signVal (η ν j) * signVal (τ j)) < exp (N * s - 2)`, then
`denseUpdate Real.exp (μ.insertNth x η) τ i = x i` for every neuron `i : Fin N`. -/
theorem denseUpdate_exp_eq_of_sum_lt {m N : ℕ} (μ : Fin (m + 1))
    (x τ : Fin N → Bool) (η : Fin m → Fin N → Bool) {s : ℝ}
    (hov : (N : ℝ) * s ≤ ∑ j : Fin N, signVal (x j) * signVal (τ j))
    (hnoise : ∑ ν : Fin m, Real.exp (∑ j : Fin N, signVal (η ν j) * signVal (τ j)) <
      Real.exp ((N : ℝ) * s - 2))
    (i : Fin N) :
    denseUpdate Real.exp (μ.insertNth x η) τ i = x i := by
  rw [denseUpdate_def]
  apply signRound_eq_of_mul_pos
  set c : ℝ := 1 - Real.exp (-2 : ℝ) with hc_def
  have hc_pos : 0 < c := by
    rw [hc_def]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  let term : (Fin N → Bool) → ℝ := fun y =>
    Real.exp (signVal (y i) + ∑ j ∈ Finset.univ.erase i, signVal (y j) * signVal (τ j)) -
      Real.exp (-signVal (y i) + ∑ j ∈ Finset.univ.erase i, signVal (y j) * signVal (τ j))
  have hterm_id (y : Fin N → Bool) :
      signVal (y i) * term y =
        c * Real.exp ((∑ j ∈ Finset.univ.erase i, signVal (y j) * signVal (τ j)) + 1) := by
    set a : ℝ := ∑ j ∈ Finset.univ.erase i, signVal (y j) * signVal (τ j)
    have hdiff : Real.exp (1 + a) - Real.exp (-1 + a) = c * Real.exp (a + 1) := by
      rw [hc_def, sub_mul, one_mul, ← Real.exp_add]
      congr 1 <;> (congr 1; ring)
    dsimp [term]
    cases y i
    · simp only [signVal_false, one_mul]
      exact hdiff
    · simp only [signVal_true, neg_neg, neg_one_mul]
      linarith
  have hsig : c * Real.exp ((N : ℝ) * s) ≤ signVal (x i) * term x := by
    rw [hterm_id x]
    have hsp := (Finset.add_sum_erase Finset.univ (fun j => signVal (x j) * signVal (τ j))
      (Finset.mem_univ i)).symm
    have hle1 : signVal (x i) * signVal (τ i) ≤ 1 := by cases x i <;> cases τ i <;> simp
    gcongr
    linarith
  have hns (ν : Fin m) : |signVal (x i) * term (η ν)| ≤
      c * Real.exp 2 * Real.exp (∑ j : Fin N, signVal (η ν j) * signVal (τ j)) := by
    have habs : |term (η ν)| = |signVal (η ν i) * term (η ν)| := by
      rw [abs_mul, abs_signVal, one_mul]
    rw [abs_mul, abs_signVal, one_mul, habs, hterm_id (η ν),
      abs_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]
    have hsp := (Finset.add_sum_erase Finset.univ (fun j => signVal (η ν j) * signVal (τ j))
      (Finset.mem_univ i)).symm
    have hge : -1 ≤ signVal (η ν i) * signVal (τ i) := by cases η ν i <;> cases τ i <;> simp
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc_pos.le
  let ξ : Fin (m + 1) → Fin N → Bool := μ.insertNth x η
  have hfield : denseField Real.exp ξ τ i = term x + ∑ ν : Fin m, term (η ν) := by
    rw [denseField_def]
    change ∑ ν : Fin (m + 1), term (ξ ν) = _
    rw [Fin.sum_univ_succAbove _ μ]
    simp only [ξ, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hns_sum : |∑ ν : Fin m, signVal (x i) * term (η ν)| < c * Real.exp ((N : ℝ) * s) :=
    calc _ ≤ ∑ ν : Fin m, |signVal (x i) * term (η ν)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ν : Fin m, c * Real.exp 2 * Real.exp (∑ j : Fin N, signVal (η ν j) * signVal (τ j)) :=
          Finset.sum_le_sum fun ν _ => hns ν
      _ = c * Real.exp 2 * ∑ ν : Fin m, Real.exp (∑ j : Fin N, signVal (η ν j) * signVal (τ j)) :=
          (Finset.mul_sum _ _ _).symm
      _ < c * Real.exp 2 * Real.exp ((N : ℝ) * s - 2) := by gcongr
      _ = c * Real.exp ((N : ℝ) * s) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hfield, mul_add, Finset.mul_sum]
  linarith [(abs_lt.mp hns_sum).1]

private theorem tendsto_add_one_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) * Real.exp (-c * (N : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) * Real.exp (-c * (N : ℝ))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul c⁻¹
    simp only [pow_one, mul_zero] at h
    refine h.congr fun N => ?_
    dsimp only [Function.comp_apply]
    rw [neg_mul]
    field_simp [hc.ne']
  have h2 : Tendsto (fun N : ℕ => Real.exp (-c * (N : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  simpa [add_mul, one_mul] using h1.add h2

private theorem eventually_mul_add_one_lt_exp_mul {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, c * ((N : ℝ) + 1) < Real.exp ((N : ℝ) * r) := by
  filter_upwards [(tendsto_add_one_mul_exp_neg hr).eventually
    (gt_mem_nhds (inv_pos.mpr hc))] with N hlt
  have hmul := mul_lt_mul_of_pos_right hlt (Real.exp_pos ((N : ℝ) * r))
  rw [mul_assoc, ← Real.exp_add, show -r * (N : ℝ) + (N : ℝ) * r = 0 by ring,
    Real.exp_zero, mul_one] at hmul
  have := mul_lt_mul_of_pos_left hmul hc
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this

/-- **Uniform vanishing bound for [Demircigil2017], Theorem 1.3:** for any `ρ ∈ [0, 1/2)` and
`α < rademacherRate (1 - 2 ρ) / 2`, there exists a sequence `B : ℕ → ℝ` with `0 ≤ B N` and
`B N → 0` such that for all sufficiently large `N`, every `M ≤ exp (α N) + 1`, and every family
of corruption maps `g : Fin M → (Fin N → Bool) → (Fin N → Bool)` staying within Hamming radius
`ρ * N`, `ℙ(∃ μ i, denseUpdate Real.exp ξ (g μ (ξ μ)) i ≠ ξ μ i) ≤ B N`. -/
theorem demircigil_exp_uniform_bound {ρ α : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2)
    (hα : α < rademacherRate (1 - 2 * ρ) / 2) :
    ∃ B : ℕ → ℝ, (∀ N, 0 ≤ B N) ∧ Tendsto B atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ (M : ℕ), (M : ℝ) ≤ Real.exp (α * (N : ℝ)) + 1 →
        ∀ (g : Fin M → (Fin N → Bool) → (Fin N → Bool)),
          (∀ μ x, (hammingDist x (g μ x) : ℝ) ≤ ρ * (N : ℝ)) →
          (𝔼 ξ : Fin M → Fin N → Bool,
            if ∃ (μ : Fin M) (i : Fin N),
                denseUpdate Real.exp ξ (g μ (ξ μ)) i ≠ ξ μ i
            then (1 : ℝ) else 0) ≤ B N := by
  set s : ℝ := 1 - 2 * ρ
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hIs_pos : 0 < rademacherRate s := by
    simpa only [rademacherRate_zero] using
      rademacherRate_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨hs0.le, hs1⟩ hs0
  set α' : ℝ := max α (rademacherRate s / 4)
  have hα'0 : 0 < α' := lt_of_lt_of_le (by positivity) (le_max_right α (rademacherRate s / 4))
  have hα'lt : α' < rademacherRate s / 2 := max_lt hα (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (continuous_rademacherRate.continuousAt (x := s)) ((rademacherRate s - 2 * α') / 2)
    (by linarith)
  set ε : ℝ := min (δ / 2) (min (s / 2) ((rademacherRate s / 2 - α') / 3))
  have hε0 : 0 < ε := lt_min (half_pos hδ_pos) (lt_min (half_pos hs0) (by linarith))
  have hεs : ε < s := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hgap : 3 * ε ≤ rademacherRate s / 2 - α' := by
    have hle : ε ≤ (rademacherRate s / 2 - α') / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hI_gt : 2 * α' < rademacherRate (s - ε) := by
    have hclose := hδ (show dist (s - ε) s < δ by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε0]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).1]
  set γ : ℝ := rademacherRate (s - ε) - 2 * α'
  have hγ : 0 < γ := sub_pos.mpr hI_gt
  let B : ℕ → ℝ := fun N =>
    2 * (((N : ℝ) + 1) * Real.exp (-γ * (N : ℝ))) +
      2 * (((N : ℝ) + 1) * Real.exp (-(1 : ℝ) * (N : ℝ)))
  refine ⟨B, fun N => by dsimp [B]; positivity, by
    simpa [B] using ((tendsto_add_one_mul_exp_neg hγ).const_mul 2).add
      ((tendsto_add_one_mul_exp_neg one_pos).const_mul 2), ?_⟩
  have h_emp : ∀ᶠ N : ℕ in atTop, Real.exp (1 - (N : ℝ) * ε) ≤ 1 / 2 := by
    have ht : Tendsto (fun N : ℕ => Real.exp (1 - (N : ℝ) * ε)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hε0)).atBot_add
          (tendsto_const_nhds (x := (1 : ℝ))))).congr fun N => by
        dsimp only [Function.comp_apply]
        congr 1
        ring
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  filter_upwards [eventually_ge_atTop 1, h_emp,
    eventually_mul_add_one_lt_exp_mul (by positivity : 0 < 2 * Real.exp 2) (half_pos hε0),
    eventually_mul_add_one_lt_exp_mul (by positivity : 0 < 2 * (α' + 1)) (half_pos hε0)] with
    N hN hemp hsum0 hdbl0 M hM g hg
  have hsum : ((N : ℝ) + 2) * Real.exp 2 < Real.exp ((N : ℝ) * (ε / 2)) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    nlinarith [Real.exp_pos 2]
  have hdbl : 2 * (α' + 1) * (N : ℝ) ≤ Real.exp ((N : ℝ) * (ε / 2)) := by nlinarith
  cases M with
  | zero =>
    simp only [IsEmpty.exists_iff, ↓reduceIte, Finset.expect_const Finset.univ_nonempty]
    dsimp [B]
    positivity
  | succ m =>
    have hM' : ((m + 1 : ℕ) : ℝ) ≤ Real.exp (α' * (N : ℝ)) + 1 :=
      hM.trans (add_le_add (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_left α (rademacherRate s / 4)) (Nat.cast_nonneg N)))
        le_rfl)
    have hm : (m : ℝ) ≤ Real.exp (α' * (N : ℝ)) := by
      push_cast at hM'
      linarith
    have hM2 : ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.exp (α' * (N : ℝ)) := by
      linarith [Real.one_le_exp (show 0 ≤ α' * (N : ℝ) by positivity)]
    have hsingle (μ : Fin (m + 1)) :
        (𝔼 ξ : Fin (m + 1) → Fin N → Bool,
          if ∃ i : Fin N, denseUpdate Real.exp ξ (g μ (ξ μ)) i ≠ ξ μ i then (1 : ℝ) else 0) ≤
          ((N : ℝ) + 1) * Real.exp ((N : ℝ) * (α' - rademacherRate (s - ε))) +
            ((N : ℝ) + 1) * Real.exp (-(Real.exp ((N : ℝ) * (ε / 2))) / 2) := by
      rw [Cslib.ForMathlib.Fin.expect_univ_insertNth μ]
      refine (Finset.expect_le_expect fun x _ => ?_).trans_eq
        (Finset.expect_const Finset.univ_nonempty _)
      simp only [Fin.insertNth_apply_same]
      refine (Cslib.ForMathlib.Fintype.expect_boole_mono fun η hη => ?_).trans
        (expect_sum_exp_overlap_ge_le hN (g μ x) hs1 hε0 hεs hgap hm hemp hsum)
      by_contra hlt
      push Not at hlt
      obtain ⟨i, hi⟩ := hη
      have hov : (N : ℝ) * s ≤ ∑ j : Fin N, signVal (x j) * signVal (g μ x j) := by
        rw [sum_signVal_mul_signVal_eq_card_sub, Fintype.card_fin]
        linarith [hg μ x]
      exact hi (denseUpdate_exp_eq_of_sum_lt μ x (g μ x) η hov hlt i)
    have hunion :
        (𝔼 ξ : Fin (m + 1) → Fin N → Bool,
          if ∃ (μ : Fin (m + 1)) (i : Fin N),
              denseUpdate Real.exp ξ (g μ (ξ μ)) i ≠ ξ μ i then (1 : ℝ) else 0) ≤
        ∑ μ : Fin (m + 1), 𝔼 ξ : Fin (m + 1) → Fin N → Bool,
          if ∃ i : Fin N, denseUpdate Real.exp ξ (g μ (ξ μ)) i ≠ ξ μ i then (1 : ℝ) else 0 := by
      convert Cslib.ForMathlib.Fintype.expect_boole_exists_le (𝕜 := ℝ)
        (fun (μ : Fin (m + 1)) (ξ : Fin (m + 1) → Fin N → Bool) =>
          ∃ i : Fin N, denseUpdate Real.exp ξ (g μ (ξ μ)) i ≠ ξ μ i)
    calc _ ≤ ((m + 1 : ℕ) : ℝ) *
            (((N : ℝ) + 1) * Real.exp ((N : ℝ) * (α' - rademacherRate (s - ε))) +
              ((N : ℝ) + 1) * Real.exp (-(Real.exp ((N : ℝ) * (ε / 2))) / 2)) :=
          hunion.trans ((Finset.sum_le_sum fun μ _ => hsingle μ).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      _ ≤ (2 * Real.exp (α' * (N : ℝ))) *
            (((N : ℝ) + 1) * Real.exp ((N : ℝ) * (α' - rademacherRate (s - ε))) +
              ((N : ℝ) + 1) * Real.exp (-(Real.exp ((N : ℝ) * (ε / 2))) / 2)) := by gcongr
      _ ≤ B N := by
          rw [mul_add]
          dsimp [B]
          refine add_le_add (le_of_eq ?_) ?_
          · rw [show 2 * Real.exp (α' * (N : ℝ)) *
                (((N : ℝ) + 1) * Real.exp ((N : ℝ) * (α' - rademacherRate (s - ε)))) =
                2 * (((N : ℝ) + 1) * (Real.exp (α' * (N : ℝ)) *
                  Real.exp ((N : ℝ) * (α' - rademacherRate (s - ε))))) by ring,
              ← Real.exp_add]
            congr 3
            dsimp [γ]
            ring
          · rw [show 2 * Real.exp (α' * (N : ℝ)) *
                (((N : ℝ) + 1) * Real.exp (-(Real.exp ((N : ℝ) * (ε / 2))) / 2)) =
                2 * (((N : ℝ) + 1) *
                  Real.exp (α' * (N : ℝ) + -(Real.exp ((N : ℝ) * (ε / 2))) / 2)) by
                rw [Real.exp_add]; ring]
            gcongr
            linarith

/-- **Demircigil et al. (2017), Theorem 1.3 ([Demircigil2017]):** for `ρ ∈ [0, 1/2)`,
`α < rademacherRate (1 - 2 ρ) / 2`, `M(N) ≤ exp (α N) + 1` eventually (in particular
`M(N) = ⌊exp (α N)⌋₊ + 1`), and any probes `g N μ (ξ μ)` within Hamming radius `ρ * N` depending
only on `ξ μ`, all `M(N)` patterns are simultaneously recovered in one synchronous step
`denseUpdate Real.exp` with probability tending to `1`. -/
theorem demircigil_exp_recovery_tendsto_zero {ρ α : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1 / 2)
    (hα : α < rademacherRate (1 - 2 * ρ) / 2)
    {M : ℕ → ℕ} (hM : ∀ᶠ N : ℕ in atTop, (M N : ℝ) ≤ Real.exp (α * (N : ℝ)) + 1)
    (g : ∀ N, Fin (M N) → (Fin N → Bool) → (Fin N → Bool))
    (hg : ∀ N μ x, (hammingDist x (g N μ x) : ℝ) ≤ ρ * (N : ℝ)) :
    Tendsto (fun N : ℕ =>
      𝔼 ξ : Fin (M N) → Fin N → Bool,
        if ∃ (μ : Fin (M N)) (i : Fin N),
            denseUpdate Real.exp ξ (g N μ (ξ μ)) i ≠ ξ μ i
        then (1 : ℝ) else 0) atTop (𝓝 0) := by
  obtain ⟨B, _, hB_lim, hB_ev⟩ := demircigil_exp_uniform_bound hρ0 hρ1 hα
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num) ?_ hB_lim
  filter_upwards [hB_ev, hM] with N hBN hMN
  exact hBN (M N) hMN (g N) (hg N)

/-- **Demircigil et al. (2017), Remark 1.4 (`ρ = 0`, [Demircigil2017]):** for
`α < Real.log 2 / 2` and `M(N) ≤ exp (α N) + 1` eventually, all `M(N)` stored patterns are
simultaneously fixed points of `denseUpdate Real.exp` with probability tending to `1`. -/
theorem demircigil_exp_all_stability_tendsto_zero {α : ℝ}
    (hα : α < Real.log 2 / 2)
    {M : ℕ → ℕ} (hM : ∀ᶠ N : ℕ in atTop, (M N : ℝ) ≤ Real.exp (α * (N : ℝ)) + 1) :
    Tendsto (fun N : ℕ =>
      𝔼 ξ : Fin (M N) → Fin N → Bool,
        if ∃ (μ : Fin (M N)) (i : Fin N),
            denseUpdate Real.exp ξ (ξ μ) i ≠ ξ μ i
        then (1 : ℝ) else 0) atTop (𝓝 0) :=
  demircigil_exp_recovery_tendsto_zero le_rfl (by norm_num)
    (by simpa [rademacherRate_one] using hα) hM (fun _ _ => id) (fun _ _ x => by simp)

/-! ### Non-vacuity witness -/

/-- Witness: for `α = 1 / 4 < log 2 / 2` and `M(N) = ⌊exp (N / 4)⌋₊ + 1`, all stored patterns are
simultaneously fixed points of `denseUpdate Real.exp` with probability tending to `1`. -/
example :
    Tendsto (fun N : ℕ =>
      𝔼 ξ : Fin (⌊Real.exp ((1 / 4 : ℝ) * (N : ℝ))⌋₊ + 1) → Fin N → Bool,
        if ∃ (μ : Fin (⌊Real.exp ((1 / 4 : ℝ) * (N : ℝ))⌋₊ + 1)) (i : Fin N),
            denseUpdate Real.exp ξ (ξ μ) i ≠ ξ μ i
        then (1 : ℝ) else 0) atTop (𝓝 0) := by
  refine demircigil_exp_all_stability_tendsto_zero (α := 1 / 4)
    (by linarith [Real.log_two_gt_d9]) ?_
  filter_upwards with N
  push_cast
  linarith [Nat.floor_le (Real.exp_pos ((1 / 4 : ℝ) * (N : ℝ))).le]

end Cslib.MachineLearning.Hopfield.DenseAM
