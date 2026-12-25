/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.ApproxMul
public import CslibFrontier.Init

import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Complex
import CslibFrontier.Algorithms.Lean.Query.FreeM.MOfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point FFT Rounding-Error Bounds for TFHE

Proves normwise `ℓ₂` rounding-error bounds directly on `Cslib.Query.fft`, `Cslib.Query.ifft`, and
`Cslib.Query.cyclicMul` from `CslibFrontier.Algorithms.Lean.Query.Arith.FFT` (background:
[CooleyTukey1965], [CLRS2009]), folds zero-padded length-`2 ^ (m + 1)` cyclic convolution into
negacyclic multiplication over `Negacyclic ℤ (2 ^ m)`, and discharges the
`IsApproxNegacyclicMul` premise of `TFHE.approxPBS_correct` and `TFHE.approxPBS_decode_correct`
from `CslibFrontier.Crypto.Computational.RLWE.TFHE.ApproxMul` (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]):

1. **Real floating-point model and complex oracle** (`FloatRealModel`,
   `FloatRealModel.complexOracle`, `IsBoundedComplexOracle`,
   `FloatRealModel.isBoundedComplexOracle_complexOracle`): models elementary real operations with
   relative error `|fop x y - (x ∘ y)| ≤ u * |x ∘ y|` (deriving `0 ≤ u` without an extra field) and
   lifts them via standard 4-multiplication, 2-addition complex arithmetic to an `ArithQuery ℂ`
   oracle satisfying normwise error bounds `δ_a = u` and `δ_m = √2 * u * (2 + u)`.
2. **Parseval and `k`-stage `ℓ₂` rounding bounds** (`sum_norm_sq_eval_fft_honest`,
   `l2_eval_fft_sub_le`, `l2_eval_ifft_sub_le`, `l2_eval_cyclicMul_sub_le`): proves exact `ℓ₂`
   energy scaling `∑ ‖fft k w₀ a‖² = 2 ^ k * ∑ ‖a‖²` via the parallelogram law, exact telescoping
   stage growth `ρ = (1 + δ_a) * (1 + δ_w) * (1 + δ_m)` across `k` radix-2 Cooley–Tukey stages
   with arbitrary twiddle-table error `δ_w` and arbitrary input perturbation `a - a₀` (no per-half
   relative-error restriction), propagation through `ifft` with inverse-length error `δ_n`, and
   end-to-end `cyclicMul` error against `Cslib.cyclicConv`.
3. **Negacyclic FFT multiplier and TFHE PBS bridge** (`fftNegacyclicErrorBound`,
   `floatNegacyclicMul`, `isApproxNegacyclicMul_floatNegacyclicMul`,
   `floatNegacyclicMul_approxPBS_correct`, `floatNegacyclicMul_approxPBS_decode_correct`): zero-pads
   degree-`2 ^ m` integer polynomials to length `2 ^ (m + 1)`, evaluates `Cslib.Query.cyclicMul`
   under `M.complexOracle`, folds `i ↦ round (M.fsub (c i).re (c (i + 2 ^ m)).re)`, proves
   `IsApproxNegacyclicMul (2 ^ m) B_x B_y B_err` for all `m : ℕ` (including `m = 0` and exact
   `u = 0`), and composes directly with `approxPBS_correct` and `approxPBS_decode_correct`.

## Scope

* `FloatRealModel u` captures the standard relative-error abstraction of round-to-nearest
  floating-point addition, subtraction, and multiplication without modeling IEEE-754 bit layouts,
  subnormal underflow, or overflow to `±∞`; any implementation satisfying the three inequalities
  (including exact arithmetic at `u = 0`) instantiates the model.
* Because `floatNegacyclicMul` folds the length-`2 ^ (m + 1)` real-valued cyclic convolution
  `cyclicMul (m + 1)`, worst-case bounds reflect the `ℓ₂` error of `3 * (m + 1)` radix-2 stages
  plus pointwise multiplication, scaling, and the final `fsub`; no FFT-specific cancellation or
  average-case probabilistic rounding model is assumed.
* Concrete witnesses verify:
  - IEEE-754 binary64 (`u = δ_w = 2 ^ (-53)`, `δ_n = 0`) exact recovery (`B_err = 0`) at
    `d = 1024, B_x = 63, B_y = 2 ^ 20`, and explicit nonzero error `B_err = 184` at full-range
    `d = 1024, B_x = 63, B_y = 2 ^ 31`;
  - IEEE-754 binary32 (`u = δ_w = 2 ^ (-24)`, `δ_n = 0`) nonzero error `B_err = 2` at
    `d = 16, B_x = 3, B_y = 512` (closed non-vacuity via `Cslib.Query.complexRootPowTwo`);
  - end-to-end `floatNegacyclicMul_approxPBS_decode_correct` at `d = 4, n = 1, p = 3, q = 16384`
    for any `(M64, M32, w64, w32, ω₀)` meeting the binary64 (`B_err = 0`) and binary32
    (`B_err = 7`) error hypotheses.
* Contrast with `CslibFrontier/Crypto/Computational/RLWE/TFHE/ApproxMul.lean`, which assumes an
  externally supplied `η` or spectral perturbation `γ` without analyzing `Cslib.Query.fft`, and
  with `CslibFrontier/Algorithms/Lean/Query/Arith/FFT/Correctness.lean`, which analyzes only the
  exact `ArithQuery.honest` oracle.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.FloatRealModel`: relative-error model for real floating-point addition,
  subtraction, and multiplication with unit roundoff `u`.
* `Cslib.Crypto.RLWE.TFHE.FloatRealModel.complexOracle`: complex `ArithQuery ℂ` oracle induced by
  a `FloatRealModel` via 4-multiplication, 2-addition complex arithmetic.
* `Cslib.Crypto.RLWE.TFHE.IsBoundedComplexOracle`: normwise `(δ_a, δ_m)`-accuracy predicate on an
  `ArithQuery ℂ` oracle.
* `Cslib.Crypto.RLWE.TFHE.fftNegacyclicErrorBound`: worst-case additive real error bound before
  final integer rounding for `floatNegacyclicMul`.
* `Cslib.Crypto.RLWE.TFHE.floatNegacyclicMul`: rounded negacyclic polynomial multiplier built from
  `Cslib.Query.cyclicMul (m + 1)` evaluated under `FloatRealModel.complexOracle`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.FloatRealModel.isBoundedComplexOracle_complexOracle`: normwise bounds
  `(u, √2 * u * (2 + u))` for `FloatRealModel.complexOracle`.
* `Cslib.Crypto.RLWE.TFHE.sum_norm_sq_eval_fft_honest`: exact `ℓ₂` Parseval identity for
  `Cslib.Query.fft` under `ArithQuery.honest`.
* `Cslib.Crypto.RLWE.TFHE.l2_eval_fft_sub_le`: `k`-stage `ℓ₂` rounding-error bound for
  `Cslib.Query.fft` with twiddle error `δ_w` and arbitrary input perturbation `a - a₀`.
* `Cslib.Crypto.RLWE.TFHE.l2_eval_ifft_sub_le`: `ℓ₂` rounding-error bound for `Cslib.Query.ifft`
  with inverse-length error `δ_n`.
* `Cslib.Crypto.RLWE.TFHE.l2_eval_cyclicMul_sub_le`: `ℓ₂` rounding-error bound for
  `Cslib.Query.cyclicMul (m + 1)` relative to `Cslib.cyclicConv`.
* `Cslib.Crypto.RLWE.TFHE.isApproxNegacyclicMul_floatNegacyclicMul`: discharges
  `IsApproxNegacyclicMul (2 ^ m) B_x B_y B_err` for `floatNegacyclicMul`.
* `Cslib.Crypto.RLWE.TFHE.floatNegacyclicMul_approxPBS_correct`: end-to-end `approxPBS` phase and
  noise bound driven by `floatNegacyclicMul`.
* `Cslib.Crypto.RLWE.TFHE.floatNegacyclicMul_approxPBS_decode_correct`: end-to-end `approxPBS`
  `ZMod.modulusSwitch p` decoding correctness driven by `floatNegacyclicMul`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology -- ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3--33, Springer,
  2016.
* [J. W. Cooley and J. W. Tukey, *An Algorithm for the Machine Calculation of Complex Fourier
  Series*][CooleyTukey1965], Mathematics of Computation 19(90), pp. 297--301, 1965.
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*, 3rd
  ed.][CLRS2009], MIT Press, 2009.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology -- CRYPTO 2013, Lecture Notes in Computer Science, vol. 8042, pp. 75--92, Springer,
  2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Query Cslib.Query.ArithQuery Cslib.Crypto.RLWE
open scoped BigOperators

/-! ### 1. Real Floating-Point Model and Complex Arithmetic Oracle -/

/-- Standard relative-error model of real floating-point addition, subtraction, and multiplication
with unit roundoff `u`: each operation satisfies `|fop x y - (x ∘ y)| ≤ u * |x ∘ y|`. Nonnegativity
`0 ≤ u` follows from `hadd 1 0`. -/
structure FloatRealModel (u : ℝ) where
  /-- Rounded real addition. -/
  fadd : ℝ → ℝ → ℝ
  /-- Rounded real subtraction. -/
  fsub : ℝ → ℝ → ℝ
  /-- Rounded real multiplication. -/
  fmul : ℝ → ℝ → ℝ
  /-- Relative error bound for `fadd`. -/
  hadd : ∀ x y : ℝ, |fadd x y - (x + y)| ≤ u * |x + y|
  /-- Relative error bound for `fsub`. -/
  hsub : ∀ x y : ℝ, |fsub x y - (x - y)| ≤ u * |x - y|
  /-- Relative error bound for `fmul`. -/
  hmul : ∀ x y : ℝ, |fmul x y - (x * y)| ≤ u * |x * y|

/-- Complex `ArithQuery ℂ` oracle built from a `FloatRealModel` via standard 4-multiplication,
2-addition complex arithmetic. -/
@[expose] def FloatRealModel.complexOracle {u : ℝ} (M : FloatRealModel u) {ι : Type} :
    ArithQuery ℂ ι → ι
  | .add x y => ⟨M.fadd x.re y.re, M.fadd x.im y.im⟩
  | .sub x y => ⟨M.fsub x.re y.re, M.fsub x.im y.im⟩
  | .mul x y =>
    ⟨M.fsub (M.fmul x.re y.re) (M.fmul x.im y.im),
     M.fadd (M.fmul x.re y.im) (M.fmul x.im y.re)⟩

/-- Normwise accuracy contract on an `ArithQuery ℂ` oracle with additive relative error `δ_a` and
multiplicative relative error `δ_m`. -/
@[expose] def IsBoundedComplexOracle (δ_a δ_m : ℝ)
    (oracle : {ι : Type} → ArithQuery ℂ ι → ι) : Prop :=
  (∀ x y : ℂ, ‖oracle (.add x y) - (x + y)‖ ≤ δ_a * ‖x + y‖) ∧
  (∀ x y : ℂ, ‖oracle (.sub x y) - (x - y)‖ ≤ δ_a * ‖x - y‖) ∧
  (∀ x y : ℂ, ‖oracle (.mul x y) - x * y‖ ≤ δ_m * ‖x‖ * ‖y‖)

private theorem FloatRealModel.unit_nonneg {u : ℝ} (M : FloatRealModel u) : 0 ≤ u := by
  have h := M.hadd 1 0
  rw [add_zero, abs_one, mul_one] at h
  exact (abs_nonneg _).trans h

private theorem IsBoundedComplexOracle.delta_a_nonneg {δ_a δ_m : ℝ}
    {oracle : {ι : Type} → ArithQuery ℂ ι → ι} (h : IsBoundedComplexOracle δ_a δ_m oracle) :
    0 ≤ δ_a := by
  have h1 := h.1 1 0
  rw [add_zero, norm_one, mul_one] at h1
  exact (norm_nonneg _).trans h1

private theorem IsBoundedComplexOracle.delta_m_nonneg {δ_a δ_m : ℝ}
    {oracle : {ι : Type} → ArithQuery ℂ ι → ι} (h : IsBoundedComplexOracle δ_a δ_m oracle) :
    0 ≤ δ_m := by
  have h1 := h.2.2 1 1
  rw [norm_one, mul_one, mul_one] at h1
  exact (norm_nonneg _).trans (by simpa only [mul_one] using h1)

private theorem norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private theorem cauchy_schwarz_two (a b c d : ℝ) :
    |a| * |c| + |b| * |d| ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity), Real.le_sqrt (by positivity) (by positivity)]
  have : 0 ≤ (|a| * |d| - |b| * |c|) ^ 2 := sq_nonneg _
  nlinarith [sq_abs a, sq_abs b, sq_abs c, sq_abs d]

private theorem abs_float_pair_err {u : ℝ} (hu : 0 ≤ u) {p₁ p₂ a b : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ∀ x y, |f x y - (x - y)| ≤ u * |x - y|)
    (hp₁ : |p₁ - a| ≤ u * |a|) (hp₂ : |p₂ - b| ≤ u * |b|) :
    |f p₁ p₂ - (a - b)| ≤ u * (2 + u) * (|a| + |b|) := by
  have h1 := hf p₁ p₂
  have hdiff : |(p₁ - p₂) - (a - b)| ≤ u * (|a| + |b|) := by
    rw [show (p₁ - p₂) - (a - b) = (p₁ - a) - (p₂ - b) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hsum : |p₁ - p₂| ≤ (1 + u) * (|a| + |b|) := by
    have htri := abs_add_le ((p₁ - p₂) - (a - b)) (a - b)
    rw [sub_add_cancel] at htri
    linarith [abs_sub a b]
  have htri := abs_add_le (f p₁ p₂ - (p₁ - p₂)) ((p₁ - p₂) - (a - b))
  rw [sub_add_sub_cancel] at htri
  nlinarith

/-- Normwise accuracy of `FloatRealModel.complexOracle`: additive operations achieve relative
error `u`, and 4-multiplication, 2-addition complex multiplication achieves relative error
`√2 * u * (2 + u)`. -/
theorem FloatRealModel.isBoundedComplexOracle_complexOracle {u : ℝ} (M : FloatRealModel u) :
    IsBoundedComplexOracle u (Real.sqrt 2 * u * (2 + u)) M.complexOracle := by
  have hu := M.unit_nonneg
  have hadd_norm (f : ℝ → ℝ → ℝ) (hf : ∀ a b, |f a b - (a + b)| ≤ u * |a + b|)
      (z : ℂ → ℂ → ℂ) (hre : ∀ x y, (z x y).re = f x.re y.re)
      (him : ∀ x y, (z x y).im = f x.im y.im) (x y : ℂ) :
      ‖z x y - (x + y)‖ ≤ u * ‖x + y‖ := by
    have h1 : (f x.re y.re - (x.re + y.re)) ^ 2 ≤ u ^ 2 * (x.re + y.re) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hf x.re y.re) 2
      rwa [sq_abs, mul_pow, sq_abs] at h
    have h2 : (f x.im y.im - (x.im + y.im)) ^ 2 ≤ u ^ 2 * (x.im + y.im) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hf x.im y.im) 2
      rwa [sq_abs, mul_pow, sq_abs] at h
    refine le_of_sq_le_sq ?_ (mul_nonneg hu (norm_nonneg _))
    rw [norm_sq_eq_re_sq_add_im_sq, mul_pow, norm_sq_eq_re_sq_add_im_sq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, hre, him]
    linarith
  refine ⟨hadd_norm M.fadd M.hadd (fun x y => M.complexOracle (.add x y))
      (fun _ _ => rfl) (fun _ _ => rfl), ?_, ?_⟩
  · intro x y
    simpa only [sub_eq_add_neg, neg_neg] using
      hadd_norm (fun a b => M.fsub a (-b))
        (fun a b => by simpa only [sub_neg_eq_add] using M.hsub a (-b))
        (fun x y => M.complexOracle (.sub x (-y)))
        (fun _ _ => by simp [FloatRealModel.complexOracle])
        (fun _ _ => by simp [FloatRealModel.complexOracle]) x (-y)
  · intro x y
    have hre : |(M.complexOracle (.mul x y) - x * y).re| ≤ u * (2 + u) * (‖x‖ * ‖y‖) := by
      have hp := abs_float_pair_err hu M.hsub (M.hmul x.re y.re) (M.hmul x.im y.im)
      simp only [Complex.sub_re, FloatRealModel.complexOracle, Complex.mul_re]
      refine hp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [abs_mul, abs_mul, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (norm_nonneg y),
        norm_sq_eq_re_sq_add_im_sq x, norm_sq_eq_re_sq_add_im_sq y]
      exact cauchy_schwarz_two x.re x.im y.re y.im
    have him : |(M.complexOracle (.mul x y) - x * y).im| ≤ u * (2 + u) * (‖x‖ * ‖y‖) := by
      have hf' : ∀ a b, |M.fadd a (-b) - (a - b)| ≤ u * |a - b| := fun a b => by
        simpa only [sub_eq_add_neg] using M.hadd a (-b)
      have hp2 : |-M.fmul x.im y.re - -(x.im * y.re)| ≤ u * |-(x.im * y.re)| := by
        simpa only [neg_sub_neg, abs_neg, abs_sub_comm] using M.hmul x.im y.re
      have hp := abs_float_pair_err hu hf' (M.hmul x.re y.im) hp2
      simp only [Complex.sub_im, FloatRealModel.complexOracle, Complex.mul_im, neg_neg,
        sub_neg_eq_add, abs_neg] at hp ⊢
      refine hp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [abs_mul, abs_mul, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (norm_nonneg y),
        norm_sq_eq_re_sq_add_im_sq x, norm_sq_eq_re_sq_add_im_sq y]
      simpa only [add_comm (y.im ^ 2)] using cauchy_schwarz_two x.re x.im y.im y.re
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_eq_re_sq_add_im_sq]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hre 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) him 2
    rw [sq_abs] at h1 h2
    calc _ ≤ 2 * (u * (2 + u) * (‖x‖ * ‖y‖)) ^ 2 := by linarith
      _ = (Real.sqrt 2 * u * (2 + u) * ‖x‖ * ‖y‖) ^ 2 := by
          ring_nf
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          ring

/-! ### 2. Parseval Identity and `k`-Stage `ℓ₂` Rounding Bounds on `Cslib.Query.fft` -/

private theorem parallelogram_norm_sq (u v : ℂ) :
    ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  rw [norm_sq_eq_re_sq_add_im_sq, norm_sq_eq_re_sq_add_im_sq,
    norm_sq_eq_re_sq_add_im_sq, norm_sq_eq_re_sq_add_im_sq]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

private theorem one_le_fft_rho {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    1 ≤ (1 + a) * (1 + b) * (1 + c) := by
  have h1 : 1 ≤ (1 + a) * (1 + b) := by nlinarith
  nlinarith

private theorem delta_n_nonneg_of_bound {nInv nInv₀ : ℂ} {δ_n : ℝ} (hn₀ : nInv₀ ≠ 0)
    (hn : ‖nInv - nInv₀‖ ≤ δ_n * ‖nInv₀‖) : 0 ≤ δ_n := by
  have hpos : 0 < ‖nInv₀‖ := norm_pos_iff.mpr hn₀
  nlinarith [norm_nonneg (nInv - nInv₀)]

private theorem lt_two_pow_succ {k n : ℕ} (h : n < 2 ^ k) : n < 2 ^ (k + 1) := by
  rw [Nat.pow_succ']
  omega

private theorem add_two_pow_lt {k n : ℕ} (h : n < 2 ^ k) : n + 2 ^ k < 2 ^ (k + 1) := by
  rw [Nat.pow_succ']
  omega

private theorem sub_two_pow_lt {k n : ℕ} (hn : n < 2 ^ (k + 1)) (h : ¬ n < 2 ^ k) :
    n - 2 ^ k < 2 ^ k := by
  rw [Nat.pow_succ'] at hn
  omega

private theorem two_mul_lt_two_pow_succ {k n : ℕ} (h : n < 2 ^ k) : 2 * n < 2 ^ (k + 1) := by
  rw [Nat.pow_succ']
  omega

private theorem two_mul_add_one_lt_two_pow_succ {k n : ℕ} (h : n < 2 ^ k) :
    2 * n + 1 < 2 ^ (k + 1) := by
  rw [Nat.pow_succ']
  omega

private theorem sum_fin_two_pow_succ {β : Type*} [AddCommMonoid β] (k : ℕ)
    (f : Fin (2 ^ (k + 1)) → β) :
    ∑ i : Fin (2 ^ (k + 1)), f i =
      ∑ j : Fin (2 ^ k),
        (f ⟨j, lt_two_pow_succ j.isLt⟩ + f ⟨j + 2 ^ k, add_two_pow_lt j.isLt⟩) := by
  have heq : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ', two_mul]
  let e : Fin (2 ^ k + 2 ^ k) ≃ Fin (2 ^ (k + 1)) := finCongr heq.symm
  rw [← e.sum_comp, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : e (Fin.castAdd (2 ^ k) j) = ⟨j, lt_two_pow_succ j.isLt⟩ := Fin.ext (by simp [e])
  have h2 : e (Fin.natAdd (2 ^ k) j) = ⟨j + 2 ^ k, add_two_pow_lt j.isLt⟩ :=
    Fin.ext (by simp [e])
  rw [h1, h2]

private theorem sum_fin_even_odd {β : Type*} [AddCommMonoid β] (k : ℕ)
    (f : Fin (2 ^ (k + 1)) → β) :
    ∑ i : Fin (2 ^ (k + 1)), f i =
      ∑ j : Fin (2 ^ k), f ⟨2 * j, two_mul_lt_two_pow_succ j.isLt⟩ +
      ∑ j : Fin (2 ^ k), f ⟨2 * j + 1, two_mul_add_one_lt_two_pow_succ j.isLt⟩ := by
  let e : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by
        have hp1 := p.1.isLt
        have hp2 := p.2.isLt
        rw [Nat.pow_succ']
        omega⟩
      invFun := fun i => (⟨i.val / 2, by
        have hi : i.val < 2 * 2 ^ k := (Nat.pow_succ' (n := k) (m := 2)) ▸ i.isLt
        omega⟩,
        ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨a, b⟩ => by
        ext
        · dsimp only
          omega
        · dsimp only
          omega
      right_inv := fun i => by
        ext
        dsimp only
        omega }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib, e, Equiv.coe_fn_mk, Fin.val_zero,
    Fin.val_one, add_zero]

private theorem l2_add_real_le {n : ℕ} {f g h : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i) (hpt : ∀ i, f i ≤ g i + h i) :
    Real.sqrt (∑ i, f i ^ 2) ≤ Real.sqrt (∑ i, g i ^ 2) + Real.sqrt (∑ i, h i ^ 2) := by
  have hcs : ∑ i, g i * h i ≤ Real.sqrt (∑ i, g i ^ 2) * Real.sqrt (∑ i, h i ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.le_sqrt (Finset.sum_nonneg fun _ _ => mul_nonneg (hg _) (hh _))
        (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g h
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : ∑ i, f i ^ 2 ≤ ∑ i, (g i ^ 2 + 2 * (g i * h i) + h i ^ 2) :=
    Finset.sum_le_sum fun i _ => by nlinarith [hpt i, hf i, hg i, hh i]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have hsq1 := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (g i))
  have hsq2 := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (h i))
  nlinarith

private theorem l2_mul_bound_real {n : ℕ} {r u v : Fin n → ℝ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hr : ∀ i, 0 ≤ r i)
    (hpt : ∀ i, r i ≤ α * u i + β * v i) :
    Real.sqrt (∑ i, r i ^ 2) ≤ α * Real.sqrt (∑ i, u i ^ 2) + β * Real.sqrt (∑ i, v i ^ 2) := by
  have h := l2_add_real_le hr (fun i => mul_nonneg hα (hu i)) (fun i => mul_nonneg hβ (hv i)) hpt
  have hsc (c : ℝ) (hc : 0 ≤ c) (f : Fin n → ℝ) :
      Real.sqrt (∑ i, (c * f i) ^ 2) = c * Real.sqrt (∑ i, f i ^ 2) := by
    simp_rw [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  rwa [hsc α hα u, hsc β hβ v] at h

private theorem l2_norm_add_le {n : ℕ} (a b : Fin n → ℂ) :
    Real.sqrt (∑ i, ‖a i + b i‖ ^ 2) ≤
      Real.sqrt (∑ i, ‖a i‖ ^ 2) + Real.sqrt (∑ i, ‖b i‖ ^ 2) :=
  l2_add_real_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun i => norm_add_le (a i) (b i))

private theorem norm_le_l2 {n : ℕ} (a : Fin n → ℂ) (i : Fin n) :
    ‖a i‖ ≤ Real.sqrt (∑ j, ‖a j‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (a i))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg ‖a j‖) (Finset.mem_univ i))

private theorem l2_comb_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {c₁ c₂ a b c d : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h1 : x ≤ c₁ * a + c₂ * b) (h2 : y ≤ c₁ * c + c₂ * d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤
      c₁ * Real.sqrt (a ^ 2 + c ^ 2) + c₂ * Real.sqrt (b ^ 2 + d ^ 2) := by
  have h := l2_mul_bound_real hc₁ hc₂ (r := ![x, y]) (u := ![a, c]) (v := ![b, d])
    (fun i => by fin_cases i <;> simpa) (fun i => by fin_cases i <;> simpa)
    (fun i => by fin_cases i <;> simpa) (fun i => by fin_cases i <;> simpa)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- Exact `ℓ₂` Parseval identity for `Cslib.Query.fft` under `ArithQuery.honest`: whenever every
used twiddle factor satisfies `‖w₀ j‖ = 1`, the transform scales squared `ℓ₂` norm by `2 ^ k`. -/
theorem sum_norm_sq_eval_fft_honest (k : ℕ) (w₀ : ℕ → ℂ) (a : Fin (2 ^ k) → ℂ)
    (hw₀ : ∀ j : ℕ, 2 * j + 1 < 2 ^ k → ‖w₀ j‖ = 1) :
    ∑ i : Fin (2 ^ k), ‖(fft k w₀ a).eval honest i‖ ^ 2 =
      (2 ^ k : ℝ) * ∑ i : Fin (2 ^ k), ‖a i‖ ^ 2 := by
  induction k generalizing w₀ with
  | zero => simp [fft]
  | succ k ih =>
    have hw_sub : ∀ j : ℕ, 2 * j + 1 < 2 ^ k → ‖w₀ (2 * j)‖ = 1 := fun j hj =>
      hw₀ (2 * j) (by
        rw [Nat.pow_succ']
        omega)
    rw [sum_fin_two_pow_succ k (fun i => ‖(fft (k + 1) w₀ a).eval honest i‖ ^ 2)]
    simp only [fft, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_mOfFn, List.Vector.get_ofFn,
      FFT.eval_butterfly]
    calc ∑ j : Fin (2 ^ k), _
        = ∑ j : Fin (2 ^ k),
            2 * (‖(fft k (fun j => w₀ (2 * j))
                  (fun i => a ⟨2 * i, two_mul_lt_two_pow_succ i.isLt⟩)).eval honest j‖ ^ 2 +
                 ‖(fft k (fun j => w₀ (2 * j))
                  (fun i => a ⟨2 * i + 1, two_mul_add_one_lt_two_pow_succ i.isLt⟩)).eval
                    honest j‖ ^ 2) :=
          Finset.sum_congr rfl fun j _ => by
            rw [dite_eq_left j.isLt, dite_eq_right (Nat.not_lt.mpr (Nat.le_add_left _ _))]
            simp only [Nat.add_sub_cancel, Fin.eta]
            rw [parallelogram_norm_sq, norm_mul,
              hw₀ j (two_mul_add_one_lt_two_pow_succ j.isLt), one_mul]
      _ = 2 * (∑ j, ‖(fft k (fun j => w₀ (2 * j))
                (fun i => a ⟨2 * i, two_mul_lt_two_pow_succ i.isLt⟩)).eval honest j‖ ^ 2 +
               ∑ j, ‖(fft k (fun j => w₀ (2 * j))
                (fun i => a ⟨2 * i + 1, two_mul_add_one_lt_two_pow_succ i.isLt⟩)).eval
                  honest j‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = (2 ^ (k + 1) : ℝ) * ∑ i : Fin (2 ^ (k + 1)), ‖a i‖ ^ 2 := by
          rw [ih _ _ hw_sub, ih _ _ hw_sub, sum_fin_even_odd k (fun i => ‖a i‖ ^ 2)]
          ring

private theorem norm_oracle_mul_scaled_sub_le {δ_a δ_m δ_s : ℝ}
    {oracle : {ι : Type} → ArithQuery ℂ ι → ι}
    (ho : IsBoundedComplexOracle δ_a δ_m oracle)
    {s s₀ x x₀ : ℂ} (hs : ‖s - s₀‖ ≤ δ_s * ‖s₀‖) :
    ‖oracle (.mul s x) - s₀ * x₀‖ ≤
      ((δ_s + δ_m * (1 + δ_s)) * ‖x‖ + ‖x - x₀‖) * ‖s₀‖ := by
  have hsn : ‖s‖ ≤ (1 + δ_s) * ‖s₀‖ := by
    have htri := norm_add_le (s - s₀) s₀
    rw [sub_add_cancel] at htri
    linarith
  have h1 := ho.2.2 s x
  have h2 : ‖s * x - s₀ * x₀‖ ≤ (δ_s * ‖x‖ + ‖x - x₀‖) * ‖s₀‖ := by
    rw [show s * x - s₀ * x₀ = (s - s₀) * x + s₀ * (x - x₀) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [norm_nonneg x, norm_nonneg s₀]
  have htri := norm_add_le (oracle (.mul s x) - s * x) (s * x - s₀ * x₀)
  rw [sub_add_sub_cancel] at htri
  have h1' : ‖oracle (.mul s x) - s * x‖ ≤ δ_m * ((1 + δ_s) * ‖s₀‖) * ‖x‖ :=
    h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsn ho.delta_m_nonneg) (norm_nonneg x))
  linarith

private theorem norm_oracle_addsub_sub_le {δ_a δ_m : ℝ} (neg : Bool)
    {oracle : {ι : Type} → ArithQuery ℂ ι → ι}
    (ho : IsBoundedComplexOracle δ_a δ_m oracle) (u u₀ v v₀ : ℂ) :
    ‖oracle (if neg then .sub u v else .add u v) - (if neg then u₀ - v₀ else u₀ + v₀)‖ ≤
      (1 + δ_a) * ‖if neg then (u - u₀) - (v - v₀) else (u - u₀) + (v - v₀)‖ +
        δ_a * ‖if neg then u₀ - v₀ else u₀ + v₀‖ := by
  cases neg
  · have h1 := ho.1 u v
    have hnorm := norm_add_le ((u - u₀) + (v - v₀)) (u₀ + v₀)
    rw [show (u - u₀) + (v - v₀) + (u₀ + v₀) = u + v by ring] at hnorm
    have htri := norm_add_le (oracle (.add u v) - (u + v)) ((u + v) - (u₀ + v₀))
    rw [sub_add_sub_cancel, show (u + v) - (u₀ + v₀) = (u - u₀) + (v - v₀) by ring] at htri
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    nlinarith [ho.delta_a_nonneg]
  · have h1 := ho.2.1 u v
    have hnorm := norm_add_le ((u - u₀) - (v - v₀)) (u₀ - v₀)
    rw [show (u - u₀) - (v - v₀) + (u₀ - v₀) = u - v by ring] at hnorm
    have htri := norm_add_le (oracle (.sub u v) - (u - v)) ((u - v) - (u₀ - v₀))
    rw [sub_add_sub_cancel, show (u - v) - (u₀ - v₀) = (u - u₀) - (v - v₀) by ring] at htri
    simp only [↓reduceIte] at h1 ⊢
    nlinarith [ho.delta_a_nonneg]

private theorem l2_scaled_mul_err_le {n : ℕ} {δ_a δ_m δ_s α β : ℝ}
    (hδ_s : 0 ≤ δ_s)
    {oracle : {ι : Type} → ArithQuery ℂ ι → ι} (ho : IsBoundedComplexOracle δ_a δ_m oracle)
    (s s₀ : Fin n → ℂ) {c : ℝ} (hc : 0 ≤ c) (x x₀ : Fin n → ℂ)
    (hs : ∀ j, ‖s j - s₀ j‖ ≤ δ_s * ‖s₀ j‖) (hs₀ : ∀ j, ‖s₀ j‖ ≤ c)
    (hx : Real.sqrt (∑ j, ‖x j - x₀ j‖ ^ 2) ≤ α + β * Real.sqrt (∑ j, ‖x₀ j‖ ^ 2)) :
    Real.sqrt (∑ j, ‖oracle (.mul (s j) (x j)) - s₀ j * x₀ j‖ ^ 2) ≤
      c * (((1 + δ_s) * (1 + δ_m) * α) +
           ((1 + δ_s) * (1 + δ_m) * (1 + β) - 1) * Real.sqrt (∑ j, ‖x₀ j‖ ^ 2)) := by
  have hdm := ho.delta_m_nonneg
  set μ : ℝ := δ_s + δ_m * (1 + δ_s)
  have hμ : 0 ≤ μ := by positivity
  have hx_norm : Real.sqrt (∑ j, ‖x j‖ ^ 2) ≤ α + (1 + β) * Real.sqrt (∑ j, ‖x₀ j‖ ^ 2) := by
    have h := l2_norm_add_le (fun j => x j - x₀ j) x₀
    simp only [sub_add_cancel] at h
    linarith
  have hpt (j : Fin n) :
      ‖oracle (.mul (s j) (x j)) - s₀ j * x₀ j‖ ≤
        (c * μ) * ‖x j‖ + c * ‖x j - x₀ j‖ := by
    have h := norm_oracle_mul_scaled_sub_le ho (hs j) (x := x j) (x₀ := x₀ j)
    refine h.trans ?_
    have hmul : ((μ * ‖x j‖ + ‖x j - x₀ j‖) * ‖s₀ j‖) ≤ (μ * ‖x j‖ + ‖x j - x₀ j‖) * c :=
      mul_le_mul_of_nonneg_left (hs₀ j) (by positivity)
    linarith
  have hmain := l2_mul_bound_real (by positivity : 0 ≤ c * μ) hc
    (fun j => norm_nonneg (x j)) (fun j => norm_nonneg (x j - x₀ j))
    (fun j => norm_nonneg _) hpt
  have hstep : (c * μ) * Real.sqrt (∑ j, ‖x j‖ ^ 2) + c * Real.sqrt (∑ j, ‖x j - x₀ j‖ ^ 2) ≤
      c * (μ * (α + (1 + β) * Real.sqrt (∑ j, ‖x₀ j‖ ^ 2)) +
           (α + β * Real.sqrt (∑ j, ‖x₀ j‖ ^ 2))) := by
    nlinarith [mul_le_mul_of_nonneg_left hx_norm (by positivity : 0 ≤ c * μ),
      mul_le_mul_of_nonneg_left hx hc]
  exact hmain.trans (hstep.trans_eq (by
    simp only [μ]
    ring))

private theorem sum_butterfly_norm_sq {k : ℕ} (p q : Fin (2 ^ k) → ℂ) :
    ∑ i : Fin (2 ^ (k + 1)),
        (if h : i.val < 2 ^ k then ‖p ⟨i, h⟩ + q ⟨i, h⟩‖
         else ‖p ⟨i - 2 ^ k, sub_two_pow_lt i.isLt h⟩ -
           q ⟨i - 2 ^ k, sub_two_pow_lt i.isLt h⟩‖) ^ 2 =
      2 * (∑ j, ‖p j‖ ^ 2 + ∑ j, ‖q j‖ ^ 2) := by
  rw [sum_fin_two_pow_succ]
  calc ∑ j : Fin (2 ^ k), _
      = ∑ j : Fin (2 ^ k), 2 * (‖p j‖ ^ 2 + ‖q j‖ ^ 2) :=
        Finset.sum_congr rfl fun j _ => by
          rw [dite_eq_left j.isLt, dite_eq_right (Nat.not_lt.mpr (Nat.le_add_left _ _))]
          simp only [Nat.add_sub_cancel, Fin.eta, parallelogram_norm_sq]
    _ = 2 * (∑ j, ‖p j‖ ^ 2 + ∑ j, ‖q j‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]

private theorem fft_l2_step {k : ℕ} {δ_a δ_m δ_w α β : ℝ}
    (hδ_w : 0 ≤ δ_w) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {oracle : {ι : Type} → ArithQuery ℂ ι → ι} (ho : IsBoundedComplexOracle δ_a δ_m oracle)
    (w w₀ : ℕ → ℂ) (ae ae₀ ao ao₀ e e₀ o o₀ : Fin (2 ^ k) → ℂ)
    (hw : ∀ j : Fin (2 ^ k), ‖w₀ j‖ = 1 ∧ ‖w j - w₀ j‖ ≤ δ_w)
    (he₀_norm : ∑ j, ‖e₀ j‖ ^ 2 = (2 ^ k : ℝ) * ∑ j, ‖ae₀ j‖ ^ 2)
    (ho₀_norm : ∑ j, ‖o₀ j‖ ^ 2 = (2 ^ k : ℝ) * ∑ j, ‖ao₀ j‖ ^ 2)
    (he : Real.sqrt (∑ j, ‖e j - e₀ j‖ ^ 2) ≤
      Real.sqrt (2 ^ k) * (α * Real.sqrt (∑ j, ‖ae j - ae₀ j‖ ^ 2) +
        β * Real.sqrt (∑ j, ‖ae₀ j‖ ^ 2)))
    (ho_err : Real.sqrt (∑ j, ‖o j - o₀ j‖ ^ 2) ≤
      Real.sqrt (2 ^ k) * (α * Real.sqrt (∑ j, ‖ao j - ao₀ j‖ ^ 2) +
        β * Real.sqrt (∑ j, ‖ao₀ j‖ ^ 2))) :
    let t (j : Fin (2 ^ k)) := oracle (.mul (w j) (o j))
    let t₀ (j : Fin (2 ^ k)) := w₀ j * o₀ j
    let out (i : Fin (2 ^ (k + 1))) :=
      if h : i.val < 2 ^ k then oracle (.add (e ⟨i, h⟩) (t ⟨i, h⟩))
      else oracle (.sub (e ⟨i - 2 ^ k, sub_two_pow_lt i.isLt h⟩)
        (t ⟨i - 2 ^ k, sub_two_pow_lt i.isLt h⟩))
    let out₀ (i : Fin (2 ^ (k + 1))) :=
      if h : i.val < 2 ^ k then e₀ ⟨i, h⟩ + t₀ ⟨i, h⟩
      else e₀ ⟨i - 2 ^ k, sub_two_pow_lt i.isLt h⟩ - t₀ ⟨i - 2 ^ k, sub_two_pow_lt i.isLt h⟩
    let ρ := (1 + δ_a) * (1 + δ_w) * (1 + δ_m)
    Real.sqrt (∑ i, ‖out i - out₀ i‖ ^ 2) ≤
      Real.sqrt (2 ^ (k + 1)) *
        ((ρ * α) * Real.sqrt (∑ j, ‖ae j - ae₀ j‖ ^ 2 + ∑ j, ‖ao j - ao₀ j‖ ^ 2) +
         (ρ * (1 + β) - 1) * Real.sqrt (∑ j, ‖ae₀ j‖ ^ 2 + ∑ j, ‖ao₀ j‖ ^ 2)) := by
  intro t t₀ out out₀ ρ
  have hda := ho.delta_a_nonneg
  have hdm := ho.delta_m_nonneg
  set σ : ℝ := (1 + δ_w) * (1 + δ_m)
  have hσ1 : 1 ≤ σ := by nlinarith
  have ho_sq : Real.sqrt (∑ j, ‖o₀ j‖ ^ 2) = Real.sqrt (2 ^ k) * Real.sqrt (∑ j, ‖ao₀ j‖ ^ 2) := by
    rw [ho₀_norm, Real.sqrt_mul (by positivity)]
  have ht_err : Real.sqrt (∑ j, ‖t j - t₀ j‖ ^ 2) ≤
      Real.sqrt (2 ^ k) * (σ * α) * Real.sqrt (∑ j, ‖ao j - ao₀ j‖ ^ 2) +
        Real.sqrt (2 ^ k) * (σ * (1 + β) - 1) * Real.sqrt (∑ j, ‖ao₀ j‖ ^ 2) := by
    have h := l2_scaled_mul_err_le
      (α := Real.sqrt (2 ^ k) * (α * Real.sqrt (∑ j, ‖ao j - ao₀ j‖ ^ 2)))
      (β := β) hδ_w ho (fun j => w j) (fun j => w₀ j) zero_le_one o o₀
      (fun j => by simpa only [(hw j).1, mul_one] using (hw j).2) (fun j => (hw j).1.le)
      (ho_err.trans_eq (by
        rw [ho_sq]
        ring))
    rw [one_mul] at h
    exact h.trans_eq (by
      rw [ho_sq]
      simp only [σ]
      ring)
  have he_err' : Real.sqrt (∑ j, ‖e j - e₀ j‖ ^ 2) ≤
      Real.sqrt (2 ^ k) * (σ * α) * Real.sqrt (∑ j, ‖ae j - ae₀ j‖ ^ 2) +
        Real.sqrt (2 ^ k) * (σ * (1 + β) - 1) * Real.sqrt (∑ j, ‖ae₀ j‖ ^ 2) :=
    (he.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (show α ≤ σ * α by nlinarith) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (show β ≤ σ * (1 + β) - 1 by nlinarith) (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _))).trans_eq (by ring)
  let dVec (i : Fin (2 ^ (k + 1))) : ℝ :=
    if h : i.val < 2 ^ k then ‖(e ⟨i, h⟩ - e₀ ⟨i, h⟩) + (t ⟨i, h⟩ - t₀ ⟨i, h⟩)‖
    else ‖(e ⟨i - 2 ^ k, sub_two_pow_lt i.isLt h⟩ - e₀ ⟨i - 2 ^ k, sub_two_pow_lt i.isLt h⟩) -
          (t ⟨i - 2 ^ k, sub_two_pow_lt i.isLt h⟩ - t₀ ⟨i - 2 ^ k, sub_two_pow_lt i.isLt h⟩)‖
  have hmain := l2_mul_bound_real (by linarith : 0 ≤ 1 + δ_a) hda
    (u := dVec) (v := fun i => ‖out₀ i‖) (r := fun i => ‖out i - out₀ i‖)
    (fun i => by
      dsimp only [dVec]
      split_ifs <;> positivity)
    (fun i => norm_nonneg (out₀ i)) (fun i => norm_nonneg (out i - out₀ i))
    (fun i => by
      by_cases h : i.val < 2 ^ k
      · simp only [out, out₀, dite_eq_left h]
        simpa only [dVec, dite_eq_left h, Bool.false_eq_true, ↓reduceIte] using
          norm_oracle_addsub_sub_le false ho (e ⟨i, h⟩) (e₀ ⟨i, h⟩) (t ⟨i, h⟩) (t₀ ⟨i, h⟩)
      · simp only [out, out₀, dite_eq_right h]
        simpa only [dVec, dite_eq_right h, ↓reduceIte] using
          norm_oracle_addsub_sub_le true ho
            (e ⟨i - 2 ^ k, sub_two_pow_lt i.isLt h⟩) (e₀ ⟨i - 2 ^ k, sub_two_pow_lt i.isLt h⟩)
            (t ⟨i - 2 ^ k, sub_two_pow_lt i.isLt h⟩) (t₀ ⟨i - 2 ^ k, sub_two_pow_lt i.isLt h⟩))
  have hsum_out₀ : ∑ i, ‖out₀ i‖ ^ 2 =
      2 ^ (k + 1) * (∑ j, ‖ae₀ j‖ ^ 2 + ∑ j, ‖ao₀ j‖ ^ 2) := by
    have hnorm : ∑ i, ‖out₀ i‖ ^ 2 = 2 * (∑ j, ‖e₀ j‖ ^ 2 + ∑ j, ‖t₀ j‖ ^ 2) := by
      simpa only [out₀, apply_dite norm] using sum_butterfly_norm_sq e₀ t₀
    have ht₀_eq : ∑ j, ‖t₀ j‖ ^ 2 = ∑ j, ‖o₀ j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => by simp only [t₀, norm_mul, (hw j).1, one_mul]
    rw [hnorm, ht₀_eq, he₀_norm, ho₀_norm]
    ring
  have hsum_d : ∑ i, dVec i ^ 2 = 2 * (∑ j, ‖e j - e₀ j‖ ^ 2 + ∑ j, ‖t j - t₀ j‖ ^ 2) :=
    sum_butterfly_norm_sq (fun j => e j - e₀ j) (fun j => t j - t₀ j)
  have hpair := l2_comb_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    (mul_nonneg (Real.sqrt_nonneg _) (by nlinarith)) he_err' ht_err
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  simp only [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hpair
  have hsqrt_pow : Real.sqrt 2 * Real.sqrt (2 ^ k) = Real.sqrt (2 ^ (k + 1)) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← pow_succ']
  have hd_le : Real.sqrt (∑ i, dVec i ^ 2) ≤ Real.sqrt (2 ^ (k + 1)) *
      ((σ * α) * Real.sqrt (∑ j, ‖ae j - ae₀ j‖ ^ 2 + ∑ j, ‖ao j - ao₀ j‖ ^ 2) +
       (σ * (1 + β) - 1) * Real.sqrt (∑ j, ‖ae₀ j‖ ^ 2 + ∑ j, ‖ao₀ j‖ ^ 2)) := by
    rw [hsum_d, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left hpair (Real.sqrt_nonneg 2)).trans_eq (by
      rw [← hsqrt_pow]
      ring)
  rw [hsum_out₀, Real.sqrt_mul (by positivity)] at hmain
  exact (hmain.trans (add_le_add (mul_le_mul_of_nonneg_left hd_le (by linarith))
    le_rfl)).trans_eq (by
      simp only [ρ, σ]
      ring)

/-- `k`-stage `ℓ₂` rounding-error bound directly on `Cslib.Query.fft`: under a
`(δ_a, δ_m)`-bounded complex oracle, unit-modulus reference twiddles `w₀` perturbed by at most
`δ_w`, and an arbitrary input vector `a` with reference `a₀`, letting
`ρ = (1 + δ_a) * (1 + δ_w) * (1 + δ_m)`, the output error satisfies
`‖fft k w a - fft k w₀ a₀‖₂ ≤ √(2 ^ k) * (ρ ^ k * ‖a - a₀‖₂ + (ρ ^ k - 1) * ‖a₀‖₂)`.
No positivity hypothesis on `δ_w` or per-half relative-error assumption is required. -/
theorem l2_eval_fft_sub_le (k : ℕ) {δ_a δ_m δ_w : ℝ}
    {oracle : {ι : Type} → ArithQuery ℂ ι → ι} (ho : IsBoundedComplexOracle δ_a δ_m oracle)
    (w w₀ : ℕ → ℂ) (a a₀ : Fin (2 ^ k) → ℂ)
    (hw : ∀ j : ℕ, 2 * j + 1 < 2 ^ k → ‖w₀ j‖ = 1 ∧ ‖w j - w₀ j‖ ≤ δ_w) :
    let ρ := (1 + δ_a) * (1 + δ_w) * (1 + δ_m)
    Real.sqrt (∑ i, ‖(fft k w a).eval oracle i - (fft k w₀ a₀).eval honest i‖ ^ 2) ≤
      Real.sqrt (2 ^ k) *
        (ρ ^ k * Real.sqrt (∑ i, ‖a i - a₀ i‖ ^ 2) +
         (ρ ^ k - 1) * Real.sqrt (∑ i, ‖a₀ i‖ ^ 2)) := by
  induction k generalizing w w₀ with
  | zero => simp [fft]
  | succ k ih =>
    have hδ_w : 0 ≤ δ_w :=
      (norm_nonneg _).trans (hw 0 (two_mul_add_one_lt_two_pow_succ (Nat.two_pow_pos k))).2
    have hda := ho.delta_a_nonneg
    have hdm := ho.delta_m_nonneg
    set ρ : ℝ := (1 + δ_a) * (1 + δ_w) * (1 + δ_m)
    have hρ1 : 1 ≤ ρ := one_le_fft_rho hda hδ_w hdm
    have hw_sub : ∀ j : ℕ, 2 * j + 1 < 2 ^ k →
        ‖w₀ (2 * j)‖ = 1 ∧ ‖w (2 * j) - w₀ (2 * j)‖ ≤ δ_w :=
      fun j hj => hw (2 * j) (by
        rw [Nat.pow_succ']
        omega)
    have hw₀_sub : ∀ j : ℕ, 2 * j + 1 < 2 ^ k → ‖w₀ (2 * j)‖ = 1 := fun j hj => (hw_sub j hj).1
    let ae := fun i : Fin (2 ^ k) => a ⟨2 * i, two_mul_lt_two_pow_succ i.isLt⟩
    let ae₀ := fun i : Fin (2 ^ k) => a₀ ⟨2 * i, two_mul_lt_two_pow_succ i.isLt⟩
    let ao := fun i : Fin (2 ^ k) => a ⟨2 * i + 1, two_mul_add_one_lt_two_pow_succ i.isLt⟩
    let ao₀ := fun i : Fin (2 ^ k) => a₀ ⟨2 * i + 1, two_mul_add_one_lt_two_pow_succ i.isLt⟩
    have hstep := fft_l2_step hδ_w (pow_nonneg (by linarith : 0 ≤ ρ) k)
      (sub_nonneg.mpr (one_le_pow₀ hρ1)) ho w w₀ ae ae₀ ao ao₀
      ((fft k (fun j => w (2 * j)) ae).eval oracle)
      ((fft k (fun j => w₀ (2 * j)) ae₀).eval honest)
      ((fft k (fun j => w (2 * j)) ao).eval oracle)
      ((fft k (fun j => w₀ (2 * j)) ao₀).eval honest)
      (fun j => hw j (two_mul_add_one_lt_two_pow_succ j.isLt))
      (sum_norm_sq_eval_fft_honest k (fun j => w₀ (2 * j)) ae₀ hw₀_sub)
      (sum_norm_sq_eval_fft_honest k (fun j => w₀ (2 * j)) ao₀ hw₀_sub)
      (ih (fun j => w (2 * j)) (fun j => w₀ (2 * j)) ae ae₀ hw_sub)
      (ih (fun j => w (2 * j)) (fun j => w₀ (2 * j)) ao ao₀ hw_sub)
    rw [← sum_fin_even_odd k (fun i => ‖a i - a₀ i‖ ^ 2),
      ← sum_fin_even_odd k (fun i => ‖a₀ i‖ ^ 2)] at hstep
    simp only [fft, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_mOfFn, List.Vector.get_ofFn,
      FFT.butterfly, doMul, doAdd, doSub, FreeM.eval_lift, honest]
    rw [show ρ ^ (k + 1) = ρ * ρ ^ k by rw [pow_succ']]
    simpa only [ρ, show 1 + (ρ ^ k - 1) = ρ ^ k by ring] using hstep

/-- `ℓ₂` rounding-error bound directly on `Cslib.Query.ifft`: under a `(δ_a, δ_m)`-bounded complex
oracle, twiddle error `δ_w`, inverse-length error `‖nInv - nInv₀‖ ≤ δ_n * ‖nInv₀‖`, and an
arbitrary input vector `a` with reference `a₀`, propagates `l2_eval_fft_sub_le` through scaling by
`nInv`. -/
theorem l2_eval_ifft_sub_le (k : ℕ) {δ_a δ_m δ_w δ_n : ℝ}
    {oracle : {ι : Type} → ArithQuery ℂ ι → ι} (ho : IsBoundedComplexOracle δ_a δ_m oracle)
    (w w₀ : ℕ → ℂ) (nInv nInv₀ : ℂ) (a a₀ : Fin (2 ^ k) → ℂ)
    (hw : ∀ j : ℕ, 2 * j + 1 < 2 ^ k → ‖w₀ j‖ = 1 ∧ ‖w j - w₀ j‖ ≤ δ_w)
    (hn : ‖nInv - nInv₀‖ ≤ δ_n * ‖nInv₀‖) :
    let ρ := (1 + δ_a) * (1 + δ_w) * (1 + δ_m)
    let τ := (1 + δ_n) * (1 + δ_m)
    Real.sqrt (∑ i, ‖(ifft k w nInv a).eval oracle i - (ifft k w₀ nInv₀ a₀).eval honest i‖ ^ 2) ≤
      ‖nInv₀‖ * Real.sqrt (2 ^ k) *
        (τ * ρ ^ k * Real.sqrt (∑ i, ‖a i - a₀ i‖ ^ 2) +
         (τ * ρ ^ k - 1) * Real.sqrt (∑ i, ‖a₀ i‖ ^ 2)) := by
  intro ρ τ
  by_cases hn0 : nInv₀ = 0
  · subst hn0
    have hn_zero : nInv = 0 := by
      have : ‖nInv‖ ≤ 0 := by simpa only [sub_zero, norm_zero, mul_zero] using hn
      exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
    subst hn_zero
    have hmul0 (z : ℂ) : oracle (.mul 0 z) = 0 := by
      have h := ho.2.2 0 z
      simp only [zero_mul, sub_zero, norm_zero, mul_zero] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    simp only [ifft, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_mOfFn, List.Vector.get_ofFn,
      doMul, FreeM.eval_lift, honest, hmul0, zero_mul, sub_zero, norm_zero,
      zero_pow two_ne_zero, Finset.sum_const_zero, Real.sqrt_zero, le_rfl]
  · have hδ_n : 0 ≤ δ_n := delta_n_nonneg_of_bound hn0 hn
    have hneg_sum (f : Fin (2 ^ k) → ℝ) : ∑ j : Fin (2 ^ k), f (-j) = ∑ j : Fin (2 ^ k), f j :=
      Equiv.sum_comp (Equiv.neg (Fin (2 ^ k))) f
    rcases k with _ | k
    · have hscaled := l2_scaled_mul_err_le (α := Real.sqrt (∑ j, ‖a j - a₀ j‖ ^ 2)) (β := 0)
        hδ_n ho (fun _ => nInv) (fun _ => nInv₀)
        (norm_nonneg nInv₀) (fun j => a (-j)) (fun j => a₀ (-j)) (fun _ => hn) (fun _ => le_rfl)
        (by
          rw [hneg_sum (fun j => ‖a j - a₀ j‖ ^ 2), hneg_sum (fun j => ‖a₀ j‖ ^ 2)]
          rw [zero_mul, add_zero])
      simp only [ifft, fft, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_mOfFn,
        List.Vector.get_ofFn, doMul, FreeM.eval_lift, honest, pow_zero, Real.sqrt_one, mul_one]
      rw [hneg_sum (fun j => ‖a₀ j‖ ^ 2)] at hscaled
      exact hscaled.trans_eq (by
        simp only [τ]
        ring)
    · have hδ_w : 0 ≤ δ_w :=
        (norm_nonneg _).trans (hw 0 (two_mul_add_one_lt_two_pow_succ (Nat.two_pow_pos k))).2
      have hρ1 : 1 ≤ ρ := one_le_fft_rho ho.delta_a_nonneg hδ_w ho.delta_m_nonneg
      let y := (fft (k + 1) w a).eval oracle
      let y₀ := (fft (k + 1) w₀ a₀).eval honest
      have hfft := l2_eval_fft_sub_le (k + 1) ho w w₀ a a₀ hw
      have hy₀_sq : Real.sqrt (∑ j, ‖y₀ j‖ ^ 2) =
          Real.sqrt (2 ^ (k + 1)) * Real.sqrt (∑ j, ‖a₀ j‖ ^ 2) := by
        rw [sum_norm_sq_eval_fft_honest (k + 1) w₀ a₀ (fun j hj => (hw j hj).1),
          Real.sqrt_mul (by positivity)]
      have hscaled := l2_scaled_mul_err_le
        (α := Real.sqrt (2 ^ (k + 1)) * (ρ ^ (k + 1) * Real.sqrt (∑ j, ‖a j - a₀ j‖ ^ 2)))
        (β := ρ ^ (k + 1) - 1)
        hδ_n ho (fun _ => nInv) (fun _ => nInv₀)
        (norm_nonneg nInv₀) (fun j => y (-j)) (fun j => y₀ (-j)) (fun _ => hn) (fun _ => le_rfl)
        (by
          rw [hneg_sum (fun j => ‖y j - y₀ j‖ ^ 2), hneg_sum (fun j => ‖y₀ j‖ ^ 2)]
          exact hfft.trans_eq (by
            rw [hy₀_sq]
            simp only [ρ]
            ring))
      simp only [ifft, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_mOfFn, List.Vector.get_ofFn,
        doMul, FreeM.eval_lift, honest]
      rw [hneg_sum (fun j => ‖y₀ j‖ ^ 2)] at hscaled
      exact hscaled.trans_eq (by
        rw [hy₀_sq]
        simp only [τ]
        ring)

private theorem l2_pointwise_mul_oracle_sub_le {N : ℕ} {δ_a δ_m r A_n B_n : ℝ}
    (hr1 : 1 ≤ r) (hB_n : 0 ≤ B_n)
    {oracle : {ι : Type} → ArithQuery ℂ ι → ι} (ho : IsBoundedComplexOracle δ_a δ_m oracle)
    (A A₀ B B₀ : Fin N → ℂ)
    (hA₀ : Real.sqrt (∑ j, ‖A₀ j‖ ^ 2) = A_n) (hB₀ : Real.sqrt (∑ j, ‖B₀ j‖ ^ 2) = B_n)
    (hA_err : Real.sqrt (∑ j, ‖A j - A₀ j‖ ^ 2) ≤ (r - 1) * A_n)
    (hB_err : Real.sqrt (∑ j, ‖B j - B₀ j‖ ^ 2) ≤ (r - 1) * B_n) :
    Real.sqrt (∑ j, ‖A₀ j * B₀ j‖ ^ 2) ≤ A_n * B_n ∧
    Real.sqrt (∑ j, ‖oracle (.mul (A j) (B j)) - A₀ j * B₀ j‖ ^ 2) ≤
      ((1 + δ_m) * r ^ 2 - 1) * (A_n * B_n) := by
  have hdm := ho.delta_m_nonneg
  have hC₀_le : Real.sqrt (∑ j, ‖A₀ j * B₀ j‖ ^ 2) ≤ A_n * B_n := by
    have hsum : ∑ j, ‖A₀ j * B₀ j‖ ^ 2 ≤ (∑ j, ‖A₀ j‖ ^ 2) * (∑ j, ‖B₀ j‖ ^ 2) := by
      calc ∑ j, ‖A₀ j * B₀ j‖ ^ 2
          = ∑ j, ‖A₀ j‖ ^ 2 * ‖B₀ j‖ ^ 2 :=
              Finset.sum_congr rfl fun j _ => by simp only [norm_mul, mul_pow]
        _ ≤ ∑ j, ‖A₀ j‖ ^ 2 * (∑ l, ‖B₀ l‖ ^ 2) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun l _ => sq_nonneg ‖B₀ l‖) (Finset.mem_univ j))
                (sq_nonneg _)
        _ = (∑ j, ‖A₀ j‖ ^ 2) * (∑ j, ‖B₀ j‖ ^ 2) := (Finset.sum_mul ..).symm
    calc Real.sqrt (∑ j, ‖A₀ j * B₀ j‖ ^ 2)
        ≤ Real.sqrt ((∑ j, ‖A₀ j‖ ^ 2) * (∑ j, ‖B₀ j‖ ^ 2)) := Real.sqrt_le_sqrt hsum
      _ = A_n * B_n := by
            rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), hA₀, hB₀]
  have hB_norm : Real.sqrt (∑ i, ‖B i‖ ^ 2) ≤ r * B_n := by
    have h := l2_norm_add_le (fun i => B i - B₀ i) B₀
    simp only [sub_add_cancel] at h
    linarith [hB₀]
  have hC_diff : Real.sqrt (∑ j, ‖A j * B j - A₀ j * B₀ j‖ ^ 2) ≤ (r ^ 2 - 1) * (A_n * B_n) := by
    have hpt (j : Fin N) : ‖A j * B j - A₀ j * B₀ j‖ ≤
        Real.sqrt (∑ l, ‖B l‖ ^ 2) * ‖A j - A₀ j‖ +
        Real.sqrt (∑ l, ‖A₀ l‖ ^ 2) * ‖B j - B₀ j‖ := by
      rw [show A j * B j - A₀ j * B₀ j = (A j - A₀ j) * B j + A₀ j * (B j - B₀ j) by ring]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_le_l2 B j) (norm_nonneg _)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_le_l2 A₀ j) (norm_nonneg _)
    have hm := l2_mul_bound_real (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (fun j => norm_nonneg (A j - A₀ j)) (fun j => norm_nonneg (B j - B₀ j))
      (fun j => norm_nonneg _) hpt
    have h1 := mul_le_mul hB_norm hA_err (Real.sqrt_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hB_err (Real.sqrt_nonneg (∑ j, ‖A₀ j‖ ^ 2))
    rw [hA₀] at hm h2
    linarith [hm, h1, h2, show r * B_n * ((r - 1) * A_n) + A_n * ((r - 1) * B_n) =
      (r ^ 2 - 1) * (A_n * B_n) by ring]
  refine ⟨hC₀_le, ?_⟩
  have hpt (j : Fin N) : ‖oracle (.mul (A j) (B j)) - A₀ j * B₀ j‖ ≤
      (1 + δ_m) * ‖A j * B j - A₀ j * B₀ j‖ + δ_m * ‖A₀ j * B₀ j‖ := by
    have hm := ho.2.2 (A j) (B j)
    rw [mul_assoc, ← norm_mul] at hm
    have hnorm := norm_add_le (A j * B j - A₀ j * B₀ j) (A₀ j * B₀ j)
    rw [sub_add_cancel] at hnorm
    have htri := norm_add_le (oracle (.mul (A j) (B j)) - A j * B j) (A j * B j - A₀ j * B₀ j)
    rw [sub_add_sub_cancel] at htri
    nlinarith
  have hm := l2_mul_bound_real (by linarith : 0 ≤ 1 + δ_m) hdm
    (fun j => norm_nonneg _) (fun j => norm_nonneg _) (fun j => norm_nonneg _) hpt
  nlinarith [hC_diff, hC₀_le]

/-- `ℓ₂` rounding-error bound directly on `Cslib.Query.cyclicMul (m + 1)` relative to the exact
cyclic convolution `Cslib.cyclicConv`: under `ω₀ ^ 2 ^ m = -1`, twiddle error `δ_w`, and
inverse-length error `δ_n`, letting `ρ = (1 + δ_a) * (1 + δ_w) * (1 + δ_m)`, the output error is
at most `((1 + δ_n) * (1 + δ_m) ^ 2 * ρ ^ (3 * (m + 1)) - 1) * √(2 ^ (m + 1)) * ‖a‖₂ * ‖b‖₂`. -/
theorem l2_eval_cyclicMul_sub_le (m : ℕ) {δ_a δ_m δ_w δ_n : ℝ}
    {oracle : {ι : Type} → ArithQuery ℂ ι → ι} (ho : IsBoundedComplexOracle δ_a δ_m oracle)
    (ω₀ : ℂ) (hω₀ : ω₀ ^ 2 ^ m = -1) (w : ℕ → ℂ) (nInv : ℂ)
    (hw : ∀ j : ℕ, j < 2 ^ m → ‖w j - ω₀ ^ j‖ ≤ δ_w)
    (hn : ‖nInv - (2 ^ (m + 1) : ℂ)⁻¹‖ ≤ δ_n * ‖(2 ^ (m + 1) : ℂ)⁻¹‖)
    (a b : Fin (2 ^ (m + 1)) → ℂ) :
    let ρ := (1 + δ_a) * (1 + δ_w) * (1 + δ_m)
    let γ := (1 + δ_n) * (1 + δ_m) ^ 2 * ρ ^ (3 * (m + 1)) - 1
    Real.sqrt (∑ i, ‖(cyclicMul (m + 1) w nInv a b).eval oracle i - cyclicConv a b i‖ ^ 2) ≤
      γ * Real.sqrt (2 ^ (m + 1)) *
        Real.sqrt (∑ i, ‖a i‖ ^ 2) * Real.sqrt (∑ i, ‖b i‖ ^ 2) := by
  intro ρ γ
  have hω_norm : ‖ω₀‖ = 1 := by
    have hpow : ‖ω₀‖ ^ 2 ^ m = 1 := by rw [← norm_pow, hω₀, norm_neg, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [pow_lt_one₀ (norm_nonneg ω₀) hlt (pow_ne_zero m two_ne_zero)]
    · linarith [one_lt_pow₀ hgt (pow_ne_zero m two_ne_zero)]
  have hw_full : ∀ j : ℕ, 2 * j + 1 < 2 ^ (m + 1) → ‖ω₀ ^ j‖ = 1 ∧ ‖w j - ω₀ ^ j‖ ≤ δ_w :=
    fun j hj => ⟨by rw [norm_pow, hω_norm, one_pow], hw j (by
      rw [Nat.pow_succ'] at hj
      omega)⟩
  have hδ_w : 0 ≤ δ_w := (norm_nonneg _).trans (hw 0 (Nat.two_pow_pos m))
  have hn₀_inv : (2 ^ (m + 1) : ℂ)⁻¹ * (2 ^ (m + 1) : ℂ) = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
  have hn₀_norm : ‖(2 ^ (m + 1) : ℂ)⁻¹‖ = (2 ^ (m + 1) : ℝ)⁻¹ := by
    rw [norm_inv, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hδ_n : 0 ≤ δ_n := delta_n_nonneg_of_bound (inv_ne_zero (pow_ne_zero _ (by norm_num))) hn
  have hda := ho.delta_a_nonneg
  have hdm := ho.delta_m_nonneg
  have hρ1 : 1 ≤ ρ := one_le_fft_rho hda hδ_w hdm
  set N_sqrt : ℝ := Real.sqrt (2 ^ (m + 1))
  set A_n : ℝ := Real.sqrt (∑ i, ‖a i‖ ^ 2)
  set B_n : ℝ := Real.sqrt (∑ i, ‖b i‖ ^ 2)
  set r : ℝ := ρ ^ (m + 1)
  have hr1 : 1 ≤ r := one_le_pow₀ hρ1
  let A := (fft (m + 1) w a).eval oracle
  let A₀ := (fft (m + 1) (fun j => ω₀ ^ j) a).eval honest
  let B := (fft (m + 1) w b).eval oracle
  let B₀ := (fft (m + 1) (fun j => ω₀ ^ j) b).eval honest
  have hself (v : Fin (2 ^ (m + 1)) → ℂ) :
      Real.sqrt (∑ i, ‖(fft (m + 1) w v).eval oracle i -
          (fft (m + 1) (fun j => ω₀ ^ j) v).eval honest i‖ ^ 2) ≤
        (r - 1) * (N_sqrt * Real.sqrt (∑ i, ‖v i‖ ^ 2)) := by
    have h := l2_eval_fft_sub_le (m + 1) ho w (fun j => ω₀ ^ j) v v hw_full
    have h' : Real.sqrt (∑ i, ‖(fft (m + 1) w v).eval oracle i -
        (fft (m + 1) (fun j => ω₀ ^ j) v).eval honest i‖ ^ 2) ≤
        N_sqrt * ((r - 1) * Real.sqrt (∑ i, ‖v i‖ ^ 2)) := by
      simpa only [sub_self, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero,
        Real.sqrt_zero, mul_zero, zero_add, N_sqrt, r, ρ] using h
    exact h'.trans_eq (by ring)
  have hA₀ : Real.sqrt (∑ i, ‖A₀ i‖ ^ 2) = N_sqrt * A_n := by
    rw [sum_norm_sq_eval_fft_honest (m + 1) _ a (fun j hj => (hw_full j hj).1),
      Real.sqrt_mul (by positivity)]
  have hB₀ : Real.sqrt (∑ i, ‖B₀ i‖ ^ 2) = N_sqrt * B_n := by
    rw [sum_norm_sq_eval_fft_honest (m + 1) _ b (fun j hj => (hw_full j hj).1),
      Real.sqrt_mul (by positivity)]
  obtain ⟨hC₀_le, hC_err⟩ := l2_pointwise_mul_oracle_sub_le hr1 (by positivity)
    ho A A₀ B B₀ hA₀ hB₀ (hself a) (hself b)
  let C (j : Fin (2 ^ (m + 1))) := oracle (.mul (A j) (B j))
  let C₀ (j : Fin (2 ^ (m + 1))) := A₀ j * B₀ j
  have hifft := l2_eval_ifft_sub_le (m + 1) ho w (fun j => ω₀ ^ j) nInv (2 ^ (m + 1) : ℂ)⁻¹ C C₀
    hw_full hn
  have heq_honest : (ifft (m + 1) (fun j => ω₀ ^ j) (2 ^ (m + 1) : ℂ)⁻¹ C₀).eval honest =
      cyclicConv a b := by
    have := eval_cyclicMul (α := ℂ) (k := m) (ω := ω₀) (w := fun j => ω₀ ^ j)
      (fun _ _ => rfl) hω₀ (nInv := (2 ^ (m + 1) : ℂ)⁻¹) hn₀_inv a b
    simpa only [cyclicMul, FreeM.eval_bind, FreeM.eval_mOfFn,
      show (List.Vector.ofFn (fun i => A₀ i * B₀ i)).get = C₀ from funext (List.Vector.get_ofFn _),
      doMul, FreeM.eval_lift, honest, C₀, A₀, B₀] using this
  have hcancel : ‖(2 ^ (m + 1) : ℂ)⁻¹‖ * N_sqrt * N_sqrt = 1 := by
    rw [hn₀_norm, mul_assoc, Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hcomb : (cyclicMul (m + 1) w nInv a b).eval oracle =
      (ifft (m + 1) w nInv C).eval oracle := by
    simp only [cyclicMul, FreeM.eval_bind, FreeM.eval_mOfFn, doMul, FreeM.eval_lift, C, A, B]
    exact congrArg (fun v => (ifft (m + 1) w nInv v).eval oracle)
      (funext (List.Vector.get_ofFn _))
  rw [hcomb, ← heq_honest]
  have hτ_ge1 : 1 ≤ (1 + δ_n) * (1 + δ_m) * r := by
    have : 1 ≤ (1 + δ_n) * (1 + δ_m) := by nlinarith
    nlinarith
  calc _ ≤ ‖(2 ^ (m + 1) : ℂ)⁻¹‖ * N_sqrt *
            (((1 + δ_n) * (1 + δ_m) * r) * (((1 + δ_m) * r ^ 2 - 1) * ((N_sqrt * A_n) *
              (N_sqrt * B_n))) +
             ((1 + δ_n) * (1 + δ_m) * r - 1) * ((N_sqrt * A_n) * (N_sqrt * B_n))) :=
          hifft.trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hC_err (by positivity))
            (mul_le_mul_of_nonneg_left hC₀_le (sub_nonneg.mpr hτ_ge1))) (by positivity))
    _ = (‖(2 ^ (m + 1) : ℂ)⁻¹‖ * N_sqrt * N_sqrt) *
          (((1 + δ_n) * (1 + δ_m) ^ 2 * r ^ 3 - 1) * N_sqrt * A_n * B_n) := by ring
    _ = γ * N_sqrt * A_n * B_n := by
          rw [hcancel, one_mul]
          simp only [γ, r, ← pow_mul, mul_comm (m + 1) 3]

/-! ### 3. Negacyclic FFT Multiplier and TFHE PBS Bridge -/

private def zeroPadComplex {m : ℕ} (x : Negacyclic ℤ (2 ^ m)) : Fin (2 ^ (m + 1)) → ℂ :=
  fun i => if h : (i : ℕ) < 2 ^ m then (x.coeffs ⟨i, h⟩ : ℂ) else 0

private theorem l2_zeroPadComplex_le {m B : ℕ} {x : Negacyclic ℤ (2 ^ m)}
    (hx : ∀ i, |x.coeffs i| ≤ (B : ℤ)) :
    Real.sqrt (∑ i, ‖zeroPadComplex x i‖ ^ 2) ≤ Real.sqrt (2 ^ m) * (B : ℝ) := by
  rw [sum_fin_two_pow_succ]
  have hsum : ∑ j : Fin (2 ^ m),
      (‖zeroPadComplex x ⟨j, lt_two_pow_succ j.isLt⟩‖ ^ 2 +
       ‖zeroPadComplex x ⟨j + 2 ^ m, add_two_pow_lt j.isLt⟩‖ ^ 2) ≤
      (2 ^ m : ℝ) * (B : ℝ) ^ 2 := by
    calc ∑ j : Fin (2 ^ m), _
        = ∑ j : Fin (2 ^ m), ((x.coeffs j : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun j _ => by
            simp only [zeroPadComplex, dite_eq_left j.isLt,
              dite_eq_right (by omega : ¬ j.val + 2 ^ m < 2 ^ m),
              norm_zero, zero_pow two_ne_zero, add_zero, Complex.norm_intCast]
            rw [sq_abs]
      _ ≤ ∑ _j : Fin (2 ^ m), (B : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ => by
            have hj : |(x.coeffs j : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hx j
            have h := pow_le_pow_left₀ (abs_nonneg _) hj 2
            rwa [sq_abs] at h
      _ = (2 ^ m : ℝ) * (B : ℝ) ^ 2 := by
          simp [Finset.sum_const, Fintype.card_fin]
  calc _ ≤ Real.sqrt ((2 ^ m : ℝ) * (B : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (2 ^ m) * (B : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg B)]

private theorem cyclicConv_zeroPadComplex_sub {m : ℕ} (x y : Negacyclic ℤ (2 ^ m))
    (i : Fin (2 ^ m)) :
    (cyclicConv (zeroPadComplex x) (zeroPadComplex y) ⟨i, lt_two_pow_succ i.isLt⟩ -
      cyclicConv (zeroPadComplex x) (zeroPadComplex y)
        ⟨i + 2 ^ m, add_two_pow_lt i.isLt⟩).re = ((x * y).coeffs i : ℝ) := by
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ', two_mul]
  have hsub (k : Fin (2 ^ (m + 1))) :
      cyclicConv (zeroPadComplex x) (zeroPadComplex y) k =
        ∑ j : Fin (2 ^ m), zeroPadComplex x ⟨j, lt_two_pow_succ j.isLt⟩ *
          zeroPadComplex y (k - ⟨j, lt_two_pow_succ j.isLt⟩) := by
    rw [cyclicConv, sum_fin_two_pow_succ]
    exact Finset.sum_congr rfl fun j _ => by simp [zeroPadComplex]
  have hterm (j : Fin (2 ^ m)) :
      (zeroPadComplex x ⟨j, lt_two_pow_succ j.isLt⟩ *
          zeroPadComplex y (⟨i, lt_two_pow_succ i.isLt⟩ - ⟨j, lt_two_pow_succ j.isLt⟩) -
        zeroPadComplex x ⟨j, lt_two_pow_succ j.isLt⟩ *
          zeroPadComplex y (⟨i + 2 ^ m, add_two_pow_lt i.isLt⟩ -
            ⟨j, lt_two_pow_succ j.isLt⟩)).re =
      ((if h : j.val ≤ i.val then y.coeffs ⟨i.val - j.val, by omega⟩
        else -y.coeffs ⟨2 ^ m + i.val - j.val, by omega⟩) * x.coeffs j : ℤ) := by
    have hlt_j := j.isLt
    have hlt_i := i.isLt
    have hv1 : ((⟨i.val, lt_two_pow_succ hlt_i⟩ - ⟨j.val, lt_two_pow_succ hlt_j⟩ :
        Fin (2 ^ (m + 1))) : ℕ) =
        if j.val ≤ i.val then i.val - j.val else 2 ^ (m + 1) + i.val - j.val := by
      rw [Fin.sub_def]
      dsimp only
      split_ifs with h
      · rw [show 2 ^ (m + 1) - j.val + i.val = (i.val - j.val) + 2 ^ (m + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [show 2 ^ (m + 1) - j.val + i.val = 2 ^ (m + 1) + i.val - j.val by omega,
          Nat.mod_eq_of_lt (by omega)]
    have hv2 : ((⟨i.val + 2 ^ m, add_two_pow_lt hlt_i⟩ - ⟨j.val, lt_two_pow_succ hlt_j⟩ :
        Fin (2 ^ (m + 1))) : ℕ) = 2 ^ m + i.val - j.val := by
      rw [Fin.sub_def]
      dsimp only
      rw [show 2 ^ (m + 1) - j.val + (i.val + 2 ^ m) = (2 ^ m + i.val - j.val) + 2 ^ (m + 1) by
          omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases hij : j.val ≤ i.val
    · have h1_lt : ((⟨i.val, lt_two_pow_succ hlt_i⟩ - ⟨j.val, lt_two_pow_succ hlt_j⟩ :
          Fin (2 ^ (m + 1))) : ℕ) < 2 ^ m := by
        rw [hv1, ite_eq_left hij]
        omega
      have h2_ge : ¬ ((⟨i.val + 2 ^ m, add_two_pow_lt hlt_i⟩ - ⟨j.val, lt_two_pow_succ hlt_j⟩ :
          Fin (2 ^ (m + 1))) : ℕ) < 2 ^ m := by
        rw [hv2]
        omega
      simp only [zeroPadComplex, dite_eq_left hlt_j, dite_eq_left h1_lt, dite_eq_right h2_ge,
        mul_zero, sub_zero, dite_eq_left hij, Int.cast_mul, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im]
      rw [show (⟨_, h1_lt⟩ : Fin (2 ^ m)) = ⟨i.val - j.val, by omega⟩ from
        Fin.ext (by rw [hv1, ite_eq_left hij])]
      ring
    · have h1_ge : ¬ ((⟨i.val, lt_two_pow_succ hlt_i⟩ - ⟨j.val, lt_two_pow_succ hlt_j⟩ :
          Fin (2 ^ (m + 1))) : ℕ) < 2 ^ m := by
        rw [hv1, ite_eq_right hij]
        omega
      have h2_lt : ((⟨i.val + 2 ^ m, add_two_pow_lt hlt_i⟩ - ⟨j.val, lt_two_pow_succ hlt_j⟩ :
          Fin (2 ^ (m + 1))) : ℕ) < 2 ^ m := by
        rw [hv2]
        omega
      simp only [zeroPadComplex, dite_eq_left hlt_j, dite_eq_right h1_ge, dite_eq_left h2_lt,
        mul_zero, zero_sub, dite_eq_right hij, Int.cast_mul, Int.cast_neg, Complex.neg_re,
        Complex.mul_re, Complex.intCast_re, Complex.intCast_im, sub_zero]
      rw [show (⟨_, h2_lt⟩ : Fin (2 ^ m)) = ⟨2 ^ m + i.val - j.val, by omega⟩ from
        Fin.ext hv2]
      ring
  rw [hsub, hsub, ← Finset.sum_sub_distrib, Complex.re_sum,
    show (x * y).coeffs i = (y * x).coeffs i by rw [mul_comm]]
  simp only [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, rotMatrix,
    Matrix.of_apply, Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => hterm j

/-- Worst-case additive real error bound (before final integer rounding) for `floatNegacyclicMul`
on degree-`2 ^ m` integer polynomials bounded by `(B_x, B_y)`, under real unit roundoff `u`,
twiddle-table error `δ_w`, and inverse-length error `δ_n`. -/
@[expose] noncomputable def fftNegacyclicErrorBound (m : ℕ) (u δ_w δ_n : ℝ) (B_x B_y : ℕ) : ℝ :=
  let δ_m := Real.sqrt 2 * u * (2 + u)
  let ρ := (1 + u) * (1 + δ_w) * (1 + δ_m)
  let γ := (1 + δ_n) * (1 + δ_m) ^ 2 * ρ ^ (3 * (m + 1)) - 1
  (2 * (1 + u) * γ * Real.sqrt (2 ^ m) + u) * ((2 ^ m : ℕ) : ℝ) * (B_x : ℝ) * (B_y : ℝ)

/-- Rounded negacyclic polynomial multiplier built from `Cslib.Query.cyclicMul (m + 1)` evaluated
under `M.complexOracle` on zero-padded inputs, folding
`i ↦ round (M.fsub (c i).re (c (i + 2 ^ m)).re)`. -/
@[expose] noncomputable def floatNegacyclicMul {m : ℕ} {u : ℝ} (M : FloatRealModel u)
    (w : ℕ → ℂ) (nInv : ℂ) (x y : Negacyclic ℤ (2 ^ m)) : Negacyclic ℤ (2 ^ m) :=
  let pad (p : Negacyclic ℤ (2 ^ m)) : Fin (2 ^ (m + 1)) → ℂ :=
    fun i => if h : (i : ℕ) < 2 ^ m then (p.coeffs ⟨i, h⟩ : ℂ) else 0
  let c := (cyclicMul (m + 1) w nInv (pad x) (pad y)).eval M.complexOracle
  Negacyclic.ofCoeffs fun i =>
    round (M.fsub
      (c ⟨i, by
        rw [Nat.pow_succ']
        exact Nat.lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left _ two_pos)⟩).re
      (c ⟨i + 2 ^ m, by
        have hi := i.isLt
        rw [Nat.pow_succ']
        omega⟩).re)

private theorem abs_float_fold_err_le {m B_x B_y : ℕ} {u δ_w δ_n : ℝ}
    (M : FloatRealModel u) (c c₀ : Fin (2 ^ (m + 1)) → ℂ) (tgt : ℝ)
    (i₁ i₂ : Fin (2 ^ (m + 1))) (hne : i₁ ≠ i₂)
    (hl2 : Real.sqrt (∑ j, ‖c j - c₀ j‖ ^ 2) ≤
      ((1 + δ_n) * (1 + Real.sqrt 2 * u * (2 + u)) ^ 2 *
          ((1 + u) * (1 + δ_w) * (1 + Real.sqrt 2 * u * (2 + u))) ^ (3 * (m + 1)) - 1) *
        Real.sqrt 2 * ((2 ^ m : ℕ) : ℝ) * Real.sqrt (2 ^ m) * (B_x : ℝ) * (B_y : ℝ))
    (hxy_eq : (c₀ i₁).re - (c₀ i₂).re = tgt)
    (hxy_bd : |tgt| ≤ ((2 ^ m : ℕ) : ℝ) * (B_x : ℝ) * (B_y : ℝ)) :
    |M.fsub (c i₁).re (c i₂).re - tgt| ≤ fftNegacyclicErrorBound m u δ_w δ_n B_x B_y := by
  have hu := M.unit_nonneg
  set γ : ℝ := (1 + δ_n) * (1 + Real.sqrt 2 * u * (2 + u)) ^ 2 *
    ((1 + u) * (1 + δ_w) * (1 + Real.sqrt 2 * u * (2 + u))) ^ (3 * (m + 1)) - 1
  set B : ℝ := γ * Real.sqrt 2 * ((2 ^ m : ℕ) : ℝ) * Real.sqrt (2 ^ m) * (B_x : ℝ) * (B_y : ℝ)
  set d : ℝ := |((c i₁).re - (c i₂).re) - ((c₀ i₁).re - (c₀ i₂).re)|
  have hre (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq]
    linarith [sq_nonneg z.im]
  have h1r := hre (c i₁ - c₀ i₁)
  have h2r := hre (c i₂ - c₀ i₂)
  rw [Complex.sub_re] at h1r h2r
  have hsq : ((c i₁).re - (c₀ i₁).re) ^ 2 + ((c i₂).re - (c₀ i₂).re) ^ 2 ≤ B ^ 2 := by
    refine le_trans (add_le_add h1r h2r) ?_
    rw [← Finset.sum_pair hne (f := fun j => ‖c j - c₀ j‖ ^ 2)]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _) ?_
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl2 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hpow
  have hdiff_fold : d ≤ Real.sqrt 2 * B := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hl2))
    rw [show d ^ 2 = (((c i₁).re - (c i₂).re) - ((c₀ i₁).re - (c₀ i₂).re)) ^ 2 from sq_abs _,
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hpar : (((c i₁).re - (c i₂).re) - ((c₀ i₁).re - (c₀ i₂).re)) ^ 2 +
        (((c i₁).re - (c₀ i₁).re) + ((c i₂).re - (c₀ i₂).re)) ^ 2 =
        2 * (((c i₁).re - (c₀ i₁).re) ^ 2 + ((c i₂).re - (c₀ i₂).re) ^ 2) := by ring
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      (hpar.le.trans (mul_le_mul_of_nonneg_left hsq (by norm_num)))
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hfold_bd : d ≤ 2 * γ * Real.sqrt (2 ^ m) * ((2 ^ m : ℕ) : ℝ) * (B_x : ℝ) * (B_y : ℝ) :=
    hdiff_fold.trans_eq (by
      rw [show Real.sqrt 2 * B = (Real.sqrt 2 * Real.sqrt 2) * γ * Real.sqrt (2 ^ m) *
        ((2 ^ m : ℕ) : ℝ) * (B_x : ℝ) * (B_y : ℝ) by
          dsimp only [B]
          ring, hsq2])
  have hnorm_c : |(c i₁).re - (c i₂).re| ≤ d + |tgt| := by
    have h := abs_add_le (((c i₁).re - (c i₂).re) - ((c₀ i₁).re - (c₀ i₂).re))
      ((c₀ i₁).re - (c₀ i₂).re)
    rw [sub_add_cancel] at h
    exact h.trans_eq (congrArg (d + |·|) hxy_eq)
  have htri := abs_add_le (M.fsub (c i₁).re (c i₂).re - ((c i₁).re - (c i₂).re))
    (((c i₁).re - (c i₂).re) - ((c₀ i₁).re - (c₀ i₂).re))
  rw [sub_add_sub_cancel, hxy_eq] at htri
  have h1 := htri.trans (add_le_add (M.hsub (c i₁).re (c i₂).re)
    (le_of_eq (congrArg (fun z => |(c i₁).re - (c i₂).re - z|) hxy_eq.symm)))
  have h2 : u * |(c i₁).re - (c i₂).re| + d ≤ (1 + u) * d + u * |tgt| :=
    (add_le_add (mul_le_mul_of_nonneg_left hnorm_c hu) le_rfl).trans_eq (by ring)
  exact (h1.trans h2).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hfold_bd (by linarith only [hu]))
    (mul_le_mul_of_nonneg_left hxy_bd hu)).trans_eq (by
      change _ = (2 * (1 + u) * γ * Real.sqrt (2 ^ m) + u) *
        ((2 ^ m : ℕ) : ℝ) * (B_x : ℝ) * (B_y : ℝ)
      ring))

/-- Discharges `TFHE.IsApproxNegacyclicMul` for `floatNegacyclicMul` for every `m : ℕ` (including
`m = 0` and exact arithmetic `u = 0`) whenever
`fftNegacyclicErrorBound m u δ_w δ_n B_x B_y + 1 / 2 < (B_err : ℝ) + 1`. -/
theorem isApproxNegacyclicMul_floatNegacyclicMul {m B_x B_y B_err : ℕ} {u δ_w δ_n : ℝ}
    (M : FloatRealModel u) (ω₀ : ℂ) (hω₀ : ω₀ ^ 2 ^ m = -1) (w : ℕ → ℂ) (nInv : ℂ)
    (hw : ∀ j : ℕ, j < 2 ^ m → ‖w j - ω₀ ^ j‖ ≤ δ_w)
    (hn : ‖nInv - (2 ^ (m + 1) : ℂ)⁻¹‖ ≤ δ_n * ‖(2 ^ (m + 1) : ℂ)⁻¹‖)
    (hB : fftNegacyclicErrorBound m u δ_w δ_n B_x B_y + 1 / 2 < (B_err : ℝ) + 1) :
    IsApproxNegacyclicMul (2 ^ m) B_x B_y B_err (floatNegacyclicMul M w nInv) := by
  have hu := M.unit_nonneg
  have ho := M.isBoundedComplexOracle_complexOracle
  set δ_m : ℝ := Real.sqrt 2 * u * (2 + u)
  set ρ : ℝ := (1 + u) * (1 + δ_w) * (1 + δ_m)
  set γ : ℝ := (1 + δ_n) * (1 + δ_m) ^ 2 * ρ ^ (3 * (m + 1)) - 1
  have hδ_w : 0 ≤ δ_w := (norm_nonneg _).trans (hw 0 (Nat.two_pow_pos m))
  have hδ_n : 0 ≤ δ_n := delta_n_nonneg_of_bound (inv_ne_zero (pow_ne_zero _ (by norm_num))) hn
  have hγ : 0 ≤ γ := by
    have hdm : 0 ≤ δ_m := by positivity
    have hρ1 : 1 ≤ ρ := one_le_fft_rho hu hδ_w hdm
    have h1 : 1 ≤ (1 + δ_n) * (1 + δ_m) ^ 2 := by nlinarith
    have h2 : 1 ≤ ρ ^ (3 * (m + 1)) := one_le_pow₀ hρ1
    nlinarith
  refine isApproxNegacyclicMul_of_real_round
    (fun x y => Negacyclic.ofCoeffs fun i =>
      let c := (cyclicMul (m + 1) w nInv (zeroPadComplex x) (zeroPadComplex y)).eval M.complexOracle
      M.fsub
        (c ⟨i, lt_two_pow_succ i.isLt⟩).re
        (c ⟨i + 2 ^ m, add_two_pow_lt i.isLt⟩).re)
    (fun x y hx hy i => ?_) hB
  have hne : (⟨i, lt_two_pow_succ i.isLt⟩ : Fin (2 ^ (m + 1))) ≠
      ⟨i + 2 ^ m, add_two_pow_lt i.isLt⟩ := fun h => by
    have hv := congrArg Fin.val h
    have := Nat.two_pow_pos m
    dsimp only at hv
    omega
  refine abs_float_fold_err_le M _ (cyclicConv (zeroPadComplex x) (zeroPadComplex y))
    ((x * y).coeffs i : ℝ) _ _ hne ?_
    (by simpa only [Complex.sub_re] using cyclicConv_zeroPadComplex_sub x y i)
    (by exact_mod_cast Negacyclic.abs_mul_coeffs_le hx hy i)
  have hc := l2_eval_cyclicMul_sub_le m ho ω₀ hω₀ w nInv hw hn (zeroPadComplex x) (zeroPadComplex y)
  have hsqrt_N : Real.sqrt (2 ^ (m + 1)) = Real.sqrt 2 * Real.sqrt (2 ^ m) := by
    rw [pow_succ', Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hprod_le : Real.sqrt (∑ j, ‖zeroPadComplex x j‖ ^ 2) *
      Real.sqrt (∑ j, ‖zeroPadComplex y j‖ ^ 2) ≤
      ((2 ^ m : ℕ) : ℝ) * (B_x : ℝ) * (B_y : ℝ) := by
    refine (mul_le_mul (l2_zeroPadComplex_le hx) (l2_zeroPadComplex_le hy)
      (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))).trans_eq ?_
    rw [show (Real.sqrt (2 ^ m) * (B_x : ℝ)) * (Real.sqrt (2 ^ m) * (B_y : ℝ)) =
      (Real.sqrt (2 ^ m) * Real.sqrt (2 ^ m)) * (B_x : ℝ) * (B_y : ℝ) by ring,
      Real.mul_self_sqrt (pow_nonneg (by norm_num) m), Nat.cast_pow, Nat.cast_ofNat]
  have h1 : Real.sqrt (∑ j, ‖(cyclicMul (m + 1) w nInv (zeroPadComplex x) (zeroPadComplex y)).eval
      M.complexOracle j - cyclicConv (zeroPadComplex x) (zeroPadComplex y) j‖ ^ 2) ≤
      γ * Real.sqrt (2 ^ (m + 1)) * (Real.sqrt (∑ j, ‖zeroPadComplex x j‖ ^ 2) *
        Real.sqrt (∑ j, ‖zeroPadComplex y j‖ ^ 2)) :=
    hc.trans_eq (by
      dsimp only [γ, ρ]
      ring)
  exact (h1.trans (mul_le_mul_of_nonneg_left hprod_le
    (mul_nonneg hγ (Real.sqrt_nonneg _)))).trans_eq (by
      rw [hsqrt_N]
      ring)

/-- End-to-end `approxPBS` phase and `approxPBSNoiseBound` correctness instantiated with
`floatNegacyclicMul`. -/
theorem floatNegacyclicMul_approxPBS_correct {m q ℓ ℓ_ks n : ℕ} [NeZero q]
    (b_g b_ks B_rgsw B_S B_err B_lweks : ℕ) {u δ_w δ_n : ℝ}
    (M : FloatRealModel u) (ω₀ : ℂ) (hω₀ : ω₀ ^ 2 ^ m = -1) (w : ℕ → ℂ) (nInv : ℂ)
    (hw : ∀ j : ℕ, j < 2 ^ m → ‖w j - ω₀ ^ j‖ ≤ δ_w)
    (hn : ‖nInv - (2 ^ (m + 1) : ℂ)⁻¹‖ ≤ δ_n * ‖(2 ^ (m + 1) : ℂ)⁻¹‖)
    (hB : fftNegacyclicErrorBound m u δ_w δ_n (2 ^ b_g - 1) (q / 2) + 1 / 2 < (B_err : ℝ) + 1)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic ℤ (2 ^ m)) (hS : ∀ i, |S.coeffs i| ≤ (B_S : ℤ))
    (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbk : IsBootstrappingKey b_g (castPoly S) s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks) (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (ct : LWECiphertext n q) (msg : ZMod (2 * 2 ^ m)) (μ_q : ℤ) (tol : ℚ)
    (hct : ct.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * (2 ^ m : ℕ) : ℚ) / q * μ_q - ((msg.val : ℚ) + (k_wrap : ℚ) * (2 * (2 ^ m : ℕ) : ℚ))| ≤
        tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (msg + (δ : ZMod (2 * 2 ^ m))) = f msg) :
    ∃ e_out : ℤ,
      (approxPBS b_g b_ks (floatNegacyclicMul M w nInv) bk ksk f ct).phase
          (binarySecret q s_in) = f msg + (e_out : ZMod q) ∧
      |e_out| ≤ (approxPBSNoiseBound n (2 ^ m) b_g ℓ B_rgsw B_S B_err b_ks ℓ_ks B_lweks : ℕ) := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  exact approxPBS_correct b_g b_ks B_rgsw B_S B_err B_lweks hq_g hq_ks
    (floatNegacyclicMul M w nInv)
    (isApproxNegacyclicMul_floatNegacyclicMul M ω₀ hω₀ w nInv hw hn hB)
    S hS s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk f hf ct msg μ_q tol hct htol hflat

/-- End-to-end `approxPBS` `ZMod.modulusSwitch p` decoding correctness instantiated with
`floatNegacyclicMul`. Derives `NeZero q` directly from `hbudget`. -/
theorem floatNegacyclicMul_approxPBS_decode_correct {m q ℓ ℓ_ks n p : ℕ} [NeZero p]
    (b_g b_ks B_rgsw B_S B_err B_lweks : ℕ) {u δ_w δ_n : ℝ}
    (M : FloatRealModel u) (ω₀ : ℂ) (hω₀ : ω₀ ^ 2 ^ m = -1) (w : ℕ → ℂ) (nInv : ℂ)
    (hw : ∀ j : ℕ, j < 2 ^ m → ‖w j - ω₀ ^ j‖ ≤ δ_w)
    (hn : ‖nInv - (2 ^ (m + 1) : ℂ)⁻¹‖ ≤ δ_n * ‖(2 ^ (m + 1) : ℂ)⁻¹‖)
    (hB : fftNegacyclicErrorBound m u δ_w δ_n (2 ^ b_g - 1) (q / 2) + 1 / 2 < (B_err : ℝ) + 1)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic ℤ (2 ^ m)) (hS : ∀ i, |S.coeffs i| ≤ (B_S : ℤ))
    (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hbk : IsBootstrappingKey b_g (castPoly S) s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks) (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (ct : LWECiphertext n q) (msg : ZMod (2 * 2 ^ m)) (μ_q : ℤ) (tol : ℚ) (outMsg : ZMod p)
    (hct : ct.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * (2 ^ m : ℕ) : ℚ) / q * μ_q - ((msg.val : ℚ) + (k_wrap : ℚ) * (2 * (2 ^ m : ℕ) : ℚ))| ≤
        tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (msg + (δ : ZMod (2 * 2 ^ m))) = f msg)
    (hfm : f msg = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * approxPBSNoiseBound n (2 ^ m) b_g ℓ B_rgsw B_S B_err b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p
      ((approxPBS b_g b_ks (floatNegacyclicMul M w nInv) bk ksk f ct).phase
        (binarySecret q s_in)) = outMsg := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  exact approxPBS_decode_correct b_g b_ks B_rgsw B_S B_err B_lweks hq_g hq_ks
    (floatNegacyclicMul M w nInv)
    (isApproxNegacyclicMul_floatNegacyclicMul M ω₀ hω₀ w nInv hw hn hB)
    S hS s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk f hf ct msg μ_q tol outMsg hct htol
    hflat hfm hbudget

/-! ### 4. Concrete IEEE-754 Parameter and End-to-End PBS Witnesses -/

private theorem wit_pow_one_add_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : (k : ℝ) * x ≤ 1 / 16) :
    (1 + x) ^ k ≤ 1 + (16 / 15 : ℝ) * (k : ℝ) * x := by
  have h1 : (1 + x) ^ k ≤ Real.exp ((k : ℝ) * x) := by
    calc (1 + x) ^ k ≤ (Real.exp x) ^ k :=
          pow_le_pow_left₀ (by linarith) (add_comm x 1 ▸ Real.add_one_le_exp x) k
      _ = Real.exp ((k : ℝ) * x) := by rw [← Real.exp_natCast_mul]
  have h2 : 1 - (k : ℝ) * x ≤ Real.exp (-((k : ℝ) * x)) := by
    linarith [Real.add_one_le_exp (-((k : ℝ) * x))]
  have hpos : 0 < 1 - (k : ℝ) * x := by linarith
  have h3 : Real.exp ((k : ℝ) * x) ≤ (1 - (k : ℝ) * x)⁻¹ := by
    rw [← inv_inv (Real.exp ((k : ℝ) * x)), ← Real.exp_neg]
    exact inv_anti₀ hpos h2
  have h4 : (1 - (k : ℝ) * x)⁻¹ ≤ 1 + (16 / 15 : ℝ) * (k : ℝ) * x := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    have hkx : 0 ≤ (k : ℝ) * x := mul_nonneg (Nat.cast_nonneg k) hx
    nlinarith
  exact h1.trans (h3.trans h4)

private theorem wit_fft_bound_le {m B_x B_y : ℕ} {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1000)
    (hk : (3 * (m + 1) + 2 : ℝ) * (5 * u) ≤ 1 / 16) :
    fftNegacyclicErrorBound m u u 0 B_x B_y ≤
      (2 * (1 + u) * ((16 / 15 : ℝ) * (3 * (m + 1) + 2 : ℝ) * (5 * u)) * Real.sqrt (2 ^ m) + u) *
        ((2 ^ m : ℕ) : ℝ) * (B_x : ℝ) * (B_y : ℝ) := by
  have hsq2 : Real.sqrt 2 ≤ 142 / 100 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  set δ_m := Real.sqrt 2 * u * (2 + u)
  have hdm_le : δ_m ≤ 29 / 10 * u := by
    have h1 := mul_le_mul_of_nonneg_right hsq2 (by positivity : 0 ≤ u * (2 + u))
    nlinarith
  set ρ := (1 + u) * (1 + u) * (1 + δ_m)
  have hρ_le : ρ ≤ 1 + 5 * u := by
    have h1 : (1 + u) * (1 + u) ≤ 1 + 2001 / 1000 * u := by nlinarith
    have h2 := mul_le_mul h1 (show 1 + δ_m ≤ 1 + 29 / 10 * u by linarith)
      (by positivity) (by positivity)
    nlinarith
  have hfac : (1 + 0) * (1 + δ_m) ^ 2 * ρ ^ (3 * (m + 1)) ≤
      (1 + 5 * u) ^ (3 * (m + 1) + 2) := by
    have h1 : (1 + δ_m) ^ 2 ≤ (1 + 5 * u) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : ρ ^ (3 * (m + 1)) ≤ (1 + 5 * u) ^ (3 * (m + 1)) :=
      pow_le_pow_left₀ (by positivity) hρ_le _
    rw [add_zero, one_mul, pow_add, mul_comm ((1 + 5 * u) ^ _)]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hpow : (1 + 5 * u) ^ (3 * (m + 1) + 2) - 1 ≤
      (16 / 15 : ℝ) * (3 * (m + 1) + 2 : ℝ) * (5 * u) := by
    have hcast : ((3 * (m + 1) + 2 : ℕ) : ℝ) = 3 * (m + 1) + 2 := by
      push_cast
      rfl
    have h := wit_pow_one_add_le (by positivity : 0 ≤ 5 * u) (3 * (m + 1) + 2)
      (hcast.symm ▸ hk)
    rw [hcast] at h
    linarith
  have hγ_le : (1 + 0) * (1 + δ_m) ^ 2 * ρ ^ (3 * (m + 1)) - 1 ≤
      (16 / 15 : ℝ) * (3 * (m + 1) + 2 : ℝ) * (5 * u) := by linarith
  dsimp only [fftNegacyclicErrorBound]
  have hstep : 2 * (1 + u) * ((1 + 0) * (1 + δ_m) ^ 2 * ρ ^ (3 * (m + 1)) - 1) *
      Real.sqrt (2 ^ m) ≤
      2 * (1 + u) * ((16 / 15 : ℝ) * (3 * (m + 1) + 2 : ℝ) * (5 * u)) * Real.sqrt (2 ^ m) := by
    have := mul_le_mul_of_nonneg_left hγ_le (by positivity : 0 ≤ 2 * (1 + u))
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have := mul_le_mul_of_nonneg_right (add_le_add hstep (le_rfl : u ≤ u))
    (by positivity : 0 ≤ ((2 ^ m : ℕ) : ℝ) * (B_x : ℝ) * (B_y : ℝ))
  linarith

private theorem wit_pbs_setup :
    let q := 16384
    let s_in : Fin 1 → Bool := ![true]
    let S : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs fun _ => 1
    let a₀ : Fin 4 → Negacyclic (ZMod q) 4 := fun _ => Negacyclic.ofCoeffs ![1, 2, 3, 4]
    let a₁ : Fin 4 → Negacyclic (ZMod q) 4 := fun _ => Negacyclic.ofCoeffs ![5, 6, 7, 8]
    let bk : Fin 1 → RGSWCiphertext 4 q 4 := fun i =>
      rgswEncrypt 4 (castPoly S) (if s_in i then 1 else 0) a₀ a₁ (fun _ => e) (fun _ => e)
    let ksk : LWEKeySwitchKey 4 1 q 4 := ⟨fun j r =>
      ⟨![7], ![7] ⬝ᵥ binarySecret q s_in +
        ((2 ^ (r.val * 4) : ZMod q) * (castPoly (q := q) S).coeffs j + 1)⟩⟩
    let f : ZMod 8 → ZMod q := fun x =>
      if x.val < 4 then -((2 * (q / 3) : ℕ) : ZMod q) else ((2 * (q / 3) : ℕ) : ZMod q)
    let ct : LWECiphertext 1 q := ⟨![2048], ((-2047 : ℤ) : ZMod q)⟩
    (∀ i : Fin 4, |S.coeffs i| ≤ (1 : ℤ)) ∧
    IsBootstrappingKey 4 (castPoly S) s_in bk (fun _ _ => e) (fun _ _ => e) ∧
    (∀ (_ : Fin 1) (_ : Fin 4) (i : Fin 4), |e.coeffs i| ≤ (1 : ℤ)) ∧
    IsLWEKeySwitchKey 4 (binarySecret q s_in) (castPoly S).coeffs ksk (fun _ _ => 1) ∧
    IsNegacyclicLUT 4 q f ∧
    ct.phase (binarySecret q s_in) = ((-4095 : ℤ) : ZMod q) ∧
    (∃ k_wrap : ℤ,
      |(2 * (2 ^ 2 : ℕ) : ℚ) / q * (-4095 : ℤ) -
        (((6 : ZMod 8).val : ℚ) + (k_wrap : ℚ) * (2 * (2 ^ 2 : ℕ) : ℚ))| ≤ (1 / 2 : ℚ)) ∧
    (∀ δ : ℤ, |(δ : ℚ)| ≤ (1 / 2 : ℚ) + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (6 + (δ : ZMod 8)) = f 6) ∧
    f 6 = ((((2 : ZMod 3).val : ℤ) * (q / 3 : ℕ) : ℤ) : ZMod q) := by
  intro q s_in S e a₀ a₁ bk ksk f ct
  refine ⟨fun i => by fin_cases i <;> decide,
    fun i => isRGSW_rgswEncrypt 4 (castPoly S) (if s_in i then 1 else 0) a₀ a₁ _ _,
    fun _ _ _ => by simp [e],
    fun _ _ => by simp [ksk, LWECiphertext.phase],
    fun k => by fin_cases k <;> decide,
    by decide,
    ⟨-1, by norm_num [q, show (6 : ZMod 8).val = 6 by decide]⟩,
    fun δ hδ => ?_,
    by decide⟩
  rw [show BitString.weight s_in = 1 by decide] at hδ
  have hlt2 : |δ| < 2 := by exact_mod_cast (lt_of_le_of_lt hδ (by norm_num) : |(δ : ℚ)| < (2 : ℤ))
  have ⟨h1, h2⟩ := abs_lt.mp hlt2
  have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

-- Witness 1: IEEE-754 binary64 (`u = δ_w = 2 ^ (-53)`, `δ_n = 0`) at `d = 1024` (`m = 10`):
-- exact integer recovery (`B_err = 0`) for `B_x = 63, B_y = 2 ^ 20`, and explicit nonzero error
-- `B_err = 184` for full-range `B_x = 63, B_y = 2 ^ 31` (using `floatNegacyclicMul` directly).
private example {u : ℝ} (hu : u = (2 : ℝ) ^ (-53 : ℤ)) (M : FloatRealModel u)
    (w : ℕ → ℂ) (ω₀ : ℂ) (hω₀ : ω₀ ^ 2 ^ 10 = -1)
    (hw : ∀ j : ℕ, j < 2 ^ 10 → ‖w j - ω₀ ^ j‖ ≤ u) :
    IsApproxNegacyclicMul (2 ^ 10) 63 (2 ^ 20) 0 (floatNegacyclicMul M w (2 ^ 11 : ℂ)⁻¹) ∧
    IsApproxNegacyclicMul (2 ^ 10) 63 (2 ^ 31) 184 (floatNegacyclicMul M w (2 ^ 11 : ℂ)⁻¹) := by
  have hsq : Real.sqrt (2 ^ 10) = 32 := by
    rw [show (2 : ℝ) ^ 10 = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb0 : fftNegacyclicErrorBound 10 u u 0 63 (2 ^ 20) + 1 / 2 < ((0 : ℕ) : ℝ) + 1 := by
    have h := wit_fft_bound_le (m := 10) (B_x := 63) (B_y := 2 ^ 20) (u := u)
      (hu ▸ by positivity) (hu ▸ by norm_num) (hu ▸ by norm_num)
    rw [hsq] at h
    rw [hu] at h ⊢
    linarith [h.trans_lt (by norm_num : _ < (1 / 2 : ℝ))]
  have hb184 : fftNegacyclicErrorBound 10 u u 0 63 (2 ^ 31) + 1 / 2 < (184 : ℝ) + 1 := by
    have h := wit_fft_bound_le (m := 10) (B_x := 63) (B_y := 2 ^ 31) (u := u)
      (hu ▸ by positivity) (hu ▸ by norm_num) (hu ▸ by norm_num)
    rw [hsq] at h
    rw [hu] at h ⊢
    linarith [h.trans_lt (by norm_num : _ < (184 + 1 / 2 : ℝ))]
  exact ⟨isApproxNegacyclicMul_floatNegacyclicMul (δ_n := 0) M ω₀ hω₀ w (2 ^ 11 : ℂ)⁻¹ hw
      (by simp only [sub_self, norm_zero, zero_mul, le_rfl]) hb0,
    isApproxNegacyclicMul_floatNegacyclicMul (δ_n := 0) M ω₀ hω₀ w (2 ^ 11 : ℂ)⁻¹ hw
      (by simp only [sub_self, norm_zero, zero_mul, le_rfl]) hb184⟩

-- Witness 2: IEEE-754 binary32 (`u = δ_w = 2 ^ (-24)`, `δ_n = 0`) at `d = 16` (`m = 4`),
-- `B_x = 3, B_y = 512`, yielding nonzero `B_err = 2` (instantiated with exact `FloatRealModel`
-- and `Cslib.Query.complexRootPowTwo` for closed non-vacuity).
private example :
    let u : ℝ := (2 : ℝ) ^ (-24 : ℤ)
    let M : FloatRealModel u :=
      ⟨(· + ·), (· - ·), (· * ·),
        fun x y => by
          rw [sub_self, abs_zero]
          exact mul_nonneg (by positivity) (abs_nonneg (x + y)),
        fun x y => by
          rw [sub_self, abs_zero]
          exact mul_nonneg (by positivity) (abs_nonneg (x - y)),
        fun x y => by
          rw [sub_self, abs_zero, abs_mul]
          exact mul_nonneg (by positivity) (mul_nonneg (abs_nonneg x) (abs_nonneg y))⟩
    ∃ ω₀ : ℂ, ω₀ ^ 2 ^ 4 = -1 ∧
      IsApproxNegacyclicMul (2 ^ 4) 3 512 2
        (floatNegacyclicMul M (fun j => ω₀ ^ j) (2 ^ 5 : ℂ)⁻¹) := by
  intro u M
  have hω₀ : (Cslib.Query.complexRootPowTwo 4) ^ 2 ^ 4 = -1 :=
    Cslib.Query.complexRootPowTwo_pow_eq_neg_one 4
  have hsq : Real.sqrt (2 ^ 4) = 4 := by
    rw [show (2 : ℝ) ^ 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb : fftNegacyclicErrorBound 4 u u 0 3 512 + 1 / 2 < (2 : ℝ) + 1 := by
    have h := wit_fft_bound_le (m := 4) (B_x := 3) (B_y := 512) (u := u)
      (by positivity) (by norm_num [u]) (by norm_num [u])
    rw [hsq] at h
    linarith [h.trans_lt (by norm_num [u] : _ < (2 + 1 / 2 : ℝ))]
  exact ⟨Cslib.Query.complexRootPowTwo 4, hω₀,
    isApproxNegacyclicMul_floatNegacyclicMul (δ_n := 0) M _ hω₀
      (fun j => Cslib.Query.complexRootPowTwo 4 ^ j) (2 ^ 5 : ℂ)⁻¹
      (fun _ _ => by
        rw [sub_self, norm_zero]
        positivity)
      (by simp only [sub_self, norm_zero, zero_mul, le_rfl]) hb⟩

-- Witness 3: End-to-end `floatNegacyclicMul_approxPBS_decode_correct` at
-- `d = 4` (`m = 2`), `n = 1`, `p = 3`, `q = 16384`, `b_g = ℓ = b_ks = ℓ_ks = 4`, universally
-- quantified over any `(M64, M32, w64, w32, ω₀)` satisfying the binary64 (`u = 2 ^ (-53)`,
-- `B_err = 0`) and binary32 (`u = 2 ^ (-24)`, `B_err = 7`) hypotheses (existence of `ω₀` and
-- exact `FloatRealModel` instances follows from `Cslib.Query.complexRootPowTwo` and Witness 2).
private example {u64 u32 : ℝ} (hu64 : u64 = (2 : ℝ) ^ (-53 : ℤ))
    (hu32 : u32 = (2 : ℝ) ^ (-24 : ℤ))
    (M64 : FloatRealModel u64) (M32 : FloatRealModel u32)
    (w64 w32 : ℕ → ℂ) (ω₀ : ℂ) (hω₀ : ω₀ ^ 2 ^ 2 = -1)
    (hw64 : ∀ j : ℕ, j < 2 ^ 2 → ‖w64 j - ω₀ ^ j‖ ≤ u64)
    (hw32 : ∀ j : ℕ, j < 2 ^ 2 → ‖w32 j - ω₀ ^ j‖ ≤ u32) :
    let q := 16384
    let s_in : Fin 1 → Bool := ![true]
    let S : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs fun _ => 1
    let a₀ : Fin 4 → Negacyclic (ZMod q) 4 := fun _ => Negacyclic.ofCoeffs ![1, 2, 3, 4]
    let a₁ : Fin 4 → Negacyclic (ZMod q) 4 := fun _ => Negacyclic.ofCoeffs ![5, 6, 7, 8]
    let bk : Fin 1 → RGSWCiphertext 4 q 4 := fun i =>
      rgswEncrypt 4 (castPoly S) (if s_in i then 1 else 0) a₀ a₁ (fun _ => e) (fun _ => e)
    let ksk : LWEKeySwitchKey 4 1 q 4 := ⟨fun j r =>
      ⟨![7], ![7] ⬝ᵥ binarySecret q s_in +
        ((2 ^ (r.val * 4) : ZMod q) * (castPoly (q := q) S).coeffs j + 1)⟩⟩
    let f : ZMod 8 → ZMod q := fun x =>
      if x.val < 4 then -((2 * (q / 3) : ℕ) : ZMod q) else ((2 * (q / 3) : ℕ) : ZMod q)
    let ct : LWECiphertext 1 q := ⟨![2048], ((-2047 : ℤ) : ZMod q)⟩
    ZMod.modulusSwitch 3
      ((approxPBS 4 4 (floatNegacyclicMul (m := 2) M64 w64 (2 ^ 3 : ℂ)⁻¹) bk ksk f ct).phase
        (binarySecret q s_in)) = (2 : ZMod 3) ∧
    ZMod.modulusSwitch 3
      ((approxPBS 4 4 (floatNegacyclicMul (m := 2) M32 w32 (2 ^ 3 : ℂ)⁻¹) bk ksk f ct).phase
        (binarySecret q s_in)) = (2 : ZMod 3) := by
  obtain ⟨hS, hbk, he, hksk, hf, hct, htol, hflat, hfm⟩ := wit_pbs_setup
  have hsq : Real.sqrt (2 ^ 2) = 2 := by
    rw [show (2 : ℝ) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb64 : fftNegacyclicErrorBound 2 u64 u64 0 (2 ^ 4 - 1) (16384 / 2) + 1 / 2 <
      ((0 : ℕ) : ℝ) + 1 := by
    have h := wit_fft_bound_le (m := 2) (B_x := 2 ^ 4 - 1) (B_y := 16384 / 2) (u := u64)
      (hu64 ▸ by positivity) (hu64 ▸ by norm_num) (hu64 ▸ by norm_num)
    rw [hsq] at h
    rw [hu64] at h ⊢
    linarith [h.trans_lt (by norm_num : _ < (1 / 2 : ℝ))]
  have hb32 : fftNegacyclicErrorBound 2 u32 u32 0 (2 ^ 4 - 1) (16384 / 2) + 1 / 2 <
      (7 : ℝ) + 1 := by
    have h := wit_fft_bound_le (m := 2) (B_x := 2 ^ 4 - 1) (B_y := 16384 / 2) (u := u32)
      (hu32 ▸ by positivity) (hu32 ▸ by norm_num) (hu32 ▸ by norm_num)
    rw [hsq] at h
    rw [hu32] at h ⊢
    linarith [h.trans_lt (by norm_num : _ < (7 + 1 / 2 : ℝ))]
  have h0 : ‖(2 ^ 3 : ℂ)⁻¹ - (2 ^ (2 + 1) : ℂ)⁻¹‖ ≤ (0 : ℝ) * ‖(2 ^ (2 + 1) : ℂ)⁻¹‖ := by
    simp only [sub_self, norm_zero, zero_mul, le_rfl]
  exact ⟨floatNegacyclicMul_approxPBS_decode_correct (m := 2) (p := 3) 4 4 1 1 0 1
      M64 ω₀ hω₀ w64 (2 ^ 3 : ℂ)⁻¹ hw64 h0 hb64 (by decide) (by decide) _ hS _ _ _ _
      hbk he he _ _ hksk (fun _ _ => by simp) _ hf _ 6 (-4095) (1 / 2) 2 hct htol hflat hfm
      (by decide),
    floatNegacyclicMul_approxPBS_decode_correct (m := 2) (p := 3) 4 4 1 1 7 1
      M32 ω₀ hω₀ w32 (2 ^ 3 : ℂ)⁻¹ hw32 h0 hb32 (by decide) (by decide) _ hS _ _ _ _
      hbk he he _ _ hksk (fun _ _ => by simp) _ hf _ 6 (-4095) (1 / 2) 2 hct htol hflat hfm
      (by decide)⟩

end Cslib.Crypto.RLWE.TFHE
