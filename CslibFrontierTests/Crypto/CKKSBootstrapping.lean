/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.CKKS.BootstrapFFTNoise
import CslibFrontier.Crypto.Computational.RLWE.CKKS.BootstrapVariantsNative
import CslibFrontier.Crypto.Computational.RLWE.CKKS.SparseBootstrap
import Mathlib.Analysis.Real.Pi.Bounds

set_option linter.privateModule false

/-!
# Concrete Non-Vacuity Witnesses for CKKS Diagonal Linear Transforms & Bootstrapping

Exercises `CslibFrontier.Crypto.Computational.RLWE.CKKS` from an external `module`
without `import all`:
1. Concrete `d = 4` (`m = 2`, 2 complex slots) homomorphic `diagLinear` witness applying the
   circulant matrix `![![1, 2], ![2, 1]]` on a noisy encrypted CKKS ciphertext in the no-wrap
   decryption regime (`q = 4096`, `b = 1`, `ℓ = 12`, `B_ksk = 1`, total slot error `≤ 588 < q / 2`),
   verifying `diagLinear_phase_and_error_le` and `diagMatVec_eq_mulVec`.
2. Concrete numeric bounds for `scaledSin` (`q = 1000, k = 3, |m| ≤ 1`: error `≤ 7 * 10⁻⁶`),
   `evalMod_realScalar_error_le` (`r = 2, δ₀ = 10⁻⁶, ε_c2s = ε_eval = 10⁻⁴`: total real-input
   scalar `EvalMod` error `≤ 5 * 10⁻³`), and an asymmetric `3 × 3` `diagMatVec` witness checking
   the cyclic `M j (j + k)` indexing convention.
3. Positive and negative witnesses for the real-only `x_c2s : ℝ` restriction of
   `evalMod_realScalar_error_le`: an explicit real-input instantiation (`q = 1000`, `m = 1 / 2`)
   and a negative witness showing `‖(1000 / (2 * π)) * Complex.sin (2 * π * I / 1000)‖ > 1`
   together with a `d = 4` integer noise polynomial (`e = X`) whose canonical embedding has
   nonzero imaginary part.
4. Closed non-vacuous `m = 2` sparse-secret encapsulated CKKS bootstrapping witness (`K_sp = 1 <
   K_dense = 2`, `q₀ = 2 ^ 80`, `k = 1` saved double-angle level, `r_sp = 17 < 18`, `L_top = 21 <
   22`, decryption error `< 1 / 3` below `‖z j‖ = 1 / 2`) exercising
   `sparseBootstrap_level_saving` and `decrypt_ckksSparseBootstrap_error_le`.
5. Concrete positive and `m = 1` boundary regression witnesses for `slotToCoeffFFT`,
   `coeffToSlotHalfFFT`, `slotToCoeffFFTErrorGame`, and `coeffToSlotHalfFFTErrorGame`, verifying
   the exact `±negacyclicMonomial (2 ^ m / 2)` (`±negacyclicX` at `m = 1`) shifts for both halves
   and the `m = 2` multi-stage shared-diagonal FFT bounds.
6. Concrete active, boundary, and guard-separation witnesses for native sparse-secret, META-BTS,
   and degree-`3`/`5` arcsin-`EvalMod` CKKS bootstrapping (`section BootstrapVariantsNative`).
-/

namespace CslibFrontierTests.Crypto.CKKSBootstrapping

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS

private def witnessS : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]
private def witnessE : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]
private def witnessA : Negacyclic (ZMod 4096) (2 ^ 2) := Negacyclic.ofCoeffs ![3, 5, 7, 11]

/-- Constant integer polynomials `diag₀ = 1` and `diag₁ = 2` encoding the `2 × 2` circulant matrix
`![![1, 2], ![2, 1]]` over `Fin 2`. -/
private def witnessDiagPt : Fin (2 ^ 2 / 2) → Negacyclic ℤ (2 ^ 2)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

private def witnessM : Matrix (Fin (2 ^ 2 / 2)) (Fin (2 ^ 2 / 2)) ℂ :=
  Matrix.of ![![1, 2], ![2, 1]]

private def witnessRotPow : Fin (2 ^ 2 / 2) → KeySwitchKey (2 ^ 2) 4096 12 := fun k =>
  ⟨fun j =>
    let s' := castPoly (q := 4096) witnessS
    ⟨witnessA, witnessA * s' +
      (2 ^ (j.val * 1) : ZMod 4096) • galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s' +
      castPoly (q := 4096) witnessE⟩⟩

/-- Concrete `d = 4` (`m = 2`, 2 complex slots) homomorphic `diagLinear` witness applying the
circulant matrix `![![1, 2], ![2, 1]]` on an encrypted CKKS ciphertext in a no-wrap regime
(`q = 4096`, `b = 1`, `ℓ = 12`, `B_ksk = 1`, row-`ℓ₁` error bound `≤ 588 < 2048 = q / 2`). -/
theorem witness_diagLinear_d4 :
    let hd := pow_ne_zero 2 two_ne_zero
    let msg : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![2, 1, 0, 0]
    let ct := encrypt (castPoly (q := 4096) witnessS) witnessA msg witnessE
    ∃ msg_out err_out : Negacyclic ℤ (2 ^ 2),
      (diagLinear 1 witnessRotPow witnessDiagPt ct).phase (castPoly (q := 4096) witnessS) =
        castPoly (q := 4096) (msg_out + err_out) ∧
      embedInt hd msg_out = witnessM.mulVec (embedInt hd msg) ∧
      ∀ j : Fin (2 ^ 2 / 2),
        ‖embedInt hd err_out j‖ ≤ 3 * (4 + 4 * 12 * 4 * 1 * 1) ∧
          (3 * (4 + 4 * 12 * 4 * 1 * 1) : ℝ) < (4096 : ℝ) / 2 := by
  dsimp only
  have he_bd : ∀ i : Fin (2 ^ 2), |witnessE.coeffs i| ≤ (1 : ℕ) := fun i => by
    fin_cases i <;> decide
  have hrk : ∀ k : Fin (2 ^ 2 / 2),
      IsKSK 1 (castPoly (q := 4096) witnessS)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := 4096) witnessS))
        (witnessRotPow k) (fun _ => witnessE) := fun k j => by
    simp only [witnessRotPow, Ciphertext.phase]
    ring
  have hM : ∀ j k : Fin (2 ^ 2 / 2),
      embedInt (pow_ne_zero 2 two_ne_zero) (witnessDiagPt k) j = witnessM j (j + k) := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [witnessDiagPt, witnessM, map_ofNat]
  have hBerr : ∀ j : Fin (2 ^ 2 / 2),
      ‖embedInt (pow_ne_zero 2 two_ne_zero) witnessE j‖ ≤ (4 : ℝ) := fun j => by
    have h := norm_embedInt_le (pow_ne_zero 2 two_ne_zero) witnessE (B := 1)
      (fun i => by exact_mod_cast he_bd i) j
    norm_num at h ⊢
    exact h
  obtain ⟨hph, hemb, herr⟩ := diagLinear_phase_and_error_le (m := 2) (q := 4096)
    1 12 1 (by decide) (castPoly (q := 4096) witnessS) witnessRotPow (fun _ _ => witnessE) hrk
    (fun _ _ i => he_bd i) witnessDiagPt witnessM hM
    (encrypt (castPoly (q := 4096) witnessS) witnessA (Negacyclic.ofCoeffs ![2, 1, 0, 0])
      witnessE) (Negacyclic.ofCoeffs ![2, 1, 0, 0]) witnessE
    (phase_encrypt _ _ _ _) hBerr
  refine ⟨_, _, hph, hemb, fun j => ⟨(herr j).trans ?_, by norm_num⟩⟩
  have hrow : ∑ i : Fin (2 ^ 2 / 2), ‖witnessM j i‖ = (3 : ℝ) := by
    change ∑ i : Fin 2, ‖witnessM j i‖ = 3
    rw [Fin.sum_univ_two]
    fin_cases j <;> simp [witnessM] <;> norm_num
  rw [hrow]
  norm_num

/-- Concrete numeric bounds for CKKS homomorphic-sine modular reduction (`q = 1000, k = 3, |m| ≤ 1`)
and `EvalMod` error (`r = 2, δ₀ = 10⁻⁶, ε_c2s = ε_eval = 10⁻⁴`) plus an asymmetric `3 × 3`
`diagMatVec` witness checking the cyclic `M j (j + k)` indexing convention. -/
theorem witness_ckks_bootstrap_numeric :
    (∀ m : ℝ, |m| ≤ 1 → |scaledSin 1000 (m + (3 : ℤ) * 1000) - m| ≤ 7 / 10 ^ 6) ∧
    (∀ (m x_c2s y₀ : ℝ) (out_eval : ℂ),
      |m| ≤ 1 →
      |x_c2s - (m + (3 : ℤ) * 1000)| ≤ 1 / 10 ^ 4 →
      |y₀ - Real.cos ((2 * Real.pi * x_c2s / 1000 - Real.pi / 2) / 2 ^ 2)| ≤ 1 / 10 ^ 6 →
      ‖out_eval - (((1000 / (2 * Real.pi)) * doubleAngleStep^[2] y₀ : ℝ) : ℂ)‖ ≤ 1 / 10 ^ 4 →
      ‖out_eval - (m : ℂ)‖ ≤ 5 / 10 ^ 3) ∧
    (let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 2, 3], ![4, 5, 6], ![7, 8, 0]]
     let v : Fin 3 → ℂ := ![1, -1, 2]
     M.mulVec v = diagMatVec M v ∧ diagMatVec M v = ![5, 11, -1]) := by
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_lo : 3 < Real.pi := Real.pi_gt_three
  have hpi_sq : Real.pi ^ 2 < 3.15 ^ 2 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hterm1 : 2 * Real.pi ^ 2 / (3 * (1000 : ℝ) ^ 2) ≤ 7 / 10 ^ 6 := by
    norm_num at hpi_sq ⊢
    linarith
  refine ⟨fun m hm => ?_, fun m x_c2s y₀ out_eval hm hc2s hy heval => ?_, ?_⟩
  · have happrox := scaled_sine_mod_approx_le (by norm_num : (1000 : ℝ) ≠ 0)
      (m + (3 : ℤ) * 1000) 3
    rw [show m + ((3 : ℤ) : ℝ) * 1000 - ((3 : ℤ) : ℝ) * 1000 = m by ring] at happrox
    have hpow : |m| ^ 3 ≤ 1 :=
      (pow_le_pow_left₀ (abs_nonneg m) hm 3).trans_eq (by norm_num)
    calc |scaledSin 1000 (m + (3 : ℤ) * 1000) - m|
        ≤ (2 * Real.pi ^ 2 / (3 * (1000 : ℝ) ^ 2)) * |m| ^ 3 := happrox
      _ ≤ (2 * Real.pi ^ 2 / (3 * (1000 : ℝ) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 7 / 10 ^ 6 := by linarith
  · have hcomb := evalMod_realScalar_error_le (q := 1000) (m := m) (ε := 1)
      (x := m + (3 : ℤ) * 1000) (x_c2s := x_c2s) (ε_c2s := 1 / 10 ^ 4)
      (y₀ := y₀) (δ₀ := 1 / 10 ^ 6) (ε_eval := 1 / 10 ^ 4)
      (k := 3) (r := 2) (out_eval := out_eval)
      (by norm_num) rfl hm hc2s hy (fun _ => by norm_num) heval
    have hdiv : 1000 / (2 * Real.pi) ≤ 1000 / 6 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    norm_num at hterm1 hdiv ⊢
    linarith
  · refine ⟨diagMatVec_eq_mulVec _ _, ?_⟩
    rw [← diagMatVec_eq_mulVec]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- Positive concrete witness instantiating `evalMod_realScalar_error_le` with explicit nonzero
real scalars (`q = 1000`, `m = 1 / 2`, `k = 3`, `r = 2`) and a complex output carrying nonzero
imaginary evaluation error. -/
example :
    let x : ℝ := 1 / 2 + (3 : ℤ) * 1000
    let x_c2s : ℝ := x + 1 / 10 ^ 4
    let y₀ : ℝ := Real.cos ((2 * Real.pi * x_c2s / 1000 - Real.pi / 2) / 2 ^ 2) + 1 / 10 ^ 6
    let out_eval : ℂ := (((1000 / (2 * Real.pi)) * doubleAngleStep^[2] y₀ : ℝ) : ℂ) +
      ((1 / 10 ^ 4 : ℝ) : ℂ) * Complex.I
    ‖out_eval - ((1 / 2 : ℝ) : ℂ)‖ ≤ 5 / 10 ^ 3 := by
  intro x x_c2s y₀ out_eval
  refine witness_ckks_bootstrap_numeric.2.1 (1 / 2) x_c2s y₀ out_eval (by norm_num)
    (by simp only [x_c2s, x, add_sub_cancel_left]; norm_num)
    (by simp only [y₀, add_sub_cancel_left]; norm_num) ?_
  simp only [out_eval, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one]
  norm_num

/-- Negative boundary witness for the real-only `x_c2s : ℝ` restriction of
`evalMod_realScalar_error_le`: at `q = 1000`, `m = 0`, `k = 0`, and purely imaginary slot
perturbation `z_c2s = I` (`‖z_c2s - 0‖ = 1`), exact complex scaled sine has norm
`(1000 / (2 * π)) * Real.sinh (2 * π / 1000) > 1`, strictly violating the real `1`-Lipschitz
error term `1`. -/
example :
    1 < ‖((1000 : ℂ) / (2 * (Real.pi : ℂ))) *
      Complex.sin (2 * (Real.pi : ℂ) * Complex.I / 1000)‖ := by
  set u : ℝ := 2 * Real.pi / 1000
  have hu : 0 < u := by positivity
  have harg : (2 * (Real.pi : ℂ) * Complex.I / 1000) = (u : ℂ) * Complex.I := by
    simp only [u, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hcoeff : ((1000 : ℂ) / (2 * (Real.pi : ℂ))) = ((u⁻¹ : ℝ) : ℂ) := by
    simp only [u, inv_div, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hsinh_gt : u < Real.sinh u := by
    set y : ℝ := 1 + u + u ^ 2 / 2
    have hy_pos : 0 < y := by positivity
    have hy_le : y ≤ Real.exp u := by
      have hsum := Real.sum_le_exp_of_nonneg hu.le 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_ofNat] at hsum
      exact hsum
    have hinv : Real.exp (-u) ≤ y⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hy_pos hy_le
    have hy_gap : 2 * u < y - y⁻¹ := by
      have hmul : 2 * u * y < y * y - 1 := by
        have : y * y - 1 - 2 * u * y = u ^ 4 / 4 := by dsimp only [y]; ring
        nlinarith [pow_pos hu 4]
      have hdiv := (lt_div_iff₀ hy_pos).mpr hmul
      have heq : (y * y - 1) / y = y - y⁻¹ := by field_simp [hy_pos.ne']
      linarith
    rw [Real.sinh_eq]
    linarith
  rw [harg, hcoeff, Complex.sin_mul_I, ← Complex.ofReal_sinh, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), abs_of_pos (hu.trans hsinh_gt)]
  rwa [inv_mul_eq_div, one_lt_div hu]

/-- Complex-slot witness at `d = 4` (`m = 2`): the integer noise polynomial `e = X` embeds via
`embedInt` to `root 4 0`, whose `4`-th power is `-1`, so its imaginary part is nonzero and CKKS
slots cannot in general be passed directly as `x_c2s : ℝ`. -/
example :
    (embedInt (pow_ne_zero 2 two_ne_zero)
      (Negacyclic.ofCoeffs ![0, 1, 0, 0]) ⟨0, by decide⟩).im ≠ 0 := by
  have hemb : embedInt (pow_ne_zero 2 two_ne_zero)
      (Negacyclic.ofCoeffs ![0, 1, 0, 0]) ⟨0, by decide⟩ = root (2 ^ 2) ⟨0, by decide⟩ := by
    rw [embedInt_apply, canonicalEmbed_apply]
    change ∑ k : Fin 4, _ = _
    rw [Fin.sum_univ_four]
    simp only [Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, zero_mul, one_mul,
      zero_add, add_zero, Fin.val_one, pow_one]
  rw [hemb]
  intro him
  set ζ : ℂ := root (2 ^ 2) ⟨0, by decide⟩
  have hreal : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp only [Complex.ofReal_im, him])
  have hpow : (ζ.re : ℝ) ^ 4 = -1 := by
    have h4 : ζ ^ 4 = -1 := root_pow_d (pow_ne_zero 2 two_ne_zero) ⟨0, by decide⟩
    rw [hreal, ← Complex.ofReal_pow] at h4
    exact_mod_cast h4
  nlinarith [sq_nonneg (ζ.re ^ 2)]

section SparseBootstrapWitnesses

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.ForMathlib.Polynomial.Chebyshev
  Polynomial.Chebyshev

private noncomputable def spWitC (α β : ℝ) : Fin (2 ^ (1 + 1)) → ℝ :=
  ![1 - β ^ 2 / 2 - α ^ 2 / 4, -α * β, -α ^ 2 / 4, 0]

private theorem spWit_cheb (α β B : ℝ) (r : ℕ) (hα : 0 ≤ α) (hβ : β ≤ 0)
    (hsum : α - β ≤ 1 / (2 : ℝ) ^ 12)
    (hang : ∀ y, (2 * Real.pi * (B * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) / 2 ^ r =
      α * y + β) (y : ℝ) (hy : |y| ≤ 1) :
    |chebSum (spWitC α β) y -
      Real.cos ((2 * Real.pi * (B * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
      1 / (2 : ℝ) ^ 52 := by
  have hθ : |α * y + β| ≤ 1 / (2 : ℝ) ^ 12 := (abs_add_le _ _).trans (by
    rw [abs_mul, abs_of_nonneg hα, abs_of_nonpos hβ]
    nlinarith [mul_le_mul_of_nonneg_left hy hα])
  rw [hang y, show chebSum (spWitC α β) y = 1 - (α * y + β) ^ 2 / 2 by
    simp [chebSum, Fin.sum_univ_four, spWitC, T_zero, T_one, T_two]; ring, abs_sub_comm]
  linarith [Real.cos_bound (hθ.trans (by norm_num)), pow_le_pow_left₀ (abs_nonneg _) hθ 4]

private theorem spWit_err_lt (P : LeveledParams 2) (hb : P.b = 1) (hks : P.kskBound = 1)
    (hs : P.secretBound = 1) (hΔ : ∀ k, P.Δ k = (2 : ℝ) ^ 180)
    (hlen : ∀ k, P.ksLen k = 220 + 180 * k)
    (hrat : ∀ k, (P.q k : ℝ) / (P.q (k + 1) : ℝ) = 1 / (2 : ℝ) ^ 180) :
    ckksSparseBootstrapErr P 1 1 17 1 (2 ^ 80) (2 ^ 68) ⟨1, 80, 1⟩ ⟨1, P.ksLen 21, 1⟩
      ⟨1, P.ksLen 21, 1⟩ ⟨1, P.ksLen 1, 1⟩
      (spWitC (7 / 2 ^ 18 * Real.pi) (-(1 / 2 ^ 18) * Real.pi)) (7 * (2 : ℝ) ^ 78)
      ((2 : ℝ) ^ 140) 10 10 (1 / (2 : ℝ) ^ 52) < (2 : ℝ) ^ 205 := by
  let c := spWitC (7 / 2 ^ 18 * Real.pi) (-(1 / 2 ^ 18) * Real.pi)
  have hc (i : Fin 4) : |c i| ≤ 2 := by
    fin_cases i <;> simp only [c, spWitC, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_le] <;>
      constructor <;> nlinarith [Real.pi_pos, Real.pi_lt_four]
  let E₀ := ckksChebBSGSErr P 1 1 18 (2 * (2 * 10 * (4 * (7 * (2 : ℝ) ^ 78)) + (|P.Δ 21 /
    (4 * (7 * (2 : ℝ) ^ 78))| * 2 + 20) * (16 * (P.ksLen 21 : ℝ))) + 16 * (P.ksLen 21 : ℝ)) c +
    P.Δ 18 * (1 / (2 : ℝ) ^ 52)
  have hbsgs : (2 : ℝ) ^ 120 ≤ E₀ ∧ E₀ ≤ (2 : ℝ) ^ 129 := by
    simp only [E₀, ckksChebBSGSErr, bsgsRecErr, linCombErr, babyTableErr, giantHeadErr, dropErr,
      mulRescaleErr, rescaleNoise, chebQuot, chebRem, hrat, hΔ, hlen, hb, hks, hs,
      Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reducePow,
      Nat.reduceAdd, Nat.reduceSub, ↓reduceDIte]
    norm_num
    exact ⟨by linarith [abs_nonneg (c 0), abs_nonneg (c 1 - c 3), abs_nonneg (c 2),
      abs_nonneg (c 3)], by linarith [hc 0, hc 1, hc 2, hc 3, abs_sub (c 1) (c 3)]⟩
  have hda : doubleAngleErr P 17 1 E₀ ≤ (17 / 4 : ℝ) ^ 17 * (2 : ℝ) ^ 129 :=
    (doubleAngleErr_le_pow_mul P (α := 17 / 4) (E_max := (2 : ℝ) ^ 170) (by norm_num) 17 1
      ((by norm_num : (0 : ℝ) ≤ 2 ^ 120).trans hbsgs.1) (by linarith) fun k hk x hx₀ hx₁ => by
        simp only [mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, hrat, hΔ, hlen, hb, hks, hs,
          Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.reducePow, Nat.reduceSub]
        have : (k : ℝ) ≤ 17 := by exact_mod_cast hk.le
        constructor <;> nlinarith [hbsgs.1.trans hx₀, sq_nonneg x]).trans
      (mul_le_mul_of_nonneg_left hbsgs.2 (by positivity))
  let sc := (2 : ℝ) ^ 140 * ((2 ^ 80 : ℕ) / (2 * Real.pi)) / (2 : ℝ) ^ 180
  have hsc_abs : |sc| ≤ (2 : ℝ) ^ 40 / 6 := (abs_of_pos (by positivity : 0 < sc)).le.trans (by
    have := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 ^ 80) (by norm_num)
      (by linarith [Real.pi_gt_three] : (6 : ℝ) ≤ 2 * Real.pi)
    simp only [sc, Nat.cast_pow, Nat.cast_ofNat] at this ⊢; linarith)
  have hprod := (mul_le_mul_of_nonneg_left hda (by positivity : 0 ≤ sc)).trans
    (mul_le_mul_of_nonneg_right (le_of_abs_le hsc_abs) (by positivity))
  simp only [E₀, sc, c, ckksSparseBootstrapErr, ckksBootstrapErr, sparseEncapNoise, hΔ, hlen,
    Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv, Nat.cast_one,
    Nat.cast_ofNat] at hda hprod hsc_abs ⊢
  linarith [show Real.pi ^ 2 < 16 by nlinarith [Real.pi_pos, Real.pi_lt_four]]

/-- Closed non-vacuous `m = 2` (`d = 4, h = 2` slots) sparse-secret bootstrap witness with dense
ternary `s_dense = ![1, -1, 1, -1]` (`‖s_dense‖₁ = 4, K_dense = 2`), sparse
`s_sparse = Negacyclic.negacyclicX` (`‖s_sparse‖₁ = 1, K_sp = 1 < 2`), nonzero masks and errors,
saving `k = 1` double-angle level (`r_sp = 17 < 18`, `L_top = 21 < 22`), and achieving decryption
error `< 1 / 3` (below `‖z j‖ = 1 / 2`). -/
example :
    ∃ P : LeveledParams 2,
      let q₀ : ℕ := 2 ^ 80
      let ksD2s : KeySwitchSpec := ⟨1, 80, 1⟩
      let ksS2d : KeySwitchSpec := ⟨1, P.ksLen 21, 1⟩
      let ksC2s : KeySwitchSpec := ⟨1, P.ksLen 21, 1⟩
      let ksS2c : KeySwitchSpec := ⟨1, P.ksLen 1, 1⟩
      let s_dense : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, -1, 1, -1]
      let s_sparse : Negacyclic ℤ (2 ^ 2) := Negacyclic.negacyclicX
      let e_err : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]
      let a (q : ℕ) : Negacyclic (ZMod q) (2 ^ 2) := Negacyclic.ofCoeffs ![3, 5, 7, 11]
      let mkKsk (q ℓ : ℕ) (s tgt : Negacyclic (ZMod q) (2 ^ 2)) : KeySwitchKey (2 ^ 2) q ℓ :=
        kskEncrypt 1 s tgt (fun _ => a q) (fun _ => e_err)
      let ek : SparseEncapKeys 2 q₀ (P.q 21) ksD2s ksS2d :=
        ⟨mkKsk q₀ 80 (castPoly s_sparse) (castPoly s_dense),
         mkKsk (P.q 21) (P.ksLen 21) (castPoly s_dense) (castPoly s_sparse)⟩
      let keys : BootstrapKeys P 21 1 ksC2s ksS2c :=
        ⟨fun k => mkKsk (P.q k) (P.ksLen k) (castPoly s_dense) (castPoly s_dense ^ 2),
         fun k => mkKsk (P.q 21) (P.ksLen 21) (castPoly s_dense)
          (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly s_dense)),
         mkKsk (P.q 21) (P.ksLen 21) (castPoly s_dense)
          (galoisAutomorph 7 (odd_two_mul_sub_one (pow_ne_zero 2 two_ne_zero)) (castPoly s_dense)),
         fun k => mkKsk (P.q 1) (P.ksLen 1) (castPoly s_dense)
          (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly s_dense))⟩
      let B_sp : ℝ := 7 * (2 : ℝ) ^ 78
      let diags : BootstrapDiags 2 :=
        ⟨fun hi k => encode (by decide) (P.Δ 21 / (4 * B_sp)) fun j =>
          (slotToCoeffMat 2 hi).conjTranspose j (j + k),
         fun hi k => encode (by decide) ((2 : ℝ) ^ 140 * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 1)
          fun j => slotToCoeffMat 2 hi j (j + k)⟩
      let z : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)
      let ct_in := encrypt (castPoly (q := q₀) s_dense) (a q₀)
        (encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z) e_err
      (((1 + 1) / 2 : ℕ) < (4 * 1 + 1) / 2) ∧ q₀ < P.q 1 ∧
        (1 + (18 - 1) + 1 + 1 + 1 < 1 + 18 + 1 + 1 + 1) ∧
        (∃ c_sp : Fin (2 ^ (1 + 1)) → ℝ, ∀ y : ℝ, |y| ≤ 1 →
          |chebSum c_sp y - Real.cos ((2 * Real.pi * (B_sp * y) / (q₀ : ℝ) - Real.pi / 2) /
            2 ^ (18 - 1))| ≤ 1 / (2 : ℝ) ^ 52) ∧
        ∀ j, ‖decrypt (pow_ne_zero 2 two_ne_zero) ((2 : ℝ) ^ 140 * (2 : ℝ) ^ 67)
          (castPoly (q := P.q 1) s_dense)
          (ckksSparseBootstrap (r := 17) P ek keys diags
            (spWitC (7 / 2 ^ 18 * Real.pi) (-(1 / 2 ^ 18) * Real.pi)) ct_in) j - z j‖ <
          1 / 3 := by
  have hrat k : ((2 ^ (220 + 180 * k) : ℕ) : ℝ) / ((2 ^ (220 + 180 * (k + 1)) : ℕ) : ℝ) =
      1 / (2 : ℝ) ^ 180 := by rw [mul_add, mul_one, ← add_assoc, pow_add 2 _ 180, Nat.cast_mul,
    div_mul_eq_div_div, div_self (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨P, hb, hks, hsec, hq, hΔ, hlen, hratP⟩ : ∃ P : LeveledParams 2, P.b = 1 ∧
      P.kskBound = 1 ∧ P.secretBound = 1 ∧ (∀ k, P.q k = 2 ^ (220 + 180 * k)) ∧
      (∀ k, P.Δ k = (2 : ℝ) ^ 180) ∧ (∀ k, P.ksLen k = 220 + 180 * k) ∧
      (∀ k, (P.q k : ℝ) / (P.q (k + 1) : ℝ) = 1 / (2 : ℝ) ^ 180) :=
    ⟨⟨fun k => 2 ^ (220 + 180 * k), fun _ => by positivity, fun _ => (2 : ℝ) ^ 180,
      fun _ => by positivity, fun k => by rw [hrat k, sq, ← mul_assoc, one_div_mul_cancel
        (by positivity), one_mul], 1, fun k => 220 + 180 * k, fun _ => by simp, 1, 1, 4⟩,
      rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, hrat⟩
  refine ⟨P, ?_⟩
  intro q₀ ksD2s ksS2d ksC2s ksS2c s_dense s_sparse e_err a mkKsk ek keys B_sp diags z ct_in
  have he i : |e_err.coeffs i| ≤ (1 : ℕ) := by fin_cases i <;> decide
  have hge k : P.q k ≤ 2 ^ (P.ksLen k * 1) := by simpa only [hb] using P.q_le_gadget k
  have hf q ℓ s t : ∃ e, IsKSK 1 s t (mkKsk q ℓ s t) e ∧ ∀ j i, |(e j).coeffs i| ≤ (1 : ℕ) :=
    ⟨_, isKSK_kskEncrypt 1 s t (fun _ : Fin ℓ => a q) (fun _ => e_err), fun _ => he⟩
  have hek : ValidSparseEncapKeys 1 s_dense s_sparse ek :=
    ⟨by decide, by norm_num [q₀, ksD2s], hf _ _ _ _, hge 21, hf _ _ _ _⟩
  have hkeys : ValidBootstrapKeys s_dense keys :=
    ⟨⟨hsec ▸ by decide, fun _ => by simpa only [hb, hks] using hf _ _ _ _⟩,
      ⟨hge 21, fun _ => hf _ _ _ _⟩, ⟨hge 21, hf _ _ _ _⟩, ⟨hge 1, fun _ => hf _ _ _ _⟩⟩
  have hdiags : ValidBootstrapDiags (P.Δ 21 / (4 * B_sp))
      ((2 : ℝ) ^ 140 * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 1) 10 10 diags := by
    constructor <;> exact fun _ j _ => (norm_embedInt_encode_sub_le (by decide) _ _ j).trans
      (by norm_num)
  let v_in := encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z + e_err
  have hz j := (norm_embedInt_encode_add_sub_le_of_coeff_le (by decide) ((2 : ℝ) ^ 67) (B := 1) z
    e_err (fun i => by exact_mod_cast he i) j).trans (by norm_num : _ ≤ (6 : ℝ))
  have hvin i : |v_in.coeffs i| ≤ (2 ^ 68 : ℕ) := by
    exact_mod_cast abs_coeffs_int_le_of_embedInt (by decide) v_in (B := (2 : ℝ) ^ 68) (fun j =>
      (norm_le_norm_sub_add _ _).trans ((add_le_add (hz j) (le_of_eq <| by
        rw [norm_mul, show ‖z j‖ = 1 / 2 by fin_cases j <;> simp [z]])).trans (by norm_num))) i
  have ⟨hBv, hK⟩ : 2 * (2 ^ 68 + sparseEncapNoise 2 ksD2s) < q₀ ∧
      ((2 ^ 68 + (sparseEncapNoise 2 ksD2s + sparseEncapNoise 2 ksS2d) : ℕ) : ℝ) +
        (q₀ : ℝ) * (((1 + 1) / 2 : ℕ) : ℝ) ≤ B_sp := by
    constructor <;> norm_num [sparseEncapNoise, q₀, ksD2s, ksS2d, B_sp, hlen]
  obtain ⟨c_sp, _, _, hsave, _, _⟩ := sparseBootstrap_level_saving (b := 1) (s := 1) (r := 18)
    (k := 1) (ℓ_out := 1) (B_v := 2 ^ 68) (h_sp := 1) (by omega) hBv P s_dense s_sparse ek hek
    keys hkeys diags _ (B_range_dense := 2 ^ 82) (B_range_sp := B_sp) (Δ_out := 2 ^ 140)
    (by norm_num [B_sp]) (by norm_num [B_sp, q₀]) (by positivity) hK hdiags
    (spWit_cheb (1 / 2 ^ 15 * Real.pi) (-(1 / 2 ^ 19) * Real.pi) (2 ^ 82) 18 (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_lt_four])
      fun _ => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (by ring : _))
    ct_in v_in hvin (phase_encrypt _ _ _ _)
  have hE := spWit_err_lt P hb hks hsec hΔ hlen hratP
  have hq₁ : (2 : ℝ) ^ 212 < P.q 1 := by
    exact_mod_cast (hq 1).symm ▸ Nat.pow_lt_pow_right (m := 212) (by decide) (by decide)
  have hnf : ((2 : ℝ) ^ 140 * ((2 ^ 2 : ℕ) * (2 ^ 68 : ℕ)) + 2 ^ 205 < 2 ^ 212 / 2) ∧
      ((6 : ℝ) / 2 ^ 67 + 2 ^ 205 / (2 ^ 140 * 2 ^ 67) < 1 / 3) := by norm_num
  refine ⟨by decide, by exact_mod_cast (by norm_num : (2 : ℝ) ^ 80 < 2 ^ 212).trans hq₁,
    by omega, ⟨c_sp, hsave⟩, fun j => (decrypt_ckksSparseBootstrap_error_le (b := 1) (s := 1)
      (r := 17) (ℓ_out := 1) (B_v := 2 ^ 68) (h_sp := 1) hBv P s_dense s_sparse ek hek keys hkeys
      diags _ (by norm_num [B_sp]) (by positivity) (by positivity) hK hdiags
      (spWit_cheb (7 / 2 ^ 18 * Real.pi) (-(1 / 2 ^ 18) * Real.pi) B_sp 17 (by positivity)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_lt_four])
        fun _ => by simpa only [B_sp, Nat.cast_pow, Nat.cast_ofNat] using (by ring : _))
      ct_in v_in z hvin (phase_encrypt _ _ _ _) hz (by linarith [hnf.1, hq₁]) j).trans_lt
    (by linarith [hnf.2, div_lt_div_of_pos_right hE (by positivity : 0 < (2 : ℝ) ^ 140 * 2 ^ 67)])⟩

end SparseBootstrapWitnesses

section BootstrapFFTRegressionWitnesses

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS

/-- Boundary `m = 1` (`d = 2, q = 257`) regression witness for `slotToCoeffFFT`: the upper-half
branch multiplies by `negacyclicX`, combining `v16 = 16` and `v16 = 16` into phase
`castPoly (ofCoeffs ![16, 16])` (with `X`-coefficient `16 ≠ 0`, strictly distinct from
`castPoly (ofCoeffs ![32, 0])`), and satisfies `slotToCoeffFFT_phase_and_error_le`. -/
example (b : ℕ) (rotPow : Fin (2 ^ 1 / 2) → KeySwitchKey 2 257 9)
    (diagPt : Fin (1 - 1) → Fin (2 ^ 1 / 2) → Negacyclic ℤ 2) :
    let s : Negacyclic (ZMod 257) 2 := 0
    let v16 : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![16, 0]
    let ct16 : Ciphertext 2 257 := ⟨0, castPoly v16⟩
    let ctOut := slotToCoeffFFT (m := 1) b rotPow diagPt ct16 ct16
    ctOut.phase s = castPoly (Negacyclic.ofCoeffs ![16, 16]) ∧
    (ctOut.phase s).coeffs ⟨1, by decide⟩ = 16 ∧
    ctOut.phase s ≠ castPoly (Negacyclic.ofCoeffs ![32, 0]) ∧
    (∃ v_out : Negacyclic ℤ 2,
      ctOut.phase s = castPoly v_out ∧
      ∀ j : Fin (2 ^ 1 / 2),
        ‖embedInt (pow_ne_zero 1 two_ne_zero) v_out j -
            (16 : ℂ) * ((slotToCoeffMat 1 false).mulVec (fun _ => 1) +
              (slotToCoeffMat 1 true).mulVec (fun _ => 1)) j‖ ≤ 0) := by
  intro s v16 ct16 ctOut
  have hph : ctOut.phase s = castPoly (Negacyclic.ofCoeffs ![16, 16]) := by
    have hu : fftStageEval b rotPow (List.finRange (1 - 1)).reverse diagPt ct16 = ct16 := rfl
    change (slotToCoeffFFT (m := 1) b rotPow diagPt ct16 ct16).phase s = _
    unfold slotToCoeffFFT
    dsimp only
    rw [hu, materializeCiphertext_eq, Ciphertext.phase_add, Ciphertext.phase_mulConst]
    ext i
    fin_cases i <;> decide
  have hne : ctOut.phase s ≠ castPoly (Negacyclic.ofCoeffs ![32, 0]) := by
    rw [hph]
    intro heq
    have h1 := congrArg (fun p : Negacyclic (ZMod 257) 2 => p.coeffs ⟨1, by decide⟩) heq
    exact absurd h1 (by decide)
  have hv16_eq : v16 = (16 : Negacyclic ℤ 2) := by
    ext i
    fin_cases i <;> decide
  have hbd := slotToCoeffFFT_phase_and_error_le (m := 1) (q := 257) ⟨b, 9, 0⟩ s rotPow
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun st => st.elim0) diagPt
    (Δ_in := 16) (Δ_d := 1) (B_lo := 1) (B_hi := 1) (E_lo := 0) (E_hi := 0) (ε_diag := 0)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun st => st.elim0) ct16 ct16 v16 v16 (fun _ => 1) (fun _ => 1)
    (by simp [ct16, s, Ciphertext.phase]) (by simp [ct16, s, Ciphertext.phase])
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun j => by
      rw [hv16_eq]
      simp [map_ofNat])
    (fun j => by
      rw [hv16_eq]
      simp [map_ofNat])
  refine ⟨hph, ?_, hne, ?_⟩
  · rw [hph]
    decide
  · simpa [ctOut, fftStageErr] using hbd

private theorem m1_zeroConj_phase (p : Negacyclic ℤ 2) :
    (conjugate (pow_ne_zero 1 two_ne_zero) 1 9 (⟨fun _ => ⟨0, 0⟩⟩ : KeySwitchKey 2 257 9)
        ⟨0, castPoly p⟩).phase 0 =
      castPoly (galoisAutomorph 3 (odd_two_mul_sub_one (pow_ne_zero 1 two_ne_zero)) p) := by
  obtain ⟨hks_ph, _⟩ := phase_automorphKeySwitch_noise_le 1 9 0 (by decide) 3
    (odd_two_mul_sub_one (pow_ne_zero 1 two_ne_zero)) (0 : Negacyclic (ZMod 257) 2)
    ⟨fun _ => ⟨0, 0⟩⟩ (fun _ => 0) (fun _ => by simp [Ciphertext.phase]) (fun _ _ => by simp)
    ⟨0, castPoly p⟩
  have hph0 : (⟨0, castPoly p⟩ : Ciphertext 2 257).phase 0 = castPoly p := by
    simp [Ciphertext.phase]
  change (automorphKeySwitch 1 9 3 _ ⟨fun _ => ⟨0, 0⟩⟩ ⟨0, castPoly p⟩).phase 0 = _
  rw [hks_ph, hph0, ← mapPoly_galoisAutomorph (Int.castRingHom (ZMod 257)), ← castPoly]
  simp

/-- Boundary `m = 1` (`d = 2, q = 257`) lower-half regression witness for `coeffToSlotHalfFFT`:
under a valid zero-noise conjugation key for `s = 0`, `hi = false` recovers `2 * c₀` for every
`c₀, c₁ : ℤ`. -/
example (rotPow : Fin (2 ^ 1 / 2) → KeySwitchKey 2 257 9)
    (diagPt : Fin (1 - 1) → Fin (2 ^ 1 / 2) → Negacyclic ℤ 2) :
    let ks : KeySwitchSpec := ⟨1, 9, 0⟩
    let s : Negacyclic (ZMod 257) 2 := 0
    let ck : KeySwitchKey 2 257 9 := ⟨fun _ => ⟨0, 0⟩⟩
    ks.ValidConjKey (pow_ne_zero 1 two_ne_zero) s ck ∧
    ∀ c₀ c₁ : ℤ,
      let ct : Ciphertext 2 257 := ⟨0, castPoly (Negacyclic.ofCoeffs ![c₀, c₁])⟩
      (coeffToSlotHalfFFT (m := 1) false ks.b rotPow ck diagPt ct).phase s =
        castPoly (Negacyclic.ofCoeffs ![2 * c₀, 0]) := by
  intro ks s ck
  refine ⟨⟨by decide, fun _ => 0, fun _ => by simp [ck, s, Ciphertext.phase],
    fun _ _ => by simp⟩, fun c₀ c₁ => ?_⟩
  let p : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![c₀, c₁]
  let ct : Ciphertext 2 257 := ⟨0, castPoly p⟩
  have hu : fftStageEval ks.b rotPow (List.finRange (1 - 1)) diagPt ct = ct := rfl
  change (coeffToSlotHalfFFT (m := 1) false ks.b rotPow ck diagPt ct).phase s = _
  unfold coeffToSlotHalfFFT
  rw [hu]
  dsimp only
  rw [ite_eq_right Bool.false_ne_true, materializeCiphertext_eq, Ciphertext.phase_add,
    m1_zeroConj_phase p, show ct.phase s = castPoly p by simp [ct, s, Ciphertext.phase], ← map_add]
  congr 1
  ext i
  fin_cases i
  · simp [p, galoisAutomorph]
    ring
  · simp [p, galoisAutomorph, negacyclicMonomial]

/-- Boundary `m = 1` (`d = 2, q = 257`) upper-half regression witness for `coeffToSlotHalfFFT`:
under a valid zero-noise conjugation key for `s = 0`, `hi = true` applies `-negacyclicX` before
conjugation to recover `2 * c₁` for every `c₀, c₁ : ℤ` (outputting `castPoly ![2, 0] ≠ 0` on
`msgX = ofCoeffs ![0, 1]`). -/
example (rotPow : Fin (2 ^ 1 / 2) → KeySwitchKey 2 257 9)
    (diagPt : Fin (1 - 1) → Fin (2 ^ 1 / 2) → Negacyclic ℤ 2) :
    let ks : KeySwitchSpec := ⟨1, 9, 0⟩
    let s : Negacyclic (ZMod 257) 2 := 0
    let ck : KeySwitchKey 2 257 9 := ⟨fun _ => ⟨0, 0⟩⟩
    (∀ c₀ c₁ : ℤ,
      let ct : Ciphertext 2 257 := ⟨0, castPoly (Negacyclic.ofCoeffs ![c₀, c₁])⟩
      (coeffToSlotHalfFFT (m := 1) true ks.b rotPow ck diagPt ct).phase s =
        castPoly (Negacyclic.ofCoeffs ![2 * c₁, 0])) ∧
    (coeffToSlotHalfFFT (m := 1) true ks.b rotPow ck diagPt
        ⟨0, castPoly (Negacyclic.ofCoeffs ![0, 1])⟩).phase s ≠ 0 := by
  intro ks s ck
  have hall : ∀ c₀ c₁ : ℤ,
      let ct : Ciphertext 2 257 := ⟨0, castPoly (Negacyclic.ofCoeffs ![c₀, c₁])⟩
      (coeffToSlotHalfFFT (m := 1) true ks.b rotPow ck diagPt ct).phase s =
        castPoly (Negacyclic.ofCoeffs ![2 * c₁, 0]) := by
    intro c₀ c₁
    let p : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![c₀, c₁]
    let ct : Ciphertext 2 257 := ⟨0, castPoly p⟩
    have hu : fftStageEval ks.b rotPow (List.finRange (1 - 1)) diagPt ct = ct := rfl
    have hmul : (-negacyclicMonomial (2 ^ 1 / 2) : Negacyclic ℤ 2) * p =
        Negacyclic.ofCoeffs ![c₁, -c₀] := by
      have hp : p = c₀ • (1 : Negacyclic ℤ 2) + c₁ • negacyclicX := by
        ext i
        rw [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Negacyclic.coeffs_smul]
        fin_cases i <;> simp [p, negacyclicX]
      rw [hp, show (2 ^ 1 / 2 : ℕ) = 1 from rfl, ← negacyclicX, mul_add, mul_smul_comm,
        mul_smul_comm, neg_mul, mul_one, neg_mul, ← sq, negacyclicX_pow_d (d := 2), neg_neg]
      ext i
      rw [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Negacyclic.coeffs_smul,
        Negacyclic.coeffs_neg]
      fin_cases i <;> simp [negacyclicX]
    have hshift :
        materializeCiphertext (ct.mulConst (-negacyclicMonomial (2 ^ 1 / 2))) =
        ⟨0, castPoly (Negacyclic.ofCoeffs ![c₁, -c₀])⟩ := by
      rw [materializeCiphertext_eq]
      change (⟨-negacyclicMonomial (2 ^ 1 / 2) * 0,
        -negacyclicMonomial (2 ^ 1 / 2) * castPoly p⟩ : Ciphertext 2 257) = _
      rw [mul_zero, ← mapPoly_negacyclicMonomial (Int.castRingHom (ZMod 257)), ← castPoly,
        ← map_neg, ← map_mul, hmul]
    change (coeffToSlotHalfFFT (m := 1) true ks.b rotPow ck diagPt ct).phase s = _
    unfold coeffToSlotHalfFFT
    rw [hu]
    dsimp only
    rw [ite_eq_left rfl, hshift, materializeCiphertext_eq, Ciphertext.phase_add,
      m1_zeroConj_phase, show (⟨0, castPoly (Negacyclic.ofCoeffs ![c₁, -c₀])⟩ :
        Ciphertext 2 257).phase s = castPoly (Negacyclic.ofCoeffs ![c₁, -c₀]) by
        simp [s, Ciphertext.phase], ← map_add]
    congr 1
    ext i
    fin_cases i
    · simp [galoisAutomorph]
      ring
    · simp [galoisAutomorph, negacyclicMonomial]
  refine ⟨hall, ?_⟩
  rw [hall 0 1]
  intro h0
  have hc := congrArg (fun p : Negacyclic (ZMod 257) 2 => p.coeffs ⟨0, by decide⟩) h0
  exact absurd hc (by decide)

/-- Closed `m = 1` probabilistic error-game regression witness for `slotToCoeffFFTErrorGame`:
under noiseless keys at `q = 257`, failure probability is `0` on matching `(![1], ![1])` and `1`
when `zHi` is dropped (`![1]` vs `![0]`). -/
example (sLaw : PMF (Negacyclic (ZMod 257) 2))
    (rotErrLaw : {k : Fin (2 ^ 1 / 2) // k ∈ fftActiveRotSet 1} → PMF (Negacyclic ℤ 2)) :
    let ks : KeySwitchSpec := ⟨1, 9, 0⟩
    let v16 : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![16, 0]
    (slotToCoeffFFTErrorGame (m := 1) (q := 257) ks sLaw rotErrLaw Fin.elim0
      (PMF.pure v16) (PMF.pure v16) 16 ![1] ![1] (1 / 2)).succProbability = 0 ∧
    (slotToCoeffFFTErrorGame (m := 1) (q := 257) ks sLaw rotErrLaw Fin.elim0
      (PMF.pure v16) (PMF.pure v16) 16 ![1] ![0] (1 / 2)).succProbability = 1 := by
  intro ks v16
  have hv16_eq : v16 = (16 : Negacyclic ℤ 2) := by
    ext i
    fin_cases i <;> decide
  have hv16 (j : Fin (2 ^ 1 / 2)) :
      ‖embedInt (pow_ne_zero 1 two_ne_zero) v16 j - (16 : ℂ) * (![1] : Fin 1 → ℂ) j‖ ≤ 0 := by
    fin_cases j
    simp [hv16_eq, map_ofNat]
  have hz1 (j : Fin (2 ^ 1 / 2)) : ‖(![1] : Fin 1 → ℂ) j‖ ≤ 1 := by
    fin_cases j
    simp
  refine ⟨?_, ?_⟩
  · have hle := succProbability_slotToCoeffFFTErrorGame_le (m := 1) (q := 257) ks
      (fun h => absurd h (by decide)) sLaw rotErrLaw Fin.elim0 (PMF.pure v16) (PMF.pure v16)
      (Δ_in := 16) (Δ_d := 1) (B_lo := 1) (B_hi := 1) (E_lo := 0) (E_hi := 0) (ε_diag := 0)
      (ε_target := 1 / 2) (by norm_num) (fun h => absurd h (by decide)) (fun st => st.elim0)
      ![1] ![1] hz1 hz1 (by norm_num [fftStageErr]) (by norm_num [fftStageErr]) (fun _ => 0) 0 0
      (fun h => absurd h (by decide))
      (by simpa [PMF.toOuterMeasure_pure_apply] using hv16)
      (by simpa [PMF.toOuterMeasure_pure_apply] using hv16)
    rw [ite_eq_right (by decide : ¬ 1 < 1)] at hle
    exact le_antisymm (by simpa using hle) zero_le
  · have heq := succProbability_slotToCoeffFFTErrorGame_eq_one (m := 1) (q := 257) ks
      (fun h => absurd h (by decide)) sLaw rotErrLaw Fin.elim0 (PMF.pure v16) (PMF.pure v16)
      (Δ_in := 16) (Δ_d := 1) (B_lo := 1) (B_hi := 1) (E_lo := 0) (E_hi := 0) (ε_diag := 0)
      (ε_target := 1 / 2) (by norm_num) (fun h => absurd h (by decide)) (fun st => st.elim0)
      ![1] ![1] ![1] ![0] hz1 hz1 (by norm_num [fftStageErr]) ⟨0, by decide⟩ (by
        have hsum : ‖((slotToCoeffMat 1 false).mulVec (fun _ => (1 : ℂ)) +
            (slotToCoeffMat 1 true).mulVec (fun _ => (1 : ℂ))) ⟨0, by decide⟩ -
            ((slotToCoeffMat 1 false).mulVec (fun _ => (1 : ℂ)) +
              (slotToCoeffMat 1 true).mulVec (fun _ => (0 : ℂ))) ⟨0, by decide⟩‖ = 1 := by
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, slotToCoeffMat, Matrix.of_apply,
            add_sub_add_left_eq_sub]
          rw [show (Finset.univ : Finset (Fin (2 ^ 1 / 2))) = {⟨0, by decide⟩} by decide]
          simp [norm_root]
        dsimp only
        rw [show (fun k : Fin (2 ^ 1 / 2) => (![1] : Fin 1 → ℂ) ⟨Cslib.Radix.bitRev 0 k.val, by
              have := Cslib.Radix.bitRev_lt 0 k.val
              omega⟩) = fun _ => 1 from funext fun k => Fin.cases rfl (fun i => i.elim0) k,
          show (fun k : Fin (2 ^ 1 / 2) => (![0] : Fin 1 → ℂ) ⟨Cslib.Radix.bitRev 0 k.val, by
              have := Cslib.Radix.bitRev_lt 0 k.val
              omega⟩) = fun _ => 0 from funext fun k => Fin.cases rfl (fun i => i.elim0) k, hsum]
        norm_num [fftStageErr])
      (fun h => absurd h (by decide))
      (fun _ hv => (Set.mem_singleton_iff.mp (PMF.support_pure v16 ▸ hv)) ▸ hv16)
      (fun _ hv => (Set.mem_singleton_iff.mp (PMF.support_pure v16 ▸ hv)) ▸ hv16)
    simpa using heq

/-- Closed `m = 1` probabilistic error-game regression witness for `coeffToSlotHalfFFTErrorGame`:
under noiseless keys at `q = 257`, `hi = true` fails with probability `0` on `msgX = ![0, 1]` and
`1` against `0`. -/
example (sLaw : PMF (Negacyclic (ZMod 257) 2))
    (rotErrLaw : {k : Fin (2 ^ 1 / 2) // k ∈ fftActiveRotSet 1} → PMF (Negacyclic ℤ 2)) :
    let ks : KeySwitchSpec := ⟨1, 9, 0⟩
    let msgX : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1]
    let vX : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 16]
    (coeffToSlotHalfFFTErrorGame (m := 1) (q := 257) true ks sLaw rotErrLaw (PMF.pure 0)
      Fin.elim0 (PMF.pure vX) (16 * 2) msgX (1 / 2)).succProbability = 0 ∧
    (coeffToSlotHalfFFTErrorGame (m := 1) (q := 257) true ks sLaw rotErrLaw (PMF.pure 0)
      Fin.elim0 (PMF.pure vX) (16 * 2) 0 (1 / 2)).succProbability = 1 := by
  intro ks msgX vX
  have hvX_eq : vX = (16 : ℤ) • msgX := by
    ext i
    fin_cases i <;> decide
  have hvX (j : Fin (2 ^ 1 / 2)) :
      ‖embedInt (pow_ne_zero 1 two_ne_zero) vX j -
        (16 : ℂ) * embedInt (pow_ne_zero 1 two_ne_zero) msgX j‖ ≤ 0 := by
    rw [hvX_eq, map_zsmul, Pi.smul_apply, zsmul_eq_mul]
    simp
  have hhc : halfCoeffs (m := 1) true (mapPoly (Int.castRingHom ℝ) msgX) ⟨0, by decide⟩ = 1 := by
    simp [halfCoeffs, msgX]
  have hnwX : ∀ k : Fin (2 ^ 1 / 2), (16 * (1 : ℝ) ^ (1 - 1)) * ((2 ^ 1 : ℕ) : ℝ) *
      ‖halfCoeffs (m := 1) true (mapPoly (Int.castRingHom ℝ) msgX) k‖ +
      (2 * fftStageErr 1 ks.b ks.ℓ ks.noiseBound 16 1 0 0 0 (1 - 1) +
        ((2 ^ 1 : ℕ) : ℝ) * (ks.ℓ : ℝ) * ((2 ^ 1 : ℕ) : ℝ) * ((2 ^ ks.b - 1 : ℕ) : ℝ) *
          (ks.noiseBound : ℝ)) < ((257 : ℕ) : ℝ) / 2 := fun k => by
    fin_cases k
    rw [hhc, norm_one]
    norm_num [ks, fftStageErr]
  refine ⟨?_, ?_⟩
  · have hle := succProbability_coeffToSlotHalfFFTErrorGame_le (m := 1) (q := 257) true ks
      (by norm_num [ks]) sLaw rotErrLaw (PMF.pure 0) Fin.elim0 (PMF.pure vX)
      (Δ_in := 16) (Δ_d := 1) (B_msg := 0) (E_in := 0) (ε_diag := 0) (ε_target := 1 / 2)
      (by norm_num) (fun h => absurd h (by decide)) (fun st => st.elim0) msgX
      (fun h => absurd h (by decide)) hnwX (by norm_num [ks, fftStageErr]) (fun _ => 0) 0 0
      (fun h => absurd h (by decide))
      (by simp [ks, PMF.toOuterMeasure_pure_apply])
      (by simpa [PMF.toOuterMeasure_pure_apply] using hvX)
    rw [ite_eq_right (by decide : ¬ 1 < 1)] at hle
    exact le_antisymm (by simpa using hle) zero_le
  · have heq := succProbability_coeffToSlotHalfFFTErrorGame_eq_one (m := 1) (q := 257) true ks
      (by norm_num [ks]) sLaw rotErrLaw (PMF.pure 0) Fin.elim0 (PMF.pure vX)
      (Δ_in := 16) (Δ_d := 1) (B_msg := 0) (E_in := 0) (ε_diag := 0) (ε_target := 1 / 2)
      (by norm_num) (fun h => absurd h (by decide)) (fun st => st.elim0) msgX 0
      (fun h => absurd h (by decide)) hnwX ⟨0, by decide⟩ (by
        dsimp only
        have hr0 : (⟨Cslib.Radix.bitRev 0 0, by decide⟩ : Fin (2 ^ 1 / 2)) = ⟨0, by decide⟩ := by
          decide
        have hhc0 : halfCoeffs (m := 1) true (mapPoly (Int.castRingHom ℝ) (0 : Negacyclic ℤ 2))
            ⟨0, by decide⟩ = 0 := by
          simp [halfCoeffs]
        rw [hr0, hhc, hhc0, sub_zero, norm_one]
        norm_num [ks, fftStageErr])
      (fun h => absurd h (by decide))
      (fun p hp i => by
        have hp0 : p = 0 := Set.mem_singleton_iff.mp (PMF.support_pure (0 : Negacyclic ℤ 2) ▸ hp)
        rw [hp0]
        simp [ks])
      (fun _ hv => (Set.mem_singleton_iff.mp (PMF.support_pure vX ▸ hv)) ▸ hvX)
    simpa using heq

/-- Positive `m = 2` (`d = 4, q = 2 ^ 50`) shared-diagonal FFT witness with nontrivial secret
`witnessS = ![1, 0, -1, 1]` and nonzero noise `witnessE = ![1, 0, -1, 0]`, instantiating both
`slotToCoeffFFT_phase_and_error_le` and `coeffToSlotHalfFFT_phase_and_error_le` (`hi = true`). -/
example :
    let ks : KeySwitchSpec := ⟨1, 50, 1⟩
    let Δ : ℝ := 100000
    let s : Negacyclic (ZMod (2 ^ 50)) 4 := castPoly witnessS
    let a : Negacyclic (ZMod (2 ^ 50)) 4 := Negacyclic.ofCoeffs ![3, 5, 7, 11]
    let rotPow : Fin 2 → KeySwitchKey 4 (2 ^ 50) 50 := fun k =>
      kskEncrypt 1 s (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s) (fun _ => a)
        (fun _ => witnessE)
    let ck : KeySwitchKey 4 (2 ^ 50) 50 :=
      kskEncrypt 1 s (galoisAutomorph 7 (odd_two_mul_sub_one (pow_ne_zero 2 two_ne_zero)) s)
        (fun _ => a) (fun _ => witnessE)
    let diagF (st : Fin 1) (k : Fin 2) :=
      encode (m := 2) (by decide) Δ fun j => fftStageMat 2 st j (j + k)
    let diagC (st : Fin 1) (k : Fin 2) :=
      encode (m := 2) (by decide) Δ fun j => (fftStageMat 2 st).conjTranspose j (j + k)
    let msg : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, 0, 1, 0]
    let ct := encrypt s a (encode (m := 2) (by decide) Δ (embedInt (pow_ne_zero 2 two_ne_zero) msg))
      witnessE
    let E_s := fftStageErr 2 ks.b ks.ℓ ks.noiseBound Δ Δ 1 6 2 1
    (∃ v_s : Negacyclic ℤ 4,
      (slotToCoeffFFT (m := 2) ks.b rotPow diagF ct ct).phase s = castPoly v_s ∧
      ∀ j : Fin 2,
        ‖embedInt (pow_ne_zero 2 two_ne_zero) v_s j - ((Δ * Δ : ℝ) : ℂ) *
            ((slotToCoeffMat 2 false).mulVec (fun k => embedInt (pow_ne_zero 2 two_ne_zero) msg
                ⟨Cslib.Radix.bitRev 1 k.val,
                  lt_of_lt_of_eq (Cslib.Radix.bitRev_lt 1 k.val) (by decide)⟩) +
              (slotToCoeffMat 2 true).mulVec (fun k => embedInt (pow_ne_zero 2 two_ne_zero) msg
                ⟨Cslib.Radix.bitRev 1 k.val,
                  lt_of_lt_of_eq (Cslib.Radix.bitRev_lt 1 k.val) (by decide)⟩)) j‖ ≤ E_s + E_s) ∧
    (∃ v_c : Negacyclic ℤ 4,
      (coeffToSlotHalfFFT (m := 2) true ks.b rotPow ck diagC ct).phase s = castPoly v_c ∧
      ∀ k : Fin 2,
        ‖embedInt (pow_ne_zero 2 two_ne_zero) v_c k - ((Δ * Δ : ℝ) : ℂ) * (4 : ℂ) *
            halfCoeffs (m := 2) true (mapPoly (Int.castRingHom ℝ) msg)
              ⟨Cslib.Radix.bitRev 1 k.val,
                lt_of_lt_of_eq (Cslib.Radix.bitRev_lt 1 k.val) (by decide)⟩‖ ≤
          2 * E_s + (4 : ℝ) * 50 * 4 * 1 * 1) := by
  intro ks Δ s a rotPow ck diagF diagC msg ct E_s
  have he i : |witnessE.coeffs i| ≤ (1 : ℕ) := by fin_cases i <;> decide
  have hrk : ∀ st : Fin 1, ∀ k ∈ fftStageDiags 2 st,
      ∃ e : Fin 50 → Negacyclic ℤ 4,
        IsKSK 1 s (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) s) (rotPow k) e ∧
        ∀ j i, |(e j).coeffs i| ≤ 1 := fun _ k _ =>
    ⟨fun _ => witnessE, isKSK_kskEncrypt 1 s _ (fun _ => a) (fun _ => witnessE), fun _ => he⟩
  have hck : ks.ValidConjKey (pow_ne_zero 2 two_ne_zero) s ck :=
    ⟨by norm_num [ks], fun _ => witnessE,
      isKSK_kskEncrypt 1 s _ (fun _ => a) (fun _ => witnessE), fun _ => he⟩
  have hmsg j : ‖embedInt (pow_ne_zero 2 two_ne_zero) msg j‖ ≤ 1 := by
    have hX2 : msg = negacyclicMonomial 2 := by ext i; fin_cases i <;> decide
    rw [hX2, embedInt_apply, mapPoly_negacyclicMonomial, canonicalEmbed_negacyclicMonomial,
      norm_pow, norm_root, one_pow]
  have hEin j : ‖embedInt (pow_ne_zero 2 two_ne_zero)
      (encode (m := 2) (by decide) Δ (embedInt (pow_ne_zero 2 two_ne_zero) msg) + witnessE) j -
      (Δ : ℂ) * embedInt (pow_ne_zero 2 two_ne_zero) msg j‖ ≤ 6 :=
    (norm_embedInt_encode_add_sub_le_of_coeff_le (by decide) Δ (B := 1) _ witnessE
      (fun i => by exact_mod_cast he i) j).trans (by norm_num)
  have hS := slotToCoeffFFT_phase_and_error_le (m := 2) (q := 2 ^ 50) ks s rotPow
    (fun _ => by positivity) (fun _ => by norm_num [ks]) hrk diagF (Δ_in := Δ) (Δ_d := Δ)
    (B_lo := 1) (B_hi := 1) (E_lo := 6) (E_hi := 6) (ε_diag := 2)
    (fun _ => by norm_num [Δ]) (fun _ => by norm_num [Δ])
    (fun st k _ j =>
      (norm_embedInt_encode_sub_le (m := 2) (by decide) Δ _ j).trans_eq (by norm_num))
    ct ct _ _ _ _ (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _)
    (fun _ => hmsg) (fun _ => hmsg) hEin hEin
  have hC := coeffToSlotHalfFFT_phase_and_error_le (m := 2) (q := 2 ^ 50) true ks s rotPow ck
    hrk hck diagC (Δ_in := Δ) (Δ_d := Δ) (B_msg := 1) (E_in := 6) (ε_diag := 2)
    (fun _ => by norm_num [Δ]) (fun _ => by norm_num [Δ])
    (fun st k _ j =>
      (norm_embedInt_encode_sub_le (m := 2) (by decide) Δ _ j).trans_eq (by norm_num))
    ct _ msg (phase_encrypt _ _ _ _) (fun _ => hmsg) hEin
  exact ⟨by simpa [E_s, Δ] using hS, by simpa [E_s, Δ, ks] using hC⟩

end BootstrapFFTRegressionWitnesses

section BootstrapVariantsNative

open Cslib.ForMathlib.Polynomial.Chebyshev

/-! ## Native Sparse, META-BTS, and Arcsin-`EvalMod` Bootstrapping Witnesses -/

private def witQ (k : ℕ) : ℕ := 2 ^ (8 + 4 * k)

private def bvWitRlk (k : ℕ) : List (List ℕ × List ℕ) := List.ofFn fun j : Fin (k + 2) =>
    ([(2 * k + 3 * j.val + 1) % witQ k, (3 * k + 5 * j.val + 2) % witQ k],
     [(5 * k + 7 * j.val + 3) % witQ k, (7 * k + 11 * j.val + 4) % witQ k])

private def bvWitKsk2 (q c : ℕ) : List (List ℕ × List ℕ) :=
  [([(c + 1) % q, (c + 2) % q], [(c + 3) % q, (c + 5) % q]),
   ([(c + 7) % q, (c + 11) % q], [(c + 13) % q, (c + 17) % q])]

private def witLev : CKKSLeveledKeysResidues where
  qs := List.ofFn fun k : Fin 6 => witQ k.val
  deltas := List.replicate 6 16
  b := 4
  ksLens := List.ofFn fun k : Fin 6 => k.val + 2
  rlks := List.ofFn fun k : Fin 6 => bvWitRlk k.val

private def witBoot (L : ℕ) : CKKSBootstrapKeysResidues :=
  ⟨witLev, 2, 2, [bvWitKsk2 (witQ L) 1], bvWitKsk2 (witQ L) 10, 2, 2, [bvWitKsk2 (witQ 0) 3]⟩

private def witEk : CKKSSparseEncapKeysResidues :=
  ⟨2, 2, bvWitKsk2 17 2, 2, 2, bvWitKsk2 (witQ 2) 5⟩

private def witDiags1 : CKKSBootstrapDiagsResidues := ⟨[[2, -1]], [[-1, 3]], [[1, 2]], [[3, -2]]⟩
private def witDiags2 : CKKSBootstrapDiagsResidues := ⟨[[1, 3]], [[2, -2]], [[-1, 1]], [[2, 3]]⟩
private def witLeaves1 : List (List ℤ) := [[8, 24]]
private def witLeaves2 : List (List ℤ) := [[4, 20]]
private def witStep1 : CKKSMetaStepResidues := ⟨3, witDiags2, witLeaves2⟩
private def witCtIn : List ℕ × List ℕ := ([11, 5], [8, 2])
private def witCtCur : List ℕ × List ℕ := ([17, 9], [13, 4])
private def witCtA3 : List ℕ × List ℕ := ([101, 53], [77, 19])
private def witCtA5 : List ℕ × List ℕ := ([311, 157], [233, 89])
private def witSk : List ℤ := [-1, 1]
private def bvWitA : List ℕ := [11, 5]
private def bvWitMsg : List ℤ := [6, -3]
private def bvWitE : List ℤ := [1, -1]

private theorem witPow2Params_exists (a c b : ℕ) (hcb : c ≤ b) (ha : a ≤ 2 * b) :
    ∃ P : LeveledParams 1, P.b = b ∧ (∀ k, P.q k = 2 ^ (a + c * k)) ∧
      (∀ k, P.Δ k = (2 : ℝ) ^ c) ∧ (∀ k, P.ksLen k = k + 2) :=
  ⟨⟨fun k => 2 ^ (a + c * k), fun _ => Nat.pow_pos (by decide),
    fun _ => (2 : ℝ) ^ c, fun _ => by positivity,
    fun ℓ => by
      have h : (2 : ℝ) ^ (a + c * (ℓ + 1)) = (2 : ℝ) ^ (a + c * ℓ) * (2 : ℝ) ^ c := by
        rw [show a + c * (ℓ + 1) = (a + c * ℓ) + c by ring, pow_add]
      have hpos : (2 : ℝ) ^ (a + c * ℓ) ≠ 0 := pow_ne_zero _ (by norm_num)
      simp only [Nat.cast_pow, Nat.cast_ofNat, h]
      field_simp, b, fun ℓ => ℓ + 2,
    fun ℓ => Nat.pow_le_pow_right (by decide) (by nlinarith : a + c * ℓ ≤ (ℓ + 2) * b),
    1, 1, 1⟩, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem bvWitParams1_exists :
    ∃ P : LeveledParams 1, P.b = 4 ∧ (∀ k, P.q k = witQ k) ∧ (∀ k, P.Δ k = 16) ∧
      (∀ k, P.ksLen k = k + 2) := by
  simpa only [witQ, show (2 : ℝ) ^ 4 = 16 by norm_num] using
    witPow2Params_exists 8 4 4 le_rfl (by decide)

private theorem witKeys_eq (P : LeveledParams 1) (hb : P.b = 4)
    (hQ : ∀ k, P.q k = witQ k) (hΔ : ∀ k, P.Δ k = 16) (hks : ∀ k, P.ksLen k = k + 2) (L : ℕ) :
    ∃ (ek : SparseEncapKeys 1 17 (P.q 2) ⟨2, 2, 1⟩ ⟨2, 2, 1⟩)
      (keys : BootstrapKeys P L 0 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩),
      sparseEncapKeysResidues ek = witEk ∧ bootstrapKeysResidues P keys 5 = witBoot L := by
  let mkKsk (q ℓ : ℕ) (ls : List (List ℕ × List ℕ)) : KeySwitchKey 2 q ℓ :=
    ⟨fun j => ⟨Negacyclic.ofCoeffs fun i => ((ls.getD j.val ([], [])).1.getD i.val 0 : ZMod q),
      Negacyclic.ofCoeffs fun i => ((ls.getD j.val ([], [])).2.getD i.val 0 : ZMod q)⟩⟩
  have hksk2 (q q' c : ℕ) (hq : q = q') :
      kskResidues (mkKsk q 2 (bvWitKsk2 q' c)) = bvWitKsk2 q' c := by
    subst hq
    simp only [kskResidues, ctResidues, polyResidues, mkKsk, bvWitKsk2, List.ofFn_succ,
      List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
      ZMod.val_natCast, Nat.mod_mod]
  have hrlk (k : ℕ) : kskResidues (mkKsk (P.q k) (P.ksLen k) (bvWitRlk k)) = bvWitRlk k := by
    refine List.ext_getElem (by simp [kskResidues, bvWitRlk, hks]) fun j hj _ => ?_
    have hjk : j < k + 2 := by simpa only [kskResidues, List.length_ofFn, hks] using hj
    have hget : (bvWitRlk k).getD j ([], []) =
        ([(2 * k + 3 * j + 1) % witQ k, (3 * k + 5 * j + 2) % witQ k],
         [(5 * k + 7 * j + 3) % witQ k, (7 * k + 11 * j + 4) % witQ k]) := by
      rw [bvWitRlk, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hjk,
        Option.getD_some]
    simp only [kskResidues, ctResidues, polyResidues, mkKsk, hQ, hks, List.getElem_ofFn,
      Fin.val_cast, ZMod.val_natCast]
    rw [hget]
    simp only [bvWitRlk, List.getElem_ofFn]
    refine Prod.ext (List.ext_getElem (by simp) fun i hi _ => ?_)
      (List.ext_getElem (by simp) fun i hi _ => ?_) <;>
    · have hi2 : i < 2 := by simpa using hi
      interval_cases i <;> simp
  refine ⟨⟨mkKsk 17 2 (bvWitKsk2 17 2), mkKsk (P.q 2) 2 (bvWitKsk2 (witQ 2) 5)⟩,
    ⟨fun k => mkKsk (P.q k) (P.ksLen k) (bvWitRlk k),
     fun _ => mkKsk (P.q L) 2 (bvWitKsk2 (witQ L) 1), mkKsk (P.q L) 2 (bvWitKsk2 (witQ L) 10),
     fun _ => mkKsk (P.q 0) 2 (bvWitKsk2 (witQ 0) 3)⟩, ?_, ?_⟩
  · simp only [sparseEncapKeysResidues, witEk, hksk2 17 17 2 rfl, hksk2 (P.q 2) (witQ 2) 5 (hQ 2)]
  · simp only [bootstrapKeysResidues, leveledKeysResidues, kskFamilyResidues, witBoot, witLev,
      hΔ, hb, hks, hrlk, hksk2 (P.q L) (witQ L) 1 (hQ L), hksk2 (P.q L) (witQ L) 10 (hQ L),
      hksk2 (P.q 0) (witQ 0) 3 (hQ 0), hQ, show round (16 : ℝ) = 16 by norm_num, List.ofFn_succ,
      List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.replicate_succ, List.replicate_zero,
      Nat.zero_add, Nat.reduceAdd]
    rfl

private def mkDiagsW (lo hi sLo sHi : List ℤ) : BootstrapDiags 1 :=
  ⟨fun hiB _ => Negacyclic.ofCoeffs fun i => ((if hiB then hi else lo).getD i.val 0),
   fun hiB _ => Negacyclic.ofCoeffs fun i => ((if hiB then sHi else sLo).getD i.val 0)⟩

private theorem mkDiagsW_eq (a0 a1 b0 b1 c0 c1 d0 d1 : ℤ) :
    bootstrapDiagsResidues (mkDiagsW [a0, a1] [b0, b1] [c0, c1] [d0, d1]) =
      ⟨[[a0, a1]], [[b0, b1]], [[c0, c1]], [[d0, d1]]⟩ := by
  simp [bootstrapDiagsResidues, mkDiagsW, List.ofFn_succ, List.ofFn_zero]

private theorem witLeaves_eq (P : LeveledParams 1) (hΔ : ∀ k, P.Δ k = 16) (k : ℕ) :
    chebBSGSLeafCoeffs P 1 0 k (![1 / 2, 3 / 2] : Fin (2 ^ (1 + 0)) → ℝ) = witLeaves1 ∧
    chebBSGSLeafCoeffs P 1 0 k (![1 / 4, 5 / 4] : Fin (2 ^ (1 + 0)) → ℝ) = witLeaves2 := by
  constructor <;>
  · simp only [chebBSGSLeafCoeffs, witLeaves1, witLeaves2, hΔ, List.ofFn_succ, List.ofFn_zero]
    norm_num

-- Active `decide +kernel` evaluations pinning concrete outputs for all 12 native operations at
-- `m = 1, d = 2, b = 1, s = r = ℓ_out = 0, q₀ = 17, K = 2, M = 3, c1_6 = 3, c3_40 = 1`.
private example :
    sparseEncapsulateResidues 2 17 (witQ 2) witEk witCtIn = ([65513, 65493], [65510, 65484]) ∧
    ckksSparseBootstrapResidues 2 1 0 0 0 17 witEk (witBoot 2) witDiags1 witLeaves1 witCtIn =
      ([48, 193], [18, 23]) ∧
    ckksSparseBootstrapDecryptResidues 2 1 0 0 0 17 witEk (witBoot 2) witDiags1 witLeaves1
      witSk bvWitA bvWitMsg bvWitE = [3, -88] ∧
    ckksMetaBootstrapStepResidues 2 1 0 0 0 17 2 3 (witBoot 2) witDiags2 witLeaves2 witCtIn
      witCtCur = ([168, 247], [173, 50]) ∧
    ckksMetaBootstrapResidues 2 1 0 0 0 17 2 (witBoot 2) witDiags1 witLeaves1 [] witCtIn =
      ([141, 1], [61, 111]) ∧
    ckksMetaBootstrapResidues 2 1 0 0 0 17 2 (witBoot 2) witDiags1 witLeaves1 [witStep1] witCtIn =
      ([142, 158], [216, 44]) ∧
    ckksMetaBootstrapDecryptResidues 2 1 0 0 0 17 2 (witBoot 2) witDiags1 witLeaves1 [witStep1]
      witSk bvWitA bvWitMsg bvWitE = [4, 60] ∧
    ckksArcsinPoly3Residues 2 0 witLev 3 witCtA3 = ([87, 243], [40, 157]) ∧
    ckksArcsinPoly5Residues 2 0 witLev 3 1 witCtA5 = ([91, 55], [56, 83]) ∧
    ckksArcsinBootstrap3Residues 2 1 0 0 0 17 (witBoot 4) witDiags1 witLeaves1 3 witCtIn =
      ([28, 3], [70, 152]) ∧
    ckksArcsinBootstrap5Residues 2 1 0 0 0 17 (witBoot 5) witDiags1 witLeaves1 3 1 witCtIn =
      ([32, 134], [197, 30]) ∧
    ckksArcsinBootstrap3DecryptResidues 2 1 0 0 0 17 (witBoot 4) witDiags1 witLeaves1 3
      witSk bvWitA bvWitMsg bvWitE = [101, 127] ∧
    ckksArcsinBootstrap5DecryptResidues 2 1 0 0 0 17 (witBoot 5) witDiags1 witLeaves1 3 1
      witSk bvWitA bvWitMsg bvWitE = [107, -124] := by
  decide +kernel

private def witSkP : Negacyclic ℤ 2 := Negacyclic.ofCoeffs fun i => witSk.getD i.val 0
private def witAP : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs fun i => bvWitA.getD i.val 0
private def witMsgP : Negacyclic ℤ 2 := Negacyclic.ofCoeffs fun i => bvWitMsg.getD i.val 0
private def witEP : Negacyclic ℤ 2 := Negacyclic.ofCoeffs fun i => bvWitE.getD i.val 0
private def witCtInP : Ciphertext 2 17 := encrypt (castPoly witSkP) witAP witMsgP witEP

private theorem witInputs_eq :
    List.ofFn witSkP.coeffs = witSk ∧ polyResidues witAP.coeffs = bvWitA ∧
      List.ofFn witMsgP.coeffs = bvWitMsg ∧ List.ofFn witEP.coeffs = bvWitE ∧
      ctResidues witCtInP = witCtIn := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [witCtInP, ← ckksEncryptResidues_eq (by decide),
    ← intResidues_castPoly (q := 17) (fun _ => by decide),
    show List.ofFn witSkP.coeffs = witSk by decide,
    show polyResidues witAP.coeffs = bvWitA by decide,
    show List.ofFn witMsgP.coeffs = bvWitMsg by decide,
    show List.ofFn witEP.coeffs = bvWitE by decide]
  decide +kernel

-- Semantic chain linking `sparseEncapsulateResidues_eq`, `ckksMetaBootstrapStepResidues_eq`,
-- `ckksArcsinPoly{3,5}Residues_eq` to the pinned active `decide +kernel` outputs.
private example :
    ∃ (P : LeveledParams 1) (ek : SparseEncapKeys 1 17 (P.q 2) ⟨2, 2, 1⟩ ⟨2, 2, 1⟩)
      (keys : BootstrapKeys P 2 0 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩)
      (rlk : (k : ℕ) → KeySwitchKey 2 (P.q k) (P.ksLen k)),
      let d2 := mkDiagsW [1, 3] [2, -2] [-1, 1] [2, 3]
      let c2 : Fin (2 ^ (1 + 0)) → ℝ := ![1 / 4, 5 / 4]
      let mkCt (q : ℕ) (p : List ℕ × List ℕ) : Ciphertext 2 q :=
        ⟨Negacyclic.ofCoeffs fun i => p.1.getD i.val 0,
         Negacyclic.ofCoeffs fun i => p.2.getD i.val 0⟩
      ctResidues (sparseEncapsulate ek witCtInP) = ([65513, 65493], [65510, 65484]) ∧
      ctResidues (ckksMetaBootstrapStep (r := 0) P keys d2 c2 2 3 witCtInP
        (mkCt (P.q 0) witCtCur)) = ([168, 247], [173, 50]) ∧
      ctResidues (ckksArcsinPoly3 P rlk 0 (mkCt (P.q 2) witCtA3)) = ([87, 243], [40, 157]) ∧
      ctResidues (ckksArcsinPoly5 P rlk 0 (mkCt (P.q 3) witCtA5)) = ([91, 55], [56, 83]) := by
  obtain ⟨P, hb, hQ, hΔ, hks⟩ := bvWitParams1_exists
  obtain ⟨ek, keys, hek, hk⟩ := witKeys_eq P hb hQ hΔ hks 2
  have hrlk : leveledKeysResidues P keys.rlk 5 = witLev := congrArg (·.leveled) hk
  have hd2 : bootstrapDiagsResidues (mkDiagsW [1, 3] [2, -2] [-1, 1] [2, 3]) = witDiags2 :=
    mkDiagsW_eq _ _ _ _ _ _ _ _
  have hl2 := (witLeaves_eq P hΔ 0).2
  obtain ⟨_, _, _, _, hct⟩ := witInputs_eq
  have hmkCt (k : ℕ) (p : List ℕ × List ℕ) (hp : ∀ v ∈ p.1 ++ p.2, v < witQ k)
      (hl : p.1.length = 2 ∧ p.2.length = 2) :
      ctResidues (⟨Negacyclic.ofCoeffs fun i => p.1.getD i.val 0,
        Negacyclic.ofCoeffs fun i => p.2.getD i.val 0⟩ : Ciphertext 2 (P.q k)) = p := by
    have hcomp (l : List ℕ) (hl' : l.length = 2) (hbd : ∀ v ∈ l, v < P.q k) :
        polyResidues (Negacyclic.ofCoeffs (fun i : Fin 2 => (l.getD i.val 0 : ZMod (P.q k)))).coeffs
          = l := by
      have : NeZero (P.q k) := ⟨(P.q_pos k).ne'⟩
      refine List.ext_getElem (by simp [polyResidues, hl']) fun i hi _ => ?_
      have hid : i < 2 := by simpa [polyResidues] using hi
      have hmem : l[i]'(hl' ▸ hid) ∈ l := List.getElem_mem _
      simpa only [polyResidues, List.getElem_ofFn, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hl' ▸ hid), Option.getD_some] using
        ZMod.val_natCast_of_lt (hbd _ hmem)
    exact Prod.ext (hcomp p.1 hl.1 fun v hv => hQ k ▸ hp v (by simp [hv]))
      (hcomp p.2 hl.2 fun v hv => hQ k ▸ hp v (by simp [hv]))
  refine ⟨P, ek, keys, keys.rlk, ?_, ?_, ?_, ?_⟩
  · rw [← sparseEncapsulateResidues_eq (fun _ => by decide) (P.q_pos 2).ne' ek witCtInP,
      hek, hQ 2, hct]
    decide +kernel
  · rw [← ckksMetaBootstrapStepResidues_eq (b := 1) (s := 0) (r := 0) (ℓ_out := 0) (top := 5)
      P keys (fun _ _ _ _ => by decide) (fun _ _ => by decide) _ _ witCtInP _, hk, hd2, hl2, hct,
      hmkCt 0 witCtCur (by decide) (by decide)]
    decide +kernel
  · rw [← ckksArcsinPoly3Residues_eq (top := 5) P keys.rlk (fun _ => by decide), hrlk,
      show round (P.Δ (0 + 2) * (1 / 6)) = 3 by
        rw [hΔ]
        norm_num,
      hmkCt 2 witCtA3 (by decide) (by decide)]
    decide +kernel
  · rw [← ckksArcsinPoly5Residues_eq (top := 5) P keys.rlk (fun _ => by decide), hrlk,
      show round (P.Δ (0 + 2) * (1 / 6)) = 3 by
        rw [hΔ]
        norm_num,
      show round (P.Δ (0 + 3) * (3 / 40)) = 1 by
        rw [hΔ]
        norm_num,
      hmkCt 3 witCtA5 (by decide) (by decide)]
    decide +kernel

-- Semantic chain linking Sparse & Meta bootstrap `*_eq` and `decode_*_eq_decrypt` theorems to
-- the pinned `decide +kernel` outputs on `LeveledParams 1`.
private example :
    ∃ (P : LeveledParams 1) (ek : SparseEncapKeys 1 17 (P.q 2) ⟨2, 2, 1⟩ ⟨2, 2, 1⟩)
      (keys : BootstrapKeys P 2 0 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩),
      let d1 := mkDiagsW [2, -1] [-1, 3] [1, 2] [3, -2]
      let d2 := mkDiagsW [1, 3] [2, -2] [-1, 1] [2, 3]
      let c1 : Fin (2 ^ (1 + 0)) → ℝ := ![1 / 2, 3 / 2]
      let c2 : Fin (2 ^ (1 + 0)) → ℝ := ![1 / 4, 5 / 4]
      let spOut := ckksSparseBootstrap (r := 0) P ek keys d1 c1 witCtInP
      let mtOut := ckksMetaBootstrap (r := 0) P keys 2 d1 c1 1 (fun _ => 3) (fun _ => d2)
        (fun _ => c2) witCtInP
      ctResidues spOut = ([48, 193], [18, 23]) ∧ ctResidues mtOut = ([142, 158], [216, 44]) ∧
      decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
          (Negacyclic.ofCoeffs fun i => ([3, -88] : List ℤ).getD i.val 0) =
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) witSkP) spOut ∧
      decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
          (Negacyclic.ofCoeffs fun i => ([4, 60] : List ℤ).getD i.val 0) =
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) witSkP) mtOut := by
  obtain ⟨P, hb, hQ, hΔ, hks⟩ := bvWitParams1_exists
  obtain ⟨ek, keys, hek, hk⟩ := witKeys_eq P hb hQ hΔ hks 2
  obtain ⟨hs', ha', hm', he', hct⟩ := witInputs_eq
  refine ⟨P, ek, keys, ?_⟩
  intro d1 d2 c1 c2 spOut mtOut
  have hd1 : bootstrapDiagsResidues d1 = witDiags1 := mkDiagsW_eq _ _ _ _ _ _ _ _
  have hd2 : bootstrapDiagsResidues d2 = witDiags2 := mkDiagsW_eq _ _ _ _ _ _ _ _
  have ⟨hl1, hl2⟩ := witLeaves_eq P hΔ 0
  have hsp : ctResidues spOut = ([48, 193], [18, 23]) := by
    rw [show spOut = _ from rfl, ← ckksSparseBootstrapResidues_eq (r := 0) (top := 5) P ek keys
      (fun _ _ _ => by decide) (fun _ _ => by decide) d1 c1 witCtInP, hek, hk, hd1, hl1, hct]
    decide +kernel
  have hmt : ctResidues mtOut = ([142, 158], [216, 44]) := by
    rw [show mtOut = _ from rfl, ← ckksMetaBootstrapResidues_eq (r := 0) (top := 5) P keys d1 c1 1
      (fun _ => 3) (fun _ => d2) (fun _ => c2) (fun _ _ _ => by decide) (fun _ _ => by decide)
      witCtInP, hk, hd1, hl1, hct]
    simp only [List.ofFn_succ, List.ofFn_zero, metaStepResidues, hd2, Nat.add_zero, c2, hl2,
      Nat.pow_one]
    decide +kernel
  have hspDec := decode_ckksSparseBootstrapDecryptResidues_eq_decrypt (r := 0) (top := 5) P
    (P.Δ 0) ek keys (fun _ _ _ _ => by decide) (fun _ _ _ => by decide) d1 c1
    witSkP witAP witMsgP witEP
  rw [hek, hk, hd1, hl1, hs', ha', hm', he', (by decide +kernel :
    ckksSparseBootstrapDecryptResidues (2 ^ 1) 1 0 0 0 17 witEk (witBoot 2) witDiags1 witLeaves1
      witSk bvWitA bvWitMsg bvWitE = [3, -88])] at hspDec
  have hmtDec := decode_ckksMetaBootstrapDecryptResidues_eq_decrypt (K := 2) (r := 0) (top := 5) P
    (P.Δ 0) keys (fun _ _ _ _ => by decide) (fun _ _ _ => by decide) d1 c1 (fun _ : Fin 1 => 3)
    (fun _ => d2) (fun _ => c2) witSkP witAP witMsgP witEP
  rw [hk, hd1, hl1, hs', ha', hm', he'] at hmtDec
  simp only [List.ofFn_succ, List.ofFn_zero, metaStepResidues, hd2, Nat.add_zero] at hmtDec
  rw [show c2 = ![1 / 4, 5 / 4] from rfl, hl2, (by decide +kernel :
    ckksMetaBootstrapDecryptResidues (2 ^ 1) 1 0 0 0 17 2 (witBoot 2) witDiags1 witLeaves1
      [{ amp := 3, diags := witDiags2, leaves := witLeaves2 }] witSk bvWitA bvWitMsg bvWitE =
      [4, 60])] at hmtDec
  exact ⟨hsp, hmt, hspDec, hmtDec⟩

-- Semantic chain linking Arcsin3 & Arcsin5 `*_eq` and `decode_*_eq_decrypt` theorems to the pinned
-- `decide +kernel` outputs on `LeveledParams 1`.
private example :
    ∃ (P : LeveledParams 1) (k3 : BootstrapKeys P 4 0 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩)
      (k5 : BootstrapKeys P 5 0 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩),
      let d1 := mkDiagsW [2, -1] [-1, 3] [1, 2] [3, -2]
      let c1 : Fin (2 ^ (1 + 0)) → ℝ := ![1 / 2, 3 / 2]
      let b3 := ckksArcsinBootstrap3 (r := 0) P k3 d1 c1 witCtInP
      let b5 := ckksArcsinBootstrap5 (r := 0) P k5 d1 c1 witCtInP
      ctResidues b3 = ([28, 3], [70, 152]) ∧ ctResidues b5 = ([32, 134], [197, 30]) ∧
      decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
          (Negacyclic.ofCoeffs fun i => ([101, 127] : List ℤ).getD i.val 0) =
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) witSkP) b3 ∧
      decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
          (Negacyclic.ofCoeffs fun i => ([107, -124] : List ℤ).getD i.val 0) =
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) witSkP) b5 := by
  obtain ⟨P, hb, hQ, hΔ, hks⟩ := bvWitParams1_exists
  obtain ⟨_, k3, _, hk3⟩ := witKeys_eq P hb hQ hΔ hks 4
  obtain ⟨_, k5, _, hk5⟩ := witKeys_eq P hb hQ hΔ hks 5
  obtain ⟨hs', ha', hm', he', hct⟩ := witInputs_eq
  refine ⟨P, k3, k5, ?_⟩
  intro d1 c1 b3 b5
  have hd1 : bootstrapDiagsResidues d1 = witDiags1 := mkDiagsW_eq _ _ _ _ _ _ _ _
  have hl3 := (witLeaves_eq P hΔ 2).1
  have hl5 := (witLeaves_eq P hΔ 3).1
  have hc16 : round (P.Δ (0 + 2) * (1 / 6)) = 3 := by
    rw [hΔ]
    norm_num
  have hc340 : round (P.Δ (0 + 3) * (3 / 40)) = 1 := by
    rw [hΔ]
    norm_num
  have hb3 : ctResidues b3 = ([28, 3], [70, 152]) := by
    dsimp only [b3]
    rw [← ckksArcsinBootstrap3Residues_eq (r := 0) (top := 5) P k3 (fun _ _ _ => by decide)
      (fun _ _ => by decide) d1 c1 witCtInP, hk3, hd1, hl3, hc16, hct]
    decide +kernel
  have hb5 : ctResidues b5 = ([32, 134], [197, 30]) := by
    dsimp only [b5]
    rw [← ckksArcsinBootstrap5Residues_eq (r := 0) (top := 5) P k5 (fun _ _ _ => by decide)
      (fun _ _ => by decide) d1 c1 witCtInP, hk5, hd1, hl5, hc16, hc340, hct]
    decide +kernel
  have h3d := decode_ckksArcsinBootstrap3DecryptResidues_eq_decrypt (r := 0) (top := 5) P (P.Δ 0)
    k3 (fun _ _ _ _ => by decide) (fun _ _ _ => by decide) d1 c1 witSkP witAP witMsgP witEP
  rw [hk3, hd1, hl3, hc16, hs', ha', hm', he', (by decide +kernel :
    ckksArcsinBootstrap3DecryptResidues (2 ^ 1) 1 0 0 0 17 (witBoot 4) witDiags1 witLeaves1 3
      witSk bvWitA bvWitMsg bvWitE = [101, 127])] at h3d
  have h5d := decode_ckksArcsinBootstrap5DecryptResidues_eq_decrypt (r := 0) (top := 5) P (P.Δ 0)
    k5 (fun _ _ _ _ => by decide) (fun _ _ _ => by decide) d1 c1 witSkP witAP witMsgP witEP
  rw [hk5, hd1, hl5, hc16, hc340, hs', ha', hm', he', (by decide +kernel :
    ckksArcsinBootstrap5DecryptResidues (2 ^ 1) 1 0 0 0 17 (witBoot 5) witDiags1 witLeaves1 3 1
      witSk bvWitA bvWitMsg bvWitE = [107, -124])] at h5d
  exact ⟨hb3, hb5, h3d, h5d⟩

-- Isolated `≠` separations confirming sensitivity to `ek`, `steps`, `c1_6`, and `c3_40`.
private example :
    ckksSparseBootstrapResidues 2 1 0 0 0 17
        ⟨2, 2, bvWitKsk2 17 3, 2, 2, bvWitKsk2 (witQ 2) 5⟩ (witBoot 2) witDiags1 witLeaves1
        witCtIn ≠
      ckksSparseBootstrapResidues 2 1 0 0 0 17 witEk (witBoot 2) witDiags1 witLeaves1 witCtIn ∧
    ckksMetaBootstrapResidues 2 1 0 0 0 17 2 (witBoot 2) witDiags1 witLeaves1 [witStep1] witCtIn ≠
      ckksMetaBootstrapResidues 2 1 0 0 0 17 2 (witBoot 2) witDiags1 witLeaves1 [] witCtIn ∧
    ckksArcsinPoly3Residues 2 0 witLev 0 witCtA3 ≠
      ckksArcsinPoly3Residues 2 0 witLev 3 witCtA3 ∧
    ckksArcsinPoly5Residues 2 0 witLev 0 1 witCtA5 ≠
      ckksArcsinPoly5Residues 2 0 witLev 3 1 witCtA5 ∧
    ckksArcsinPoly5Residues 2 0 witLev 3 0 witCtA5 ≠
      ckksArcsinPoly5Residues 2 0 witLev 3 1 witCtA5 ∧
    ckksArcsinBootstrap3Residues 2 1 0 0 0 17 (witBoot 4) witDiags1 witLeaves1 0 witCtIn ≠
      ckksArcsinBootstrap3Residues 2 1 0 0 0 17 (witBoot 4) witDiags1 witLeaves1 3 witCtIn ∧
    ckksArcsinBootstrap5Residues 2 1 0 0 0 17 (witBoot 5) witDiags1 witLeaves1 3 0 witCtIn ≠
      ckksArcsinBootstrap5Residues 2 1 0 0 0 17 (witBoot 5) witDiags1 witLeaves1 3 1 witCtIn := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

-- Boundary agreements for `sparseEncapsulateResidues_eq` (`Q = 1, q₀ = 0`) plus concrete `≠`
-- separations for `hq₀` (`Q = 2, q₀ = 0`) and `hQ` (`Q = 0, q₀ = 17`).
private example :
    let ek1 : SparseEncapKeys 1 0 1 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ := ⟨⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
    let ek2 : SparseEncapKeys 1 0 2 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
      ⟨⟨fun j => if j.val = 0 then ⟨0, Negacyclic.ofCoeffs ![1, 0]⟩ else ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
    let ek0 : SparseEncapKeys 1 17 0 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
      ⟨⟨fun j => if j.val = 0 then ⟨Negacyclic.ofCoeffs ![16, 0], 0⟩ else ⟨0, 0⟩⟩,
       ⟨fun j => if j.val = 0 then ⟨0, Negacyclic.ofCoeffs ![2, 0]⟩ else ⟨0, 0⟩⟩⟩
    let ctZ : Ciphertext 2 0 := ⟨0, 0⟩
    let ct1 : Ciphertext 2 0 := ⟨Negacyclic.ofCoeffs ![1, 0], 0⟩
    let ct17 : Ciphertext 2 17 := ⟨Negacyclic.ofCoeffs ![2, 0], 0⟩
    sparseEncapsulateResidues 2 0 1 (sparseEncapKeysResidues ek1) (ctResidues ctZ) =
      ctResidues (sparseEncapsulate ek1 ctZ) ∧
    sparseEncapsulateResidues 2 0 2 (sparseEncapKeysResidues ek2) (ctResidues ct1) ≠
      ctResidues (sparseEncapsulate ek2 ct1) ∧
    sparseEncapsulateResidues 2 17 0 (sparseEncapKeysResidues ek0) (ctResidues ct17) ≠
      ctResidues (sparseEncapsulate ek0 ct17) := by
  intro ek1 ek2 ek0 ctZ ct1 ct17
  refine ⟨sparseEncapsulateResidues_eq (fun h => absurd rfl h) (by decide) ek1 ctZ, ?_, ?_⟩
  · have hz : sparseEncapKeysResidues ek2 = ⟨2, 2, [([0, 0], [1, 0]), ([0, 0], [0, 0])],
        2, 2, [([0, 0], [0, 0]), ([0, 0], [0, 0])]⟩ := by
      simp [sparseEncapKeysResidues, kskResidues, ctResidues, polyResidues, ek2]
    have hsp : ctResidues (sparseEncapsulate ek2 ct1) = ([0, 0], [1, 0]) := by
      simp only [Nat.reducePow]
      decide
    rw [hz, hsp, show ctResidues ct1 = ([1, 0], [0, 0]) by decide]
    decide +kernel
  · have hz : sparseEncapKeysResidues ek0 = ⟨2, 2, [([16, 0], [0, 0]), ([0, 0], [0, 0])],
        2, 2, [([0, 0], [2, 0]), ([0, 0], [0, 0])]⟩ := by
      simp [sparseEncapKeysResidues, kskResidues, ctResidues, polyResidues, ek0,
        show (2 : ZMod 0).val = 2 from rfl, show (16 : ZMod 17).val = 16 from rfl]
    have hsp : ctResidues (sparseEncapsulate ek0 ct17) = ([0, 0], [4, 0]) := by
      simp only [Nat.reducePow]
      decide
    rw [hz, hsp, show ctResidues ct17 = ([2, 0], [0, 0]) by decide]
    decide +kernel

private abbrev IsP4 (P : LeveledParams 1) : Prop :=
  (∀ ℓ, P.q ℓ = 2 ^ (4 + ℓ)) ∧ (∀ ℓ, P.Δ ℓ = 2) ∧ P.b = 2 ∧ (∀ ℓ, P.ksLen ℓ = ℓ + 2)

private theorem witP4_exists : ∃ P : LeveledParams 1, IsP4 P := by
  obtain ⟨P, hb, hQ, hΔ, hks⟩ := witPow2Params_exists 4 1 2 (by decide) (by decide)
  exact ⟨P, fun k => by simpa only [one_mul] using hQ k,
    fun k => by simpa only [pow_one] using hΔ k, hb, hks⟩

private def witK0 {m : ℕ} (P : LeveledParams m) (L : ℕ) :
    BootstrapKeys P L 0 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
  ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, fun _ => ⟨fun _ => ⟨0, 0⟩⟩,
   ⟨fun _ => ⟨0, 0⟩⟩, fun _ => ⟨fun _ => ⟨0, 0⟩⟩⟩

private theorem witP4_keys_eq (P : LeveledParams 1) (hP : IsP4 P) (L n : ℕ) :
    bootstrapKeysResidues P (witK0 P L) n =
      ⟨⟨List.ofFn fun j : Fin (n + 1) => 2 ^ (4 + j.val), List.replicate (n + 1) 2, 2,
        List.ofFn fun j : Fin (n + 1) => j.val + 2,
        List.ofFn fun j : Fin (n + 1) => List.replicate (j.val + 2) ([0, 0], [0, 0])⟩,
       2, 2, [[([0, 0], [0, 0]), ([0, 0], [0, 0])]], [([0, 0], [0, 0]), ([0, 0], [0, 0])],
       2, 2, [[([0, 0], [0, 0]), ([0, 0], [0, 0])]]⟩ := by
  obtain ⟨hQ, hΔ, hb, hks⟩ := hP
  have hz : ∀ q : ℕ, (0 : Negacyclic (ZMod q) 2).coeffs = fun _ => 0 := fun _ => rfl
  have hv : ∀ q : ℕ, @ZMod.val q 0 = 0 := fun q => by cases q <;> rfl
  have hd : (List.ofFn fun j : Fin (n + 1) => round (P.Δ j)) = List.replicate (n + 1) 2 := by
    rw [show (List.ofFn fun j : Fin (n + 1) => round (P.Δ j)) = List.ofFn fun _ : Fin (n + 1) =>
      (2 : ℤ) by simp only [hΔ, show round (2 : ℝ) = 2 by norm_num], List.ofFn_const]
  simp only [bootstrapKeysResidues, leveledKeysResidues, kskFamilyResidues, kskResidues,
    ctResidues, polyResidues, witK0, Nat.reducePow, hz, hd, List.ofFn_const,
    List.replicate_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [hv]
  simp only [hQ, hb, hks]
  rfl

-- Boundary agreements at `P.q L_top = 2, q₀ = 0` (`M = 0` on the two Meta conjuncts).
private example :
    let P2 : LeveledParams 1 := ⟨fun ℓ => if ℓ = 0 then 16 else 2, fun ℓ => by split_ifs <;> decide,
       fun ℓ => if ℓ = 0 then 8 else 1, fun ℓ => by split_ifs <;> norm_num,
       fun ℓ => by
         cases ℓ <;> simp
         norm_num,
       2, fun _ => 2, fun ℓ => by split_ifs <;> decide, 1, 1, 1⟩
    let d0 : BootstrapDiags 1 := ⟨fun _ _ => 0, fun _ _ => 0⟩
    let c0 : Fin (2 ^ (0 + 0)) → ℝ := ![0]
    let ct0 : Ciphertext 2 0 := ⟨0, 0⟩
    ckksMetaBootstrapStepResidues (2 ^ 1) 0 0 0 0 0 1 0
        (bootstrapKeysResidues P2 (witK0 P2 1) 1) (bootstrapDiagsResidues d0)
        (chebBSGSLeafCoeffs P2 0 0 0 c0) (ctResidues ct0) (ctResidues (0 : Ciphertext 2 (P2.q 0))) =
      ctResidues (ckksMetaBootstrapStep (ℓ_out := 0) (r := 0) P2 (witK0 P2 1) d0 c0 1 0 ct0 0) ∧
    ckksMetaBootstrapResidues (2 ^ 1) 0 0 0 0 0 1 (bootstrapKeysResidues P2 (witK0 P2 1) 1)
        (bootstrapDiagsResidues d0) (chebBSGSLeafCoeffs P2 0 0 0 c0)
        (List.ofFn fun _ : Fin 1 => metaStepResidues (ℓ_out := 0) (r := 0) P2 0 d0 c0)
        (ctResidues ct0) =
      ctResidues (ckksMetaBootstrap (ℓ_out := 0) (r := 0) P2 (witK0 P2 1) 1 d0 c0 1
        (fun _ => 0) (fun _ => d0) (fun _ => c0) ct0) ∧
    ckksArcsinBootstrap3Residues (2 ^ 1) 0 0 0 0 0 (bootstrapKeysResidues P2 (witK0 P2 3) 3)
        (bootstrapDiagsResidues d0) (chebBSGSLeafCoeffs P2 0 0 2 c0)
        (round (P2.Δ 2 * (1 / 6))) (ctResidues ct0) =
      ctResidues (ckksArcsinBootstrap3 (ℓ_out := 0) (r := 0) P2 (witK0 P2 3) d0 c0 ct0) ∧
    ckksArcsinBootstrap5Residues (2 ^ 1) 0 0 0 0 0 (bootstrapKeysResidues P2 (witK0 P2 4) 4)
        (bootstrapDiagsResidues d0) (chebBSGSLeafCoeffs P2 0 0 3 c0)
        (round (P2.Δ 2 * (1 / 6))) (round (P2.Δ 3 * (3 / 40))) (ctResidues ct0) =
      ctResidues (ckksArcsinBootstrap5 (ℓ_out := 0) (r := 0) P2 (witK0 P2 4) d0 c0 ct0) := by
  intro P2 d0 c0 ct0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero] using ckksMetaBootstrapStepResidues_eq (ℓ_out := 0) (r := 0)
      (top := 1) P2 (witK0 P2 1) (fun _ _ hM _ => absurd rfl hM) (fun _ _ => le_rfl) d0 c0 ct0 0
  · simpa only [Nat.add_zero] using ckksMetaBootstrapResidues_eq (ℓ_out := 0) (r := 0) (top := 1)
      P2 (witK0 P2 1) d0 c0 1 (fun _ => 0) (fun _ => d0) (fun _ => c0)
      (fun _ _ h => h.elim (fun hgt => by simp [P2] at hgt) (fun ⟨_, _, hk⟩ => absurd rfl hk))
      (fun _ _ => le_rfl) ct0
  · simpa only [Nat.zero_add, Nat.add_zero] using ckksArcsinBootstrap3Residues_eq (ℓ_out := 0)
      (r := 0) (top := 3) P2 (witK0 P2 3) (fun _ _ h => by simp [P2] at h) (fun _ _ => le_rfl)
      d0 c0 ct0
  · simpa only [Nat.zero_add, Nat.add_zero] using ckksArcsinBootstrap5Residues_eq (ℓ_out := 0)
      (r := 0) (top := 4) P2 (witK0 P2 4) (fun _ _ h => by simp [P2] at h) (fun _ _ => le_rfl)
      d0 c0 ct0

-- Boundary agreement at `P.q L_top = 1, q₀ = 0` for `decode_ckksSparseBootstrapDecryptResidues`.
private example :
    let PZ : LeveledParams 1 := ⟨fun ℓ => if ℓ = 0 then 16 else 1, fun ℓ => by split_ifs <;> decide,
       fun ℓ => if ℓ = 0 then 16 else 1, fun ℓ => by split_ifs <;> norm_num,
       fun ℓ => by cases ℓ <;> simp, 2, fun _ => 2, fun ℓ => by split_ifs <;> decide, 1, 1, 1⟩
    let d0 : BootstrapDiags 1 := ⟨fun _ _ => 0, fun _ _ => 0⟩
    let c0 : Fin (2 ^ (0 + 0)) → ℝ := ![0]
    let ekZ : SparseEncapKeys 1 0 (PZ.q 1) ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
      ⟨⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
    let s1 : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![-1, 0]
    let a1 : Negacyclic (ZMod 0) 2 := Negacyclic.ofCoeffs ![0, 1]
    let z2 := List.ofFn (0 : Negacyclic ℤ 2).coeffs
    decode (pow_ne_zero 1 two_ne_zero) (PZ.Δ 0) (Negacyclic.ofCoeffs fun i =>
        (ckksSparseBootstrapDecryptResidues (2 ^ 1) 0 0 0 0 0 (sparseEncapKeysResidues ekZ)
          (bootstrapKeysResidues PZ (witK0 PZ 1) 1) (bootstrapDiagsResidues d0)
          (chebBSGSLeafCoeffs PZ 0 0 0 c0) (List.ofFn s1.coeffs) (polyResidues a1.coeffs)
          z2 z2).getD i.val 0) =
      decrypt (pow_ne_zero 1 two_ne_zero) (PZ.Δ 0) (castPoly (q := PZ.q 0) s1)
        (ckksSparseBootstrap (r := 0) PZ ekZ (witK0 PZ 1) d0 c0
          (encrypt (castPoly s1) a1 0 0)) := by
  intro PZ d0 c0 ekZ s1 a1 z2
  simpa only [Nat.add_zero] using
    decode_ckksSparseBootstrapDecryptResidues_eq_decrypt (ℓ_out := 0) (r := 0) (top := 1) PZ
      (PZ.Δ 0) ekZ (witK0 PZ 1) (fun _ _ _ h => absurd rfl h) (fun _ _ _ => le_rfl) d0 c0 s1 a1 0 0

-- Boundary agreements at `m = 0, q₀ = 0, top = 0`.
private example :
    let P0 : LeveledParams 0 :=
      ⟨fun _ => 2, fun _ => by decide, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       2, fun _ => 2, fun _ => by decide, 1, 1, 1⟩
    let d00 : BootstrapDiags 0 := ⟨fun _ _ => 0, fun _ _ => 0⟩
    let c0 : Fin (2 ^ (0 + 0)) → ℝ := ![0]
    let ek0 : SparseEncapKeys 0 0 (P0.q 1) ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
      ⟨⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
    ckksSparseBootstrapDecryptResidues (2 ^ 0) 0 0 0 0 0 (sparseEncapKeysResidues ek0)
        (bootstrapKeysResidues P0 (witK0 P0 1) 0) (bootstrapDiagsResidues d00)
        (chebBSGSLeafCoeffs P0 0 0 0 c0) [0] [0] [0] [0] =
      List.ofFn (centerLiftPoly ((ckksSparseBootstrap (ℓ_out := 0) (r := 0) P0 ek0 (witK0 P0 1)
        d00 c0 (encrypt (q := 0) 0 0 0 0)).phase 0)).coeffs ∧
    ckksMetaBootstrapDecryptResidues (2 ^ 0) 0 0 0 0 0 1 (bootstrapKeysResidues P0 (witK0 P0 1) 0)
        (bootstrapDiagsResidues d00) (chebBSGSLeafCoeffs P0 0 0 0 c0) [] [0] [0] [0] [0] =
      List.ofFn (centerLiftPoly ((ckksMetaBootstrap (ℓ_out := 0) (r := 0) P0 (witK0 P0 1) 1
        d00 c0 0 Fin.elim0 Fin.elim0 Fin.elim0 (encrypt (q := 0) 0 0 0 0)).phase 0)).coeffs ∧
    ckksArcsinBootstrap3DecryptResidues (2 ^ 0) 0 0 0 0 0 (bootstrapKeysResidues P0 (witK0 P0 3) 0)
        (bootstrapDiagsResidues d00) (chebBSGSLeafCoeffs P0 0 0 2 c0) (round (P0.Δ 2 * (1 / 6)))
        [0] [0] [0] [0] =
      List.ofFn (centerLiftPoly ((ckksArcsinBootstrap3 (ℓ_out := 0) (r := 0) P0 (witK0 P0 3)
        d00 c0 (encrypt (q := 0) 0 0 0 0)).phase 0)).coeffs ∧
    ckksArcsinBootstrap5DecryptResidues (2 ^ 0) 0 0 0 0 0 (bootstrapKeysResidues P0 (witK0 P0 4) 0)
        (bootstrapDiagsResidues d00) (chebBSGSLeafCoeffs P0 0 0 3 c0) (round (P0.Δ 2 * (1 / 6)))
        (round (P0.Δ 3 * (3 / 40))) [0] [0] [0] [0] =
      List.ofFn (centerLiftPoly ((ckksArcsinBootstrap5 (ℓ_out := 0) (r := 0) P0 (witK0 P0 4)
        d00 c0 (encrypt (q := 0) 0 0 0 0)).phase 0)).coeffs := by
  intro P0 d00 c0 ek0
  have hz1 : List.ofFn (0 : Negacyclic ℤ (2 ^ 0)).coeffs = [0] := by decide
  have hz0 : ∀ (a : Negacyclic (ZMod 0) (2 ^ 0)), a = 0 → polyResidues a.coeffs = [0] := by
    rintro _ rfl
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero, hz1, hz0 0 rfl, map_zero] using
      ckksSparseBootstrapDecryptResidues_eq (ℓ_out := 0) (r := 0) (top := 0) P0 ek0
        (witK0 P0 1) (fun h => absurd rfl h) (fun h => absurd rfl h) d00 c0 0 0 0 0
  · simpa only [Nat.add_zero, hz1, hz0 0 rfl, map_zero, List.ofFn_zero] using
      ckksMetaBootstrapDecryptResidues_eq (ℓ_out := 0) (r := 0) (top := 0) (q₀ := 0) P0
        (witK0 P0 1) (fun h => absurd rfl h) (fun h => absurd rfl h) d00 c0
        Fin.elim0 Fin.elim0 Fin.elim0 0 0 0 0
  · simpa only [Nat.zero_add, Nat.add_zero, hz1, hz0 0 rfl, map_zero] using
      ckksArcsinBootstrap3DecryptResidues_eq (ℓ_out := 0) (r := 0) (top := 0) (q₀ := 0) P0
        (witK0 P0 3) (fun h => absurd rfl h) (fun h => absurd rfl h) d00 c0 0 0 0 0
  · simpa only [Nat.zero_add, Nat.add_zero, hz1, hz0 0 rfl, map_zero] using
      ckksArcsinBootstrap5DecryptResidues_eq (ℓ_out := 0) (r := 0) (top := 0) (q₀ := 0) P0
        (witK0 P0 4) (fun h => absurd rfl h) (fun h => absurd rfl h) d00 c0 0 0 0 0

-- Boundary agreements at `P.q ℓ_out = 1, top = 0 < ℓ_out = 1` across Sparse, Meta, and Arcsin.
private example :
    let P1 : LeveledParams 1 := ⟨fun ℓ => if ℓ = 1 then 1 else 2, fun ℓ => by split_ifs <;> decide,
       fun ℓ => if ℓ = 0 then 1 / 2 else if ℓ = 1 then 1 / 2 else 1,
       fun ℓ => by split_ifs <;> norm_num,
       fun ℓ => by rcases ℓ with _ | _ | _ <;> norm_num,
       2, fun _ => 2, fun ℓ => by split_ifs <;> decide, 1, 1, 1⟩
    let k1 (L : ℕ) : BootstrapKeys P1 L 1 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
      ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, fun _ => ⟨fun _ => ⟨0, 0⟩⟩,
       ⟨fun _ => ⟨0, 0⟩⟩, fun _ => ⟨fun _ => ⟨0, 0⟩⟩⟩
    let ek1 : SparseEncapKeys 1 0 (P1.q 2) ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
      ⟨⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
    let d0 : BootstrapDiags 1 := ⟨fun _ _ => 0, fun _ _ => 0⟩
    let c0 : Fin (2 ^ (0 + 0)) → ℝ := ![0]
    let ct0 : Ciphertext 2 0 := ⟨0, 0⟩
    ckksSparseBootstrapResidues (2 ^ 1) 0 0 0 1 0 (sparseEncapKeysResidues ek1)
        (bootstrapKeysResidues P1 (k1 2) 0) (bootstrapDiagsResidues d0)
        (chebBSGSLeafCoeffs P1 0 0 1 c0) (ctResidues ct0) =
      ctResidues (ckksSparseBootstrap (ℓ_out := 1) (r := 0) P1 ek1 (k1 2) d0 c0 ct0) ∧
    ckksMetaBootstrapResidues (2 ^ 1) 0 0 0 1 0 1 (bootstrapKeysResidues P1 (k1 2) 0)
        (bootstrapDiagsResidues d0) (chebBSGSLeafCoeffs P1 0 0 1 c0) [] (ctResidues ct0) =
      ctResidues (ckksMetaBootstrap (ℓ_out := 1) (r := 0) P1 (k1 2) 1 d0 c0 0
        Fin.elim0 Fin.elim0 Fin.elim0 ct0) ∧
    ckksArcsinPoly3Residues (2 ^ 1) 1 (leveledKeysResidues P1 (k1 4).rlk 0)
        (round (P1.Δ 3 * (1 / 6))) (ctResidues (0 : Ciphertext 2 (P1.q 3))) =
      ctResidues (ckksArcsinPoly3 P1 (k1 4).rlk 1 0) ∧
    ckksArcsinPoly5Residues (2 ^ 1) 1 (leveledKeysResidues P1 (k1 5).rlk 0)
        (round (P1.Δ 3 * (1 / 6))) (round (P1.Δ 4 * (3 / 40)))
        (ctResidues (0 : Ciphertext 2 (P1.q 4))) = ctResidues (ckksArcsinPoly5 P1 (k1 5).rlk 1 0) ∧
    ckksArcsinBootstrap3Residues (2 ^ 1) 0 0 0 1 0 (bootstrapKeysResidues P1 (k1 4) 0)
        (bootstrapDiagsResidues d0) (chebBSGSLeafCoeffs P1 0 0 3 c0)
        (round (P1.Δ 3 * (1 / 6))) (ctResidues ct0) =
      ctResidues (ckksArcsinBootstrap3 (ℓ_out := 1) (r := 0) P1 (k1 4) d0 c0 ct0) ∧
    ckksArcsinBootstrap5Residues (2 ^ 1) 0 0 0 1 0 (bootstrapKeysResidues P1 (k1 5) 0)
        (bootstrapDiagsResidues d0) (chebBSGSLeafCoeffs P1 0 0 4 c0)
        (round (P1.Δ 3 * (1 / 6))) (round (P1.Δ 4 * (3 / 40))) (ctResidues ct0) =
      ctResidues (ckksArcsinBootstrap5 (ℓ_out := 1) (r := 0) P1 (k1 5) d0 c0 ct0) := by
  intro P1 k1 ek1 d0 c0 ct0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero] using
      ckksSparseBootstrapResidues_eq (ℓ_out := 1) (r := 0) (top := 0) P1 ek1 (k1 2)
        (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) d0 c0 ct0
  · simpa only [Nat.add_zero, List.ofFn_zero] using
      ckksMetaBootstrapResidues_eq (ℓ_out := 1) (r := 0) (top := 0) P1 (k1 2) d0 c0 0
        Fin.elim0 Fin.elim0 Fin.elim0 (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) ct0
  · exact ckksArcsinPoly3Residues_eq (top := 0) P1 (k1 4).rlk (fun h => absurd rfl h) 0
  · exact ckksArcsinPoly5Residues_eq (top := 0) P1 (k1 5).rlk (fun h => absurd rfl h) 0
  · simpa only [Nat.add_zero] using
      ckksArcsinBootstrap3Residues_eq (ℓ_out := 1) (r := 0) (top := 0) P1 (k1 4)
        (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) d0 c0 ct0
  · simpa only [Nat.add_zero] using
      ckksArcsinBootstrap5Residues_eq (ℓ_out := 1) (r := 0) (top := 0) P1 (k1 5)
        (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) d0 c0 ct0

private def witD1 : BootstrapDiags 1 :=
  ⟨fun _ _ => Negacyclic.ofCoeffs ![1, 0], fun _ _ => Negacyclic.ofCoeffs ![1, 0]⟩

private theorem witK0_ksk_eq {m L : ℕ} (P : LeveledParams m) :
    let z := List.replicate 2 (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0)
    kskFamilyResidues (witK0 P L).rotS2c = List.replicate (2 ^ m / 2) z ∧
    kskFamilyResidues (witK0 P L).rotC2s = List.replicate (2 ^ m / 2) z ∧
    kskResidues (witK0 P L).ckC2s = z := by
  have hv : ∀ q : ℕ, @ZMod.val q 0 = 0 := fun q => by cases q <;> rfl
  refine ⟨?_, ?_, ?_⟩ <;> simp [kskFamilyResidues, kskResidues, ctResidues, polyResidues, witK0, hv]

private theorem witD_fields {m : ℕ} (d : BootstrapDiags m) (a b c e : List (List ℤ))
    (h : bootstrapDiagsResidues d = ⟨a, b, c, e⟩) :
    (List.ofFn fun j => List.ofFn (d.diagC2s false j).coeffs) = a ∧
    (List.ofFn fun j => List.ofFn (d.diagC2s true j).coeffs) = b ∧
    (List.ofFn fun j => List.ofFn (d.diagS2c false j).coeffs) = c ∧
    (List.ofFn fun j => List.ofFn (d.diagS2c true j).coeffs) = e :=
  ⟨congrArg CKKSBootstrapDiagsResidues.c2sLo h, congrArg CKKSBootstrapDiagsResidues.c2sHi h,
   congrArg CKKSBootstrapDiagsResidues.s2cLo h, congrArg CKKSBootstrapDiagsResidues.s2cHi h⟩

private theorem witP4_lev (P : LeveledParams 1) (L n : ℕ) :
    leveledKeysResidues P (witK0 P L).rlk n = (bootstrapKeysResidues P (witK0 P L) n).leveled := rfl

private theorem witP4_aux (P : LeveledParams 1) (hP : IsP4 P) :
    bootstrapDiagsResidues witD1 = ⟨[[1, 0]], [[1, 0]], [[1, 0]], [[1, 0]]⟩ ∧
    (∀ j, chebBSGSLeafCoeffs P 0 0 j (![1 / 2] : Fin (2 ^ (0 + 0)) → ℝ) = [[1]]) ∧
    (∀ j, chebBSGSLeafCoeffs P 1 0 j (![0, 1] : Fin (2 ^ (1 + 0)) → ℝ) = [[0, 2]]) ∧
    round (P.Δ 2 * (1 / 6)) = 0 ∧ round (P.Δ 3 * (3 / 40)) = 0 := by
  have hΔ := hP.2.1
  have hl0 (j : ℕ) : chebBSGSLeafCoeffs P 0 0 j (![1 / 2] : Fin (2 ^ (0 + 0)) → ℝ) = [[1]] := by
    simp only [chebBSGSLeafCoeffs, hΔ, List.ofFn_succ, List.ofFn_zero]
    norm_num
  have hl1 (j : ℕ) : chebBSGSLeafCoeffs P 1 0 j (![0, 1] : Fin (2 ^ (1 + 0)) → ℝ) = [[0, 2]] := by
    simp only [chebBSGSLeafCoeffs, hΔ, List.ofFn_succ, List.ofFn_zero]
    norm_num
  exact ⟨by simp [bootstrapDiagsResidues, witD1, List.ofFn_succ, List.ofFn_zero], hl0, hl1,
    by
      rw [hΔ]
      norm_num,
    by
      rw [hΔ]
      norm_num⟩

-- Concrete `htop` guard separations (`top = L_top - 1`) for Sparse, MetaStep, and ArcsinPoly{3,5}.
private example :
    ∃ P : LeveledParams 1, let ek : SparseEncapKeys 1 17 (P.q 1) ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
        ⟨⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
      let c0 : Fin (2 ^ (0 + 0)) → ℝ := ![1 / 2]
      let ct17 : Ciphertext 2 17 := ⟨0, Negacyclic.ofCoeffs ![1, 0]⟩
      let ct2 : Ciphertext 2 (P.q 2) := ⟨0, Negacyclic.ofCoeffs ![1, 0]⟩
      let ct3 : Ciphertext 2 (P.q 3) := ⟨0, Negacyclic.ofCoeffs ![1, 0]⟩
      ckksSparseBootstrapResidues 2 0 0 0 0 17 (sparseEncapKeysResidues ek)
          (bootstrapKeysResidues P (witK0 P 1) 0) (bootstrapDiagsResidues witD1)
          (chebBSGSLeafCoeffs P 0 0 0 c0) (ctResidues ct17) ≠
        ctResidues (ckksSparseBootstrap (ℓ_out := 0) (r := 0) P ek (witK0 P 1) witD1 c0 ct17) ∧
      ckksMetaBootstrapStepResidues 2 0 0 0 0 17 1 0 (bootstrapKeysResidues P (witK0 P 1) 0)
          (bootstrapDiagsResidues witD1) (chebBSGSLeafCoeffs P 0 0 0 c0) (ctResidues ct17)
          ([0, 0], [0, 0]) ≠
        ctResidues (ckksMetaBootstrapStep (ℓ_out := 0) (r := 0) P (witK0 P 1) witD1 c0 1 0 ct17 0) ∧
      ckksArcsinPoly3Residues 2 0 (leveledKeysResidues P (witK0 P 2).rlk 1)
          (round (P.Δ 2 * (1 / 6))) (ctResidues ct2) ≠
        ctResidues (ckksArcsinPoly3 P (witK0 P 2).rlk 0 ct2) ∧
      ckksArcsinPoly5Residues 2 0 (leveledKeysResidues P (witK0 P 3).rlk 2)
          (round (P.Δ 2 * (1 / 6))) (round (P.Δ 3 * (3 / 40))) (ctResidues ct3) ≠
        ctResidues (ckksArcsinPoly5 P (witK0 P 3).rlk 0 ct3) := by
  obtain ⟨P, hP⟩ := witP4_exists
  obtain ⟨hdd, hl, _, hc16, hc340⟩ := witP4_aux P hP
  refine ⟨P, ?_⟩
  intro ek c0 ct17 ct2 ct3
  have hct_e1 (q : ℕ) (hq : 1 < q) :
      ctResidues (⟨0, Negacyclic.ofCoeffs ![1, 0]⟩ : Ciphertext 2 q) = ([0, 0], [1, 0]) := by
    have : Fact (1 < q) := ⟨hq⟩
    simp [ctResidues, polyResidues, List.ofFn_succ, List.ofFn_zero, ZMod.val_one]
  have hek_z : sparseEncapKeysResidues ek = ⟨2, 2, [([0, 0], [0, 0]), ([0, 0], [0, 0])],
      2, 2, [([0, 0], [0, 0]), ([0, 0], [0, 0])]⟩ := by
    simp [sparseEncapKeysResidues, kskResidues, ctResidues, polyResidues, ek]
  have h17 : 1 < 17 := by decide
  have hqP (k : ℕ) : 1 < P.q k := by
    rw [hP.1]
    exact Nat.one_lt_pow (by omega) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ckksSparseBootstrapResidues_eq (ℓ_out := 0) (r := 0) (top := 1) P ek (witK0 P 1)
      (fun _ _ _ => by decide) (fun _ _ => le_rfl) witD1 c0 ct17,
      hek_z, witP4_keys_eq P hP 1 0, witP4_keys_eq P hP 1 1, hdd, hl, hct_e1 17 h17]
    decide +kernel
  · have h0 : ctResidues (0 : Ciphertext 2 (P.q 0)) = ([0, 0], [0, 0]) := by simp [ctResidues_zero]
    rw [← h0, ← ckksMetaBootstrapStepResidues_eq (ℓ_out := 0) (r := 0) (top := 1) P (witK0 P 1)
        (fun _ _ hM _ => absurd rfl hM) (fun _ _ => le_rfl) witD1 c0 ct17 0,
      witP4_keys_eq P hP 1 0, witP4_keys_eq P hP 1 1, hdd, hl, hct_e1 17 h17, h0]
    decide +kernel
  · rw [← ckksArcsinPoly3Residues_eq (top := 2) P (witK0 P 2).rlk (fun _ => le_rfl) ct2,
      witP4_lev P 2 1, witP4_lev P 2 2, witP4_keys_eq P hP 2 1, witP4_keys_eq P hP 2 2, hc16,
      hct_e1 (P.q 2) (hqP 2)]
    decide +kernel
  · rw [← ckksArcsinPoly5Residues_eq (top := 3) P (witK0 P 3).rlk (fun _ => le_rfl) ct3,
      witP4_lev P 3 2, witP4_lev P 3 3, witP4_keys_eq P hP 3 2, witP4_keys_eq P hP 3 3, hc16,
      hc340, hct_e1 (P.q 3) (hqP 3)]
    decide +kernel

-- Concrete `htop` (`top = L_top - 1`) guard separations for Meta, Arcsin3, and Arcsin5.
private example :
    ∃ P : LeveledParams 1, let c0 : Fin (2 ^ (0 + 0)) → ℝ := ![1 / 2]
      let ct17 : Ciphertext 2 17 := ⟨0, Negacyclic.ofCoeffs ![1, 0]⟩
      ckksMetaBootstrapResidues 2 0 0 0 0 17 1 (bootstrapKeysResidues P (witK0 P 1) 0)
          (bootstrapDiagsResidues witD1) (chebBSGSLeafCoeffs P 0 0 0 c0) [] (ctResidues ct17) ≠
        ctResidues (ckksMetaBootstrap (ℓ_out := 0) (r := 0) P (witK0 P 1) 1 witD1 c0 0
          Fin.elim0 Fin.elim0 Fin.elim0 ct17) ∧
      ckksArcsinBootstrap3Residues 2 0 0 0 0 17 (bootstrapKeysResidues P (witK0 P 3) 2)
          (bootstrapDiagsResidues witD1) (chebBSGSLeafCoeffs P 0 0 2 c0)
          (round (P.Δ 2 * (1 / 6))) (ctResidues ct17) ≠
        ctResidues (ckksArcsinBootstrap3 (ℓ_out := 0) (r := 0) P (witK0 P 3) witD1 c0 ct17) ∧
      ckksArcsinBootstrap5Residues 2 0 0 0 0 17 (bootstrapKeysResidues P (witK0 P 4) 3)
          (bootstrapDiagsResidues witD1) (chebBSGSLeafCoeffs P 0 0 3 c0)
          (round (P.Δ 2 * (1 / 6))) (round (P.Δ 3 * (3 / 40))) (ctResidues ct17) ≠
        ctResidues (ckksArcsinBootstrap5 (ℓ_out := 0) (r := 0) P (witK0 P 4) witD1 c0 ct17) := by
  obtain ⟨P, hP⟩ := witP4_exists
  obtain ⟨hdd, hl, _, hc16, hc340⟩ := witP4_aux P hP
  refine ⟨P, ?_⟩
  intro c0 ct17
  refine ⟨?_, ?_, ?_⟩
  · rw [← ckksMetaBootstrapResidues_eq (ℓ_out := 0) (r := 0) (top := 1) P (witK0 P 1) witD1
      c0 0 Fin.elim0 Fin.elim0 Fin.elim0 (fun _ _ _ => by decide) (fun _ _ => le_rfl) ct17,
      witP4_keys_eq P hP 1 0, witP4_keys_eq P hP 1 1, hdd, hl, List.ofFn_zero,
      show ctResidues ct17 = ([0, 0], [1, 0]) by decide]
    decide +kernel
  · rw [← ckksArcsinBootstrap3Residues_eq (ℓ_out := 0) (r := 0) (top := 3) P (witK0 P 3)
      (fun _ _ _ => by decide) (fun _ _ => le_rfl) witD1 c0 ct17,
      witP4_keys_eq P hP 3 2, witP4_keys_eq P hP 3 3, hdd, hl, hc16,
      show ctResidues ct17 = ([0, 0], [1, 0]) by decide]
    decide +kernel
  · rw [← ckksArcsinBootstrap5Residues_eq (ℓ_out := 0) (r := 0) (top := 4) P (witK0 P 4)
      (fun _ _ _ => by decide) (fun _ _ => le_rfl) witD1 c0 ct17,
      witP4_keys_eq P hP 4 3, witP4_keys_eq P hP 4 4, hdd, hl, hc16, hc340,
      show ctResidues ct17 = ([0, 0], [1, 0]) by decide]
    decide +kernel

-- Concrete `hq₀` (`q₀ = 0, 2 < P.q L_top`) guard separations for Meta, Arcsin3, and Arcsin5.
private example :
    ∃ P : LeveledParams 1, let c1 : Fin (2 ^ (1 + 0)) → ℝ := ![0, 1]
      let ctN : Ciphertext 2 0 := ⟨0, Negacyclic.ofCoeffs ![-1, 0]⟩
      ckksMetaBootstrapResidues 2 1 0 0 0 0 1 (bootstrapKeysResidues P (witK0 P 2) 2)
          (bootstrapDiagsResidues witD1) (chebBSGSLeafCoeffs P 1 0 0 c1) [] (ctResidues ctN) ≠
        ctResidues (ckksMetaBootstrap (ℓ_out := 0) (r := 0) P (witK0 P 2) 1 witD1 c1 0
          Fin.elim0 Fin.elim0 Fin.elim0 ctN) ∧
      ckksArcsinBootstrap3Residues 2 1 0 0 0 0 (bootstrapKeysResidues P (witK0 P 4) 4)
          (bootstrapDiagsResidues witD1) (chebBSGSLeafCoeffs P 1 0 2 c1)
          (round (P.Δ 2 * (1 / 6))) (ctResidues ctN) ≠
        ctResidues (ckksArcsinBootstrap3 (ℓ_out := 0) (r := 0) P (witK0 P 4) witD1 c1 ctN) ∧
      ckksArcsinBootstrap5Residues 2 1 0 0 0 0 (bootstrapKeysResidues P (witK0 P 5) 5)
          (bootstrapDiagsResidues witD1) (chebBSGSLeafCoeffs P 1 0 3 c1)
          (round (P.Δ 2 * (1 / 6))) (round (P.Δ 3 * (3 / 40))) (ctResidues ctN) ≠
        ctResidues (ckksArcsinBootstrap5 (ℓ_out := 0) (r := 0) P (witK0 P 5) witD1 c1 ctN) := by
  obtain ⟨P, hP⟩ := witP4_exists
  obtain ⟨hdd, _, hl1, hc16, hc340⟩ := witP4_aux P hP
  refine ⟨P, ?_⟩
  intro c1 ctN
  have hmr (k m : ℕ) (hm : ZMod.val ((-1 : ℤ) : ZMod (2 ^ (4 + k))) = m) :
      ctResidues (modRaise 0 (P.q k) ctN) = ([0, 0], [m, 0]) := by
    have : NeZero (P.q k) := ⟨(P.q_pos k).ne'⟩
    change ([ZMod.val ((0 : ZMod 0).valMinAbs : ZMod (P.q k)), ZMod.val ((0 : ZMod 0).valMinAbs :
      ZMod (P.q k))], [ZMod.val ((-1 : ZMod 0).valMinAbs : ZMod (P.q k)),
      ZMod.val ((0 : ZMod 0).valMinAbs : ZMod (P.q k))]) = ([0, 0], [m, 0])
    rw [show (0 : ZMod 0).valMinAbs = 0 from rfl, Int.cast_zero, ZMod.val_zero,
      show (-1 : ZMod 0).valMinAbs = -1 from rfl, hP.1, hm]
  have hctN : ctResidues ctN = ([0, 0], [1, 0]) := by simp [ctResidues, polyResidues, ctN, ZMod.val]
  obtain ⟨hd_lo, hd_hi, hs_lo, hs_hi⟩ := witD_fields witD1 _ _ _ _ hdd
  refine ⟨?_, ?_, ?_⟩
  · rw [ckksMetaBootstrap, ckksBootstrap_eq_fromRaised,
      ← ckksBootstrapFromRaisedResidues_eq (ℓ_out := 0) (r := 0) (top := 2) P (witK0 P 2)
        (fun _ _ => le_rfl) witD1 c1 _, hmr 2 63 (by decide), witP4_keys_eq P hP 2 2, hdd, hl1,
      hctN]
    decide +kernel
  · obtain ⟨kr, kc, kk⟩ := witK0_ksk_eq (L := 4) P
    rw [ckksArcsinBootstrap3_def, ← slotToCoeffResidues_eq (fun _ => (P.q_pos _).ne')]
    repeat rw [← ckksArcsinPoly3Residues_eq (ℓ := 0) (top := 4) P (witK0 P 4).rlk
      (fun _ => by decide)]
    repeat rw [← ckksEvalModResidues_eq P (witK0 P 4).rlk (fun _ => le_rfl)]
    repeat rw [← coeffToSlotHalfResidues_eq (fun _ => (P.q_pos _).ne')]
    rw [hmr 4 255 (by decide), witP4_lev P 4 4, witP4_keys_eq P hP 4 4, kr, kc, kk,
      show P.q (0 + 2 + 0 + 1 + 0 + 1) = 256 from hP.1 4, show P.q 0 = 16 from hP.1 0, hd_lo,
      hd_hi, hs_lo, hs_hi, hdd, hl1, show round (P.Δ (0 + 2) * (1 / 6)) = 0 from hc16, hctN]
    decide +kernel
  · obtain ⟨kr, kc, kk⟩ := witK0_ksk_eq (L := 5) P
    rw [ckksArcsinBootstrap5_def, ← slotToCoeffResidues_eq (fun _ => (P.q_pos _).ne')]
    repeat rw [← ckksArcsinPoly5Residues_eq (ℓ := 0) (top := 5) P (witK0 P 5).rlk
      (fun _ => by decide)]
    repeat rw [← ckksEvalModResidues_eq P (witK0 P 5).rlk (fun _ => le_rfl)]
    repeat rw [← coeffToSlotHalfResidues_eq (fun _ => (P.q_pos _).ne')]
    rw [hmr 5 511 (by decide), witP4_lev P 5 5, witP4_keys_eq P hP 5 5, kr, kc, kk,
      show P.q (0 + 3 + 0 + 1 + 0 + 1) = 512 from hP.1 5, show P.q 0 = 16 from hP.1 0, hd_lo,
      hd_hi, hs_lo, hs_hi, hdd, hl1, show round (P.Δ (0 + 2) * (1 / 6)) = 0 from hc16,
      show round (P.Δ (0 + 3) * (3 / 40)) = 0 from hc340, hctN]
    decide +kernel

-- `m = 2` leveled parameters (`P.q L = 2`, `P.q k = 8` for `k < L`) for sharp `hq₀` witnesses.
private abbrev IsP8 (L : ℕ) (P : LeveledParams 2) : Prop :=
  (∀ ℓ, P.q ℓ = if ℓ < L then 8 else if ℓ = L then 2 else 4) ∧
  (∀ ℓ, P.Δ ℓ = if ℓ = L then 1 / 2 else 1) ∧ P.b = 2 ∧ (∀ ℓ, P.ksLen ℓ = 2)

private theorem witP8_exists (L : ℕ) : ∃ P : LeveledParams 2, IsP8 L P :=
  ⟨⟨fun ℓ => if ℓ < L then 8 else if ℓ = L then 2 else 4, fun _ => by split_ifs <;> decide,
    fun ℓ => if ℓ = L then 1 / 2 else 1, fun _ => by split_ifs <;> norm_num,
    fun ℓ => by
      by_cases h1 : ℓ + 1 < L
      · simp [show ℓ < L by omega, h1, (show ℓ < L by omega).ne, h1.ne]
      · by_cases h2 : ℓ + 1 = L
        · simp [show ℓ < L by omega, h2, (show ℓ < L by omega).ne]
          norm_num
        · by_cases h3 : ℓ = L
          · subst h3
            simp [show ¬(ℓ + 1 < ℓ) by omega]
            norm_num
          · simp [show ¬(ℓ < L) by omega, h3, h1, h2],
    2, fun _ => 2, fun _ => by split_ifs <;> decide, 1, 1, 1⟩,
   fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl⟩

private def witD2 : BootstrapDiags 2 := let g (b : Bool) (j : Fin (2 ^ 2 / 2)) : Negacyclic ℤ 4 :=
    if b = false then
      if j.val = 0 then Negacyclic.ofCoeffs ![1, 0, 0, 0] else Negacyclic.ofCoeffs ![0, 1, 0, 0]
    else 0
  ⟨g, g⟩

private theorem witP8_keys_eq {L : ℕ} (P : LeveledParams 2) (hP : IsP8 L P) :
    bootstrapKeysResidues P (witK0 P L) L =
      ⟨⟨List.ofFn fun j : Fin (L + 1) => if j.val < L then 8 else if j.val = L then 2 else 4,
        List.replicate (L + 1) 1, 2, List.replicate (L + 1) 2,
        List.replicate (L + 1) [([0, 0, 0, 0], [0, 0, 0, 0]), ([0, 0, 0, 0], [0, 0, 0, 0])]⟩,
       2, 2, List.replicate 2 [([0, 0, 0, 0], [0, 0, 0, 0]), ([0, 0, 0, 0], [0, 0, 0, 0])],
       [([0, 0, 0, 0], [0, 0, 0, 0]), ([0, 0, 0, 0], [0, 0, 0, 0])],
       2, 2, List.replicate 2 [([0, 0, 0, 0], [0, 0, 0, 0]), ([0, 0, 0, 0], [0, 0, 0, 0])]⟩ := by
  obtain ⟨hQ, hΔ, hb, hks⟩ := hP
  have hd : (List.ofFn fun j : Fin (L + 1) => round (P.Δ j)) = List.replicate (L + 1) 1 :=
    List.ext_getElem (by simp) fun i _ _ => by
      simp only [List.getElem_ofFn, List.getElem_replicate, hΔ]
      split_ifs <;> norm_num
  have hksL : (List.ofFn fun j : Fin (L + 1) => P.ksLen j) = List.replicate (L + 1) 2 := by
    rw [show (List.ofFn fun j : Fin (L + 1) => P.ksLen j) = List.ofFn fun _ : Fin (L + 1) => 2
      by simp only [hks], List.ofFn_const]
  have hv : ∀ q : ℕ, @ZMod.val q 0 = 0 := fun q => by cases q <;> rfl
  simp only [bootstrapKeysResidues, leveledKeysResidues, kskFamilyResidues, kskResidues,
    ctResidues, polyResidues, witK0, Nat.reducePow,
    show ∀ q : ℕ, (0 : Negacyclic (ZMod q) 4).coeffs = fun _ => 0 from fun _ => rfl,
    hd, hksL, List.ofFn_const, List.replicate_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [hv]
  simp only [hQ, hb, hks, List.ofFn_const, Fin.val_zero, Fin.val_succ]
  rfl

private theorem witD2_eq :
    bootstrapDiagsResidues witD2 = ⟨[[1, 0, 0, 0], [0, 1, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0]],
       [[1, 0, 0, 0], [0, 1, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0]]⟩ := by
  simp [bootstrapDiagsResidues, witD2, List.ofFn_succ, List.ofFn_zero]

private theorem witP8_leaf {L : ℕ} (P : LeveledParams 2) (hP : IsP8 L P) (j : ℕ)
    (hj : j + 1 ≠ L) : chebBSGSLeafCoeffs P 1 0 j ![0, 1] = [[0, 1]] := by
  simp only [chebBSGSLeafCoeffs, hP.2.1, hj, ↓reduceIte, List.ofFn_succ, List.ofFn_zero]
  norm_num

private theorem witP8_ek_exists (P : LeveledParams 2) (hP : IsP8 2 P) :
    ∃ ek : SparseEncapKeys 2 0 (P.q 2) ⟨2, 2, 1⟩ ⟨2, 2, 1⟩, sparseEncapKeysResidues ek =
        ⟨2, 2, [([0, 0, 0, 0], [0, 1, 0, 0]), ([0, 0, 0, 0], [0, 0, 0, 0])],
         2, 2, [([0, 0, 0, 0], [0, 0, 0, 0]), ([0, 0, 0, 0], [0, 0, 0, 0])]⟩ ∧
      ∀ ct : Ciphertext 4 0, (ct = ⟨Negacyclic.ofCoeffs ![1, 0, 0, 0], 0⟩ ∨
          ct = ⟨0, Negacyclic.ofCoeffs ![0, -1, 0, 0]⟩) →
        ctResidues (sparseEncapsulate ek ct) = ([0, 0, 0, 0], [0, 1, 0, 0]) := by
  have hspGen : ∀ (q : ℕ) (_ : q = 2) (ct : Ciphertext 4 0),
      (ct = ⟨Negacyclic.ofCoeffs ![1, 0, 0, 0], 0⟩ ∨
        ct = ⟨0, Negacyclic.ofCoeffs ![0, -1, 0, 0]⟩) →
      ctResidues (sparseEncapsulate
        (⟨⟨fun i => if i = 0 then ⟨0, Negacyclic.ofCoeffs ![0, 1, 0, 0]⟩ else ⟨0, 0⟩⟩,
          ⟨fun _ => ⟨0, 0⟩⟩⟩ : SparseEncapKeys 2 0 q ⟨2, 2, 1⟩ ⟨2, 2, 1⟩) ct) =
        ([0, 0, 0, 0], [0, 1, 0, 0]) := by
    rintro q rfl ct (rfl | rfl) <;>
    · rw [sparseEncapsulate, keySwitch]
      simp only [Nat.reducePow, polyDecomp_zero]
      decide +kernel
  refine ⟨⟨⟨fun i => if i = 0 then ⟨0, Negacyclic.ofCoeffs ![0, 1, 0, 0]⟩ else ⟨0, 0⟩⟩,
    ⟨fun _ => ⟨0, 0⟩⟩⟩, by simp [sparseEncapKeysResidues, kskResidues, ctResidues, polyResidues],
    hspGen (P.q 2) (by simp [hP.1])⟩

private theorem witP8_step1_ne (P : LeveledParams 2) (hP : IsP8 2 P) :
    let ctB : Ciphertext 4 0 := ⟨0, Negacyclic.ofCoeffs ![0, 1, 0, 0]⟩
    ckksMetaBootstrapStepResidues 4 1 0 0 0 0 1 1 (bootstrapKeysResidues P (witK0 P 2) 2)
        (bootstrapDiagsResidues witD2) (chebBSGSLeafCoeffs P 1 0 0 ![0, 1]) (ctResidues ctB)
        ([0, 0, 0, 0], [0, 0, 0, 0]) ≠
      ctResidues (ckksMetaBootstrapStep (b := 1) (s := 0) (ℓ_out := 0) (r := 0) P (witK0 P 2) witD2
        (![0, 1] : Fin (2 ^ (1 + 0)) → ℝ) 1 1 ctB 0) := by
  intro ctB
  have hq2 : P.q 2 = 2 := by simp [hP.1]
  have hq0 : P.q 0 = 8 := by simp [hP.1]
  have : NeZero (P.q 0) := ⟨(P.q_pos 0).ne'⟩
  have hsub := ctSubResidues_eq (0 : Ciphertext 4 (P.q 0))
    (ckksBootstrap (b := 1) (s := 0) (ℓ_out := 0) (r := 0) P (witK0 P 2) witD2
      (![0, 1] : Fin (2 ^ (1 + 0)) → ℝ)
      (((1 : ℕ) : ZMod 0) • (modRaise (P.q 0) 0 (0 : Ciphertext 4 (P.q 0)) -
        ((1 : ℕ) : ZMod 0) • ctB)))
  rw [ckksMetaBootstrapStep_def, ← hsub, ctResidues_zero, ckksBootstrap_eq_fromRaised,
    ← ckksBootstrapFromRaisedResidues_eq (b := 1) (s := 0) (ℓ_out := 0) (r := 0) (top := 2) P
      (witK0 P 2) (fun _ _ => le_rfl) witD2 _ _,
    show ctResidues (modRaise 0 (P.q 2) (((1 : ℕ) : ZMod 0) •
      (modRaise (P.q 0) 0 (0 : Ciphertext 4 (P.q 0)) - ((1 : ℕ) : ZMod 0) • ctB))) =
      ([0, 0, 0, 0], [0, 1, 0, 0]) by
        rw [hq2, hq0]
        decide,
    hq0, witP8_keys_eq P hP, witD2_eq, witP8_leaf P hP 0 (by decide),
    show ctResidues ctB = ([0, 0, 0, 0], [0, 1, 0, 0]) by decide]
  decide +kernel

-- Sharp `hq₀` (`P.q L_top = 2, q₀ = 0`) separations for Sparse and MetaStep (`M = 1`).
private example :
    ∃ (P : LeveledParams 2) (ek : SparseEncapKeys 2 0 (P.q 2) ⟨2, 2, 1⟩ ⟨2, 2, 1⟩),
      let ctM : Ciphertext 4 0 := ⟨Negacyclic.ofCoeffs ![1, 0, 0, 0], 0⟩
      let ctB : Ciphertext 4 0 := ⟨0, Negacyclic.ofCoeffs ![0, 1, 0, 0]⟩
      ckksSparseBootstrapResidues 4 1 0 0 0 0 (sparseEncapKeysResidues ek)
          (bootstrapKeysResidues P (witK0 P 2) 2) (bootstrapDiagsResidues witD2)
          (chebBSGSLeafCoeffs P 1 0 0 ![0, 1]) (ctResidues ctM) ≠
        ctResidues (ckksSparseBootstrap (b := 1) (s := 0) (ℓ_out := 0) (r := 0) P ek (witK0 P 2)
          witD2 (![0, 1] : Fin (2 ^ (1 + 0)) → ℝ) ctM) ∧
      ckksMetaBootstrapStepResidues 4 1 0 0 0 0 1 1 (bootstrapKeysResidues P (witK0 P 2) 2)
          (bootstrapDiagsResidues witD2) (chebBSGSLeafCoeffs P 1 0 0 ![0, 1]) (ctResidues ctB)
          ([0, 0, 0, 0], [0, 0, 0, 0]) ≠
        ctResidues (ckksMetaBootstrapStep (b := 1) (s := 0) (ℓ_out := 0) (r := 0) P (witK0 P 2)
          witD2 (![0, 1] : Fin (2 ^ (1 + 0)) → ℝ) 1 1 ctB 0) := by
  obtain ⟨P, hP⟩ := witP8_exists 2
  obtain ⟨ek, hek, hsp⟩ := witP8_ek_exists P hP
  refine ⟨P, ek, ?_⟩
  intro ctM ctB
  refine ⟨?_, witP8_step1_ne P hP⟩
  rw [ckksSparseBootstrap_def, ← ckksBootstrapFromRaisedResidues_eq (b := 1) (s := 0) (ℓ_out := 0)
      (r := 0) (top := 2) P (witK0 P 2) (fun _ _ => le_rfl) witD2 _ _, hsp ctM (Or.inl rfl),
    hek, witP8_keys_eq P hP, witD2_eq, witP8_leaf P hP 0 (by decide),
    show ctResidues ctM = ([1, 0, 0, 0], [0, 0, 0, 0]) by decide]
  decide +kernel

-- Sharp `hq₀` (`P.q L_top = 2, q₀ = 0`) separation for Meta (`t = 1, M 0 = 1`).
private example :
    ∃ P : LeveledParams 2, let dZ : BootstrapDiags 2 := ⟨fun _ _ => 0, fun _ _ => 0⟩
      let ctB : Ciphertext 4 0 := ⟨0, Negacyclic.ofCoeffs ![0, 1, 0, 0]⟩
      ckksMetaBootstrapResidues 4 1 0 0 0 0 1 (bootstrapKeysResidues P (witK0 P 2) 2)
          (bootstrapDiagsResidues dZ) (chebBSGSLeafCoeffs P 1 0 0 ![0, 1])
          [metaStepResidues (b := 1) (s := 0) (ℓ_out := 0) (r := 0) P 1 witD2 ![0, 1]]
          (ctResidues ctB) ≠
        ctResidues (ckksMetaBootstrap (b := 1) (s := 0) (ℓ_out := 0) (r := 0) P (witK0 P 2) 1 dZ
          (![0, 1] : Fin (2 ^ (1 + 0)) → ℝ) 1 (fun _ => 1) (fun _ => witD2)
          (fun _ => (![0, 1] : Fin (2 ^ (1 + 0)) → ℝ)) ctB) := by
  obtain ⟨P, hP⟩ := witP8_exists 2
  refine ⟨P, ?_⟩
  intro dZ ctB
  have hctB : ctResidues ctB = ([0, 0, 0, 0], [0, 1, 0, 0]) := by decide
  have hdZ : bootstrapDiagsResidues dZ = ⟨[[0, 0, 0, 0], [0, 0, 0, 0]],
      [[0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0]],
      [[0, 0, 0, 0], [0, 0, 0, 0]]⟩ := by
    simp [bootstrapDiagsResidues, dZ, List.ofFn_succ, List.ofFn_zero]
  have hres : ctResidues (ckksBootstrap (b := 1) (s := 0) (ℓ_out := 0) (r := 0) P (witK0 P 2) dZ
      (![0, 1] : Fin (2 ^ (1 + 0)) → ℝ) ctB) = ([0, 0, 0, 0], [0, 0, 0, 0]) := by
    rw [ckksBootstrap_eq_fromRaised, ← ckksBootstrapFromRaisedResidues_eq (b := 1) (s := 0)
        (ℓ_out := 0) (r := 0) (top := 2) P (witK0 P 2) (fun _ _ => le_rfl) dZ _ _,
      show ctResidues (modRaise 0 (P.q 2) ctB) = ([0, 0, 0, 0], [0, 1, 0, 0]) by
        rw [show P.q 2 = 2 by simp [hP.1]]
        decide,
      witP8_keys_eq P hP, hdZ, witP8_leaf P hP 0 (by decide)]
    decide +kernel
  have : NeZero (P.q 0) := ⟨(P.q_pos 0).ne'⟩
  have hz (p : Negacyclic (ZMod (P.q 0)) 4) (hp : polyResidues p.coeffs = [0, 0, 0, 0]) : p = 0 :=
    Negacyclic.ext <| funext fun i => (ZMod.val_eq_zero _).mp <| by
      have := congrArg (fun l => l.getD i.val 0) hp
      fin_cases i <;> simpa [polyResidues] using this
  have h0 : ckksMetaBootstrap (b := 1) (s := 0) (ℓ_out := 0) (r := 0) P (witK0 P 2) 1 dZ
      (![0, 1] : Fin (2 ^ (1 + 0)) → ℝ) 0 (fun _ => 1) (fun _ => witD2)
      (fun _ => (![0, 1] : Fin (2 ^ (1 + 0)) → ℝ)) ctB = 0 := by
    rw [ckksMetaBootstrap]
    exact Ciphertext.ext (hz _ (congrArg Prod.fst hres)) (hz _ (congrArg Prod.snd hres))
  rw [ckksMetaBootstrap, h0,
    show ckksMetaBootstrapResidues 4 1 0 0 0 0 1 (bootstrapKeysResidues P (witK0 P 2) 2)
      (bootstrapDiagsResidues dZ) (chebBSGSLeafCoeffs P 1 0 0 ![0, 1])
      [metaStepResidues (b := 1) (s := 0) (ℓ_out := 0) (r := 0) P 1 witD2 ![0, 1]]
      (ctResidues ctB) =
      ckksMetaBootstrapStepResidues 4 1 0 0 0 0 1 1 (bootstrapKeysResidues P (witK0 P 2) 2)
        (bootstrapDiagsResidues witD2) (chebBSGSLeafCoeffs P 1 0 0 ![0, 1]) (ctResidues ctB)
        ([0, 0, 0, 0], [0, 0, 0, 0]) by
      rw [ckksMetaBootstrapResidues, metaStepResidues, List.foldl_cons, List.foldl_nil,
        ckksBootstrapResidues, show (bootstrapKeysResidues P (witK0 P 2) 2).leveled.qs.getD
          (0 + 1 + 0 + 1) 0 = 2 by
          rw [witP8_keys_eq P hP]
          decide,
        witP8_keys_eq P hP, hdZ, witP8_leaf P hP 0 (by decide), hctB,
        show ckksBootstrapFromRaisedResidues 4 1 0 0 0 _ _ [[0, 1]]
          (modRaiseResidues 4 0 2 ([0, 0, 0, 0], [0, 1, 0, 0])) =
          ([0, 0, 0, 0], [0, 0, 0, 0]) by decide +kernel]]
  exact witP8_step1_ne P hP

private theorem witP8_phase {L : ℕ} (P : LeveledParams 2) (hP : IsP8 L P) (hL : 0 < L)
    (x : Ciphertext 4 (P.q 0)) :
    List.ofFn (centerLiftPoly (x.phase 0)).coeffs = (ctResidues x).2.map (valMinAbsResidue 8) := by
  have : ∀ (q : ℕ) (_ : q = 8) (y : Ciphertext 4 q), List.ofFn (centerLiftPoly (y.phase 0)).coeffs =
      (ctResidues y).2.map (valMinAbsResidue 8) := by
    rintro q rfl y
    refine List.ext_getElem (by simp [ctResidues, polyResidues]) fun i hi _ => ?_
    simp only [List.getElem_ofFn, List.getElem_map, Ciphertext.phase, centerLiftPoly, ctResidues,
      polyResidues, valMinAbsResidue, mul_zero, sub_zero, ZMod.valMinAbs_def_pos]
    rw [Nat.mod_eq_of_lt (ZMod.val_lt (y.body.coeffs ⟨i, by simpa using hi⟩))]
    simp
  exact this _ (by simp [hP.1, hL]) x

private theorem witP8_mr {L : ℕ} (P : LeveledParams 2) (hP : IsP8 L P) :
    let msgN : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, -1, 0, 0]
    List.ofFn msgN.coeffs = [0, -1, 0, 0] ∧
    ctResidues (modRaise 0 (P.q L) (encrypt (q := 0) 0 0 msgN 0)) =
      ([0, 0, 0, 0], [0, 1, 0, 0]) := by
  refine ⟨by decide, ?_⟩
  rw [encrypt_eq, show P.q L = 2 by simp [hP.1]]
  simp only [modRaise, centerLiftPoly, castPoly, ctResidues, polyResidues, mapPoly,
    List.ofFn_succ, List.ofFn_zero, mul_zero, zero_add, map_zero, add_zero]
  decide

-- Sharp `hq₀` (`P.q L_top = 2, q₀ = 0`) separations for Sparse/Meta `*DecryptResidues_eq`.
private example :
    ∃ (P : LeveledParams 2) (ek : SparseEncapKeys 2 0 (P.q 2) ⟨2, 2, 1⟩ ⟨2, 2, 1⟩),
      let c1 : Fin (2 ^ (1 + 0)) → ℝ := ![0, 1]
      let msgN : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, -1, 0, 0]
      let k2 := witK0 P 2
      ckksSparseBootstrapDecryptResidues 4 1 0 0 0 0 (sparseEncapKeysResidues ek)
          (bootstrapKeysResidues P k2 2) (bootstrapDiagsResidues witD2)
          (chebBSGSLeafCoeffs P 1 0 0 c1) [0, 0, 0, 0] [0, 0, 0, 0]
          (List.ofFn msgN.coeffs) [0, 0, 0, 0] ≠
        List.ofFn (centerLiftPoly ((ckksSparseBootstrap (ℓ_out := 0) (r := 0) P ek k2
          witD2 c1 (encrypt (q := 0) 0 0 msgN 0)).phase 0)).coeffs ∧
      ckksMetaBootstrapDecryptResidues 4 1 0 0 0 0 1 (bootstrapKeysResidues P k2 2)
          (bootstrapDiagsResidues witD2) (chebBSGSLeafCoeffs P 1 0 0 c1) []
          [0, 0, 0, 0] [0, 0, 0, 0] (List.ofFn msgN.coeffs) [0, 0, 0, 0] ≠
        List.ofFn (centerLiftPoly ((ckksMetaBootstrap (ℓ_out := 0) (r := 0) P k2 1 witD2 c1
          0 Fin.elim0 Fin.elim0 Fin.elim0 (encrypt (q := 0) 0 0 msgN 0)).phase 0)).coeffs := by
  obtain ⟨P, hP⟩ := witP8_exists 2
  obtain ⟨ek, hek, hsp⟩ := witP8_ek_exists P hP
  obtain ⟨hmL, hmr⟩ := witP8_mr P hP
  refine ⟨P, ek, ?_⟩
  intro c1 msgN k2
  refine ⟨?_, ?_⟩
  · rw [witP8_phase P hP (by decide), ckksSparseBootstrap_def,
      ← ckksBootstrapFromRaisedResidues_eq (ℓ_out := 0) (r := 0) (top := 2) P k2
        (fun _ _ => le_rfl) witD2 c1 _, encrypt_eq,
      show (0 * 0 + castPoly msgN + castPoly 0 : Negacyclic (ZMod 0) 4) = castPoly msgN by simp,
      show (castPoly msgN : Negacyclic (ZMod 0) 4) = Negacyclic.ofCoeffs ![0, -1, 0, 0] from
        Negacyclic.ext (funext fun i => by fin_cases i <;> simp [msgN, castPoly, mapPoly]),
      hsp _ (Or.inr rfl), hek, witP8_keys_eq P hP, witD2_eq,
      witP8_leaf P hP 0 (by decide), hmL]
    decide +kernel
  · rw [witP8_phase P hP (by decide), ckksMetaBootstrap, ckksBootstrap_eq_fromRaised,
      ← ckksBootstrapFromRaisedResidues_eq (ℓ_out := 0) (r := 0) (top := 2) P k2
        (fun _ _ => le_rfl) witD2 c1 _, hmr, witP8_keys_eq P hP, witD2_eq,
      witP8_leaf P hP 0 (by decide), hmL]
    decide +kernel

-- Sharp `hq₀` (`P.q L_top = 2, q₀ = 0`) separations for Arcsin3/Arcsin5 `*DecryptResidues_eq`.
private example :
    ∃ (P4 P5 : LeveledParams 2), let c1 : Fin (2 ^ (1 + 0)) → ℝ := ![0, 1]
      let msgN : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, -1, 0, 0]
      let (k4, k5) := (witK0 P4 4, witK0 P5 5)
      ckksArcsinBootstrap3DecryptResidues 4 1 0 0 0 0 (bootstrapKeysResidues P4 k4 4)
          (bootstrapDiagsResidues witD2) (chebBSGSLeafCoeffs P4 1 0 2 c1)
          (round (P4.Δ 2 * (1 / 6))) [0, 0, 0, 0] [0, 0, 0, 0]
          (List.ofFn msgN.coeffs) [0, 0, 0, 0] ≠
        List.ofFn (centerLiftPoly ((ckksArcsinBootstrap3 (ℓ_out := 0) (r := 0) P4 k4 witD2 c1
          (encrypt (q := 0) 0 0 msgN 0)).phase 0)).coeffs ∧
      ckksArcsinBootstrap5DecryptResidues 4 1 0 0 0 0 (bootstrapKeysResidues P5 k5 5)
          (bootstrapDiagsResidues witD2) (chebBSGSLeafCoeffs P5 1 0 3 c1)
          (round (P5.Δ 2 * (1 / 6))) (round (P5.Δ 3 * (3 / 40)))
          [0, 0, 0, 0] [0, 0, 0, 0] (List.ofFn msgN.coeffs) [0, 0, 0, 0] ≠
        List.ofFn (centerLiftPoly ((ckksArcsinBootstrap5 (ℓ_out := 0) (r := 0) P5 k5 witD2 c1
          (encrypt (q := 0) 0 0 msgN 0)).phase 0)).coeffs := by
  obtain ⟨P4, hP4⟩ := witP8_exists 4
  obtain ⟨P5, hP5⟩ := witP8_exists 5
  obtain ⟨hmL, hmr4⟩ := witP8_mr P4 hP4
  obtain ⟨_, hmr5⟩ := witP8_mr P5 hP5
  have hc16 {L : ℕ} (P : LeveledParams 2) (hP : IsP8 L P) (hL : 2 ≠ L) :
      round (P.Δ 2 * (1 / 6)) = 0 := by
    rw [hP.2.1, ite_eq_right hL]
    norm_num
  have hc340 : round (P5.Δ 3 * (3 / 40)) = 0 := by
    rw [hP5.2.1]
    norm_num
  obtain ⟨hd_lo, hd_hi, hs_lo, hs_hi⟩ := witD_fields witD2 _ _ _ _ witD2_eq
  refine ⟨P4, P5, ?_⟩
  intro c1 msgN
  dsimp only
  refine ⟨?_, ?_⟩
  · obtain ⟨kr, kc, kk⟩ := witK0_ksk_eq (L := 4) P4
    rw [witP8_phase P4 hP4 (by decide), ckksArcsinBootstrap3_def,
      ← slotToCoeffResidues_eq (fun _ => (P4.q_pos _).ne')]
    repeat rw [← ckksArcsinPoly3Residues_eq (ℓ := 0) (top := 4) P4 (witK0 P4 4).rlk
      (fun _ => by decide)]
    repeat rw [← ckksEvalModResidues_eq P4 (witK0 P4 4).rlk (fun _ => le_rfl)]
    repeat rw [← coeffToSlotHalfResidues_eq (fun _ => (P4.q_pos _).ne')]
    rw [hmr4, show leveledKeysResidues P4 (witK0 P4 4).rlk 4 =
        (bootstrapKeysResidues P4 (witK0 P4 4) 4).leveled from rfl, witP8_keys_eq P4 hP4, kr, kc,
      kk, show P4.q (0 + 2 + 0 + 1 + 0 + 1) = 2 by simp [hP4.1], show P4.q 0 = 8 by simp [hP4.1],
      hd_lo, hd_hi, hs_lo, hs_hi, witD2_eq, witP8_leaf P4 hP4 2 (by decide),
      show round (P4.Δ (0 + 2) * (1 / 6)) = 0 from hc16 P4 hP4 (by decide), hmL]
    decide +kernel
  · obtain ⟨kr, kc, kk⟩ := witK0_ksk_eq (L := 5) P5
    rw [witP8_phase P5 hP5 (by decide), ckksArcsinBootstrap5_def,
      ← slotToCoeffResidues_eq (fun _ => (P5.q_pos _).ne')]
    repeat rw [← ckksArcsinPoly5Residues_eq (ℓ := 0) (top := 5) P5 (witK0 P5 5).rlk
      (fun _ => by decide)]
    repeat rw [← ckksEvalModResidues_eq P5 (witK0 P5 5).rlk (fun _ => le_rfl)]
    repeat rw [← coeffToSlotHalfResidues_eq (fun _ => (P5.q_pos _).ne')]
    rw [hmr5, show leveledKeysResidues P5 (witK0 P5 5).rlk 5 =
        (bootstrapKeysResidues P5 (witK0 P5 5) 5).leveled from rfl, witP8_keys_eq P5 hP5, kr, kc,
      kk, show P5.q (0 + 3 + 0 + 1 + 0 + 1) = 2 by simp [hP5.1], show P5.q 0 = 8 by simp [hP5.1],
      hd_lo, hd_hi, hs_lo, hs_hi, witD2_eq, witP8_leaf P5 hP5 3 (by decide),
      show round (P5.Δ (0 + 2) * (1 / 6)) = 0 from hc16 P5 hP5 (by decide),
      show round (P5.Δ (0 + 3) * (3 / 40)) = 0 from hc340, hmL]
    decide +kernel

-- Boundary agreements at `Δ = 0, q₀ = 0, top = 0` for all four `decode_*_eq_decrypt` theorems.
private example :
    ∃ P : LeveledParams 1, let d0 : BootstrapDiags 1 := ⟨fun _ _ => 0, fun _ _ => 0⟩
      let c0 : Fin (2 ^ (0 + 0)) → ℝ := ![0]
      let ekZ : SparseEncapKeys 1 0 (P.q 1) ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
        ⟨⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
      let s1 : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![-1, 0]
      let a1 : Negacyclic (ZMod 0) 2 := Negacyclic.ofCoeffs ![0, 1]
      let z2 := List.ofFn (0 : Negacyclic ℤ 2).coeffs
      let sL := List.ofFn s1.coeffs
      let aL := polyResidues a1.coeffs
      let ct0 := encrypt (castPoly s1) a1 0 0
      decode (pow_ne_zero 1 two_ne_zero) 0 (Negacyclic.ofCoeffs fun i =>
          (ckksSparseBootstrapDecryptResidues (2 ^ 1) 0 0 0 0 0 (sparseEncapKeysResidues ekZ)
            (bootstrapKeysResidues P (witK0 P 1) 0) (bootstrapDiagsResidues d0)
            (chebBSGSLeafCoeffs P 0 0 0 c0) sL aL z2 z2).getD i.val 0) =
        decrypt (pow_ne_zero 1 two_ne_zero) 0 (castPoly s1)
          (ckksSparseBootstrap (ℓ_out := 0) (r := 0) P ekZ (witK0 P 1) d0 c0 ct0) ∧
      decode (pow_ne_zero 1 two_ne_zero) 0 (Negacyclic.ofCoeffs fun i =>
          (ckksMetaBootstrapDecryptResidues (2 ^ 1) 0 0 0 0 0 1
            (bootstrapKeysResidues P (witK0 P 1) 0) (bootstrapDiagsResidues d0)
            (chebBSGSLeafCoeffs P 0 0 0 c0) [] sL aL z2 z2).getD i.val 0) =
        decrypt (pow_ne_zero 1 two_ne_zero) 0 (castPoly s1)
          (ckksMetaBootstrap (ℓ_out := 0) (r := 0) P (witK0 P 1) 1 d0 c0 0
            Fin.elim0 Fin.elim0 Fin.elim0 ct0) ∧
      decode (pow_ne_zero 1 two_ne_zero) 0 (Negacyclic.ofCoeffs fun i =>
          (ckksArcsinBootstrap3DecryptResidues (2 ^ 1) 0 0 0 0 0
            (bootstrapKeysResidues P (witK0 P 3) 0) (bootstrapDiagsResidues d0)
            (chebBSGSLeafCoeffs P 0 0 2 c0) (round (P.Δ 2 * (1 / 6))) sL aL z2 z2).getD i.val 0) =
        decrypt (pow_ne_zero 1 two_ne_zero) 0 (castPoly s1)
          (ckksArcsinBootstrap3 (ℓ_out := 0) (r := 0) P (witK0 P 3) d0 c0 ct0) ∧
      decode (pow_ne_zero 1 two_ne_zero) 0 (Negacyclic.ofCoeffs fun i =>
          (ckksArcsinBootstrap5DecryptResidues (2 ^ 1) 0 0 0 0 0
            (bootstrapKeysResidues P (witK0 P 4) 0) (bootstrapDiagsResidues d0)
            (chebBSGSLeafCoeffs P 0 0 3 c0) (round (P.Δ 2 * (1 / 6)))
            (round (P.Δ 3 * (3 / 40))) sL aL z2 z2).getD i.val 0) =
        decrypt (pow_ne_zero 1 two_ne_zero) 0 (castPoly s1)
          (ckksArcsinBootstrap5 (ℓ_out := 0) (r := 0) P (witK0 P 4) d0 c0 ct0) := by
  obtain ⟨P, _⟩ := witP4_exists
  refine ⟨P, ?_⟩
  intro d0 c0 ekZ s1 a1 z2 sL aL ct0
  dsimp only [z2, sL, aL, ct0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero] using decode_ckksSparseBootstrapDecryptResidues_eq_decrypt
      (ℓ_out := 0) (r := 0) (top := 0) P 0 ekZ (witK0 P 1) (fun _ h => absurd rfl h)
      (fun _ h => absurd rfl h) d0 c0 s1 a1 0 0
  · simpa only [Nat.add_zero, List.ofFn_zero] using
      decode_ckksMetaBootstrapDecryptResidues_eq_decrypt (ℓ_out := 0) (r := 0) (top := 0) P 0
        (witK0 P 1) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) d0 c0
        Fin.elim0 Fin.elim0 Fin.elim0 s1 a1 0 0
  · simpa only [Nat.zero_add, Nat.add_zero] using
      decode_ckksArcsinBootstrap3DecryptResidues_eq_decrypt (ℓ_out := 0) (r := 0) (top := 0) P 0
        (witK0 P 3) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) d0 c0 s1 a1 0 0
  · simpa only [Nat.zero_add, Nat.add_zero] using
      decode_ckksArcsinBootstrap5DecryptResidues_eq_decrypt (ℓ_out := 0) (r := 0) (top := 0) P 0
        (witK0 P 4) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) d0 c0 s1 a1 0 0

end BootstrapVariantsNative

end CslibFrontierTests.Crypto.CKKSBootstrapping
