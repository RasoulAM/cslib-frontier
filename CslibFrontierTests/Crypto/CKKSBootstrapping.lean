/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.CKKS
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

end CslibFrontierTests.Crypto.CKKSBootstrapping
