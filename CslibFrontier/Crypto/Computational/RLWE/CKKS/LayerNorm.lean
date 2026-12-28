/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.SqrtApprox
public import CslibFrontier.Crypto.Computational.RLWE.TotalSums
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leveled Homomorphic CKKS RMSNorm and LayerNorm

Formalizes real RMSNorm and LayerNorm together with their leveled homomorphic CKKS evaluators and
deterministic worst-case error bounds (background: [CheonKimKimSong2017],
[CheonHanKimKimSong2018]), expressing `layerNorm` directly as `rmsNorm` applied to the
mean-centered vector `x - mean(x)`:

1. **Analytic targets and polynomial approximations** (`rmsNorm`, `rmsNormApprox`,
   `abs_rmsNormApprox_sub_rmsNorm_le`, `layerNorm`, `layerNormApprox`,
   `abs_layerNormApprox_sub_layerNorm_le`): for stabilization constant `ε : ℝ`, scaling factor
   `s > 0`, and regularized mean square `ms = (∑ i, x i ^ 2) / n + ε`, defines
   `rmsNormApprox r s ε x j = x j * (Real.sqrt s * invSqrtApprox r (s * ms))` reusing
   `invSqrtApprox` from `CslibFrontier/Crypto/Computational/RLWE/CKKS/SqrtApprox.lean`, and
   `layerNorm` / `layerNormApprox` by centering `x`.
2. **Leveled homomorphic CKKS RMSNorm** (`ckksRmsNormErr`, `ckksRmsNorm`,
   `ckksRmsNorm_phase_and_error_le`, `decrypt_ckksRmsNorm_error_le`): consumes `2 * r + 3` levels
   (from `ℓ + 2 * r + 3` to `ℓ`) by squaring via `mulRescale`, summing all `2 ^ m / 2` slots via
   `totalSumsCt`, scaling by `s / (2 ^ m / 2)` via `ckksLinCombRescale`, adding `s * ε` via
   `ckksScalar`, running `ckksInvSqrt` (`2 * r` levels), aligning and scaling `ct_x` by
   `Real.sqrt s` via `ckksDropLevels` and `ckksLinCombRescale`, and multiplying via `mulRescale`.
3. **Leveled homomorphic CKKS LayerNorm** (`ckksLayerNormErr`, `ckksLayerNorm`,
   `ckksLayerNorm_phase_and_error_le`, `decrypt_ckksLayerNorm_error_le`): consumes `2 * r + 4`
   levels (from `ℓ + 2 * r + 4` to `ℓ`) by subtracting the encrypted mean (`totalSumsCt` followed
   by `ckksLinCombRescale` by `1 / (2 ^ m / 2)`) from `ckksDropLevel ct_x` and delegating directly
   to `ckksRmsNorm`.

## Scope

* All homomorphic bounds are deterministic worst-case canonical-embedding `ℓ_∞` bounds on real
  slots `Fin (2 ^ m / 2) → ℝ`, reusing `ckksInvSqrt`, `ckksTotalSums_phase_and_error_le`,
  `ckksLinCombRescale_singleton_phase_and_error_le`, `ckksDropLevels_phase_and_error_le`,
  `ckksDropLevel_phase_and_error_le`, `ckksScalar_phase_and_error_le`, `phase_cast_level`,
  `decrypt_real_approx_le`, and `mulRescale_phase_and_error_le_of_validRelinKeys`.
* `ckksRmsNorm` and `ckksLayerNorm` are kept unexposed (matching `ckksSqrt`, `ckksInvSqrt`, and
  `ckksSoftmax`), while the analytic functions and error recurrences `ckksRmsNormErr` and
  `ckksLayerNormErr` are marked `@[expose]` so ordinary `module` clients can unfold them. Every
  intermediate and output ciphertext is materialized via `RLWE.materializeCiphertext`.
* On `ckksRmsNorm_phase_and_error_le` and `decrypt_ckksRmsNorm_error_le`, rotation-key validity
  and the scaled mean-square bounds (`c_lo`, `M_b`, upper bound) are guarded by `r ≠ 0 →` (and
  additionally `m ≠ 0 →` in the phase theorems), since `ckksInvSqrt` returns `ckksScalar P _ 1`
  at `r = 0`. At `m = 1`, `Fin (1 - 1)` is empty so no rotation keys are needed. On
  `ckksLayerNorm`, the mean-centering rotation keys at level `ℓ + 2 * r + 4` are always used,
  while the RMSNorm rotation keys at level `ℓ + 2 * r + 2` are guarded by `r ≠ 0 →`.
* Learned affine parameters (`γ`, `β`), batch/matrix layouts, and probabilistic RLWE noise
  distributions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.rmsNorm`, `Cslib.Crypto.RLWE.CKKS.rmsNormApprox`,
  `Cslib.Crypto.RLWE.CKKS.layerNorm`, `Cslib.Crypto.RLWE.CKKS.layerNormApprox`: exact and
  Wilkes--Goldschmidt-approximated RMSNorm and LayerNorm on `Fin n → ℝ`.
* `Cslib.Crypto.RLWE.CKKS.ckksRmsNormErr`, `Cslib.Crypto.RLWE.CKKS.ckksLayerNormErr`: `@[expose]`
  closed-form canonical-embedding `ℓ_∞` error bounds.
* `Cslib.Crypto.RLWE.CKKS.ckksRmsNorm`, `Cslib.Crypto.RLWE.CKKS.ckksLayerNorm`: leveled
  homomorphic CKKS evaluators of depth `2 * r + 3` and `2 * r + 4`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.abs_invSqrt_scaled_le`: scaled magnitude bound on `invSqrtApprox`.
* `Cslib.Crypto.RLWE.CKKS.abs_rmsNormApprox_sub_rmsNorm_le`,
  `Cslib.Crypto.RLWE.CKKS.abs_layerNormApprox_sub_layerNorm_le`: quadratic convergence bounds for
  `rmsNormApprox` and `layerNormApprox`.
* `Cslib.Crypto.RLWE.CKKS.ckksRmsNorm_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksRmsNorm_error_le`: phase and decryption error bounds for
  `ckksRmsNorm`.
* `Cslib.Crypto.RLWE.CKKS.ckksLayerNorm_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksLayerNorm_error_le`: phase and decryption error bounds for
  `ckksLayerNorm`.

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

/-! ### 1. Real Analytic RMSNorm and LayerNorm -/

/-- Exact RMSNorm on `x : Fin n → ℝ` with stabilization constant `ε`:
`rmsNorm ε x j = x j / Real.sqrt ((∑ i, x i ^ 2) / n + ε)`. -/
@[expose] noncomputable def rmsNorm {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  x j / Real.sqrt ((∑ i : Fin n, x i ^ 2) / (n : ℝ) + ε)

/-- Polynomial-approximation RMSNorm using `r` Wilkes--Goldschmidt iterations `invSqrtApprox r`
after scaling the regularized mean square `(∑ i, x i ^ 2) / n + ε` by `s`. -/
@[expose] noncomputable def rmsNormApprox {n : ℕ} (r : ℕ) (s ε : ℝ) (x : Fin n → ℝ) (j : Fin n) :
    ℝ :=
  x j * (Real.sqrt s * invSqrtApprox r (s * ((∑ i : Fin n, x i ^ 2) / (n : ℝ) + ε)))

/-- Quadratic convergence of `rmsNormApprox r s ε x j` to `rmsNorm ε x j`: holds for all `0 < s`
and positive regularized mean square `ms` at `r = 0`, and whenever `s * ms ≤ 2` for `r ≠ 0`. -/
theorem abs_rmsNormApprox_sub_rmsNorm_le {n r : ℕ} {s ε : ℝ} (x : Fin n → ℝ) (j : Fin n)
    (hs : 0 < s) (hms : 0 < (∑ i : Fin n, x i ^ 2) / (n : ℝ) + ε)
    (hs2 : r ≠ 0 → s * ((∑ i : Fin n, x i ^ 2) / (n : ℝ) + ε) ≤ 2) :
    |rmsNormApprox r s ε x j - rmsNorm ε x j| ≤
      |rmsNorm ε x j| *
        |s * ((∑ i : Fin n, x i ^ 2) / (n : ℝ) + ε) - 1| ^ (2 ^ r) := by
  set ms := (∑ i : Fin n, x i ^ 2) / (n : ℝ) + ε
  have hss_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsm_pos : 0 < Real.sqrt ms := Real.sqrt_pos.mpr hms
  have hcancel : Real.sqrt s * (Real.sqrt (s * ms))⁻¹ = (Real.sqrt ms)⁻¹ := by
    rw [Real.sqrt_mul hs.le ms, mul_inv]
    field_simp [hss_pos.ne', hsm_pos.ne']
  have hdiff : rmsNormApprox r s ε x j - rmsNorm ε x j =
      x j * (Real.sqrt s * (invSqrtApprox r (s * ms) - (Real.sqrt (s * ms))⁻¹)) := by
    change x j * (Real.sqrt s * invSqrtApprox r (s * ms)) - x j / Real.sqrt ms = _
    rw [div_eq_mul_inv, ← hcancel]
    ring
  rw [hdiff, abs_mul, abs_mul, abs_of_pos hss_pos]
  calc |x j| * (Real.sqrt s * |invSqrtApprox r (s * ms) - (Real.sqrt (s * ms))⁻¹|)
      ≤ |x j| * (Real.sqrt s * ((Real.sqrt (s * ms))⁻¹ * |s * ms - 1| ^ (2 ^ r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (abs_invSqrtApprox_sub_inv_sqrt_le r (mul_pos hs hms) hs2) hss_pos.le) (abs_nonneg _)
    _ = |rmsNorm ε x j| * |s * ms - 1| ^ (2 ^ r) := by
        rw [← mul_assoc (Real.sqrt s), hcancel, ← mul_assoc, rmsNorm, abs_div, abs_of_pos hsm_pos,
          div_eq_mul_inv]

/-- Exact LayerNorm on `x : Fin n → ℝ`, defined as `rmsNorm` of the mean-centered vector. -/
@[expose] noncomputable def layerNorm {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  rmsNorm ε (fun i => x i - (∑ k : Fin n, x k) / (n : ℝ)) j

/-- Polynomial-approximation LayerNorm, defined as `rmsNormApprox` of the mean-centered vector. -/
@[expose] noncomputable def layerNormApprox {n : ℕ} (r : ℕ) (s ε : ℝ) (x : Fin n → ℝ)
    (j : Fin n) : ℝ :=
  rmsNormApprox r s ε (fun i => x i - (∑ k : Fin n, x k) / (n : ℝ)) j

/-- Quadratic convergence of `layerNormApprox` to `layerNorm`, delegating to
`abs_rmsNormApprox_sub_rmsNorm_le`. -/
theorem abs_layerNormApprox_sub_layerNorm_le {n r : ℕ} {s ε : ℝ} (x : Fin n → ℝ) (j : Fin n)
    (hs : 0 < s)
    (hvar : 0 < (∑ i : Fin n, (x i - (∑ k : Fin n, x k) / (n : ℝ)) ^ 2) / (n : ℝ) + ε)
    (hs2 : r ≠ 0 →
      s * ((∑ i : Fin n, (x i - (∑ k : Fin n, x k) / (n : ℝ)) ^ 2) / (n : ℝ) + ε) ≤ 2) :
    |layerNormApprox r s ε x j - layerNorm ε x j| ≤
      |layerNorm ε x j| *
        |s * ((∑ i : Fin n, (x i - (∑ k : Fin n, x k) / (n : ℝ)) ^ 2) / (n : ℝ) + ε) - 1| ^
          (2 ^ r) :=
  abs_rmsNormApprox_sub_rmsNorm_le (fun i => x i - (∑ k : Fin n, x k) / (n : ℝ)) j hs hvar hs2

/-! ### 2. Shared Real-Slot Summation Helper -/

private theorem ckksScaledSumReal {m ℓ : ℕ} (P : LeveledParams m) {s_key : Negacyclic ℤ (2 ^ m)}
    (hs : ∀ i, |s_key.coeffs i| ≤ P.secretBound)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1)) (P.ksLen (ℓ + 1)))
    (e_rot : Fin (m - 1) → Fin (P.ksLen (ℓ + 1)) → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r : Fin (m - 1),
      IsKSK P.b (castPoly (q := P.q (ℓ + 1)) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) (castPoly (q := P.q (ℓ + 1)) s_key))
        (rotKeys r) (e_rot r))
    (he_rot : ∀ r j i, |(e_rot r j).coeffs i| ≤ P.kskBound)
    (α : ℝ) (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1))) (v_in : Negacyclic ℤ (2 ^ m))
    (t : Fin (2 ^ m / 2) → ℝ) {M E : ℝ} (ht : ∀ j, |t j| ≤ M)
    (hph : ct.phase (castPoly (q := P.q (ℓ + 1)) s_key) = castPoly (q := P.q (ℓ + 1)) v_in)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ + 1) : ℂ) * (t j : ℂ)‖ ≤ E) :
    let ct_sum := RLWE.materializeCiphertext (totalSumsCt P.b (P.ksLen (ℓ + 1)) rotKeys ct)
    let E_sum := ckksTotalSumsErr m (m - 1) P.b (P.ksLen (ℓ + 1)) P.kskBound E
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (RLWE.materializeCiphertext (ckksLinCombRescale P ℓ ![α] ![ct_sum])).phase
        (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * ((α * ∑ i : Fin (2 ^ m / 2), t i : ℝ) : ℂ)‖ ≤
        linCombErr P ℓ ![α] ((2 ^ m / 2 : ℕ) * M) E_sum := by
  have hsum_bd : |∑ i : Fin (2 ^ m / 2), t i| ≤ (2 ^ m / 2 : ℕ) * M := by
    calc |∑ i : Fin (2 ^ m / 2), t i|
        ≤ ∑ i : Fin (2 ^ m / 2), |t i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (2 ^ m / 2), M := Finset.sum_le_sum fun i _ => ht i
      _ = (2 ^ m / 2 : ℕ) * M := by simp
  have hstep : ∃ v_s : Negacyclic ℤ (2 ^ m),
      (totalSumsCt P.b (P.ksLen (ℓ + 1)) rotKeys ct).phase (castPoly (q := P.q (ℓ + 1)) s_key) =
        castPoly (q := P.q (ℓ + 1)) v_s ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_s j -
        (P.Δ (ℓ + 1) : ℂ) * ((∑ i : Fin (2 ^ m / 2), t i : ℝ) : ℂ)‖ ≤
        ckksTotalSumsErr m (m - 1) P.b (P.ksLen (ℓ + 1)) P.kskBound E := by
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨v_in, by simpa only [Nat.zero_sub, totalSumsCt_zero] using hph, fun j => Fin.elim0 j⟩
    · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
      obtain ⟨v_s, hph_s, hE_s⟩ := ckksTotalSums_phase_and_error_le hm P.b (P.ksLen (ℓ + 1))
        P.kskBound (fun _ => P.q_pos (ℓ + 1)) (fun _ => P.q_le_gadget (ℓ + 1)) (castPoly s_key)
        rotKeys e_rot hrot he_rot ct v_in (fun i => (t i : ℂ)) hph hE
      refine ⟨v_s, hph_s, fun j => ?_⟩
      have hsr := sum_rot_eq_sum hm (fun i => (t i : ℂ)) j
      simpa only [hsr, ← Complex.ofReal_sum] using hE_s j
  obtain ⟨v_s, hph_s, hE_s⟩ := hstep
  obtain ⟨v', hph', hE'⟩ := ckksLinCombRescale_singleton_phase_and_error_le P hs α
    (RLWE.materializeCiphertext (totalSumsCt P.b (P.ksLen (ℓ + 1)) rotKeys ct)) v_s
    (fun _ => ∑ i : Fin (2 ^ m / 2), t i) (fun _ => hsum_bd)
    (by simpa only [RLWE.materializeCiphertext_eq] using hph_s) hE_s
  exact ⟨v', by simpa only [RLWE.materializeCiphertext_eq] using hph', hE'⟩

/-! ### 3. Leveled Homomorphic CKKS RMSNorm -/

/-- Closed-form canonical-embedding `ℓ_∞` error bound for `ckksRmsNorm` from input bound `B`,
scaled mean-square lower bound `c_lo`, Wilkes radius `M_b`, and input error `E_in`. -/
@[expose] noncomputable def ckksRmsNormErr {m : ℕ} (P : LeveledParams m)
    (r ℓ : ℕ) (s B c_lo M_b E_in : ℝ) : ℝ :=
  let n : ℕ := 2 ^ m / 2
  let E_sq := mulRescaleErr P (ℓ + 2 * r + 2) B B E_in E_in
  let E_sum := ckksTotalSumsErr m (m - 1) P.b (P.ksLen (ℓ + 2 * r + 2)) P.kskBound E_sq
  let E_sms := linCombErr P (ℓ + 2 * r + 1) ![s / (n : ℝ)] ((n : ℝ) * B ^ 2) E_sum
  let E_inv := ckksInvSqrtErr P M_b r (ℓ + 1) (E_sms + 1 / 2)
  let E_xd := dropLevelsErr P B (2 * r + 1) (ℓ + 2) E_in
  let E_xs := linCombErr P (ℓ + 1) ![Real.sqrt s] B E_xd
  let M_inv := if r = 0 then 1 else (Real.sqrt c_lo)⁻¹
  mulRescaleErr P ℓ (Real.sqrt s * B) M_inv E_xs E_inv

/-- Depth-`2 * r + 3` leveled homomorphic CKKS RMSNorm evaluating `rmsNormApprox r s ε` from
level `ℓ + 2 * r + 3` to level `ℓ`. Materializes every intermediate and output ciphertext. -/
noncomputable def ckksRmsNorm {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (r ℓ : ℕ)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q (ℓ + 2 * r + 2)) (P.ksLen (ℓ + 2 * r + 2)))
    (s ε : ℝ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r + 3))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  let n : ℕ := 2 ^ m / 2
  let ct_sq := RLWE.materializeCiphertext (mulRescale P rlk (ℓ + 2 * r + 2) ct_x ct_x)
  let ct_sum := RLWE.materializeCiphertext (totalSumsCt P.b (P.ksLen (ℓ + 2 * r + 2)) rotKeys ct_sq)
  let ct_sms := RLWE.materializeCiphertext
    (ckksLinCombRescale P (ℓ + 2 * r + 1) ![s / (n : ℝ)] ![ct_sum])
  let ct_u := RLWE.materializeCiphertext (ct_sms + ckksScalar P (ℓ + 2 * r + 1) (s * ε))
  let ct_inv := ckksInvSqrt P rlk r (ℓ + 1)
    (congrArg P.q (by omega : ℓ + 2 * r + 1 = ℓ + 1 + 2 * r) ▸ ct_u)
  let ct_xd := ckksDropLevels P (2 * r + 1) (ℓ + 2)
    (congrArg P.q (by omega : ℓ + 2 * r + 3 = ℓ + 2 + (2 * r + 1)) ▸ ct_x)
  let ct_xs := RLWE.materializeCiphertext (ckksLinCombRescale P (ℓ + 1) ![Real.sqrt s] ![ct_xd])
  RLWE.materializeCiphertext (mulRescale P rlk ℓ ct_xs ct_inv)

/-- `ckksRmsNorm` depends on `rlk` only at `{ℓ + 1}` when `r = 0`, and only at
`{ℓ + 1, ℓ + 2} ∪ [ℓ + 4, ℓ + 2 * r + 1] ∪ {ℓ + 2 * r + 3}` when `r ≠ 0` (never reading gap
levels `ℓ + 3` or `ℓ + 2 * r + 2`). -/
theorem ckksRmsNorm_congr_rlk {m : ℕ} (P : LeveledParams m)
    {rlk₁ rlk₂ : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)} (r ℓ : ℕ)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q (ℓ + 2 * r + 2)) (P.ksLen (ℓ + 2 * r + 2)))
    (s ε : ℝ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r + 3)))
    (h : ∀ k, k = ℓ + 1 ∨
        (r ≠ 0 ∧ (k = ℓ + 2 ∨ (ℓ + 4 ≤ k ∧ k ≤ ℓ + 2 * r + 1) ∨ k = ℓ + 2 * r + 3)) →
      rlk₁ k = rlk₂ k) :
    ckksRmsNorm P rlk₁ r ℓ rotKeys s ε ct_x = ckksRmsNorm P rlk₂ r ℓ rotKeys s ε ct_x := by
  cases r with
  | zero =>
    simp only [ckksRmsNorm, ckksInvSqrt_zero, mulRescale, h (ℓ + 1) (Or.inl rfl)]
  | succ t =>
    simp only [ckksRmsNorm, mulRescale, h (ℓ + 1) (Or.inl rfl),
      h (ℓ + 2 * (t + 1) + 2 + 1) (Or.inr ⟨t.succ_ne_zero, Or.inr (Or.inr rfl)⟩)]
    congr 2
    exact ckksInvSqrt_congr_rlk P (t + 1) (ℓ + 1) _ fun _ k hk =>
      h k (Or.inr ⟨t.succ_ne_zero, hk.imp (fun h1 => by omega) fun ⟨hlo, hhi⟩ =>
        Or.inl ⟨by omega, by omega⟩⟩)

/-- Upper bound on `|invSqrtApprox r u|` in terms of a positive lower bound `c_lo ≤ u ≤ 4`. -/
theorem abs_invSqrt_scaled_le {r : ℕ} {u c_lo : ℝ}
    (hc_lo : r ≠ 0 → 0 < c_lo) (hlo : r ≠ 0 → c_lo ≤ u) (hu4 : r ≠ 0 → u ≤ 4) :
    |invSqrtApprox r u| ≤ if r = 0 then 1 else (Real.sqrt c_lo)⁻¹ := by
  refine (abs_invSqrtApprox_le r (fun hr => (hc_lo hr).trans_le (hlo hr)) hu4).trans ?_
  split_ifs with hr
  · exact le_rfl
  · exact inv_anti₀ (Real.sqrt_pos.mpr (hc_lo hr)) (Real.sqrt_le_sqrt (hlo hr))

/-- Phase identity and canonical-embedding `ℓ_∞` error bound for `ckksRmsNorm` against
`rmsNormApprox r s ε x j`. Rotation keys and scaled mean-square bounds are guarded by `r ≠ 0 →`
(and `m ≠ 0 →` for the scalar bounds). -/
theorem ckksRmsNorm_phase_and_error_le {m r ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q (ℓ + 2 * r + 2)) (P.ksLen (ℓ + 2 * r + 2)))
    (e_rot : Fin (m - 1) → Fin (P.ksLen (ℓ + 2 * r + 2)) → Negacyclic ℤ (2 ^ m))
    (hrot : r ≠ 0 → ∀ i : Fin (m - 1),
      IsKSK P.b (castPoly (q := P.q (ℓ + 2 * r + 2)) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ i.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ i.val)) (castPoly (q := P.q (ℓ + 2 * r + 2)) s_key))
        (rotKeys i) (e_rot i))
    (he_rot : r ≠ 0 → ∀ i j k, |(e_rot i j).coeffs k| ≤ P.kskBound)
    (s ε : ℝ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r + 3)))
    (v_x : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) {B c_lo M_b E_in : ℝ}
    (hx : ∀ j, |x j| ≤ B)
    (hc_lo : m ≠ 0 → r ≠ 0 → 0 < c_lo)
    (hlo : m ≠ 0 → r ≠ 0 →
      c_lo ≤ s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε))
    (hs4 : m ≠ 0 → r ≠ 0 →
      s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε) ≤ 4)
    (hM_b : m ≠ 0 → r ≠ 0 →
      |s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε) - 1| ≤ M_b)
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + 2 * r + 3)) s_key) =
      castPoly (q := P.q (ℓ + 2 * r + 3)) v_x)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_x j -
      (P.Δ (ℓ + 2 * r + 3) : ℂ) * (x j : ℂ)‖ ≤ E_in) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksRmsNorm P rlk r ℓ rotKeys s ε ct_x).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * (rmsNormApprox r s ε x j : ℂ)‖ ≤
        ckksRmsNormErr P r ℓ s B c_lo M_b E_in := by
  set u : ℝ := s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε)
  have hcast_u : ℓ + 2 * r + 1 = ℓ + 1 + 2 * r := by omega
  let ct_sms := materializeCiphertext (ckksLinCombRescale P (ℓ + 2 * r + 1) ![s / (2 ^ m / 2 : ℕ)]
    ![materializeCiphertext (totalSumsCt P.b (P.ksLen (ℓ + 2 * r + 2)) rotKeys
      (materializeCiphertext (mulRescale P rlk (ℓ + 2 * r + 2) ct_x ct_x)))])
  let ct_u := RLWE.materializeCiphertext (ct_sms + ckksScalar P (ℓ + 2 * r + 1) (s * ε))
  let E_sms := linCombErr P (ℓ + 2 * r + 1) ![s / (2 ^ m / 2 : ℕ)] ((2 ^ m / 2 : ℕ) * B ^ 2)
    (ckksTotalSumsErr m (m - 1) P.b (P.ksLen (ℓ + 2 * r + 2)) P.kskBound
      (mulRescaleErr P (ℓ + 2 * r + 2) B B E_in E_in))
  have hinv_step : ∃ v_inv : Negacyclic ℤ (2 ^ m),
      (ckksInvSqrt P rlk r (ℓ + 1) (congrArg P.q hcast_u ▸ ct_u)).phase (castPoly s_key) =
        castPoly v_inv ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_inv j - (P.Δ (ℓ + 1) : ℂ) *
        (invSqrtApprox r u : ℂ)‖ ≤ ckksInvSqrtErr P M_b r (ℓ + 1) (E_sms + 1 / 2) := by
    by_cases hr : r = 0
    · exact ckksInvSqrt_phase_and_error_le P (fun _ => hrlk) _ 0 (fun _ => u)
        (fun h => absurd hr h) (fun h => absurd hr h) (fun h => absurd hr h)
    · have hxC j : ‖(x j : ℂ)‖ ≤ B := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hx j
      obtain ⟨v_sq, hp_sq, he_sq⟩ := mulRescale_phase_and_error_le_of_validRelinKeys P hrlk ct_x
        ct_x v_x v_x (fun j => (x j : ℂ)) (fun j => (x j : ℂ)) hxC hxC hph hph hE hE
      obtain ⟨v_sms, hp_sms, he_sms⟩ := ckksScaledSumReal P hrlk.secret_le rotKeys e_rot (hrot hr)
        (he_rot hr) (s / (2 ^ m / 2 : ℕ)) _ v_sq (fun j => x j ^ 2)
        (fun j => (abs_pow (x j) 2).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (hx j) 2)
        (by simpa only [RLWE.materializeCiphertext_eq] using hp_sq)
        (fun j => by simpa only [sq, Complex.ofReal_mul] using he_sq j)
      obtain ⟨v_e, hp_e, he_e⟩ := ckksScalar_phase_and_error_le P (ℓ := ℓ + 2 * r + 1) s_key
        (s * ε)
      have hpu : ct_u.phase (castPoly s_key) = castPoly (v_sms + v_e) := by
        simpa only [ct_u, ct_sms, materializeCiphertext_eq, Ciphertext.phase_add, hp_e, map_add]
          using congrArg (· + _) (by simpa only [materializeCiphertext_eq] using hp_sms)
      have heu j : ‖embedInt (pow_ne_zero m two_ne_zero) (v_sms + v_e) j -
          (P.Δ (ℓ + 2 * r + 1) : ℂ) * (u : ℂ)‖ ≤ E_sms + 1 / 2 := by
        rw [show u = s / (2 ^ m / 2 : ℕ) * ∑ i : Fin (2 ^ m / 2), x i ^ 2 + s * ε from
            (mul_add s _ ε).trans (congrArg (· + s * ε) (by ring)),
          map_add, Pi.add_apply, Complex.ofReal_add, mul_add, add_sub_add_comm]
        exact (norm_add_le _ _).trans (add_le_add (he_sms j) (he_e j))
      obtain ⟨hpc, hec⟩ := phase_cast_level P hcast_u hpu heu
      exact ckksInvSqrt_phase_and_error_le P (fun _ => hrlk) _ (v_sms + v_e) (fun _ => u)
        (fun _ j => hM_b (Nat.ne_of_gt (one_le_of_fin_half j)) hr) (fun _ => hpc) (fun _ => hec)
  obtain ⟨v_inv, hp_inv, he_inv⟩ := hinv_step
  obtain ⟨hpxc, hexc⟩ := phase_cast_level P (by omega : ℓ + 2 * r + 3 = ℓ + 2 + (2 * r + 1)) hph hE
  obtain ⟨v_xd, hp_xd, he_xd⟩ := ckksDropLevels_phase_and_error_le P (2 * r + 1) (ℓ + 2)
    (fun _ => hrlk.secret_le) _ v_x x (fun _ => hx) hpxc hexc
  obtain ⟨v_xs, hp_xs, he_xs⟩ := ckksLinCombRescale_singleton_phase_and_error_le P hrlk.secret_le
    (Real.sqrt s) _ v_xd x hx hp_xd he_xd
  have hM_xs j : ‖((Real.sqrt s * x j : ℝ) : ℂ)‖ ≤ Real.sqrt s * B := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
    exact mul_le_mul_of_nonneg_left (hx j) (Real.sqrt_nonneg s)
  have hM_inv (j : Fin (2 ^ m / 2)) :
      ‖(invSqrtApprox r u : ℂ)‖ ≤ if r = 0 then 1 else (Real.sqrt c_lo)⁻¹ := by
    have hm0 := Nat.ne_of_gt (one_le_of_fin_half j)
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      abs_invSqrt_scaled_le (hc_lo hm0) (hlo hm0) (hs4 hm0)
  obtain ⟨v', hp', he'⟩ := mulRescale_phase_and_error_le_of_validRelinKeys P hrlk
    (RLWE.materializeCiphertext (ckksLinCombRescale P (ℓ + 1) ![Real.sqrt s] ![_])) _ v_xs v_inv
    (fun j => ((Real.sqrt s * x j : ℝ) : ℂ)) (fun _ => (invSqrtApprox r u : ℂ)) hM_xs hM_inv
    (by simpa only [RLWE.materializeCiphertext_eq] using hp_xs) hp_inv he_xs he_inv
  refine ⟨v', by simpa only [ckksRmsNorm, ct_u, ct_sms, materializeCiphertext_eq] using hp',
    fun j => by simpa only [rmsNormApprox, ckksRmsNormErr, E_sms, Complex.ofReal_mul, mul_assoc,
      mul_left_comm] using he' j⟩

/-- End-to-end slotwise decryption error bound for `ckksRmsNorm` against `rmsNorm ε x j`. Derives
`1 ≤ m` internally from `j`, and guards `hms` on `r = 0 →` (for `r ≠ 0`, positivity follows from
`0 < c_lo ≤ s * ms` and `0 < s`). -/
theorem decrypt_ckksRmsNorm_error_le {m r ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q (ℓ + 2 * r + 2)) (P.ksLen (ℓ + 2 * r + 2)))
    (e_rot : Fin (m - 1) → Fin (P.ksLen (ℓ + 2 * r + 2)) → Negacyclic ℤ (2 ^ m))
    (hrot : r ≠ 0 → ∀ i : Fin (m - 1),
      IsKSK P.b (castPoly (q := P.q (ℓ + 2 * r + 2)) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ i.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ i.val)) (castPoly (q := P.q (ℓ + 2 * r + 2)) s_key))
        (rotKeys i) (e_rot i))
    (he_rot : r ≠ 0 → ∀ i j k, |(e_rot i j).coeffs k| ≤ P.kskBound)
    (s ε : ℝ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r + 3)))
    (v_x : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) {B c_lo M_b E_in : ℝ}
    (hs : 0 < s) (hx : ∀ j', |x j'| ≤ B)
    (hms : r = 0 → 0 < (∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε)
    (hc_lo : r ≠ 0 → 0 < c_lo)
    (hlo : r ≠ 0 → c_lo ≤ s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε))
    (hs2 : r ≠ 0 → s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε) ≤ 2)
    (hM_b : r ≠ 0 →
      |s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε) - 1| ≤ M_b)
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + 2 * r + 3)) s_key) =
      castPoly (q := P.q (ℓ + 2 * r + 3)) v_x)
    (hE : ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) v_x j' -
      (P.Δ (ℓ + 2 * r + 3) : ℂ) * (x j' : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (B * (Real.sqrt s * (if r = 0 then 1 else (Real.sqrt c_lo)⁻¹))) +
      ckksRmsNormErr P r ℓ s B c_lo M_b E_in < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksRmsNorm P rlk r ℓ rotKeys s ε ct_x) j - (rmsNorm ε x j : ℂ)‖ ≤
      ckksRmsNormErr P r ℓ s B c_lo M_b E_in / P.Δ ℓ +
        |rmsNorm ε x j| *
          |s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε) - 1| ^ (2 ^ r) := by
  have hms_pos : 0 < (∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε := by
    by_cases hr : r = 0
    · exact hms hr
    · exact pos_of_mul_pos_right ((hc_lo hr).trans_le (hlo hr)) hs.le
  refine decrypt_real_approx_le P
    (ckksRmsNorm_phase_and_error_le P hrlk rotKeys e_rot hrot he_rot s ε ct_x v_x x hx
      (fun _ => hc_lo) (fun _ => hlo) (fun _ hr => (hs2 hr).trans (by norm_num))
      (fun _ => hM_b) hph hE)
    (fun j' => ?_) hnowrap j ?_
  · rw [rmsNormApprox, abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hs)]
    have hinv := abs_invSqrt_scaled_le hc_lo hlo (fun hr => (hs2 hr).trans (by norm_num))
    exact mul_le_mul (hx j') (mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg s)) (by positivity)
      ((abs_nonneg _).trans (hx j'))
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_rmsNormApprox_sub_rmsNorm_le x j hs hms_pos hs2

/-! ### 4. Leveled Homomorphic CKKS LayerNorm -/

/-- Closed-form canonical-embedding `ℓ_∞` error bound for `ckksLayerNorm`, delegating to
`ckksRmsNormErr` with centered slot bound `2 * B`. -/
@[expose] noncomputable def ckksLayerNormErr {m : ℕ} (P : LeveledParams m)
    (r ℓ : ℕ) (s B c_lo M_b E_in : ℝ) : ℝ :=
  let n : ℕ := 2 ^ m / 2
  let ℓ_m := ℓ + 2 * r + 3
  let E_sum := ckksTotalSumsErr m (m - 1) P.b (P.ksLen (ℓ_m + 1)) P.kskBound E_in
  let E_mean := linCombErr P ℓ_m ![(1 : ℝ) / (n : ℝ)] ((n : ℝ) * B) E_sum
  ckksRmsNormErr P r ℓ s (2 * B) c_lo M_b (dropErr P ℓ_m B E_in + E_mean)

/-- Depth-`2 * r + 4` leveled homomorphic CKKS LayerNorm evaluating `layerNormApprox r s ε` from
level `ℓ + 2 * r + 4` to level `ℓ` by mean-centering `ct_x` and calling `ckksRmsNorm`. -/
noncomputable def ckksLayerNorm {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (r ℓ : ℕ)
    (rotKeysMean : Fin (m - 1) →
      KeySwitchKey (2 ^ m) (P.q (ℓ + 2 * r + 4)) (P.ksLen (ℓ + 2 * r + 4)))
    (rotKeysRms : Fin (m - 1) →
      KeySwitchKey (2 ^ m) (P.q (ℓ + 2 * r + 2)) (P.ksLen (ℓ + 2 * r + 2)))
    (s ε : ℝ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r + 4))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  let n : ℕ := 2 ^ m / 2
  let ℓ_m := ℓ + 2 * r + 3
  let ct_sum := RLWE.materializeCiphertext (totalSumsCt P.b (P.ksLen (ℓ_m + 1)) rotKeysMean ct_x)
  let ct_mean := RLWE.materializeCiphertext
    (ckksLinCombRescale P ℓ_m ![(1 : ℝ) / (n : ℝ)] ![ct_sum])
  let ct_xd := RLWE.materializeCiphertext (ckksDropLevel P ℓ_m ct_x)
  ckksRmsNorm P rlk r ℓ rotKeysRms s ε (RLWE.materializeCiphertext (ct_xd - ct_mean))

/-- `ckksLayerNorm` depends on `rlk` only at the same active levels as `ckksRmsNorm` (never reading
gap levels `ℓ + 3` or `ℓ + 2 * r + 2`). -/
theorem ckksLayerNorm_congr_rlk {m : ℕ} (P : LeveledParams m)
    {rlk₁ rlk₂ : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)} (r ℓ : ℕ)
    (rotKeysMean : Fin (m - 1) →
      KeySwitchKey (2 ^ m) (P.q (ℓ + 2 * r + 4)) (P.ksLen (ℓ + 2 * r + 4)))
    (rotKeysRms : Fin (m - 1) →
      KeySwitchKey (2 ^ m) (P.q (ℓ + 2 * r + 2)) (P.ksLen (ℓ + 2 * r + 2)))
    (s ε : ℝ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r + 4)))
    (h : ∀ k, k = ℓ + 1 ∨
        (r ≠ 0 ∧ (k = ℓ + 2 ∨ (ℓ + 4 ≤ k ∧ k ≤ ℓ + 2 * r + 1) ∨ k = ℓ + 2 * r + 3)) →
      rlk₁ k = rlk₂ k) :
    ckksLayerNorm P rlk₁ r ℓ rotKeysMean rotKeysRms s ε ct_x =
      ckksLayerNorm P rlk₂ r ℓ rotKeysMean rotKeysRms s ε ct_x :=
  ckksRmsNorm_congr_rlk P r ℓ rotKeysRms s ε _ h

private theorem ckksCenterReal {m ℓ : ℕ} (P : LeveledParams m) {s_key : Negacyclic ℤ (2 ^ m)}
    (hs : ∀ i, |s_key.coeffs i| ≤ P.secretBound)
    (rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q (ℓ + 1)) (P.ksLen (ℓ + 1)))
    (e_rot : Fin (m - 1) → Fin (P.ksLen (ℓ + 1)) → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ i : Fin (m - 1),
      IsKSK P.b (castPoly (q := P.q (ℓ + 1)) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ i.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ i.val)) (castPoly (q := P.q (ℓ + 1)) s_key))
        (rotKeys i) (e_rot i))
    (he_rot : ∀ i j k, |(e_rot i j).coeffs k| ≤ P.kskBound)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 1))) (v_x : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {B E_in : ℝ} (hx : ∀ j, |x j| ≤ B)
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + 1)) s_key) = castPoly (q := P.q (ℓ + 1)) v_x)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_x j -
      (P.Δ (ℓ + 1) : ℂ) * (x j : ℂ)‖ ≤ E_in) :
    let ct_sum := RLWE.materializeCiphertext (totalSumsCt P.b (P.ksLen (ℓ + 1)) rotKeys ct_x)
    let ct_mean := RLWE.materializeCiphertext
      (ckksLinCombRescale P ℓ ![(1 : ℝ) / (2 ^ m / 2 : ℕ)] ![ct_sum])
    let ct_xd := RLWE.materializeCiphertext (ckksDropLevel P ℓ ct_x)
    let E_sum := ckksTotalSumsErr m (m - 1) P.b (P.ksLen (ℓ + 1)) P.kskBound E_in
    let E_mean := linCombErr P ℓ ![(1 : ℝ) / (2 ^ m / 2 : ℕ)] ((2 ^ m / 2 : ℕ) * B) E_sum
    ∃ v_c : Negacyclic ℤ (2 ^ m),
      (RLWE.materializeCiphertext (ct_xd - ct_mean)).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v_c ∧
      (∀ j, |x j - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)| ≤ 2 * B) ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_c j -
        (P.Δ ℓ : ℂ) * ((x j - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ) : ℝ) : ℂ)‖ ≤
        dropErr P ℓ B E_in + E_mean := by
  obtain ⟨v_m, hp_m, he_m⟩ := ckksScaledSumReal P hs rotKeys e_rot hrot he_rot
    ((1 : ℝ) / (2 ^ m / 2 : ℕ)) ct_x v_x x hx hph hE
  obtain ⟨v_d, hp_d, he_d⟩ := ckksDropLevel_phase_and_error_le P hs ct_x v_x x hx hph hE
  refine ⟨v_d - v_m, ?_, fun j => ?_, fun j => ?_⟩
  · rw [RLWE.materializeCiphertext_eq, Ciphertext.phase_sub, RLWE.materializeCiphertext_eq,
      hp_d, hp_m, map_sub]
  · have hn : (0 : ℝ) < (2 ^ m / 2 : ℕ) := Nat.cast_pos.mpr (halfDim_pos (one_le_of_fin_half j))
    have hmean : |(∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)| ≤ B := by
      rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
      calc |∑ k : Fin (2 ^ m / 2), x k|
          ≤ ∑ k : Fin (2 ^ m / 2), |x k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin (2 ^ m / 2), B := Finset.sum_le_sum fun k _ => hx k
        _ = B * (2 ^ m / 2 : ℕ) := by simp [mul_comm]
    linarith [abs_sub (x j) ((∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)), hx j]
  · rw [show x j - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ) =
        x j - (1 : ℝ) / (2 ^ m / 2 : ℕ) * ∑ k : Fin (2 ^ m / 2), x k by ring,
      map_sub, Pi.sub_apply, Complex.ofReal_sub, mul_sub, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add (he_d j) (he_m j))

/-- Phase identity and canonical-embedding `ℓ_∞` error bound for `ckksLayerNorm` against
`layerNormApprox r s ε x j`, composing `ckksCenterReal` with `ckksRmsNorm_phase_and_error_le`. -/
theorem ckksLayerNorm_phase_and_error_le {m r ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk)
    (rotKeysMean : Fin (m - 1) →
      KeySwitchKey (2 ^ m) (P.q (ℓ + 2 * r + 4)) (P.ksLen (ℓ + 2 * r + 4)))
    (e_rotMean : Fin (m - 1) → Fin (P.ksLen (ℓ + 2 * r + 4)) → Negacyclic ℤ (2 ^ m))
    (hrotMean : ∀ i : Fin (m - 1),
      IsKSK P.b (castPoly (q := P.q (ℓ + 2 * r + 4)) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ i.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ i.val)) (castPoly (q := P.q (ℓ + 2 * r + 4)) s_key))
        (rotKeysMean i) (e_rotMean i))
    (he_rotMean : ∀ i j k, |(e_rotMean i j).coeffs k| ≤ P.kskBound)
    (rotKeysRms : Fin (m - 1) →
      KeySwitchKey (2 ^ m) (P.q (ℓ + 2 * r + 2)) (P.ksLen (ℓ + 2 * r + 2)))
    (e_rotRms : Fin (m - 1) → Fin (P.ksLen (ℓ + 2 * r + 2)) → Negacyclic ℤ (2 ^ m))
    (hrotRms : r ≠ 0 → ∀ i : Fin (m - 1),
      IsKSK P.b (castPoly (q := P.q (ℓ + 2 * r + 2)) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ i.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ i.val)) (castPoly (q := P.q (ℓ + 2 * r + 2)) s_key))
        (rotKeysRms i) (e_rotRms i))
    (he_rotRms : r ≠ 0 → ∀ i j k, |(e_rotRms i j).coeffs k| ≤ P.kskBound)
    (s ε : ℝ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r + 4)))
    (v_x : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) {B c_lo M_b E_in : ℝ}
    (hx : ∀ j, |x j| ≤ B)
    (hc_lo : m ≠ 0 → r ≠ 0 → 0 < c_lo)
    (hlo : m ≠ 0 → r ≠ 0 →
      c_lo ≤ s * ((∑ i : Fin (2 ^ m / 2),
        (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε))
    (hs4 : m ≠ 0 → r ≠ 0 →
      s * ((∑ i : Fin (2 ^ m / 2),
        (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) ≤ 4)
    (hM_b : m ≠ 0 → r ≠ 0 →
      |s * ((∑ i : Fin (2 ^ m / 2),
        (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) - 1| ≤
        M_b)
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + 2 * r + 4)) s_key) =
      castPoly (q := P.q (ℓ + 2 * r + 4)) v_x)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_x j -
      (P.Δ (ℓ + 2 * r + 4) : ℂ) * (x j : ℂ)‖ ≤ E_in) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksLayerNorm P rlk r ℓ rotKeysMean rotKeysRms s ε ct_x).phase
        (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * (layerNormApprox r s ε x j : ℂ)‖ ≤
        ckksLayerNormErr P r ℓ s B c_lo M_b E_in := by
  obtain ⟨v_c, hpc, hxc, hec⟩ := ckksCenterReal P (ℓ := ℓ + 2 * r + 3) hrlk.secret_le rotKeysMean
    e_rotMean hrotMean he_rotMean ct_x v_x x hx hph hE
  exact ckksRmsNorm_phase_and_error_le P hrlk rotKeysRms e_rotRms hrotRms he_rotRms s ε _ v_c _
    hxc hc_lo hlo hs4 hM_b hpc hec

/-- End-to-end slotwise decryption error bound for `ckksLayerNorm` against `layerNorm ε x j`. -/
theorem decrypt_ckksLayerNorm_error_le {m r ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk)
    (rotKeysMean : Fin (m - 1) →
      KeySwitchKey (2 ^ m) (P.q (ℓ + 2 * r + 4)) (P.ksLen (ℓ + 2 * r + 4)))
    (e_rotMean : Fin (m - 1) → Fin (P.ksLen (ℓ + 2 * r + 4)) → Negacyclic ℤ (2 ^ m))
    (hrotMean : ∀ i : Fin (m - 1),
      IsKSK P.b (castPoly (q := P.q (ℓ + 2 * r + 4)) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ i.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ i.val)) (castPoly (q := P.q (ℓ + 2 * r + 4)) s_key))
        (rotKeysMean i) (e_rotMean i))
    (he_rotMean : ∀ i j k, |(e_rotMean i j).coeffs k| ≤ P.kskBound)
    (rotKeysRms : Fin (m - 1) →
      KeySwitchKey (2 ^ m) (P.q (ℓ + 2 * r + 2)) (P.ksLen (ℓ + 2 * r + 2)))
    (e_rotRms : Fin (m - 1) → Fin (P.ksLen (ℓ + 2 * r + 2)) → Negacyclic ℤ (2 ^ m))
    (hrotRms : r ≠ 0 → ∀ i : Fin (m - 1),
      IsKSK P.b (castPoly (q := P.q (ℓ + 2 * r + 2)) s_key)
        (galoisAutomorph (Nat.powMod 5 (2 ^ i.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ i.val)) (castPoly (q := P.q (ℓ + 2 * r + 2)) s_key))
        (rotKeysRms i) (e_rotRms i))
    (he_rotRms : r ≠ 0 → ∀ i j k, |(e_rotRms i j).coeffs k| ≤ P.kskBound)
    (s ε : ℝ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r + 4)))
    (v_x : Negacyclic ℤ (2 ^ m)) (x : Fin (2 ^ m / 2) → ℝ) {B c_lo M_b E_in : ℝ}
    (hs : 0 < s) (hx : ∀ j', |x j'| ≤ B)
    (hvar : r = 0 → 0 < (∑ i : Fin (2 ^ m / 2),
      (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε)
    (hc_lo : r ≠ 0 → 0 < c_lo)
    (hlo : r ≠ 0 → c_lo ≤ s * ((∑ i : Fin (2 ^ m / 2),
      (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε))
    (hs2 : r ≠ 0 → s * ((∑ i : Fin (2 ^ m / 2),
      (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) ≤ 2)
    (hM_b : r ≠ 0 → |s * ((∑ i : Fin (2 ^ m / 2),
      (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) - 1| ≤
      M_b)
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + 2 * r + 4)) s_key) =
      castPoly (q := P.q (ℓ + 2 * r + 4)) v_x)
    (hE : ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) v_x j' -
      (P.Δ (ℓ + 2 * r + 4) : ℂ) * (x j' : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * ((2 * B) * (Real.sqrt s * (if r = 0 then 1 else (Real.sqrt c_lo)⁻¹))) +
      ckksLayerNormErr P r ℓ s B c_lo M_b E_in < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksLayerNorm P rlk r ℓ rotKeysMean rotKeysRms s ε ct_x) j - (layerNorm ε x j : ℂ)‖ ≤
      ckksLayerNormErr P r ℓ s B c_lo M_b E_in / P.Δ ℓ +
        |layerNorm ε x j| *
          |s * ((∑ i : Fin (2 ^ m / 2),
            (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) -
            1| ^ (2 ^ r) := by
  obtain ⟨v_c, hpc, hxc, hec⟩ := ckksCenterReal P (ℓ := ℓ + 2 * r + 3) hrlk.secret_le rotKeysMean
    e_rotMean hrotMean he_rotMean ct_x v_x x hx hph hE
  exact decrypt_ckksRmsNorm_error_le P hrlk rotKeysRms e_rotRms hrotRms he_rotRms s ε _ v_c _ hs
    hxc hvar hc_lo hlo hs2 hM_b hpc hec hnowrap j

/-! ### 5. Concrete Non-Vacuity Witness (`m = 0`) -/

-- Empty-slot (`m = 0`) boundary witness: universally quantified over arbitrary `P`, `s_key`,
-- `rlk` (assuming `hrlk : P.ValidRelinKeys s_key rlk`), `r`, `ℓ`, `s`, `ε`, `rk_r`, `rk_m`, and
-- phase-linked ciphertexts `ct3, v3, ct4, v4` (`hp3, hp4`).
-- Non-vacuous `m = 2` and `m = 1` witnesses live in `CslibFrontierTests/Crypto/CKKS.lean`.
private example (P : LeveledParams 0) (s_key : Negacyclic ℤ (2 ^ 0))
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ 0) (P.q k) (P.ksLen k)) (hrlk : P.ValidRelinKeys s_key rlk)
    (r ℓ : ℕ) (s ε : ℝ)
    (rk_r : Fin (0 - 1) → KeySwitchKey (2 ^ 0) (P.q (ℓ + 2 * r + 2)) (P.ksLen (ℓ + 2 * r + 2)))
    (rk_m : Fin (0 - 1) → KeySwitchKey (2 ^ 0) (P.q (ℓ + 2 * r + 4)) (P.ksLen (ℓ + 2 * r + 4)))
    (ct3 : Ciphertext (2 ^ 0) (P.q (ℓ + 2 * r + 3))) (v3 : Negacyclic ℤ (2 ^ 0))
    (ct4 : Ciphertext (2 ^ 0) (P.q (ℓ + 2 * r + 4))) (v4 : Negacyclic ℤ (2 ^ 0))
    (hp3 : ct3.phase (castPoly s_key) = castPoly v3)
    (hp4 : ct4.phase (castPoly s_key) = castPoly v4) :
    (∃ v', (ckksRmsNorm P rlk r ℓ rk_r s ε ct3).phase (castPoly s_key) = castPoly v') ∧
    (∃ v', (ckksLayerNorm P rlk r ℓ rk_m rk_r s ε ct4).phase (castPoly s_key) = castPoly v') := by
  have hm0 {Q : Prop} : 0 ≠ 0 → Q := fun h => absurd rfl h
  obtain ⟨v1, hv1, _⟩ := ckksRmsNorm_phase_and_error_le P hrlk rk_r (fun i => i.elim0)
    (fun _ i => i.elim0) (fun _ i => i.elim0) s ε ct3 v3 Fin.elim0
    (B := 0) (c_lo := 0) (M_b := 0) (E_in := 0) (fun j => j.elim0) hm0 hm0 hm0 hm0 hp3
    (fun j => j.elim0)
  obtain ⟨v2, hv2, _⟩ := ckksLayerNorm_phase_and_error_le P hrlk rk_m (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) rk_r (fun i => i.elim0) (fun _ i => i.elim0)
    (fun _ i => i.elim0) s ε ct4 v4 Fin.elim0 (B := 0) (c_lo := 0) (M_b := 0) (E_in := 0)
    (fun j => j.elim0) hm0 hm0 hm0 hm0 hp4 (fun j => j.elim0)
  exact ⟨⟨v1, hv1⟩, ⟨v2, hv2⟩⟩

end Cslib.Crypto.RLWE.CKKS
