/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Leveled CKKS Scalar, Linear-Combination, and Level-Drop Operations

Defines and analyzes the Chebyshev-independent leveled homomorphic CKKS primitives reused across
polynomial evaluation, reciprocal approximation, exponential, square root, sign, and comparison
modules (background: [CheonKimKimSong2017, CheonHanKimKimSong2018]):

1. **Primitive operations** (`ckksScalar`, `ckksLinCombRescale`, `ckksDropLevel`, `ckksDropLevels`):
   trivial noiseless-mask scalar encryption, real-scalar linear combination followed by rescaling,
   and single- or multi-level drops via scalar multiplication by `1` and rescaling.
2. **Error recurrences** (`linCombErr`, `dropErr`, `dropLevelsErr`): `@[expose]` canonical-embedding
   `ℓ_∞` error bounds parameterized by an explicit slot magnitude bound `M : ℝ`.
3. **Phase, error, transport, and decryption helpers** (`ckksScalar_phase_and_error_le`,
   `ckksLinCombRescale_phase_and_error_le`, `ckksDropLevel_phase_and_error_le`,
   `ckksLinCombRescale_singleton_phase_and_error_le`, `ckksDropLevels_phase_and_error_le`,
   `phase_cast_level`, `add_real_approx_phase_and_error_le`, `decrypt_real_approx_le`).

## Scope

Depends only on `CslibFrontier.Crypto.Computational.RLWE.CKKS` and `CslibFrontier.Init` (zero
Chebyshev dependency). All bounds are deterministic worst-case canonical-embedding `ℓ_∞` bounds on
real slot vectors `Fin (2 ^ m / 2) → ℝ`, built on `CKKS.rescale_phase_error_le` and
`CKKS.decrypt_approx_error_le`. `ckksLinCombRescale_phase_and_error_le` guards the secret-key bound
on `N ≠ 0 →`, `ckksDropLevels_phase_and_error_le` guards both secret-key and slot-magnitude bounds
on `r ≠ 0 →`, and `decrypt_real_approx_le` derives `1 ≤ m` internally from `j : Fin (2 ^ m / 2)`.
All operations and error helpers are marked `@[expose]` for reuse by downstream and native modules.
`ckksScalar`, `ckksLinCombRescale`, `ckksDropLevel`, and `ckksDropLevels` use `Real.round` and are
therefore `noncomputable`. No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksScalar`: trivial noiseless-mask encryption of a constant real scalar.
* `Cslib.Crypto.RLWE.CKKS.ckksLinCombRescale`: real-scalar linear combination of level-`ℓ + 1`
  ciphertexts followed by rescaling to level `ℓ`.
* `Cslib.Crypto.RLWE.CKKS.ckksDropLevel`, `Cslib.Crypto.RLWE.CKKS.ckksDropLevels`: drop a
  ciphertext by one or `r` levels via scalar multiplication by `1` and rescaling.
* `Cslib.Crypto.RLWE.CKKS.linCombErr`, `Cslib.Crypto.RLWE.CKKS.dropErr`,
  `Cslib.Crypto.RLWE.CKKS.dropLevelsErr`: `@[expose]` canonical-embedding `ℓ_∞` error bounds.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksScalar_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksLinCombRescale_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksDropLevel_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksLinCombRescale_singleton_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksDropLevels_phase_and_error_le`: phase identity and
  canonical-embedding error bounds for scalar, linear-combination, and level-drop operations.
* `Cslib.Crypto.RLWE.CKKS.phase_cast_level`,
  `Cslib.Crypto.RLWE.CKKS.add_real_approx_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_real_approx_le`: level-transport, ciphertext-addition, and
  real-target decryption error helpers.

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, LNCS, pp. 360–384,
  Springer, 2018 (background on leveled CKKS evaluation).
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 409–437,
  Springer, 2017 (background on leveled approximate CKKS arithmetic and rescaling).
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE

/-! ### Leveled CKKS Operations and Error Bounds -/

/-- Trivial noiseless-mask CKKS encryption of a constant real scalar `a` at level `ℓ`. -/
@[expose] noncomputable def ckksScalar {m : ℕ} (P : LeveledParams m) (ℓ : ℕ) (a : ℝ) :
    Ciphertext (2 ^ m) (P.q ℓ) :=
  ⟨0, (round (P.Δ ℓ * a) : ZMod (P.q ℓ)) • (1 : Negacyclic (ZMod (P.q ℓ)) (2 ^ m))⟩

/-- Real-scalar linear combination of level-`ℓ + 1` ciphertexts followed by rescaling to `ℓ`. -/
@[expose] noncomputable def ckksLinCombRescale {m N : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (c : Fin N → ℝ) (cts : Fin N → Ciphertext (2 ^ m) (P.q (ℓ + 1))) :
    Ciphertext (2 ^ m) (P.q ℓ) :=
  rescale (P.q (ℓ + 1)) (P.q ℓ)
    ⟨∑ i : Fin N, (round (P.Δ (ℓ + 1) * c i) : ZMod (P.q (ℓ + 1))) • (cts i).mask,
     ∑ i : Fin N, (round (P.Δ (ℓ + 1) * c i) : ZMod (P.q (ℓ + 1))) • (cts i).body⟩

/-- Drop a ciphertext from level `ℓ + 1` to level `ℓ` via scalar multiplication by `1` and
rescaling. -/
@[expose] noncomputable def ckksDropLevel {m : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  ckksLinCombRescale P ℓ (fun _ : Fin 1 => (1 : ℝ)) (fun _ => ct)

/-- Drop `r` levels with `ckksDropLevel`, from level `ℓ + r` to level `ℓ`. -/
@[expose] noncomputable def ckksDropLevels {m : ℕ} (P : LeveledParams m) :
    (r ℓ : ℕ) → Ciphertext (2 ^ m) (P.q (ℓ + r)) → Ciphertext (2 ^ m) (P.q ℓ)
  | 0, _, ct => ct
  | r + 1, ℓ, ct => ckksDropLevels P r ℓ (ckksDropLevel P (ℓ + r) ct)

/-- Canonical-embedding error bound for a real-scalar linear combination and rescale from level
`ℓ + 1` to level `ℓ`. -/
@[expose] noncomputable def linCombErr {m N : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (c : Fin N → ℝ) (M E : ℝ) : ℝ :=
  ((P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)) *
    (∑ i : Fin N, ((P.Δ (ℓ + 1) * |c i| + 1 / 2) * E + P.Δ (ℓ + 1) * M / 2)) +
    rescaleNoise P

/-- Canonical-embedding error bound for dropping a level from `ℓ + 1` to `ℓ` via rescaling. -/
@[expose] noncomputable def dropErr {m : ℕ} (P : LeveledParams m) (ℓ : ℕ) (M E : ℝ) : ℝ :=
  ((P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)) * ((P.Δ (ℓ + 1) + 1 / 2) * E + P.Δ (ℓ + 1) * M / 2) +
    rescaleNoise P

/-- Canonical-embedding `ℓ_∞` error bound after dropping `r` levels from input error `E`, for real
slot values bounded in magnitude by `M`. -/
@[expose] noncomputable def dropLevelsErr {m : ℕ} (P : LeveledParams m) (M : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, E => E
  | r + 1, ℓ, E => dropLevelsErr P M r ℓ (dropErr P (ℓ + r) M E)

/-! ### Phase, Error, Transport, and Decryption Theorems -/

/-- Phase and canonical-embedding error bound for `ckksScalar`: `ckksScalar P ℓ a` has a phase `v`
with `‖σ(v) j - Δ_ℓ * a‖ ≤ 1 / 2`. -/
theorem ckksScalar_phase_and_error_le {m ℓ : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : ℝ) :
    ∃ v : Negacyclic ℤ (2 ^ m),
      (ckksScalar P ℓ a).phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ ℓ : ℂ) * (a : ℂ)‖ ≤ 1 / 2 := by
  refine ⟨(round (P.Δ ℓ * a) : ℤ) • (1 : Negacyclic ℤ (2 ^ m)), ?_, fun j => ?_⟩
  · simp [ckksScalar, Ciphertext.phase, Int.cast_smul_eq_zsmul]
  · simp only [zsmul_eq_mul, mul_one, map_intCast, Pi.intCast_apply, ← Complex.ofReal_intCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_sub_comm]
    exact abs_sub_round (P.Δ ℓ * a)

/-- Phase and canonical-embedding error bound for `ckksLinCombRescale`: if each `cts i` has phase
`v i` with `‖σ(v i) j - Δ_{ℓ + 1} * t i j‖ ≤ E` and `|t i j| ≤ M`, then
`ckksLinCombRescale P ℓ c cts` has a phase `v'` approximating `Δ_ℓ * ∑ i, c i * t i j` within
`linCombErr P ℓ c M E`. The secret-key bound is only required when `N ≠ 0`. -/
theorem ckksLinCombRescale_phase_and_error_le {m N ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)} (hs : N ≠ 0 → ∀ i, |s_key.coeffs i| ≤ P.secretBound)
    (c : Fin N → ℝ) (cts : Fin N → Ciphertext (2 ^ m) (P.q (ℓ + 1)))
    (v : Fin N → Negacyclic ℤ (2 ^ m)) (t : Fin N → Fin (2 ^ m / 2) → ℝ) {M E : ℝ}
    (hM : ∀ i j, |t i j| ≤ M)
    (hph : ∀ i, (cts i).phase (castPoly (q := P.q (ℓ + 1)) s_key) =
      castPoly (q := P.q (ℓ + 1)) (v i))
    (hE : ∀ i j, ‖embedInt (pow_ne_zero m two_ne_zero) (v i) j -
      (P.Δ (ℓ + 1) : ℂ) * (t i j : ℂ)‖ ≤ E) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksLinCombRescale P ℓ c cts).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
        (P.Δ ℓ : ℂ) * ((∑ i, c i * t i j : ℝ) : ℂ)‖ ≤ linCombErr P ℓ c M E := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, by simp [ckksLinCombRescale, Ciphertext.phase,
        show rescale (P.q (ℓ + 1)) (P.q ℓ) (d := 2 ^ m) ⟨0, 0⟩ = ⟨0, 0⟩ from Ciphertext.ext
          (Negacyclic.ext (funext fun _ => by simp [ZMod.modulusSwitch]))
          (Negacyclic.ext (funext fun _ => by simp [ZMod.modulusSwitch]))], fun _ => ?_⟩
    simp only [map_zero, Pi.zero_apply, Finset.univ_eq_empty, Finset.sum_empty,
      Complex.ofReal_zero, mul_zero, sub_self, norm_zero, linCombErr, zero_add, rescaleNoise]
    positivity
  · have : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos (ℓ + 1)).ne'⟩
    let Δ1 := P.Δ (ℓ + 1)
    have hΔ : 0 < Δ1 := P.Δ_pos (ℓ + 1)
    have hd : (2 ^ m : ℕ) ≠ 0 := pow_ne_zero m two_ne_zero
    let k : Fin N → ℤ := fun i => round (Δ1 * c i)
    have hph_sum : (⟨∑ i, (k i : ZMod (P.q (ℓ + 1))) • (cts i).mask,
        ∑ i, (k i : ZMod (P.q (ℓ + 1))) • (cts i).body⟩ : Ciphertext (2 ^ m) (P.q (ℓ + 1))).phase
        (castPoly s_key) = castPoly (∑ i, k i • v i) := by
      simp only [Ciphertext.phase, Finset.sum_mul, ← Finset.sum_sub_distrib, map_sum,
        Int.cast_smul_eq_zsmul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [smul_mul_assoc, ← smul_sub, ← Ciphertext.phase, hph i, map_zsmul]
    obtain ⟨v', e_rs, hp', heq', _, hrs_emb⟩ := rescale_phase_error_le hd s_key _ _ hph_sum
    refine ⟨v', hp', fun j => ?_⟩
    let r : ℝ := (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)
    have hrnd (i : Fin N) := (abs_sub_comm _ _).trans_le (abs_sub_round (Δ1 * c i))
    have hk_le (i : Fin N) : |(k i : ℝ)| ≤ Δ1 * |c i| + 1 / 2 := by
      linarith [abs_sub_abs_le_abs_sub (k i : ℝ) (Δ1 * c i), hrnd i,
        show |Δ1 * c i| = Δ1 * |c i| by rw [abs_mul, abs_of_pos hΔ]]
    have hinner : ‖embedInt hd (∑ i, k i • v i) j - (Δ1 : ℂ) ^ 2 * ((∑ i, c i * t i j : ℝ) : ℂ)‖ ≤
        ∑ i, ((Δ1 * |c i| + 1 / 2) * E + Δ1 * M / 2) := by
      rw [show embedInt hd (∑ i, k i • v i) j - (Δ1 : ℂ) ^ 2 * ((∑ i, c i * t i j : ℝ) : ℂ) =
          ∑ i, ((k i : ℂ) * (embedInt hd (v i) j - (Δ1 : ℂ) * (t i j : ℂ)) +
            (((k i : ℝ) - Δ1 * c i : ℝ) : ℂ) * (Δ1 : ℂ) * (t i j : ℂ)) by
        simp only [map_sum, Finset.sum_apply, zsmul_eq_mul, Complex.ofReal_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          simp only [map_mul, Pi.mul_apply, map_intCast, Pi.intCast_apply, Complex.ofReal_sub,
            Complex.ofReal_mul, Complex.ofReal_intCast]
          ring]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans ?_)
      simp only [norm_mul, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hΔ]
      have h2 := mul_le_mul_of_nonneg_right (hrnd i) hΔ.le
      linarith [mul_le_mul (hk_le i) (hE i j) (norm_nonneg _) (by positivity),
        mul_le_mul h2 (hM i j) (abs_nonneg _) (by positivity)]
    have hsum_s : ∑ l, |(s_key.coeffs l : ℝ)| ≤ ((2 ^ m : ℕ) : ℝ) * P.secretBound :=
      (Finset.sum_le_card_nsmul _ _ (P.secretBound : ℝ)
        fun l _ => by exact_mod_cast hs hN.ne' l).trans_eq (by simp)
    rw [show embedInt hd v' j - (P.Δ ℓ : ℂ) * ((∑ i, c i * t i j : ℝ) : ℂ) =
        (r : ℂ) * (embedInt hd (∑ i, k i • v i) j - (Δ1 : ℂ) ^ 2 * ((∑ i, c i * t i j : ℝ) : ℂ))
          + canonicalEmbed (2 ^ m) hd (mapPoly Complex.ofRealHom e_rs) j by
      have hsc : (P.Δ ℓ : ℂ) = (r : ℂ) * (Δ1 : ℂ) ^ 2 := by exact_mod_cast P.scale_step ℓ
      simp only [embedInt_eq_canonicalEmbedReal, canonicalEmbedReal_apply, heq', map_add,
        mapPoly_smul, Complex.ofRealHom_eq_coe, canonicalEmbed_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hsc, r]
      ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    unfold linCombErr rescaleNoise rescaleNoiseOfBound
    nlinarith [mul_le_mul_of_nonneg_left hinner (show 0 ≤ r by positivity), hrs_emb j]

/-- Phase and canonical-embedding error bound for `ckksDropLevel`: if `ct` has phase `v` with
`‖σ(v) j - Δ_{ℓ + 1} * t j‖ ≤ E` and `|t j| ≤ M`, then `ckksDropLevel P ℓ ct` has a phase `v'`
with `‖σ(v') j - Δ_ℓ * t j‖ ≤ dropErr P ℓ M E`. -/
theorem ckksDropLevel_phase_and_error_le {m ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)} (hs : ∀ i, |s_key.coeffs i| ≤ P.secretBound)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1))) (v : Negacyclic ℤ (2 ^ m)) (t : Fin (2 ^ m / 2) → ℝ)
    {M E : ℝ} (hM : ∀ j, |t j| ≤ M)
    (hph : ct.phase (castPoly (q := P.q (ℓ + 1)) s_key) = castPoly (q := P.q (ℓ + 1)) v)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ (ℓ + 1) : ℂ) * (t j : ℂ)‖ ≤ E) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksDropLevel P ℓ ct).phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j - (P.Δ ℓ : ℂ) * (t j : ℂ)‖ ≤
        dropErr P ℓ M E := by
  have h := ckksLinCombRescale_phase_and_error_le P (fun _ => hs)
    (fun _ : Fin 1 => (1 : ℝ)) (fun _ => ct) (fun _ => v) (fun _ => t) (fun _ => hM)
    (fun _ => hph) (fun _ => hE)
  simpa only [ckksDropLevel, linCombErr, dropErr, Fin.sum_univ_one, abs_one, mul_one, one_mul]
    using h

/-- Transport a phase identity and real-slot canonical-embedding error bound across a level
equality `ℓ₁ = ℓ₂`. -/
theorem phase_cast_level {m ℓ₁ ℓ₂ : ℕ} (P : LeveledParams m) {s_key : Negacyclic ℤ (2 ^ m)}
    (h : ℓ₁ = ℓ₂) {ct : Ciphertext (2 ^ m) (P.q ℓ₁)} {v : Negacyclic ℤ (2 ^ m)}
    {t : Fin (2 ^ m / 2) → ℝ} {E : ℝ}
    (hph : ct.phase (castPoly (q := P.q ℓ₁) s_key) = castPoly (q := P.q ℓ₁) v)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ ℓ₁ : ℂ) * (t j : ℂ)‖ ≤ E) :
    (congrArg P.q h ▸ ct).phase (castPoly (q := P.q ℓ₂) s_key) = castPoly (q := P.q ℓ₂) v ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ ℓ₂ : ℂ) * (t j : ℂ)‖ ≤ E := by
  subst h
  exact ⟨hph, hE⟩

/-- Phase identity and canonical-embedding error bound for adding two leveled CKKS ciphertexts
encoding real slot vectors at the same level `ℓ`. -/
theorem add_real_approx_phase_and_error_le {m ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)} {ct₁ ct₂ : Ciphertext (2 ^ m) (P.q ℓ)}
    {v₁ v₂ : Negacyclic ℤ (2 ^ m)} {t₁ t₂ : Fin (2 ^ m / 2) → ℝ} {E₁ E₂ : ℝ}
    (hph₁ : ct₁.phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v₁)
    (hph₂ : ct₂.phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v₂)
    (hE₁ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₁ j - (P.Δ ℓ : ℂ) * (t₁ j : ℂ)‖ ≤ E₁)
    (hE₂ : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v₂ j - (P.Δ ℓ : ℂ) * (t₂ j : ℂ)‖ ≤ E₂) :
    (ct₁ + ct₂).phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) (v₁ + v₂) ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (v₁ + v₂) j -
        (P.Δ ℓ : ℂ) * ((t₁ j + t₂ j : ℝ) : ℂ)‖ ≤ E₁ + E₂ := by
  refine ⟨by rw [Ciphertext.phase_add, hph₁, hph₂, map_add], fun j => ?_⟩
  rw [map_add, Pi.add_apply, Complex.ofReal_add, mul_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (hE₁ j) (hE₂ j))

/-- Single-input scaling and rescaling phase-error bound, specializing
`ckksLinCombRescale_phase_and_error_le` to `N = 1`. -/
theorem ckksLinCombRescale_singleton_phase_and_error_le {m ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)}
    (hs : ∀ i, |s_key.coeffs i| ≤ P.secretBound) (α : ℝ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1))) (v : Negacyclic ℤ (2 ^ m))
    (t : Fin (2 ^ m / 2) → ℝ) {M E : ℝ} (hM : ∀ j, |t j| ≤ M)
    (hph : ct.phase (castPoly (q := P.q (ℓ + 1)) s_key) = castPoly (q := P.q (ℓ + 1)) v)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ (ℓ + 1) : ℂ) * (t j : ℂ)‖ ≤ E) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksLinCombRescale P ℓ ![α] ![ct]).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j - (P.Δ ℓ : ℂ) * ((α * t j : ℝ) : ℂ)‖ ≤
        linCombErr P ℓ ![α] M E := by
  obtain ⟨v', hp, he⟩ := ckksLinCombRescale_phase_and_error_le P (fun _ => hs) ![α] ![ct]
    (fun _ => v) (fun _ => t) (fun _ => hM)
    (fun i => (Subsingleton.elim i 0) ▸ hph)
    (fun _ => hE)
  exact ⟨v', hp, fun j => by simpa only [Fin.sum_univ_one, Matrix.cons_val_zero] using he j⟩

/-- Combined homomorphic and analytic decryption error bound for a real-valued target: derives
`1 ≤ m` internally from `j` via `one_le_of_fin_half`. -/
theorem decrypt_real_approx_le {m ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)} {ct : Ciphertext (2 ^ m) (P.q ℓ)}
    {t : Fin (2 ^ m / 2) → ℝ} {target : ℂ} {M E ε : ℝ}
    (hph : ∃ v' : Negacyclic ℤ (2 ^ m),
      ct.phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v' ∧
      ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) v' j' - (P.Δ ℓ : ℂ) * (t j' : ℂ)‖ ≤ E)
    (hM : ∀ j', |t j'| ≤ M) (hnowrap : P.Δ ℓ * M + E < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) (hana : ‖(t j : ℂ) - target‖ ≤ ε) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key) ct j - target‖ ≤
      E / P.Δ ℓ + ε := by
  obtain ⟨v', hv'_ph, hv'_err⟩ := hph
  have hnw i : |(v'.coeffs i : ℝ)| < (P.q ℓ : ℝ) / 2 :=
    (abs_coeffs_int_le_of_approx (one_le_of_fin_half j) (P.Δ_pos ℓ).le v'
      (fun j' => (t j' : ℂ))
      (fun j' => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM j')
      hv'_err i).trans_lt hnowrap
  exact (norm_sub_le_norm_sub_add_norm_sub _ (t j : ℂ) _).trans (add_le_add
    (decrypt_approx_error_le (pow_ne_zero m two_ne_zero) (P.Δ_pos ℓ)
      (castPoly (q := P.q ℓ) s_key) ct v' (fun j' => (t j' : ℂ)) hv'_ph hnw hv'_err j) hana)

/-- Phase and canonical-embedding error bound for `ckksDropLevels`: if `ct` has phase `v` with
`‖σ(v) j - Δ_{ℓ + r} * t j‖ ≤ E` and (when `r ≠ 0`) `|s_key.coeffs i| ≤ P.secretBound` and
`|t j| ≤ M`, then `ckksDropLevels P r ℓ ct` has a phase `v'` with
`‖σ(v') j - Δ_ℓ * t j‖ ≤ dropLevelsErr P M r ℓ E`. -/
theorem ckksDropLevels_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)} (r ℓ : ℕ)
    (hs : r ≠ 0 → ∀ i, |s_key.coeffs i| ≤ P.secretBound)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + r))) (v : Negacyclic ℤ (2 ^ m))
    (t : Fin (2 ^ m / 2) → ℝ) {M E : ℝ} (hM : r ≠ 0 → ∀ j, |t j| ≤ M)
    (hph : ct.phase (castPoly (q := P.q (ℓ + r)) s_key) = castPoly (q := P.q (ℓ + r)) v)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ (ℓ + r) : ℂ) * (t j : ℂ)‖ ≤ E) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksDropLevels P r ℓ ct).phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j - (P.Δ ℓ : ℂ) * (t j : ℂ)‖ ≤
        dropLevelsErr P M r ℓ E := by
  induction r generalizing E v with
  | zero => exact ⟨v, hph, hE⟩
  | succ r ih =>
    have hs' := hs (Nat.succ_ne_zero r)
    have hM' := hM (Nat.succ_ne_zero r)
    obtain ⟨v₁, hp₁, he₁⟩ := ckksDropLevel_phase_and_error_le P hs' ct v t hM' hph hE
    obtain ⟨v₂, hp₂, he₂⟩ := ih (fun _ => hs') _ v₁ (fun _ => hM') hp₁ he₁
    exact ⟨v₂, hp₂, fun j => he₂ j⟩

end Cslib.Crypto.RLWE.CKKS
