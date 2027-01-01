/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Chebyshev
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ModRaise
public import CslibFrontier.Init

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# End-to-End Four-Stage CKKS Bootstrapping

Assembles the four-stage CKKS bootstrapping pipeline (`ModRaise → CoeffToSlot → EvalMod →
SlotToCoeff`) over `Negacyclic (ZMod _) (2 ^ m)` (`1 ≤ m`; `m = 0` gives `0` complex slots),
consuming `r + b + s + 1` multiplicative levels from `L_top = ℓ_out + r + b + s + 1` down to
`ℓ_out` and refreshing a ciphertext from `q₀` to `P.q ℓ_out` without intermediate decryption
(background: [CheonHanKimKimSong2018], [CheonKimKimSong2017], [LeeLeeLeeKimNo2021]):

1. **`ModRaise`:** lifts `ct_in : Ciphertext (2 ^ m) q₀` (`phase = v_in`, `‖v_in‖_∞ ≤ B_v`,
   `2 * B_v < q₀`) to `P.q L_top` (bound once as `let ct_raised := modRaise ...`), giving phase
   `v_in + q₀ • I` with `|I_i| ≤ (2 ^ m * P.secretBound + 1) / 2`.
2. **`CoeffToSlot`:** applies `coeffToSlotHalf` (for `hi = false` and `hi = true`) at scale
   `Δ_c2s = P.Δ L_top / (2 ^ m * B_range)` (`B_v + q₀ * K ≤ B_range`), mapping the lower and upper
   coefficient halves into `[-1, 1]`-normalized real slots.
3. **`EvalMod` (`ckksDoubleAngle`, `doubleAngleErr`, `ckksEvalMod`):** evaluates a BSGS Chebyshev
   approximation `c` (`ckksChebBSGS`) from `L_top` down to `ℓ_out + r`, then applies `r` cast-free
   homomorphic double-angle steps `y ↦ 2 * y ^ 2 - 1` (`ckksDoubleAngle`) down to `ℓ_out`,
   cancelling the `q₀ • I` wrap-around via `cos (u - π / 2 + I_i * 2 * π) = sin u`.
4. **`SlotToCoeff` (`ckksBootstrap`, `ckksBootstrapErr`):** folds `q₀ / (2 * π)` directly into the
   diagonal scale `Δ_s2c = Δ_out * (q₀ / (2 * π)) / P.Δ ℓ_out` at level `ℓ_out` (zero extra
   multiplicative depth), proving `ckksBootstrap_phase_and_error_le` and
   `decrypt_ckksBootstrap_error_le`.

## Scope

All results are deterministic worst-case canonical-embedding and decryption error bounds for the
four-stage pipeline (`ModRaise → CoeffToSlot → EvalMod [BSGS Chebyshev + r-step homomorphic
double-angle] → SlotToCoeff`) with `q₀ / (2 * π)` folded into `SlotToCoeff`'s diagonal scale,
consuming `r + b + s + 1` levels (`L_top = ℓ_out + r + b + s + 1` down to `ℓ_out`) and refreshing
from `q₀` to `P.q ℓ_out`. Sparse-secret bootstrapping (beyond `ModRaise`'s `ℓ_∞` bound), BSGS
hoisting for `CoeffToSlot` and `SlotToCoeff`, RNS execution, choosing minimax Chebyshev
coefficients, computational security, and call-by-value runtime operation counts are out of scope
(under direct call-by-value evaluation, unmemoized `Fin` functions in `ModRaise` may recompute
unless tabulated externally). This module builds on
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ModRaise.lean` (individual `modRaise`,
`coeffToSlotHalf`, and `slotToCoeff` stages) and
`CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean` (`ckksChebBSGS` and scalar
`bootstrap_modReduce_of_chebyshev` without homomorphic double-angle or `SlotToCoeff`).
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.BootstrapKeys`: evaluation keys (`rlk`, `rotC2s`, `ckC2s`, `rotS2c`) for
  bootstrapping from `L_top` down to `ℓ_out`.
* `Cslib.Crypto.RLWE.CKKS.ValidBootstrapKeys`: validity predicate bundling `ValidRelinKeys`,
  `ValidRotKeys`, and `ValidConjKey` for `BootstrapKeys`.
* `Cslib.Crypto.RLWE.CKKS.BootstrapDiags`: encoded plaintext diagonals (`diagC2s`, `diagS2c`) for
  `CoeffToSlot` and `SlotToCoeff`.
* `Cslib.Crypto.RLWE.CKKS.ValidBootstrapDiags`: slotwise approximation predicate for
  `BootstrapDiags` at scales `Δ_c2s` and `Δ_s2c`.
* `Cslib.Crypto.RLWE.CKKS.ckksDoubleAngle`: `r`-step homomorphic double-angle map
  `y ↦ 2 * y ^ 2 - 1` from level `ℓ + r` down to `ℓ` (with interface unfolding identities
  `ckksDoubleAngle_zero` and `ckksDoubleAngle_succ`).
* `Cslib.Crypto.RLWE.CKKS.doubleAngleErr`: exposed worst-case canonical-embedding error recurrence
  for `ckksDoubleAngle`.
* `Cslib.Crypto.RLWE.CKKS.ckksEvalMod`: homomorphic modular reduction composing `ckksChebBSGS` and
  `ckksDoubleAngle` from `ℓ_out + r + b + s + 1` down to `ℓ_out` (with interface unfolding
  identity `ckksEvalMod_def`).
* `Cslib.Crypto.RLWE.CKKS.ckksBootstrapFromRaised`: post-raise stages (`CoeffToSlot → EvalMod →
  SlotToCoeff`) refreshing a raised ciphertext from `P.q L_top` down to `P.q ℓ_out` (with interface
  unfolding identity `ckksBootstrapFromRaised_def`).
* `Cslib.Crypto.RLWE.CKKS.ckksBootstrap`: full four-stage CKKS bootstrapping pipeline from `q₀` to
  `P.q ℓ_out`.
* `Cslib.Crypto.RLWE.CKKS.ckksBootstrapErr`: exposed total worst-case canonical-embedding error
  bound for `ckksBootstrap`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksDoubleAngle_phase_and_error_le`: exact integer phase and slotwise
  error bound (`doubleAngleErr`) for `ckksDoubleAngle` on `cos (θ j) ↦ cos (2 ^ r * θ j)`.
* `Cslib.Crypto.RLWE.CKKS.doubleAngleErr_le_pow_mul`: geometric upper bound `α ^ r * E` for
  `doubleAngleErr` under a uniform per-step growth factor `α ≥ 1`.
* `Cslib.Crypto.RLWE.CKKS.ckksEvalMod_phase_and_error_le`: exact integer phase and slotwise error
  bound for `ckksEvalMod`, mapping `(a_i j + q₀ * q_i j) / B_range` to `sin (2 * π * a_i j / q₀)`.
* `Cslib.Crypto.RLWE.CKKS.ckksDoubleAngle_congr_rlk`,
  `Cslib.Crypto.RLWE.CKKS.ckksEvalMod_congr_rlk`,
  `Cslib.Crypto.RLWE.CKKS.ckksBootstrapFromRaised_congr_rlk`,
  `Cslib.Crypto.RLWE.CKKS.ckksBootstrap_congr_rlk`: key-locality lemmas showing
  `ckksDoubleAngle` depends on `rlk` only at `ℓ + 1 ≤ k ≤ ℓ + r`, and `ckksEvalMod`,
  `ckksBootstrapFromRaised`, and `ckksBootstrap` depend on `rlk` only at active levels
  `ℓ_out + 1 ≤ k ≤ ℓ_out + r + b + s + 1` with `k ≠ ℓ_out + r + s + 1`.
* `Cslib.Crypto.RLWE.CKKS.ckksBootstrap_eq_fromRaised`: unfolding identity relating
  `ckksBootstrap` to `ckksBootstrapFromRaised` after `modRaise`.
* `Cslib.Crypto.RLWE.CKKS.ckksBootstrapFromRaised_phase_and_error_le`: exact integer phase and
  slotwise error bound (`ckksBootstrapErr`) for `ckksBootstrapFromRaised` relative to
  `Δ_out * embedInt hd v_eff`.
* `Cslib.Crypto.RLWE.CKKS.ckksBootstrap_phase_and_error_le`: exact integer phase and slotwise error
  bound (`ckksBootstrapErr`) for `ckksBootstrap` relative to `Δ_out * embedInt hd v_in`.
* `Cslib.Crypto.RLWE.CKKS.decrypt_approx_of_refreshed_error_le`: reusable approximate decryption
  error bound for any refreshed ciphertext within `E_boot` of `Δ_out * embedInt hd v_in`.
* `Cslib.Crypto.RLWE.CKKS.decrypt_ckksBootstrap_error_le`: end-to-end decryption error bound
  `E_msg / Δ_msg + ckksBootstrapErr / (Δ_out * Δ_msg)` under the no-wrap guard at level `ℓ_out`.
* `Cslib.Crypto.RLWE.CKKS.chebSum_deg2_cos_sub_le`: uniform degree-2 Chebyshev approximation error
  bound `t ^ 4 * (5 / 96)` for `y ↦ cos (α * y + β)` on `[-1, 1]` when `|α| + |β| ≤ t ≤ 1`.

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018, pp. 360–384, Springer International
  Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021], EUROCRYPT 2021, pp. 618–647, Springer International Publishing,
  2021.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.Chebyshev Polynomial.Chebyshev

/-! ### Key and Diagonal Bundles -/

/-- Evaluation keys for four-stage CKKS bootstrapping from `L_top` down to `ℓ_out` over
`Negacyclic (ZMod _) (2 ^ m)` (`m = 0` yields `0` rotation keys). -/
@[ext]
structure BootstrapKeys {m : ℕ} (P : LeveledParams m) (L_top ℓ_out : ℕ)
    (ksC2s ksS2c : KeySwitchSpec) where
  /-- Relinearization keys across levels (used by `ckksChebBSGS` and `ckksDoubleAngle`). -/
  rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)
  /-- Power-of-5 rotation keys at `L_top` for `CoeffToSlot`. -/
  rotC2s : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q L_top) ksC2s.ℓ
  /-- Conjugation key at `L_top` for `CoeffToSlot`. -/
  ckC2s : KeySwitchKey (2 ^ m) (P.q L_top) ksC2s.ℓ
  /-- Power-of-5 rotation keys at `ℓ_out` for `SlotToCoeff`. -/
  rotS2c : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q ℓ_out) ksS2c.ℓ

/-- Validity predicate for `BootstrapKeys` under integer secret `s_key` (holds vacuously on empty
rotation-key families when `m = 0`). -/
@[expose] def ValidBootstrapKeys {m L_top ℓ_out : ℕ} {P : LeveledParams m}
    {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P L_top ℓ_out ksC2s ksS2c) : Prop :=
  P.ValidRelinKeys s_key keys.rlk ∧
  ksC2s.ValidRotKeys (castPoly (q := P.q L_top) s_key) keys.rotC2s ∧
  ksC2s.ValidConjKey (pow_ne_zero m two_ne_zero) (castPoly (q := P.q L_top) s_key) keys.ckC2s ∧
  ksS2c.ValidRotKeys (castPoly (q := P.q ℓ_out) s_key) keys.rotS2c

/-- Plaintext diagonal polynomials for `CoeffToSlot` and `SlotToCoeff` over `Negacyclic ℤ (2 ^ m)`
(`m = 0` yields `0` diagonals). -/
@[ext]
structure BootstrapDiags (m : ℕ) where
  /-- Encoded diagonals of `(slotToCoeffMat m hi)ᴴ` for `CoeffToSlot`. -/
  diagC2s : Bool → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)
  /-- Encoded diagonals of `slotToCoeffMat m hi` for `SlotToCoeff`. -/
  diagS2c : Bool → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)

/-- Approximation predicate stating that `diags.diagC2s` approximates `Δ_c2s • U_hiᴴ` within
`ε_c2s` and `diags.diagS2c` approximates `Δ_s2c • U_hi` within `ε_s2c` (vacuous when `m = 0`). -/
@[expose] def ValidBootstrapDiags {m : ℕ} (Δ_c2s Δ_s2c ε_c2s ε_s2c : ℝ)
    (diags : BootstrapDiags m) : Prop :=
  (∀ (hi : Bool) (j k : Fin (2 ^ m / 2)),
    ‖embedInt (pow_ne_zero m two_ne_zero) (diags.diagC2s hi k) j -
      (Δ_c2s : ℂ) * (slotToCoeffMat m hi).conjTranspose j (j + k)‖ ≤ ε_c2s) ∧
  (∀ (hi : Bool) (j k : Fin (2 ^ m / 2)),
    ‖embedInt (pow_ne_zero m two_ne_zero) (diags.diagS2c hi k) j -
      (Δ_s2c : ℂ) * slotToCoeffMat m hi j (j + k)‖ ≤ ε_s2c)

/-! ### Homomorphic Double-Angle and `EvalMod` -/

private noncomputable def doubleAngleStepCt {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  let sq := mulRescale P rlk ℓ ct ct
  sq + sq - ⟨0, (round (P.Δ ℓ) : ZMod (P.q ℓ)) • (1 : Negacyclic (ZMod (P.q ℓ)) (2 ^ m))⟩

/-- Cast-free `r`-step homomorphic double-angle map `y ↦ 2 * y ^ 2 - 1`, consuming `r` levels from
`ℓ + r` down to `ℓ` (defined over `Negacyclic (ZMod _) (2 ^ m)`; `m = 0` is a degenerate
`0`-slot ring). -/
noncomputable def ckksDoubleAngle {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :
    (r ℓ : ℕ) → Ciphertext (2 ^ m) (P.q (ℓ + r)) → Ciphertext (2 ^ m) (P.q ℓ)
  | 0, _, ct => ct
  | r + 1, ℓ, ct => ckksDoubleAngle P rlk r ℓ (doubleAngleStepCt P rlk (ℓ + r) ct)

/-- Base unfolding identity for `ckksDoubleAngle` at `r = 0`. -/
theorem ckksDoubleAngle_zero {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 0))) :
    ckksDoubleAngle P rlk 0 ℓ ct = ct := by rw [ckksDoubleAngle]

/-- Step unfolding identity for `ckksDoubleAngle` at `r + 1`. -/
theorem ckksDoubleAngle_succ {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (r ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + (r + 1)))) :
    ckksDoubleAngle P rlk (r + 1) ℓ ct =
      let sq := mulRescale P rlk (ℓ + r) ct ct
      ckksDoubleAngle P rlk r ℓ
        (sq + sq - ⟨0, (round (P.Δ (ℓ + r)) : ZMod (P.q (ℓ + r))) • 1⟩) := by
  rw [ckksDoubleAngle, doubleAngleStepCt]

/-- `ckksDoubleAngle` depends on `rlk` only at active levels `ℓ + 1 ≤ k ≤ ℓ + r`. -/
theorem ckksDoubleAngle_congr_rlk {m : ℕ} (P : LeveledParams m)
    {rlk₁ rlk₂ : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)} :
    ∀ (r ℓ : ℕ) (_ : ∀ k, ℓ + 1 ≤ k → k ≤ ℓ + r → rlk₁ k = rlk₂ k)
      (ct : Ciphertext (2 ^ m) (P.q (ℓ + r))),
      ckksDoubleAngle P rlk₁ r ℓ ct = ckksDoubleAngle P rlk₂ r ℓ ct
  | 0, _, _, _ => rfl
  | r + 1, ℓ, h, ct => by
      have hd : doubleAngleStepCt P rlk₁ (ℓ + r) ct = doubleAngleStepCt P rlk₂ (ℓ + r) ct := by
        simp only [doubleAngleStepCt, mulRescale, h (ℓ + r + 1) (by omega) le_rfl]
      simpa only [ckksDoubleAngle, hd] using
        ckksDoubleAngle_congr_rlk P r ℓ (fun k hlo hhi => h k hlo (by omega)) _

/-- Worst-case canonical-embedding error recurrence for `ckksDoubleAngle` from level `ℓ + r` down
to `ℓ` (meaningful for `1 ≤ m`). -/
@[expose] noncomputable def doubleAngleErr {m : ℕ} (P : LeveledParams m) :
    (r ℓ : ℕ) → ℝ → ℝ
  | 0, _, E => E
  | r + 1, ℓ, E => doubleAngleErr P r ℓ (2 * mulRescaleErr P (ℓ + r) 1 1 E E + 1 / 2)

/-- Nonnegativity of `doubleAngleErr` whenever the initial error bound is nonnegative. -/
theorem doubleAngleErr_nonneg {m : ℕ} (P : LeveledParams m) :
    ∀ (r ℓ : ℕ) {E : ℝ}, 0 ≤ E → 0 ≤ doubleAngleErr P r ℓ E
  | 0, _, _, hE => hE
  | r + 1, ℓ, E, hE =>
      doubleAngleErr_nonneg P r ℓ (by
        have hq := P.q_pos (ℓ + r)
        have hq' := P.q_pos (ℓ + r + 1)
        have hΔ := P.Δ_pos (ℓ + r + 1)
        unfold mulRescaleErr rescaleNoise
        positivity)

/-- Strict positivity of `doubleAngleErr` whenever the initial error bound is strictly positive. -/
theorem doubleAngleErr_pos {m : ℕ} (P : LeveledParams m) :
    ∀ (r ℓ : ℕ) {E : ℝ}, 0 < E → 0 < doubleAngleErr P r ℓ E
  | 0, _, _, hE => hE
  | r + 1, ℓ, E, hE =>
      doubleAngleErr_pos P r ℓ (by
        have hq := P.q_pos (ℓ + r)
        have hq' := P.q_pos (ℓ + r + 1)
        have hΔ := P.Δ_pos (ℓ + r + 1)
        unfold mulRescaleErr rescaleNoise
        positivity)

/-- Exact integer phase and slotwise error bound for `ckksDoubleAngle`: maps `P.Δ (ℓ + r) * cos θ`
(within `E`) to `P.Δ ℓ * cos (2 ^ r * θ)` (within `doubleAngleErr P r ℓ E`). -/
theorem ckksDoubleAngle_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (hrlk : P.ValidRelinKeys s_key rlk) :
    ∀ (r ℓ : ℕ) (ct : Ciphertext (2 ^ m) (P.q (ℓ + r))) (v : Negacyclic ℤ (2 ^ m))
      (θ : Fin (2 ^ m / 2) → ℝ) {E : ℝ},
      ct.phase (castPoly (q := P.q (ℓ + r)) s_key) = castPoly (q := P.q (ℓ + r)) v →
      (∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j -
        (P.Δ (ℓ + r) : ℂ) * (Real.cos (θ j) : ℂ)‖ ≤ E) →
      ∃ v' : Negacyclic ℤ (2 ^ m),
        (ckksDoubleAngle P rlk r ℓ ct).phase (castPoly (q := P.q ℓ) s_key) =
          castPoly (q := P.q ℓ) v' ∧
        ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
          (P.Δ ℓ : ℂ) * (Real.cos (2 ^ r * θ j) : ℂ)‖ ≤ doubleAngleErr P r ℓ E
  | 0, ℓ, _, v, θ, _, hph, hE => ⟨v, hph, fun j => by simpa [doubleAngleErr] using hE j⟩
  | r + 1, ℓ, ct, v, θ, E, hph, hE => by
      let hd := pow_ne_zero m two_ne_zero
      let k := ℓ + r
      have hcos (j : Fin (2 ^ m / 2)) : ‖(Real.cos (θ j) : ℂ)‖ ≤ 1 := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (θ j)
      obtain ⟨v_sq, hph_sq, hE_sq⟩ := mulRescale_phase_and_error_le_of_validRelinKeys (ℓ := k) P
        hrlk ct ct v v (fun j => (Real.cos (θ j) : ℂ)) (fun j => (Real.cos (θ j) : ℂ)) hcos hcos
        hph hph hE hE
      let v_one : Negacyclic ℤ (2 ^ m) := (round (P.Δ k) : ℤ) • 1
      have hph_one : (⟨0, (round (P.Δ k) : ZMod (P.q k)) •
            (1 : Negacyclic (ZMod (P.q k)) (2 ^ m))⟩ : Ciphertext (2 ^ m) (P.q k)).phase
          (castPoly (q := P.q k) s_key) = castPoly (q := P.q k) v_one := by
        ext i
        simp [Ciphertext.phase, v_one, Negacyclic.coeffs_one]
      have hph' : (doubleAngleStepCt P rlk k ct).phase (castPoly (q := P.q k) s_key) =
          castPoly (q := P.q k) (v_sq + v_sq - v_one) := by
        simp only [doubleAngleStepCt, Ciphertext.phase_sub, Ciphertext.phase_add,
          hph_sq, hph_one, map_sub, map_add]
      have hE' (j : Fin (2 ^ m / 2)) :
          ‖embedInt hd (v_sq + v_sq - v_one) j -
            (P.Δ k : ℂ) * (Real.cos (2 * θ j) : ℂ)‖ ≤ 2 * mulRescaleErr P k 1 1 E E + 1 / 2 := by
        have h1 : ‖embedInt hd v_one j - (P.Δ k : ℂ)‖ ≤ 1 / 2 := by
          have : embedInt hd v_one j = ((round (P.Δ k) : ℤ) : ℂ) := by
            simp [v_one]
          rw [this, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, abs_sub_comm]
          exact abs_sub_round (P.Δ k)
        have hsplit : embedInt hd (v_sq + v_sq - v_one) j -
              (P.Δ k : ℂ) * (Real.cos (2 * θ j) : ℂ) =
            (2 : ℂ) * (embedInt hd v_sq j - (P.Δ k : ℂ) * ((Real.cos (θ j) : ℂ) * Real.cos (θ j))) -
              (embedInt hd v_one j - (P.Δ k : ℂ)) := by
          simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, Real.cos_two_mul,
            Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
            Complex.ofReal_one]
          ring
        rw [hsplit]
        have hmul : ‖(2 : ℂ) * (embedInt hd v_sq j -
            (P.Δ k : ℂ) * ((Real.cos (θ j) : ℂ) * Real.cos (θ j)))‖ ≤
            2 * mulRescaleErr P k 1 1 E E := by
          rw [norm_mul, Complex.norm_ofNat]
          linarith [hE_sq j]
        linarith [norm_sub_le ((2 : ℂ) * (embedInt hd v_sq j -
          (P.Δ k : ℂ) * ((Real.cos (θ j) : ℂ) * Real.cos (θ j))))
          (embedInt hd v_one j - (P.Δ k : ℂ))]
      obtain ⟨v', hv_ph, hv_E⟩ := ckksDoubleAngle_phase_and_error_le P s_key rlk hrlk r ℓ
        (doubleAngleStepCt P rlk k ct) (v_sq + v_sq - v_one) (fun j => 2 * θ j) hph' hE'
      exact ⟨v', hv_ph, fun j => by
        simpa only [doubleAngleErr, show 2 ^ (r + 1) * θ j = 2 ^ r * (2 * θ j) by
          rw [pow_succ]; ring] using hv_E j⟩

/-- Geometric growth bound for `doubleAngleErr`: if `2 * mulRescaleErr P (ℓ + k) 1 1 x x + 1 / 2`
lies in `[x, α * x]` for every `k < r` and `x ∈ [E, E_max]` with `0 ≤ E`, `1 ≤ α`, and
`α ^ r * E ≤ E_max`, then `doubleAngleErr P r ℓ E ≤ α ^ r * E`. -/
theorem doubleAngleErr_le_pow_mul {m : ℕ} (P : LeveledParams m) {α E_max : ℝ} (hα : 1 ≤ α) :
    ∀ (r ℓ : ℕ) {E : ℝ}, 0 ≤ E → α ^ r * E ≤ E_max →
      (∀ k < r, ∀ x : ℝ, E ≤ x → x ≤ E_max →
        x ≤ 2 * mulRescaleErr P (ℓ + k) 1 1 x x + 1 / 2 ∧
          2 * mulRescaleErr P (ℓ + k) 1 1 x x + 1 / 2 ≤ α * x) →
      doubleAngleErr P r ℓ E ≤ α ^ r * E
  | 0, _, _, _, _, _ => by simp [doubleAngleErr]
  | r + 1, ℓ, E, hE, hmax, hstep => by
      have hα_pos : 0 ≤ α := by linarith
      have hE_le_max : E ≤ E_max := by
        have := mul_le_mul_of_nonneg_right (one_le_pow₀ hα (n := r + 1)) hE
        linarith
      obtain ⟨hlo, hhi⟩ := hstep r (Nat.lt_succ_self r) E le_rfl hE_le_max
      set E' := 2 * mulRescaleErr P (ℓ + r) 1 1 E E + 1 / 2
      have hmul : α ^ r * E' ≤ α ^ (r + 1) * E := by
        rw [show α ^ (r + 1) * E = α ^ r * (α * E) by rw [pow_succ]; ring]
        exact mul_le_mul_of_nonneg_left hhi (pow_nonneg hα_pos r)
      exact (doubleAngleErr_le_pow_mul P hα r ℓ (hE.trans hlo) (hmul.trans hmax)
        fun k hk x hx1 hx2 => hstep k (Nat.lt_succ_of_lt hk) x (hlo.trans hx1) hx2).trans hmul

/-- Homomorphic `EvalMod`: composes BSGS Chebyshev evaluation `ckksChebBSGS` (from
`ℓ_out + r + b + s + 1` down to `ℓ_out + r`) with `r` steps of `ckksDoubleAngle` down to `ℓ_out`
(`m = 0` yields a degenerate `0`-slot ring). -/
noncomputable def ckksEvalMod {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (b s r ℓ_out : ℕ)
    (c : Fin (2 ^ (b + s)) → ℝ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ_out + r + b + s + 1))) :
    Ciphertext (2 ^ m) (P.q ℓ_out) :=
  ckksDoubleAngle P rlk r ℓ_out (ckksChebBSGS P rlk b s (ℓ_out + r) c ct)

/-- Unfolding identity for `ckksEvalMod`. -/
theorem ckksEvalMod_def {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (b s r ℓ_out : ℕ)
    (c : Fin (2 ^ (b + s)) → ℝ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ_out + r + b + s + 1))) :
    ckksEvalMod P rlk b s r ℓ_out c ct =
      ckksDoubleAngle P rlk r ℓ_out (ckksChebBSGS P rlk b s (ℓ_out + r) c ct) := by
  rw [ckksEvalMod]

/-- `ckksEvalMod` depends on `rlk` only at active levels `ℓ_out + 1 ≤ k ≤ ℓ_out + r + b + s + 1`
with `k ≠ ℓ_out + r + s + 1`. -/
theorem ckksEvalMod_congr_rlk {m : ℕ} (P : LeveledParams m)
    {rlk₁ rlk₂ : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)} (b s r ℓ_out : ℕ)
    (h : ∀ k, ℓ_out + 1 ≤ k → k ≤ ℓ_out + r + b + s + 1 → k ≠ ℓ_out + r + s + 1 →
      rlk₁ k = rlk₂ k)
    (c : Fin (2 ^ (b + s)) → ℝ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ_out + r + b + s + 1))) :
    ckksEvalMod P rlk₁ b s r ℓ_out c ct = ckksEvalMod P rlk₂ b s r ℓ_out c ct := by
  simp only [ckksEvalMod,
    ckksChebBSGS_congr_rlk P b s (ℓ_out + r) c ct (fun k hlo hhi hne => h k (by omega) hhi hne),
    ckksDoubleAngle_congr_rlk P r ℓ_out (fun k hlo hhi => h k hlo (by omega) (by omega))]

/-- Exact integer phase and slotwise error bound for `ckksEvalMod`: given an encoding of
`(a_i j + q₀ * q_i j) / B_range ∈ [-1, 1]` and a Chebyshev polynomial `c` approximating
`y ↦ cos ((2 * π * (B_range * y) / q₀ - π / 2) / 2 ^ r)` within `ε_approx` on `[-1, 1]`,
`ckksEvalMod` cancels `q₀ * q_i j` and approximates `P.Δ ℓ_out * sin (2 * π * a_i j / q₀)`. -/
theorem ckksEvalMod_phase_and_error_le {m b s r ℓ_out q₀ : ℕ} (hq₀ : 0 < q₀)
    (P : LeveledParams m) (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (hrlk : P.ValidRelinKeys s_key rlk) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range E_in ε_approx : ℝ} (hBr : 0 < B_range)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ_out + r + b + s + 1))) (v_in : Negacyclic ℤ (2 ^ m))
    (a_i q_i : Fin (2 ^ m / 2) → ℤ)
    (hph : ct.phase (castPoly (q := P.q (ℓ_out + r + b + s + 1)) s_key) =
      castPoly (q := P.q (ℓ_out + r + b + s + 1)) v_in)
    (hnorm : ∀ j, |((a_i j : ℝ) + (q₀ : ℝ) * (q_i j : ℝ)) / B_range| ≤ 1)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ_out + r + b + s + 1) : ℂ) *
        ((((a_i j : ℝ) + (q₀ : ℝ) * (q_i j : ℝ)) / B_range : ℝ) : ℂ)‖ ≤ E_in)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksEvalMod P rlk b s r ℓ_out c ct).phase (castPoly (q := P.q ℓ_out) s_key) =
        castPoly (q := P.q ℓ_out) v_out ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
          (P.Δ ℓ_out : ℂ) * (Real.sin (2 * Real.pi * (a_i j : ℝ) / (q₀ : ℝ)) : ℂ)‖ ≤
        doubleAngleErr P r ℓ_out
          (ckksChebBSGSErr P b s (ℓ_out + r) E_in c + P.Δ (ℓ_out + r) * ε_approx) := by
  let hd := pow_ne_zero m two_ne_zero
  let x : Fin (2 ^ m / 2) → ℝ := fun j => ((a_i j : ℝ) + (q₀ : ℝ) * (q_i j : ℝ)) / B_range
  let θ : Fin (2 ^ m / 2) → ℝ :=
    fun j => (2 * Real.pi * (B_range * x j) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r
  obtain ⟨v_c, hph_c, hE_c⟩ := ckksChebBSGS_phase_and_error_le P s_key rlk hrlk c ct v_in x
    hph hnorm hE
  have hE_cos (j : Fin (2 ^ m / 2)) :
      ‖embedInt hd v_c j - (P.Δ (ℓ_out + r) : ℂ) * (Real.cos (θ j) : ℂ)‖ ≤
        ckksChebBSGSErr P b s (ℓ_out + r) E_in c + P.Δ (ℓ_out + r) * ε_approx := by
    have hsplit : embedInt hd v_c j - (P.Δ (ℓ_out + r) : ℂ) * (Real.cos (θ j) : ℂ) =
        (embedInt hd v_c j - (P.Δ (ℓ_out + r) : ℂ) * ((chebSum c (x j) : ℝ) : ℂ)) +
          (P.Δ (ℓ_out + r) : ℂ) * ((chebSum c (x j) - Real.cos (θ j) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit]
    have h2 : ‖(P.Δ (ℓ_out + r) : ℂ) * ((chebSum c (x j) - Real.cos (θ j) : ℝ) : ℂ)‖ ≤
        P.Δ (ℓ_out + r) * ε_approx := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (P.Δ_pos (ℓ_out + r))]
      exact mul_le_mul_of_nonneg_left (happrox (x j) (hnorm j)) (P.Δ_pos (ℓ_out + r)).le
    linarith [norm_add_le
      (embedInt hd v_c j - (P.Δ (ℓ_out + r) : ℂ) * ((chebSum c (x j) : ℝ) : ℂ))
      ((P.Δ (ℓ_out + r) : ℂ) * ((chebSum c (x j) - Real.cos (θ j) : ℝ) : ℂ)), hE_c j]
  obtain ⟨v_out, hph_out, hE_out⟩ := ckksDoubleAngle_phase_and_error_le P s_key rlk hrlk r ℓ_out
    (ckksChebBSGS P rlk b s (ℓ_out + r) c ct) v_c θ hph_c hE_cos
  have htrig (j : Fin (2 ^ m / 2)) :
      Real.cos (2 ^ r * θ j) = Real.sin (2 * Real.pi * (a_i j : ℝ) / (q₀ : ℝ)) := by
    have hqR : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀.ne'
    have hang : 2 ^ r * θ j =
        (2 * Real.pi * (a_i j : ℝ) / (q₀ : ℝ) - Real.pi / 2) + (q_i j : ℝ) * (2 * Real.pi) := by
      simp only [θ, x]
      field_simp [hBr.ne', hqR]
      ring
    rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_sub_pi_div_two]
  exact ⟨v_out, hph_out, fun j => by simpa only [htrig j] using hE_out j⟩

/-! ### Full Four-Stage `ckksBootstrap` -/

/-- Runs the `CoeffToSlot → EvalMod → SlotToCoeff` stages on an already-raised ciphertext
`ct_raised` at level `L_top = ℓ_out + r + b + s + 1`, refreshing it down to level `ℓ_out`
(`m = 0` is a degenerate `0`-slot ring). -/
noncomputable def ckksBootstrapFromRaised {m b s r ℓ_out : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec} (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_raised : Ciphertext (2 ^ m) (P.q (ℓ_out + r + b + s + 1))) :
    Ciphertext (2 ^ m) (P.q ℓ_out) :=
  let ctLo := coeffToSlotHalf ksC2s.b keys.rotC2s keys.ckC2s (diags.diagC2s false) ct_raised
  let ctHi := coeffToSlotHalf ksC2s.b keys.rotC2s keys.ckC2s (diags.diagC2s true) ct_raised
  let ctLo_ev := ckksEvalMod P keys.rlk b s r ℓ_out c ctLo
  let ctHi_ev := ckksEvalMod P keys.rlk b s r ℓ_out c ctHi
  slotToCoeff ksS2c.b keys.rotS2c (diags.diagS2c false) (diags.diagS2c true) ctLo_ev ctHi_ev

/-- Unfolding identity for `ckksBootstrapFromRaised`. -/
theorem ckksBootstrapFromRaised_def {m b s r ℓ_out : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec} (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_raised : Ciphertext (2 ^ m) (P.q (ℓ_out + r + b + s + 1))) :
    ckksBootstrapFromRaised P keys diags c ct_raised =
      let ctLo := coeffToSlotHalf ksC2s.b keys.rotC2s keys.ckC2s (diags.diagC2s false) ct_raised
      let ctHi := coeffToSlotHalf ksC2s.b keys.rotC2s keys.ckC2s (diags.diagC2s true) ct_raised
      let ctLo_ev := ckksEvalMod P keys.rlk b s r ℓ_out c ctLo
      let ctHi_ev := ckksEvalMod P keys.rlk b s r ℓ_out c ctHi
      slotToCoeff ksS2c.b keys.rotS2c (diags.diagS2c false) (diags.diagS2c true) ctLo_ev ctHi_ev :=
  by rw [ckksBootstrapFromRaised]

/-- Full four-stage CKKS bootstrapping (`ModRaise → CoeffToSlot → EvalMod → SlotToCoeff`),
refreshing `ct_in` from modulus `q₀` to `P.q ℓ_out` across `L_top = ℓ_out + r + b + s + 1` down to
`ℓ_out`. Binds `ct_raised := modRaise q₀ (P.q L_top) ct_in` once (`m = 0` is a degenerate `0`-slot
ring). -/
noncomputable def ckksBootstrap {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec} (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) : Ciphertext (2 ^ m) (P.q ℓ_out) :=
  ckksBootstrapFromRaised P keys diags c (modRaise q₀ (P.q (ℓ_out + r + b + s + 1)) ct_in)

/-- `ckksBootstrapFromRaised` depends on `rlk` only at active levels
`ℓ_out + 1 ≤ k ≤ ℓ_out + r + b + s + 1` with `k ≠ ℓ_out + r + s + 1` (and identical
`CoeffToSlot` / `SlotToCoeff` keys). -/
theorem ckksBootstrapFromRaised_congr_rlk {m b s r ℓ_out : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    {k₁ k₂ : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c}
    (hrlk : ∀ k, ℓ_out + 1 ≤ k → k ≤ ℓ_out + r + b + s + 1 → k ≠ ℓ_out + r + s + 1 →
      k₁.rlk k = k₂.rlk k)
    (hrotC : k₁.rotC2s = k₂.rotC2s) (hckC : k₁.ckC2s = k₂.ckC2s)
    (hrotS : k₁.rotS2c = k₂.rotS2c)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_raised : Ciphertext (2 ^ m) (P.q (ℓ_out + r + b + s + 1))) :
    ckksBootstrapFromRaised P k₁ diags c ct_raised =
      ckksBootstrapFromRaised P k₂ diags c ct_raised := by
  simp only [ckksBootstrapFromRaised, hrotC, hckC, hrotS,
    ckksEvalMod_congr_rlk P b s r ℓ_out hrlk]

/-- `ckksBootstrap` depends on `rlk` only at active levels
`ℓ_out + 1 ≤ k ≤ ℓ_out + r + b + s + 1` with `k ≠ ℓ_out + r + s + 1` (and identical
`CoeffToSlot` / `SlotToCoeff` keys). -/
theorem ckksBootstrap_congr_rlk {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    {k₁ k₂ : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c}
    (hrlk : ∀ k, ℓ_out + 1 ≤ k → k ≤ ℓ_out + r + b + s + 1 → k ≠ ℓ_out + r + s + 1 →
      k₁.rlk k = k₂.rlk k)
    (hrotC : k₁.rotC2s = k₂.rotC2s) (hckC : k₁.ckC2s = k₂.ckC2s)
    (hrotS : k₁.rotS2c = k₂.rotS2c)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) :
    ckksBootstrap P k₁ diags c ct_in = ckksBootstrap P k₂ diags c ct_in :=
  ckksBootstrapFromRaised_congr_rlk P hrlk hrotC hckC hrotS diags c _

/-- Unfolding identity relating `ckksBootstrap` to `ckksBootstrapFromRaised` after `modRaise`. -/
theorem ckksBootstrap_eq_fromRaised {m b s r ℓ_out q₀ : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec} (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) :
    ckksBootstrap P keys diags c ct_in =
      ckksBootstrapFromRaised P keys diags c (modRaise q₀ (P.q (ℓ_out + r + b + s + 1)) ct_in) :=
  by rw [ckksBootstrap]

/-- Total worst-case canonical-embedding error bound for `ckksBootstrap` relative to
`Δ_out * embedInt hd v_in` at level `ℓ_out` (meaningful for `1 ≤ m`). -/
@[expose] noncomputable def ckksBootstrapErr {m : ℕ} (P : LeveledParams m)
    (b s r ℓ_out q₀ B_v : ℕ) (ksC2s ksS2c : KeySwitchSpec) (c : Fin (2 ^ (b + s)) → ℝ)
    (B_range Δ_out ε_c2s ε_s2c ε_approx : ℝ) : ℝ :=
  let L_top := ℓ_out + r + b + s + 1
  let dR : ℝ := (2 ^ m : ℕ)
  let h : ℝ := (2 ^ m / 2 : ℕ)
  let B_ksC := dR * (ksC2s.ℓ : ℝ) * dR * ((2 ^ ksC2s.b - 1 : ℕ) : ℝ) * (ksC2s.noiseBound : ℝ)
  let B_ksS := dR * (ksS2c.ℓ : ℝ) * dR * ((2 ^ ksS2c.b - 1 : ℕ) : ℝ) * (ksS2c.noiseBound : ℝ)
  let Δ_c2s := P.Δ L_top / (dR * B_range)
  let E_c2s := 2 * (h * ε_c2s * (dR * B_range) + (|Δ_c2s| * h + h * ε_c2s) * B_ksC) + B_ksC
  let E_ev := doubleAngleErr P r ℓ_out
    (ckksChebBSGSErr P b s (ℓ_out + r) E_c2s c + P.Δ (ℓ_out + r) * ε_approx)
  let Δ_s2c := Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out
  let B_da := P.Δ ℓ_out + E_ev
  let E_s2c := h * ε_s2c * (2 * B_da) + (|Δ_s2c| * h + h * ε_s2c) * (2 * B_ksS)
  let E_prop := 2 * h * (Δ_s2c * E_ev)
  let E_sin := dR * Δ_out * ((2 * Real.pi ^ 2 / (3 * (q₀ : ℝ) ^ 2)) * (B_v : ℝ) ^ 3)
  E_s2c + E_prop + E_sin

private theorem norm_slotToCoeffMat_mulVec_sub_le (m : ℕ) (hi : Bool)
    (u v : Fin (2 ^ m / 2) → ℂ) {E : ℝ} (hE : ∀ k, ‖u k - v k‖ ≤ E) (j : Fin (2 ^ m / 2)) :
    ‖(slotToCoeffMat m hi).mulVec u j - (slotToCoeffMat m hi).mulVec v j‖ ≤
      ((2 ^ m / 2 : ℕ) : ℝ) * E := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => E) fun k _ => ?_).trans_eq
    (by simp [nsmul_eq_mul]))
  rw [norm_mul, slotToCoeffMat, Matrix.of_apply, norm_pow, norm_root, one_pow, one_mul]
  exact hE k

private def halfIdx (m : ℕ) (hi : Bool) (j : Fin (2 ^ m / 2)) : Fin (2 ^ m) :=
  ⟨(if hi then 2 ^ m / 2 else 0) + j.val, by have := j.isLt; cases hi <;> dsimp <;> omega⟩

private noncomputable def sinSlot (m q₀ : ℕ) (v_in : Negacyclic ℤ (2 ^ m)) (hi : Bool)
    (j : Fin (2 ^ m / 2)) : ℂ :=
  (Real.sin (2 * Real.pi * (v_in.coeffs (halfIdx m hi j) : ℝ) / (q₀ : ℝ)) : ℂ)

private theorem half_c2s_evalMod_phase_and_error_le {m b s r ℓ_out q₀ : ℕ} (hi : Bool)
    (hq₀ : 0 < q₀) (P : LeveledParams m) {ksC2s : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (hrlk : P.ValidRelinKeys s_key rlk)
    (rot : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ_out + r + b + s + 1)) ksC2s.ℓ)
    (ck : KeySwitchKey (2 ^ m) (P.q (ℓ_out + r + b + s + 1)) ksC2s.ℓ)
    (hrot : ksC2s.ValidRotKeys (castPoly (q := P.q (ℓ_out + r + b + s + 1)) s_key) rot)
    (hck : ksC2s.ValidConjKey (pow_ne_zero m two_ne_zero)
      (castPoly (q := P.q (ℓ_out + r + b + s + 1)) s_key) ck)
    (diag : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range ε_c2s ε_approx : ℝ} (hBr : 0 < B_range)
    (hdiag : ∀ j k, ‖embedInt (pow_ne_zero m two_ne_zero) (diag k) j -
      ((P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range) : ℝ) : ℂ) *
        (slotToCoeffMat m hi).conjTranspose j (j + k)‖ ≤ ε_c2s)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (ct_mr : Ciphertext (2 ^ m) (P.q (ℓ_out + r + b + s + 1))) (v_in I : Negacyclic ℤ (2 ^ m))
    (hph_mr : ct_mr.phase (castPoly s_key) = castPoly (v_in + (q₀ : ℤ) • I))
    (hv_mr : ∀ i : Fin (2 ^ m), |((v_in + (q₀ : ℤ) • I).coeffs i : ℝ)| ≤ B_range) :
    let L := ℓ_out + r + b + s + 1
    let dR : ℝ := (2 ^ m : ℕ)
    let h : ℝ := (2 ^ m / 2 : ℕ)
    let B_ks := dR * (ksC2s.ℓ : ℝ) * dR * ((2 ^ ksC2s.b - 1 : ℕ) : ℝ) * (ksC2s.noiseBound : ℝ)
    let E_c2s := 2 * (h * ε_c2s * (dR * B_range) +
      (|P.Δ L / (dR * B_range)| * h + h * ε_c2s) * B_ks) + B_ks
    ∃ v_ev : Negacyclic ℤ (2 ^ m),
      (ckksEvalMod P rlk b s r ℓ_out c
        (coeffToSlotHalf ksC2s.b rot ck diag ct_mr)).phase
          (castPoly (q := P.q ℓ_out) s_key) = castPoly (q := P.q ℓ_out) v_ev ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_ev j -
          (P.Δ ℓ_out : ℂ) * sinSlot m q₀ v_in hi j‖ ≤
        doubleAngleErr P r ℓ_out
          (ckksChebBSGSErr P b s (ℓ_out + r) E_c2s c + P.Δ (ℓ_out + r) * ε_approx) := by
  let L := ℓ_out + r + b + s + 1
  have : NeZero (P.q L) := ⟨(P.q_pos L).ne'⟩
  obtain ⟨v_c, hph_c, hE_c⟩ := coeffToSlot_phase_and_error_le hi ksC2s (castPoly s_key) rot ck
    hrot hck diag _ (B_err := 0) hdiag ct_mr (v_in + (q₀ : ℤ) • I) 0
    (by simpa only [add_zero] using hph_mr) (norm_embedInt_le (pow_ne_zero m two_ne_zero) _ hv_mr)
    (fun _ => by simp)
  refine ckksEvalMod_phase_and_error_le hq₀ P s_key rlk hrlk c hBr _ v_c
    (fun j => v_in.coeffs (halfIdx m hi j)) (fun j => I.coeffs (halfIdx m hi j)) hph_c
    (fun j => by
      rw [abs_div, abs_of_pos hBr, div_le_one hBr]
      simpa only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hv_mr (halfIdx m hi j))
    (fun j => by
      have heq : ((P.Δ L / (((2 ^ m : ℕ) : ℝ) * B_range) : ℝ) : ℂ) * ((2 ^ m : ℕ) : ℂ) *
            halfCoeffs hi (mapPoly (Int.castRingHom ℝ) (v_in + (q₀ : ℤ) • I)) j = (P.Δ L : ℂ) *
          ((((v_in.coeffs (halfIdx m hi j) : ℝ) + (q₀ : ℝ) * (I.coeffs (halfIdx m hi j) : ℝ)) /
            B_range : ℝ) : ℂ) := by
        simp only [halfCoeffs, halfIdx, coeffs_mapPoly, eq_intCast, Negacyclic.coeffs_add,
          Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Int.cast_add,
          Int.cast_mul, Int.cast_natCast, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_intCast]
        field_simp [Nat.cast_ne_zero.mpr (pow_ne_zero m two_ne_zero), hBr.ne']
      simpa only [L, heq, zero_add] using hE_c j) happrox

private theorem norm_embedInt_le_of_approx_sin {m q₀ : ℕ} (hi : Bool)
    (v_in v : Negacyclic ℤ (2 ^ m)) {Δ E : ℝ} (hΔ : 0 < Δ)
    (hv : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ : ℂ) * sinSlot m q₀ v_in hi j‖ ≤ E)
    (j : Fin (2 ^ m / 2)) : ‖embedInt (pow_ne_zero m two_ne_zero) v j‖ ≤ Δ + E := by
  have hs : ‖(Δ : ℂ) * sinSlot m q₀ v_in hi j‖ ≤ Δ := by
    simpa only [norm_mul, sinSlot, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ, mul_one]
      using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hΔ.le
  linarith [norm_sub_norm_le (embedInt (pow_ne_zero m two_ne_zero) v j)
    ((Δ : ℂ) * sinSlot m q₀ v_in hi j), hv j]

private theorem slotToCoeff_scaledSin_sub_eq {m q₀ : ℕ} (v_in : Negacyclic ℤ (2 ^ m))
    {Δ_out Δ_ℓ : ℝ} (hΔ_ℓ : Δ_ℓ ≠ 0) (j : Fin (2 ^ m / 2)) :
    ((Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / Δ_ℓ : ℝ) : ℂ) *
        ((slotToCoeffMat m false).mulVec (fun k => (Δ_ℓ : ℂ) * sinSlot m q₀ v_in false k) +
          (slotToCoeffMat m true).mulVec (fun k => (Δ_ℓ : ℂ) * sinSlot m q₀ v_in true k)) j -
      (Δ_out : ℂ) * embedInt (pow_ne_zero m two_ne_zero) v_in j =
      (Δ_out : ℂ) * canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) (Negacyclic.ofCoeffs fun i
        => ((scaledSin (q₀ : ℝ) (v_in.coeffs i : ℝ) - (v_in.coeffs i : ℝ) : ℝ) : ℂ)) j := by
  have hreal := congrArg ((Δ_out : ℂ) * ·) (congrFun (canonicalEmbedReal_eq_slotToCoeff
    (Negacyclic.ofCoeffs fun i => scaledSin (q₀ : ℝ) (v_in.coeffs i : ℝ))) j)
  have hsc : ((Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / Δ_ℓ : ℝ) : ℂ) * (Δ_ℓ : ℂ) =
      (Δ_out : ℂ) * (((q₀ : ℝ) / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hΔ_ℓ, Complex.ofReal_mul]
  simp only [embedInt_eq_canonicalEmbedReal, canonicalEmbedReal_apply, canonicalEmbed_apply,
    Pi.add_apply, Matrix.mulVec, dotProduct, coeffs_mapPoly, Complex.ofRealHom_eq_coe, eq_intCast,
    Complex.ofReal_sub, halfCoeffs, scaledSin_apply, mul_add, Finset.mul_sum, sub_mul, mul_sub,
    Finset.sum_sub_distrib] at hreal ⊢
  rw [hreal]
  congr 2 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;>
    simp only [sinSlot, halfIdx, Complex.ofReal_mul, ← mul_assoc,
      mul_left_comm _ (slotToCoeffMat m _ j k), hsc]

private theorem norm_scaledSin_err_le {m q₀ B_v : ℕ} (hq₀ : 0 < q₀) (v_in : Negacyclic ℤ (2 ^ m))
    (hv_in : ∀ i, |v_in.coeffs i| ≤ B_v) (j : Fin (2 ^ m / 2)) :
    ‖canonicalEmbed (2 ^ m) (pow_ne_zero m two_ne_zero) (Negacyclic.ofCoeffs fun i =>
        ((scaledSin (q₀ : ℝ) (v_in.coeffs i : ℝ) - (v_in.coeffs i : ℝ) : ℝ) : ℂ)) j‖ ≤
      ((2 ^ m : ℕ) : ℝ) * ((2 * Real.pi ^ 2 / (3 * (q₀ : ℝ) ^ 2)) * (B_v : ℝ) ^ 3) := by
  refine norm_canonicalEmbed_le (2 ^ m) (pow_ne_zero m two_ne_zero) _ (fun i => ?_) j
  have h1 := scaled_sine_mod_approx_le (Nat.cast_ne_zero.mpr hq₀.ne') (v_in.coeffs i : ℝ) 0
  simp only [Int.cast_zero, zero_mul, sub_zero] at h1
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hv_in i) 3) (by positivity))

private theorem norm_add_smul_int_le {m q₀ B_v B_s : ℕ} {B_range : ℝ}
    (v_in I : Negacyclic ℤ (2 ^ m))
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (B_s : ℝ) ≤ B_range)
    (hv : ∀ i, |v_in.coeffs i| ≤ B_v) (hI : ∀ i, |I.coeffs i| ≤ B_s) (i : Fin (2 ^ m)) :
    |((v_in + (q₀ : ℤ) • I).coeffs i : ℝ)| ≤ B_range := by
  simp only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have h0 := abs_add_le (v_in.coeffs i : ℝ) ((q₀ : ℝ) * (I.coeffs i : ℝ))
  rw [abs_mul (q₀ : ℝ), show |(q₀ : ℝ)| = q₀ from abs_of_nonneg (Nat.cast_nonneg q₀)] at h0
  nlinarith [show |(v_in.coeffs i : ℝ)| ≤ B_v by exact_mod_cast hv i,
    show |(I.coeffs i : ℝ)| ≤ B_s by exact_mod_cast hI i]

/-- Phase and canonical-embedding error bound for `ckksBootstrapFromRaised`: given any raised
ciphertext with phase `castPoly (v_eff + q₀ • I)` (`|v_eff_i| ≤ B_v`, `|I_i| ≤ K`,
`B_v + q₀ * K ≤ B_range`), outputs an encryption of `v_out` at level `ℓ_out` within
`ckksBootstrapErr` of `Δ_out * embedInt hd v_eff`. -/
theorem ckksBootstrapFromRaised_phase_and_error_le {m b s r ℓ_out q₀ B_v K : ℕ} (hq₀ : 0 < q₀)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_key keys)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx : ℝ} (hBr : 0 < B_range) (hΔ_out : 0 ≤ Δ_out)
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (K : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (ct_raised : Ciphertext (2 ^ m) (P.q (ℓ_out + r + b + s + 1)))
    (v_eff I : Negacyclic ℤ (2 ^ m))
    (hv_eff : ∀ i : Fin (2 ^ m), |v_eff.coeffs i| ≤ B_v)
    (hI : ∀ i : Fin (2 ^ m), |I.coeffs i| ≤ K)
    (hph_mr : ct_raised.phase (castPoly (q := P.q (ℓ_out + r + b + s + 1)) s_key) =
      castPoly (q := P.q (ℓ_out + r + b + s + 1)) (v_eff + (q₀ : ℤ) • I)) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksBootstrapFromRaised P keys diags c ct_raised).phase (castPoly (q := P.q ℓ_out) s_key) =
        castPoly (q := P.q ℓ_out) v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
            (Δ_out : ℂ) * embedInt (pow_ne_zero m two_ne_zero) v_eff j‖ ≤
          ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
            ε_approx := by
  let hd := pow_ne_zero m two_ne_zero
  have : NeZero (P.q ℓ_out) := ⟨(P.q_pos ℓ_out).ne'⟩
  have hv_mr := norm_add_smul_int_le v_eff I hK hv_eff hI
  have hhalf hi := half_c2s_evalMod_phase_and_error_le hi hq₀ P s_key keys.rlk hkeys.1 keys.rotC2s
    keys.ckC2s hkeys.2.1 hkeys.2.2.1 (diags.diagC2s hi) c hBr (hdiags.1 _) happrox ct_raised v_eff
    I hph_mr hv_mr
  obtain ⟨vLo, hphLo, hELo⟩ := hhalf false
  obtain ⟨vHi, hphHi, hEHi⟩ := hhalf true
  let Δ_s2c := Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out
  obtain ⟨v_out, hph_out, hE_out⟩ := slotToCoeff_phase_and_error_le ksS2c (castPoly s_key)
    keys.rotS2c hkeys.2.2.2 (diags.diagS2c false) (diags.diagS2c true) Δ_s2c (B_errLo := 0)
    (B_errHi := 0) (hdiags.2 false) (hdiags.2 true) _ _ vLo 0 vHi 0 (by simpa only [add_zero] using
      hphLo) (by simpa only [add_zero] using hphHi) (norm_embedInt_le_of_approx_sin false v_eff vLo
      (P.Δ_pos ℓ_out) hELo) (norm_embedInt_le_of_approx_sin true v_eff vHi (P.Δ_pos ℓ_out) hEHi)
    (fun _ => by simp) (fun _ => by simp)
  refine ⟨v_out, hph_out, fun j => ?_⟩
  have hΔs : 0 ≤ Δ_s2c := div_nonneg
    (mul_nonneg hΔ_out (div_nonneg (Nat.cast_nonneg q₀) Real.two_pi_pos.le)) (P.Δ_pos ℓ_out).le
  set d := embedInt hd v_out j - (Δ_s2c : ℂ) * ((slotToCoeffMat m false).mulVec (embedInt hd vLo)
    + (slotToCoeffMat m true).mulVec (embedInt hd vHi)) j
  set u := fun hi => (slotToCoeffMat m hi).mulVec (embedInt hd (if hi then vHi else vLo)) j -
    (slotToCoeffMat m hi).mulVec (fun k => (P.Δ ℓ_out : ℂ) * sinSlot m q₀ v_eff hi k) j
  set e := canonicalEmbed (2 ^ m) hd (Negacyclic.ofCoeffs fun i =>
    ((scaledSin (q₀ : ℝ) (v_eff.coeffs i : ℝ) - (v_eff.coeffs i : ℝ) : ℝ) : ℂ)) j
  have hsp : embedInt hd v_out j - (Δ_out : ℂ) * embedInt hd v_eff j =
      d + ((Δ_s2c : ℂ) * (u false + u true) + (Δ_out : ℂ) * e) := by
    rw [← slotToCoeff_scaledSin_sub_eq v_eff (P.Δ_pos ℓ_out).ne' j]
    simp only [d, u, Bool.false_eq_true, ↓reduceIte, Pi.add_apply]
    ring
  have h3 : ‖(Δ_s2c : ℂ) * (u false + u true)‖ ≤ Δ_s2c * (‖u false‖ + ‖u true‖) := by
    simpa [norm_mul, abs_of_nonneg hΔs] using mul_le_mul_of_nonneg_left (norm_add_le _ _) hΔs
  have hEo := hE_out j
  rw [hsp]
  simp only [ckksBootstrapErr, zero_add, show Δ_s2c = Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) /
    P.Δ ℓ_out from rfl] at hEo h3 ⊢
  nlinarith [h3, show ‖(Δ_out : ℂ) * e‖ = Δ_out * ‖e‖ by simp [abs_of_nonneg hΔ_out],
    show ‖u false‖ ≤ _ by simpa only [u, Bool.false_eq_true, ↓reduceIte] using
      norm_slotToCoeffMat_mulVec_sub_le m false (embedInt hd vLo) _ hELo j,
    show ‖u true‖ ≤ _ by simpa only [u, ↓reduceIte] using
      norm_slotToCoeffMat_mulVec_sub_le m true (embedInt hd vHi) _ hEHi j,
    norm_scaledSin_err_le hq₀ v_eff hv_eff j, norm_add_le d ((Δ_s2c : ℂ) * (u false + u true) +
      (Δ_out : ℂ) * e), norm_add_le ((Δ_s2c : ℂ) * (u false + u true)) ((Δ_out : ℂ) * e)]

/-- End-to-end phase and canonical-embedding error bound for `ckksBootstrap`: maps an encryption of
`v_in` (`‖v_in‖_∞ ≤ B_v`, `2 * B_v < q₀`) at modulus `q₀` to an encryption of `v_out` at modulus
`P.q ℓ_out` within `ckksBootstrapErr` of `Δ_out * embedInt hd v_in`. -/
theorem ckksBootstrap_phase_and_error_le {m b s r ℓ_out q₀ B_v : ℕ} (hBv : 2 * B_v < q₀)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_key keys)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx : ℝ} (hBr : 0 < B_range) (hΔ_out : 0 < Δ_out)
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m))
    (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksBootstrap P keys diags c ct_in).phase (castPoly (q := P.q ℓ_out) s_key) =
        castPoly (q := P.q ℓ_out) v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
            (Δ_out : ℂ) * embedInt (pow_ne_zero m two_ne_zero) v_in j‖ ≤
          ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c
            ε_approx := by
  have hq₀ : 0 < q₀ := by omega
  obtain ⟨I, hph_mr, hI⟩ := modRaise_phase_and_quot_linf_le (Q := P.q (ℓ_out + r + b + s + 1)) hBv
    s_key v_in ct_in hkeys.1.secret_le hv_in hph_in
  exact ckksBootstrapFromRaised_phase_and_error_le hq₀ P s_key keys hkeys diags c hBr hΔ_out.le hK
    hdiags happrox (modRaise q₀ (P.q (ℓ_out + r + b + s + 1)) ct_in) v_in I hv_in hI hph_mr

/-- Approximate decryption error bound for any refreshed ciphertext `ct` whose phase `v_out`
approximates `Δ_out * embedInt hd v_in` within `E_boot`, where `v_in` encodes `z` at scale `Δ_msg`
within `E_msg` (existence of `j : Fin (2 ^ m / 2)` implies `1 ≤ m`). -/
theorem decrypt_approx_of_refreshed_error_le {m q B_v : ℕ}
    {Δ_out Δ_msg E_msg E_boot : ℝ} (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (s_key : Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) q)
    (v_in v_out : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hph_out : ct.phase (castPoly (q := q) s_key) = castPoly (q := q) v_out)
    (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hz : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg)
    (hE_out : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
        (Δ_out : ℂ) * embedInt (pow_ne_zero m two_ne_zero) v_in j‖ ≤ E_boot)
    (hnowrap : Δ_out * (((2 ^ m : ℕ) : ℝ) * (B_v : ℝ)) + E_boot < (q : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_out * Δ_msg) (castPoly (q := q) s_key) ct j - z j‖ ≤
      E_msg / Δ_msg + E_boot / (Δ_out * Δ_msg) := by
  let hd := pow_ne_zero m two_ne_zero
  have hm : 1 ≤ m := by
    have := j.isLt
    by_contra h
    simp [show m = 0 by omega] at this
  have hnw : ∀ i : Fin (2 ^ m), |(v_out.coeffs i : ℝ)| < (q : ℝ) / 2 := fun i =>
    (abs_coeffs_int_le_of_embedInt hm v_out (fun k => by
      have h2 := norm_embedInt_le hd v_in (B := (B_v : ℝ)) (fun l => by
        simpa only [Int.cast_abs, Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (hv_in l)) k
      have h3 : ‖(Δ_out : ℂ) * embedInt hd v_in k‖ ≤ Δ_out * (((2 ^ m : ℕ) : ℝ) * (B_v : ℝ)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ_out]
        exact mul_le_mul_of_nonneg_left h2 hΔ_out.le
      linarith [norm_sub_norm_le (embedInt hd v_out k) ((Δ_out : ℂ) * embedInt hd v_in k),
        hE_out k]) i).trans_lt hnowrap
  have herr (k : Fin (2 ^ m / 2)) :
      ‖embedInt hd v_out k - ((Δ_out * Δ_msg : ℝ) : ℂ) * z k‖ ≤ Δ_out * E_msg + E_boot := by
    have hsp : embedInt hd v_out k - ((Δ_out * Δ_msg : ℝ) : ℂ) * z k =
        (Δ_out : ℂ) * (embedInt hd v_in k - (Δ_msg : ℂ) * z k) +
          (embedInt hd v_out k - (Δ_out : ℂ) * embedInt hd v_in k) := by
      push_cast
      ring
    have h1 : ‖(Δ_out : ℂ) * (embedInt hd v_in k - (Δ_msg : ℂ) * z k)‖ ≤ Δ_out * E_msg := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ_out]
      exact mul_le_mul_of_nonneg_left (hz k) hΔ_out.le
    rw [hsp]
    linarith [norm_add_le ((Δ_out : ℂ) * (embedInt hd v_in k - (Δ_msg : ℂ) * z k))
      (embedInt hd v_out k - (Δ_out : ℂ) * embedInt hd v_in k), hE_out k]
  refine (decrypt_approx_error_le hd (mul_pos hΔ_out hΔ_msg) _ _ v_out z hph_out hnw herr
    j).trans_eq ?_
  field_simp [hΔ_out.ne', hΔ_msg.ne']

/-- End-to-end decryption error bound for `ckksBootstrap`: if `v_in` encodes `z` at scale `Δ_msg`
within `E_msg` and `Δ_out * (2 ^ m * B_v) + ckksBootstrapErr < P.q ℓ_out / 2`, then decrypting at
scale `Δ_out * Δ_msg` recovers `z j` within `E_msg / Δ_msg + ckksBootstrapErr / (Δ_out * Δ_msg)`.
(Existence of `j : Fin (2 ^ m / 2)` implies `1 ≤ m`.) -/
theorem decrypt_ckksBootstrap_error_le {m b s r ℓ_out q₀ B_v : ℕ} (hBv : 2 * B_v < q₀)
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_key keys)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg : ℝ}
    (hBr : 0 < B_range) (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (ct_in : Ciphertext (2 ^ m) q₀) (v_in : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ)
    (hv_in : ∀ i : Fin (2 ^ m), |v_in.coeffs i| ≤ B_v)
    (hph_in : ct_in.phase (castPoly (q := q₀) s_key) = castPoly (q := q₀) v_in)
    (hz : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_in j - (Δ_msg : ℂ) * z j‖ ≤ E_msg)
    (hnowrap : Δ_out * (((2 ^ m : ℕ) : ℝ) * (B_v : ℝ)) +
        ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c ε_approx <
      (P.q ℓ_out : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (Δ_out * Δ_msg) (castPoly (q := P.q ℓ_out) s_key)
        (ckksBootstrap P keys diags c ct_in) j - z j‖ ≤
      E_msg / Δ_msg +
        ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c ε_approx /
          (Δ_out * Δ_msg) := by
  obtain ⟨v_out, hph_out, hE_out⟩ := ckksBootstrap_phase_and_error_le hBv P s_key keys hkeys diags
    c hBr hΔ_out hK hdiags happrox ct_in v_in hv_in hph_in
  exact decrypt_approx_of_refreshed_error_le hΔ_out hΔ_msg s_key _ v_in v_out z hph_out hv_in hz
    hE_out hnowrap j

/-- Uniform degree-2 Chebyshev approximation error bound for `y ↦ cos (α * y + β)` on `[-1, 1]`
using `![1 - β ^ 2 / 2 - α ^ 2 / 4, -α * β, -α ^ 2 / 4, 0]`: whenever `|α| + |β| ≤ t` and `t ≤ 1`,
the error is at most `t ^ 4 * (5 / 96)`. -/
theorem chebSum_deg2_cos_sub_le (α β t y : ℝ) (hy : |y| ≤ 1)
    (ht : |α| + |β| ≤ t) (ht1 : t ≤ 1) :
    |chebSum (![1 - β ^ 2 / 2 - α ^ 2 / 4, -α * β, -α ^ 2 / 4, 0] : Fin 4 → ℝ) y -
      Real.cos (α * y + β)| ≤ t ^ 4 * (5 / 96) := by
  let θ := α * y + β
  have hcs : chebSum (![1 - β ^ 2 / 2 - α ^ 2 / 4, -α * β, -α ^ 2 / 4, 0] : Fin 4 → ℝ) y =
      1 - θ ^ 2 / 2 := by
    change ∑ i : Fin 4, _ * (T ℝ (i.val : ℤ)).eval y = _
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, T_zero, T_one, T_two, θ, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      zero_mul, add_zero]
    ring
  have hθ_bd : |θ| ≤ t := by
    have htri := abs_add_le (α * y) β
    rw [abs_mul] at htri
    linarith [mul_le_mul_of_nonneg_left hy (abs_nonneg α)]
  rw [hcs, abs_sub_comm]
  exact (Real.cos_bound (hθ_bd.trans ht1)).trans
    (by linarith [pow_le_pow_left₀ (abs_nonneg θ) hθ_bd 4])

/-! ### Boundary and Joint-Satisfiability Witnesses -/

private theorem pow2_step_ratio (k : ℕ) :
    ((2 ^ (220 + 180 * k) : ℕ) : ℝ) / ((2 ^ (220 + 180 * (k + 1)) : ℕ) : ℝ) =
      1 / (2 : ℝ) ^ 180 := by
  have he : 220 + 180 * (k + 1) = (220 + 180 * k) + 180 := by omega
  rw [he, pow_add 2 (220 + 180 * k) 180, Nat.cast_mul, div_mul_eq_div_div,
    div_self (by positivity), Nat.cast_pow, Nat.cast_ofNat]

private theorem bootWitness_params_exists :
    ∃ P : LeveledParams 2, P.b = 1 ∧ P.kskBound = 1 ∧ P.secretBound = 1 ∧
      (∀ k, P.q k = 2 ^ (220 + 180 * k)) ∧ (∀ k, P.Δ k = (2 : ℝ) ^ 180) ∧
      (∀ k, P.ksLen k = 220 + 180 * k) ∧
      (∀ k, (P.q k : ℝ) / (P.q (k + 1) : ℝ) = 1 / (2 : ℝ) ^ 180) := by
  refine ⟨⟨fun k => 2 ^ (220 + 180 * k), fun _ => by positivity, fun _ => (2 : ℝ) ^ 180,
    fun _ => by positivity, fun k => ?_, 1, fun k => 220 + 180 * k, fun k => by simp, 1, 1, 4⟩,
    rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, pow2_step_ratio⟩
  rw [pow2_step_ratio k, one_div]
  ring

private noncomputable def bootWitnessCoeffs : Fin (2 ^ (1 + 1)) → ℝ :=
  let α := Real.pi / (2 : ℝ) ^ 15
  let β := -Real.pi / (2 : ℝ) ^ 19
  ![1 - β ^ 2 / 2 - α ^ 2 / 4, -α * β, -α ^ 2 / 4, 0]

private theorem bootWitness_cheb_approx (y : ℝ) (hy : |y| ≤ 1) :
    |chebSum bootWitnessCoeffs y -
      Real.cos ((2 * Real.pi * ((2 : ℝ) ^ 82 * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) /
        2 ^ 18)| ≤ 1 / (2 : ℝ) ^ 52 := by
  have hθ : (2 * Real.pi * ((2 : ℝ) ^ 82 * y) / ((2 ^ 80 : ℕ) : ℝ) - Real.pi / 2) / 2 ^ 18 =
      (Real.pi / (2 : ℝ) ^ 15) * y + (-Real.pi / (2 : ℝ) ^ 19) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hθ]
  exact (chebSum_deg2_cos_sub_le (Real.pi / (2 : ℝ) ^ 15) (-Real.pi / (2 : ℝ) ^ 19)
    (1 / (2 : ℝ) ^ 12) y hy (by
      rw [abs_of_pos (by positivity), abs_of_neg (by nlinarith [Real.pi_pos])]
      nlinarith [Real.pi_lt_four]) (by norm_num)).trans (by norm_num)

private theorem bootWitness_da_step (P : LeveledParams 2) (hb : P.b = 1) (hks : P.kskBound = 1)
    (hs : P.secretBound = 1) (hΔ : ∀ k, P.Δ k = (2 : ℝ) ^ 180)
    (hlen : ∀ k, P.ksLen k = 220 + 180 * k)
    (hrat : ∀ k, (P.q k : ℝ) / (P.q (k + 1) : ℝ) = 1 / (2 : ℝ) ^ 180)
    (k : ℕ) (hk : k < 18) (x : ℝ) (hx1 : (2 : ℝ) ^ 120 ≤ x) (hx2 : x ≤ (2 : ℝ) ^ 170) :
    x ≤ 2 * mulRescaleErr P (1 + k) 1 1 x x + 1 / 2 ∧
      2 * mulRescaleErr P (1 + k) 1 1 x x + 1 / 2 ≤ (17 / 4 : ℝ) * x := by
  simp only [mulRescaleErr, rescaleNoise, hrat, hΔ, hlen, hb, hks, hs, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul]
  have hkR : (k : ℝ) ≤ 18 := by exact_mod_cast hk.le
  constructor <;> nlinarith [sq_nonneg x]

private theorem bootWitness_coeffs_le (i : Fin 4) : |bootWitnessCoeffs i| ≤ 2 := by
  have h1 := Real.pi_pos
  have h2 := Real.pi_lt_four
  fin_cases i <;>
    simp only [bootWitnessCoeffs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, abs_le] <;>
    constructor <;> nlinarith

private theorem bootWitness_bsgs_bounds (P : LeveledParams 2) (hb : P.b = 1) (hks : P.kskBound = 1)
    (hs : P.secretBound = 1) (hΔ : ∀ k, P.Δ k = (2 : ℝ) ^ 180)
    (hlen : ∀ k, P.ksLen k = 220 + 180 * k)
    (hrat : ∀ k, (P.q k : ℝ) / (P.q (k + 1) : ℝ) = 1 / (2 : ℝ) ^ 180) :
    let E_c2s := 2 * (((2 ^ 2 / 2 : ℕ) : ℝ) * 10 * (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82) +
      (|P.Δ 22 / (((2 ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ 82)| * ((2 ^ 2 / 2 : ℕ) : ℝ) +
        ((2 ^ 2 / 2 : ℕ) : ℝ) * 10) *
        (((2 ^ 2 : ℕ) : ℝ) * (P.ksLen 22 : ℝ) * ((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ) * 1)) +
      ((2 ^ 2 : ℕ) : ℝ) * (P.ksLen 22 : ℝ) * ((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ) * 1
    (2 : ℝ) ^ 120 ≤ ckksChebBSGSErr P 1 1 19 E_c2s bootWitnessCoeffs +
        P.Δ 19 * (1 / (2 : ℝ) ^ 52) ∧
      ckksChebBSGSErr P 1 1 19 E_c2s bootWitnessCoeffs + P.Δ 19 * (1 / (2 : ℝ) ^ 52) ≤
        (2 : ℝ) ^ 129 := by
  have hc0 := bootWitness_coeffs_le 0
  have hc1 := bootWitness_coeffs_le 1
  have hc2 := bootWitness_coeffs_le 2
  have hc3 := bootWitness_coeffs_le 3
  simp only [ckksChebBSGSErr, bsgsRecErr, linCombErr, babyTableErr, giantHeadErr, dropErr,
    mulRescaleErr, rescaleNoise, chebQuot, chebRem, hrat, hΔ, hlen, hb, hks, hs,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reducePow,
    Nat.reduceAdd, Nat.reduceSub, ↓reduceDIte]
  norm_num
  constructor <;> linarith [abs_sub (bootWitnessCoeffs 1) (bootWitnessCoeffs 3),
    abs_nonneg (bootWitnessCoeffs 0), abs_nonneg (bootWitnessCoeffs 1 - bootWitnessCoeffs 3),
    abs_nonneg (bootWitnessCoeffs 2), abs_nonneg (bootWitnessCoeffs 3)]

private theorem bootWitness_scale_bound :
    let sc : ℝ := (2 : ℝ) ^ 140 * ((2 ^ 80 : ℕ) / (2 * Real.pi)) / (2 : ℝ) ^ 180
    0 < sc ∧ sc ≤ (2 : ℝ) ^ 40 / 6 ∧ |sc| ≤ (2 : ℝ) ^ 40 / 6 := by
  have hpos : 0 < (2 : ℝ) ^ 140 * ((2 ^ 80 : ℕ) / (2 * Real.pi)) / (2 : ℝ) ^ 180 := by positivity
  have hle : (2 : ℝ) ^ 140 * ((2 ^ 80 : ℕ) / (2 * Real.pi)) / (2 : ℝ) ^ 180 ≤ (2 : ℝ) ^ 40 / 6 := by
    have := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 ^ 80) (by norm_num)
      (by linarith [Real.pi_gt_three] : (6 : ℝ) ≤ 2 * Real.pi)
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    linarith
  exact ⟨hpos, hle, (abs_of_pos hpos).le.trans hle⟩

private theorem bootWitness_err_lt (P : LeveledParams 2) (hb : P.b = 1) (hks : P.kskBound = 1)
    (hs : P.secretBound = 1) (hΔ : ∀ k, P.Δ k = (2 : ℝ) ^ 180)
    (hlen : ∀ k, P.ksLen k = 220 + 180 * k)
    (hrat : ∀ k, (P.q k : ℝ) / (P.q (k + 1) : ℝ) = 1 / (2 : ℝ) ^ 180) :
    ckksBootstrapErr P 1 1 18 1 (2 ^ 80) (2 ^ 68) ⟨1, P.ksLen 22, 1⟩ ⟨1, P.ksLen 1, 1⟩
      bootWitnessCoeffs ((2 : ℝ) ^ 82) ((2 : ℝ) ^ 140) 10 10 (1 / (2 : ℝ) ^ 52) <
        (2 : ℝ) ^ 206 := by
  obtain ⟨h0_lo, h0_hi⟩ := bootWitness_bsgs_bounds P hb hks hs hΔ hlen hrat
  have hda : doubleAngleErr P 18 1 _ ≤ (17 / 4 : ℝ) ^ 18 * (2 : ℝ) ^ 129 :=
    (doubleAngleErr_le_pow_mul P (α := 17 / 4) (E_max := (2 : ℝ) ^ 170) (by norm_num) 18 1
      ((by norm_num : (0 : ℝ) ≤ 2 ^ 120).trans h0_lo) (by linarith) fun k hk x h1 h2 =>
        bootWitness_da_step P hb hks hs hΔ hlen hrat k hk x (h0_lo.trans h1) h2).trans
      (mul_le_mul_of_nonneg_left h0_hi (by positivity))
  obtain ⟨hsc_pos, hsc_le, hsc_abs⟩ := bootWitness_scale_bound
  have hprod := (mul_le_mul_of_nonneg_left hda hsc_pos.le).trans
    (mul_le_mul_of_nonneg_right hsc_le (by positivity))
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  simp only [ckksBootstrapErr, hΔ, hlen, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub,
    Nat.reduceDiv, Nat.cast_one, Nat.cast_ofNat] at hda hprod hsc_abs ⊢
  linarith

private theorem bootWitness_margins {q₁ : ℕ} (hq₁ : q₁ = 2 ^ (220 + 180 * 1))
    {E : ℝ} (hE : E < (2 : ℝ) ^ 206) :
    (2 ^ 80 : ℕ) < q₁ ∧
      (2 : ℝ) ^ 140 * (((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 68 : ℕ) : ℝ)) + E < (q₁ : ℝ) / 2 ∧
      (6 : ℝ) / 2 ^ 67 + E / (2 ^ 140 * 2 ^ 67) < 1 := by
  have hpow : ∀ n, 80 < n → (2 : ℕ) ^ 80 < 2 ^ n := fun _ hn => Nat.pow_lt_pow_right (by omega) hn
  have h400 : (2 : ℝ) ^ 212 < ((2 ^ (220 + 180 * 1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_lt_pow_right₀ (by norm_num) (by decide)
  have h210 : (2 : ℝ) ^ 140 * (((2 ^ 2 : ℕ) : ℝ) * ((2 ^ 68 : ℕ) : ℝ)) + 2 ^ 206 < 2 ^ 212 / 2 :=
    by norm_num
  have hdiv := div_lt_div_of_pos_right hE (by positivity : (0 : ℝ) < 2 ^ 140 * 2 ^ 67)
  have h2 : (6 : ℝ) / 2 ^ 67 + 2 ^ 206 / (2 ^ 140 * 2 ^ 67) < 1 := by norm_num
  exact ⟨by rw [hq₁]; exact hpow _ (by omega), by rw [hq₁]; linarith, by linarith⟩

-- Witness 1: non-collapsed joint-satisfiability instantiation (not an independent numeric
-- evaluation) at `m = 2` (`d = 4`, `h = 2` slots), `b = 1, s = 1, r = 18, ℓ_out = 1`,
-- `q₀ = 2 ^ 80 < 2 ^ 400 = P.q 1`, ternary secret `1 - X ^ 2 + X ^ 3`, `secretBound = 1`,
-- `kskBound = 1`, instantiating `ckksBootstrap_phase_and_error_le` and linking
-- `decrypt_ckksBootstrap_error_le` directly via `lt_of_le_of_lt` to `< 1`.
private example :
    ∃ P : LeveledParams 2,
      let q₀ : ℕ := 2 ^ 80
      let ksC2s : KeySwitchSpec := ⟨1, P.ksLen 22, 1⟩
      let ksS2c : KeySwitchSpec := ⟨1, P.ksLen 1, 1⟩
      let s_key : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]
      let e_err : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]
      let a (q : ℕ) : Negacyclic (ZMod q) (2 ^ 2) := Negacyclic.ofCoeffs ![3, 5, 7, 11]
      let mkKsk (q ℓ : ℕ) (tgt : Negacyclic (ZMod q) (2 ^ 2)) : KeySwitchKey (2 ^ 2) q ℓ :=
        ⟨fun j => let s' := castPoly (q := q) s_key
          ⟨a q, a q * s' + (2 ^ j.val : ZMod q) • tgt + castPoly e_err⟩⟩
      let keys : BootstrapKeys P 22 1 ksC2s ksS2c :=
        ⟨fun k => mkKsk (P.q k) (P.ksLen k) (castPoly (q := P.q k) s_key ^ 2),
         fun k => mkKsk (P.q 22) (P.ksLen 22)
          (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q 22) s_key)),
         mkKsk (P.q 22) (P.ksLen 22)
          (galoisAutomorph 7 (odd_two_mul_sub_one (pow_ne_zero 2 two_ne_zero))
            (castPoly (q := P.q 22) s_key)),
         fun k => mkKsk (P.q 1) (P.ksLen 1)
          (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q 1) s_key))⟩
      let Δ_c2s := P.Δ 22 / (4 * (2 : ℝ) ^ 82)
      let Δ_s2c := (2 : ℝ) ^ 140 * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ 1
      let diags : BootstrapDiags 2 :=
        ⟨fun hi k => encode (by decide) Δ_c2s fun j =>
          (slotToCoeffMat 2 hi).conjTranspose j (j + k),
         fun hi k => encode (by decide) Δ_s2c fun j => slotToCoeffMat 2 hi j (j + k)⟩
      let z : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)
      let v_in := encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z + e_err
      let ct_in := encrypt (castPoly (q := q₀) s_key) (a q₀)
        (encode (m := 2) (by decide) ((2 : ℝ) ^ 67) z) e_err
      let E := ckksBootstrapErr P 1 1 18 1 q₀ (2 ^ 68) ksC2s ksS2c bootWitnessCoeffs
        ((2 : ℝ) ^ 82) ((2 : ℝ) ^ 140) 10 10 (1 / (2 : ℝ) ^ 52)
      q₀ < P.q 1 ∧
        (∃ v_out, (ckksBootstrap (r := 18) P keys diags bootWitnessCoeffs ct_in).phase
          (castPoly (q := P.q 1) s_key) = castPoly v_out ∧
          ∀ j, ‖embedInt (pow_ne_zero 2 two_ne_zero) v_out j -
            ((2 ^ 140 : ℝ) : ℂ) * embedInt (pow_ne_zero 2 two_ne_zero) v_in j‖ ≤ E) ∧
        ∀ j, ‖decrypt (pow_ne_zero 2 two_ne_zero) ((2 : ℝ) ^ 140 * (2 : ℝ) ^ 67)
          (castPoly (q := P.q 1) s_key)
          (ckksBootstrap (r := 18) P keys diags bootWitnessCoeffs ct_in) j - z j‖ < 1 := by
  obtain ⟨P, hb, hks, hsec, hq, hΔ, hlen, hrat⟩ := bootWitness_params_exists
  refine ⟨P, ?_⟩
  intro q₀ ksC2s ksS2c s_key e_err a mkKsk keys Δ_c2s Δ_s2c diags z v_in ct_in E
  have hs : ∀ i : Fin (2 ^ 2), |s_key.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he : ∀ i : Fin (2 ^ 2), |e_err.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hg (k : ℕ) : P.q k ≤ 2 ^ (P.ksLen k * 1) := by simpa only [hb] using P.q_le_gadget k
  have hmk (q ℓ : ℕ) (tgt : Negacyclic (ZMod q) (2 ^ 2)) :
      IsKSK 1 (castPoly s_key) tgt (mkKsk q ℓ tgt) (fun _ => e_err) := fun _ => by
    simp only [mkKsk, Ciphertext.phase, mul_one]
    ring
  have hkeys : ValidBootstrapKeys s_key keys := by
    refine ⟨⟨by simpa only [hsec] using hs, fun k => ⟨fun _ => e_err, ?_, ?_⟩⟩,
      ⟨hg 22, fun k => ⟨fun _ => e_err, hmk _ _ _, fun _ => he⟩⟩,
      ⟨hg 22, ⟨fun _ => e_err, hmk _ _ _, fun _ => he⟩⟩,
      ⟨hg 1, fun k => ⟨fun _ => e_err, hmk _ _ _, fun _ => he⟩⟩⟩
    · simpa only [hb] using hmk (P.q k) (P.ksLen k) _
    · simpa only [hks] using fun _ => he
  have hdiags : ValidBootstrapDiags Δ_c2s Δ_s2c 10 10 diags :=
    ⟨fun hi j k => (norm_embedInt_encode_sub_le (by decide) Δ_c2s _ j).trans (by norm_num),
     fun hi j k => (norm_embedInt_encode_sub_le (by decide) Δ_s2c _ j).trans (by norm_num)⟩
  have hz (j : Fin (2 ^ 2 / 2)) : ‖embedInt (pow_ne_zero 2 two_ne_zero) v_in j -
      ((2 ^ 67 : ℝ) : ℂ) * z j‖ ≤ 6 :=
    (norm_embedInt_encode_add_sub_le_of_coeff_le (by decide) ((2 : ℝ) ^ 67) (B := 1) z e_err
      (fun i => by exact_mod_cast he i) j).trans (by norm_num)
  have hvin (i : Fin (2 ^ 2)) : |v_in.coeffs i| ≤ (2 ^ 68 : ℕ) := by
    have hv : |(v_in.coeffs i : ℝ)| ≤ (2 : ℝ) ^ 68 :=
      abs_coeffs_int_le_of_embedInt (by decide) v_in (fun j => by
        have hzj : ‖z j‖ = 1 / 2 := by fin_cases j <;> simp [z]
        have hnz : ‖((2 ^ 67 : ℝ) : ℂ) * z j‖ = 2 ^ 66 := by rw [norm_mul, hzj]; norm_num
        exact (norm_le_norm_sub_add _ (((2 ^ 67 : ℝ) : ℂ) * z j)).trans
          ((add_le_add (hz j) hnz.le).trans (by norm_num))) i
    exact_mod_cast hv
  obtain ⟨hq0_lt, hnw, htot⟩ := bootWitness_margins (hq 1)
    (bootWitness_err_lt P hb hks hsec hΔ hlen hrat)
  have hK : ((2 ^ 68 : ℕ) : ℝ) + ((q₀ : ℕ) : ℝ) * (((2 ^ 2 * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 82 := by norm_num [q₀, hsec]
  refine ⟨hq0_lt,
    ckksBootstrap_phase_and_error_le (by norm_num [q₀]) P s_key keys hkeys diags bootWitnessCoeffs
      (by positivity) (by positivity) hK hdiags bootWitness_cheb_approx ct_in v_in hvin
      (phase_encrypt _ _ _ _),
    fun j => lt_of_le_of_lt (decrypt_ckksBootstrap_error_le (by norm_num [q₀]) P s_key keys hkeys
      diags bootWitnessCoeffs (by positivity) (by positivity) (by positivity) hK hdiags
      bootWitness_cheb_approx ct_in v_in z hvin (phase_encrypt _ _ _ _) hz hnw j) htot⟩

-- Witness 2: standalone `ckksDoubleAngle_phase_and_error_le` check (`r = 2, m = 2`, `E = 100`),
-- verifying `cos θ ↦ cos (4 * θ)` and linking the bound via `lt_of_le_of_lt`.
private example (P : LeveledParams 2) (hb : P.b = 1) (hks : P.kskBound = 1) (hs : P.secretBound = 1)
    (hΔ : ∀ k, P.Δ k = (2 : ℝ) ^ 180) (hlen : ∀ k, P.ksLen k = 220 + 180 * k)
    (hrat : ∀ k, (P.q k : ℝ) / (P.q (k + 1) : ℝ) = 1 / (2 : ℝ) ^ 180)
    (s_key : Negacyclic ℤ (2 ^ 2))
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ 2) (P.q k) (P.ksLen k))
    (hrlk : P.ValidRelinKeys s_key rlk)
    (ct : Ciphertext (2 ^ 2) (P.q (1 + 2))) (v : Negacyclic ℤ (2 ^ 2))
    (θ : Fin (2 ^ 2 / 2) → ℝ)
    (hph : ct.phase (castPoly s_key) = castPoly v)
    (hE : ∀ j, ‖embedInt (pow_ne_zero 2 two_ne_zero) v j -
      (P.Δ (1 + 2) : ℂ) * (Real.cos (θ j) : ℂ)‖ ≤ 100) :
    ∃ v', (ckksDoubleAngle P rlk 2 1 ct).phase (castPoly s_key) = castPoly v' ∧
      ∀ j, ‖embedInt (pow_ne_zero 2 two_ne_zero) v' j -
        (P.Δ 1 : ℂ) * (Real.cos (4 * θ j) : ℂ)‖ < 2000 := by
  obtain ⟨v', hv_ph, hv_E⟩ := ckksDoubleAngle_phase_and_error_le P s_key rlk hrlk 2 1 ct v θ hph hE
  have hbd : doubleAngleErr P 2 1 100 < 2000 := by
    simp only [doubleAngleErr, mulRescaleErr, rescaleNoise, hrat, hΔ, hlen, hb, hks, hs,
      Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.cast_ofNat]
    norm_num
  refine ⟨v', hv_ph, fun j => lt_of_le_of_lt ?_ hbd⟩
  have hj := hv_E j
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at hj
  exact hj

end Cslib.Crypto.RLWE.CKKS
