/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.LayerNorm
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval

/-!
# Probabilistic Decoding-Error Games for Leveled CKKS RMSNorm and LayerNorm

Probabilistic approximate decoding-error games, tail union bounds, independent sub-Gaussian
specializations, and exact `= 1` polynomial input-noise-shift sharpness for the leveled homomorphic
CKKS evaluators `ckksRmsNorm` and `ckksLayerNorm` from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/LayerNorm.lean` (background:
[CheonKimKimSong2017], [CheonHanKimKimSong2018], [Hoeffding1963], [Vershynin2018]):

1. **CKKS RMSNorm decoding-error game** (`ckksRmsNormDecodeErrorGame`,
   `succProbability_ckksRmsNormDecodeErrorGame_le`,
   `succProbability_ckksRmsNormDecodeErrorGame_le_of_subgaussian`,
   `succProbability_ckksRmsNormDecodeErrorGame_shift_eq_one`): short-circuits `m = 0` to
   `pure false`; samples the exact `2 * r + 1` active relinearization-key levels via
   `ckksSparseRelinKeyLaw` and `toOuterMeasure_sparseRelin_bind_le` (only `{ℓ + 1}` at `r = 0`, and
   `{ℓ + 1, ℓ + 2} ∪ {ℓ + 4, ..., ℓ + 2 * r + 1} ∪ {ℓ + 2 * r + 3}` at `r = s + 1`, filling all
   inactive and gap levels with the zero-secret dummy key `⟨fun _ => ⟨0, 0⟩⟩`); samples power-of-5
   rotation keys at level `ℓ + 2 * r + 2` only when `r ≠ 0`; and proves exact `= 1` failure under a
   real-embedded input noise shift for all `r : ℕ`.
2. **CKKS LayerNorm decoding-error game** (`ckksLayerNormDecodeErrorGame`,
   `succProbability_ckksLayerNormDecodeErrorGame_le`,
   `succProbability_ckksLayerNormDecodeErrorGame_le_of_subgaussian`,
   `succProbability_ckksLayerNormDecodeErrorGame_shift_eq_one`): short-circuits `m = 0` to
   `pure false`; samples the same `2 * r + 1` active relinearization-key levels, always samples
   mean-centering rotation keys at level `ℓ + 2 * r + 4` (empty `Fin 0` when `m = 1`), samples
   RMSNorm rotation keys at level `ℓ + 2 * r + 2` only when `r ≠ 0`, and proves exact `= 1` failure
   under a real-embedded input noise shift for all `r : ℕ`.

## Scope

* All bounds feed entrywise `ℓ_∞` tail events into the deterministic canonical-embedding envelopes
  `decrypt_ckksRmsNorm_error_le` and `decrypt_ckksLayerNorm_error_le`, reusing
  `CKKS.RelinWindowNoise` (`ckksSparseRelinKeyLaw`, `toOuterMeasure_sparseRelin_bind_le`,
  `toOuterMeasure_powFiveRot_bind_le`, `toOuterMeasure_enc_no_err_le`,
  `toOuterMeasure_enc_shift_zero`, `toOuterMeasure_polyOfCoeffLaw_mul_le`,
  `toOuterMeasure_embed_poly_le`) and `ThresholdFHE.Noise` (`toOuterMeasure_bad_le_zero_of_supp`).
* Both games short-circuit `m = 0` to `pure false` without sampling; non-vacuous premises are
  guarded on `m ≠ 0 →`. Rotation-key tails are guarded on `1 < m →` (mean-centering) and
  `1 < m → r ≠ 0 →` (RMSNorm), because `Fin (m - 1)` is empty for `m ≤ 1`. At `r = 0`, `hms` /
  `hvar` is guarded on `r = 0 →` and `hc_lo` / `hlo` / `hs2` / `hM_b` are guarded on `r ≠ 0 →`.
* Sub-Gaussian theorems impose no positivity guard on variance proxies `σ_* : ℝ≥0`. At `σ = 0`,
  Lean's division yields the valid trivial per-coordinate tail `2 * exp 0 = 2`.
* Concrete non-degenerate (`m = 2, r = 1`), rotation-free (`r = 0`), and single-slot (`m = 1`)
  witnesses live in module `CslibFrontierTests.Crypto.CKKS`; only the universal `m = 0` boundary
  remains local below.
* Variance-based noise propagation, learned affine parameters (`γ`, `β`), computational RLWE
  reductions, and circular security are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksRmsNormDecodeErrorGame`: approximate decoding-error game for
  `ckksRmsNorm` under `CKKS.decrypt`.
* `Cslib.Crypto.RLWE.CKKS.ckksLayerNormDecodeErrorGame`: approximate decoding-error game for
  `ckksLayerNorm` under `CKKS.decrypt`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRmsNormDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRmsNormDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksRmsNormDecodeErrorGame_shift_eq_one`: tail union
  bound, sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for
  `ckksRmsNormDecodeErrorGame`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksLayerNormDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksLayerNormDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksLayerNormDecodeErrorGame_shift_eq_one`: tail union
  bound, sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for
  `ckksLayerNormDecodeErrorGame`.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624,
  pp. 409–437, Springer, 2017 (background on leveled approximate CKKS arithmetic and rescaling).
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, LNCS,
  pp. 360–384, Springer, 2018 (background on approximate nonlinear evaluation in leveled CKKS).
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association, vol. 58, no. 301, pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Shared Sparse Relin-Schedule Congruence Helper -/

private theorem rmsRelin_level_eq {m : ℕ} (P : LeveledParams m) (r ℓ : ℕ)
    {rlk₁ rlk₂ : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (h : ∀ k : Fin (2 * r + 1),
      rlk₁ (if k.val = 0 then ℓ + 1
        else if k.val = 1 then ℓ + 2
        else if k.val < 2 * r then ℓ + 2 + k.val
        else ℓ + 2 * r + 3) =
      rlk₂ (if k.val = 0 then ℓ + 1
        else if k.val = 1 then ℓ + 2
        else if k.val < 2 * r then ℓ + 2 + k.val
        else ℓ + 2 * r + 3))
    (k : ℕ)
    (hk : k = ℓ + 1 ∨
      (r ≠ 0 ∧ (k = ℓ + 2 ∨ (ℓ + 4 ≤ k ∧ k ≤ ℓ + 2 * r + 1) ∨ k = ℓ + 2 * r + 3))) :
    rlk₁ k = rlk₂ k := by
  have hcast : ∀ {a b : ℕ}, a = b → rlk₁ a = rlk₂ a → rlk₁ b = rlk₂ b := by
    rintro _ _ rfl hab
    exact hab
  rcases hk with rfl | ⟨hr, rfl | ⟨hlo, hhi⟩ | rfl⟩
  · exact hcast (by simp) (h ⟨0, by omega⟩)
  · exact hcast (by simp) (h ⟨1, by omega⟩)
  · exact hcast (by
      have h0 : k - (ℓ + 2) ≠ 0 := by omega
      have h1 : k - (ℓ + 2) ≠ 1 := by omega
      have hlt : k - (ℓ + 2) < 2 * r := by omega
      simp only [h0, h1, hlt, ↓reduceIte]
      omega) (h ⟨k - (ℓ + 2), by omega⟩)
  · exact hcast (by
      have h0 : 2 * r ≠ 0 := by omega
      have h1 : 2 * r ≠ 1 := by omega
      simp only [h0, h1, lt_self_iff_false, ↓reduceIte]) (h ⟨2 * r, by omega⟩)

/-! ### 2. CKKS RMSNorm Decoding-Error Game -/

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksRmsNorm`: returns `pure false` at
`m = 0`; samples `s_key`, the `2 * r + 1` active relinearization keys via `ckksSparseRelinKeyLaw`
(`{ℓ + 1}` at `r = 0`, and `{ℓ + 1, ℓ + 2} ∪ {ℓ + 4, ..., ℓ + 2 * r + 1} ∪ {ℓ + 2 * r + 3}` at
`r = s + 1`, filling all inactive and gap levels with the zero-secret dummy key
`⟨fun _ => ⟨0, 0⟩⟩`), conditional rotation keys on `Fin (m - 1)` at level `ℓ + 2 * r + 2` when
`r ≠ 0`, a uniform fresh mask, and an input error at level `ℓ + 2 * r + 3`; evaluates `ckksRmsNorm`
and returns `true` iff some slot decrypts further than `ε_out` from `rmsNorm ε x j`. -/
@[expose] noncomputable def ckksRmsNormDecodeErrorGame {m : ℕ} (P : LeveledParams m) (r ℓ : ℕ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (2 * r + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (s ε : ℝ) (x : Fin (2 ^ m / 2) → ℝ) (ε_out : ℝ) : Game :=
  if hm0 : m = 0 then
    pure false
  else
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let ℓ_rot := ℓ + 2 * r + 2
    let ℓ_top := ℓ + 2 * r + 3
    let _ : NeZero (P.q ℓ_rot) := ⟨(P.q_pos ℓ_rot).ne'⟩
    let _ : NeZero (P.q ℓ_top) := ⟨(P.q_pos ℓ_top).ne'⟩
    do
      let s_key ← secretLaw
      let rlk ← ckksSparseRelinKeyLaw P
        (fun k : Fin (2 * r + 1) =>
          if k.val = 0 then ℓ + 1
          else if k.val = 1 then ℓ + 2
          else if k.val < 2 * r then ℓ + 2 + k.val
          else ℓ + 2 * r + 3)
        s_key rlkErrLaw
      let rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q ℓ_rot) (P.ksLen ℓ_rot) ←
        if decide (r ≠ 0) then
          Probability.PMF.pi fun i : Fin (m - 1) =>
            let sk : Negacyclic (ZMod (P.q ℓ_rot)) (2 ^ m) := castPoly s_key
            kskLaw (P.ksLen ℓ_rot) P.b (rotErrLaw.map (castPoly (q := P.q ℓ_rot))) sk
              (galoisAutomorph (Nat.powMod 5 (2 ^ i.val) (2 * 2 ^ m))
                (odd_powMod_five m (2 ^ i.val)) sk)
        else
          PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q ℓ_top)) (2 ^ m))
      let e_in ← inErrLaw
      let ct_x := encrypt (castPoly (q := P.q ℓ_top) s_key) a
        (encode hm (P.Δ ℓ_top) (fun j => (x j : ℂ))) e_in
      let ct_out := ckksRmsNorm P rlk r ℓ rotKeys s ε ct_x
      pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
          (castPoly (q := P.q ℓ) s_key) ct_out j - (rmsNorm ε x j : ℂ)‖))

/-- Tail union bound for `ckksRmsNormDecodeErrorGame`: collapses to `0` at `m = 0`, charges only
the `2 * r + 1` active relinearization-key levels, and charges rotation keys at level
`ℓ + 2 * r + 2` only when `1 < m` and `r ≠ 0`. -/
theorem succProbability_ckksRmsNormDecodeErrorGame_le {m r ℓ : ℕ} (P : LeveledParams m)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (2 * r + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (s ε : ℝ) (x : Fin (2 ^ m / 2) → ℝ) {B c_lo M_b E_in ε_out : ℝ}
    (hs : m ≠ 0 → 0 < s) (hx : ∀ j, |x j| ≤ B)
    (hms : m ≠ 0 → r = 0 → 0 < (∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε)
    (hc_lo : m ≠ 0 → r ≠ 0 → 0 < c_lo)
    (hlo : m ≠ 0 → r ≠ 0 →
      c_lo ≤ s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε))
    (hs2 : m ≠ 0 → r ≠ 0 →
      s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε) ≤ 2)
    (hM_b : m ≠ 0 → r ≠ 0 →
      |s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε) - 1| ≤ M_b)
    (hnowrap : m ≠ 0 →
      P.Δ ℓ * (B * (Real.sqrt s * (if r = 0 then 1 else (Real.sqrt c_lo)⁻¹))) +
        ckksRmsNormErr P r ℓ s B c_lo M_b (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j,
      ckksRmsNormErr P r ℓ s B c_lo M_b (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        |rmsNorm ε x j| *
          |s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε) - 1| ^ (2 ^ r) ≤ ε_out)
    (δ_s δ_in δ_rot : ℝ≥0) (δ_rlk : Fin (2 * r + 1) → ℝ≥0)
    (hsec : m ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in)
    (hrlk : m ≠ 0 → ∀ k,
      (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk k)
    (hrot : 1 < m → r ≠ 0 →
      rotErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rot) :
    (ckksRmsNormDecodeErrorGame P r ℓ secretLaw inErrLaw rlkErrLaw rotErrLaw s ε x
      ε_out).succProbability ≤
      if m = 0 then 0
      else
        δ_s + δ_in +
          ∑ k : Fin (2 * r + 1),
            (P.ksLen (if k.val = 0 then ℓ + 1
              else if k.val = 1 then ℓ + 2
              else if k.val < 2 * r then ℓ + 2 + k.val
              else ℓ + 2 * r + 3) : ℝ≥0) * δ_rlk k +
          if r ≠ 0 then ((m - 1 : ℕ) : ℝ≥0) * (P.ksLen (ℓ + 2 * r + 2) : ℝ≥0) * δ_rot
          else 0 := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hm0 : m = 0
  · simp [ckksRmsNormDecodeErrorGame, hm0]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let _ : NeZero (P.q (ℓ + 2 * r + 2)) := ⟨(P.q_pos _).ne'⟩
    let _ : NeZero (P.q (ℓ + 2 * r + 3)) := ⟨(P.q_pos _).ne'⟩
    unfold ckksRmsNormDecodeErrorGame
    rw [dite_eq_right hm0, ite_eq_right hm0]
    simp only [Bind.bind, Pure.pure]
    refine (toOuterMeasure_sparseRelin_bind_le P _ secretLaw rlkErrLaw {true} _ δ_s
      ((if decide (r ≠ 0) then ((m - 1 : ℕ) : ℝ≥0) * (P.ksLen (ℓ + 2 * r + 2) : ℝ≥0) * δ_rot
        else 0) + δ_in) δ_rlk (hsec hm0) (hrlk hm0)
      (fun _ _ _ h => by
        simp only [fun rotKeys ct_x =>
          ckksRmsNorm_congr_rlk P r ℓ rotKeys s ε ct_x (rmsRelin_level_eq P r ℓ h)]) ?_).trans_eq
      ?_
    · intro s_key rlk hkeys
      refine toOuterMeasure_powFiveRot_bind_le (lvl := ℓ + 2 * r + 2) P (decide (r ≠ 0)) s_key
        rotErrLaw {true} δ_rot δ_in (fun hm1 hr => hrot hm1 (of_decide_eq_true hr)) _
        fun rotKeys e_rot hrot_ok he_rot_ok => by
          convert toOuterMeasure_enc_no_err_le (ℓ_top := ℓ + 2 * r + 3) hm P s_key inErrLaw
            (ckksRmsNorm P rlk r ℓ rotKeys s ε) x (rmsNorm ε x) (hin hm0) fun a e_in j hE =>
            (decrypt_ckksRmsNorm_error_le P hkeys rotKeys e_rot
              (fun hr => hrot_ok (decide_eq_true hr)) (fun hr => he_rot_ok (decide_eq_true hr))
              s ε _ _ x (hs hm0) hx (hms hm0) (hc_lo hm0) (hlo hm0) (hs2 hm0) (hM_b hm0)
              (phase_encrypt _ _ _ _) hE (hnowrap hm0) j).trans (hbudget j)
    · simp only [decide_eq_true_eq, ENNReal.coe_add]
      ac_rfl

/-- Independent sub-Gaussian specialization of `succProbability_ckksRmsNormDecodeErrorGame_le`
(no positivity guard on variance proxies `σ_* : ℝ≥0`). -/
theorem succProbability_ckksRmsNormDecodeErrorGame_le_of_subgaussian {m r ℓ B_in : ℕ}
    (P : LeveledParams m) {Ω_s Ω_in Ω_rlk Ω_rot : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [Finite Ω_rot] [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (2 * r + 1) → Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (val_rot : Ω_rot → ℤ) (μ_rot : Fin (2 ^ m) → PMF Ω_rot) (σ_rot : ℝ≥0)
    (s ε : ℝ) (x : Fin (2 ^ m / 2) → ℝ) {B c_lo M_b ε_out : ℝ}
    (hs : m ≠ 0 → 0 < s) (hx : ∀ j, |x j| ≤ B)
    (hms : m ≠ 0 → r = 0 → 0 < (∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε)
    (hc_lo : m ≠ 0 → r ≠ 0 → 0 < c_lo)
    (hlo : m ≠ 0 → r ≠ 0 →
      c_lo ≤ s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε))
    (hs2 : m ≠ 0 → r ≠ 0 →
      s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε) ≤ 2)
    (hM_b : m ≠ 0 → r ≠ 0 →
      |s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε) - 1| ≤ M_b)
    (hnowrap : m ≠ 0 →
      P.Δ ℓ * (B * (Real.sqrt s * (if r = 0 then 1 else (Real.sqrt c_lo)⁻¹))) +
        ckksRmsNormErr P r ℓ s B c_lo M_b
          (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j,
      ckksRmsNormErr P r ℓ s B c_lo M_b
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ +
        |rmsNorm ε x j| *
          |s * ((∑ i : Fin (2 ^ m / 2), x i ^ 2) / (2 ^ m / 2 : ℕ) + ε) - 1| ^ (2 ^ r) ≤ ε_out)
    (hsub_s : m ≠ 0 → ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : m ≠ 0 → ∀ i,
      HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : m ≠ 0 → ∀ k i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure)
    (hsub_rot : 1 < m → r ≠ 0 → ∀ i,
      HasSubgaussianMGF (fun y => (val_rot y : ℝ)) (σ_rot ^ 2) (μ_rot i).toMeasure) :
    (ckksRmsNormDecodeErrorGame P r ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      ((Probability.PMF.pi μ_rot).map fun ω => Negacyclic.ofCoeffs fun i => val_rot (ω i))
      s ε x ε_out).succProbability ≤
      if m = 0 then 0
      else
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        ((∑ k : Fin (2 * r + 1),
            P.ksLen (if k.val = 0 then ℓ + 1
              else if k.val = 1 then ℓ + 2
              else if k.val < 2 * r then ℓ + 2 + k.val
              else ℓ + 2 * r + 3)) * 2 ^ m : ℕ) *
          Real.toNNReal (2 *
            Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) +
        if r ≠ 0 then
          ((m - 1) * P.ksLen (ℓ + 2 * r + 2) * 2 ^ m : ℕ) *
            Real.toNNReal (2 *
              Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2)))
        else 0 := by
  refine (succProbability_ckksRmsNormDecodeErrorGame_le P _ _ _ _ s ε x hs hx hms hc_lo hlo hs2
    hM_b hnowrap hbudget _ _ _ _
    (fun hm => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound (hsub_s hm))
    (fun hm => toOuterMeasure_embed_poly_le μ_in val_in σ_in (hsub_in hm))
    (fun hm k =>
      toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk k) σ_rlk P.kskBound (hsub_rlk hm k))
    (fun hm hr =>
      toOuterMeasure_polyOfCoeffLaw_mul_le val_rot μ_rot σ_rot P.kskBound (hsub_rot hm hr))
    ).trans_eq ?_
  by_cases hm0 : m = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksRmsNormDecodeErrorGame` (valid for all
`r : ℕ`, including `r = 0`). Derives `1 ≤ m` from target slot `j₀`. -/
theorem succProbability_ckksRmsNormDecodeErrorGame_shift_eq_one {m r ℓ : ℕ} (P : LeveledParams m)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (2 * r + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (s ε : ℝ) (x : Fin (2 ^ m / 2) → ℝ) (shift : Negacyclic ℤ (2 ^ m)) (j₀ : Fin (2 ^ m / 2))
    {B c_lo M_b E_in ε_out : ℝ}
    (hs : 0 < s)
    (hreal : ∀ j, (embedInt (pow_ne_zero m two_ne_zero) shift j).im = 0)
    (hx' : ∀ j, |x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re /
      P.Δ (ℓ + 2 * r + 3)| ≤ B)
    (hms' : r = 0 →
      0 < (∑ i : Fin (2 ^ m / 2), (x i + (embedInt (pow_ne_zero m two_ne_zero) shift i).re /
        P.Δ (ℓ + 2 * r + 3)) ^ 2) / (2 ^ m / 2 : ℕ) + ε)
    (hc_lo : r ≠ 0 → 0 < c_lo)
    (hlo' : r ≠ 0 →
      c_lo ≤ s * ((∑ i : Fin (2 ^ m / 2), (x i + (embedInt (pow_ne_zero m two_ne_zero) shift i).re /
        P.Δ (ℓ + 2 * r + 3)) ^ 2) / (2 ^ m / 2 : ℕ) + ε))
    (hs2' : r ≠ 0 →
      s * ((∑ i : Fin (2 ^ m / 2), (x i + (embedInt (pow_ne_zero m two_ne_zero) shift i).re /
        P.Δ (ℓ + 2 * r + 3)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) ≤ 2)
    (hM_b' : r ≠ 0 →
      |s * ((∑ i : Fin (2 ^ m / 2), (x i + (embedInt (pow_ne_zero m two_ne_zero) shift i).re /
        P.Δ (ℓ + 2 * r + 3)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) - 1| ≤ M_b)
    (hnowrap : P.Δ ℓ * (B * (Real.sqrt s * (if r = 0 then 1 else (Real.sqrt c_lo)⁻¹))) +
      ckksRmsNormErr P r ℓ s B c_lo M_b (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hdev :
      let x' : Fin (2 ^ m / 2) → ℝ := fun j =>
        x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 2 * r + 3)
      ε_out + (ckksRmsNormErr P r ℓ s B c_lo M_b (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        |rmsNorm ε x' j₀| *
          |s * ((∑ i : Fin (2 ^ m / 2), x' i ^ 2) / (2 ^ m / 2 : ℕ) + ε) - 1| ^ (2 ^ r)) <
        |rmsNorm ε x' j₀ - rmsNorm ε x j₀|)
    (hsec : ∀ s_key ∈ secretLaw.support, ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (hin : ∀ e ∈ inErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (hrlk : ∀ k, ∀ e ∈ (rlkErrLaw k).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ))
    (hrot : 1 < m → r ≠ 0 →
      ∀ e ∈ rotErrLaw.support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)) :
    (ckksRmsNormDecodeErrorGame P r ℓ secretLaw (inErrLaw.map (· + shift)) rlkErrLaw rotErrLaw
      s ε x ε_out).succProbability = 1 := by
  have hm : 1 ≤ m := one_le_of_fin_half j₀
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  set x' : Fin (2 ^ m / 2) → ℝ := fun j =>
    x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 2 * r + 3)
  let _ : NeZero (P.q (ℓ + 2 * r + 2)) := ⟨(P.q_pos _).ne'⟩
  let _ : NeZero (P.q (ℓ + 2 * r + 3)) := ⟨(P.q_pos _).ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksRmsNormDecodeErrorGame
  rw [dite_eq_right hm0]
  simp only [Bind.bind, Pure.pure]
  refine (toOuterMeasure_sparseRelin_bind_le P _ secretLaw rlkErrLaw {false} _ 0 0 (fun _ => 0)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hsec)
    (fun k => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrlk k))
    (fun _ _ _ h => by
      simp only [fun rotKeys ct_x =>
        ckksRmsNorm_congr_rlk P r ℓ rotKeys s ε ct_x (rmsRelin_level_eq P r ℓ h)]) ?_).trans_eq ?_
  · intro s_key rlk hkeys
    refine (toOuterMeasure_powFiveRot_bind_le (lvl := ℓ + 2 * r + 2) P (decide (r ≠ 0)) s_key
      rotErrLaw {false} 0 0
      (fun hm1 hr =>
        ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrot hm1 (of_decide_eq_true hr)))
      _ ?_).trans_eq (by simp)
    intro rotKeys e_rot hrot_ok he_rot_ok
    convert toOuterMeasure_enc_shift_zero (ℓ_top := ℓ + 2 * r + 3) hm P s_key inErrLaw shift
      (ckksRmsNorm P rlk r ℓ rotKeys s ε) x (rmsNorm ε x) (rmsNorm ε x') j₀ hreal hin
      (fun a e_in hE' =>
        decrypt_ckksRmsNorm_error_le P hkeys rotKeys e_rot
          (fun hr => hrot_ok (decide_eq_true hr)) (fun hr => he_rot_ok (decide_eq_true hr))
          s ε _ _ x' hs hx' hms' hc_lo hlo' hs2' hM_b' (phase_encrypt _ _ _ _) hE' hnowrap j₀)
      hdev
  · simp

/-! ### 3. CKKS LayerNorm Decoding-Error Game -/

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksLayerNorm`: returns `pure false` at
`m = 0`; samples `s_key`, the same `2 * r + 1` active relinearization keys via
`ckksSparseRelinKeyLaw` (filling all inactive and gap levels with the zero-secret dummy key
`⟨fun _ => ⟨0, 0⟩⟩`), mean-centering rotation keys on `Fin (m - 1)` at level `ℓ + 2 * r + 4`,
conditional RMSNorm rotation keys on `Fin (m - 1)` at level `ℓ + 2 * r + 2` when `r ≠ 0`, a
uniform fresh mask, and an input error at level `ℓ + 2 * r + 4`; evaluates `ckksLayerNorm` and
returns `true` iff some slot decrypts further than `ε_out` from `layerNorm ε x j`. -/
@[expose] noncomputable def ckksLayerNormDecodeErrorGame {m : ℕ} (P : LeveledParams m) (r ℓ : ℕ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (2 * r + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotMeanErrLaw rotRmsErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (s ε : ℝ) (x : Fin (2 ^ m / 2) → ℝ) (ε_out : ℝ) : Game :=
  if hm0 : m = 0 then
    pure false
  else
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let ℓ_rms := ℓ + 2 * r + 2
    let ℓ_top := ℓ + 2 * r + 4
    let _ : NeZero (P.q ℓ_rms) := ⟨(P.q_pos ℓ_rms).ne'⟩
    let _ : NeZero (P.q ℓ_top) := ⟨(P.q_pos ℓ_top).ne'⟩
    do
      let s_key ← secretLaw
      let rlk ← ckksSparseRelinKeyLaw P
        (fun k : Fin (2 * r + 1) =>
          if k.val = 0 then ℓ + 1
          else if k.val = 1 then ℓ + 2
          else if k.val < 2 * r then ℓ + 2 + k.val
          else ℓ + 2 * r + 3)
        s_key rlkErrLaw
      let rotKeysMean : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q ℓ_top) (P.ksLen ℓ_top) ←
        Probability.PMF.pi fun i : Fin (m - 1) =>
          let sk : Negacyclic (ZMod (P.q ℓ_top)) (2 ^ m) := castPoly s_key
          kskLaw (P.ksLen ℓ_top) P.b (rotMeanErrLaw.map (castPoly (q := P.q ℓ_top))) sk
            (galoisAutomorph (Nat.powMod 5 (2 ^ i.val) (2 * 2 ^ m))
              (odd_powMod_five m (2 ^ i.val)) sk)
      let rotKeysRms : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q ℓ_rms) (P.ksLen ℓ_rms) ←
        if decide (r ≠ 0) then
          Probability.PMF.pi fun i : Fin (m - 1) =>
            let sk : Negacyclic (ZMod (P.q ℓ_rms)) (2 ^ m) := castPoly s_key
            kskLaw (P.ksLen ℓ_rms) P.b (rotRmsErrLaw.map (castPoly (q := P.q ℓ_rms))) sk
              (galoisAutomorph (Nat.powMod 5 (2 ^ i.val) (2 * 2 ^ m))
                (odd_powMod_five m (2 ^ i.val)) sk)
        else
          PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q ℓ_top)) (2 ^ m))
      let e_in ← inErrLaw
      let ct_x := encrypt (castPoly (q := P.q ℓ_top) s_key) a
        (encode hm (P.Δ ℓ_top) (fun j => (x j : ℂ))) e_in
      let ct_out := ckksLayerNorm P rlk r ℓ rotKeysMean rotKeysRms s ε ct_x
      pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
          (castPoly (q := P.q ℓ) s_key) ct_out j - (layerNorm ε x j : ℂ)‖))

/-- Tail union bound for `ckksLayerNormDecodeErrorGame`: collapses to `0` at `m = 0`, charges only
the `2 * r + 1` active relinearization-key levels, charges mean-centering rotation keys when
`1 < m`, and charges RMSNorm rotation keys only when `1 < m` and `r ≠ 0`. -/
theorem succProbability_ckksLayerNormDecodeErrorGame_le {m r ℓ : ℕ} (P : LeveledParams m)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (2 * r + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotMeanErrLaw rotRmsErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (s ε : ℝ) (x : Fin (2 ^ m / 2) → ℝ) {B c_lo M_b E_in ε_out : ℝ}
    (hs : m ≠ 0 → 0 < s) (hx : ∀ j, |x j| ≤ B)
    (hvar : m ≠ 0 → r = 0 → 0 < (∑ i : Fin (2 ^ m / 2),
      (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε)
    (hc_lo : m ≠ 0 → r ≠ 0 → 0 < c_lo)
    (hlo : m ≠ 0 → r ≠ 0 → c_lo ≤ s * ((∑ i : Fin (2 ^ m / 2),
      (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε))
    (hs2 : m ≠ 0 → r ≠ 0 → s * ((∑ i : Fin (2 ^ m / 2),
      (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) ≤ 2)
    (hM_b : m ≠ 0 → r ≠ 0 → |s * ((∑ i : Fin (2 ^ m / 2),
      (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) - 1| ≤
      M_b)
    (hnowrap : m ≠ 0 →
      P.Δ ℓ * ((2 * B) * (Real.sqrt s * (if r = 0 then 1 else (Real.sqrt c_lo)⁻¹))) +
        ckksLayerNormErr P r ℓ s B c_lo M_b (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j,
      ckksLayerNormErr P r ℓ s B c_lo M_b (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        |layerNorm ε x j| *
          |s * ((∑ i : Fin (2 ^ m / 2),
            (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) -
            1| ^ (2 ^ r) ≤ ε_out)
    (δ_s δ_in δ_rotM δ_rotR : ℝ≥0) (δ_rlk : Fin (2 * r + 1) → ℝ≥0)
    (hsec : m ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in)
    (hrlk : m ≠ 0 → ∀ k,
      (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk k)
    (hrotM : 1 < m →
      rotMeanErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rotM)
    (hrotR : 1 < m → r ≠ 0 →
      rotRmsErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rotR) :
    (ckksLayerNormDecodeErrorGame P r ℓ secretLaw inErrLaw rlkErrLaw rotMeanErrLaw rotRmsErrLaw
      s ε x ε_out).succProbability ≤
      if m = 0 then 0
      else
        δ_s + δ_in +
          ∑ k : Fin (2 * r + 1),
            (P.ksLen (if k.val = 0 then ℓ + 1
              else if k.val = 1 then ℓ + 2
              else if k.val < 2 * r then ℓ + 2 + k.val
              else ℓ + 2 * r + 3) : ℝ≥0) * δ_rlk k +
          ((m - 1 : ℕ) : ℝ≥0) * (P.ksLen (ℓ + 2 * r + 4) : ℝ≥0) * δ_rotM +
          if r ≠ 0 then ((m - 1 : ℕ) : ℝ≥0) * (P.ksLen (ℓ + 2 * r + 2) : ℝ≥0) * δ_rotR
          else 0 := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hm0 : m = 0
  · simp [ckksLayerNormDecodeErrorGame, hm0]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let _ : NeZero (P.q (ℓ + 2 * r + 2)) := ⟨(P.q_pos _).ne'⟩
    let _ : NeZero (P.q (ℓ + 2 * r + 4)) := ⟨(P.q_pos _).ne'⟩
    unfold ckksLayerNormDecodeErrorGame
    rw [dite_eq_right hm0, ite_eq_right hm0]
    simp only [Bind.bind, Pure.pure]
    refine (toOuterMeasure_sparseRelin_bind_le P _ secretLaw rlkErrLaw {true} _ δ_s
      (((m - 1 : ℕ) : ℝ≥0) * (P.ksLen (ℓ + 2 * r + 4) : ℝ≥0) * δ_rotM +
        ((if decide (r ≠ 0) then ((m - 1 : ℕ) : ℝ≥0) * (P.ksLen (ℓ + 2 * r + 2) : ℝ≥0) * δ_rotR
          else 0) + δ_in)) δ_rlk (hsec hm0) (hrlk hm0)
      (fun _ _ _ h => by
        simp only [fun rotM rotR ct_x =>
          ckksLayerNorm_congr_rlk P r ℓ rotM rotR s ε ct_x (rmsRelin_level_eq P r ℓ h)])
      ?_).trans_eq ?_
    · intro s_key rlk hkeys
      refine (toOuterMeasure_powFiveRot_bind_le (lvl := ℓ + 2 * r + 4) P true s_key rotMeanErrLaw
        {true} δ_rotM ((if decide (r ≠ 0) then ((m - 1 : ℕ) : ℝ≥0) * (P.ksLen (ℓ + 2 * r + 2) : ℝ≥0)
          * δ_rotR else 0) + δ_in) (fun hm1 _ => hrotM hm1) _
        fun rotM e_rotM hrotM_ok he_rotM_ok => ?_).trans_eq (by simp only [↓reduceIte])
      refine toOuterMeasure_powFiveRot_bind_le (lvl := ℓ + 2 * r + 2) P (decide (r ≠ 0)) s_key
        rotRmsErrLaw {true} δ_rotR δ_in (fun hm1 hr => hrotR hm1 (of_decide_eq_true hr)) _
        fun rotR e_rotR hrotR_ok he_rotR_ok => by
          convert toOuterMeasure_enc_no_err_le (ℓ_top := ℓ + 2 * r + 4) hm P s_key inErrLaw
            (ckksLayerNorm P rlk r ℓ rotM rotR s ε) x (layerNorm ε x) (hin hm0) fun a e_in j hE =>
            (decrypt_ckksLayerNorm_error_le P hkeys rotM e_rotM (hrotM_ok rfl) (he_rotM_ok rfl)
              rotR e_rotR (fun hr => hrotR_ok (decide_eq_true hr))
              (fun hr => he_rotR_ok (decide_eq_true hr)) s ε _ _ x (hs hm0) hx (hvar hm0)
              (hc_lo hm0) (hlo hm0) (hs2 hm0) (hM_b hm0) (phase_encrypt _ _ _ _) hE (hnowrap hm0)
              j).trans (hbudget j)
    · simp only [decide_eq_true_eq, ENNReal.coe_add]
      ac_rfl

/-- Independent sub-Gaussian specialization of `succProbability_ckksLayerNormDecodeErrorGame_le`
(no positivity guard on variance proxies `σ_* : ℝ≥0`). -/
theorem succProbability_ckksLayerNormDecodeErrorGame_le_of_subgaussian {m r ℓ B_in : ℕ}
    (P : LeveledParams m) {Ω_s Ω_in Ω_rlk Ω_m Ω_r : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [Finite Ω_m] [MeasurableSpace Ω_m] [MeasurableSingletonClass Ω_m]
    [Finite Ω_r] [MeasurableSpace Ω_r] [MeasurableSingletonClass Ω_r]
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (2 * r + 1) → Fin (2 ^ m) → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (val_m : Ω_m → ℤ) (μ_m : Fin (2 ^ m) → PMF Ω_m) (σ_m : ℝ≥0)
    (val_r : Ω_r → ℤ) (μ_r : Fin (2 ^ m) → PMF Ω_r) (σ_r : ℝ≥0)
    (s ε : ℝ) (x : Fin (2 ^ m / 2) → ℝ) {B c_lo M_b ε_out : ℝ}
    (hs : m ≠ 0 → 0 < s) (hx : ∀ j, |x j| ≤ B)
    (hvar : m ≠ 0 → r = 0 → 0 < (∑ i : Fin (2 ^ m / 2),
      (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε)
    (hc_lo : m ≠ 0 → r ≠ 0 → 0 < c_lo)
    (hlo : m ≠ 0 → r ≠ 0 → c_lo ≤ s * ((∑ i : Fin (2 ^ m / 2),
      (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε))
    (hs2 : m ≠ 0 → r ≠ 0 → s * ((∑ i : Fin (2 ^ m / 2),
      (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) ≤ 2)
    (hM_b : m ≠ 0 → r ≠ 0 → |s * ((∑ i : Fin (2 ^ m / 2),
      (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) - 1| ≤
      M_b)
    (hnowrap : m ≠ 0 →
      P.Δ ℓ * ((2 * B) * (Real.sqrt s * (if r = 0 then 1 else (Real.sqrt c_lo)⁻¹))) +
        ckksLayerNormErr P r ℓ s B c_lo M_b
          (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j,
      ckksLayerNormErr P r ℓ s B c_lo M_b
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ +
        |layerNorm ε x j| *
          |s * ((∑ i : Fin (2 ^ m / 2),
            (x i - (∑ k : Fin (2 ^ m / 2), x k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) -
            1| ^ (2 ^ r) ≤ ε_out)
    (hsub_s : m ≠ 0 → ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : m ≠ 0 → ∀ i,
      HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : m ≠ 0 → ∀ k i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure)
    (hsub_m : 1 < m → ∀ i, HasSubgaussianMGF (fun y => (val_m y : ℝ)) (σ_m ^ 2) (μ_m i).toMeasure)
    (hsub_r : 1 < m → r ≠ 0 → ∀ i,
      HasSubgaussianMGF (fun y => (val_r y : ℝ)) (σ_r ^ 2) (μ_r i).toMeasure) :
    (ckksLayerNormDecodeErrorGame P r ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      ((Probability.PMF.pi μ_m).map fun ω => Negacyclic.ofCoeffs fun i => val_m (ω i))
      ((Probability.PMF.pi μ_r).map fun ω => Negacyclic.ofCoeffs fun i => val_r (ω i))
      s ε x ε_out).succProbability ≤
      if m = 0 then 0
      else
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        ((∑ k : Fin (2 * r + 1),
            P.ksLen (if k.val = 0 then ℓ + 1
              else if k.val = 1 then ℓ + 2
              else if k.val < 2 * r then ℓ + 2 + k.val
              else ℓ + 2 * r + 3)) * 2 ^ m : ℕ) *
          Real.toNNReal (2 *
            Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) +
        ((m - 1) * P.ksLen (ℓ + 2 * r + 4) * 2 ^ m : ℕ) *
          Real.toNNReal (2 *
            Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_m : ℝ) ^ 2))) +
        if r ≠ 0 then
          ((m - 1) * P.ksLen (ℓ + 2 * r + 2) * 2 ^ m : ℕ) *
            Real.toNNReal (2 *
              Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_r : ℝ) ^ 2)))
        else 0 := by
  refine (succProbability_ckksLayerNormDecodeErrorGame_le P _ _ _ _ _ s ε x hs hx hvar hc_lo hlo
    hs2 hM_b hnowrap hbudget _ _ _ _ _
    (fun hm => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound (hsub_s hm))
    (fun hm => toOuterMeasure_embed_poly_le μ_in val_in σ_in (hsub_in hm))
    (fun hm k =>
      toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk k) σ_rlk P.kskBound (hsub_rlk hm k))
    (fun hm => toOuterMeasure_polyOfCoeffLaw_mul_le val_m μ_m σ_m P.kskBound (hsub_m hm))
    (fun hm hr => toOuterMeasure_polyOfCoeffLaw_mul_le val_r μ_r σ_r P.kskBound (hsub_r hm hr))
    ).trans_eq ?_
  by_cases hm0 : m = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksLayerNormDecodeErrorGame` (valid for all
`r : ℕ`, including `r = 0`). Derives `1 ≤ m` from target slot `j₀`. -/
theorem succProbability_ckksLayerNormDecodeErrorGame_shift_eq_one {m r ℓ : ℕ} (P : LeveledParams m)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (2 * r + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotMeanErrLaw rotRmsErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (s ε : ℝ) (x : Fin (2 ^ m / 2) → ℝ) (shift : Negacyclic ℤ (2 ^ m)) (j₀ : Fin (2 ^ m / 2))
    {B c_lo M_b E_in ε_out : ℝ}
    (hs : 0 < s)
    (hreal : ∀ j, (embedInt (pow_ne_zero m two_ne_zero) shift j).im = 0)
    (hx' : ∀ j, |x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re /
      P.Δ (ℓ + 2 * r + 4)| ≤ B)
    (hvar' : r = 0 →
      let x' : Fin (2 ^ m / 2) → ℝ := fun j =>
        x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 2 * r + 4)
      0 < (∑ i : Fin (2 ^ m / 2),
        (x' i - (∑ k : Fin (2 ^ m / 2), x' k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε)
    (hc_lo : r ≠ 0 → 0 < c_lo)
    (hlo' : r ≠ 0 →
      let x' : Fin (2 ^ m / 2) → ℝ := fun j =>
        x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 2 * r + 4)
      c_lo ≤ s * ((∑ i : Fin (2 ^ m / 2),
        (x' i - (∑ k : Fin (2 ^ m / 2), x' k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε))
    (hs2' : r ≠ 0 →
      let x' : Fin (2 ^ m / 2) → ℝ := fun j =>
        x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 2 * r + 4)
      s * ((∑ i : Fin (2 ^ m / 2),
        (x' i - (∑ k : Fin (2 ^ m / 2), x' k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) ≤ 2)
    (hM_b' : r ≠ 0 →
      let x' : Fin (2 ^ m / 2) → ℝ := fun j =>
        x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 2 * r + 4)
      |s * ((∑ i : Fin (2 ^ m / 2),
        (x' i - (∑ k : Fin (2 ^ m / 2), x' k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) - 1| ≤
        M_b)
    (hnowrap : P.Δ ℓ * ((2 * B) * (Real.sqrt s * (if r = 0 then 1 else (Real.sqrt c_lo)⁻¹))) +
      ckksLayerNormErr P r ℓ s B c_lo M_b (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hdev :
      let x' : Fin (2 ^ m / 2) → ℝ := fun j =>
        x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 2 * r + 4)
      ε_out + (ckksLayerNormErr P r ℓ s B c_lo M_b (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        |layerNorm ε x' j₀| *
          |s * ((∑ i : Fin (2 ^ m / 2),
            (x' i - (∑ k : Fin (2 ^ m / 2), x' k) / (2 ^ m / 2 : ℕ)) ^ 2) / (2 ^ m / 2 : ℕ) + ε) -
            1| ^ (2 ^ r)) < |layerNorm ε x' j₀ - layerNorm ε x j₀|)
    (hsec : ∀ s_key ∈ secretLaw.support, ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (hin : ∀ e ∈ inErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (hrlk : ∀ k, ∀ e ∈ (rlkErrLaw k).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ))
    (hrotM : 1 < m → ∀ e ∈ rotMeanErrLaw.support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ))
    (hrotR : 1 < m → r ≠ 0 →
      ∀ e ∈ rotRmsErrLaw.support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)) :
    (ckksLayerNormDecodeErrorGame P r ℓ secretLaw (inErrLaw.map (· + shift)) rlkErrLaw
      rotMeanErrLaw rotRmsErrLaw s ε x ε_out).succProbability = 1 := by
  have hm : 1 ≤ m := one_le_of_fin_half j₀
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  set x' : Fin (2 ^ m / 2) → ℝ := fun j =>
    x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 2 * r + 4)
  let _ : NeZero (P.q (ℓ + 2 * r + 2)) := ⟨(P.q_pos _).ne'⟩
  let _ : NeZero (P.q (ℓ + 2 * r + 4)) := ⟨(P.q_pos _).ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksLayerNormDecodeErrorGame
  rw [dite_eq_right hm0]
  simp only [Bind.bind, Pure.pure]
  refine (toOuterMeasure_sparseRelin_bind_le P _ secretLaw rlkErrLaw {false} _ 0 0 (fun _ => 0)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hsec)
    (fun k => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrlk k))
    (fun _ _ _ h => by
      simp only [fun rotM rotR ct_x =>
        ckksLayerNorm_congr_rlk P r ℓ rotM rotR s ε ct_x (rmsRelin_level_eq P r ℓ h)]) ?_).trans_eq
    ?_
  · intro s_key rlk hkeys
    refine (toOuterMeasure_powFiveRot_bind_le (lvl := ℓ + 2 * r + 4) P true s_key rotMeanErrLaw
      {false} 0 0 (fun hm1 _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrotM hm1)) _
      ?_).trans_eq (by simp)
    intro rotM e_rotM hrotM_ok he_rotM_ok
    refine (toOuterMeasure_powFiveRot_bind_le (lvl := ℓ + 2 * r + 2) P (decide (r ≠ 0)) s_key
      rotRmsErrLaw {false} 0 0
      (fun hm1 hr =>
        ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrotR hm1 (of_decide_eq_true hr)))
      _ ?_).trans_eq (by simp)
    intro rotR e_rotR hrotR_ok he_rotR_ok
    convert toOuterMeasure_enc_shift_zero (ℓ_top := ℓ + 2 * r + 4) hm P s_key inErrLaw shift
      (ckksLayerNorm P rlk r ℓ rotM rotR s ε) x (layerNorm ε x) (layerNorm ε x') j₀ hreal hin
      (fun a e_in hE' =>
        decrypt_ckksLayerNorm_error_le P hkeys rotM e_rotM (hrotM_ok rfl) (he_rotM_ok rfl)
          rotR e_rotR (fun hr => hrotR_ok (decide_eq_true hr))
          (fun hr => he_rotR_ok (decide_eq_true hr)) s ε _ _ x' hs hx' hvar' hc_lo hlo' hs2'
          hM_b' (phase_encrypt _ _ _ _) hE' hnowrap j₀)
      hdev
  · simp

/-! ### 4. Universal `m = 0` Boundary Witness -/

-- Empty-slot `m = 0` boundary: exact `= 0` over arbitrary parameters and noise laws.
private example (P₀ : LeveledParams 0) (r ℓ : ℕ)
    (sLaw₀ eLaw₀ : PMF (Negacyclic ℤ (2 ^ 0)))
    (rlkLaw₀ : Fin (2 * r + 1) → PMF (Negacyclic ℤ (2 ^ 0)))
    (rotM₀ rotR₀ : PMF (Negacyclic ℤ (2 ^ 0))) (s ε : ℝ) (x₀ : Fin (2 ^ 0 / 2) → ℝ) (ε_out : ℝ) :
    (ckksRmsNormDecodeErrorGame P₀ r ℓ sLaw₀ eLaw₀ rlkLaw₀ rotR₀ s ε x₀ ε_out).succProbability = 0 ∧
    (ckksLayerNormDecodeErrorGame P₀ r ℓ sLaw₀ eLaw₀ rlkLaw₀ rotM₀ rotR₀ s ε x₀
      ε_out).succProbability = 0 := by
  have hm0 {Q : Prop} : 0 ≠ 0 → Q := fun h => absurd rfl h
  exact ⟨le_antisymm (by
    simpa only [↓reduceIte] using succProbability_ckksRmsNormDecodeErrorGame_le P₀ sLaw₀ eLaw₀
      rlkLaw₀ rotR₀ s ε x₀ (B := 0) (c_lo := 0) (M_b := 0) (E_in := 0) (ε_out := ε_out) hm0
      (fun j => j.elim0) (fun h _ => hm0 h) (fun h _ => hm0 h) (fun h _ => hm0 h)
      (fun h _ => hm0 h) (fun h _ => hm0 h) hm0 (fun j => j.elim0) 0 0 0 (fun _ => 0)
      hm0 hm0 (fun h _ => hm0 h) (fun h _ => absurd h (by decide))) zero_le,
    le_antisymm (by
    simpa only [↓reduceIte] using succProbability_ckksLayerNormDecodeErrorGame_le P₀ sLaw₀ eLaw₀
      rlkLaw₀ rotM₀ rotR₀ s ε x₀ (B := 0) (c_lo := 0) (M_b := 0) (E_in := 0) (ε_out := ε_out) hm0
      (fun j => j.elim0) (fun h _ => hm0 h) (fun h _ => hm0 h) (fun h _ => hm0 h)
      (fun h _ => hm0 h) (fun h _ => hm0 h) hm0 (fun j => j.elim0) 0 0 0 0 (fun _ => 0)
      hm0 hm0 (fun h _ => hm0 h) (fun h => absurd h (by decide))
      (fun h _ => absurd h (by decide))) zero_le⟩

-- Relinearization-key isolation witness (`r = 2` exercises all four schedule branches and both
-- separated internal gap levels `3` and `6`, plus `r = 0`), active `IsKSK` support at `1` and `4`,
-- and direct definitional coupling to `ckksRmsNormDecodeErrorGame` and
-- `ckksLayerNormDecodeErrorGame`.
open Classical in
private example {m : ℕ} (hm0 : m ≠ 0) (P : LeveledParams m) (r ℓ : ℕ)
    (s_key : Negacyclic ℤ (2 ^ m))
    (secretLaw inErrLaw rotMeanErrLaw rotRmsErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (2 * r + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErr2 : Fin (2 * 2 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErr0 : Fin (2 * 0 + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (s ε : ℝ) (x : Fin (2 ^ m / 2) → ℝ) (ε_out : ℝ) :
    let rlkLaw (r' ℓ' : ℕ) (sk : Negacyclic ℤ (2 ^ m))
        (err : Fin (2 * r' + 1) → PMF (Negacyclic ℤ (2 ^ m))) :=
      ckksSparseRelinKeyLaw P
        (fun k : Fin (2 * r' + 1) =>
          if k.val = 0 then ℓ' + 1
          else if k.val = 1 then ℓ' + 2
          else if k.val < 2 * r' then ℓ' + 2 + k.val
          else ℓ' + 2 * r' + 3)
        sk err
    (∀ k ∈ ({0, 3, 6, 8} : Set ℕ),
      (rlkLaw 2 0 s_key rlkErr2).map (fun rlk => rlk k) = PMF.pure ⟨fun _ => ⟨0, 0⟩⟩) ∧
    (∀ k ∈ ({0, 2, 3} : Set ℕ),
      (rlkLaw 0 0 s_key rlkErr0).map (fun rlk => rlk k) = PMF.pure ⟨fun _ => ⟨0, 0⟩⟩) ∧
    (∀ rlk ∈ (rlkLaw 2 0 s_key rlkErr2).support,
      let _ : NeZero (P.q 1) := ⟨(P.q_pos 1).ne'⟩
      let _ : NeZero (P.q 4) := ⟨(P.q_pos 4).ne'⟩
      (∃ e, IsKSK P.b (castPoly s_key) ((castPoly s_key) ^ 2) (rlk 1) e ∧
        ∀ j, e j ∈ (rlkErr2 ⟨0, by decide⟩).support) ∧
      (∃ e, IsKSK P.b (castPoly s_key) ((castPoly s_key) ^ 2) (rlk 4) e ∧
        ∀ j, e j ∈ (rlkErr2 ⟨2, by decide⟩).support)) ∧
    (let hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
     let ℓ_rot := ℓ + 2 * r + 2
     let ℓ_top := ℓ + 2 * r + 3
     let _ : NeZero (P.q ℓ_rot) := ⟨(P.q_pos ℓ_rot).ne'⟩
     let _ : NeZero (P.q ℓ_top) := ⟨(P.q_pos ℓ_top).ne'⟩
     ckksRmsNormDecodeErrorGame P r ℓ secretLaw inErrLaw rlkErrLaw rotRmsErrLaw s ε x ε_out =
       do
         let s_key ← secretLaw
         let rlk ← rlkLaw r ℓ s_key rlkErrLaw
         let rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q ℓ_rot) (P.ksLen ℓ_rot) ←
           if decide (r ≠ 0) then
             Probability.PMF.pi fun i : Fin (m - 1) =>
               let sk : Negacyclic (ZMod (P.q ℓ_rot)) (2 ^ m) := castPoly s_key
               kskLaw (P.ksLen ℓ_rot) P.b (rotRmsErrLaw.map (castPoly (q := P.q ℓ_rot))) sk
                 (galoisAutomorph (Nat.powMod 5 (2 ^ i.val) (2 * 2 ^ m))
                   (odd_powMod_five m (2 ^ i.val)) sk)
           else
             PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
         let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q ℓ_top)) (2 ^ m))
         let e_in ← inErrLaw
         let ct_x := encrypt (castPoly (q := P.q ℓ_top) s_key) a
           (encode hm (P.Δ ℓ_top) (fun j => (x j : ℂ))) e_in
         let ct_out := ckksRmsNorm P rlk r ℓ rotKeys s ε ct_x
         pure (decide (∃ j : Fin (2 ^ m / 2),
           ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
             (castPoly (q := P.q ℓ) s_key) ct_out j - (rmsNorm ε x j : ℂ)‖))) ∧
    (let hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
     let ℓ_rms := ℓ + 2 * r + 2
     let ℓ_top := ℓ + 2 * r + 4
     let _ : NeZero (P.q ℓ_rms) := ⟨(P.q_pos ℓ_rms).ne'⟩
     let _ : NeZero (P.q ℓ_top) := ⟨(P.q_pos ℓ_top).ne'⟩
     ckksLayerNormDecodeErrorGame P r ℓ secretLaw inErrLaw rlkErrLaw rotMeanErrLaw rotRmsErrLaw
         s ε x ε_out =
       do
         let s_key ← secretLaw
         let rlk ← rlkLaw r ℓ s_key rlkErrLaw
         let rotKeysMean : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q ℓ_top) (P.ksLen ℓ_top) ←
           Probability.PMF.pi fun i : Fin (m - 1) =>
             let sk : Negacyclic (ZMod (P.q ℓ_top)) (2 ^ m) := castPoly s_key
             kskLaw (P.ksLen ℓ_top) P.b (rotMeanErrLaw.map (castPoly (q := P.q ℓ_top))) sk
               (galoisAutomorph (Nat.powMod 5 (2 ^ i.val) (2 * 2 ^ m))
                 (odd_powMod_five m (2 ^ i.val)) sk)
         let rotKeysRms : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q ℓ_rms) (P.ksLen ℓ_rms) ←
           if decide (r ≠ 0) then
             Probability.PMF.pi fun i : Fin (m - 1) =>
               let sk : Negacyclic (ZMod (P.q ℓ_rms)) (2 ^ m) := castPoly s_key
               kskLaw (P.ksLen ℓ_rms) P.b (rotRmsErrLaw.map (castPoly (q := P.q ℓ_rms))) sk
                 (galoisAutomorph (Nat.powMod 5 (2 ^ i.val) (2 * 2 ^ m))
                   (odd_powMod_five m (2 ^ i.val)) sk)
           else
             PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
         let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q ℓ_top)) (2 ^ m))
         let e_in ← inErrLaw
         let ct_x := encrypt (castPoly (q := P.q ℓ_top) s_key) a
           (encode hm (P.Δ ℓ_top) (fun j => (x j : ℂ))) e_in
         let ct_out := ckksLayerNorm P rlk r ℓ rotKeysMean rotKeysRms s ε ct_x
         pure (decide (∃ j : Fin (2 ^ m / 2),
           ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
             (castPoly (q := P.q ℓ) s_key) ct_out j - (layerNorm ε x j : ℂ)‖))) := by
  intro rlkLaw
  have hinj : Function.Injective (fun k : Fin (2 * 2 + 1) =>
      if k.val = 0 then 0 + 1 else if k.val = 1 then 0 + 2
      else if k.val < 2 * 2 then 0 + 2 + k.val else 0 + 2 * 2 + 3) := by
    intro a b h
    dsimp only at h
    apply Fin.ext
    split_ifs at h <;> omega
  refine ⟨?_, ?_, fun rlk hmem => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro k (rfl | rfl | rfl | rfl) <;>
      exact ckksSparseRelinKeyLaw_map_off_schedule P _ s_key rlkErr2 _ fun ⟨v, hv⟩ => by
        dsimp only
        split_ifs <;> omega
  · rintro k (rfl | rfl | rfl) <;>
      exact ckksSparseRelinKeyLaw_map_off_schedule P _ s_key rlkErr0 _ fun ⟨v, hv⟩ => by
        dsimp only
        split_ifs <;> omega
  · exact exists_isKSK_of_mem_support_ckksSparseRelinKeyLaw P hinj s_key rlkErr2 hmem
      ⟨0, by decide⟩
  · exact exists_isKSK_of_mem_support_ckksSparseRelinKeyLaw P hinj s_key rlkErr2 hmem
      ⟨2, by decide⟩
  · simp only [ckksRmsNormDecodeErrorGame, hm0, ↓reduceDIte, rlkLaw]
  · simp only [ckksLayerNormDecodeErrorGame, hm0, ↓reduceDIte, rlkLaw]

end Cslib.Crypto.RLWE.CKKS
