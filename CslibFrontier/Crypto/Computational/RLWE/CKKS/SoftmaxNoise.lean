/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Softmax
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval

/-!
# Probabilistic Decoding-Error Game for Leveled CKKS Softmax

Probabilistic approximate decoding-error game, tail union bound, independent sub-Gaussian
specialization, and exact `= 1` polynomial input-noise-shift sharpness for leveled homomorphic
CKKS softmax (`ckksSoftmax`) on top of `CslibFrontier.Crypto.Computational.RLWE.CKKS.Softmax`
(background: [CheonKimKimSong2017], [Hoeffding1963], [Vershynin2018]):

1. **Decoding-error game** (`ckksSoftmaxDecodeErrorGame`): samples the secret `s_key`, the exact
   contiguous active relinearization-key window `[ℓ + 1, ℓ + 1 + r_inv + r_exp]` of width
   `r_inv + r_exp + 1` via `ckksWindowRelinKeyLaw` (outer `mulRescale` at `ℓ + 1`, `ckksInv` at
   `ℓ + 2, ..., ℓ + 1 + r_inv`, and `ckksExp` at `ℓ + 1 + r_inv + 1, ..., ℓ + 1 + r_inv + r_exp`,
   skipping the unread top level `ℓ + 1 + r_inv + r_exp + 1`), conditional rotation keys on
   `Fin (m - 1)` at level `ℓ + 1 + r_inv` only when `r_inv ≠ 0` (via `Probability.PMF.pi` and
   `kskLaw`, returning the all-zero key family when `r_inv = 0`), a uniform fresh mask `a`, and an
   integer input error `e_in` at level `ℓ + 1 + r_inv + r_exp + 1`; encrypts the encoded real logit
   vector `x`, evaluates `ckksSoftmax`, and returns `true` iff some slot `j : Fin (2 ^ m / 2)`
   exceeds `ε_out` from `Cslib.ForMathlib.softmax x j`.
2. **Union bound and sub-Gaussian specialization** (`succProbability_ckksSoftmaxDecodeErrorGame_le`,
   `succProbability_ckksSoftmaxDecodeErrorGame_le_of_subgaussian`): composes
   `toOuterMeasure_relinWindow_bind_le`, `toOuterMeasure_powFiveRot_bind_le`, and
   `toOuterMeasure_enc_no_err_le` with `decrypt_ckksSoftmax_error_le`, then specializes to
   independent coordinate-product sub-Gaussian laws via `toOuterMeasure_polyOfCoeffLaw_mul_le` and
   `toOuterMeasure_embed_poly_le`.
3. **Exact `= 1` polynomial noise-shift sharpness**
   (`succProbability_ckksSoftmaxDecodeErrorGame_shift_eq_one`): shifts `inErrLaw` by a polynomial
   `shift : Negacyclic ℤ (2 ^ m)` with real canonical embedding via `toOuterMeasure_enc_shift_zero`
   and `ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp`, forcing failure probability `1` whenever
   some slot `j₀` (entailing `1 ≤ m`) moves `softmax x j₀` beyond the combined decoding and
   approximation envelope.

## Scope

* All bounds feed deterministic entrywise `ℓ_∞` tail events into the worst-case canonical-embedding
  envelope `decrypt_ckksSoftmax_error_le`, reusing `toOuterMeasure_powFiveRot_bind_le`,
  `toOuterMeasure_enc_no_err_le`, and `toOuterMeasure_enc_shift_zero` from `CKKS.RelinWindowNoise`.
  Concrete `m = 2`, `r_inv = 0`, and `m = 1` witnesses live in
  module `CslibFrontierTests.Crypto.CKKS`; the universal `m = 0` boundary stays local below.
* Because `Fin (2 ^ 0 / 2)` is empty, `ckksSoftmaxDecodeErrorGame` needs no outer `if m = 0` branch
  (the `∃ j` predicate is vacuously `false`, so the success probability is `0` at `m = 0`), and no
  `if m ≤ 1` branch is used for rotation keys (`Fin (m - 1)` is already empty for `m ≤ 1`, so
  `Probability.PMF.pi` is a point mass charging `0`). The rotation-key tail premise is guarded by
  `1 < m → r_inv ≠ 0 →`, the denominator-radius premise `hM_y` by `m ≠ 0 → r_inv ≠ 0 →`, and the
  remaining secret/input/RLK/no-wrap premises by `m ≠ 0 →` (while `hx`, `hlow`, and `hbudget` are
  already vacuously satisfied at `m = 0`).
* Sub-Gaussian theorems impose no positivity guard on variance proxies `σ_* : ℝ≥0`. At `σ = 0`,
  Lean's division yields the valid trivial per-coordinate tail `2 * exp 0 = 2`.
* Variance-based noise propagation, optimal shift selection, computational security reductions, and
  circular security are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksSoftmaxDecodeErrorGame`: probabilistic approximate decoding-error
  game for leveled homomorphic CKKS softmax (`ckksSoftmax`).

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSoftmaxDecodeErrorGame_le`: tail union bound over
  secret, input error, active relinearization keys, and conditional rotation keys.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSoftmaxDecodeErrorGame_le_of_subgaussian`:
  independent coordinate-product sub-Gaussian specialization.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSoftmaxDecodeErrorGame_shift_eq_one`: exact `= 1`
  failure probability under a real-embedded integer input-noise shift.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS 10624,
  pp. 409--437, Springer, 2017 (background on leveled approximate CKKS arithmetic and rescaling).
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open Cslib.ForMathlib (softmax)
open scoped NNReal ENNReal

/-! ### 1. Decoding-Error Game -/

/-- Probabilistic approximate decoding-error game for `ckksSoftmax`: samples `s_key`, the
`r_inv + r_exp + 1` active relinearization keys at levels `ℓ + 1, ..., ℓ + 1 + r_inv + r_exp` via
`ckksWindowRelinKeyLaw`, conditional power-of-5 rotation keys on `Fin (m - 1)` at level
`ℓ + 1 + r_inv` when `r_inv ≠ 0`, a uniform fresh mask `a`, and an integer input error `e_in` at
level `ℓ + 1 + r_inv + r_exp + 1`; encrypts the encoded logit vector `x`, evaluates `ckksSoftmax`,
and returns `true` iff some slot exceeds `ε_out` from `softmax x j`. -/
@[expose] noncomputable def ckksSoftmaxDecodeErrorGame {m : ℕ} (P : LeveledParams m)
    (r_exp r_inv ℓ : ℕ) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (r_inv + r_exp + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (c : ℝ) (x : Fin (2 ^ m / 2) → ℝ) (ε_out : ℝ) : Game :=
  let ℓ_sum := ℓ + 1 + r_inv
  let ℓ_top := ℓ + 1 + r_inv + r_exp + 1
  let _ : NeZero (P.q ℓ_sum) := ⟨(P.q_pos ℓ_sum).ne'⟩
  let _ : NeZero (P.q ℓ_top) := ⟨(P.q_pos ℓ_top).ne'⟩
  let m_x : Negacyclic ℤ (2 ^ m) :=
    if hm : 1 ≤ m then encode hm (P.Δ ℓ_top) (fun j => (x j : ℂ)) else 0
  do
    let s_key ← secretLaw
    let rlk ← ckksWindowRelinKeyLaw P ℓ (r_inv + r_exp) s_key rlkErrLaw
    let rotKeys : Fin (m - 1) → KeySwitchKey (2 ^ m) (P.q ℓ_sum) (P.ksLen ℓ_sum) ←
      if r_inv ≠ 0 then
        Probability.PMF.pi fun r : Fin (m - 1) =>
          let sk : Negacyclic (ZMod (P.q ℓ_sum)) (2 ^ m) := castPoly s_key
          kskLaw (P.ksLen ℓ_sum) P.b (rotErrLaw.map (castPoly (q := P.q ℓ_sum))) sk
            (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
              (odd_powMod_five m (2 ^ r.val)) sk)
      else
        PMF.pure fun _ => ⟨fun _ => ⟨0, 0⟩⟩
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q ℓ_top)) (2 ^ m))
    let e_in ← inErrLaw
    let ct_x := encrypt (castPoly (q := P.q ℓ_top) s_key) a m_x e_in
    let ct_out := ckksSoftmax P rlk r_exp r_inv ℓ rotKeys c ct_x
    pure (@decide (∃ j : Fin (2 ^ m / 2),
      ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
        (castPoly (q := P.q ℓ) s_key) ct_out j - (softmax x j : ℂ)‖)
      (Classical.propDecidable _))

/-! ### 2. Tail Union Bound, Sub-Gaussian Specialization, and Shift Sharpness -/

/-- Tail union bound on `ckksSoftmaxDecodeErrorGame`. Collapses to `0` at `m = 0`; charges `δ_s`,
`δ_in`, the `r_inv + r_exp + 1` active relinearization-key levels, and (only when `r_inv ≠ 0`) the
`m - 1` rotation keys at level `ℓ + 1 + r_inv` (guarding `hrot` on `1 < m → r_inv ≠ 0 →`). -/
theorem succProbability_ckksSoftmaxDecodeErrorGame_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (r_inv + r_exp + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (c : ℝ) (x : Fin (2 ^ m / 2) → ℝ) {B M_y E_in ε_out : ℝ}
    (hx : ∀ i, |x i - c| ≤ B)
    (hlow : ∀ i, -(2 ^ r_exp : ℝ) ≤ x i - c)
    (hM_y : m ≠ 0 → r_inv ≠ 0 → |1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)| ≤ M_y)
    (hnowrap : m ≠ 0 → P.Δ ℓ * (Real.exp B * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) +
      ckksSoftmaxErr P r_exp r_inv ℓ B M_y (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j : Fin (2 ^ m / 2),
      ckksSoftmaxErr P r_exp r_inv ℓ B M_y (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        expApprox r_exp (x j - c) *
          (|1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)| ^ (2 ^ r_inv) /
            ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)) +
        (∑ i : Fin (2 ^ m / 2), ((x i - c) ^ 2 / 2 ^ r_exp) * Real.exp (x i - c)) /
          ∑ i : Fin (2 ^ m / 2), Real.exp (x i - c) ≤ ε_out)
    (δ_s δ_in δ_rot : ℝ≥0) (δ_rlk : Fin (r_inv + r_exp + 1) → ℝ≥0)
    (hs : m ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in)
    (hrlk : m ≠ 0 → ∀ k,
      (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk k)
    (hrot : 1 < m → r_inv ≠ 0 →
      rotErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rot) :
    (ckksSoftmaxDecodeErrorGame P r_exp r_inv ℓ secretLaw inErrLaw rlkErrLaw rotErrLaw c x
      ε_out).succProbability ≤
      if m = 0 then 0
      else
        δ_s + δ_in +
          ∑ k : Fin (r_inv + r_exp + 1), (P.ksLen (ℓ + 1 + k.val) : ℝ≥0) * δ_rlk k +
          if r_inv ≠ 0 then ((m - 1 : ℕ) : ℝ≥0) * (P.ksLen (ℓ + 1 + r_inv) : ℝ≥0) * δ_rot
          else 0 := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  unfold ckksSoftmaxDecodeErrorGame
  by_cases hm0 : m = 0
  · subst hm0
    have hfalse : ∀ p : Fin (2 ^ 0 / 2) → Prop, ¬ ∃ j : Fin (2 ^ 0 / 2), p j :=
      fun _ ⟨j, _⟩ => Fin.elim0 j
    dsimp only
    simp only [hfalse, decide_false, ↓reduceIte, Bind.bind, Pure.pure, PMF.bind_const, ite_self,
      PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, Bool.false_eq_true, ENNReal.coe_zero,
      le_refl]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let _ : NeZero (P.q (ℓ + 1 + r_inv)) := ⟨(P.q_pos _).ne'⟩
    simp only [hm0, ↓reduceIte, hm, ↓reduceDIte, Bind.bind, Pure.pure]
    refine (toOuterMeasure_relinWindow_bind_le P secretLaw rlkErrLaw {true} _ δ_s
      ((if decide (r_inv ≠ 0) = true then
          ((m - 1 : ℕ) : ℝ≥0) * (P.ksLen (ℓ + 1 + r_inv) : ℝ≥0) * δ_rot
        else 0) + δ_in) δ_rlk (hs hm0) (hrlk hm0)
      (fun _ _ _ h => by
        simp only [ckksSoftmax_congr_rlk P r_exp r_inv ℓ _ c _ fun k hlo hhi =>
          h k hlo (by omega)])
      fun s_key rlk hkeys => ?_).trans_eq (by
          simp only [decide_eq_true_eq, ENNReal.coe_add]
          ac_rfl)
    rw [if_congr (iff_of_eq decide_eq_true_eq.symm) rfl rfl]
    refine toOuterMeasure_powFiveRot_bind_le (lvl := ℓ + 1 + r_inv) P (decide (r_inv ≠ 0)) s_key
      rotErrLaw {true} δ_rot δ_in (fun hm1 hr => hrot hm1 (of_decide_eq_true hr)) _
      fun rotKeys e_rot hrot_ok he_rot_ok => ?_
    convert toOuterMeasure_enc_no_err_le (ℓ_top := ℓ + 1 + r_inv + r_exp + 1) hm P s_key
      inErrLaw (ckksSoftmax P rlk r_exp r_inv ℓ rotKeys c) x (softmax x) (hin hm0)
      fun a e_in j hE =>
        (decrypt_ckksSoftmax_error_le P hkeys rotKeys e_rot
          (fun hr => hrot_ok (decide_eq_true hr)) (fun hr => he_rot_ok (decide_eq_true hr))
          c _ _ x hx hlow (hM_y hm0) (phase_encrypt _ _ _ _) hE (hnowrap hm0) j).trans
          (hbudget j)

/-- Independent coordinate-product sub-Gaussian specialization of
`succProbability_ckksSoftmaxDecodeErrorGame_le` across secret, input error, active relinearization
keys, and conditional rotation keys (with no positivity guard on `σ_* : ℝ≥0`). -/
theorem succProbability_ckksSoftmaxDecodeErrorGame_le_of_subgaussian {m r_exp r_inv ℓ B_in : ℕ}
    (P : LeveledParams m) {Ω_s Ω_in Ω_rlk Ω_rot : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    [Finite Ω_rot] [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin (r_inv + r_exp + 1) → Fin (2 ^ m) → PMF Ω_rlk)
    (σ_rlk : ℝ≥0)
    (val_rot : Ω_rot → ℤ) (μ_rot : Fin (2 ^ m) → PMF Ω_rot) (σ_rot : ℝ≥0)
    (c : ℝ) (x : Fin (2 ^ m / 2) → ℝ) {B M_y ε_out : ℝ}
    (hx : ∀ i, |x i - c| ≤ B)
    (hlow : ∀ i, -(2 ^ r_exp : ℝ) ≤ x i - c)
    (hM_y : m ≠ 0 → r_inv ≠ 0 → |1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)| ≤ M_y)
    (hnowrap : m ≠ 0 → P.Δ ℓ * (Real.exp B * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) +
      ckksSoftmaxErr P r_exp r_inv ℓ B M_y
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j : Fin (2 ^ m / 2),
      ckksSoftmaxErr P r_exp r_inv ℓ B M_y
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ +
        expApprox r_exp (x j - c) *
          (|1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)| ^ (2 ^ r_inv) /
            ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x i - c)) +
        (∑ i : Fin (2 ^ m / 2), ((x i - c) ^ 2 / 2 ^ r_exp) * Real.exp (x i - c)) /
          ∑ i : Fin (2 ^ m / 2), Real.exp (x i - c) ≤ ε_out)
    (hsub_s : m ≠ 0 → ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : m ≠ 0 → ∀ i,
      HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : m ≠ 0 → ∀ k i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure)
    (hsub_rot : 1 < m → r_inv ≠ 0 → ∀ i,
      HasSubgaussianMGF (fun y => (val_rot y : ℝ)) (σ_rot ^ 2) (μ_rot i).toMeasure) :
    (ckksSoftmaxDecodeErrorGame P r_exp r_inv ℓ
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      ((Probability.PMF.pi μ_rot).map fun ω => Negacyclic.ofCoeffs fun i => val_rot (ω i))
      c x ε_out).succProbability ≤
      if m = 0 then 0
      else
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        ((∑ k : Fin (r_inv + r_exp + 1), P.ksLen (ℓ + 1 + k.val)) * 2 ^ m : ℕ) *
          Real.toNNReal (2 *
            Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) +
        if r_inv ≠ 0 then
          ((m - 1) * P.ksLen (ℓ + 1 + r_inv) * 2 ^ m : ℕ) *
            Real.toNNReal (2 *
              Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rot : ℝ) ^ 2)))
        else 0 := by
  refine (succProbability_ckksSoftmaxDecodeErrorGame_le P _ _ _ _ c x hx hlow hM_y hnowrap hbudget
    _ _ _ _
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

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksSoftmaxDecodeErrorGame`: shifting
`inErrLaw` by a real-embedded integer polynomial `shift : Negacyclic ℤ (2 ^ m)` moves slot `j`
from `x j` to `x' j = x j + (embedInt shift j).re / P.Δ (ℓ + 1 + r_inv + r_exp + 1)`, forcing
failure probability `1` whenever some slot `j₀` (entailing `1 ≤ m`) shifts `softmax` beyond `ε_out`
plus the combined decoding and approximation envelope. -/
theorem succProbability_ckksSoftmaxDecodeErrorGame_shift_eq_one {m r_exp r_inv ℓ : ℕ}
    (P : LeveledParams m) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (r_inv + r_exp + 1) → PMF (Negacyclic ℤ (2 ^ m)))
    (rotErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (c : ℝ) (x : Fin (2 ^ m / 2) → ℝ) (shift : Negacyclic ℤ (2 ^ m)) (j₀ : Fin (2 ^ m / 2))
    {B M_y E_in ε_out : ℝ}
    (hreal : ∀ j, (embedInt (pow_ne_zero m two_ne_zero) shift j).im = 0)
    (hx' : ∀ j, |x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re /
      P.Δ (ℓ + 1 + r_inv + r_exp + 1) - c| ≤ B)
    (hlow' : ∀ j, -(2 ^ r_exp : ℝ) ≤ x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re /
      P.Δ (ℓ + 1 + r_inv + r_exp + 1) - c)
    (hM_y : r_inv ≠ 0 →
      |1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp
        (x i + (embedInt (pow_ne_zero m two_ne_zero) shift i).re /
          P.Δ (ℓ + 1 + r_inv + r_exp + 1) - c)| ≤ M_y)
    (hnowrap : P.Δ ℓ * (Real.exp B * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) +
      ckksSoftmaxErr P r_exp r_inv ℓ B M_y (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hdev :
      let x' : Fin (2 ^ m / 2) → ℝ := fun j =>
        x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 1 + r_inv + r_exp + 1)
      ε_out + (ckksSoftmaxErr P r_exp r_inv ℓ B M_y (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        expApprox r_exp (x' j₀ - c) *
          (|1 - ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x' i - c)| ^ (2 ^ r_inv) /
            ∑ i : Fin (2 ^ m / 2), expApprox r_exp (x' i - c)) +
        (∑ i : Fin (2 ^ m / 2), ((x' i - c) ^ 2 / 2 ^ r_exp) * Real.exp (x' i - c)) /
          ∑ i : Fin (2 ^ m / 2), Real.exp (x' i - c)) < |softmax x' j₀ - softmax x j₀|)
    (hs : ∀ s_key ∈ secretLaw.support, ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (hin : ∀ e ∈ inErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (hrlk : ∀ k, ∀ e ∈ (rlkErrLaw k).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ))
    (hrot : 1 < m → r_inv ≠ 0 →
      ∀ e ∈ rotErrLaw.support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)) :
    (ckksSoftmaxDecodeErrorGame P r_exp r_inv ℓ secretLaw (inErrLaw.map (· + shift)) rlkErrLaw
      rotErrLaw c x ε_out).succProbability = 1 := by
  have hm : 1 ≤ m := one_le_of_fin_half j₀
  set x' : Fin (2 ^ m / 2) → ℝ := fun j =>
    x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + 1 + r_inv + r_exp + 1)
  let _ : NeZero (P.q (ℓ + 1 + r_inv)) := ⟨(P.q_pos _).ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksSoftmaxDecodeErrorGame
  simp only [hm, ↓reduceDIte, Bind.bind, Pure.pure]
  refine (toOuterMeasure_relinWindow_bind_le P secretLaw rlkErrLaw {false} _ 0 0 (fun _ => 0)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun k => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrlk k))
    (fun _ _ _ h => by
      simp only [ckksSoftmax_congr_rlk P r_exp r_inv ℓ _ c _ fun k hlo hhi =>
        h k hlo (by omega)])
    fun s_key rlk hkeys => ?_).trans_eq (by simp)
  rw [if_congr (iff_of_eq decide_eq_true_eq.symm) rfl rfl]
  refine (toOuterMeasure_powFiveRot_bind_le (lvl := ℓ + 1 + r_inv) P (decide (r_inv ≠ 0)) s_key
    rotErrLaw {false} 0 0
    (fun hm1 hr =>
      ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrot hm1 (of_decide_eq_true hr))) _ ?_
    ).trans_eq ?_
  · intro rotKeys e_rot hrot_ok he_rot_ok
    convert toOuterMeasure_enc_shift_zero (ℓ_top := ℓ + 1 + r_inv + r_exp + 1) hm P s_key inErrLaw
      shift (ckksSoftmax P rlk r_exp r_inv ℓ rotKeys c) x (softmax x) (softmax x') j₀ hreal hin
      (fun a e_in hE' =>
        decrypt_ckksSoftmax_error_le P hkeys rotKeys e_rot
          (fun hr => hrot_ok (decide_eq_true hr)) (fun hr => he_rot_ok (decide_eq_true hr))
          c _ _ x' hx' hlow' hM_y (phase_encrypt _ _ _ _) hE' hnowrap j₀)
      hdev
  · simp

/-! ### 3. Universal `m = 0` Boundary Witness -/

-- Trivial-slot `m = 0` boundary: exact `= 0` for all universal parameters and noise laws.
private example (P₀ : LeveledParams 0) (r_exp r_inv ℓ : ℕ)
    (sLaw eLaw : PMF (Negacyclic ℤ (2 ^ 0)))
    (rlkLaw : Fin (r_inv + r_exp + 1) → PMF (Negacyclic ℤ (2 ^ 0)))
    (rotLaw₀ : PMF (Negacyclic ℤ (2 ^ 0))) (c : ℝ) (x : Fin (2 ^ 0 / 2) → ℝ) (ε : ℝ) :
    (ckksSoftmaxDecodeErrorGame P₀ r_exp r_inv ℓ sLaw eLaw rlkLaw rotLaw₀ c x ε).succProbability =
      0 :=
  le_antisymm (by
    simpa only [↓reduceIte] using succProbability_ckksSoftmaxDecodeErrorGame_le P₀ sLaw eLaw rlkLaw
      rotLaw₀ c x (B := 0) (M_y := 0) (E_in := 0) (ε_out := ε) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun h _ => absurd rfl h) (fun h => absurd rfl h)
      (fun j => Fin.elim0 j) 1 1 1 (fun _ => 1) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) (fun h _ => absurd h (by decide))) zero_le

end Cslib.Crypto.RLWE.CKKS
