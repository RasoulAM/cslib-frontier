/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.SigmoidApprox
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian

/-!
# Probabilistic Decoding-Error Games for CKKS Sigmoid, Tanh, and SiLU

Probabilistic approximate decoding-error games, tail union bounds, independent sub-Gaussian
specializations, and exact `= 1` polynomial input-noise-shift sharpness for the rotation-free
leveled CKKS evaluators `ckksSigmoid`, `ckksTanh`, and `ckksSilu` from
`CslibFrontier.Crypto.Computational.RLWE.CKKS.SigmoidApprox` (background: [CheonKimKimSong2017],
[CheonHanKimKimSong2018], [Hoeffding1963], [Vershynin2018]):

1. **CKKS sigmoid error game** (`ckksSigmoidDecodeErrorGame`,
   `succProbability_ckksSigmoidDecodeErrorGame_le`,
   `succProbability_ckksSigmoidDecodeErrorGame_le_of_subgaussian`,
   `succProbability_ckksSigmoidDecodeErrorGame_shift_eq_one`): short-circuits `m = 0` to
   `pure false`, skips all sampling at `r_inv = 0` (where `ckksSigmoid` returns deterministic
   `ckksScalar P ℓ c`), samples the exact `r_inv + r_exp` active relinearization levels
   `{ℓ + 2, ..., ℓ + r_inv + 1} ∪ {ℓ + r_inv + 3, ..., ℓ + r_inv + r_exp + 2}` via
   `ckksSparseRelinKeyLaw` (filling all inactive and unread gap levels with the zero-secret dummy
   key `⟨fun _ => ⟨0, 0⟩⟩`) for `r_inv = s + 1`, and proves exact `= 1` failure under a
   real-embedded input noise shift when `r_inv ≠ 0`.
2. **CKKS hyperbolic-tangent error game** (`ckksTanhDecodeErrorGame`,
   `succProbability_ckksTanhDecodeErrorGame_le`,
   `succProbability_ckksTanhDecodeErrorGame_le_of_subgaussian`,
   `succProbability_ckksTanhDecodeErrorGame_shift_eq_one`): uses the same exact `r_inv + r_exp`
   active relinearization window and `m = 0` / `r_inv = 0` short-circuits, propagating the
   doubled input slot `2 * x j` through `ckksTanh`'s internal addition `ct_x + ct_x`.
3. **CKKS SiLU error game** (`ckksSiluDecodeErrorGame`,
   `succProbability_ckksSiluDecodeErrorGame_le`,
   `succProbability_ckksSiluDecodeErrorGame_le_of_subgaussian`,
   `succProbability_ckksSiluDecodeErrorGame_shift_eq_one`): short-circuits `m = 0` to `pure false`,
   samples the exact `1` active level `{ℓ + 1}` at `r_inv = 0` (for the outer `mulRescale`),
   samples the exact `1 + r_inv + r_exp` active levels
   `{ℓ + 1} ∪ {ℓ + 3, ..., ℓ + r_inv + 2} ∪ {ℓ + r_inv + 4, ..., ℓ + r_inv + r_exp + 3}` via
   `ckksSparseRelinKeyLaw` (filling all inactive and unread gap levels with the zero-secret dummy
   key `⟨fun _ => ⟨0, 0⟩⟩`) for `r_inv = s + 1`, and proves exact `= 1` failure under a
   real-embedded input noise shift for all `r_inv : ℕ` (including `r_inv = 0`).

## Scope

* All tail bounds reuse `CKKS.RelinWindowNoise` (`ckksWindowRelinKeyLaw`,
  `ckksSparseRelinKeyLaw`, `toOuterMeasure_relinWindow_bind_le`,
  `toOuterMeasure_sparseRelin_bind_le`,
  `embedInt_encode_shift_sub_le`, `toOuterMeasure_polyOfCoeffLaw_mul_le`,
  `toOuterMeasure_embed_poly_le`, `toOuterMeasure_shift_embed_bind_le`, `real_embed_shift_slot_eq`,
  `norm_sub_triangle_of_lt`) and `ThresholdFHE.Noise` (`toOuterMeasure_bad_le_zero_of_supp`).
* At `m = 0`, all three games return `pure false` without sampling any secret, key, mask, or
  error, and all non-vacuous premises are guarded on `m ≠ 0 →`.
* Inactive and unread gap levels emit the deterministic zero-secret dummy key `⟨fun _ => ⟨0, 0⟩⟩`,
  contributing zero secret dependence and zero tail charge. On `ckksSigmoid` and
  `ckksTanh`, `r_inv = 0` skips all sampling and guards `hx`, `hM_y`, `hs`/`hsub_s`, and
  `hin`/`hsub_in` on `r_inv ≠ 0 →` (`hrlk`/`hsub_rlk` are empty-indexed over `Fin 0`). On
  `ckksSilu`, the outer `mulRescale` and `ckksDropLevels` always execute, so only `hM_y` is
  guarded on `r_inv ≠ 0 →`.
* Sub-Gaussian theorems use uniform `(val_*, μ_*, σ_*)` binder order and impose no positivity
  guard on variance proxies `σ_* : ℝ≥0`; at `σ = 0`, Lean's division yields `2 * exp 0 = 2`.
* Variance-based noise propagation, range reduction, computational RLWE / circular security, and
  runtime bounds are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksSigmoidDecodeErrorGame`: approximate decoding-error game for
  `ckksSigmoid` under `CKKS.decrypt`.
* `Cslib.Crypto.RLWE.CKKS.ckksTanhDecodeErrorGame`: approximate decoding-error game for
  `ckksTanh` under `CKKS.decrypt`.
* `Cslib.Crypto.RLWE.CKKS.ckksSiluDecodeErrorGame`: approximate decoding-error game for
  `ckksSilu` under `CKKS.decrypt`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSigmoidDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSigmoidDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSigmoidDecodeErrorGame_shift_eq_one`: tail union
  bound, sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for
  `ckksSigmoidDecodeErrorGame`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksTanhDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksTanhDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksTanhDecodeErrorGame_shift_eq_one`: tail union
  bound, sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for
  `ckksTanhDecodeErrorGame`.
* `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSiluDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSiluDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.CKKS.succProbability_ckksSiluDecodeErrorGame_shift_eq_one`: tail union
  bound, sub-Gaussian specialization, and exact `= 1` noise-shift sharpness for
  `ckksSiluDecodeErrorGame`.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, LNCS 10624,
  pp. 409--437, Springer, 2017.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology -- EUROCRYPT 2018, LNCS,
  pp. 360--384, Springer, 2018.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Shared Sparse Active-Schedule Helpers -/

private theorem sigmoidRelin_level_eq {m : ℕ} (P : LeveledParams m) (ℓ r_exp s : ℕ)
    {rlk₁ rlk₂ : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (h : ∀ i : Fin (s + 1 + r_exp),
      rlk₁ (if i.val < s + 1 then ℓ + 2 + i.val else ℓ + 3 + i.val) =
      rlk₂ (if i.val < s + 1 then ℓ + 2 + i.val else ℓ + 3 + i.val)) :
    s + 1 ≠ 0 → ∀ k,
      (ℓ + 2 ≤ k ∧ k ≤ ℓ + (s + 1) + 1) ∨
        (ℓ + (s + 1) + 3 ≤ k ∧ k ≤ ℓ + (s + 1) + r_exp + 2) →
      rlk₁ k = rlk₂ k := by
  have hcast : ∀ {a b : ℕ}, a = b → rlk₁ a = rlk₂ a → rlk₁ b = rlk₂ b := by
    rintro _ _ rfl hab
    exact hab
  rintro _ k (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
  · exact hcast (by
      have hlt : k - (ℓ + 2) < s + 1 := by omega
      simp only [hlt, ↓reduceIte]
      omega) (h ⟨k - (ℓ + 2), by omega⟩)
  · exact hcast (by
      have hge : ¬ (k - (ℓ + 3) < s + 1) := by omega
      simp only [hge, ↓reduceIte]
      omega) (h ⟨k - (ℓ + 3), by omega⟩)

private theorem siluRelin_level_eq {m : ℕ} (P : LeveledParams m) (ℓ r_exp s : ℕ)
    {rlk₁ rlk₂ : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (h : ∀ i : Fin (1 + (s + 1) + r_exp),
      rlk₁ (if i.val = 0 then ℓ + 1
        else if i.val ≤ s + 1 then ℓ + 2 + i.val else ℓ + 3 + i.val) =
      rlk₂ (if i.val = 0 then ℓ + 1
        else if i.val ≤ s + 1 then ℓ + 2 + i.val else ℓ + 3 + i.val))
    (k : ℕ)
    (hk : k = ℓ + 1 ∨
      (s + 1 ≠ 0 ∧ ((ℓ + 3 ≤ k ∧ k ≤ ℓ + (s + 1) + 2) ∨
        (ℓ + (s + 1) + 4 ≤ k ∧ k ≤ ℓ + (s + 1) + r_exp + 3)))) :
    rlk₁ k = rlk₂ k := by
  have hcast : ∀ {a b : ℕ}, a = b → rlk₁ a = rlk₂ a → rlk₁ b = rlk₂ b := by
    rintro _ _ rfl hab
    exact hab
  rcases hk with rfl | ⟨_, ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩⟩
  · exact hcast (by simp) (h ⟨0, by omega⟩)
  · exact hcast (by
      have h0 : k - (ℓ + 2) ≠ 0 := by omega
      have hle : k - (ℓ + 2) ≤ s + 1 := by omega
      simp only [h0, hle, ↓reduceIte]
      omega) (h ⟨k - (ℓ + 2), by omega⟩)
  · exact hcast (by
      have h0 : k - (ℓ + 3) ≠ 0 := by omega
      have hgt : ¬ (k - (ℓ + 3) ≤ s + 1) := by omega
      simp only [h0, hgt, ↓reduceIte]
      omega) (h ⟨k - (ℓ + 3), by omega⟩)

open Classical in
private theorem succProbability_scaledSigmoid_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    (g : Game)
    (eval : ∀ {s : ℕ}, ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) →
      Ciphertext (2 ^ m) (P.q (ℓ + r_exp + s + 3)) → Ciphertext (2 ^ m) (P.q ℓ))
    (target : ℝ → ℝ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (if r_inv = 0 then 0 else r_inv + r_exp) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (E_in ε_out : ℝ)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (if r_inv = 0 then 0 else r_inv + r_exp) → ℝ≥0)
    (hm0_eq : m = 0 → g = pure false)
    (hzero_eq : m ≠ 0 → r_inv = 0 →
      g = pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) 0
          (eval (s := 0) (fun _ => ⟨fun _ => ⟨0, 0⟩⟩) 0) j - (target (x j) : ℂ)‖)))
    (hsucc_eq : ∀ (hm : 1 ≤ m) (s : ℕ) (hs_eq : r_inv = s + 1),
      let _ : NeZero (P.q (ℓ + r_exp + (s + 1) + 3)) := ⟨(P.q_pos _).ne'⟩
      g = do
        let s_key ← secretLaw
        let rlk ← ckksSparseRelinKeyLaw P
          (fun i : Fin (s + 1 + r_exp) =>
            if i.val < s + 1 then ℓ + 2 + i.val else ℓ + 3 + i.val)
          s_key (fun k => rlkErrLaw (hs_eq ▸ k))
        let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + r_exp + (s + 1) + 3))) (2 ^ m))
        let e_in ← inErrLaw
        let ct_x := encrypt (castPoly (q := P.q (ℓ + r_exp + (s + 1) + 3)) s_key) a
          (encode hm (P.Δ (ℓ + r_exp + (s + 1) + 3)) (fun j => (x j : ℂ))) e_in
        let ct_out := eval (s := s + 1) rlk ct_x
        pure (decide (∃ j : Fin (2 ^ m / 2),
          ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
            (castPoly (q := P.q ℓ) s_key) ct_out j - (target (x j) : ℂ)‖)))
    (heval_congr : ∀ (s : ℕ), r_inv = s + 1 → ∀ rlk₁ rlk₂ ct_x,
      (s + 1 ≠ 0 → ∀ k,
        (ℓ + 2 ≤ k ∧ k ≤ ℓ + (s + 1) + 1) ∨
          (ℓ + (s + 1) + 3 ≤ k ∧ k ≤ ℓ + (s + 1) + r_exp + 2) →
        rlk₁ k = rlk₂ k) →
      eval (s := s + 1) rlk₁ ct_x = eval (s := s + 1) rlk₂ ct_x)
    (hs : m ≠ 0 → r_inv ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → r_inv ≠ 0 → inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in)
    (hrlk : m ≠ 0 → ∀ k,
      (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk k)
    (errSlot : Fin (2 ^ m / 2) → ℝ)
    (hbudget : ∀ j, errSlot j ≤ ε_out)
    (hdec : ∀ (s : ℕ), r_inv = s → ∀ s_key rlk, (s ≠ 0 → P.ValidRelinKeys s_key rlk) →
      ∀ (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + s + 3))) v_in,
      (s ≠ 0 → ct_x.phase (castPoly (q := P.q (ℓ + r_exp + s + 3)) s_key) =
        castPoly (q := P.q (ℓ + r_exp + s + 3)) v_in) →
      (s ≠ 0 → ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
        (P.Δ (ℓ + r_exp + s + 3) : ℂ) * (x j : ℂ)‖ ≤ ((2 ^ m : ℕ) : ℝ) / 2 + E_in) →
      m ≠ 0 → ∀ j, ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
        (castPoly (q := P.q ℓ) s_key) (eval (s := s) rlk ct_x) j - (target (x j) : ℂ)‖ ≤
        errSlot j) :
    g.succProbability ≤
      if m = 0 ∨ r_inv = 0 then 0
      else δ_s + δ_in +
        ∑ k : Fin (if r_inv = 0 then 0 else r_inv + r_exp),
          (P.ksLen (if k.val < r_inv then ℓ + 2 + k.val else ℓ + 3 + k.val) : ℝ≥0) * δ_rlk k := by
  by_cases hm0 : m = 0
  · rw [hm0_eq hm0, ite_eq_left (Or.inl hm0)]
    exact Game.succProbability_pure_false.le
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    cases r_inv with
    | zero =>
      rw [hzero_eq hm0 rfl, ite_eq_left (Or.inr rfl)]
      refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
      simp only [ENNReal.coe_zero, Pure.pure, PMF.toOuterMeasure_pure_apply,
        Set.mem_singleton_iff, decide_eq_true_eq]
      refine (ite_eq_right fun ⟨j, hj⟩ => ?_).le
      have hd0 := hdec 0 rfl 0 (fun _ => ⟨fun _ => ⟨0, 0⟩⟩) (fun h => absurd rfl h) 0 0
        (fun h => absurd rfl h) (fun h => absurd rfl h) hm0 j
      rw [map_zero] at hd0
      linarith [hbudget j]
    | succ s =>
      have hr : s + 1 ≠ 0 := Nat.succ_ne_zero s
      rw [hsucc_eq hm s rfl, ite_eq_right (by simp [hm0])]
      refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
      refine (toOuterMeasure_sparseRelin_bind_le P _ secretLaw rlkErrLaw {true} _ δ_s δ_in δ_rlk
        (hs hm0 hr) (hrlk hm0)
        (fun _ _ _ h => by
          simp only [fun ct_x => heval_congr s rfl _ _ ct_x (sigmoidRelin_level_eq P ℓ r_exp s h)])
        fun s_key rlk hkeys => ?_).trans_eq (by
          push_cast
          ac_rfl)
      refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        (ThresholdFHE.toOuterMeasure_bind_tail_le inErrLaw _ _ {true} (err := 0) (hin hm0 hr)
          fun e_in he_ok => ?_).trans_eq (by simp only [add_zero])
      have hE j' := by
        simpa only [add_zero, map_zero, Pi.zero_apply, mul_zero] using
          embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + r_exp + (s + 1) + 3)).ne'
            (fun i => (x i : ℂ)) e_in 0 he_ok j'
      let ct_x := encrypt (castPoly (q := P.q (ℓ + r_exp + (s + 1) + 3)) s_key) a
        (encode hm (P.Δ (ℓ + r_exp + (s + 1) + 3)) (fun i => (x i : ℂ))) e_in
      have hno : ¬ ∃ j : Fin (2 ^ m / 2), ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
          (castPoly (q := P.q ℓ) s_key) (eval (s := s + 1) rlk ct_x) j - (target (x j) : ℂ)‖ :=
        fun ⟨j, hj⟩ => by
          linarith [hdec (s + 1) rfl s_key rlk (fun _ => hkeys) ct_x _
            (fun _ => phase_encrypt (castPoly (q := P.q (ℓ + r_exp + (s + 1) + 3)) s_key) a _ _)
            (fun _ => hE) hm0 j, hbudget j]
      simp only [Pure.pure, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
        decide_eq_true_eq]
      exact (ite_eq_right hno).le

private theorem succProbability_scaledSigmoid_shift_eq_one {m r_exp r_inv ℓ : ℕ}
    (hr_inv : r_inv ≠ 0) (P : LeveledParams m) (g : Game)
    (eval : ∀ {s : ℕ}, ((k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) →
      Ciphertext (2 ^ m) (P.q (ℓ + r_exp + s + 3)) → Ciphertext (2 ^ m) (P.q ℓ))
    (target : ℝ → ℝ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (if r_inv = 0 then 0 else r_inv + r_exp) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (shift : Negacyclic ℤ (2 ^ m)) (r₀ : Fin (2 ^ m / 2))
    (E_in ε_out err_r0 : ℝ)
    (hreal : ∀ j, (embedInt (pow_ne_zero m two_ne_zero) shift j).im = 0)
    (hdev : ε_out + err_r0 <
      ‖(target (x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re /
          P.Δ (ℓ + r_exp + r_inv + 3)) : ℂ) - (target (x r₀) : ℂ)‖)
    (hsucc_eq : ∀ (hm : 1 ≤ m) (s : ℕ) (hs_eq : r_inv = s + 1),
      let _ : NeZero (P.q (ℓ + r_exp + (s + 1) + 3)) := ⟨(P.q_pos _).ne'⟩
      g = do
        let s_key ← secretLaw
        let rlk ← ckksSparseRelinKeyLaw P
          (fun i : Fin (s + 1 + r_exp) =>
            if i.val < s + 1 then ℓ + 2 + i.val else ℓ + 3 + i.val)
          s_key (fun k => rlkErrLaw (hs_eq ▸ k))
        let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + r_exp + (s + 1) + 3))) (2 ^ m))
        let e_in ← inErrLaw.map (· + shift)
        let ct_x := encrypt (castPoly (q := P.q (ℓ + r_exp + (s + 1) + 3)) s_key) a
          (encode hm (P.Δ (ℓ + r_exp + (s + 1) + 3)) (fun j => (x j : ℂ))) e_in
        let ct_out := eval (s := s + 1) rlk ct_x
        pure (decide (∃ j : Fin (2 ^ m / 2),
          ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
            (castPoly (q := P.q ℓ) s_key) ct_out j - (target (x j) : ℂ)‖)))
    (heval_congr : ∀ (s : ℕ), r_inv = s + 1 → ∀ rlk₁ rlk₂ ct_x,
      (s + 1 ≠ 0 → ∀ k,
        (ℓ + 2 ≤ k ∧ k ≤ ℓ + (s + 1) + 1) ∨
          (ℓ + (s + 1) + 3 ≤ k ∧ k ≤ ℓ + (s + 1) + r_exp + 2) →
        rlk₁ k = rlk₂ k) →
      eval (s := s + 1) rlk₁ ct_x = eval (s := s + 1) rlk₂ ct_x)
    (hs : ∀ s_key ∈ secretLaw.support, ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (hin : ∀ e ∈ inErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (hrlk : ∀ k, ∀ e ∈ (rlkErrLaw k).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ))
    (hdec : ∀ (s : ℕ), r_inv = s + 1 → ∀ s_key rlk, P.ValidRelinKeys s_key rlk →
      ∀ (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r_exp + (s + 1) + 3))) v_in,
      ct_x.phase (castPoly (q := P.q (ℓ + r_exp + (s + 1) + 3)) s_key) =
        castPoly (q := P.q (ℓ + r_exp + (s + 1) + 3)) v_in →
      (∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
        (P.Δ (ℓ + r_exp + (s + 1) + 3) : ℂ) *
          ((x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re /
            P.Δ (ℓ + r_exp + (s + 1) + 3) : ℝ) : ℂ)‖ ≤ ((2 ^ m : ℕ) : ℝ) / 2 + E_in) →
      ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
        (castPoly (q := P.q ℓ) s_key) (eval (s := s + 1) rlk ct_x) r₀ -
        (target (x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re /
          P.Δ (ℓ + r_exp + (s + 1) + 3)) : ℂ)‖ ≤ err_r0) :
    g.succProbability = 1 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_inv
  have hm0 : m ≠ 0 := fun h => (h ▸ r₀ : Fin (2 ^ 0 / 2)).elim0
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
  rw [hsucc_eq hm s rfl]
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  refine (toOuterMeasure_sparseRelin_bind_le P _ secretLaw rlkErrLaw {false} _ 0 0 (fun _ => 0)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun k => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrlk k))
    (fun _ _ _ h => by
      simp only [fun ct_x => heval_congr s rfl _ _ ct_x (sigmoidRelin_level_eq P ℓ r_exp s h)])
    fun s_key rlk hkeys => ?_).trans_eq (by
      simp only [mul_zero, Finset.sum_const_zero, add_zero, ENNReal.coe_zero])
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
    toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos (ℓ + r_exp + (s + 1) + 3)).ne' inErrLaw shift
      (fun i => (x i : ℂ)) hin _ fun e_in hE => ?_
  have hE' j := by simpa only [← real_embed_shift_slot_eq (hreal j)] using hE j
  have hd := hdec s rfl s_key rlk hkeys _ _
    (phase_encrypt (castPoly (q := P.q (ℓ + r_exp + (s + 1) + 3)) s_key) a _ _) hE'
  have hex : ∃ j : Fin (2 ^ m / 2), ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
      (castPoly (q := P.q ℓ) s_key) (eval (s := s + 1) rlk _) j - (target (x j) : ℂ)‖ :=
    ⟨r₀, norm_sub_triangle_of_lt hd hdev⟩
  simp only [Pure.pure, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
    decide_eq_false_iff_not]
  exact (ite_eq_right (not_not.mpr hex)).le

/-! ### 2. CKKS Sigmoid Decoding-Error Game -/

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksSigmoid`: returns `pure false` at
`m = 0`, skips all sampling at `r_inv = 0` (where `ckksSigmoid` returns deterministic
`ckksScalar P ℓ c`), samples the `r_inv + r_exp` active levels
`{ℓ + 2, ..., ℓ + r_inv + 1} ∪ {ℓ + r_inv + 3, ..., ℓ + r_inv + r_exp + 2}` via
`ckksSparseRelinKeyLaw` at `r_inv = s + 1` (filling all inactive and gap levels with the
zero-secret dummy key `⟨fun _ => ⟨0, 0⟩⟩`), encrypts `x` at level `ℓ + r_exp + r_inv + 3`,
evaluates `ckksSigmoid`, and returns `true` iff some slot decrypts further than `ε_out` from
`Real.sigmoid (x j)`. -/
@[expose] noncomputable def ckksSigmoidDecodeErrorGame {m : ℕ} (P : LeveledParams m)
    (r_exp r_inv ℓ : ℕ) (c : ℝ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (if r_inv = 0 then 0 else r_inv + r_exp) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (ε_out : ℝ) : Game :=
  if hm0 : m = 0 then
    pure false
  else
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    match r_inv, rlkErrLaw with
    | 0, _ =>
      pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) 0
          (ckksSigmoid P (fun _ => ⟨fun _ => ⟨0, 0⟩⟩) r_exp 0 c ℓ 0) j -
          (Real.sigmoid (x j) : ℂ)‖))
    | s + 1, rlkErrLaw =>
      let _ : NeZero (P.q (ℓ + r_exp + (s + 1) + 3)) := ⟨(P.q_pos _).ne'⟩
      do
        let s_key ← secretLaw
        let rlk ← ckksSparseRelinKeyLaw P
          (fun i : Fin (s + 1 + r_exp) =>
            if i.val < s + 1 then ℓ + 2 + i.val else ℓ + 3 + i.val)
          s_key rlkErrLaw
        let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + r_exp + (s + 1) + 3))) (2 ^ m))
        let e_in ← inErrLaw
        let ct_x := encrypt (castPoly (q := P.q (ℓ + r_exp + (s + 1) + 3)) s_key) a
          (encode hm (P.Δ (ℓ + r_exp + (s + 1) + 3)) (fun j => (x j : ℂ))) e_in
        let ct_out := ckksSigmoid P rlk r_exp (s + 1) c ℓ ct_x
        pure (decide (∃ j : Fin (2 ^ m / 2),
          ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
            (castPoly (q := P.q ℓ) s_key) ct_out j - (Real.sigmoid (x j) : ℂ)‖))

/-- Tail union bound for `ckksSigmoidDecodeErrorGame`: collapses to `0` at `m = 0` or `r_inv = 0`,
guarding sampling and input-domain premises on `r_inv ≠ 0 →` (`hrlk` is empty-indexed when
`r_inv = 0`). -/
theorem succProbability_ckksSigmoidDecodeErrorGame_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    (c : ℝ) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (if r_inv = 0 then 0 else r_inv + r_exp) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) {B M_y E_in ε_out : ℝ}
    (hx : r_inv ≠ 0 → ∀ j, |x j| ≤ B)
    (hx_le : ∀ j, x j ≤ (2 ^ r_exp : ℝ))
    (hM_y : r_inv ≠ 0 → ∀ j, |1 - c * (1 + expApprox r_exp (-x j))| ≤ M_y)
    (hnowrap : m ≠ 0 → P.Δ ℓ * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) +
      ckksSigmoidErr P r_exp r_inv c B M_y ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j,
      ckksSigmoidErr P r_exp r_inv c B M_y ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        (|1 - c * (1 + expApprox r_exp (-x j))| ^ (2 ^ r_inv) / (1 + expApprox r_exp (-x j)) +
          Real.exp (-x j) * x j ^ 2 / 2 ^ r_exp /
            ((1 + expApprox r_exp (-x j)) * (1 + Real.exp (-x j)))) ≤ ε_out)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (if r_inv = 0 then 0 else r_inv + r_exp) → ℝ≥0)
    (hs : m ≠ 0 → r_inv ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → r_inv ≠ 0 → inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in)
    (hrlk : m ≠ 0 → ∀ k,
      (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk k) :
    (ckksSigmoidDecodeErrorGame P r_exp r_inv ℓ c secretLaw inErrLaw rlkErrLaw x
      ε_out).succProbability ≤
      if m = 0 ∨ r_inv = 0 then 0
      else δ_s + δ_in +
        ∑ k : Fin (if r_inv = 0 then 0 else r_inv + r_exp),
          (P.ksLen (if k.val < r_inv then ℓ + 2 + k.val else ℓ + 3 + k.val) : ℝ≥0) * δ_rlk k :=
  succProbability_scaledSigmoid_le P _
    (fun {s} rlk ct => ckksSigmoid P rlk r_exp s c ℓ ct) Real.sigmoid
    secretLaw inErrLaw rlkErrLaw x E_in ε_out δ_s δ_in δ_rlk
    (fun hm0 => by rw [ckksSigmoidDecodeErrorGame, dite_eq_left hm0])
    (by
      rintro hm0 rfl
      rw [ckksSigmoidDecodeErrorGame, dite_eq_right hm0])
    (by
      rintro hm s rfl
      rw [ckksSigmoidDecodeErrorGame, dite_eq_right (Nat.pos_iff_ne_zero.mp hm)]
      rfl)
    (fun s _ _ _ ct_x h => ckksSigmoid_congr_rlk P r_exp (s + 1) c ℓ ct_x h)
    hs hin hrlk _ hbudget
    (by
      rintro _ rfl _ _ hkeys ct_x v_in hph hE hm0 j
      exact decrypt_ckksSigmoid_error_le P hkeys c ct_x v_in x hph hx hE hM_y
        (hnowrap hm0) j (hx_le j))

/-- Independent sub-Gaussian specialization of `succProbability_ckksSigmoidDecodeErrorGame_le`
(uniform `(val_*, μ_*, σ_*)` order; collapses to `0` at `m = 0` or `r_inv = 0`). -/
theorem succProbability_ckksSigmoidDecodeErrorGame_le_of_subgaussian
    {m r_exp r_inv ℓ B_in : ℕ} (P : LeveledParams m) (c : ℝ)
    {Ω_s Ω_in Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ)
    (μ_rlk : Fin (if r_inv = 0 then 0 else r_inv + r_exp) → Fin (2 ^ m) → PMF Ω_rlk)
    (σ_rlk : ℝ≥0)
    (x : Fin (2 ^ m / 2) → ℝ) {B M_y ε_out : ℝ}
    (hx : r_inv ≠ 0 → ∀ j, |x j| ≤ B)
    (hx_le : ∀ j, x j ≤ (2 ^ r_exp : ℝ))
    (hM_y : r_inv ≠ 0 → ∀ j, |1 - c * (1 + expApprox r_exp (-x j))| ≤ M_y)
    (hnowrap : m ≠ 0 → P.Δ ℓ * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) +
      ckksSigmoidErr P r_exp r_inv c B M_y ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j,
      ckksSigmoidErr P r_exp r_inv c B M_y ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ +
        (|1 - c * (1 + expApprox r_exp (-x j))| ^ (2 ^ r_inv) / (1 + expApprox r_exp (-x j)) +
          Real.exp (-x j) * x j ^ 2 / 2 ^ r_exp /
            ((1 + expApprox r_exp (-x j)) * (1 + Real.exp (-x j)))) ≤ ε_out)
    (hsub_s : m ≠ 0 → r_inv ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : m ≠ 0 → r_inv ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : m ≠ 0 → ∀ k i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure) :
    (ckksSigmoidDecodeErrorGame P r_exp r_inv ℓ c
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      x ε_out).succProbability ≤
      if m = 0 ∨ r_inv = 0 then 0
      else
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        ((∑ k : Fin (if r_inv = 0 then 0 else r_inv + r_exp),
          P.ksLen (if k.val < r_inv then ℓ + 2 + k.val else ℓ + 3 + k.val)) * 2 ^ m : ℕ) *
          Real.toNNReal (2 *
            Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) := by
  refine (succProbability_ckksSigmoidDecodeErrorGame_le P c _ _ _ x hx hx_le hM_y hnowrap hbudget
    _ _ _
    (fun hm0 hr => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound
      (hsub_s hm0 hr))
    (fun hm0 hr => toOuterMeasure_embed_poly_le μ_in val_in σ_in (hsub_in hm0 hr))
    (fun hm0 k => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk k) σ_rlk P.kskBound
      (hsub_rlk hm0 k))).trans_eq ?_
  by_cases h : m = 0 ∨ r_inv = 0
  · simp [h]
  · simp only [h, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksSigmoidDecodeErrorGame` when
`r_inv ≠ 0` (at `r_inv = 0`, `ckksSigmoid` returns deterministic `ckksScalar P ℓ c` and ignores
`inErrLaw`). Derives `1 ≤ m` from target slot `r₀`. -/
theorem succProbability_ckksSigmoidDecodeErrorGame_shift_eq_one {m r_exp r_inv ℓ : ℕ}
    (hr_inv : r_inv ≠ 0) (P : LeveledParams m) (c : ℝ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (if r_inv = 0 then 0 else r_inv + r_exp) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (shift : Negacyclic ℤ (2 ^ m)) (r₀ : Fin (2 ^ m / 2))
    {B M_y E_in ε_out : ℝ}
    (hreal : ∀ j, (embedInt (pow_ne_zero m two_ne_zero) shift j).im = 0)
    (hx : ∀ j,
      |x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + r_exp + r_inv + 3)| ≤ B)
    (hx_le :
      x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re / P.Δ (ℓ + r_exp + r_inv + 3) ≤
        (2 ^ r_exp : ℝ))
    (hM_y : ∀ j,
      |1 - c * (1 + expApprox r_exp
        (-(x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re /
          P.Δ (ℓ + r_exp + r_inv + 3))))| ≤ M_y)
    (hnowrap : P.Δ ℓ * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) +
      ckksSigmoidErr P r_exp r_inv c B M_y ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hdev :
      let x' := x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re /
        P.Δ (ℓ + r_exp + r_inv + 3)
      ε_out + (ckksSigmoidErr P r_exp r_inv c B M_y ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        (|1 - c * (1 + expApprox r_exp (-x'))| ^ (2 ^ r_inv) / (1 + expApprox r_exp (-x')) +
          Real.exp (-x') * x' ^ 2 / 2 ^ r_exp /
            ((1 + expApprox r_exp (-x')) * (1 + Real.exp (-x'))))) <
        ‖(Real.sigmoid x' : ℂ) - (Real.sigmoid (x r₀) : ℂ)‖)
    (hs : ∀ s_key ∈ secretLaw.support, ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (hin : ∀ e ∈ inErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (hrlk : ∀ k, ∀ e ∈ (rlkErrLaw k).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)) :
    (ckksSigmoidDecodeErrorGame P r_exp r_inv ℓ c secretLaw (inErrLaw.map (· + shift)) rlkErrLaw x
      ε_out).succProbability = 1 := by
  exact succProbability_scaledSigmoid_shift_eq_one hr_inv P _
    (fun {s} rlk ct => ckksSigmoid P rlk r_exp s c ℓ ct) Real.sigmoid
    secretLaw inErrLaw rlkErrLaw x shift r₀ E_in ε_out _ hreal hdev
    (by rintro hm s rfl
        rw [ckksSigmoidDecodeErrorGame, dite_eq_right (Nat.pos_iff_ne_zero.mp hm)]
        rfl)
    (fun s _ _ _ ct_x h => ckksSigmoid_congr_rlk P r_exp (s + 1) c ℓ ct_x h)
    hs hin hrlk
    (by rintro s rfl s_key rlk hkeys ct_x v_in hph hE
        exact decrypt_ckksSigmoid_error_le P (fun _ => hkeys) c ct_x v_in _
          (fun _ => hph) (fun _ => hx) (fun _ => hE) (fun _ => hM_y) hnowrap r₀ hx_le)

/-! ### 3. CKKS Hyperbolic-Tangent Decoding-Error Game -/

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksTanh`: returns `pure false` at `m = 0`,
skips all sampling at `r_inv = 0` (where `ckksTanh` returns deterministic
`ckksScalar P ℓ (2 * c) - ckksScalar P ℓ 1`), samples the `r_inv + r_exp` active levels
`{ℓ + 2, ..., ℓ + r_inv + 1} ∪ {ℓ + r_inv + 3, ..., ℓ + r_inv + r_exp + 2}` via
`ckksSparseRelinKeyLaw` at `r_inv = s + 1` (filling all inactive and gap levels with the
zero-secret dummy key `⟨fun _ => ⟨0, 0⟩⟩`), encrypts `x` at level `ℓ + r_exp + r_inv + 3`,
evaluates `ckksTanh`, and returns `true` iff some slot decrypts further than `ε_out` from
`Real.tanh (x j)`. -/
@[expose] noncomputable def ckksTanhDecodeErrorGame {m : ℕ} (P : LeveledParams m)
    (r_exp r_inv ℓ : ℕ) (c : ℝ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (if r_inv = 0 then 0 else r_inv + r_exp) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (ε_out : ℝ) : Game :=
  if hm0 : m = 0 then
    pure false
  else
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    match r_inv, rlkErrLaw with
    | 0, _ =>
      pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) 0
          (ckksTanh P (fun _ => ⟨fun _ => ⟨0, 0⟩⟩) r_exp 0 c ℓ 0) j -
          (Real.tanh (x j) : ℂ)‖))
    | s + 1, rlkErrLaw =>
      let _ : NeZero (P.q (ℓ + r_exp + (s + 1) + 3)) := ⟨(P.q_pos _).ne'⟩
      do
        let s_key ← secretLaw
        let rlk ← ckksSparseRelinKeyLaw P
          (fun i : Fin (s + 1 + r_exp) =>
            if i.val < s + 1 then ℓ + 2 + i.val else ℓ + 3 + i.val)
          s_key rlkErrLaw
        let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + r_exp + (s + 1) + 3))) (2 ^ m))
        let e_in ← inErrLaw
        let ct_x := encrypt (castPoly (q := P.q (ℓ + r_exp + (s + 1) + 3)) s_key) a
          (encode hm (P.Δ (ℓ + r_exp + (s + 1) + 3)) (fun j => (x j : ℂ))) e_in
        let ct_out := ckksTanh P rlk r_exp (s + 1) c ℓ ct_x
        pure (decide (∃ j : Fin (2 ^ m / 2),
          ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
            (castPoly (q := P.q ℓ) s_key) ct_out j - (Real.tanh (x j) : ℂ)‖))

/-- Tail union bound for `ckksTanhDecodeErrorGame`: collapses to `0` at `m = 0` or `r_inv = 0`,
guarding sampling and input-domain premises on `r_inv ≠ 0 →` (`hrlk` is empty-indexed when
`r_inv = 0`). -/
theorem succProbability_ckksTanhDecodeErrorGame_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    (c : ℝ) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (if r_inv = 0 then 0 else r_inv + r_exp) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) {B M_y E_in ε_out : ℝ}
    (hx : r_inv ≠ 0 → ∀ j, |x j| ≤ B)
    (hx_le : ∀ j, 2 * x j ≤ (2 ^ r_exp : ℝ))
    (hM_y : r_inv ≠ 0 → ∀ j, |1 - c * (1 + expApprox r_exp (-(2 * x j)))| ≤ M_y)
    (hnowrap : m ≠ 0 → P.Δ ℓ * (2 * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) + 1) +
      ckksTanhErr P r_exp r_inv c B M_y ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j,
      ckksTanhErr P r_exp r_inv c B M_y ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        2 * (|1 - c * (1 + expApprox r_exp (-(2 * x j)))| ^ (2 ^ r_inv) /
            (1 + expApprox r_exp (-(2 * x j))) +
          Real.exp (-(2 * x j)) * (2 * x j) ^ 2 / 2 ^ r_exp /
            ((1 + expApprox r_exp (-(2 * x j))) * (1 + Real.exp (-(2 * x j))))) ≤ ε_out)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (if r_inv = 0 then 0 else r_inv + r_exp) → ℝ≥0)
    (hs : m ≠ 0 → r_inv ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → r_inv ≠ 0 → inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in)
    (hrlk : m ≠ 0 → ∀ k,
      (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk k) :
    (ckksTanhDecodeErrorGame P r_exp r_inv ℓ c secretLaw inErrLaw rlkErrLaw x
      ε_out).succProbability ≤
      if m = 0 ∨ r_inv = 0 then 0
      else δ_s + δ_in +
        ∑ k : Fin (if r_inv = 0 then 0 else r_inv + r_exp),
          (P.ksLen (if k.val < r_inv then ℓ + 2 + k.val else ℓ + 3 + k.val) : ℝ≥0) * δ_rlk k :=
  succProbability_scaledSigmoid_le P _
    (fun {s} rlk ct => ckksTanh P rlk r_exp s c ℓ ct) Real.tanh
    secretLaw inErrLaw rlkErrLaw x E_in ε_out δ_s δ_in δ_rlk
    (fun hm0 => by rw [ckksTanhDecodeErrorGame, dite_eq_left hm0])
    (by
      rintro hm0 rfl
      rw [ckksTanhDecodeErrorGame, dite_eq_right hm0])
    (by
      rintro hm s rfl
      rw [ckksTanhDecodeErrorGame, dite_eq_right (Nat.pos_iff_ne_zero.mp hm)]
      rfl)
    (fun s _ _ _ ct_x h => ckksTanh_congr_rlk P r_exp (s + 1) c ℓ ct_x h)
    hs hin hrlk _ hbudget
    (by
      rintro _ rfl _ _ hkeys ct_x v_in hph hE hm0 j
      exact decrypt_ckksTanh_error_le P hkeys c ct_x v_in x hph hx hE hM_y
        (hnowrap hm0) j (hx_le j))

/-- Independent sub-Gaussian specialization of `succProbability_ckksTanhDecodeErrorGame_le`
(uniform `(val_*, μ_*, σ_*)` order; collapses to `0` at `m = 0` or `r_inv = 0`). -/
theorem succProbability_ckksTanhDecodeErrorGame_le_of_subgaussian
    {m r_exp r_inv ℓ B_in : ℕ} (P : LeveledParams m) (c : ℝ)
    {Ω_s Ω_in Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ)
    (μ_rlk : Fin (if r_inv = 0 then 0 else r_inv + r_exp) → Fin (2 ^ m) → PMF Ω_rlk)
    (σ_rlk : ℝ≥0)
    (x : Fin (2 ^ m / 2) → ℝ) {B M_y ε_out : ℝ}
    (hx : r_inv ≠ 0 → ∀ j, |x j| ≤ B)
    (hx_le : ∀ j, 2 * x j ≤ (2 ^ r_exp : ℝ))
    (hM_y : r_inv ≠ 0 → ∀ j, |1 - c * (1 + expApprox r_exp (-(2 * x j)))| ≤ M_y)
    (hnowrap : m ≠ 0 → P.Δ ℓ * (2 * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) + 1) +
      ckksTanhErr P r_exp r_inv c B M_y ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j,
      ckksTanhErr P r_exp r_inv c B M_y ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ +
        2 * (|1 - c * (1 + expApprox r_exp (-(2 * x j)))| ^ (2 ^ r_inv) /
            (1 + expApprox r_exp (-(2 * x j))) +
          Real.exp (-(2 * x j)) * (2 * x j) ^ 2 / 2 ^ r_exp /
            ((1 + expApprox r_exp (-(2 * x j))) * (1 + Real.exp (-(2 * x j))))) ≤ ε_out)
    (hsub_s : m ≠ 0 → r_inv ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : m ≠ 0 → r_inv ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : m ≠ 0 → ∀ k i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure) :
    (ckksTanhDecodeErrorGame P r_exp r_inv ℓ c
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      x ε_out).succProbability ≤
      if m = 0 ∨ r_inv = 0 then 0
      else
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        ((∑ k : Fin (if r_inv = 0 then 0 else r_inv + r_exp),
          P.ksLen (if k.val < r_inv then ℓ + 2 + k.val else ℓ + 3 + k.val)) * 2 ^ m : ℕ) *
          Real.toNNReal (2 *
            Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) := by
  refine (succProbability_ckksTanhDecodeErrorGame_le P c _ _ _ x hx hx_le hM_y hnowrap hbudget
    _ _ _
    (fun hm0 hr => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound
      (hsub_s hm0 hr))
    (fun hm0 hr => toOuterMeasure_embed_poly_le μ_in val_in σ_in (hsub_in hm0 hr))
    (fun hm0 k => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk k) σ_rlk P.kskBound
      (hsub_rlk hm0 k))).trans_eq ?_
  by_cases h : m = 0 ∨ r_inv = 0
  · simp [h]
  · simp only [h, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksTanhDecodeErrorGame` when `r_inv ≠ 0`
(at `r_inv = 0`, `ckksTanh` returns deterministic `ckksScalar P ℓ (2 * c) - ckksScalar P ℓ 1` and
ignores `inErrLaw`). The input shift `Δ⁻¹ * embedInt shift j` is doubled to `2 * x' j` by
`ckksTanh`'s internal addition `ct_x + ct_x`. Derives `1 ≤ m` from target slot `r₀`. -/
theorem succProbability_ckksTanhDecodeErrorGame_shift_eq_one {m r_exp r_inv ℓ : ℕ}
    (hr_inv : r_inv ≠ 0) (P : LeveledParams m) (c : ℝ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (if r_inv = 0 then 0 else r_inv + r_exp) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (shift : Negacyclic ℤ (2 ^ m)) (r₀ : Fin (2 ^ m / 2))
    {B M_y E_in ε_out : ℝ}
    (hreal : ∀ j, (embedInt (pow_ne_zero m two_ne_zero) shift j).im = 0)
    (hx : ∀ j,
      |x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + r_exp + r_inv + 3)| ≤ B)
    (hx_le :
      2 * (x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re /
        P.Δ (ℓ + r_exp + r_inv + 3)) ≤ (2 ^ r_exp : ℝ))
    (hM_y : ∀ j,
      |1 - c * (1 + expApprox r_exp
        (-(2 * (x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re /
          P.Δ (ℓ + r_exp + r_inv + 3)))))| ≤ M_y)
    (hnowrap : P.Δ ℓ * (2 * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val))) + 1) +
      ckksTanhErr P r_exp r_inv c B M_y ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hdev :
      let x' := x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re /
        P.Δ (ℓ + r_exp + r_inv + 3)
      ε_out + (ckksTanhErr P r_exp r_inv c B M_y ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        2 * (|1 - c * (1 + expApprox r_exp (-(2 * x')))| ^ (2 ^ r_inv) /
            (1 + expApprox r_exp (-(2 * x'))) +
          Real.exp (-(2 * x')) * (2 * x') ^ 2 / 2 ^ r_exp /
            ((1 + expApprox r_exp (-(2 * x'))) * (1 + Real.exp (-(2 * x')))))) <
        ‖(Real.tanh x' : ℂ) - (Real.tanh (x r₀) : ℂ)‖)
    (hs : ∀ s_key ∈ secretLaw.support, ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (hin : ∀ e ∈ inErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (hrlk : ∀ k, ∀ e ∈ (rlkErrLaw k).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)) :
    (ckksTanhDecodeErrorGame P r_exp r_inv ℓ c secretLaw (inErrLaw.map (· + shift)) rlkErrLaw x
      ε_out).succProbability = 1 := by
  exact succProbability_scaledSigmoid_shift_eq_one hr_inv P _
    (fun {s} rlk ct => ckksTanh P rlk r_exp s c ℓ ct) Real.tanh
    secretLaw inErrLaw rlkErrLaw x shift r₀ E_in ε_out _ hreal hdev
    (by rintro hm s rfl
        rw [ckksTanhDecodeErrorGame, dite_eq_right (Nat.pos_iff_ne_zero.mp hm)]
        rfl)
    (fun s _ _ _ ct_x h => ckksTanh_congr_rlk P r_exp (s + 1) c ℓ ct_x h)
    hs hin hrlk
    (by rintro s rfl s_key rlk hkeys ct_x v_in hph hE
        exact decrypt_ckksTanh_error_le P (fun _ => hkeys) c ct_x v_in _
          (fun _ => hph) (fun _ => hx) (fun _ => hE) (fun _ => hM_y) hnowrap r₀ hx_le)

/-! ### 4. CKKS SiLU Decoding-Error Game -/

open Classical in
/-- Probabilistic approximate decoding-error game for `ckksSilu`: returns `pure false` at `m = 0`,
samples the single active level `{ℓ + 1}` via `ckksWindowRelinKeyLaw P ℓ 0` at `r_inv = 0`,
samples the `1 + r_inv + r_exp` active levels
`{ℓ + 1} ∪ {ℓ + 3, ..., ℓ + r_inv + 2} ∪ {ℓ + r_inv + 4, ..., ℓ + r_inv + r_exp + 3}` via
`ckksSparseRelinKeyLaw` at `r_inv = s + 1` (filling all inactive and gap levels with the
zero-secret dummy key `⟨fun _ => ⟨0, 0⟩⟩`), encrypts `x` at level `ℓ + r_exp + r_inv + 4`,
evaluates `ckksSilu`, and returns `true` iff some slot decrypts further than `ε_out` from
`silu (x j)`. -/
@[expose] noncomputable def ckksSiluDecodeErrorGame {m : ℕ} (P : LeveledParams m)
    (r_exp r_inv ℓ : ℕ) (c : ℝ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (if r_inv = 0 then 1 else 1 + r_inv + r_exp) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (ε_out : ℝ) : Game :=
  if hm0 : m = 0 then
    pure false
  else
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let _ : NeZero (P.q (ℓ + r_exp + r_inv + 4)) := ⟨(P.q_pos _).ne'⟩
    do
      let s_key ← secretLaw
      let rlk ← match r_inv, rlkErrLaw with
        | 0, rlkErrLaw =>
          ckksWindowRelinKeyLaw P ℓ 0 s_key fun _ => rlkErrLaw ⟨0, by simp⟩
        | s + 1, rlkErrLaw =>
          ckksSparseRelinKeyLaw P
            (fun i : Fin (1 + (s + 1) + r_exp) =>
              if i.val = 0 then ℓ + 1
              else if i.val ≤ s + 1 then ℓ + 2 + i.val else ℓ + 3 + i.val)
            s_key rlkErrLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + r_exp + r_inv + 4))) (2 ^ m))
      let e_in ← inErrLaw
      let ct_x := encrypt (castPoly (q := P.q (ℓ + r_exp + r_inv + 4)) s_key) a
        (encode hm (P.Δ (ℓ + r_exp + r_inv + 4)) (fun j => (x j : ℂ))) e_in
      let ct_out := ckksSilu P rlk r_exp r_inv c ℓ ct_x
      pure (decide (∃ j : Fin (2 ^ m / 2),
        ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
          (castPoly (q := P.q ℓ) s_key) ct_out j - (silu (x j) : ℂ)‖))

/-- Tail union bound for `ckksSiluDecodeErrorGame`: collapses to `0` at `m = 0`; for all
`r_inv : ℕ` (including `r_inv = 0`), charges only the active relinearization levels and guards
only `hM_y` on `r_inv ≠ 0 →`. -/
theorem succProbability_ckksSiluDecodeErrorGame_le {m r_exp r_inv ℓ : ℕ} (P : LeveledParams m)
    (c : ℝ) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (if r_inv = 0 then 1 else 1 + r_inv + r_exp) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) {B M_y E_in ε_out : ℝ}
    (hx : ∀ j, |x j| ≤ B)
    (hx_le : ∀ j, x j ≤ (2 ^ r_exp : ℝ))
    (hM_y : r_inv ≠ 0 → ∀ j, |1 - c * (1 + expApprox r_exp (-x j))| ≤ M_y)
    (hnowrap : m ≠ 0 → P.Δ ℓ * (B * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)))) +
      ckksSiluErr P r_exp r_inv c B M_y ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j,
      ckksSiluErr P r_exp r_inv c B M_y ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        |x j| * (|1 - c * (1 + expApprox r_exp (-x j))| ^ (2 ^ r_inv) /
            (1 + expApprox r_exp (-x j)) +
          Real.exp (-x j) * x j ^ 2 / 2 ^ r_exp /
            ((1 + expApprox r_exp (-x j)) * (1 + Real.exp (-x j)))) ≤ ε_out)
    (δ_s δ_in : ℝ≥0) (δ_rlk : Fin (if r_inv = 0 then 1 else 1 + r_inv + r_exp) → ℝ≥0)
    (hs : m ≠ 0 →
      secretLaw.toOuterMeasure {s_key | ¬ ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ)} ≤ δ_s)
    (hin : m ≠ 0 → inErrLaw.toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in} ≤ δ_in)
    (hrlk : m ≠ 0 → ∀ k,
      (rlkErrLaw k).toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)} ≤ δ_rlk k) :
    (ckksSiluDecodeErrorGame P r_exp r_inv ℓ c secretLaw inErrLaw rlkErrLaw x
      ε_out).succProbability ≤
      if m = 0 then 0
      else δ_s + δ_in +
        ∑ k : Fin (if r_inv = 0 then 1 else 1 + r_inv + r_exp),
          (P.ksLen (if k.val = 0 then ℓ + 1
            else if k.val ≤ r_inv then ℓ + 2 + k.val else ℓ + 3 + k.val) : ℝ≥0) * δ_rlk k := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hm0 : m = 0
  · simp [ckksSiluDecodeErrorGame, hm0]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    rw [ite_eq_right hm0]
    have hno_of s_key rlk (hkeys : P.ValidRelinKeys s_key rlk)
        (a : Negacyclic (ZMod (P.q (ℓ + r_exp + r_inv + 4))) (2 ^ m)) e_in
        (he_ok : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) e_in j‖ ≤ E_in) :
        ¬ ∃ j, ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
          (ckksSilu P rlk r_exp r_inv c ℓ
            (encrypt (castPoly (q := P.q (ℓ + r_exp + r_inv + 4)) s_key) a
              (encode hm (P.Δ (ℓ + r_exp + r_inv + 4)) (fun i => (x i : ℂ))) e_in)) j -
          (silu (x j) : ℂ)‖ := by
      rintro ⟨j, hj⟩
      have hE j' := by
        simpa only [add_zero, map_zero, Pi.zero_apply, mul_zero] using
          embedInt_encode_shift_sub_le hm (P.Δ_pos (ℓ + r_exp + r_inv + 4)).ne'
            (fun i => (x i : ℂ)) e_in 0 he_ok j'
      have hdec := decrypt_ckksSilu_error_le P hkeys c _ _ x
        (phase_encrypt (castPoly (q := P.q (ℓ + r_exp + r_inv + 4)) s_key) a _ _)
        hx hE hM_y (hnowrap hm0) j (hx_le j)
      linarith [hbudget j]
    unfold ckksSiluDecodeErrorGame
    rw [dite_eq_right hm0]
    cases r_inv with
    | zero =>
      refine (toOuterMeasure_relinWindow_bind_le P secretLaw (fun _ => rlkErrLaw ⟨0, by simp⟩)
        {true} _ δ_s δ_in (fun _ => δ_rlk ⟨0, by simp⟩) (hs hm0) (fun _ => hrlk hm0 ⟨0, by simp⟩)
        (fun _ _ _ h => by
          simp only [fun ct_x => ckksSilu_congr_rlk P r_exp 0 c ℓ ct_x fun k hk => by
            rcases hk with rfl | ⟨h0, _⟩
            · exact h (ℓ + 1) le_rfl (by omega)
            · exact absurd rfl h0])
        fun s_key rlk hkeys => ?_).trans_eq (by
          push_cast
          rw [Fin.sum_univ_one, Fin.sum_univ_one]
          simp only [Fin.val_zero, ↓reduceIte, add_zero])
      refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        (ThresholdFHE.toOuterMeasure_bind_tail_le inErrLaw _ _ {true} (err := 0) (hin hm0)
          fun e_in he_ok => ?_).trans_eq (by simp only [add_zero])
      have hno := hno_of s_key rlk hkeys a e_in he_ok
      simp only [Pure.pure, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
        hno, ↓reduceIte, zero_le]
    | succ s =>
      refine (toOuterMeasure_sparseRelin_bind_le P _ secretLaw rlkErrLaw {true} _ δ_s δ_in δ_rlk
        (hs hm0) (hrlk hm0)
        (fun _ _ _ h => by
          simp only [fun ct_x =>
            ckksSilu_congr_rlk P r_exp (s + 1) c ℓ ct_x (siluRelin_level_eq P ℓ r_exp s h)])
        fun s_key rlk hkeys => ?_).trans_eq (by
          push_cast
          ac_rfl)
      refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
        (ThresholdFHE.toOuterMeasure_bind_tail_le inErrLaw _ _ {true} (err := 0) (hin hm0)
          fun e_in he_ok => ?_).trans_eq (by simp only [add_zero])
      have hno := hno_of s_key rlk hkeys a e_in he_ok
      simp only [Pure.pure, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff, decide_eq_true_eq,
        hno, ↓reduceIte, zero_le]

/-- Independent sub-Gaussian specialization of `succProbability_ckksSiluDecodeErrorGame_le`
(uniform `(val_*, μ_*, σ_*)` order; works for all `r_inv : ℕ`, including `r_inv = 0`). -/
theorem succProbability_ckksSiluDecodeErrorGame_le_of_subgaussian
    {m r_exp r_inv ℓ B_in : ℕ} (P : LeveledParams m) (c : ℝ)
    {Ω_s Ω_in Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (val_s : Ω_s → ℤ) (μ_s : Fin (2 ^ m) → PMF Ω_s) (σ_s : ℝ≥0)
    (val_in : Ω_in → ℤ) (μ_in : Fin (2 ^ m) → PMF Ω_in) (σ_in : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ)
    (μ_rlk : Fin (if r_inv = 0 then 1 else 1 + r_inv + r_exp) → Fin (2 ^ m) → PMF Ω_rlk)
    (σ_rlk : ℝ≥0)
    (x : Fin (2 ^ m / 2) → ℝ) {B M_y ε_out : ℝ}
    (hx : ∀ j, |x j| ≤ B)
    (hx_le : ∀ j, x j ≤ (2 ^ r_exp : ℝ))
    (hM_y : r_inv ≠ 0 → ∀ j, |1 - c * (1 + expApprox r_exp (-x j))| ≤ M_y)
    (hnowrap : m ≠ 0 → P.Δ ℓ * (B * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)))) +
      ckksSiluErr P r_exp r_inv c B M_y ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) < (P.q ℓ : ℝ) / 2)
    (hbudget : ∀ j,
      ckksSiluErr P r_exp r_inv c B M_y ℓ
        (((2 ^ m : ℕ) : ℝ) / 2 + ((2 ^ m : ℕ) : ℝ) * (B_in : ℝ)) / P.Δ ℓ +
        |x j| * (|1 - c * (1 + expApprox r_exp (-x j))| ^ (2 ^ r_inv) /
            (1 + expApprox r_exp (-x j)) +
          Real.exp (-x j) * x j ^ 2 / 2 ^ r_exp /
            ((1 + expApprox r_exp (-x j)) * (1 + Real.exp (-x j)))) ≤ ε_out)
    (hsub_s : m ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_s y : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_in : m ≠ 0 →
      ∀ i, HasSubgaussianMGF (fun y => (val_in y : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_rlk : m ≠ 0 → ∀ k i,
      HasSubgaussianMGF (fun y => (val_rlk y : ℝ)) (σ_rlk ^ 2) (μ_rlk k i).toMeasure) :
    (ckksSiluDecodeErrorGame P r_exp r_inv ℓ c
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      (fun k => (Probability.PMF.pi (μ_rlk k)).map fun ω =>
        Negacyclic.ofCoeffs fun i => val_rlk (ω i))
      x ε_out).succProbability ≤
      if m = 0 then 0
      else
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((P.secretBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))) +
        (2 ^ m : ℕ) *
          Real.toNNReal (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))) +
        ((∑ k : Fin (if r_inv = 0 then 1 else 1 + r_inv + r_exp),
          P.ksLen (if k.val = 0 then ℓ + 1
            else if k.val ≤ r_inv then ℓ + 2 + k.val else ℓ + 3 + k.val)) * 2 ^ m : ℕ) *
          Real.toNNReal (2 *
            Real.exp (-((P.kskBound + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2))) := by
  refine (succProbability_ckksSiluDecodeErrorGame_le P c _ _ _ x hx hx_le hM_y hnowrap hbudget
    _ _ _
    (fun hm0 => toOuterMeasure_polyOfCoeffLaw_mul_le val_s μ_s σ_s P.secretBound (hsub_s hm0))
    (fun hm0 => toOuterMeasure_embed_poly_le μ_in val_in σ_in (hsub_in hm0))
    (fun hm0 k => toOuterMeasure_polyOfCoeffLaw_mul_le val_rlk (μ_rlk k) σ_rlk P.kskBound
      (hsub_rlk hm0 k))).trans_eq ?_
  by_cases hm0 : m = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte, ← mul_assoc, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum]

/-- Exact `= 1` polynomial noise-shift sharpness for `ckksSiluDecodeErrorGame` (valid for all
`r_inv : ℕ`, including `r_inv = 0`, where `siluApprox r_exp 0 c x' = x' * c`). Derives `1 ≤ m`
from target slot `r₀`. -/
theorem succProbability_ckksSiluDecodeErrorGame_shift_eq_one {m r_exp r_inv ℓ : ℕ}
    (P : LeveledParams m) (c : ℝ)
    (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkErrLaw : Fin (if r_inv = 0 then 1 else 1 + r_inv + r_exp) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (shift : Negacyclic ℤ (2 ^ m)) (r₀ : Fin (2 ^ m / 2))
    {B M_y E_in ε_out : ℝ}
    (hreal : ∀ j, (embedInt (pow_ne_zero m two_ne_zero) shift j).im = 0)
    (hx : ∀ j,
      |x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + r_exp + r_inv + 4)| ≤ B)
    (hx_le :
      x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re / P.Δ (ℓ + r_exp + r_inv + 4) ≤
        (2 ^ r_exp : ℝ))
    (hM_y : r_inv ≠ 0 → ∀ j,
      |1 - c * (1 + expApprox r_exp
        (-(x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re /
          P.Δ (ℓ + r_exp + r_inv + 4))))| ≤ M_y)
    (hnowrap : P.Δ ℓ * (B * (|c| * ∏ i : Fin r_inv, (1 + M_y ^ (2 ^ i.val)))) +
      ckksSiluErr P r_exp r_inv c B M_y ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) < (P.q ℓ : ℝ) / 2)
    (hdev :
      let x' := x r₀ + (embedInt (pow_ne_zero m two_ne_zero) shift r₀).re /
        P.Δ (ℓ + r_exp + r_inv + 4)
      ε_out + (ckksSiluErr P r_exp r_inv c B M_y ℓ (((2 ^ m : ℕ) : ℝ) / 2 + E_in) / P.Δ ℓ +
        |x'| * (|1 - c * (1 + expApprox r_exp (-x'))| ^ (2 ^ r_inv) /
            (1 + expApprox r_exp (-x')) +
          Real.exp (-x') * x' ^ 2 / 2 ^ r_exp /
            ((1 + expApprox r_exp (-x')) * (1 + Real.exp (-x'))))) <
        ‖(silu x' : ℂ) - (silu (x r₀) : ℂ)‖)
    (hs : ∀ s_key ∈ secretLaw.support, ∀ i, |s_key.coeffs i| ≤ (P.secretBound : ℤ))
    (hin : ∀ e ∈ inErrLaw.support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ E_in)
    (hrlk : ∀ k, ∀ e ∈ (rlkErrLaw k).support, ∀ i, |e.coeffs i| ≤ (P.kskBound : ℤ)) :
    (ckksSiluDecodeErrorGame P r_exp r_inv ℓ c secretLaw (inErrLaw.map (· + shift)) rlkErrLaw x
      ε_out).succProbability = 1 := by
  have hm0 : m ≠ 0 := fun h => (h ▸ r₀ : Fin (2 ^ 0 / 2)).elim0
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
  let x' : Fin (2 ^ m / 2) → ℝ := fun j =>
    x j + (embedInt (pow_ne_zero m two_ne_zero) shift j).re / P.Δ (ℓ + r_exp + r_inv + 4)
  have hex_of s_key rlk (hkeys : P.ValidRelinKeys s_key rlk)
      (a : Negacyclic (ZMod (P.q (ℓ + r_exp + r_inv + 4))) (2 ^ m)) e_in
      (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero)
          (encode hm (P.Δ (ℓ + r_exp + r_inv + 4)) (fun i => (x i : ℂ)) + e_in) j -
        (P.Δ (ℓ + r_exp + r_inv + 4) : ℂ) *
          ((x j : ℂ) + (P.Δ (ℓ + r_exp + r_inv + 4) : ℂ)⁻¹ *
            embedInt (pow_ne_zero m two_ne_zero) shift j)‖ ≤ ((2 ^ m : ℕ) : ℝ) / 2 + E_in) :
      ∃ j, ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksSilu P rlk r_exp r_inv c ℓ
          (encrypt (castPoly (q := P.q (ℓ + r_exp + r_inv + 4)) s_key) a
            (encode hm (P.Δ (ℓ + r_exp + r_inv + 4)) (fun i => (x i : ℂ))) e_in)) j -
        (silu (x j) : ℂ)‖ := by
    have hE' j := by simpa only [← real_embed_shift_slot_eq (hreal j)] using hE j
    have hdec := decrypt_ckksSilu_error_le P hkeys c _ _ x'
      (phase_encrypt (castPoly (q := P.q (ℓ + r_exp + r_inv + 4)) s_key) a _ _)
      hx hE' hM_y hnowrap r₀ hx_le
    exact ⟨r₀, norm_sub_triangle_of_lt hdec hdev⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  unfold ckksSiluDecodeErrorGame
  rw [dite_eq_right hm0]
  cases r_inv with
  | zero =>
    refine (toOuterMeasure_relinWindow_bind_le P secretLaw (fun _ => rlkErrLaw ⟨0, by simp⟩)
      {false} _ 0 0 (fun _ => 0)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
      (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrlk ⟨0, by simp⟩))
      (fun _ _ _ h => by
        simp only [fun ct_x => ckksSilu_congr_rlk P r_exp 0 c ℓ ct_x fun k hk => by
          rcases hk with rfl | ⟨h0, _⟩
          · exact h (ℓ + 1) le_rfl (by omega)
          · exact absurd rfl h0])
      fun s_key rlk hkeys => ?_).trans_eq (by
        simp only [mul_zero, Finset.sum_const_zero, add_zero, ENNReal.coe_zero])
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos (ℓ + r_exp + 0 + 4)).ne' inErrLaw shift
        (fun i => (x i : ℂ)) hin _ fun e_in hE => ?_
    have hex := hex_of s_key rlk hkeys a e_in hE
    simp only [Pure.pure, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
      decide_eq_false_iff_not]
    exact (ite_eq_right (not_not.mpr hex)).le
  | succ s =>
    refine (toOuterMeasure_sparseRelin_bind_le P _ secretLaw rlkErrLaw {false} _ 0 0 (fun _ => 0)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
      (fun k => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hrlk k))
      (fun _ _ _ h => by
        simp only [fun ct_x =>
          ckksSilu_congr_rlk P r_exp (s + 1) c ℓ ct_x (siluRelin_level_eq P ℓ r_exp s h)])
      fun s_key rlk hkeys => ?_).trans_eq (by
        simp only [mul_zero, Finset.sum_const_zero, add_zero, ENNReal.coe_zero])
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      toOuterMeasure_shift_embed_bind_le hm (P.Δ_pos (ℓ + r_exp + (s + 1) + 4)).ne' inErrLaw shift
        (fun i => (x i : ℂ)) hin _ fun e_in hE => ?_
    have hex := hex_of s_key rlk hkeys a e_in hE
    simp only [Pure.pure, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
      decide_eq_false_iff_not]
    exact (ite_eq_right (not_not.mpr hex)).le

/-! ### 5. Closed Non-Degenerate and Boundary Witnesses -/

private noncomputable def witSigParams : LeveledParams 2 where
  q k := 2 ^ (60 + 40 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 40
  Δ_pos _ := by positivity
  scale_step k := by
    push_cast
    rw [show 60 + 40 * (k + 1) = 60 + 40 * k + 40 by linarith, pow_add (2 : ℝ) (60 + 40 * k),
      div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linarith
  b := 10
  ksLen k := 6 + 4 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 7
  secretBound := 7
  freshBound := 4

private def witSigCoinVal (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def witSigCoinLaw (d : ℕ) : PMF (Negacyclic ℤ d) :=
  (Probability.PMF.pi fun _ : Fin d => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun i => witSigCoinVal (ω i)

private theorem witSigCoinLaw_supp {d : ℕ} :
    ∀ e ∈ (witSigCoinLaw d).support, ∀ i, |e.coeffs i| ≤ (7 : ℤ) := by
  intro e he i
  obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  change |witSigCoinVal (ω i)| ≤ 7
  cases ω i <;> decide

private theorem witSigCoinLaw_embed_supp {m : ℕ} :
    ∀ e ∈ (witSigCoinLaw (2 ^ m)).support,
      ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) e j‖ ≤ 2 ^ m * 7 :=
  fun e he j => (norm_embedInt_le (pow_ne_zero m two_ne_zero) e (B := (7 : ℕ))
    (fun i => by exact_mod_cast witSigCoinLaw_supp e he i) j).trans_eq (by
      push_cast
      rfl)

private theorem witSig_weighted_lt_one (C : ℕ) (hC : C < 2 ^ 31) :
    (C : ℝ≥0) *
      Real.toNNReal (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one, Real.coe_toNNReal',
    max_eq_left (by positivity : (0 : ℝ) ≤ 2 * Real.exp _)]
  calc
    (C : ℝ) * (2 * Real.exp (-((7 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))
      = (C : ℝ) * (2 * Real.exp (-32)) := by norm_num
    _ ≤ (C : ℝ) * (2 * (1 / 2 : ℝ) ^ 32) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.exp_le_half_pow 32 (x := -32) (by norm_num)])
          (Nat.cast_nonneg C)
    _ < (2 : ℝ) ^ 31 * (2 * (1 / 2 : ℝ) ^ 32) :=
        mul_lt_mul_of_pos_right (by exact_mod_cast hC) (by norm_num)
    _ = 1 := by norm_num

private theorem witSig_embed_shift_re (j : Fin (2 ^ 2 / 2)) :
    (embedInt (pow_ne_zero 2 two_ne_zero) ((2 ^ 39 : ℤ) • (1 : Negacyclic ℤ (2 ^ 2))) j).re =
      (2 ^ 39 : ℝ) := by
  rw [map_zsmul, map_one]
  norm_num

private theorem witSig_embed_shift_im (j : Fin (2 ^ 2 / 2)) :
    (embedInt (pow_ne_zero 2 two_ne_zero) ((2 ^ 39 : ℤ) • (1 : Negacyclic ℤ (2 ^ 2))) j).im =
      0 := by
  rw [map_zsmul, map_one]
  simp

private theorem witSig_hsub : ∀ _ : Fin (2 ^ 2),
    HasSubgaussianMGF (fun y => (witSigCoinVal y : ℝ)) ((1 : ℝ≥0) ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure :=
  fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin

private noncomputable def witSigSlots (j : Fin (2 ^ 2 / 2)) : ℝ :=
  if j.val = 0 then -(1 / 4) else 1 / 4

private theorem witSig_exp_bounds :
    (5 / 4 : ℝ) < Real.exp (1 / 4) ∧ Real.exp (1 / 4) < 4 / 3 ∧
      (3 / 2 : ℝ) < Real.exp (1 / 2) ∧ Real.exp (1 / 2) < 2 := by
  have hub {t b : ℝ} (ht : 0 < t) (h1 : 1 - t = b) (hb : 0 < b) : Real.exp t < b⁻¹ := by
    have hlt : b < Real.exp (-t) := by
      linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')]
    rw [Real.exp_neg] at hlt
    exact (lt_inv_comm₀ hb (Real.exp_pos t)).mp hlt
  exact ⟨by linarith [Real.add_one_lt_exp (show (1 / 4 : ℝ) ≠ 0 by norm_num)],
    by simpa only [(by norm_num : ((3 / 4 : ℝ))⁻¹ = 4 / 3)] using
      hub (t := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num),
    by linarith [Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)],
    by simpa only [(by norm_num : ((1 / 2 : ℝ))⁻¹ = 2)] using
      hub (t := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem witSig_sigmoid_bounds :
    (5 / 9 : ℝ) < Real.sigmoid (1 / 4) ∧ Real.sigmoid (-(1 / 4)) < 4 / 9 ∧
      (3 / 5 : ℝ) < Real.sigmoid (1 / 2) ∧ Real.sigmoid (-(1 / 2)) < 2 / 5 ∧
      Real.sigmoid (1 / 4) + Real.sigmoid (-(1 / 4)) = 1 := by
  obtain ⟨he14_lo, he14_hi, he12_lo, _⟩ := witSig_exp_bounds
  have hn14 : Real.exp (-(1 / 4)) < 4 / 5 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hn12 : Real.exp (-(1 / 2)) < 2 / 3 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hpos_sg {t a : ℝ} (ha : 0 < a) (h : Real.exp (-t) < a) :
      (1 + a)⁻¹ < Real.sigmoid t := by
    rw [Real.sigmoid_def]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  have hneg_sg {t a : ℝ} (ha : 0 < a) (h : a < Real.exp t) :
      Real.sigmoid (-t) < (1 + a)⁻¹ := by
    rw [Real.sigmoid_def, neg_neg]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  exact ⟨by simpa only [(by norm_num : ((1 : ℝ) + 4 / 5)⁻¹ = 5 / 9)] using
      hpos_sg (by norm_num) hn14,
    by simpa only [(by norm_num : ((1 : ℝ) + 5 / 4)⁻¹ = 4 / 9)] using
      hneg_sg (by norm_num) he14_lo,
    by simpa only [(by norm_num : ((1 : ℝ) + 2 / 3)⁻¹ = 3 / 5)] using
      hpos_sg (by norm_num) hn12,
    by simpa only [(by norm_num : ((1 : ℝ) + 3 / 2)⁻¹ = 2 / 5)] using
      hneg_sg (by norm_num) he12_lo,
    by linarith [Real.sigmoid_neg (1 / 4)]⟩

private theorem witSig_exp_term_le {u d_app E_bound : ℝ} (hd : 0 < d_app)
    (he : Real.exp (-u) / (1 + Real.exp (-u)) ≤ E_bound) :
    Real.exp (-u) * u ^ 2 / 2 ^ 2 / (d_app * (1 + Real.exp (-u))) ≤
      E_bound * u ^ 2 / 4 / d_app := by
  have hmul := mul_le_mul_of_nonneg_right he
    (show 0 ≤ u ^ 2 / 4 / d_app by positivity)
  have heq : Real.exp (-u) / (1 + Real.exp (-u)) * (u ^ 2 / 4 / d_app) =
      Real.exp (-u) * u ^ 2 / 2 ^ 2 / (d_app * (1 + Real.exp (-u))) := by
    have hden : (1 + Real.exp (-u)) ≠ 0 := by positivity
    field_simp [hd.ne', hden]
    ring
  rw [heq] at hmul
  exact hmul.trans_eq (by ring)

private theorem witSig_exp_frac_le {u E_bound : ℝ} (he : Real.exp (-u) ≤ E_bound) :
    Real.exp (-u) / (1 + Real.exp (-u)) ≤ E_bound := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (-u)]

private theorem witSig_sigmoid_count_lt :
    2 ^ 2 + 2 ^ 2 +
      (∑ k : Fin (if (2 : ℕ) = 0 then 0 else 2 + 2),
        witSigParams.ksLen (if k.val < 2 then 0 + 2 + k.val else 0 + 3 + k.val)) *
        2 ^ 2 < 2 ^ 31 := by
  change 2 ^ 2 + 2 ^ 2 +
    (∑ k : Fin 4, (6 + 4 * (if k.val < 2 then 2 + k.val else 3 + k.val))) * 2 ^ 2 < 2 ^ 31
  norm_num [Fin.sum_univ_four]

private theorem witSig_silu_count_lt :
    2 ^ 2 + 2 ^ 2 +
      (∑ k : Fin (if (2 : ℕ) = 0 then 1 else 1 + 2 + 2),
        witSigParams.ksLen (if k.val = 0 then 0 + 1
          else if k.val ≤ 2 then 0 + 2 + k.val else 0 + 3 + k.val)) *
        2 ^ 2 < 2 ^ 31 := by
  change 2 ^ 2 + 2 ^ 2 +
    (∑ k : Fin 5, (6 + 4 * (if k.val = 0 then 1
      else if k.val ≤ 2 then 2 + k.val else 3 + k.val))) * 2 ^ 2 < 2 ^ 31
  norm_num [Fin.sum_univ_five]

private theorem witSig_q_div_succ (k : ℕ) :
    (witSigParams.q k : ℝ) / (witSigParams.q (k + 1) : ℝ) = (1 : ℝ) / 2 ^ 40 := by
  simp only [witSigParams, Nat.cast_pow, Nat.cast_ofNat]
  rw [show 60 + 40 * (k + 1) = (60 + 40 * k) + 40 by omega, pow_add]
  have hpos : (2 : ℝ) ^ (60 + 40 * k) ≠ 0 := by positivity
  field_simp [hpos]
  rw [← pow_add]
  congr 1
  omega

private theorem witSig_mulRescale_nn {k : ℕ} {M₁ M₂ E₁ E₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) :
    0 ≤ mulRescaleErr witSigParams k M₁ M₂ E₁ E₂ := by
  simp only [mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, witSigParams]
  positivity

private theorem witSig_mulRescale_le {k : ℕ} {M₁ M₂ E₁ E₂ Bm₁ Bm₂ Be₁ Be₂ Bo : ℝ}
    (hk : k ≤ 6) (hM₁ : M₁ ≤ Bm₁) (hM₂ : M₂ ≤ Bm₂) (hBm₁ : 0 ≤ Bm₁) (hBm₂ : 0 ≤ Bm₂)
    (hE₁0 : 0 ≤ E₁) (hE₁ : E₁ ≤ Be₁) (hE₂0 : 0 ≤ E₂) (hE₂ : E₂ ≤ Be₂)
    (hfin : Bm₁ * Be₂ + Bm₂ * Be₁ + Be₁ * Be₂ / 2 ^ 40 +
      4 * 34 * 4 * 1023 * 7 / 2 ^ 40 + 58 < Bo) :
    mulRescaleErr witSigParams k M₁ M₂ E₁ E₂ < Bo := by
  have hks : (witSigParams.ksLen (k + 1) : ℝ) ≤ 34 := by
    exact_mod_cast (show witSigParams.ksLen (k + 1) ≤ 34 by
      simp only [witSigParams]
      omega)
  have h1 : M₁ * E₂ ≤ Bm₁ * Be₂ := mul_le_mul hM₁ hE₂ hE₂0 hBm₁
  have h2 : M₂ * E₁ ≤ Bm₂ * Be₁ := mul_le_mul hM₂ hE₁ hE₁0 hBm₂
  have h3 : E₁ * E₂ ≤ Be₁ * Be₂ := mul_le_mul hE₁ hE₂ hE₂0 (hE₁0.trans hE₁)
  simp only [mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, witSig_q_div_succ]
  simp only [witSigParams] at hks ⊢
  norm_num at hks ⊢
  nlinarith

private theorem witSig_exp_err_lt {ℓ : ℕ} {B E_in : ℝ}
    (hℓ : ℓ = 4 ∨ ℓ = 5) (hB0 : 0 ≤ B) (hB : B ≤ 3 / 2)
    (hE0 : 0 ≤ E_in) (hE : E_in ≤ 60) :
    ckksExpErr witSigParams 2 ℓ B E_in < 2 ^ 11 - 1 := by
  set E₀ := expBaseErr witSigParams 2 ℓ B E_in
  have h0 : E₀ < 80 := by
    simp only [E₀, expBaseErr, linCombErr, rescaleNoise, rescaleNoiseOfBound,
      witSig_q_div_succ, Fin.sum_univ_one]
    simp only [witSigParams]
    norm_num
    linarith
  have h0_nn : 0 ≤ E₀ := by
    simp only [E₀, expBaseErr, linCombErr, rescaleNoise, rescaleNoiseOfBound,
      witSigParams, Fin.sum_univ_one]
    positivity
  set E₁ := mulRescaleErr witSigParams (ℓ + 1) (1 + B / 4) (1 + B / 4) E₀ E₀
  have h1 : E₁ < 300 := witSig_mulRescale_le (Bm₁ := 11 / 8) (Bm₂ := 11 / 8) (Be₁ := 80) (Be₂ := 80)
    (by rcases hℓ with rfl | rfl <;> omega)
    (by linarith) (by linarith) (by norm_num) (by norm_num) h0_nn h0.le h0_nn h0.le (by norm_num)
  have h1_nn : 0 ≤ E₁ := witSig_mulRescale_nn (by linarith) (by linarith) h0_nn h0_nn
  have hsq : (1 + B / 4) ^ 2 ≤ (11 / 8 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 := witSig_mulRescale_le (k := ℓ) (Bm₁ := (11 / 8) ^ 2) (Bm₂ := (11 / 8) ^ 2)
    (Be₁ := 300) (Be₂ := 300) (Bo := 2 ^ 11 - 1)
    (by rcases hℓ with rfl | rfl <;> omega) hsq hsq (by norm_num) (by norm_num)
    h1_nn h1.le h1_nn h1.le (by norm_num)
  simpa only [ckksExpErr, repeatSquareErr, Nat.add_zero, (by norm_num : (2 : ℝ) ^ 2 = 4)] using h2

private theorem witSig_linComb_nn {k : ℕ} {α M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) :
    0 ≤ linCombErr witSigParams k ![α] M E := by
  simp only [linCombErr, rescaleNoise, rescaleNoiseOfBound, witSigParams,
    Fin.sum_univ_one, Matrix.cons_val_zero]
  positivity

private theorem witSig_inv_err_lt {ℓ : ℕ} {E_cd : ℝ}
    (hℓ : ℓ = 0 ∨ ℓ = 1) (hcd0 : 0 ≤ E_cd) (hcd : E_cd ≤ 2 ^ 11 - 1 / 2) :
    ckksInvErr witSigParams (1 / 2) 2 (ℓ + 1) E_cd < 2 ^ 14 := by
  have hk2 : ℓ + 2 ≤ 6 := by rcases hℓ with rfl | rfl <;> omega
  have h1 := witSig_mulRescale_le (k := ℓ + 2) (M₁ := 1) (M₂ := 1 + 1 / 2) (E₁ := 1 / 2)
    (E₂ := 1 / 2 + (1 / 2 + E_cd)) (Bm₁ := 1) (Bm₂ := 3 / 2) (Be₁ := 1 / 2) (Be₂ := 2 ^ 11 + 1 / 2)
    (Bo := 2 ^ 12) hk2 le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by linarith) (by linarith) (by norm_num)
  have h2 := witSig_mulRescale_le (k := ℓ + 2) (M₁ := 1 / 2) (M₂ := 1 / 2)
    (E₁ := 1 / 2 + E_cd) (E₂ := 1 / 2 + E_cd) (Bm₁ := 1 / 2) (Bm₂ := 1 / 2)
    (Be₁ := 2 ^ 11) (Be₂ := 2 ^ 11) (Bo := 2 ^ 12 - 1) hk2 le_rfl le_rfl
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num)
  exact witSig_mulRescale_le (k := ℓ + 1) (Bm₁ := 3 / 2) (Bm₂ := 5 / 4)
    (Be₁ := 2 ^ 12) (Be₂ := 2 ^ 12) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (witSig_mulRescale_nn (by norm_num) (by norm_num) (by norm_num) (by linarith)) h1.le
    (add_nonneg (by norm_num) (witSig_mulRescale_nn (by norm_num) (by norm_num)
      (by linarith) (by linarith))) (by linarith) (by norm_num)

private theorem witSig_scaled_err_nn {ℓ : ℕ} {α B E_in : ℝ} (hB0 : 0 ≤ B) (hE0 : 0 ≤ E_in) :
    0 ≤ ckksExpErr witSigParams 2 (ℓ + 4) B E_in ∧
      0 ≤ linCombErr witSigParams (ℓ + 3) ![(1 / 2 : ℝ)] (1 + expApprox 2 B)
        (1 / 2 + ckksExpErr witSigParams 2 (ℓ + 4) B E_in) ∧
      0 ≤ ckksInvErr witSigParams (1 / 2) 2 (ℓ + 1)
        (linCombErr witSigParams (ℓ + 3) ![(1 / 2 : ℝ)] (1 + expApprox 2 B)
          (1 / 2 + ckksExpErr witSigParams 2 (ℓ + 4) B E_in)) ∧
      0 ≤ ckksScaledSigmoidErr witSigParams 2 2 (1 / 2) α B (1 / 2) ℓ E_in := by
  have he : 0 ≤ ckksExpErr witSigParams 2 (ℓ + 4) B E_in := by
    simp only [ckksExpErr, repeatSquareErr, expBaseErr, mulRescaleErr, linCombErr,
      rescaleNoise, rescaleNoiseOfBound, witSigParams]
    positivity
  have hx : 0 ≤ expApprox 2 B := by
    rw [expApprox]
    positivity
  have hc := witSig_linComb_nn (k := ℓ + 3) (α := 1 / 2)
    (M := 1 + expApprox 2 B) (E := 1 / 2 + ckksExpErr witSigParams 2 (ℓ + 4) B E_in)
    (by linarith) (by linarith)
  have hi : 0 ≤ ckksInvErr witSigParams (1 / 2) 2 (ℓ + 1)
      (linCombErr witSigParams (ℓ + 3) ![(1 / 2 : ℝ)] (1 + expApprox 2 B)
        (1 / 2 + ckksExpErr witSigParams 2 (ℓ + 4) B E_in)) :=
    witSig_mulRescale_nn (by norm_num) (by norm_num)
      (witSig_mulRescale_nn (by norm_num) (by norm_num) (by norm_num) (by linarith))
      (add_nonneg (by norm_num)
        (witSig_mulRescale_nn (by norm_num) (by norm_num) (by linarith) (by linarith)))
  exact ⟨he, hc, hi, witSig_linComb_nn (Finset.prod_nonneg fun _ _ => by positivity) hi⟩

private theorem witSig_scaled_err_lt {ℓ : ℕ} {α B E_in : ℝ}
    (hℓ : ℓ = 0 ∨ ℓ = 1) (hα : |α| ≤ 1) (hB0 : 0 ≤ B) (hB : B ≤ 3 / 2)
    (hE0 : 0 ≤ E_in) (hE : E_in ≤ 60) :
    ckksScaledSigmoidErr witSigParams 2 2 (1 / 2) α B (1 / 2) ℓ E_in < 2 ^ 15 := by
  have he_lt := witSig_exp_err_lt (ℓ := ℓ + 4) (by omega) hB0 hB hE0 hE
  obtain ⟨he_nn, hcd_nn, hi_nn, _⟩ := witSig_scaled_err_nn (ℓ := ℓ) (α := α) hB0 hE0
  have hexp_le : expApprox 2 B ≤ 4 := by
    rw [expApprox]
    exact (pow_le_pow_left₀ (by linarith) (by linarith : 1 + B / 2 ^ 2 ≤ 11 / 8) 4).trans
      (by norm_num)
  set E_e := ckksExpErr witSigParams 2 (ℓ + 4) B E_in
  set E_cd := linCombErr witSigParams (ℓ + 3) ![(1 / 2 : ℝ)] (1 + expApprox 2 B) (1 / 2 + E_e)
  have hcd_le : E_cd ≤ 2 ^ 11 - 1 / 2 := by
    simp only [E_cd, linCombErr, rescaleNoise, rescaleNoiseOfBound, witSig_q_div_succ,
      Fin.sum_univ_one, Matrix.cons_val_zero]
    simp only [witSigParams]
    norm_num
    linarith
  have hi_lt := witSig_inv_err_lt hℓ hcd_nn hcd_le
  set E_i := ckksInvErr witSigParams (1 / 2) 2 (ℓ + 1) E_cd
  change linCombErr witSigParams ℓ ![α] (∏ i : Fin 2, (1 + (1 / 2 : ℝ) ^ (2 ^ i.val))) E_i <
    2 ^ 15
  simp only [linCombErr, rescaleNoise, rescaleNoiseOfBound, witSig_q_div_succ,
    Fin.sum_univ_one, Matrix.cons_val_zero, (by norm_num [Fin.prod_univ_two] :
      (∏ i : Fin 2, (1 + (1 / 2 : ℝ) ^ (2 ^ i.val))) = 15 / 8)]
  simp only [witSigParams]
  norm_num
  have h1 : |α| * (15 / 8) ≤ 15 / 8 := by nlinarith
  have h2 : |α| * E_i ≤ E_i := by nlinarith
  linarith

private theorem witSig_silu_err_lt {B : ℝ} (hB0 : 0 ≤ B) (hB : B ≤ 3 / 4) :
    ckksSiluErr witSigParams 2 2 (1 / 2) B (1 / 2) 0
      (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7) < 2 ^ 20 := by
  have hdb : dropLevelsErr witSigParams B 7 1 (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7) < 2 ^ 10 := by
    simp only [dropLevelsErr, dropErr, rescaleNoise, rescaleNoiseOfBound]
    simp only [witSig_q_div_succ]
    simp only [witSigParams]
    norm_num
    linarith
  have hdb0 : 0 ≤ dropLevelsErr witSigParams B 7 1 (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7) := by
    simp only [dropLevelsErr, dropErr, rescaleNoise, rescaleNoiseOfBound, witSigParams]
    positivity
  have hsb : ckksSigmoidErr witSigParams 2 2 (1 / 2) B (1 / 2) 1
      (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7) < 2 ^ 15 :=
    witSig_scaled_err_lt (Or.inr rfl) (by norm_num) hB0 (by linarith) (by norm_num) (by norm_num)
  have hsb0 : 0 ≤ ckksSigmoidErr witSigParams 2 2 (1 / 2) B (1 / 2) 1
      (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7) :=
    (witSig_scaled_err_nn (ℓ := 1) (α := 1 / 2) hB0 (by norm_num)).2.2.2
  have hprod : (|(1 / 2 : ℝ)| * ∏ i : Fin 2, (1 + (1 / 2 : ℝ) ^ (2 ^ i.val))) = 15 / 16 := by
    norm_num [Fin.prod_univ_two]
  dsimp only [ckksSiluErr]
  rw [hprod]
  set E_d := dropLevelsErr witSigParams B 7 1 (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7)
  set E_s := ckksSigmoidErr witSigParams 2 2 (1 / 2) B (1 / 2) 1
    (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7)
  simp only [mulRescaleErr, rescaleNoise, rescaleNoiseOfBound, witSig_q_div_succ]
  simp only [witSigParams]
  norm_num
  have h1 : B * E_s ≤ 3 / 4 * 2 ^ 15 := mul_le_mul hB hsb.le hsb0 (by norm_num)
  have h2 : E_d * E_s ≤ 2 ^ 10 * 2 ^ 15 := mul_le_mul hdb.le hsb.le hsb0 (by norm_num)
  nlinarith

private theorem witSig_err_lt :
    ckksSigmoidErr witSigParams 2 2 (1 / 2) (1 / 4) (1 / 2) 0
      (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7) < 2 ^ 20 ∧
    ckksSigmoidErr witSigParams 2 2 (1 / 2) (3 / 4) (1 / 2) 0
      (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7) < 2 ^ 20 ∧
    ckksTanhErr witSigParams 2 2 (1 / 2) (1 / 4) (1 / 2) 0
      (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7) < 2 ^ 20 ∧
    ckksTanhErr witSigParams 2 2 (1 / 2) (3 / 4) (1 / 2) 0
      (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7) < 2 ^ 20 ∧
    ckksSiluErr witSigParams 2 2 (1 / 2) (1 / 4) (1 / 2) 0
      (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7) < 2 ^ 20 ∧
    ckksSiluErr witSigParams 2 2 (1 / 2) (3 / 4) (1 / 2) 0
      (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7) < 2 ^ 20 := by
  have hs_lo := witSig_scaled_err_lt (ℓ := 0) (α := 1 / 2) (B := 1 / 4)
    (E_in := (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7))
    (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs_hi := witSig_scaled_err_lt (ℓ := 0) (α := 1 / 2) (B := 3 / 4)
    (E_in := (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7))
    (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht_lo := witSig_scaled_err_lt (ℓ := 0) (α := 2 * (1 / 2)) (B := 2 * (1 / 4))
    (E_in := (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7) + (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7))
    (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht_hi := witSig_scaled_err_lt (ℓ := 0) (α := 2 * (1 / 2)) (B := 2 * (3 / 4))
    (E_in := (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7) + (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7))
    (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by
      change ckksScaledSigmoidErr _ _ _ _ _ _ _ _ _ < 2 ^ 20
      linarith,
    by
      change ckksScaledSigmoidErr _ _ _ _ _ _ _ _ _ < 2 ^ 20
      linarith,
    by
      change ckksScaledSigmoidErr _ _ _ _ _ _ _ _ _ + 1 / 2 < 2 ^ 20
      linarith,
    by
      change ckksScaledSigmoidErr _ _ _ _ _ _ _ _ _ + 1 / 2 < 2 ^ 20
      linarith,
    witSig_silu_err_lt (by norm_num) (by norm_num),
    witSig_silu_err_lt (by norm_num) le_rfl⟩

private theorem witSig_shift_eq (l : ℕ) (j : Fin (2 ^ 2 / 2)) :
    witSigSlots j + (embedInt (pow_ne_zero 2 two_ne_zero)
      ((2 ^ 39 : ℤ) • (1 : Negacyclic ℤ (2 ^ 2))) j).re / witSigParams.Δ l =
      witSigSlots j + 1 / 2 := by
  rw [witSig_embed_shift_re, show witSigParams.Δ l = (2 : ℝ) ^ 40 from rfl]
  norm_num

private theorem witSig_prod : (∏ i : Fin 2, (1 + (1 / 2 : ℝ) ^ (2 ^ i.val))) = 15 / 8 := by
  norm_num [Fin.prod_univ_two]

private theorem witSig_q0 : (witSigParams.q 0 : ℝ) = 2 ^ 60 := by norm_num [witSigParams]

private theorem witSig_nowrap_of_lt {c E : ℝ} (hc : c ≤ 3) (hE : E < 2 ^ 20) :
    witSigParams.Δ 0 * c + E < (witSigParams.q 0 : ℝ) / 2 := by
  rw [witSig_q0]
  change (2 : ℝ) ^ 40 * c + E < 2 ^ 60 / 2
  linarith

private theorem witSig_budget_of_lt {E p : ℝ} (hE : E < 2 ^ 20) (hp : p < 1 / 18) :
    E / witSigParams.Δ 0 + p ≤ 1 / 16 := by
  change E / (2 : ℝ) ^ 40 + p ≤ 1 / 16
  linarith

private theorem witSig_dev_of_lt {E p d : ℝ} (hE : E < 2 ^ 20) (hp : p < 1 / 10) (hd : 1 / 5 < d) :
    1 / 16 + (E / witSigParams.Δ 0 + p) < d := by
  change 1 / 16 + (E / (2 : ℝ) ^ 40 + p) < d
  linarith

private theorem witSig_slots_shift_abs (l : ℕ) (j : Fin (2 ^ 2 / 2)) :
    |witSigSlots j + (embedInt (pow_ne_zero 2 two_ne_zero)
      ((2 ^ 39 : ℤ) • (1 : Negacyclic ℤ (2 ^ 2))) j).re / witSigParams.Δ l| ≤ 3 / 4 := by
  rw [witSig_shift_eq]
  fin_cases j <;> norm_num [witSigSlots]

private theorem witSig_slots_shift_My (l : ℕ) (j : Fin (2 ^ 2 / 2)) :
    |1 - (1 / 2 : ℝ) * (1 + expApprox 2 (-(witSigSlots j +
      (embedInt (pow_ne_zero 2 two_ne_zero)
        ((2 ^ 39 : ℤ) • (1 : Negacyclic ℤ (2 ^ 2))) j).re / witSigParams.Δ l)))| ≤ 1 / 2 := by
  rw [witSig_shift_eq]
  fin_cases j <;> norm_num [witSigSlots, expApprox]

private theorem witSig_slots_shift_le (l : ℕ) :
    witSigSlots ⟨0, by decide⟩ + (embedInt (pow_ne_zero 2 two_ne_zero)
      ((2 ^ 39 : ℤ) • (1 : Negacyclic ℤ (2 ^ 2))) ⟨0, by decide⟩).re / witSigParams.Δ l ≤
      (2 ^ 2 : ℝ) := by
  rw [witSig_shift_eq]
  norm_num [witSigSlots]

-- Closed CKKS sigmoid at `m = 2, d = 4, r_exp = 2, r_inv = 2, c = 1 / 2` on `![-1/4, 1/4]`
-- with fair `±1` coin laws (`σ = 1, B = 7`): sub-Gaussian `< 1` and exact `= 1` under
-- `shift = (2 ^ 39 : ℤ) • 1`.
private example :
    let law := witSigCoinLaw (2 ^ 2)
    let rlk : Fin (if (2 : ℕ) = 0 then 0 else 2 + 2) → PMF (Negacyclic ℤ (2 ^ 2)) := fun _ => law
    let shift : Negacyclic ℤ (2 ^ 2) := (2 ^ 39 : ℤ) • 1
    (ckksSigmoidDecodeErrorGame witSigParams 2 2 0 (1 / 2) law law rlk witSigSlots
      (1 / 16)).succProbability < 1 ∧
    (ckksSigmoidDecodeErrorGame witSigParams 2 2 0 (1 / 2) law (law.map (· + shift)) rlk
      witSigSlots (1 / 16)).succProbability = 1 := by
  intro law rlk shift
  obtain ⟨hs14, hsn14, _, _, _⟩ := witSig_sigmoid_bounds
  obtain ⟨_, he14_hi, _, _⟩ := witSig_exp_bounds
  obtain ⟨hEs, hEs', _, _, _, _⟩ := witSig_err_lt
  refine ⟨lt_of_le_of_lt (succProbability_ckksSigmoidDecodeErrorGame_le_of_subgaussian
      (B_in := 7) (B := 1 / 4) (M_y := 1 / 2) witSigParams (1 / 2) witSigCoinVal _ 1
      witSigCoinVal _ 1 witSigCoinVal _ 1 witSigSlots
      (fun _ j => by fin_cases j <;> norm_num [witSigSlots])
      (fun j => by fin_cases j <;> norm_num [witSigSlots])
      (fun _ j => by fin_cases j <;> norm_num [witSigSlots, expApprox])
      (fun _ => by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          witSig_nowrap_of_lt (by norm_num [witSig_prod]) hEs)
      (fun j => by
        have hEt := witSig_exp_term_le (u := witSigSlots j)
          (d_app := 1 + expApprox 2 (-witSigSlots j)) (E_bound := 4 / 3)
          (by fin_cases j <;> norm_num [witSigSlots, expApprox])
          (witSig_exp_frac_le (by
            fin_cases j <;> simp only [witSigSlots, ↓reduceIte, one_ne_zero, neg_neg]
            · linarith
            · exact (Real.exp_le_one_iff.mpr (by norm_num)).trans (by norm_num)))
        have hpoly :
            |1 - (1 / 2 : ℝ) * (1 + expApprox 2 (-witSigSlots j))| ^ (2 ^ 2) /
                (1 + expApprox 2 (-witSigSlots j)) +
              (4 / 3 : ℝ) * witSigSlots j ^ 2 / 4 / (1 + expApprox 2 (-witSigSlots j)) <
              1 / 18 := by fin_cases j <;> norm_num [witSigSlots, expApprox]
        exact witSig_budget_of_lt (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hEs)
          (by linarith))
      (fun _ _ => witSig_hsub) (fun _ _ => witSig_hsub) (fun _ _ => witSig_hsub)) ?_,
    succProbability_ckksSigmoidDecodeErrorGame_shift_eq_one (by decide) (B := 3 / 4)
      (M_y := 1 / 2) (E_in := 2 ^ 2 * 7) witSigParams (1 / 2) law law rlk witSigSlots shift
      ⟨0, by decide⟩ witSig_embed_shift_im (witSig_slots_shift_abs _) (witSig_slots_shift_le _)
      (witSig_slots_shift_My _) (witSig_nowrap_of_lt (by norm_num [witSig_prod]) hEs')
      (by
        dsimp only
        rw [witSig_shift_eq, show witSigSlots ⟨0, by decide⟩ = -(1 / 4) by simp [witSigSlots],
          show -(1 / 4 : ℝ) + 1 / 2 = 1 / 4 by norm_num, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ Real.sigmoid (1 / 4) - Real.sigmoid (-(1 / 4)) by linarith)]
        have hEt := witSig_exp_term_le (u := (1 / 4 : ℝ))
          (d_app := 1 + expApprox 2 (-(1 / 4 : ℝ))) (E_bound := 1)
          (by norm_num [expApprox]) (witSig_exp_frac_le (Real.exp_le_one_iff.mpr (by norm_num)))
        have hpoly : |1 - (1 / 2 : ℝ) * (1 + expApprox 2 (-(1 / 4 : ℝ)))| ^ (2 ^ 2) /
            (1 + expApprox 2 (-(1 / 4 : ℝ))) + (1 : ℝ) * (1 / 4 : ℝ) ^ 2 / 4 /
            (1 + expApprox 2 (-(1 / 4 : ℝ))) < 1 / 64 := by norm_num [expApprox]
        exact (show (1 / 16 : ℝ) + (ckksSigmoidErr witSigParams 2 2 (1 / 2) (3 / 4) (1 / 2) 0
          (((2 ^ 2 : ℕ) : ℝ) / 2 + 2 ^ 2 * 7) / (2 : ℝ) ^ 40 + _) < 1 / 9 by
          linarith).trans (by linarith))
      witSigCoinLaw_supp witSigCoinLaw_embed_supp (fun _ => witSigCoinLaw_supp)⟩
  simp only [(by decide : (2 : ℕ) ≠ 0), or_self, ↓reduceIte,
    show witSigParams.secretBound = 7 from rfl, show witSigParams.kskBound = 7 from rfl]
  simpa only [← add_mul, ← Nat.cast_add] using witSig_weighted_lt_one _ witSig_sigmoid_count_lt

-- Closed CKKS tanh at `m = 2, d = 4, r_exp = 2, r_inv = 2, c = 1 / 2` on `![-1/4, 1/4]`
-- with fair `±1` coin laws (`σ = 1, B = 7`): sub-Gaussian `< 1` and exact `= 1` under
-- `shift = (2 ^ 39 : ℤ) • 1`.
private example :
    let law := witSigCoinLaw (2 ^ 2)
    let rlk : Fin (if (2 : ℕ) = 0 then 0 else 2 + 2) → PMF (Negacyclic ℤ (2 ^ 2)) := fun _ => law
    let shift : Negacyclic ℤ (2 ^ 2) := (2 ^ 39 : ℤ) • 1
    (ckksTanhDecodeErrorGame witSigParams 2 2 0 (1 / 2) law law rlk witSigSlots
      (1 / 16)).succProbability < 1 ∧
    (ckksTanhDecodeErrorGame witSigParams 2 2 0 (1 / 2) law (law.map (· + shift)) rlk
      witSigSlots (1 / 16)).succProbability = 1 := by
  intro law rlk shift
  obtain ⟨_, _, hs12, hsn12, _⟩ := witSig_sigmoid_bounds
  obtain ⟨_, _, _, he12_hi⟩ := witSig_exp_bounds
  obtain ⟨_, _, hEt_lo, hEt_hi, _, _⟩ := witSig_err_lt
  refine ⟨lt_of_le_of_lt (succProbability_ckksTanhDecodeErrorGame_le_of_subgaussian
      (B_in := 7) (B := 1 / 4) (M_y := 1 / 2) witSigParams (1 / 2) witSigCoinVal _ 1
      witSigCoinVal _ 1 witSigCoinVal _ 1 witSigSlots
      (fun _ j => by fin_cases j <;> norm_num [witSigSlots])
      (fun j => by fin_cases j <;> norm_num [witSigSlots])
      (fun _ j => by fin_cases j <;> norm_num [witSigSlots, expApprox])
      (fun _ => by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          witSig_nowrap_of_lt (by norm_num [witSig_prod]) hEt_lo)
      (fun j => by
        have hEt := witSig_exp_term_le (u := 2 * witSigSlots j)
          (d_app := 1 + expApprox 2 (-(2 * witSigSlots j))) (E_bound := 2 / 3)
          (by fin_cases j <;> norm_num [witSigSlots, expApprox])
          (by
            rw [div_le_iff₀ (by positivity)]
            fin_cases j <;> simp only [witSigSlots, ↓reduceIte, one_ne_zero]
            · rw [show -(2 * -(1 / 4 : ℝ)) = 1 / 2 by norm_num]
              linarith
            · linarith [Real.exp_le_one_iff.mpr (show -(2 * (1 / 4 : ℝ)) ≤ 0 by norm_num)])
        have hpoly : 2 * (|1 - (1 / 2 : ℝ) * (1 + expApprox 2 (-(2 * witSigSlots j)))| ^ (2 ^ 2) /
            (1 + expApprox 2 (-(2 * witSigSlots j))) +
            (2 / 3 : ℝ) * (2 * witSigSlots j) ^ 2 / 4 /
              (1 + expApprox 2 (-(2 * witSigSlots j)))) < 1 / 18 := by
          fin_cases j <;> norm_num [witSigSlots, expApprox]
        exact witSig_budget_of_lt (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hEt_lo)
          (by linarith))
      (fun _ _ => witSig_hsub) (fun _ _ => witSig_hsub) (fun _ _ => witSig_hsub)) ?_,
    succProbability_ckksTanhDecodeErrorGame_shift_eq_one (by decide) (B := 3 / 4)
      (M_y := 1 / 2) (E_in := 2 ^ 2 * 7) witSigParams (1 / 2) law law rlk witSigSlots shift
      ⟨0, by decide⟩ witSig_embed_shift_im (witSig_slots_shift_abs _)
      (by rw [witSig_shift_eq]
          norm_num [witSigSlots])
      (fun j => by rw [witSig_shift_eq]
                   fin_cases j <;> norm_num [witSigSlots, expApprox])
      (witSig_nowrap_of_lt (by norm_num [witSig_prod]) hEt_hi)
      (by
        dsimp only
        rw [witSig_shift_eq, show witSigSlots ⟨0, by decide⟩ = -(1 / 4) by simp [witSigSlots],
          show -(1 / 4 : ℝ) + 1 / 2 = 1 / 4 by norm_num, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        have ht_diff : (2 / 5 : ℝ) < Real.tanh (1 / 4) - Real.tanh (-(1 / 4)) := by
          simp only [tanh_eq_two_mul_sigmoid_sub_one, show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num,
            show 2 * -(1 / 4 : ℝ) = -(1 / 2) by norm_num]
          linarith
        rw [abs_of_nonneg (show 0 ≤ Real.tanh (1 / 4) - Real.tanh (-(1 / 4)) by linarith)]
        have hEt := witSig_exp_term_le (u := 2 * (1 / 4 : ℝ))
          (d_app := 1 + expApprox 2 (-(2 * (1 / 4 : ℝ)))) (E_bound := 1)
          (by norm_num [expApprox]) (witSig_exp_frac_le (Real.exp_le_one_iff.mpr (by norm_num)))
        have hpoly : 2 * (|1 - (1 / 2 : ℝ) * (1 + expApprox 2 (-(2 * (1 / 4 : ℝ))))| ^ (2 ^ 2) /
            (1 + expApprox 2 (-(2 * (1 / 4 : ℝ)))) + (1 : ℝ) * (2 * (1 / 4 : ℝ)) ^ 2 / 4 /
            (1 + expApprox 2 (-(2 * (1 / 4 : ℝ))))) < 1 / 10 := by norm_num [expApprox]
        exact witSig_dev_of_lt hEt_hi (by linarith) (by linarith))
      witSigCoinLaw_supp witSigCoinLaw_embed_supp (fun _ => witSigCoinLaw_supp)⟩
  simp only [(by decide : (2 : ℕ) ≠ 0), or_self, ↓reduceIte,
    show witSigParams.secretBound = 7 from rfl, show witSigParams.kskBound = 7 from rfl]
  simpa only [← add_mul, ← Nat.cast_add] using witSig_weighted_lt_one _ witSig_sigmoid_count_lt

-- Closed CKKS SiLU at `m = 2, d = 4, r_exp = 2, r_inv = 2, c = 1 / 2` on `![-1/4, 1/4]`
-- with fair `±1` coin laws (`σ = 1, B = 7`): sub-Gaussian `< 1` and exact `= 1` under
-- `shift = (2 ^ 39 : ℤ) • 1`.
private example :
    let law := witSigCoinLaw (2 ^ 2)
    let rlk : Fin (if (2 : ℕ) = 0 then 1 else 1 + 2 + 2) → PMF (Negacyclic ℤ (2 ^ 2)) :=
      fun _ => law
    let shift : Negacyclic ℤ (2 ^ 2) := (2 ^ 39 : ℤ) • 1
    (ckksSiluDecodeErrorGame witSigParams 2 2 0 (1 / 2) law law rlk witSigSlots
      (1 / 16)).succProbability < 1 ∧
    (ckksSiluDecodeErrorGame witSigParams 2 2 0 (1 / 2) law (law.map (· + shift)) rlk
      witSigSlots (1 / 16)).succProbability = 1 := by
  intro law rlk shift
  obtain ⟨_, _, _, _, hsum_sig⟩ := witSig_sigmoid_bounds
  obtain ⟨_, he14_hi, _, _⟩ := witSig_exp_bounds
  obtain ⟨_, _, _, _, hEu, hEu'⟩ := witSig_err_lt
  refine ⟨lt_of_le_of_lt (succProbability_ckksSiluDecodeErrorGame_le_of_subgaussian
      (B_in := 7) (B := 1 / 4) (M_y := 1 / 2) witSigParams (1 / 2) witSigCoinVal _ 1
      witSigCoinVal _ 1 witSigCoinVal _ 1 witSigSlots
      (fun j => by fin_cases j <;> norm_num [witSigSlots])
      (fun j => by fin_cases j <;> norm_num [witSigSlots])
      (fun _ j => by fin_cases j <;> norm_num [witSigSlots, expApprox])
      (fun _ => by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          witSig_nowrap_of_lt (by norm_num [witSig_prod]) hEu)
      (fun j => by
        have hEt := witSig_exp_term_le (u := witSigSlots j)
          (d_app := 1 + expApprox 2 (-witSigSlots j)) (E_bound := 4 / 3)
          (by fin_cases j <;> norm_num [witSigSlots, expApprox])
          (witSig_exp_frac_le (by
            fin_cases j <;> simp only [witSigSlots, ↓reduceIte, one_ne_zero, neg_neg]
            · linarith
            · exact (Real.exp_le_one_iff.mpr (by norm_num)).trans (by norm_num)))
        have hpoly : |witSigSlots j| *
            (|1 - (1 / 2 : ℝ) * (1 + expApprox 2 (-witSigSlots j))| ^ (2 ^ 2) /
              (1 + expApprox 2 (-witSigSlots j)) +
              (4 / 3 : ℝ) * witSigSlots j ^ 2 / 4 / (1 + expApprox 2 (-witSigSlots j))) <
            1 / 18 := by fin_cases j <;> norm_num [witSigSlots, expApprox]
        have := mul_le_mul_of_nonneg_left (add_le_add_right hEt
          (|1 - (1 / 2 : ℝ) * (1 + expApprox 2 (-witSigSlots j))| ^ (2 ^ 2) /
            (1 + expApprox 2 (-witSigSlots j)))) (abs_nonneg (witSigSlots j))
        exact witSig_budget_of_lt (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hEu)
          (by linarith))
      (fun _ => witSig_hsub) (fun _ => witSig_hsub) (fun _ _ => witSig_hsub)) ?_,
    succProbability_ckksSiluDecodeErrorGame_shift_eq_one (B := 3 / 4) (M_y := 1 / 2)
      (E_in := 2 ^ 2 * 7) witSigParams (1 / 2) law law rlk witSigSlots shift ⟨0, by decide⟩
      witSig_embed_shift_im (witSig_slots_shift_abs _) (witSig_slots_shift_le _)
      (fun _ => witSig_slots_shift_My _) (witSig_nowrap_of_lt (by norm_num [witSig_prod]) hEu')
      (by
        dsimp only
        rw [witSig_shift_eq, show witSigSlots ⟨0, by decide⟩ = -(1 / 4) by simp [witSigSlots],
          show -(1 / 4 : ℝ) + 1 / 2 = 1 / 4 by norm_num, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs,
          show silu (1 / 4) - silu (-(1 / 4)) = 1 / 4 by
            simp only [silu]
            linarith,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        have hEt := witSig_exp_term_le (u := (1 / 4 : ℝ))
          (d_app := 1 + expApprox 2 (-(1 / 4 : ℝ))) (E_bound := 1)
          (by norm_num [expApprox]) (witSig_exp_frac_le (Real.exp_le_one_iff.mpr (by norm_num)))
        have hpoly : |(1 / 4 : ℝ)| * (|1 - (1 / 2 : ℝ) * (1 + expApprox 2 (-(1 / 4 : ℝ)))| ^
            (2 ^ 2) / (1 + expApprox 2 (-(1 / 4 : ℝ))) + (1 : ℝ) * (1 / 4 : ℝ) ^ 2 / 4 /
            (1 + expApprox 2 (-(1 / 4 : ℝ)))) < 1 / 64 := by norm_num [expApprox]
        exact witSig_dev_of_lt hEu' (by linarith) (by norm_num))
      witSigCoinLaw_supp witSigCoinLaw_embed_supp (fun _ => witSigCoinLaw_supp)⟩
  simp only [(by decide : (2 : ℕ) ≠ 0), ↓reduceIte,
    show witSigParams.secretBound = 7 from rfl, show witSigParams.kskBound = 7 from rfl]
  simpa only [← add_mul, ← Nat.cast_add] using witSig_weighted_lt_one _ witSig_silu_count_lt

-- Boundary witnesses: `r_inv = 0` for `ckksSigmoid`/`ckksTanh` with universal `secretLaw`,
-- `inErrLaw`, `rlkErrLaw`; `r_inv = 0` for `ckksSilu` with deterministic `PMF.pure 0` error laws;
-- and `m = 0` short-circuit `= 0` for all three games even at `ε_out = -1`.
private example (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ 2)))
    (rlk0 : Fin (if (0 : ℕ) = 0 then 0 else 0 + 2) → PMF (Negacyclic ℤ (2 ^ 2)))
    (s0 e0 : PMF (Negacyclic ℤ (2 ^ 0)))
    (rlk0s : Fin (if (2 : ℕ) = 0 then 0 else 2 + 2) → PMF (Negacyclic ℤ (2 ^ 0)))
    (rlk0u : Fin (if (2 : ℕ) = 0 then 1 else 1 + 2 + 2) → PMF (Negacyclic ℤ (2 ^ 0)))
    (P0 : LeveledParams 0) :
    (ckksSigmoidDecodeErrorGame witSigParams 2 0 0 (1 / 2) secretLaw inErrLaw rlk0
      (fun _ => 0) (1 / 16)).succProbability = 0 ∧
    (ckksTanhDecodeErrorGame witSigParams 2 0 0 (1 / 2) secretLaw inErrLaw rlk0
      (fun _ => 0) (1 / 16)).succProbability = 0 ∧
    (ckksSiluDecodeErrorGame witSigParams 2 0 0 (1 / 2) (PMF.pure 0) (PMF.pure 0)
      (fun _ => PMF.pure 0) (fun _ => 0) (1 / 16)).succProbability = 0 ∧
    (ckksSigmoidDecodeErrorGame P0 2 2 0 (1 / 2) s0 e0 rlk0s Fin.elim0 (-1)).succProbability = 0 ∧
    (ckksTanhDecodeErrorGame P0 2 2 0 (1 / 2) s0 e0 rlk0s Fin.elim0 (-1)).succProbability = 0 ∧
    (ckksSiluDecodeErrorGame P0 2 2 0 (1 / 2) s0 e0 rlk0u Fin.elim0 (-1)).succProbability = 0 := by
  have hp0_s : (PMF.pure (0 : Negacyclic ℤ (2 ^ 2))).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (witSigParams.secretBound : ℤ)} ≤ (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he i => by
      rw [(PMF.mem_support_pure_iff 0 e).mp he]
      simp
  have hp0_k : (PMF.pure (0 : Negacyclic ℤ (2 ^ 2))).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (witSigParams.kskBound : ℤ)} ≤ (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he i => by
      rw [(PMF.mem_support_pure_iff 0 e).mp he]
      simp
  have hp0_e : (PMF.pure (0 : Negacyclic ℤ (2 ^ 2))).toOuterMeasure
      {e | ¬ ∀ j : Fin (2 ^ 2 / 2), ‖embedInt (pow_ne_zero 2 two_ne_zero) e j‖ ≤ (0 : ℝ)} ≤
      (0 : ℝ≥0) :=
    ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he j => by
      rw [(PMF.mem_support_pure_iff 0 e).mp he]
      simp
  refine ⟨le_antisymm ?_ (by simp), le_antisymm ?_ (by simp), le_antisymm ?_ (by simp),
    ?_, ?_, ?_⟩
  · simpa only [or_true, ↓reduceIte, ENNReal.coe_zero] using
      succProbability_ckksSigmoidDecodeErrorGame_le witSigParams (1 / 2) secretLaw inErrLaw rlk0
        (fun _ => 0) (B := 0) (M_y := 0) (E_in := 0) (ε_out := 1 / 16)
        (fun h => absurd rfl h) (fun _ => by norm_num) (fun h => absurd rfl h)
        (fun _ => by norm_num [ckksSigmoidErr, ckksScaledSigmoidErr, witSigParams])
        (fun _ => by norm_num [ckksSigmoidErr, ckksScaledSigmoidErr, witSigParams, expApprox])
        0 0 Fin.elim0 (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ k => k.elim0)
  · simpa only [or_true, ↓reduceIte, ENNReal.coe_zero] using
      succProbability_ckksTanhDecodeErrorGame_le witSigParams (1 / 2) secretLaw inErrLaw rlk0
        (fun _ => 0) (B := 0) (M_y := 0) (E_in := 0) (ε_out := 1 / 16)
        (fun h => absurd rfl h) (fun _ => by norm_num) (fun h => absurd rfl h)
        (fun _ => by norm_num [ckksTanhErr, ckksScaledSigmoidErr, witSigParams])
        (fun _ => by norm_num [ckksTanhErr, ckksScaledSigmoidErr, witSigParams, expApprox])
        0 0 Fin.elim0 (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ k => k.elim0)
  · simpa only [(by decide : (2 : ℕ) ≠ 0), ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero,
      ENNReal.coe_zero] using
      succProbability_ckksSiluDecodeErrorGame_le witSigParams (1 / 2) (PMF.pure 0) (PMF.pure 0)
        (fun _ => PMF.pure 0) (fun _ => 0) (B := 0) (M_y := 0) (E_in := 0) (ε_out := 1 / 16)
        (fun _ => by norm_num) (fun _ => by norm_num) (fun h => absurd rfl h)
        (fun _ => by
          simp only [ckksSiluErr, ckksSigmoidErr, ckksScaledSigmoidErr, dropLevelsErr,
            mulRescaleErr, dropErr, rescaleNoise, rescaleNoiseOfBound]
          simp only [witSig_q_div_succ]
          simp only [witSigParams]
          norm_num)
        (fun _ => by
          simp only [ckksSiluErr, ckksSigmoidErr, ckksScaledSigmoidErr, dropLevelsErr,
            mulRescaleErr, dropErr, rescaleNoise, rescaleNoiseOfBound]
          simp only [witSig_q_div_succ]
          simp only [witSigParams]
          norm_num)
        0 0 (fun _ => 0) (fun _ => hp0_s) (fun _ => hp0_e) (fun _ _ => hp0_k)
  · rw [ckksSigmoidDecodeErrorGame, dite_eq_left rfl]
    exact Game.succProbability_pure_false
  · rw [ckksTanhDecodeErrorGame, dite_eq_left rfl]
    exact Game.succProbability_pure_false
  · rw [ckksSiluDecodeErrorGame, dite_eq_left rfl]
    exact Game.succProbability_pure_false

-- Relinearization-key isolation witnesses for Sigmoid, Tanh, and SiLU (inactive levels, internal
-- gaps `4` and `2`/`5`, active `IsKSK` support, and direct definitional coupling to all three
-- decoding-error games).
open Classical in
private example {m : ℕ} (hm0 : m ≠ 0) (P : LeveledParams m) (r_exp r_inv s ℓ : ℕ) (c : ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (secretLaw inErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (rlkSig : Fin (if s + 1 = 0 then 0 else s + 1 + r_exp) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkSilu : Fin (if r_inv = 0 then 1 else 1 + r_inv + r_exp) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkSig2 : Fin (1 + 1 + 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkSilu0 : Fin 1 → PMF (Negacyclic ℤ (2 ^ m)))
    (rlkSilu2 : Fin (1 + (1 + 1) + 2) → PMF (Negacyclic ℤ (2 ^ m)))
    (x : Fin (2 ^ m / 2) → ℝ) (ε_out : ℝ) :
    let sigLaw (r_e s' ℓ' : ℕ) (sk : Negacyclic ℤ (2 ^ m))
        (err : Fin (s' + 1 + r_e) → PMF (Negacyclic ℤ (2 ^ m))) :=
      ckksSparseRelinKeyLaw P
        (fun i : Fin (s' + 1 + r_e) => if i.val < s' + 1 then ℓ' + 2 + i.val else ℓ' + 3 + i.val)
        sk err
    let siluLaw (r_e r_i ℓ' : ℕ) (sk : Negacyclic ℤ (2 ^ m))
        (err : Fin (if r_i = 0 then 1 else 1 + r_i + r_e) → PMF (Negacyclic ℤ (2 ^ m))) :=
      match r_i, err with
      | 0, err => ckksWindowRelinKeyLaw P ℓ' 0 sk fun _ => err ⟨0, by simp⟩
      | s' + 1, err =>
        ckksSparseRelinKeyLaw P
          (fun i : Fin (1 + (s' + 1) + r_e) =>
            if i.val = 0 then ℓ' + 1
            else if i.val ≤ s' + 1 then ℓ' + 2 + i.val else ℓ' + 3 + i.val)
          sk err
    (∀ k ∈ ({0, 1, 4, 7} : Set ℕ),
      (sigLaw 2 1 0 s_key rlkSig2).map (fun rlk => rlk k) = PMF.pure ⟨fun _ => ⟨0, 0⟩⟩) ∧
    (∀ k ∈ ({0, 2} : Set ℕ),
      (siluLaw 2 0 0 s_key rlkSilu0).map (fun rlk => rlk k) = PMF.pure ⟨fun _ => ⟨0, 0⟩⟩) ∧
    (∀ k ∈ ({0, 2, 5, 8} : Set ℕ),
      (siluLaw 2 2 0 s_key rlkSilu2).map (fun rlk => rlk k) = PMF.pure ⟨fun _ => ⟨0, 0⟩⟩) ∧
    (∀ rlk ∈ (sigLaw 2 1 0 s_key rlkSig2).support,
      let _ : NeZero (P.q 2) := ⟨(P.q_pos 2).ne'⟩
      let _ : NeZero (P.q 5) := ⟨(P.q_pos 5).ne'⟩
      (∃ e, IsKSK P.b (castPoly s_key) ((castPoly s_key) ^ 2) (rlk 2) e ∧
        ∀ j, e j ∈ (rlkSig2 ⟨0, by decide⟩).support) ∧
      (∃ e, IsKSK P.b (castPoly s_key) ((castPoly s_key) ^ 2) (rlk 5) e ∧
        ∀ j, e j ∈ (rlkSig2 ⟨2, by decide⟩).support)) ∧
    (∀ rlk ∈ (siluLaw 2 2 0 s_key rlkSilu2).support,
      let _ : NeZero (P.q 1) := ⟨(P.q_pos 1).ne'⟩
      let _ : NeZero (P.q 3) := ⟨(P.q_pos 3).ne'⟩
      (∃ e, IsKSK P.b (castPoly s_key) ((castPoly s_key) ^ 2) (rlk 1) e ∧
        ∀ j, e j ∈ (rlkSilu2 ⟨0, by decide⟩).support) ∧
      (∃ e, IsKSK P.b (castPoly s_key) ((castPoly s_key) ^ 2) (rlk 3) e ∧
        ∀ j, e j ∈ (rlkSilu2 ⟨1, by decide⟩).support)) ∧
    (let hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
     let _ : NeZero (P.q (ℓ + r_exp + (s + 1) + 3)) := ⟨(P.q_pos _).ne'⟩
     ckksSigmoidDecodeErrorGame P r_exp (s + 1) ℓ c secretLaw inErrLaw rlkSig x ε_out =
       do
         let s_key ← secretLaw
         let rlk ← sigLaw r_exp s ℓ s_key rlkSig
         let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + r_exp + (s + 1) + 3))) (2 ^ m))
         let e_in ← inErrLaw
         let ct_x := encrypt (castPoly (q := P.q (ℓ + r_exp + (s + 1) + 3)) s_key) a
           (encode hm (P.Δ (ℓ + r_exp + (s + 1) + 3)) (fun j => (x j : ℂ))) e_in
         let ct_out := ckksSigmoid P rlk r_exp (s + 1) c ℓ ct_x
         pure (decide (∃ j : Fin (2 ^ m / 2),
           ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
             (castPoly (q := P.q ℓ) s_key) ct_out j - (Real.sigmoid (x j) : ℂ)‖))) ∧
    (let hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
     let _ : NeZero (P.q (ℓ + r_exp + (s + 1) + 3)) := ⟨(P.q_pos _).ne'⟩
     ckksTanhDecodeErrorGame P r_exp (s + 1) ℓ c secretLaw inErrLaw rlkSig x ε_out =
       do
         let s_key ← secretLaw
         let rlk ← sigLaw r_exp s ℓ s_key rlkSig
         let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + r_exp + (s + 1) + 3))) (2 ^ m))
         let e_in ← inErrLaw
         let ct_x := encrypt (castPoly (q := P.q (ℓ + r_exp + (s + 1) + 3)) s_key) a
           (encode hm (P.Δ (ℓ + r_exp + (s + 1) + 3)) (fun j => (x j : ℂ))) e_in
         let ct_out := ckksTanh P rlk r_exp (s + 1) c ℓ ct_x
         pure (decide (∃ j : Fin (2 ^ m / 2),
           ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
             (castPoly (q := P.q ℓ) s_key) ct_out j - (Real.tanh (x j) : ℂ)‖))) ∧
    (let hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
     let _ : NeZero (P.q (ℓ + r_exp + r_inv + 4)) := ⟨(P.q_pos _).ne'⟩
     ckksSiluDecodeErrorGame P r_exp r_inv ℓ c secretLaw inErrLaw rlkSilu x ε_out =
       do
         let s_key ← secretLaw
         let rlk ← siluLaw r_exp r_inv ℓ s_key rlkSilu
         let a ← PMF.uniformOfFintype (Negacyclic (ZMod (P.q (ℓ + r_exp + r_inv + 4))) (2 ^ m))
         let e_in ← inErrLaw
         let ct_x := encrypt (castPoly (q := P.q (ℓ + r_exp + r_inv + 4)) s_key) a
           (encode hm (P.Δ (ℓ + r_exp + r_inv + 4)) (fun j => (x j : ℂ))) e_in
         let ct_out := ckksSilu P rlk r_exp r_inv c ℓ ct_x
         pure (decide (∃ j : Fin (2 ^ m / 2),
           ε_out < ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
             (castPoly (q := P.q ℓ) s_key) ct_out j - (silu (x j) : ℂ)‖))) := by
  intro sigLaw siluLaw
  have hinjSig : Function.Injective (fun i : Fin (1 + 1 + 2) =>
      if i.val < 1 + 1 then 0 + 2 + i.val else 0 + 3 + i.val) := by
    intro a b h
    dsimp only at h
    apply Fin.ext
    split_ifs at h <;> omega
  have hinjSilu : Function.Injective (fun i : Fin (1 + (1 + 1) + 2) =>
      if i.val = 0 then 0 + 1 else if i.val ≤ 1 + 1 then 0 + 2 + i.val else 0 + 3 + i.val) := by
    intro a b h
    dsimp only at h
    apply Fin.ext
    split_ifs at h <;> omega
  refine ⟨?_, ?_, ?_, fun rlk hmem => ⟨?_, ?_⟩, fun rlk hmem => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro k (rfl | rfl | rfl | rfl) <;>
      exact ckksSparseRelinKeyLaw_map_off_schedule P _ s_key rlkSig2 _ fun ⟨v, hv⟩ => by
        dsimp only
        split_ifs <;> omega
  · rintro k (rfl | rfl) <;>
      exact ckksWindowRelinKeyLaw_map_inactive P s_key _ _ (by omega)
  · rintro k (rfl | rfl | rfl | rfl) <;>
      exact ckksSparseRelinKeyLaw_map_off_schedule P _ s_key rlkSilu2 _ fun ⟨v, hv⟩ => by
        dsimp only
        split_ifs <;> omega
  · exact exists_isKSK_of_mem_support_ckksSparseRelinKeyLaw P hinjSig s_key rlkSig2 hmem
      ⟨0, by decide⟩
  · exact exists_isKSK_of_mem_support_ckksSparseRelinKeyLaw P hinjSig s_key rlkSig2 hmem
      ⟨2, by decide⟩
  · exact exists_isKSK_of_mem_support_ckksSparseRelinKeyLaw P hinjSilu s_key rlkSilu2 hmem
      ⟨0, by decide⟩
  · exact exists_isKSK_of_mem_support_ckksSparseRelinKeyLaw P hinjSilu s_key rlkSilu2 hmem
      ⟨1, by decide⟩
  · simp only [ckksSigmoidDecodeErrorGame, hm0, ↓reduceDIte, sigLaw]
  · simp only [ckksTanhDecodeErrorGame, hm0, ↓reduceDIte, sigLaw]
  · cases r_inv <;> simp only [ckksSiluDecodeErrorGame, hm0, ↓reduceDIte, siluLaw]

end Cslib.Crypto.RLWE.CKKS
