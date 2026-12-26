/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Compare
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.GamePeel
import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Games and Sub-Gaussian Bounds for BGV Comparison

Extends `CslibFrontier/Crypto/Computational/RLWE/BGV/Compare.lean` with secret-bound-free
probabilistic decoding-error games, generic tail-union bounds, independent sub-Gaussian coefficient
tail specializations, and exact `= 1` input-error-shift sharpness theorems for homomorphic equality
(`bgvEq`), sign (`bgvSign`), and half-range strict less-than (`bgvLt`) (background:
[BrakerskiGentryVaikuntanathan2014], [SmartVercauteren2014], [Hoeffding1963], [Vershynin2018]):

1. **Equality** (`bgvEqDecodeErrorGame`): samples an arbitrary secret `s ← secretLaw` in
   `Negacyclic (ZMod q) d`, a `t`-scaled relinearization key only when `3 ≤ t`, and two fresh
   encryptions of `m_a, m_b`, checking whether `BGV.decrypt t s` of `bgvEq` disagrees with
   `Polynomial.aeval (m_a - m_b) (eqPoly t)`.
2. **Sign** (`bgvSignDecodeErrorGame`): samples an arbitrary secret `s ← secretLaw`, a `t`-scaled
   relinearization key only when `5 ≤ t`, and a fresh encryption of `m`, checking whether
   `BGV.decrypt t s` of `bgvSign` disagrees with `Polynomial.aeval m (signPoly t)`.
3. **Strict half-range less-than** (`bgvLtDecodeErrorGame`): samples an arbitrary secret
   `s ← secretLaw`, a `t`-scaled relinearization key, and two fresh encryptions of `m_a, m_b`,
   checking whether `BGV.decrypt t s` of `bgvLt` disagrees with
   `Polynomial.aeval (m_b - m_a) (ltPoly t)`.

## Scope

* Complements `CslibFrontier/Crypto/Computational/RLWE/BGV/Compare.lean` (deterministic
  `bgvEq`, `bgvSign`, `bgvLt` and secret-bound-free worst-case `ℓ_∞` noise bounds) and mirrors
  `CslibFrontier/Crypto/Computational/RLWE/BGV/PolyEvalBSGSNoise.lean` and
  `CslibFrontier/Crypto/Computational/RLWE/BFV/CompareNoise.lean`.
* Because `bgv{Eq,Sign,Lt}Noise` carry no secret-key norm bound, `secretLaw` is an arbitrary `PMF`
  on `Negacyclic (ZMod q) d` and no secret tail is charged.
* `bgvEqDecodeErrorGame` and its `_le`, `_le_of_subgaussian`, and `_shift_eq_one` theorems require
  no `[NeZero t]` (at `t = 0`, `eqPoly 0 = 0` and `bgvEq 0` returns `0`; for `_shift_eq_one`, `hne`
  already rules out `d = 0 ∨ t ≤ 1`). `bgvSign*` and `bgvLt*` derive `NeZero t` from `Odd t`.
* Relinearization hypotheses (`hq_decomp`, `hksk`/`hsub_ksk`, `hksk_supp`) are guarded sharply:
  `3 ≤ t →` for `bgvEq` (with `d ≠ 0 →` on `_le*`), `5 ≤ t →` for `bgvSign` (with `d ≠ 0 →` on
  `_le*`), and `d ≠ 0 → 3 ≤ t →` for `bgvLt` on `_le*` (unguarded on `_shift_eq_one`, where `Odd t`
  and `hne` force `3 ≤ t`).
* Shift-sharpness theorems reuse `BGV.phase_encrypt_add_shift` with shift `((q / t : ℕ) : ℤ) • u`
  (`‖u‖_∞ ≤ 1`), tracking the exact wrap-around noise `+ q % t` for all `q`.
* Sub-Gaussian theorems carry no positivity assumption on variance-proxy parameters `σ : ℝ≥0`.
* Computational security reductions, modulus switching, RNS variants, variance/central-limit noise
  analysis, and full-range comparison beyond `(t - 1) / 2` are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bgvEqDecodeErrorGame`: decoding-error game for `bgvEq`.
* `Cslib.Crypto.RLWE.BGV.bgvSignDecodeErrorGame`: decoding-error game for `bgvSign`.
* `Cslib.Crypto.RLWE.BGV.bgvLtDecodeErrorGame`: decoding-error game for `bgvLt`.

## Main results

* `Cslib.Crypto.RLWE.BGV.succProbability_bgvEqDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.BGV.succProbability_bgvEqDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BGV.succProbability_bgvEqDecodeErrorGame_shift_eq_one`: tail-union,
  sub-Gaussian, and exact `= 1` shift-failure theorems for `bgvEq`.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvSignDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.BGV.succProbability_bgvSignDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BGV.succProbability_bgvSignDecodeErrorGame_shift_eq_one`: tail-union,
  sub-Gaussian, and exact `= 1` shift-failure theorems for `bgvSign`.
* `Cslib.Crypto.RLWE.BGV.succProbability_bgvLtDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.BGV.succProbability_bgvLtDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.BGV.succProbability_bgvLtDecodeErrorGame_shift_eq_one`: tail-union,
  sub-Gaussian, and exact `= 1` shift-failure theorems for `bgvLt`.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1--36, 2014 (ITCS 2012).
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography, vol. 71, no. 1, pp. 57--81, 2014.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability ProbabilityTheory
open Cslib.ForMathlib.Polynomial.FiniteFieldCompare
open scoped NNReal ENNReal

/-! ### 1. Private Conditional-RLK and Two-Input Peel Helpers -/

private theorem toOuterMeasure_scaledRlkCond_bind_le {β : Type*} {d t q ℓ b B_ksk : ℕ} [NeZero q]
    (needRlk : Prop) [Decidable needRlk]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (rlkErrLaw : PMF (Negacyclic ℤ d))
    (ev : Set β) (δ_ksk err : ℝ≥0)
    (hksk : needRlk → rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (cont : Negacyclic (ZMod q) d → KeySwitchKey d q ℓ → PMF β)
    (hcont : ∀ s rlk (e_rlk : Fin ℓ → Negacyclic ℤ d),
      (needRlk → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_rlk j) →
      (needRlk → ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) →
      (cont s rlk).toOuterMeasure ev ≤ err) :
    (secretLaw.bind fun s =>
      (if needRlk then
        kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s (s ^ 2)
      else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind fun rlk => cont s rlk).toOuterMeasure ev ≤
      (((if needRlk then (ℓ : ℝ≥0) * δ_ksk else 0) + err : ℝ≥0) : ℝ≥0∞) := by
  refine PMF.toOuterMeasure_bind_le secretLaw _ _ fun s => ?_
  by_cases hr : needRlk
  · simp only [hr, ↓reduceIte]
    exact toOuterMeasure_scaledKskLaw_bind_le t rlkErrLaw s (s ^ 2) (hksk hr) ev (cont s)
      fun rlk ⟨e_rlk, hk, hbd⟩ => hcont s rlk e_rlk (fun _ => hk) (fun _ => hbd)
  · simpa only [hr, ↓reduceIte, zero_add, PMF.pure_bind] using
      hcont s ⟨fun _ => ⟨0, 0⟩⟩ (fun _ => 0) (fun h => absurd h hr) (fun h => absurd h hr)

private theorem toOuterMeasure_bgvTwoInput_le {d t q ℓ b B_ksk B_a B_b : ℕ} [NeZero q]
    (needRlk : Prop) [Decidable needRlk]
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (shiftA shiftB : Negacyclic ℤ d)
    (ev : Set Bool) (δ_ksk δ_a δ_b : ℝ≥0)
    (hksk : needRlk → rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (ha : errALaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_a : ℤ)} ≤ δ_a)
    (hb : errBLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (pred : Negacyclic (ZMod q) d → KeySwitchKey d q ℓ →
      Negacyclic (ZMod q) d → Negacyclic ℤ d →
      Negacyclic (ZMod q) d → Negacyclic ℤ d → Bool)
    (hgood : ∀ s rlk (e_rlk : Fin ℓ → Negacyclic ℤ d) a_a e_a a_b e_b,
      (needRlk → IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_rlk j) →
      (needRlk → ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) →
      (∀ i, |e_a.coeffs i| ≤ (B_a : ℤ)) →
      (∀ i, |e_b.coeffs i| ≤ (B_b : ℤ)) →
      pred s rlk a_a (e_a + shiftA) a_b (e_b + shiftB) ∉ ev) :
    (secretLaw.bind fun s =>
      (if needRlk then
        kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s (s ^ 2)
      else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind fun rlk =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
          (errALaw.map (· + shiftA)).bind fun e_a =>
            (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
              (errBLaw.map (· + shiftB)).map fun e_b =>
                pred s rlk a_a e_a a_b e_b).toOuterMeasure ev ≤
      (((δ_a + δ_b) + if needRlk then (ℓ : ℝ≥0) * δ_ksk else 0 : ℝ≥0) : ℝ≥0∞) := by
  rw [add_comm]
  refine toOuterMeasure_scaledRlkCond_bind_le needRlk secretLaw rlkErrLaw ev δ_ksk (δ_a + δ_b)
    hksk _ fun s rlk e_rlk hk hbd => ?_
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine toOuterMeasure_encBind_le errALaw ev ha _ fun a_a e_a he_a => ?_
  exact toOuterMeasure_encMap_le errBLaw ev hb _ fun a_b e_b he_b =>
    hgood s rlk e_rlk a_a e_a a_b e_b hk hbd he_a he_b

private theorem succProbability_twoInput_eq_zero {d q ℓ : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (rlkLaw : Negacyclic (ZMod q) d → PMF (KeySwitchKey d q ℓ))
    (errALaw errBLaw : PMF (Negacyclic ℤ d))
    (pred : Negacyclic (ZMod q) d → KeySwitchKey d q ℓ →
      Negacyclic (ZMod q) d → Negacyclic ℤ d →
      Negacyclic (ZMod q) d → Negacyclic ℤ d → Bool)
    (hfalse : ∀ s rlk a_a e_a a_b e_b, pred s rlk a_a e_a a_b e_b = false) :
    Game.succProbability (secretLaw.bind fun s =>
      (rlkLaw s).bind fun rlk =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
          errALaw.bind fun e_a =>
            (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
              errBLaw.map fun e_b => pred s rlk a_a e_a a_b e_b) = 0 :=
  le_antisymm (Game.succProbability_le_of_toOuterMeasure_true_le <| by
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun rlk =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_a =>
      PMF.toOuterMeasure_bind_le _ _ _ fun e_a =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_b => ?_
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (fun e_b => pred s rlk a_a e_a a_b e_b) ⁻¹' {true} = ∅ :=
      Set.eq_empty_of_forall_notMem fun e_b he => by simp [hfalse] at he
    rw [hpre, MeasureTheory.measure_empty]
    exact zero_le) zero_le

/-! ### 2. Homomorphic Equality (`bgvEq`) -/

/-- Probabilistic decoding-error game for `bgvEq`: samples an arbitrary secret `s ← secretLaw`,
a `t`-scaled relinearization key only when `3 ≤ t` (passing the zero key otherwise), and two fresh
encryptions of `m_a` and `m_b`, checking whether `decrypt t s (bgvEq t b ℓ rlk ct_a ct_b)`
disagrees with `Polynomial.aeval (m_a - m_b) (eqPoly t)`. -/
@[expose] noncomputable def bgvEqDecodeErrorGame {d t : ℕ} (q : ℕ) [NeZero q]
    (b ℓ : ℕ) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m_a m_b : Negacyclic (ZMod t) d) : Game :=
  let out := Polynomial.aeval (m_a - m_b) (eqPoly t)
  secretLaw.bind fun s =>
    (if 3 ≤ t then
      kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s (s ^ 2)
    else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind fun rlk =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
        errALaw.bind fun e_a =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
            errBLaw.map fun e_b =>
              decide (decrypt t s
                (bgvEq t b ℓ rlk (encrypt t s a_a e_a m_a)
                  (encrypt t s a_b e_b m_b)) ≠ out)

/-- Secret-bound-free tail-union bound for `bgvEqDecodeErrorGame`: returns `0` at `d = 0 ∨ t ≤ 1`,
and drops `ℓ * δ_ksk` when `t < 3`. Requires no `[NeZero t]`. -/
theorem succProbability_bgvEqDecodeErrorGame_le {d t q : ℕ} [NeZero q]
    (b ℓ B_ksk B_a B_b : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m_a m_b : Negacyclic (ZMod t) d)
    (hq_decomp : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 2 ≤ t →
      2 * bgvEqNoise d t b ℓ B_ksk (t / 2 + t * B_a) (t / 2 + t * B_b) < q)
    (δ_a δ_b δ_ksk : ℝ≥0)
    (ha : d ≠ 0 → 2 ≤ t →
      errALaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_a : ℤ)} ≤ δ_a)
    (hb : d ≠ 0 → 2 ≤ t →
      errBLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (hksk : d ≠ 0 → 3 ≤ t →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (bgvEqDecodeErrorGame q b ℓ secretLaw errALaw errBLaw rlkErrLaw m_a m_b).succProbability ≤
      if d = 0 ∨ t ≤ 1 then 0
      else δ_a + δ_b + if 3 ≤ t then (ℓ : ℝ≥0) * δ_ksk else 0 := by
  by_cases hdeg : d = 0 ∨ t ≤ 1
  · simp only [hdeg, ↓reduceIte]
    exact (succProbability_twoInput_eq_zero secretLaw _ errALaw errBLaw _
      fun s rlk a_a e_a a_b e_b => by
      have hok := bgvEq_decrypt_correct (B_ksk := 0) (B_a := 0) (B_b := 0) b ℓ s rlk (fun _ => 0)
        (encrypt t s a_a e_a m_a) (encrypt t s a_b e_b m_b) m_a m_b
        (fun hd ht2 => absurd hdeg (by omega)) (fun hd ht2 => absurd hdeg (by omega))
        (fun hd ht3 => absurd hdeg (by omega)) (fun hd ht3 => absurd hdeg (by omega))
        (fun hd ht3 => absurd hdeg (by omega)) (fun hd ht2 => absurd hdeg (by omega))
      simp [hok]).le
  have hd0 : d ≠ 0 := fun h => hdeg (Or.inl h)
  have ht2 : 2 ≤ t := by omega
  have : NeZero t := ⟨by omega⟩
  simp only [hdeg, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simpa only [bgvEqDecodeErrorGame, show (fun x : Negacyclic ℤ d => x) = id from rfl,
    PMF.map_id, add_zero, id_eq] using
    toOuterMeasure_bgvTwoInput_le (q := q) (ℓ := ℓ) (b := b) (B_ksk := B_ksk)
      (B_a := B_a) (B_b := B_b) (3 ≤ t) secretLaw errALaw errBLaw rlkErrLaw 0 0 {true}
      δ_ksk δ_a δ_b (hksk hd0) (ha hd0 ht2) (hb hd0 ht2)
      (fun s rlk a_a e_a a_b e_b => decide (decrypt t s
        (bgvEq t b ℓ rlk (encrypt t s a_a e_a m_a) (encrypt t s a_b e_b m_b)) ≠
        Polynomial.aeval (m_a - m_b) (eqPoly t)))
      fun s rlk e_rlk a_a e_a a_b e_b hk hbd he_a he_b => by
        have hok := bgvEq_decrypt_correct b ℓ B_ksk (t / 2 + t * B_a) (t / 2 + t * B_b) s rlk
          e_rlk (encrypt t s a_a e_a m_a) (encrypt t s a_b e_b m_b) m_a m_b
          (fun _ _ => ⟨_, phase_encrypt t s a_a e_a m_a,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m_a he_a i⟩)
          (fun _ _ => ⟨_, phase_encrypt t s a_b e_b m_b,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m_b he_b i⟩)
          (fun _ => hq_decomp hd0) (fun _ => hk) (fun _ => hbd) (fun _ _ => hdec hd0 ht2)
        simp [hok]

/-- Independent sub-Gaussian tail specialization of `succProbability_bgvEqDecodeErrorGame_le`
for an arbitrary `secretLaw`, with distinct finite coordinate carriers and unguarded variance
proxies `σ_a, σ_b, σ_ksk : ℝ≥0`. -/
theorem succProbability_bgvEqDecodeErrorGame_le_of_subgaussian
    {d t q : ℕ} [NeZero q] {Ω_a Ω_b Ω_ksk : Type*}
    [Finite Ω_a] [MeasurableSpace Ω_a] [MeasurableSingletonClass Ω_a]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (b ℓ B_ksk B_a B_b : ℕ) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (val_a : Ω_a → ℤ) (μ_a : Fin d → PMF Ω_a) (σ_a : ℝ≥0)
    (val_b : Ω_b → ℤ) (μ_b : Fin d → PMF Ω_b) (σ_b : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_a : d ≠ 0 → 2 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_a x : ℝ)) (σ_a ^ 2) (μ_a i).toMeasure)
    (hsub_b : d ≠ 0 → 2 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b i).toMeasure)
    (hsub_ksk : d ≠ 0 → 3 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (m_a m_b : Negacyclic (ZMod t) d)
    (hq_decomp : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 2 ≤ t →
      2 * bgvEqNoise d t b ℓ B_ksk (t / 2 + t * B_a) (t / 2 + t * B_b) < q) :
    (bgvEqDecodeErrorGame q b ℓ secretLaw
      ((Probability.PMF.pi μ_a).map fun ω => Negacyclic.ofCoeffs fun i => val_a (ω i))
      ((Probability.PMF.pi μ_b).map fun ω => Negacyclic.ofCoeffs fun i => val_b (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      m_a m_b).succProbability ≤
      if d = 0 ∨ t ≤ 1 then 0
      else
        Real.toNNReal
          ((d : ℝ) * (2 * Real.exp (-((B_a + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_a : ℝ) ^ 2)))) +
        Real.toNNReal
          ((d : ℝ) * (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2)))) +
        if 3 ≤ t then
          (ℓ : ℝ≥0) * Real.toNNReal
            ((d : ℝ) * (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2))))
        else 0 :=
  succProbability_bgvEqDecodeErrorGame_le b ℓ B_ksk B_a B_b secretLaw _ _ _ m_a m_b
    hq_decomp hdec _ _ _
    (fun hd ht2 => toOuterMeasure_polyOfCoeffLaw_le μ_a val_a σ_a B_a (hsub_a hd ht2))
    (fun hd ht2 => toOuterMeasure_polyOfCoeffLaw_le μ_b val_b σ_b B_b (hsub_b hd ht2))
    (fun hd ht3 => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hd ht3))

/-- Exact `= 1` input-error-shift sharpness for `bgvEqDecodeErrorGame`: shifting `errALaw` by
`((q / t : ℕ) : ℤ) • u` (with `‖u‖_∞ ≤ 1`) whenever
`aeval (m_a - (q : ZMod t) • castPoly u - m_b) (eqPoly t) ≠ aeval (m_a - m_b) (eqPoly t)` forces
decoding error on every supported draw via `BGV.phase_encrypt_add_shift`, tracking the exact
wrap-around noise `+ q % t` for all `q`. -/
theorem succProbability_bgvEqDecodeErrorGame_shift_eq_one {d t q : ℕ} [NeZero q]
    (b ℓ B_ksk B_a B_b : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m_a m_b : Negacyclic (ZMod t) d) (u : Negacyclic ℤ d)
    (hu : ∀ i : Fin d, |u.coeffs i| ≤ 1)
    (hne : Polynomial.aeval (m_a - (q : ZMod t) • castPoly u - m_b) (eqPoly t) ≠
      Polynomial.aeval (m_a - m_b) (eqPoly t))
    (hq_decomp : 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * bgvEqNoise d t b ℓ B_ksk (t / 2 + t * B_a + q % t) (t / 2 + t * B_b) < q)
    (ha_supp : ∀ e ∈ errALaw.support, ∀ i, |e.coeffs i| ≤ (B_a : ℤ))
    (hb_supp : ∀ e ∈ errBLaw.support, ∀ i, |e.coeffs i| ≤ (B_b : ℤ))
    (hksk_supp : 3 ≤ t → ∀ e ∈ rlkErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    let e_shift : Negacyclic ℤ d := ((q / t : ℕ) : ℤ) • u
    (bgvEqDecodeErrorGame q b ℓ secretLaw (errALaw.map (· + e_shift)) errBLaw rlkErrLaw
      m_a m_b).succProbability = 1 := by
  intro e_shift
  have hne_deg : ¬ (d = 0 ∨ t = 1) := not_deg_of_ne hne
  have ht0 : t ≠ 0 := fun ht => by
    subst ht
    exact hne (by simp [eqPoly])
  have : NeZero t := ⟨ht0⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [bgvEqDecodeErrorGame, show (fun x : Negacyclic ℤ d => x) = id from rfl,
    PMF.map_id, add_zero, mul_zero, ite_self, ENNReal.coe_zero, id_eq] using
    toOuterMeasure_bgvTwoInput_le (q := q) (ℓ := ℓ) (b := b) (B_ksk := B_ksk)
      (B_a := B_a) (B_b := B_b) (3 ≤ t) secretLaw errALaw errBLaw rlkErrLaw e_shift 0 {false}
      0 0 0
      (fun ht3 => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hksk_supp ht3))
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp ha_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hb_supp)
      (fun s rlk a_a e_a a_b e_b => decide (decrypt t s
        (bgvEq t b ℓ rlk (encrypt t s a_a e_a m_a) (encrypt t s a_b e_b m_b)) ≠
        Polynomial.aeval (m_a - m_b) (eqPoly t)))
      fun s rlk e_rlk a_a e_a a_b e_b hk hbd he_a he_b => by
        obtain ⟨hph_a, hm_a, hv_a⟩ := phase_encrypt_add_shift s a_a e_a u he_a hu m_a
        have hok := bgvEq_decrypt_correct b ℓ B_ksk (t / 2 + t * B_a + q % t) (t / 2 + t * B_b)
          s rlk e_rlk (encrypt t s a_a (e_a + e_shift) m_a) (encrypt t s a_b e_b m_b)
          (m_a - (q : ZMod t) • castPoly u) m_b
          (fun _ _ => ⟨_, hph_a, hm_a, hv_a⟩)
          (fun _ _ => ⟨_, phase_encrypt t s a_b e_b m_b,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m_b he_b i⟩)
          (fun _ => hq_decomp) (fun _ => hk) (fun _ => hbd) (fun _ _ => hdec)
        simp [hok, hne]

/-! ### 3. Homomorphic Sign (`bgvSign`) -/

/-- Probabilistic decoding-error game for `bgvSign`: samples an arbitrary secret `s ← secretLaw`,
a `t`-scaled relinearization key only when `5 ≤ t` (passing the zero key otherwise), and a fresh
encryption of `m`, checking whether `decrypt t s (bgvSign t b ℓ rlk ct)` disagrees with
`Polynomial.aeval m (signPoly t)`. -/
@[expose] noncomputable def bgvSignDecodeErrorGame {d t : ℕ} (q : ℕ) [NeZero q]
    (b ℓ : ℕ) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  let out := Polynomial.aeval m (signPoly t)
  secretLaw.bind fun s =>
    (if 5 ≤ t then
      kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s (s ^ 2)
    else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind fun rlk =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        inErrLaw.map fun e_in =>
          decide (decrypt t s (bgvSign t b ℓ rlk (encrypt t s a e_in m)) ≠ out)

private theorem toOuterMeasure_bgvSign_le {d t q : ℕ} [NeZero q] (ht : Odd t)
    (b ℓ B_ksk B_in : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m m' : Negacyclic (ZMod t) d) (shift : Negacyclic ℤ d) (B_eff : ℕ)
    (hshift : ∀ (s a : Negacyclic (ZMod q) d) (e_in : Negacyclic ℤ d),
      (∀ i, |e_in.coeffs i| ≤ (B_in : ℤ)) →
      ∃ v : Negacyclic ℤ d,
        (encrypt t s a (e_in + shift) m).phase s = castPoly v ∧
        castPoly (q := t) v = m' ∧ ∀ i : Fin d, |v.coeffs i| ≤ (B_eff : ℤ))
    (hq_decomp : 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : 3 ≤ t → 2 * bgvSignNoise d t b ℓ B_ksk B_eff < q)
    (ev : Set Bool) (δ_in δ_ksk : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : 5 ≤ t → rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk)
    (hev : decide (Polynomial.aeval m' (signPoly t) ≠ Polynomial.aeval m (signPoly t)) ∉ ev) :
    (bgvSignDecodeErrorGame q b ℓ secretLaw (inErrLaw.map (· + shift)) rlkErrLaw
      m).toOuterMeasure ev ≤
      ((δ_in + if 5 ≤ t then (ℓ : ℝ≥0) * δ_ksk else 0 : ℝ≥0) : ℝ≥0∞) := by
  unfold bgvSignDecodeErrorGame
  rw [add_comm]
  refine toOuterMeasure_scaledRlkCond_bind_le (5 ≤ t) secretLaw rlkErrLaw ev δ_ksk δ_in hksk _
    fun s rlk e_rlk hk hbd => ?_
  simp only [PMF.map_comp, Function.comp_def]
  exact toOuterMeasure_encMap_le inErrLaw ev hin _ fun a e_in he_in => by
    have hok := bgvSign_decrypt_correct ht b ℓ B_ksk B_eff s rlk e_rlk
      (encrypt t s a (e_in + shift) m) m' (fun _ _ => hshift s a e_in he_in)
      (fun _ => hq_decomp) (fun _ => hk) (fun _ => hbd) (fun _ => hdec)
    simpa only [hok] using hev

/-- Secret-bound-free tail-union bound for `bgvSignDecodeErrorGame`: for odd `t`, returns `0` at
`d = 0 ∨ t = 1` and drops `ℓ * δ_ksk` when `t < 5`. -/
theorem succProbability_bgvSignDecodeErrorGame_le {d t q : ℕ} [NeZero q] (ht : Odd t)
    (b ℓ B_ksk B_in : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hq_decomp : d ≠ 0 → 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 3 ≤ t → 2 * bgvSignNoise d t b ℓ B_ksk (t / 2 + t * B_in) < q)
    (δ_in δ_ksk : ℝ≥0)
    (hin : d ≠ 0 → 3 ≤ t →
      inErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : d ≠ 0 → 5 ≤ t →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (bgvSignDecodeErrorGame q b ℓ secretLaw inErrLaw rlkErrLaw m).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else δ_in + if 5 ≤ t then (ℓ : ℝ≥0) * δ_ksk else 0 := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hdeg : d = 0 ∨ t = 1
  · simp only [hdeg, ↓reduceIte, ENNReal.coe_zero, bgvSignDecodeErrorGame]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s =>
      PMF.toOuterMeasure_bind_le _ _ _ fun rlk =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (fun e_in => decide (decrypt t s (bgvSign t b ℓ rlk (encrypt t s a e_in m)) ≠
        Polynomial.aeval m (signPoly t))) ⁻¹' {true} = ∅ :=
      Set.eq_empty_of_forall_notMem fun e_in he => by
        have hok : decrypt t s (bgvSign t b ℓ rlk (encrypt t s a e_in m)) =
            Polynomial.aeval m (signPoly t) := by
          rcases hdeg with rfl | rfl
          · exact Negacyclic.ext (funext fun i => i.elim0)
          · exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
        simp [hok] at he
    rw [hpre, MeasureTheory.measure_empty]
  have hd0 : d ≠ 0 := fun h => hdeg (Or.inl h)
  have ht3 : 3 ≤ t := by
    obtain ⟨k, rfl⟩ := ht
    omega
  simp only [hdeg, ↓reduceIte]
  simpa only [show (fun x : Negacyclic ℤ d => x) = id from rfl, PMF.map_id, add_zero, id_eq] using
    toOuterMeasure_bgvSign_le ht b ℓ B_ksk B_in secretLaw inErrLaw rlkErrLaw m m 0
      (t / 2 + t * B_in) (fun s a e_in he_in =>
        ⟨_, by simpa only [add_zero] using phase_encrypt t s a e_in m,
          by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
          fun i => abs_encrypt_phase_le m he_in i⟩)
      (hq_decomp hd0) (hdec hd0) {true} δ_in δ_ksk (hin hd0 ht3) (hksk hd0) (by simp)

/-- Independent sub-Gaussian tail specialization of `succProbability_bgvSignDecodeErrorGame_le`
for an arbitrary `secretLaw`, with distinct finite coordinate carriers and unguarded variance
proxies `σ_in, σ_ksk : ℝ≥0`. -/
theorem succProbability_bgvSignDecodeErrorGame_le_of_subgaussian
    {d t q : ℕ} [NeZero q] (ht : Odd t) {Ω_in Ω_ksk : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (b ℓ B_ksk B_in : ℕ) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (val_in : Ω_in → ℤ) (μ_in : Fin d → PMF Ω_in) (σ_in : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_in : d ≠ 0 → 3 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in i).toMeasure)
    (hsub_ksk : d ≠ 0 → 5 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hq_decomp : d ≠ 0 → 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 3 ≤ t → 2 * bgvSignNoise d t b ℓ B_ksk (t / 2 + t * B_in) < q) :
    (bgvSignDecodeErrorGame q b ℓ secretLaw
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun i => val_in (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else
        Real.toNNReal
          ((d : ℝ) * (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))))
        + if 5 ≤ t then
            (ℓ : ℝ≥0) * Real.toNNReal
              ((d : ℝ) * (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2))))
          else 0 :=
  succProbability_bgvSignDecodeErrorGame_le ht b ℓ B_ksk B_in secretLaw _ _ m hq_decomp hdec _ _
    (fun hd ht3 => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in hd ht3))
    (fun hd ht5 => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hd ht5))

/-- Exact `= 1` input-error-shift sharpness for `bgvSignDecodeErrorGame`: shifting `inErrLaw` by
`((q / t : ℕ) : ℤ) • u` (with `‖u‖_∞ ≤ 1`) whenever
`aeval (m - (q : ZMod t) • castPoly u) (signPoly t) ≠ aeval m (signPoly t)` forces decoding error
on every supported draw via `BGV.phase_encrypt_add_shift`, tracking wrap-around noise `+ q % t`
for all `q`. -/
theorem succProbability_bgvSignDecodeErrorGame_shift_eq_one {d t q : ℕ} [NeZero q] (ht : Odd t)
    (b ℓ B_ksk B_in : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) (u : Negacyclic ℤ d)
    (hu : ∀ i : Fin d, |u.coeffs i| ≤ 1)
    (hne : Polynomial.aeval (m - (q : ZMod t) • castPoly u) (signPoly t) ≠
      Polynomial.aeval m (signPoly t))
    (hq_decomp : 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * bgvSignNoise d t b ℓ B_ksk (t / 2 + t * B_in + q % t) < q)
    (hin_supp : ∀ e ∈ inErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_in : ℤ))
    (hksk_supp : 5 ≤ t → ∀ e ∈ rlkErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    let e_shift : Negacyclic ℤ d := ((q / t : ℕ) : ℤ) • u
    (bgvSignDecodeErrorGame q b ℓ secretLaw (inErrLaw.map (· + e_shift)) rlkErrLaw
      m).succProbability = 1 := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [mul_zero, ite_self, add_zero, ENNReal.coe_zero] using
    toOuterMeasure_bgvSign_le ht b ℓ B_ksk B_in secretLaw inErrLaw rlkErrLaw m
      (m - (q : ZMod t) • castPoly u) e_shift (t / 2 + t * B_in + q % t)
      (fun s a e_in he_in =>
        let ⟨hph, hm, hv⟩ := phase_encrypt_add_shift s a e_in u he_in hu m
        ⟨_, hph, hm, hv⟩)
      hq_decomp (fun _ => hdec) {false} 0 0
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hin_supp)
      (fun ht5 => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp (hksk_supp ht5))
      (by simp [hne])

/-! ### 4. Homomorphic Less-Than (`bgvLt`) -/

/-- Probabilistic decoding-error game for `bgvLt`: samples an arbitrary secret `s ← secretLaw`, a
`t`-scaled relinearization key, and two fresh encryptions of `m_a` and `m_b`, checking whether
`decrypt t s (bgvLt t b ℓ rlk ct_a ct_b)` disagrees with
`Polynomial.aeval (m_b - m_a) (ltPoly t)`. -/
@[expose] noncomputable def bgvLtDecodeErrorGame {d t : ℕ} (q : ℕ) [NeZero q]
    (b ℓ : ℕ) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m_a m_b : Negacyclic (ZMod t) d) : Game :=
  let out := Polynomial.aeval (m_b - m_a) (ltPoly t)
  secretLaw.bind fun s =>
    (kskLaw ℓ b (rlkErrLaw.map fun e => castPoly (q := q) ((t : ℤ) • e)) s (s ^ 2)).bind fun rlk =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
        errALaw.bind fun e_a =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
            errBLaw.map fun e_b =>
              decide (decrypt t s
                (bgvLt t b ℓ rlk (encrypt t s a_a e_a m_a)
                  (encrypt t s a_b e_b m_b)) ≠ out)

/-- Secret-bound-free tail-union bound for `bgvLtDecodeErrorGame`: for odd `t`, returns `0` at
`d = 0 ∨ t = 1`, and otherwise bounds failure by `δ_a + δ_b + ℓ * δ_ksk`. -/
theorem succProbability_bgvLtDecodeErrorGame_le {d t q : ℕ} [NeZero q] (ht : Odd t)
    (b ℓ B_ksk B_a B_b : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m_a m_b : Negacyclic (ZMod t) d)
    (hq_decomp : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 3 ≤ t →
      2 * bgvLtNoise d t b ℓ B_ksk (t / 2 + t * B_a) (t / 2 + t * B_b) < q)
    (δ_a δ_b δ_ksk : ℝ≥0)
    (ha : d ≠ 0 → 3 ≤ t →
      errALaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_a : ℤ)} ≤ δ_a)
    (hb : d ≠ 0 → 3 ≤ t →
      errBLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_b : ℤ)} ≤ δ_b)
    (hksk : d ≠ 0 → 3 ≤ t →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (bgvLtDecodeErrorGame q b ℓ secretLaw errALaw errBLaw rlkErrLaw m_a m_b).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else δ_a + δ_b + (ℓ : ℝ≥0) * δ_ksk := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  by_cases hdeg : d = 0 ∨ t = 1
  · simp only [hdeg, ↓reduceIte]
    exact (succProbability_twoInput_eq_zero secretLaw _ errALaw errBLaw _
      fun s rlk a_a e_a a_b e_b => by
      have hok : decrypt t s (bgvLt t b ℓ rlk (encrypt t s a_a e_a m_a)
          (encrypt t s a_b e_b m_b)) = Polynomial.aeval (m_b - m_a) (ltPoly t) := by
        rcases hdeg with rfl | rfl
        · exact Negacyclic.ext (funext fun i => i.elim0)
        · exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
      simp [hok]).le
  have hd0 : d ≠ 0 := fun h => hdeg (Or.inl h)
  have ht3 : 3 ≤ t := by
    obtain ⟨k, rfl⟩ := ht
    omega
  simp only [hdeg, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  simpa only [bgvLtDecodeErrorGame, ite_true,
    show (fun x : Negacyclic ℤ d => x) = id from rfl, PMF.map_id, add_zero, id_eq] using
    toOuterMeasure_bgvTwoInput_le (q := q) (ℓ := ℓ) (b := b) (B_ksk := B_ksk)
      (B_a := B_a) (B_b := B_b) True secretLaw errALaw errBLaw rlkErrLaw 0 0 {true}
      δ_ksk δ_a δ_b (fun _ => hksk hd0 ht3) (ha hd0 ht3) (hb hd0 ht3)
      (fun s rlk a_a e_a a_b e_b => decide (decrypt t s
        (bgvLt t b ℓ rlk (encrypt t s a_a e_a m_a) (encrypt t s a_b e_b m_b)) ≠
        Polynomial.aeval (m_b - m_a) (ltPoly t)))
      fun s rlk e_rlk a_a e_a a_b e_b hk hbd he_a he_b => by
        have hok := bgvLt_decrypt_correct ht b ℓ B_ksk (t / 2 + t * B_a) (t / 2 + t * B_b) s rlk
          e_rlk (encrypt t s a_a e_a m_a) (encrypt t s a_b e_b m_b) m_a m_b
          (fun _ _ => ⟨_, phase_encrypt t s a_a e_a m_a,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m_a he_a i⟩)
          (fun _ _ => ⟨_, phase_encrypt t s a_b e_b m_b,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m_b he_b i⟩)
          (fun _ _ => hq_decomp hd0 ht3) (fun _ _ => hk trivial) (fun _ _ => hbd trivial)
          (fun _ _ => hdec hd0 ht3)
        simp [hok]

/-- Independent sub-Gaussian tail specialization of `succProbability_bgvLtDecodeErrorGame_le`
for an arbitrary `secretLaw`, with distinct finite coordinate carriers and unguarded variance
proxies `σ_a, σ_b, σ_ksk : ℝ≥0`. -/
theorem succProbability_bgvLtDecodeErrorGame_le_of_subgaussian
    {d t q : ℕ} [NeZero q] (ht : Odd t) {Ω_a Ω_b Ω_ksk : Type*}
    [Finite Ω_a] [MeasurableSpace Ω_a] [MeasurableSingletonClass Ω_a]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (b ℓ B_ksk B_a B_b : ℕ) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (val_a : Ω_a → ℤ) (μ_a : Fin d → PMF Ω_a) (σ_a : ℝ≥0)
    (val_b : Ω_b → ℤ) (μ_b : Fin d → PMF Ω_b) (σ_b : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_a : d ≠ 0 → 3 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_a x : ℝ)) (σ_a ^ 2) (μ_a i).toMeasure)
    (hsub_b : d ≠ 0 → 3 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b i).toMeasure)
    (hsub_ksk : d ≠ 0 → 3 ≤ t →
      ∀ i, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk i).toMeasure)
    (m_a m_b : Negacyclic (ZMod t) d)
    (hq_decomp : d ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 3 ≤ t →
      2 * bgvLtNoise d t b ℓ B_ksk (t / 2 + t * B_a) (t / 2 + t * B_b) < q) :
    (bgvLtDecodeErrorGame q b ℓ secretLaw
      ((Probability.PMF.pi μ_a).map fun ω => Negacyclic.ofCoeffs fun i => val_a (ω i))
      ((Probability.PMF.pi μ_b).map fun ω => Negacyclic.ofCoeffs fun i => val_b (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω => Negacyclic.ofCoeffs fun i => val_ksk (ω i))
      m_a m_b).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else
        Real.toNNReal
          ((d : ℝ) * (2 * Real.exp (-((B_a + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_a : ℝ) ^ 2)))) +
        Real.toNNReal
          ((d : ℝ) * (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2)))) +
        (ℓ : ℝ≥0) * Real.toNNReal
          ((d : ℝ) * (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) :=
  succProbability_bgvLtDecodeErrorGame_le ht b ℓ B_ksk B_a B_b secretLaw _ _ _ m_a m_b
    hq_decomp hdec _ _ _
    (fun hd ht3 => toOuterMeasure_polyOfCoeffLaw_le μ_a val_a σ_a B_a (hsub_a hd ht3))
    (fun hd ht3 => toOuterMeasure_polyOfCoeffLaw_le μ_b val_b σ_b B_b (hsub_b hd ht3))
    (fun hd ht3 => toOuterMeasure_polyOfCoeffLaw_le μ_ksk val_ksk σ_ksk B_ksk (hsub_ksk hd ht3))

/-- Exact `= 1` input-error-shift sharpness for `bgvLtDecodeErrorGame`: shifting `errBLaw` by
`((q / t : ℕ) : ℤ) • u` (with `‖u‖_∞ ≤ 1`) whenever
`aeval (m_b - (q : ZMod t) • castPoly u - m_a) (ltPoly t) ≠ aeval (m_b - m_a) (ltPoly t)` forces
decoding error on every supported draw via `BGV.phase_encrypt_add_shift`, tracking wrap-around
noise `+ q % t` for all `q`. -/
theorem succProbability_bgvLtDecodeErrorGame_shift_eq_one {d t q : ℕ} [NeZero q] (ht : Odd t)
    (b ℓ B_ksk B_a B_b : ℕ)
    (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errALaw errBLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (m_a m_b : Negacyclic (ZMod t) d) (u : Negacyclic ℤ d)
    (hu : ∀ i : Fin d, |u.coeffs i| ≤ 1)
    (hne : Polynomial.aeval (m_b - (q : ZMod t) • castPoly u - m_a) (ltPoly t) ≠
      Polynomial.aeval (m_b - m_a) (ltPoly t))
    (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * bgvLtNoise d t b ℓ B_ksk (t / 2 + t * B_a) (t / 2 + t * B_b + q % t) < q)
    (ha_supp : ∀ e ∈ errALaw.support, ∀ i, |e.coeffs i| ≤ (B_a : ℤ))
    (hb_supp : ∀ e ∈ errBLaw.support, ∀ i, |e.coeffs i| ≤ (B_b : ℤ))
    (hksk_supp : ∀ e ∈ rlkErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ksk : ℤ)) :
    let e_shift : Negacyclic ℤ d := ((q / t : ℕ) : ℤ) • u
    (bgvLtDecodeErrorGame q b ℓ secretLaw errALaw (errBLaw.map (· + e_shift)) rlkErrLaw
      m_a m_b).succProbability = 1 := by
  have : NeZero t := ⟨ht.pos.ne'⟩
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [bgvLtDecodeErrorGame, ite_true,
    show (fun x : Negacyclic ℤ d => x) = id from rfl, PMF.map_id, add_zero, mul_zero,
    ENNReal.coe_zero, id_eq] using
    toOuterMeasure_bgvTwoInput_le (q := q) (ℓ := ℓ) (b := b) (B_ksk := B_ksk)
      (B_a := B_a) (B_b := B_b) True secretLaw errALaw errBLaw rlkErrLaw 0 e_shift {false}
      0 0 0
      (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hksk_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp ha_supp)
      (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hb_supp)
      (fun s rlk a_a e_a a_b e_b => decide (decrypt t s
        (bgvLt t b ℓ rlk (encrypt t s a_a e_a m_a) (encrypt t s a_b e_b m_b)) ≠
        Polynomial.aeval (m_b - m_a) (ltPoly t)))
      fun s rlk e_rlk a_a e_a a_b e_b hk hbd he_a he_b => by
        obtain ⟨hph_b, hm_b, hv_b⟩ := phase_encrypt_add_shift s a_b e_b u he_b hu m_b
        have hok := bgvLt_decrypt_correct ht b ℓ B_ksk (t / 2 + t * B_a)
          (t / 2 + t * B_b + q % t) s rlk e_rlk (encrypt t s a_a e_a m_a)
          (encrypt t s a_b (e_b + e_shift) m_b) m_a (m_b - (q : ZMod t) • castPoly u)
          (fun _ _ => ⟨_, phase_encrypt t s a_a e_a m_a,
            by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
            fun i => abs_encrypt_phase_le m_a he_a i⟩)
          (fun _ _ => ⟨_, hph_b, hm_b, hv_b⟩)
          (fun _ _ => hq_decomp) (fun _ _ => hk trivial) (fun _ _ => hbd trivial)
          (fun _ _ => hdec)
        simp [hok, hne]

/-! ### 5. Non-Degenerate and Boundary Witnesses -/

private def bgvCmpCoin (x : Bool) : ℤ := if x then 1 else -1

private noncomputable def bgvCmpCoinLaw : PMF (Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
    fun ω => Negacyclic.ofCoeffs fun i => bgvCmpCoin (ω i)

private theorem bgvCmpCoinLaw_supp {p : Negacyclic ℤ 2} (hp : p ∈ bgvCmpCoinLaw.support)
    (i : Fin 2) : |p.coeffs i| ≤ (5 : ℤ) := by
  rw [bgvCmpCoinLaw, PMF.support_map] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  cases h : ω i <;> simp [h, bgvCmpCoin]

private theorem bgvCmp_sg_le :
    Real.toNNReal
      (((2 : ℕ) : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) ≤
      1 / 100 := by
  have hexp : Real.exp (-(18 : ℝ)) ≤ 1 / 400 :=
    (Real.exp_le_half_pow 18 (by norm_num)).trans (by norm_num)
  refine NNReal.coe_le_coe.mp ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  norm_num at hexp ⊢
  linarith

private theorem bgvCmp_pow4_le {B : ℕ} (hB : B ≤ 58) :
    bgvPowNoise 2 5 1 30 5 B 4 ≤ 140000000 := by
  have h2 : 2 * B * B + 1500 ≤ 8228 := by nlinarith
  have hsq : (2 * B * B + 1500) * (2 * B * B + 1500) ≤ 8228 * 8228 := Nat.mul_le_mul h2 h2
  rw [bgvPowNoise]
  norm_num [bgvPowNoise]
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 2 hsq).trans (by norm_num)

private theorem bgvCmp_sign_le {B : ℕ} (hB : B ≤ 58) :
    bgvSignNoise 2 5 1 30 5 B ≤ 1000000 := by
  have h2 : 2 * B * B + 1500 ≤ 8228 := by nlinarith
  have h3 : bgvPowNoise 2 5 1 30 5 B 3 ≤ 960000 := by
    rw [bgvPowNoise]
    norm_num [bgvPowNoise]
    nlinarith
  simp only [bgvSignNoise, bgvOddSumNoise, Nat.reduceSub, Nat.reduceDiv, Nat.reduceAdd,
    Nat.reduceMul, show signPolyCoeff 5 0 = 2 by decide, show signPolyCoeff 5 1 = 4 by decide,
    (by decide : (2 : ZMod 5) ≠ 0), (by decide : (4 : ZMod 5) ≠ 0), ↓reduceIte,
    show (2 : ZMod 5).valMinAbs = 2 by decide, show (4 : ZMod 5).valMinAbs = -1 by decide,
    bgvPowNoise.eq_2]
  change 0 + 2 * B + 1 * bgvPowNoise 2 5 1 30 5 B 3 ≤ 1000000
  omega

private theorem bgvCmp_eq_hdec {B_a B_b : ℕ} (hsum : B_a + B_b ≤ 58) :
    2 * bgvEqNoise 2 5 1 30 5 B_a B_b < 2 ^ 30 := by
  have h := bgvCmp_pow4_le hsum
  simp only [bgvEqNoise, Nat.reduceSub] at h ⊢
  omega

private theorem bgvCmp_lt_hdec {B_a B_b : ℕ} (hsum : B_b + B_a ≤ 58) :
    2 * bgvLtNoise 2 5 1 30 5 B_a B_b < 2 ^ 30 := by
  have hsg := bgvCmp_sign_le hsum
  have hp4 := bgvCmp_pow4_le hsum
  have hinv : ((2 : ZMod 5)⁻¹).valMinAbs.natAbs = 2 := by
    rw [ZMod.inv_eq_of_mul_eq_one 5 2 3 (by decide)]
    decide
  simp only [bgvLtNoise, hinv, Nat.reduceSub]
  omega

private theorem bgvCmp_ne_sign5 :
    Polynomial.aeval ((0 : Negacyclic (ZMod 5) 2) - ((2 ^ 30 : ℕ) : ZMod 5) • castPoly 1)
      (signPoly 5) ≠ Polynomial.aeval (0 : Negacyclic (ZMod 5) 2) (signPoly 5) := fun h => by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hodd : Odd 5 := ⟨2, by decide⟩
  have hs : (0 : Negacyclic (ZMod 5) 2) - ((2 ^ 30 : ℕ) : ZMod 5) • castPoly 1 = 1 := by
    ext i
    fin_cases i <;> decide
  rw [hs, ← map_one (algebraMap (ZMod 5) (Negacyclic (ZMod 5) 2)),
    ← map_zero (algebraMap (ZMod 5) (Negacyclic (ZMod 5) 2)),
    Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply] at h
  have h0 : (signPoly 5).eval 1 = (signPoly 5).eval 0 := by simpa using congrArg (·.coeffs 0) h
  rw [eval_signPoly_zero hodd, eval_signPoly_pos (by decide) (by decide)] at h0
  exact absurd h0 (by decide)

private theorem bgvCmp_ne_lt5 :
    Polynomial.aeval ((0 : Negacyclic (ZMod 5) 2) - ((2 ^ 30 : ℕ) : ZMod 5) • castPoly 1 - 0)
      (ltPoly 5) ≠ Polynomial.aeval ((0 : Negacyclic (ZMod 5) 2) - 0) (ltPoly 5) := fun h => by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hodd : Odd 5 := ⟨2, by decide⟩
  have hs : (0 : Negacyclic (ZMod 5) 2) - ((2 ^ 30 : ℕ) : ZMod 5) • castPoly 1 - 0 = 1 := by
    ext i
    fin_cases i <;> decide
  rw [hs, sub_self, ← map_one (algebraMap (ZMod 5) (Negacyclic (ZMod 5) 2)),
    ← map_zero (algebraMap (ZMod 5) (Negacyclic (ZMod 5) 2)),
    Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply] at h
  have h0 : (ltPoly 5).eval 1 = (ltPoly 5).eval 0 := by simpa using congrArg (·.coeffs 0) h
  simp only [ltPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, eval_signPoly_zero hodd,
    eval_signPoly_pos (x := (1 : ZMod 5)) (by decide) (by decide),
    ZMod.inv_eq_of_mul_eq_one 5 2 3 rfl] at h0
  exact absurd h0 (by decide)

-- W1a: Non-degenerate `bgvEq` at `d = 2, t = 5, q = 2 ^ 30` (`q % 5 = 4`), `b = 1, ℓ = 30`,
-- fair `±1` coin error laws, arbitrary `secretLaw`: `< 1` sub-Gaussian bound and exact `= 1`
-- shift failure via `BGV.phase_encrypt_add_shift` (`u = 1`).
private example (secretLaw : PMF (Negacyclic (ZMod (2 ^ 30)) 2)) :
    let e_shift : Negacyclic ℤ 2 := ((2 ^ 30 / 5 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)
    (bgvEqDecodeErrorGame (t := 5) (2 ^ 30) 1 30 secretLaw bgvCmpCoinLaw bgvCmpCoinLaw
      bgvCmpCoinLaw 0 0).succProbability < 1 ∧
      (bgvEqDecodeErrorGame (t := 5) (2 ^ 30) 1 30 secretLaw (bgvCmpCoinLaw.map (· + e_shift))
        bgvCmpCoinLaw bgvCmpCoinLaw 0 0).succProbability = 1 := by
  intro e_shift
  have hne : Polynomial.aeval
      ((0 : Negacyclic (ZMod 5) 2) - ((2 ^ 30 : ℕ) : ZMod 5) • castPoly 1 - 0) (eqPoly 5) ≠
      Polynomial.aeval ((0 : Negacyclic (ZMod 5) 2) - 0) (eqPoly 5) := fun h => by
    have h0 : (0 : ZMod 5) = 1 := by
      have hs : (0 : Negacyclic (ZMod 5) 2) - ((2 ^ 30 : ℕ) : ZMod 5) • castPoly 1 - 0 = 1 := by
        ext i
        fin_cases i <;> decide
      rw [hs, sub_self] at h
      simpa [eqPoly] using congrArg (·.coeffs 0) h
    exact absurd h0 (by decide)
  have hlt := succProbability_bgvEqDecodeErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 2 ^ 30) 1 30 5 5 5 secretLaw
    bgvCmpCoin _ 1 bgvCmpCoin _ 1 bgvCmpCoin _ 1
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) 0 0
    (fun _ _ => by decide) (fun _ _ => bgvCmp_eq_hdec (by decide))
  have hsg := bgvCmp_sg_le
  refine ⟨hlt.trans_lt (by
      simp only [show ¬ (2 = 0 ∨ 5 ≤ 1) by decide, show 3 ≤ 5 by decide, ↓reduceIte]
      calc _ ≤ (1 / 100 : ℝ≥0) + 1 / 100 + (30 : ℝ≥0) * (1 / 100) :=
            add_le_add (add_le_add hsg hsg) (mul_le_mul_of_nonneg_left hsg zero_le)
        _ < 1 := by norm_num),
    succProbability_bgvEqDecodeErrorGame_shift_eq_one 1 30 5 5 5 secretLaw
      bgvCmpCoinLaw bgvCmpCoinLaw bgvCmpCoinLaw 0 0 1
      (fun i => by simpa only [Int.cast_one] using Negacyclic.abs_one_coeffs_le i)
      hne (fun _ => by decide) (bgvCmp_eq_hdec (by decide))
      (fun _ h => bgvCmpCoinLaw_supp h) (fun _ h => bgvCmpCoinLaw_supp h)
      (fun _ _ h => bgvCmpCoinLaw_supp h)⟩

-- W1b: Non-degenerate `bgvSign` and `bgvLt` at `d = 2, t = 5, q = 2 ^ 30` (`q % 5 = 4`),
-- `b = 1, ℓ = 30`, fair `±1` coin error laws, arbitrary `secretLaw`: `< 1` sub-Gaussian bounds
-- and exact `= 1` shift failures via `BGV.phase_encrypt_add_shift` (`u = 1`).
private example (secretLaw : PMF (Negacyclic (ZMod (2 ^ 30)) 2)) :
    let e_shift : Negacyclic ℤ 2 := ((2 ^ 30 / 5 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)
    (bgvSignDecodeErrorGame (t := 5) (2 ^ 30) 1 30 secretLaw bgvCmpCoinLaw bgvCmpCoinLaw
      0).succProbability < 1 ∧
      (bgvSignDecodeErrorGame (t := 5) (2 ^ 30) 1 30 secretLaw (bgvCmpCoinLaw.map (· + e_shift))
        bgvCmpCoinLaw 0).succProbability = 1 ∧
      (bgvLtDecodeErrorGame (t := 5) (2 ^ 30) 1 30 secretLaw bgvCmpCoinLaw bgvCmpCoinLaw
        bgvCmpCoinLaw 0 0).succProbability < 1 ∧
      (bgvLtDecodeErrorGame (t := 5) (2 ^ 30) 1 30 secretLaw bgvCmpCoinLaw
        (bgvCmpCoinLaw.map (· + e_shift)) bgvCmpCoinLaw 0 0).succProbability = 1 := by
  have hodd : Odd 5 := ⟨2, by decide⟩
  intro e_shift
  have hu : ∀ i : Fin 2, |(1 : Negacyclic ℤ 2).coeffs i| ≤ 1 :=
    fun i => by simpa only [Int.cast_one] using Negacyclic.abs_one_coeffs_le i
  have hsgn_lt := succProbability_bgvSignDecodeErrorGame_le_of_subgaussian
    (d := 2) (q := 2 ^ 30) hodd 1 30 5 5 secretLaw
    bgvCmpCoin _ 1 bgvCmpCoin _ 1
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) 0
    (fun _ _ => by decide) (fun _ _ => by
      have h := bgvCmp_sign_le (B := 5 / 2 + 5 * 5) (by decide)
      omega)
  have hlt_lt := succProbability_bgvLtDecodeErrorGame_le_of_subgaussian
    (d := 2) (q := 2 ^ 30) hodd 1 30 5 5 5 secretLaw
    bgvCmpCoin _ 1 bgvCmpCoin _ 1 bgvCmpCoin _ 1
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => PMF.hasSubgaussianMGF_fairBoolCoin) 0 0
    (fun _ _ => by decide) (fun _ _ => bgvCmp_lt_hdec (by decide))
  have hsgn_hdec : 2 * bgvSignNoise 2 5 1 30 5 (5 / 2 + 5 * 5 + 2 ^ 30 % 5) < 2 ^ 30 := by
    have h := bgvCmp_sign_le (B := 5 / 2 + 5 * 5 + 2 ^ 30 % 5) (by decide)
    omega
  have hsg := bgvCmp_sg_le
  refine ⟨hsgn_lt.trans_lt (by
      simp only [show ¬ (2 = 0 ∨ 5 = 1) by decide, show 5 ≤ 5 by decide, ↓reduceIte]
      calc _ ≤ (1 / 100 : ℝ≥0) + (30 : ℝ≥0) * (1 / 100) :=
            add_le_add hsg (mul_le_mul_of_nonneg_left hsg zero_le)
        _ < 1 := by norm_num),
    succProbability_bgvSignDecodeErrorGame_shift_eq_one hodd 1 30 5 5 secretLaw
      bgvCmpCoinLaw bgvCmpCoinLaw 0 1 hu bgvCmp_ne_sign5 (fun _ => by decide) hsgn_hdec
      (fun _ h => bgvCmpCoinLaw_supp h) (fun _ _ h => bgvCmpCoinLaw_supp h),
    hlt_lt.trans_lt (by
      simp only [show ¬ (2 = 0 ∨ 5 = 1) by decide, ↓reduceIte]
      calc _ ≤ (1 / 100 : ℝ≥0) + 1 / 100 + (30 : ℝ≥0) * (1 / 100) :=
            add_le_add (add_le_add hsg hsg) (mul_le_mul_of_nonneg_left hsg zero_le)
        _ < 1 := by norm_num),
    succProbability_bgvLtDecodeErrorGame_shift_eq_one hodd 1 30 5 5 5 secretLaw
      bgvCmpCoinLaw bgvCmpCoinLaw bgvCmpCoinLaw 0 0 1 hu bgvCmp_ne_lt5 (by decide)
      (bgvCmp_lt_hdec (by decide)) (fun _ h => bgvCmpCoinLaw_supp h)
      (fun _ h => bgvCmpCoinLaw_supp h) (fun _ h => bgvCmpCoinLaw_supp h)⟩

-- W2: No-RLK boundaries (`bgvEq` at `t = 2, b = ℓ = 0`, `bgvSign` at `t = 3, b = ℓ = 0`,
-- `q = 101`) universally quantified over arbitrary `secretLaw` and `rlkErrLaw`.
private example (secretLaw : PMF (Negacyclic (ZMod 101) 2))
    (rlkErrLaw : PMF (Negacyclic ℤ 2)) :
    let e_shift2 : Negacyclic ℤ 2 := ((101 / 2 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)
    let e_shift3 : Negacyclic ℤ 2 := ((101 / 3 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)
    (bgvEqDecodeErrorGame (t := 2) 101 0 0 secretLaw bgvCmpCoinLaw bgvCmpCoinLaw rlkErrLaw
      0 0).succProbability < 1 ∧
      (bgvEqDecodeErrorGame (t := 2) 101 0 0 secretLaw (bgvCmpCoinLaw.map (· + e_shift2))
        bgvCmpCoinLaw rlkErrLaw 0 0).succProbability = 1 ∧
      (bgvSignDecodeErrorGame (t := 3) 101 0 0 secretLaw bgvCmpCoinLaw rlkErrLaw
        0).succProbability < 1 ∧
      (bgvSignDecodeErrorGame (t := 3) 101 0 0 secretLaw (bgvCmpCoinLaw.map (· + e_shift3))
        rlkErrLaw 0).succProbability = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd3 : Odd 3 := ⟨1, by decide⟩
  have hu : ∀ i : Fin 2, |(1 : Negacyclic ℤ 2).coeffs i| ≤ 1 :=
    fun i => by simpa only [Int.cast_one] using Negacyclic.abs_one_coeffs_le i
  have hne2 : Polynomial.aeval
      ((0 : Negacyclic (ZMod 2) 2) - ((101 : ℕ) : ZMod 2) • castPoly 1 - 0) (eqPoly 2) ≠
      Polynomial.aeval ((0 : Negacyclic (ZMod 2) 2) - 0) (eqPoly 2) := fun h => by
    have h0 := congrArg (·.coeffs 0) h
    have hs : (0 : Negacyclic (ZMod 2) 2) - ((101 : ℕ) : ZMod 2) • castPoly 1 - 0 = 1 := by
      ext i
      fin_cases i <;> decide
    rw [hs, sub_self] at h0
    simp [eqPoly] at h0
  have hne3 : Polynomial.aeval
      ((0 : Negacyclic (ZMod 3) 2) - ((101 : ℕ) : ZMod 3) • castPoly 1) (signPoly 3) ≠
      Polynomial.aeval (0 : Negacyclic (ZMod 3) 2) (signPoly 3) := fun h => by
    have hs : (0 : Negacyclic (ZMod 3) 2) - ((101 : ℕ) : ZMod 3) • castPoly 1 = 1 := by
      ext i
      fin_cases i <;> decide
    rw [hs, ← map_one (algebraMap (ZMod 3) (Negacyclic (ZMod 3) 2)),
      ← map_zero (algebraMap (ZMod 3) (Negacyclic (ZMod 3) 2)),
      Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply] at h
    have h0 : (signPoly 3).eval 1 = (signPoly 3).eval 0 := by simpa using congrArg (·.coeffs 0) h
    rw [eval_signPoly_zero hodd3, eval_signPoly_pos (by decide) (by decide)] at h0
    exact absurd h0 (by decide)
  have hsg_enn : bgvCmpCoinLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (5 : ℤ)} ≤
      ((1 / 100 : ℝ≥0) : ℝ≥0∞) :=
    (toOuterMeasure_polyOfCoeffLaw_le _ bgvCmpCoin 1 5
      fun _ => PMF.hasSubgaussianMGF_fairBoolCoin).trans (ENNReal.coe_le_coe.mpr bgvCmp_sg_le)
  have heq_hdec {B : ℕ} (hB : B ≤ 12) : 2 * bgvEqNoise 2 2 0 0 0 B 11 < 101 := by
    simp only [bgvEqNoise, Nat.reduceSub, bgvPowNoise.eq_2]
    omega
  have hsgn_hdec {B : ℕ} (hB : B ≤ 18) : 2 * bgvSignNoise 2 3 0 0 0 B < 101 := by
    have hc : signPolyCoeff 3 0 = 1 := by decide
    simp only [bgvSignNoise, bgvOddSumNoise, hc, Nat.reduceSub, Nat.reduceDiv,
      Nat.reduceMul, Nat.reduceAdd, (by decide : (1 : ZMod 3) ≠ 0), ↓reduceIte,
      bgvPowNoise.eq_2, show (1 : ZMod 3).valMinAbs = 1 by decide]
    change 2 * (0 + 1 * B) < 101
    omega
  have heq_lt := succProbability_bgvEqDecodeErrorGame_le (d := 2) (t := 2) (q := 101)
    0 0 0 5 5 secretLaw bgvCmpCoinLaw bgvCmpCoinLaw rlkErrLaw 0 0
    (fun _ h => by omega) (fun _ _ => heq_hdec (by omega)) (1 / 100) (1 / 100) 0
    (fun _ _ => hsg_enn) (fun _ _ => hsg_enn) (fun _ h => by omega)
  have hsgn_lt := succProbability_bgvSignDecodeErrorGame_le (d := 2) (q := 101) hodd3
    0 0 0 5 secretLaw bgvCmpCoinLaw rlkErrLaw 0
    (fun _ h => by omega) (fun _ _ => hsgn_hdec (by omega)) (1 / 100) 0
    (fun _ _ => hsg_enn) (fun _ h => by omega)
  exact ⟨heq_lt.trans_lt (by norm_num),
    succProbability_bgvEqDecodeErrorGame_shift_eq_one 0 0 0 5 5 secretLaw
      bgvCmpCoinLaw bgvCmpCoinLaw rlkErrLaw 0 0 1 hu hne2 (fun h => by omega) (heq_hdec (by omega))
      (fun _ h => bgvCmpCoinLaw_supp h) (fun _ h => bgvCmpCoinLaw_supp h) (fun h => by omega),
    hsgn_lt.trans_lt (by norm_num),
    succProbability_bgvSignDecodeErrorGame_shift_eq_one hodd3 0 0 0 5 secretLaw
      bgvCmpCoinLaw rlkErrLaw 0 1 hu hne3 (fun h => by omega) (hsgn_hdec (by omega))
      (fun _ h => bgvCmpCoinLaw_supp h) (fun h => by omega)⟩

-- W3: Degenerate/subsingleton boundaries (`d = 0`, `t = 0`, `t = 1`) universally quantified over
-- arbitrary laws and messages: exact `= 0` failure for all three comparison games.
private example (s0 : PMF (Negacyclic (ZMod 7) 0)) (s2 : PMF (Negacyclic (ZMod 7) 2))
    (e0 k0 : PMF (Negacyclic ℤ 0)) (e2 k2 : PMF (Negacyclic ℤ 2))
    (m0 : Negacyclic (ZMod 5) 0) (mz : Negacyclic (ZMod 0) 2) (m1 : Negacyclic (ZMod 1) 2) :
    (bgvEqDecodeErrorGame 7 0 0 s2 e2 e2 k2 mz mz).succProbability = 0 ∧
      (bgvEqDecodeErrorGame 7 0 0 s0 e0 e0 k0 m0 m0).succProbability = 0 ∧
      (bgvSignDecodeErrorGame 7 0 0 s0 e0 k0 m0).succProbability = 0 ∧
      (bgvLtDecodeErrorGame 7 0 0 s2 e2 e2 k2 m1 m1).succProbability = 0 := by
  have hez := succProbability_bgvEqDecodeErrorGame_le (d := 2) (t := 0) (q := 7)
    0 0 0 0 0 s2 e2 e2 k2 mz mz (fun _ h => by omega) (fun _ h => by omega) 0 0 0
    (fun _ h => by omega) (fun _ h => by omega) (fun _ h => by omega)
  have he0 := succProbability_bgvEqDecodeErrorGame_le (d := 0) (t := 5) (q := 7)
    0 0 0 0 0 s0 e0 e0 k0 m0 m0 (fun h => absurd rfl h) (fun h => absurd rfl h) 0 0 0
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
  have hs0 := succProbability_bgvSignDecodeErrorGame_le (d := 0) (q := 7) ⟨2, by decide⟩
    0 0 0 0 s0 e0 k0 m0 (fun h => absurd rfl h) (fun h => absurd rfl h) 0 0
    (fun h => absurd rfl h) (fun h => absurd rfl h)
  have hl1 := succProbability_bgvLtDecodeErrorGame_le (d := 2) (q := 7) ⟨0, by decide⟩
    0 0 0 0 0 s2 e2 e2 k2 m1 m1 (fun _ h => by omega) (fun _ h => by omega) 0 0 0
    (fun _ h => by omega) (fun _ h => by omega) (fun _ h => by omega)
  exact ⟨le_antisymm (by simpa using hez) zero_le, le_antisymm (by simpa using he0) zero_le,
    le_antisymm (by simpa using hs0) zero_le, le_antisymm (by simpa using hl1) zero_le⟩

end Cslib.Crypto.RLWE.BGV
