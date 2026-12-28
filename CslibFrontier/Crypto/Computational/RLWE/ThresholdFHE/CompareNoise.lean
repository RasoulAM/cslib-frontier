/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV.Compare
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.CollectiveRkgKeyNoise
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Probabilistic Decoding-Error Bounds for Collective-RKG BGV Comparison

Extends `CslibFrontier/Crypto/Computational/RLWE/BGV/Compare.lean` and
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CollectiveRkgKeyNoise.lean` with
probabilistic decoding-error games, generic tail-union bounds, independent sub-Gaussian `ℓ_∞`
specializations, and exact `= 1` input-noise-shift failure theorems composing 1-round collective
public-key generation (`ThresholdFHE.collectivePK`), 2-round collective relinearization-key
generation (`ThresholdFHE.rkgRound1Share` and `ThresholdFHE.rkgRound2Share`), homomorphic BGV
comparison (`BGV.bgvEq`, `BGV.bgvSign`, and `BGV.bgvLt`), and 1-round additive `n`-of-`n`
threshold decryption (`ThresholdFHE.bgvDecrypt`). Background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[SmartVercauteren2014], [Hoeffding1963], [Vershynin2018].

1. **Equality (`thresholdRkgBgvEqDecodeErrorGame`)**: samples `s ← sLaw`, samples `rlk` from
   `collectiveRkgKeyLaw t b s rkgLaws` only when `3 ≤ t` (passing the zero key otherwise), samples
   two fresh encryptions of scalar plaintexts `x_a, x_b : ZMod t` and smudging errors
   `e_sm ← smErrLaw`, and checks whether `bgvDecrypt` of `BGV.bgvEq` disagrees with
   `if x_a = x_b then 1 else 0`. Provides `_le`, `_le_of_subgaussian`, and `_shift_eq_one`.
2. **Sign (`thresholdRkgBgvSignDecodeErrorGame`)**: samples `rlk` only when `5 ≤ t` and a single
   fresh encryption of scalar `x : ZMod t` with smudging errors `e_sm ← smErrLaw`, checking whether
   `bgvDecrypt` of `BGV.bgvSign` disagrees with
   `algebraMap (ZMod t) (Negacyclic (ZMod t) d) (BGV.signZMod x)`. Provides `_le`,
   `_le_of_subgaussian`, and `_shift_eq_one`.
3. **Half-range strict less-than (`thresholdRkgBgvLtDecodeErrorGame`)**: samples `rlk` only when
   `3 ≤ t` and two fresh encryptions of half-range scalars `x_a.val, x_b.val ≤ (t - 1) / 2` with
   smudging errors `e_sm ← smErrLaw`, checking whether `bgvDecrypt` of `BGV.bgvLt` disagrees with
   `if x_a.val < x_b.val then 1 else 0`. Provides `_le`, `_le_of_subgaussian`, and `_shift_eq_one`.

## Scope

* `ThresholdFHE.isKSK_rkg` requires per-share integer bounds `|(s i).coeffs idx| ≤ B_s` when RKG
  is active (`needRlk ∧ n ≠ 0 ∧ ℓ ≠ 0`), so `sLaw` does not model uniform `ZMod q` additive
  shares.
* While correctness bounds hold without `Nat.Coprime t q`, security of `t`-scaled RKG requires
  `Nat.Coprime t q`.
* All correctness and tail theorems require `[Fact t.Prime]` (plus `Odd t` on `bgvSign*` guarded on
  `d ≠ 0 →` for `_le`/`_le_of_subgaussian`, and half-range bounds
  `x_a.val, x_b.val ≤ (t - 1) / 2` on `bgvLt*`, with `x_a.val` guarded on `3 ≤ t →`) and operate
  on scalar plaintexts embedded via `algebraMap (ZMod t) (Negacyclic (ZMod t) d)` for arbitrary
  ring degree `d`.
* RKG hypotheses are guarded: `sLaw`, `ePkLaw`, `rLaw`, `e₃Law` on
  `needRlk ∧ n ≠ 0 ∧ ℓ ≠ 0 →` (with `needRlk` equal to `3 ≤ t` for `bgvEq` / `bgvLt` and `5 ≤ t`
  for `bgvSign`), `uLaw`, `e₀Law`, `e₁Law`, `e₂Law` additionally on `B_s ≠ 0 →`, and `hq_decomp`
  on `n ≠ 0 →` (at `n = 0`, `∑ i, s i = 0` and `collectiveRkgKeyLaw` yields the zero key, so
  `BGV.bgv{Pow,OddSum,Eq,Sign,Lt}` evaluate without `polyDecomp` or `q ≤ 2 ^ (ℓ * b)`).
  Partial-decryption smudging hypotheses `smErrLaw` are guarded on `d ≠ 0 → n ≠ 0 →`.
* For `bgvLt` at `t = 2`, `((2 : ZMod 2)⁻¹).valMinAbs = 0` zeros the ciphertext phase and
  `BGV.bgvLtNoise`, so RKG, input-noise, `ha_range`, and shift `hc : 3 ≤ t → |c| ≤ 1` hypotheses
  drop out under `3 ≤ t →`; unlike single-key `BGV.decrypt`, threshold `bgvDecrypt` still
  subtracts `2 • ∑ i, e_sm i` before `centerLiftPoly`, so `smErrLaw` and `hdec` remain active when
  `n ≠ 0 ∧ d ≠ 0` (and drop out when `n = 0 ∨ d = 0`).
* Shift-failure theorems reuse `BGV.phase_encrypt_add_shift` with scalar shift
  `((q / t : ℕ) : ℤ) • (c • 1)` (`|c| ≤ 1`, guarded on `3 ≤ t →` for `bgvLt`), tracking
  wrap-around noise `+ q % t`; `NeZero q` is derived locally on all three `_shift_eq_one` theorems
  (from unconditional `hdec` on `bgvEq` / `bgvSign`, and from `hne` on `bgvLt`).
* Variance proxies `σ_* : ℝ≥0` are unguarded (under Lean's total-division convention,
  `-x ^ 2 / 0 = 0`, giving `2 * Real.exp 0 = 2`).
* Active/malicious security, zero-knowledge proofs, adaptive corruption, modulus switching, RNS
  variants, computational RLWE reductions, and full-range comparison beyond `(t - 1) / 2` are out
  of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.thresholdRkgBgvEqDecodeErrorGame`: collective-RKG threshold
  `BGV.bgvEq` decoding-error game.
* `Cslib.Crypto.RLWE.ThresholdFHE.thresholdRkgBgvSignDecodeErrorGame`: collective-RKG threshold
  `BGV.bgvSign` decoding-error game.
* `Cslib.Crypto.RLWE.ThresholdFHE.thresholdRkgBgvLtDecodeErrorGame`: collective-RKG threshold
  `BGV.bgvLt` decoding-error game.

## Main results

Under namespace `Cslib.Crypto.RLWE.ThresholdFHE`:

* `succProbability_thresholdRkgBgvEqDecodeErrorGame_le`,
  `succProbability_thresholdRkgBgvEqDecodeErrorGame_le_of_subgaussian`,
  `succProbability_thresholdRkgBgvEqDecodeErrorGame_shift_eq_one`:
  tail-union, sub-Gaussian, and exact `= 1` shift-failure theorems for threshold `BGV.bgvEq`.
* `succProbability_thresholdRkgBgvSignDecodeErrorGame_le`,
  `succProbability_thresholdRkgBgvSignDecodeErrorGame_le_of_subgaussian`,
  `succProbability_thresholdRkgBgvSignDecodeErrorGame_shift_eq_one`:
  tail-union, sub-Gaussian, and exact `= 1` shift-failure theorems for threshold `BGV.bgvSign`.
* `succProbability_thresholdRkgBgvLtDecodeErrorGame_le`,
  `succProbability_thresholdRkgBgvLtDecodeErrorGame_le_of_subgaussian`,
  `succProbability_thresholdRkgBgvLtDecodeErrorGame_shift_eq_one`:
  tail-union, sub-Gaussian, and exact `= 1` shift-failure theorems for threshold `BGV.bgvLt`.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), pp. 1–36, 2014.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.BGV Cslib.Probability
open Cslib.ForMathlib.Polynomial.FiniteFieldCompare
open scoped NNReal ENNReal

/-! ### 1. Shared Private Phase Helpers -/

private theorem toOuterMeasure_smErr_pure_le {d n B_sm : ℕ}
    (smErrLaw : PMF (Fin n → Negacyclic ℤ d)) (δ_sm : ℝ≥0) (ev : Set Bool)
    (pred : (Fin n → Negacyclic ℤ d) → Bool)
    (hsm : n ≠ 0 →
      smErrLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm)
    (hclean : ∀ e_sm, (∀ i idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ)) → pred e_sm ∉ ev) :
    (smErrLaw.bind fun e_sm => PMF.pure (pred e_sm)).toOuterMeasure ev ≤
      ((if n = 0 then 0 else δ_sm : ℝ≥0) : ℝ≥0∞) := by
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, ENNReal.coe_zero]
    exact PMF.toOuterMeasure_bind_le smErrLaw _ _ fun e_sm => by
      rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (hclean e_sm fun i => i.elim0)]
  · rw [ite_eq_right hn]
    exact (toOuterMeasure_bind_tail_le smErrLaw _ _ ev (hsm hn) fun e_sm he_sm => by
      rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (hclean e_sm he_sm)]
      exact le_rfl).trans_eq (congrArg ((↑· : ℝ≥0 → ℝ≥0∞)) (add_zero _))

private theorem toOuterMeasure_twoInput_cmp_le
    {d q n B_a B_b B_sm : ℕ} [NeZero q] (skipIn : Prop) [Decidable skipIn]
    (errALaw errBLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (shiftA shiftB : Negacyclic ℤ d) (δ_a δ_b δ_sm : ℝ≥0) (ev : Set Bool)
    (pred : Negacyclic (ZMod q) d → Negacyclic ℤ d →
      Negacyclic (ZMod q) d → Negacyclic ℤ d → (Fin n → Negacyclic ℤ d) → Bool)
    (ha : ¬ skipIn →
      errALaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_a : ℤ)} ≤ δ_a)
    (hb : ¬ skipIn →
      errBLaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_b : ℤ)} ≤ δ_b)
    (hsm : n ≠ 0 →
      smErrLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm)
    (hclean : ∀ a_a e_a a_b e_b e_sm,
      (¬ skipIn → ∀ idx, |e_a.coeffs idx| ≤ (B_a : ℤ)) →
      (¬ skipIn → ∀ idx, |e_b.coeffs idx| ≤ (B_b : ℤ)) →
      (∀ i idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ)) →
      pred a_a (e_a + shiftA) a_b (e_b + shiftB) e_sm ∉ ev) :
    ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
      (errALaw.map (· + shiftA)).bind fun e_a =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
      (errBLaw.map (· + shiftB)).bind fun e_b =>
      smErrLaw.bind fun e_sm => PMF.pure (pred a_a e_a a_b e_b e_sm)).toOuterMeasure ev ≤
      (((if skipIn then 0 else δ_a + δ_b) + (if n = 0 then 0 else δ_sm) : ℝ≥0) : ℝ≥0∞) := by
  have h := PMF.toOuterMeasure_bind_le (PMF.uniformOfFintype (Negacyclic (ZMod q) d))
    (fun a_a =>
      (errALaw.map (· + shiftA)).bind fun e_a =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
      (errBLaw.map (· + shiftB)).bind fun e_b =>
      smErrLaw.bind fun e_sm => PMF.pure (pred a_a e_a a_b e_b e_sm)) ev
    (error := (((if skipIn then 0 else δ_a) + ((if skipIn then 0 else δ_b) +
      (if n = 0 then 0 else δ_sm)) : ℝ≥0) : ℝ≥0∞)) fun a_a => by
    rw [PMF.bind_map]
    refine toOuterMeasure_guard_bind_le errALaw _ skipIn _ δ_a _ ev ha fun e_a he_a => ?_
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a_b => ?_
    rw [PMF.bind_map]
    exact toOuterMeasure_guard_bind_le errBLaw _ skipIn _ δ_b _ ev hb fun e_b he_b =>
      toOuterMeasure_smErr_pure_le smErrLaw δ_sm ev _ hsm fun e_sm he_sm =>
        hclean a_a e_a a_b e_b e_sm he_a he_b he_sm
  exact h.trans_eq (congrArg ((↑· : ℝ≥0 → ℝ≥0∞))
    (by by_cases hs : skipIn <;> simp [hs, add_assoc]))

private theorem phase_encrypt_scalar_spec {d t q B : ℕ} [NeZero t]
    (s a : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (he : ∀ idx, |e.coeffs idx| ≤ (B : ℤ)) (x : ZMod t) :
    ∃ v : Negacyclic ℤ d,
      (BGV.encrypt t s a e (algebraMap (ZMod t) (Negacyclic (ZMod t) d) x)).phase s =
        castPoly v ∧
      castPoly (q := t) v = algebraMap (ZMod t) (Negacyclic (ZMod t) d) x ∧
      ∀ idx : Fin d, |v.coeffs idx| ≤ (t / 2 + t * B : ℕ) :=
  ⟨centerLiftPoly (algebraMap (ZMod t) _ x) + (t : ℤ) • e, BGV.phase_encrypt t s a e _,
    by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
    fun idx => BGV.abs_encrypt_phase_le _ he idx⟩

private theorem phase_encrypt_scalar_shift_spec {d t q B : ℕ} [NeZero t]
    (s a : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d) (c : ℤ) (hc : |c| ≤ 1)
    (he : ∀ idx, |e.coeffs idx| ≤ (B : ℤ)) (x : ZMod t) :
    ∃ v : Negacyclic ℤ d,
      (BGV.encrypt t s a (e + ((q / t : ℕ) : ℤ) • (c • (1 : Negacyclic ℤ d)))
        (algebraMap (ZMod t) (Negacyclic (ZMod t) d) x)).phase s = castPoly v ∧
      castPoly (q := t) v =
        algebraMap (ZMod t) (Negacyclic (ZMod t) d) (x - (c : ZMod t) * (q : ZMod t)) ∧
      ∀ idx : Fin d, |v.coeffs idx| ≤ (t / 2 + t * B + q % t : ℕ) := by
  obtain ⟨hph, hm, hv⟩ := BGV.phase_encrypt_add_shift s a e (c • 1) he
    (fun i => (BGV.abs_zsmul_one_coeffs_le c i).trans hc)
    (algebraMap (ZMod t) (Negacyclic (ZMod t) d) x)
  rw [BGV.algebraMap_sub_shift_eq] at hm
  exact ⟨_, hph, hm, hv⟩

private theorem succProbability_cmp_le_of_d_zero {d : ℕ} {g : Game} {r : ℝ≥0}
    (h0 : d = 0 → g.toOuterMeasure {true} ≤ 0)
    (hne : d ≠ 0 → g.toOuterMeasure {true} ≤ r) :
    g.succProbability ≤ if d = 0 then 0 else r := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hd0 : d = 0
  · simpa only [hd0, ↓reduceIte, ENNReal.coe_zero] using h0 hd0
  · simpa only [hd0, ↓reduceIte] using hne hd0

private theorem toOuterMeasure_cmp_two_d_zero_le {t q ℓ n : ℕ} [NeZero q]
    (sLaw : PMF (Fin n → Negacyclic ℤ 0))
    (rlkLaw : (Fin n → Negacyclic ℤ 0) → PMF (KeySwitchKey 0 q ℓ))
    (errALaw errBLaw : PMF (Negacyclic ℤ 0)) (smErrLaw : PMF (Fin n → Negacyclic ℤ 0))
    (op : KeySwitchKey 0 q ℓ → Ciphertext 0 q → Ciphertext 0 q → Ciphertext 0 q)
    (m_a m_b out : Negacyclic (ZMod t) 0) :
    (sLaw.bind fun s => (rlkLaw s).bind fun rlk =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) 0)).bind fun a_a => errALaw.bind fun e_a =>
      (PMF.uniformOfFintype (Negacyclic (ZMod q) 0)).bind fun a_b => errBLaw.bind fun e_b =>
      smErrLaw.bind fun e_sm =>
      let ct := op rlk (BGV.encrypt t (castPoly (∑ i, s i)) a_a e_a m_a)
        (BGV.encrypt t (castPoly (∑ i, s i)) a_b e_b m_b)
      PMF.pure (decide (bgvDecrypt t Finset.univ ct
        (fun i => bgvPartial t ct (castPoly (s i)) (e_sm i)) ≠ out))).toOuterMeasure {true} ≤ 0 :=
  PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
  PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
  PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
  PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by
      simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
      exact Negacyclic.ext (funext fun idx => idx.elim0))]

private theorem bgvDecrypt_bgvLt_two_eq_zero {d q ℓ n B_sm : ℕ} (b : ℕ)
    (s : Fin n → Negacyclic ℤ d) (rlk : KeySwitchKey d q ℓ)
    (ct_a ct_b : Ciphertext d q) (e_sm : Fin n → Negacyclic ℤ d)
    (hsm : ∀ i idx, |(e_sm i).coeffs idx| ≤ (B_sm : ℤ))
    (hdec : n ≠ 0 → 2 * (n * 2 * B_sm) < q) :
    bgvDecrypt 2 Finset.univ (BGV.bgvLt 2 b ℓ rlk ct_a ct_b)
      (fun i => bgvPartial 2 (BGV.bgvLt 2 b ℓ rlk ct_a ct_b) (castPoly (s i)) (e_sm i)) = 0 := by
  have hph : (BGV.bgvLt 2 b ℓ rlk ct_a ct_b).phase (castPoly (∑ i, s i)) = 0 :=
    BGV.bgvLt_two_phase_eq_zero b _ rlk ct_a ct_b
  by_cases hn : n = 0
  · subst hn
    have hbody : (BGV.bgvLt 2 b ℓ rlk ct_a ct_b).body = 0 := by
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, map_zero, Ciphertext.phase, mul_zero,
        sub_zero] using hph
    exact Negacyclic.ext (funext fun idx => by
      simp [bgvDecrypt, combine, BGV.decrypt, Ciphertext.phase, hbody,
        Negacyclic.coeffs_mapPoly, coeffs_centerLiftPoly])
  · exact bgv_decrypt_correct (B_v := 0) (B_sm := B_sm) _ (fun i => castPoly (s i))
      (map_sum _ _ _).symm _ 0 0 e_sm (by simpa only [map_zero] using hph) (by simp)
      (fun _ => by simp) hsm (by simpa only [zero_add] using hdec hn)

/-! ### 2. Collective-RKG Threshold Homomorphic Equality (`bgvEq`) -/

/-- Probabilistic decoding-error game for 1-round `collectivePK` + 2-round collective `RKG` +
`BGV.bgvEq` + 1-round additive `n`-of-`n` `bgvDecrypt` on scalar plaintexts `x_a, x_b : ZMod t`:
samples `rlk` from `collectiveRkgKeyLaw t b s rkgLaws` only when `3 ≤ t` (passing the zero key
otherwise) and checks whether decryption disagrees with `if x_a = x_b then 1 else 0`. -/
@[expose] noncomputable def thresholdRkgBgvEqDecodeErrorGame
    {d t q ℓ n : ℕ} [NeZero q] (b : ℕ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (errALaw errBLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (x_a x_b : ZMod t) : Game :=
  let m_a := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a
  let m_b := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_b
  let out : Negacyclic (ZMod t) d := if x_a = x_b then 1 else 0
  sLaw.bind fun s =>
  (if 3 ≤ t then collectiveRkgKeyLaw t b s rkgLaws
   else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind fun rlk =>
  (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
  errALaw.bind fun e_a =>
  (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
  errBLaw.bind fun e_b =>
  smErrLaw.bind fun e_sm =>
  let ct := BGV.bgvEq t b ℓ rlk (BGV.encrypt t (castPoly (∑ i, s i)) a_a e_a m_a)
    (BGV.encrypt t (castPoly (∑ i, s i)) a_b e_b m_b)
  PMF.pure (decide (bgvDecrypt t Finset.univ ct
    (fun i => bgvPartial t ct (castPoly (s i)) (e_sm i)) ≠ out))

private theorem toOuterMeasure_thresholdRkgBgvEq_le
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_a B_b B_sm : ℕ} [Fact t.Prime] [NeZero q]
    (hd : d ≠ 0) (b : ℕ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (errALaw errBLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (x_a x_a' x_b : ZMod t) (shiftA : Negacyclic ℤ d) (B_effA : ℕ)
    (hshiftA : ∀ (s : Negacyclic (ZMod q) d) (a : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d),
      (∀ idx, |e.coeffs idx| ≤ (B_a : ℤ)) →
      ∃ v : Negacyclic ℤ d,
        (BGV.encrypt t s a (e + shiftA) (algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a)).phase
          s = castPoly v ∧
        castPoly (q := t) v = algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a' ∧
        ∀ idx : Fin d, |v.coeffs idx| ≤ (B_effA : ℕ))
    (hq_decomp : n ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * (BGV.bgvEqNoise d t b ℓ (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2)
      B_effA (t / 2 + t * B_b) + n * t * B_sm) < q)
    (ev : Set Bool) (δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ_a δ_b δ_sm : ℝ≥0)
    (hs : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      sLaw.toOuterMeasure {s | ¬ ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ)} ≤ δ_s)
    (hepk : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.ePkLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.uLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₀Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₀)
    (he₁ : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₁Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₁)
    (hr : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.rLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ)} ≤ δ_r)
    (he₂ : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₂Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₂)
    (he₃ : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.e₃Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₃)
    (ha : errALaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_a : ℤ)} ≤ δ_a)
    (hb : errBLaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_b : ℤ)} ≤ δ_b)
    (hsm : n ≠ 0 →
      smErrLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm)
    (hev : decide ((if x_a' = x_b then (1 : Negacyclic (ZMod t) d) else 0) ≠
      if x_a = x_b then 1 else 0) ∉ ev) :
    (thresholdRkgBgvEqDecodeErrorGame (q := q) b sLaw rkgLaws (errALaw.map (· + shiftA)) errBLaw
      smErrLaw x_a x_b).toOuterMeasure ev ≤
      (((if 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 then δ_s + δ_pk + δ_r + δ_e₃ else 0) +
        (if 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then δ_u + δ_e₀ + δ_e₁ + δ_e₂ else 0) +
        (δ_a + δ_b) + (if n = 0 then 0 else δ_sm) : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  unfold thresholdRkgBgvEqDecodeErrorGame
  refine (toOuterMeasure_rkgCond_bind_le (3 ≤ t) t b sLaw rkgLaws _ ev
    δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ ((δ_a + δ_b) + if n = 0 then 0 else δ_sm)
    (fun h => hs ⟨h.1, h.2.1, h.2.2.1⟩) (fun h => hepk ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun h => hu ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) (fun h => he₀ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)
    (fun h => he₁ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) (fun h => hr ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun h => he₂ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) (fun h => he₃ ⟨h.1, h.2.1, h.2.2.1⟩)
    fun s rlk hzero hrlk _ => ?_).trans_eq
    (congrArg ((↑· : ℝ≥0 → ℝ≥0∞)) (by simp [hd, add_assoc]))
  have h := toOuterMeasure_twoInput_cmp_le (q := q) (B_a := B_a) (B_b := B_b) (B_sm := B_sm)
    False errALaw errBLaw smErrLaw shiftA 0 δ_a δ_b δ_sm ev
    (fun a_a e_a a_b e_b e_sm =>
      let ct := BGV.bgvEq t b ℓ rlk
        (BGV.encrypt t (castPoly (∑ i, s i)) a_a e_a (algebraMap (ZMod t) _ x_a))
        (BGV.encrypt t (castPoly (∑ i, s i)) a_b e_b (algebraMap (ZMod t) _ x_b))
      decide (bgvDecrypt t Finset.univ ct
        (fun i => bgvPartial t ct (castPoly (s i)) (e_sm i)) ≠
        if x_a = x_b then 1 else 0))
    (fun _ => ha) (fun _ => hb) hsm fun a_a e_a a_b e_b e_sm he_a he_b he_sm => by
    let ct := BGV.bgvEq t b ℓ rlk
      (BGV.encrypt t (castPoly (∑ i, s i)) a_a (e_a + shiftA) (algebraMap (ZMod t) _ x_a))
      (BGV.encrypt t (castPoly (∑ i, s i)) a_b (e_b + 0) (algebraMap (ZMod t) _ x_b))
    have hphase : ∃ v, ct.phase (castPoly (∑ i, s i)) = castPoly v ∧
        castPoly (q := t) v = (if x_a' = x_b then 1 else 0) ∧
        ∀ idx : Fin d, |v.coeffs idx| ≤
          BGV.bgvEqNoise d t b ℓ (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2)
            B_effA (t / 2 + t * B_b) := by
      have ha' := hshiftA (castPoly (∑ i, s i)) a_a e_a (he_a not_false)
      have hb' := phase_encrypt_scalar_spec (q := q) (castPoly (∑ i, s i)) a_b e_b
        (he_b not_false) x_b
      by_cases hn : n = 0
      · subst hn
        have hs0 : castPoly (q := q) (∑ i : Fin 0, s i) = 0 := by simp
        obtain ⟨v, hph, hm, hv⟩ := BGV.bgvEq_phase_zero_rlk b ℓ _ _ _ _
          (fun _ => by simpa only [hs0] using ha')
          (fun _ => by simpa only [hs0, add_zero] using hb')
        refine ⟨v, ?_, hm.trans (BGV.aeval_eqPoly_algebraMap x_a' x_b), ?_⟩
        · simpa only [ct, hs0, add_zero, hzero rfl] using hph
        · simpa only [rkgNoiseBound, zero_pow two_ne_zero, zero_mul, zero_add] using hv
      · by_cases ht3 : 3 ≤ t
        · obtain ⟨err, hksk, herr⟩ := hrlk ht3
          obtain ⟨v, hph, hm, hv⟩ := BGV.bgvEq_phase_and_noise_le b ℓ _ B_effA (t / 2 + t * B_b)
            _ rlk err _ _ _ _ (fun _ => ha') (fun _ => by simpa only [add_zero] using hb')
            (fun _ => Nat.zero_lt_of_lt hdec) (fun _ => hq_decomp hn ht3) (fun _ => hksk)
            (fun _ => herr)
          exact ⟨v, by simpa only [ct, add_zero] using hph,
            hm.trans (BGV.aeval_eqPoly_algebraMap x_a' x_b), hv⟩
        · obtain ⟨v, hph, hm, hv⟩ := BGV.bgvEq_phase_and_noise_le b ℓ _ B_effA (t / 2 + t * B_b)
            _ rlk 0 _ _ _ _ (fun _ => ha') (fun _ => by simpa only [add_zero] using hb')
            (fun h => absurd h ht3) (fun h => absurd h ht3) (fun h => absurd h ht3)
            (fun h => absurd h ht3)
          exact ⟨v, by simpa only [ct, add_zero] using hph,
            hm.trans (BGV.aeval_eqPoly_algebraMap x_a' x_b), hv⟩
    obtain ⟨v, hph, hm, hv⟩ := hphase
    have hok := bgv_decrypt_correct _ (fun i => castPoly (s i)) (map_sum _ _ _).symm ct v _ e_sm
      hph hm hv he_sm hdec
    simpa only [ct, hok] using hev
  simpa only [show (fun x : Negacyclic ℤ d => x + 0) = id from funext add_zero,
    PMF.map_id, id_eq, ite_false] using h

/-- Tail-union bound for `thresholdRkgBgvEqDecodeErrorGame` over prime `ZMod t`: collapses to `0`
at `d = 0`, drops RKG tails when `¬ (3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0)` (and `u/e₀/e₁/e₂` additionally at
`B_s = 0`), and drops `δ_sm` at `n = 0`. -/
theorem succProbability_thresholdRkgBgvEqDecodeErrorGame_le
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_a B_b B_sm : ℕ} [Fact t.Prime] [NeZero q] (b : ℕ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (errALaw errBLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (x_a x_b : ZMod t)
    (hq_decomp : d ≠ 0 → n ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 2 * (BGV.bgvEqNoise d t b ℓ
      (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2)
      (t / 2 + t * B_a) (t / 2 + t * B_b) + n * t * B_sm) < q)
    (δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ_a δ_b δ_sm : ℝ≥0)
    (hs : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      sLaw.toOuterMeasure {s | ¬ ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ)} ≤ δ_s)
    (hepk : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.ePkLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.uLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₀Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₀)
    (he₁ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₁Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₁)
    (hr : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.rLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ)} ≤ δ_r)
    (he₂ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₂Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₂)
    (he₃ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.e₃Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₃)
    (ha : d ≠ 0 → errALaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_a : ℤ)} ≤ δ_a)
    (hb : d ≠ 0 → errBLaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_b : ℤ)} ≤ δ_b)
    (hsm : d ≠ 0 → n ≠ 0 →
      smErrLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (thresholdRkgBgvEqDecodeErrorGame (q := q) b sLaw rkgLaws errALaw errBLaw smErrLaw
      x_a x_b).succProbability ≤
      if d = 0 then 0
      else
        (if 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 then δ_s + δ_pk + δ_r + δ_e₃ else 0) +
        (if 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then δ_u + δ_e₀ + δ_e₁ + δ_e₂ else 0) +
        (δ_a + δ_b) + (if n = 0 then 0 else δ_sm) := by
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  refine succProbability_cmp_le_of_d_zero
    (fun hd0 => by
      subst hd0
      exact toOuterMeasure_cmp_two_d_zero_le sLaw _ errALaw errBLaw smErrLaw
        (BGV.bgvEq t b ℓ) _ _ _)
    fun hd0 => by
    simpa only [show (fun x : Negacyclic ℤ d => x) = id from rfl, PMF.map_id, add_zero, id_eq] using
      toOuterMeasure_thresholdRkgBgvEq_le hd0 b sLaw rkgLaws errALaw errBLaw smErrLaw x_a x_a x_b 0
        (t / 2 + t * B_a)
        (fun s a e he => by simpa only [add_zero] using phase_encrypt_scalar_spec s a e he x_a)
        (hq_decomp hd0) (hdec hd0) {true}
        δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ_a δ_b δ_sm
        (hs hd0) (hepk hd0) (hu hd0) (he₀ hd0) (he₁ hd0) (hr hd0) (he₂ hd0) (he₃ hd0)
        (ha hd0) (hb hd0) (hsm hd0) (by simp)

/-- Independent sub-Gaussian tail specialization of
`succProbability_thresholdRkgBgvEqDecodeErrorGame_le` via
`RLWE.toOuterMeasure_poly{,Family,Matrix}OfCoeffLaw_le`. Variance proxies `σ_* : ℝ≥0` are
unguarded (under Lean's total-division convention, `-x ^ 2 / 0 = 0`, giving
`2 * Real.exp 0 = 2`). -/
theorem succProbability_thresholdRkgBgvEqDecodeErrorGame_le_of_subgaussian
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_a B_b B_sm : ℕ} [Fact t.Prime] [NeZero q]
    {Ω_s Ω_pk Ω_u Ω_e₀ Ω_e₁ Ω_r Ω_e₂ Ω_e₃ Ω_a Ω_b Ω_sm : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_pk] [MeasurableSpace Ω_pk] [MeasurableSingletonClass Ω_pk]
    [Finite Ω_u] [MeasurableSpace Ω_u] [MeasurableSingletonClass Ω_u]
    [Finite Ω_e₀] [MeasurableSpace Ω_e₀] [MeasurableSingletonClass Ω_e₀]
    [Finite Ω_e₁] [MeasurableSpace Ω_e₁] [MeasurableSingletonClass Ω_e₁]
    [Finite Ω_r] [MeasurableSpace Ω_r] [MeasurableSingletonClass Ω_r]
    [Finite Ω_e₂] [MeasurableSpace Ω_e₂] [MeasurableSingletonClass Ω_e₂]
    [Finite Ω_e₃] [MeasurableSpace Ω_e₃] [MeasurableSingletonClass Ω_e₃]
    [Finite Ω_a] [MeasurableSpace Ω_a] [MeasurableSingletonClass Ω_a]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_sm] [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (b : ℕ)
    (μ_s : Fin n × Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (μ_pk : Fin n × Fin d → PMF Ω_pk) (val_pk : Ω_pk → ℤ) (σ_pk : ℝ≥0)
    (μ_u : (Fin n × Fin ℓ) × Fin d → PMF Ω_u) (val_u : Ω_u → ℤ) (σ_u : ℝ≥0)
    (μ_e₀ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₀) (val_e₀ : Ω_e₀ → ℤ) (σ_e₀ : ℝ≥0)
    (μ_e₁ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₁) (val_e₁ : Ω_e₁ → ℤ) (σ_e₁ : ℝ≥0)
    (μ_r : (Fin n × Fin ℓ) × Fin d → PMF Ω_r) (val_r : Ω_r → ℤ) (σ_r : ℝ≥0)
    (μ_e₂ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₂) (val_e₂ : Ω_e₂ → ℤ) (σ_e₂ : ℝ≥0)
    (μ_e₃ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₃) (val_e₃ : Ω_e₃ → ℤ) (σ_e₃ : ℝ≥0)
    (μ_a : Fin d → PMF Ω_a) (val_a : Ω_a → ℤ) (σ_a : ℝ≥0)
    (μ_b : Fin d → PMF Ω_b) (val_b : Ω_b → ℤ) (σ_b : ℝ≥0)
    (μ_sm : Fin n × Fin d → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_s : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s p).toMeasure)
    (hsub_pk : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_pk x : ℝ)) (σ_pk ^ 2) (μ_pk p).toMeasure)
    (hsub_u : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_u x : ℝ)) (σ_u ^ 2) (μ_u p).toMeasure)
    (hsub_e₀ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₀ x : ℝ)) (σ_e₀ ^ 2) (μ_e₀ p).toMeasure)
    (hsub_e₁ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₁ x : ℝ)) (σ_e₁ ^ 2) (μ_e₁ p).toMeasure)
    (hsub_r : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_r x : ℝ)) (σ_r ^ 2) (μ_r p).toMeasure)
    (hsub_e₂ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₂ x : ℝ)) (σ_e₂ ^ 2) (μ_e₂ p).toMeasure)
    (hsub_e₃ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₃ x : ℝ)) (σ_e₃ ^ 2) (μ_e₃ p).toMeasure)
    (hsub_a : d ≠ 0 →
      ∀ idx, HasSubgaussianMGF (fun x => (val_a x : ℝ)) (σ_a ^ 2) (μ_a idx).toMeasure)
    (hsub_b : d ≠ 0 →
      ∀ idx, HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b idx).toMeasure)
    (hsub_sm : d ≠ 0 → n ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm p).toMeasure)
    (x_a x_b : ZMod t)
    (hq_decomp : d ≠ 0 → n ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 2 * (BGV.bgvEqNoise d t b ℓ
      (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2)
      (t / 2 + t * B_a) (t / 2 + t * B_b) + n * t * B_sm) < q) :
    let rkgLaws : CollectiveRkgNoiseLaws d ℓ n := ⟨
    (Probability.PMF.pi μ_pk).map fun ω i => Negacyclic.ofCoeffs fun j => val_pk (ω (i, j)),
    (Probability.PMF.pi μ_u).map fun ω i j => Negacyclic.ofCoeffs fun p => val_u (ω ((i, j), p)),
    (Probability.PMF.pi μ_e₀).map fun ω i j => Negacyclic.ofCoeffs fun p => val_e₀ (ω ((i, j), p)),
    (Probability.PMF.pi μ_e₁).map fun ω i j => Negacyclic.ofCoeffs fun p => val_e₁ (ω ((i, j), p)),
    (Probability.PMF.pi μ_r).map fun ω i j => Negacyclic.ofCoeffs fun p => val_r (ω ((i, j), p)),
    (Probability.PMF.pi μ_e₂).map fun ω i j => Negacyclic.ofCoeffs fun p => val_e₂ (ω ((i, j), p)),
    (Probability.PMF.pi μ_e₃).map fun ω i j => Negacyclic.ofCoeffs fun p => val_e₃ (ω ((i, j), p))⟩
    (thresholdRkgBgvEqDecodeErrorGame (q := q) b
      ((Probability.PMF.pi μ_s).map fun ω i => Negacyclic.ofCoeffs fun j => val_s (ω (i, j)))
      rkgLaws
      ((Probability.PMF.pi μ_a).map fun ω => Negacyclic.ofCoeffs fun idx => val_a (ω idx))
      ((Probability.PMF.pi μ_b).map fun ω => Negacyclic.ofCoeffs fun idx => val_b (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun j => val_sm (ω (i, j)))
      x_a x_b).succProbability ≤
      if d = 0 then 0
      else
        (if 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 then
          Real.toNNReal (((n * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
          Real.toNNReal (((n * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_pk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pk : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_r + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_r : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₃ : ℝ) ^ 2))))
        else 0) +
        (if 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_u + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_u : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₀ : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₁ : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₂ : ℝ) ^ 2))))
        else 0) +
        (Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_a + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_a : ℝ) ^ 2)))) +
         Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2))))) +
        (if n = 0 then 0 else
          Real.toNNReal (((n * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  succProbability_thresholdRkgBgvEqDecodeErrorGame_le b _ _ _ _ _ x_a x_b hq_decomp hdec
    _ _ _ _ _ _ _ _ _ _ _
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyFamilyOfCoeffLaw_le _ _ _ _ (hsub_s hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyFamilyOfCoeffLaw_le _ _ _ _ (hsub_pk hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_u hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_e₀ hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_e₁ hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_r hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_e₂ hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_e₃ hd hg))
    (fun hd => toOuterMeasure_polyOfCoeffLaw_le μ_a val_a σ_a B_a (hsub_a hd))
    (fun hd => toOuterMeasure_polyOfCoeffLaw_le μ_b val_b σ_b B_b (hsub_b hd))
    (fun hd hn => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyFamilyOfCoeffLaw_le _ _ _ _ (hsub_sm hd hn))

/-- Exact `= 1` input-error-shift failure for `thresholdRkgBgvEqDecodeErrorGame`: shifting
`errALaw` by `((q / t : ℕ) : ℤ) • (c • 1)` (`|c| ≤ 1`) whenever
`decide (x_a - c * (q : ZMod t) = x_b) ≠ decide (x_a = x_b)` forces semantic equality decoding
failure on every supported draw, tracking wrap-around noise `+ q % t`. Derives `NeZero q` locally
from unconditional `hdec`. -/
theorem succProbability_thresholdRkgBgvEqDecodeErrorGame_shift_eq_one
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_a B_b B_sm : ℕ} [Fact t.Prime]
    (hd : d ≠ 0) (b : ℕ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (errALaw errBLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (x_a x_b : ZMod t) (c : ℤ) (hc : |c| ≤ 1)
    (hne : decide (x_a - (c : ZMod t) * (q : ZMod t) = x_b) ≠ decide (x_a = x_b))
    (hq_decomp : n ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * (BGV.bgvEqNoise d t b ℓ (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2)
      (t / 2 + t * B_a + q % t) (t / 2 + t * B_b) + n * t * B_sm) < q)
    (hs_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ s ∈ sLaw.support, ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ))
    (hepk_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ e ∈ rkgLaws.ePkLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ))
    (hu_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ rkgLaws.uLaw.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ))
    (he₀_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ rkgLaws.e₀Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ))
    (he₁_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ rkgLaws.e₁Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ))
    (hr_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ e ∈ rkgLaws.rLaw.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ))
    (he₂_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ rkgLaws.e₂Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ))
    (he₃_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ e ∈ rkgLaws.e₃Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ))
    (ha_supp : ∀ e ∈ errALaw.support, ∀ idx, |e.coeffs idx| ≤ (B_a : ℤ))
    (hb_supp : ∀ e ∈ errBLaw.support, ∀ idx, |e.coeffs idx| ≤ (B_b : ℤ))
    (hsm_supp : n ≠ 0 → ∀ e ∈ smErrLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let e_shift : Negacyclic ℤ d := ((q / t : ℕ) : ℤ) • (c • (1 : Negacyclic ℤ d))
    (thresholdRkgBgvEqDecodeErrorGame (q := q) b sLaw rkgLaws (errALaw.map (· + e_shift)) errBLaw
      smErrLaw x_a x_b).succProbability = 1 := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  intro _ e_shift
  have hout_ne := BGV.ite_one_zero_ne_of_decide_ne (R := ZMod t) hd hne
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [add_zero, ite_self, ENNReal.coe_zero] using
    toOuterMeasure_thresholdRkgBgvEq_le hd b sLaw rkgLaws errALaw errBLaw smErrLaw x_a
      (x_a - (c : ZMod t) * (q : ZMod t)) x_b e_shift (t / 2 + t * B_a + q % t)
      (fun s a e he => phase_encrypt_scalar_shift_spec s a e c hc he x_a)
      hq_decomp hdec {false} 0 0 0 0 0 0 0 0 0 0 0
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hs_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hepk_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hu_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₀_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₁_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hr_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₂_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₃_supp h))
      (toOuterMeasure_bad_le_zero_of_supp ha_supp)
      (toOuterMeasure_bad_le_zero_of_supp hb_supp)
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hsm_supp h))
      (by simp [hout_ne])

/-! ### 3. Collective-RKG Threshold Homomorphic Sign (`bgvSign`) -/

/-- Probabilistic decoding-error game for 1-round `collectivePK` + 2-round collective `RKG` +
`BGV.bgvSign` + 1-round additive `n`-of-`n` `bgvDecrypt` on scalar plaintext `x : ZMod t`:
samples `rlk` from `collectiveRkgKeyLaw t b s rkgLaws` only when `5 ≤ t` (passing the zero key
otherwise) and checks whether decryption disagrees with
`algebraMap (ZMod t) (Negacyclic (ZMod t) d) (BGV.signZMod x)`. -/
@[expose] noncomputable def thresholdRkgBgvSignDecodeErrorGame
    {d t q ℓ n : ℕ} [NeZero q] (b : ℕ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (inErrLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (x : ZMod t) : Game :=
  let m := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x
  let out := algebraMap (ZMod t) (Negacyclic (ZMod t) d) (BGV.signZMod x)
  sLaw.bind fun s =>
  (if 5 ≤ t then collectiveRkgKeyLaw t b s rkgLaws
   else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind fun rlk =>
  (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
  inErrLaw.bind fun e_in =>
  smErrLaw.bind fun e_sm =>
  let ct := BGV.bgvSign t b ℓ rlk (BGV.encrypt t (castPoly (∑ i, s i)) a e_in m)
  PMF.pure (decide (bgvDecrypt t Finset.univ ct
    (fun i => bgvPartial t ct (castPoly (s i)) (e_sm i)) ≠ out))

private theorem toOuterMeasure_thresholdRkgBgvSign_le
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_in B_sm : ℕ} [Fact t.Prime] [NeZero q]
    (ht : Odd t) (hd : d ≠ 0) (b : ℕ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (inErrLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (x x' : ZMod t) (shift : Negacyclic ℤ d) (B_eff : ℕ)
    (hshift : ∀ (s a : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d),
      (∀ idx, |e.coeffs idx| ≤ (B_in : ℤ)) →
      ∃ v : Negacyclic ℤ d,
        (BGV.encrypt t s a (e + shift) (algebraMap (ZMod t) (Negacyclic (ZMod t) d) x)).phase
          s = castPoly v ∧
        castPoly (q := t) v = algebraMap (ZMod t) (Negacyclic (ZMod t) d) x' ∧
        ∀ idx : Fin d, |v.coeffs idx| ≤ (B_eff : ℕ))
    (hq_decomp : n ≠ 0 → 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * (BGV.bgvSignNoise d t b ℓ (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2)
      B_eff + n * t * B_sm) < q)
    (ev : Set Bool) (δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ_in δ_sm : ℝ≥0)
    (hs : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      sLaw.toOuterMeasure {s | ¬ ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ)} ≤ δ_s)
    (hepk : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.ePkLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.uLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₀Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₀)
    (he₁ : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₁Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₁)
    (hr : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.rLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ)} ≤ δ_r)
    (he₂ : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₂Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₂)
    (he₃ : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.e₃Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₃)
    (hin : inErrLaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_in : ℤ)} ≤ δ_in)
    (hsm : n ≠ 0 →
      smErrLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm)
    (hev : decide (algebraMap (ZMod t) (Negacyclic (ZMod t) d) (BGV.signZMod x') ≠
      algebraMap (ZMod t) (Negacyclic (ZMod t) d) (BGV.signZMod x)) ∉ ev) :
    (thresholdRkgBgvSignDecodeErrorGame (q := q) b sLaw rkgLaws (inErrLaw.map (· + shift))
      smErrLaw x).toOuterMeasure ev ≤
      (((if 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 then δ_s + δ_pk + δ_r + δ_e₃ else 0) +
        (if 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then δ_u + δ_e₀ + δ_e₁ + δ_e₂ else 0) +
        δ_in + (if n = 0 then 0 else δ_sm) : ℝ≥0) : ℝ≥0∞) := by
  unfold thresholdRkgBgvSignDecodeErrorGame
  refine (toOuterMeasure_rkgCond_bind_le (5 ≤ t) t b sLaw rkgLaws _ ev
    δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ (δ_in + if n = 0 then 0 else δ_sm)
    (fun h => hs ⟨h.1, h.2.1, h.2.2.1⟩) (fun h => hepk ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun h => hu ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) (fun h => he₀ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)
    (fun h => he₁ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) (fun h => hr ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun h => he₂ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) (fun h => he₃ ⟨h.1, h.2.1, h.2.2.1⟩)
    fun s rlk hzero hrlk _ => ?_).trans_eq
    (congrArg ((↑· : ℝ≥0 → ℝ≥0∞)) (by simp [hd, add_assoc]))
  refine PMF.toOuterMeasure_bind_le _ _ _ fun a => by
    rw [PMF.bind_map]
    exact toOuterMeasure_bind_tail_le inErrLaw _ _ ev hin fun e_in he_in =>
      toOuterMeasure_smErr_pure_le smErrLaw δ_sm ev _ hsm fun e_sm he_sm => by
      have hphase : ∃ v,
          (BGV.bgvSign t b ℓ rlk
            (BGV.encrypt t (castPoly (∑ i, s i)) a (e_in + shift) (algebraMap (ZMod t) _ x))).phase
            (castPoly (∑ i, s i)) = castPoly v ∧
          castPoly (q := t) v = algebraMap (ZMod t) _ (BGV.signZMod x') ∧
          ∀ idx : Fin d, |v.coeffs idx| ≤
            BGV.bgvSignNoise d t b ℓ (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2)
              B_eff := by
        by_cases hn : n = 0
        · subst hn
          have hs0 : castPoly (q := q) (∑ i : Fin 0, s i) = 0 := by simp
          obtain ⟨v, hph, hm, hv⟩ := BGV.bgvSign_phase_zero_rlk ht b ℓ _ _
            (fun _ => by simpa only [hs0] using hshift 0 a e_in he_in)
          refine ⟨v, ?_, hm.trans (BGV.aeval_signPoly_algebraMap ht x'), ?_⟩
          · simpa only [hs0, hzero rfl] using hph
          · simpa only [rkgNoiseBound, zero_pow two_ne_zero, zero_mul, zero_add] using hv
        · by_cases ht5 : 5 ≤ t
          · obtain ⟨err, hksk, herr⟩ := hrlk ht5
            obtain ⟨v, hph, hm, hv⟩ := BGV.bgvSign_phase_and_noise_le ht b ℓ _ B_eff _ rlk err _ _
              (fun _ => hshift _ a e_in he_in) (fun _ => Nat.zero_lt_of_lt hdec)
              (fun _ => hq_decomp hn ht5) (fun _ => hksk) (fun _ => herr)
            exact ⟨v, hph, hm.trans (BGV.aeval_signPoly_algebraMap ht x'), hv⟩
          · obtain ⟨v, hph, hm, hv⟩ := BGV.bgvSign_phase_and_noise_le ht b ℓ _ B_eff _ rlk 0 _ _
              (fun _ => hshift _ a e_in he_in) (fun h => absurd h ht5) (fun h => absurd h ht5)
              (fun h => absurd h ht5) (fun h => absurd h ht5)
            exact ⟨v, hph, hm.trans (BGV.aeval_signPoly_algebraMap ht x'), hv⟩
      obtain ⟨v, hph, hm, hv⟩ := hphase
      have hok := bgv_decrypt_correct _ (fun i => castPoly (s i)) (map_sum _ _ _).symm _ v _ e_sm
        hph hm hv he_sm hdec
      simpa only [hok] using hev

/-- Tail-union bound for `thresholdRkgBgvSignDecodeErrorGame` over odd prime `ZMod t`: collapses
to `0` at `d = 0` (so `Odd t` is guarded on `d ≠ 0 →`), drops RKG tails when
`¬ (5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0)` (and `u/e₀/e₁/e₂` additionally at `B_s = 0`), and drops `δ_sm` at
`n = 0`. -/
theorem succProbability_thresholdRkgBgvSignDecodeErrorGame_le
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_in B_sm : ℕ} [Fact t.Prime] [NeZero q]
    (ht : d ≠ 0 → Odd t) (b : ℕ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (inErrLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (x : ZMod t)
    (hq_decomp : d ≠ 0 → n ≠ 0 → 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 2 * (BGV.bgvSignNoise d t b ℓ
      (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2)
      (t / 2 + t * B_in) + n * t * B_sm) < q)
    (δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ_in δ_sm : ℝ≥0)
    (hs : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      sLaw.toOuterMeasure {s | ¬ ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ)} ≤ δ_s)
    (hepk : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.ePkLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.uLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₀Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₀)
    (he₁ : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₁Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₁)
    (hr : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.rLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ)} ≤ δ_r)
    (he₂ : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₂Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₂)
    (he₃ : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.e₃Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₃)
    (hin : d ≠ 0 → inErrLaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_in : ℤ)} ≤ δ_in)
    (hsm : d ≠ 0 → n ≠ 0 →
      smErrLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (thresholdRkgBgvSignDecodeErrorGame (q := q) b sLaw rkgLaws inErrLaw smErrLaw
      x).succProbability ≤
      if d = 0 then 0
      else
        (if 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 then δ_s + δ_pk + δ_r + δ_e₃ else 0) +
        (if 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then δ_u + δ_e₀ + δ_e₁ + δ_e₂ else 0) +
        δ_in + (if n = 0 then 0 else δ_sm) := by
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  refine succProbability_cmp_le_of_d_zero
    (fun hd0 => by
      subst hd0
      exact PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
        PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
        PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
          rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by
            simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
            exact Negacyclic.ext (funext fun idx => idx.elim0))])
    fun hd0 => by
    simpa only [show (fun x : Negacyclic ℤ d => x) = id from rfl, PMF.map_id, add_zero, id_eq] using
      toOuterMeasure_thresholdRkgBgvSign_le (ht hd0) hd0 b sLaw rkgLaws inErrLaw smErrLaw x x 0
        (t / 2 + t * B_in)
        (fun s a e he => by simpa only [add_zero] using phase_encrypt_scalar_spec s a e he x)
        (hq_decomp hd0) (hdec hd0) {true}
        δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ_in δ_sm
        (hs hd0) (hepk hd0) (hu hd0) (he₀ hd0) (he₁ hd0) (hr hd0) (he₂ hd0) (he₃ hd0)
        (hin hd0) (hsm hd0) (by simp)

/-- Independent sub-Gaussian tail specialization of
`succProbability_thresholdRkgBgvSignDecodeErrorGame_le` via
`RLWE.toOuterMeasure_poly{,Family,Matrix}OfCoeffLaw_le`. Variance proxies `σ_* : ℝ≥0` are
unguarded (under Lean's total-division convention, `-x ^ 2 / 0 = 0`, giving
`2 * Real.exp 0 = 2`). -/
theorem succProbability_thresholdRkgBgvSignDecodeErrorGame_le_of_subgaussian
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_in B_sm : ℕ} [Fact t.Prime] [NeZero q]
    {Ω_s Ω_pk Ω_u Ω_e₀ Ω_e₁ Ω_r Ω_e₂ Ω_e₃ Ω_in Ω_sm : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_pk] [MeasurableSpace Ω_pk] [MeasurableSingletonClass Ω_pk]
    [Finite Ω_u] [MeasurableSpace Ω_u] [MeasurableSingletonClass Ω_u]
    [Finite Ω_e₀] [MeasurableSpace Ω_e₀] [MeasurableSingletonClass Ω_e₀]
    [Finite Ω_e₁] [MeasurableSpace Ω_e₁] [MeasurableSingletonClass Ω_e₁]
    [Finite Ω_r] [MeasurableSpace Ω_r] [MeasurableSingletonClass Ω_r]
    [Finite Ω_e₂] [MeasurableSpace Ω_e₂] [MeasurableSingletonClass Ω_e₂]
    [Finite Ω_e₃] [MeasurableSpace Ω_e₃] [MeasurableSingletonClass Ω_e₃]
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Finite Ω_sm] [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (ht : d ≠ 0 → Odd t) (b : ℕ)
    (μ_s : Fin n × Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (μ_pk : Fin n × Fin d → PMF Ω_pk) (val_pk : Ω_pk → ℤ) (σ_pk : ℝ≥0)
    (μ_u : (Fin n × Fin ℓ) × Fin d → PMF Ω_u) (val_u : Ω_u → ℤ) (σ_u : ℝ≥0)
    (μ_e₀ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₀) (val_e₀ : Ω_e₀ → ℤ) (σ_e₀ : ℝ≥0)
    (μ_e₁ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₁) (val_e₁ : Ω_e₁ → ℤ) (σ_e₁ : ℝ≥0)
    (μ_r : (Fin n × Fin ℓ) × Fin d → PMF Ω_r) (val_r : Ω_r → ℤ) (σ_r : ℝ≥0)
    (μ_e₂ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₂) (val_e₂ : Ω_e₂ → ℤ) (σ_e₂ : ℝ≥0)
    (μ_e₃ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₃) (val_e₃ : Ω_e₃ → ℤ) (σ_e₃ : ℝ≥0)
    (μ_in : Fin d → PMF Ω_in) (val_in : Ω_in → ℤ) (σ_in : ℝ≥0)
    (μ_sm : Fin n × Fin d → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_s : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s p).toMeasure)
    (hsub_pk : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_pk x : ℝ)) (σ_pk ^ 2) (μ_pk p).toMeasure)
    (hsub_u : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_u x : ℝ)) (σ_u ^ 2) (μ_u p).toMeasure)
    (hsub_e₀ : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₀ x : ℝ)) (σ_e₀ ^ 2) (μ_e₀ p).toMeasure)
    (hsub_e₁ : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₁ x : ℝ)) (σ_e₁ ^ 2) (μ_e₁ p).toMeasure)
    (hsub_r : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_r x : ℝ)) (σ_r ^ 2) (μ_r p).toMeasure)
    (hsub_e₂ : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₂ x : ℝ)) (σ_e₂ ^ 2) (μ_e₂ p).toMeasure)
    (hsub_e₃ : d ≠ 0 → 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₃ x : ℝ)) (σ_e₃ ^ 2) (μ_e₃ p).toMeasure)
    (hsub_in : d ≠ 0 →
      ∀ idx, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_in idx).toMeasure)
    (hsub_sm : d ≠ 0 → n ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm p).toMeasure)
    (x : ZMod t)
    (hq_decomp : d ≠ 0 → n ≠ 0 → 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 2 * (BGV.bgvSignNoise d t b ℓ
      (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2)
      (t / 2 + t * B_in) + n * t * B_sm) < q) :
    let rkgLaws : CollectiveRkgNoiseLaws d ℓ n := ⟨
    (Probability.PMF.pi μ_pk).map fun ω i => Negacyclic.ofCoeffs fun j => val_pk (ω (i, j)),
    (Probability.PMF.pi μ_u).map fun ω i j => Negacyclic.ofCoeffs fun p => val_u (ω ((i, j), p)),
    (Probability.PMF.pi μ_e₀).map fun ω i j => Negacyclic.ofCoeffs fun p => val_e₀ (ω ((i, j), p)),
    (Probability.PMF.pi μ_e₁).map fun ω i j => Negacyclic.ofCoeffs fun p => val_e₁ (ω ((i, j), p)),
    (Probability.PMF.pi μ_r).map fun ω i j => Negacyclic.ofCoeffs fun p => val_r (ω ((i, j), p)),
    (Probability.PMF.pi μ_e₂).map fun ω i j => Negacyclic.ofCoeffs fun p => val_e₂ (ω ((i, j), p)),
    (Probability.PMF.pi μ_e₃).map fun ω i j => Negacyclic.ofCoeffs fun p => val_e₃ (ω ((i, j), p))⟩
    (thresholdRkgBgvSignDecodeErrorGame (q := q) b
      ((Probability.PMF.pi μ_s).map fun ω i => Negacyclic.ofCoeffs fun j => val_s (ω (i, j)))
      rkgLaws
      ((Probability.PMF.pi μ_in).map fun ω => Negacyclic.ofCoeffs fun idx => val_in (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun j => val_sm (ω (i, j)))
      x).succProbability ≤
      if d = 0 then 0
      else
        (if 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 then
          Real.toNNReal (((n * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
          Real.toNNReal (((n * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_pk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pk : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_r + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_r : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₃ : ℝ) ^ 2))))
        else 0) +
        (if 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_u + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_u : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₀ : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₁ : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₂ : ℝ) ^ 2))))
        else 0) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        (if n = 0 then 0 else
          Real.toNNReal (((n * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  succProbability_thresholdRkgBgvSignDecodeErrorGame_le ht b _ _ _ _ x hq_decomp hdec
    _ _ _ _ _ _ _ _ _ _
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyFamilyOfCoeffLaw_le _ _ _ _ (hsub_s hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyFamilyOfCoeffLaw_le _ _ _ _ (hsub_pk hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_u hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_e₀ hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_e₁ hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_r hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_e₂ hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_e₃ hd hg))
    (fun hd => toOuterMeasure_polyOfCoeffLaw_le μ_in val_in σ_in B_in (hsub_in hd))
    (fun hd hn => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyFamilyOfCoeffLaw_le _ _ _ _ (hsub_sm hd hn))

/-- Exact `= 1` input-error-shift failure for `thresholdRkgBgvSignDecodeErrorGame`: shifting
`inErrLaw` by `((q / t : ℕ) : ℤ) • (c • 1)` (`|c| ≤ 1`) whenever
`BGV.signZMod (x - c * (q : ZMod t)) ≠ BGV.signZMod x` forces semantic sign decoding failure on
every supported draw, tracking wrap-around noise `+ q % t`. Derives `NeZero q` locally from
unconditional `hdec`. -/
theorem succProbability_thresholdRkgBgvSignDecodeErrorGame_shift_eq_one
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_in B_sm : ℕ} [Fact t.Prime]
    (ht : Odd t) (hd : d ≠ 0) (b : ℕ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (inErrLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (x : ZMod t) (c : ℤ) (hc : |c| ≤ 1)
    (hne : BGV.signZMod (x - (c : ZMod t) * (q : ZMod t)) ≠ BGV.signZMod x)
    (hq_decomp : n ≠ 0 → 5 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : 2 * (BGV.bgvSignNoise d t b ℓ (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2)
      (t / 2 + t * B_in + q % t) + n * t * B_sm) < q)
    (hs_supp : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ s ∈ sLaw.support, ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ))
    (hepk_supp : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ e ∈ rkgLaws.ePkLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ))
    (hu_supp : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ rkgLaws.uLaw.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ))
    (he₀_supp : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ rkgLaws.e₀Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ))
    (he₁_supp : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ rkgLaws.e₁Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ))
    (hr_supp : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ e ∈ rkgLaws.rLaw.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ))
    (he₂_supp : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ rkgLaws.e₂Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ))
    (he₃_supp : 5 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ e ∈ rkgLaws.e₃Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ))
    (hin_supp : ∀ e ∈ inErrLaw.support, ∀ idx, |e.coeffs idx| ≤ (B_in : ℤ))
    (hsm_supp : n ≠ 0 → ∀ e ∈ smErrLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
    let e_shift : Negacyclic ℤ d := ((q / t : ℕ) : ℤ) • (c • (1 : Negacyclic ℤ d))
    (thresholdRkgBgvSignDecodeErrorGame (q := q) b sLaw rkgLaws (inErrLaw.map (· + e_shift))
      smErrLaw x).succProbability = 1 := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hdec).ne'⟩
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  intro _ e_shift
  have hout_ne := (BGV.algebraMap_injective hd).ne hne
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [add_zero, ite_self, ENNReal.coe_zero] using
    toOuterMeasure_thresholdRkgBgvSign_le ht hd b sLaw rkgLaws inErrLaw smErrLaw x
      (x - (c : ZMod t) * (q : ZMod t)) e_shift (t / 2 + t * B_in + q % t)
      (fun s a e he => phase_encrypt_scalar_shift_spec s a e c hc he x)
      hq_decomp hdec {false} 0 0 0 0 0 0 0 0 0 0
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hs_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hepk_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hu_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₀_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₁_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hr_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₂_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₃_supp h))
      (toOuterMeasure_bad_le_zero_of_supp hin_supp)
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hsm_supp h))
      (by simp [hout_ne])

/-! ### 4. Collective-RKG Threshold Homomorphic Less-Than (`bgvLt`) -/

/-- Probabilistic decoding-error game for 1-round `collectivePK` + 2-round collective `RKG` +
`BGV.bgvLt` + 1-round additive `n`-of-`n` `bgvDecrypt` on scalar plaintexts `x_a, x_b : ZMod t`:
samples `rlk` from `collectiveRkgKeyLaw t b s rkgLaws` only when `3 ≤ t` (passing the zero key
otherwise) and checks whether decryption disagrees with `if x_a.val < x_b.val then 1 else 0`. -/
@[expose] noncomputable def thresholdRkgBgvLtDecodeErrorGame
    {d t q ℓ n : ℕ} [NeZero q] (b : ℕ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (errALaw errBLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (x_a x_b : ZMod t) : Game :=
  let m_a := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_a
  let m_b := algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_b
  let out : Negacyclic (ZMod t) d := if x_a.val < x_b.val then 1 else 0
  sLaw.bind fun s =>
  (if 3 ≤ t then collectiveRkgKeyLaw t b s rkgLaws
   else PMF.pure ⟨fun _ => ⟨0, 0⟩⟩).bind fun rlk =>
  (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_a =>
  errALaw.bind fun e_a =>
  (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_b =>
  errBLaw.bind fun e_b =>
  smErrLaw.bind fun e_sm =>
  let ct := BGV.bgvLt t b ℓ rlk (BGV.encrypt t (castPoly (∑ i, s i)) a_a e_a m_a)
    (BGV.encrypt t (castPoly (∑ i, s i)) a_b e_b m_b)
  PMF.pure (decide (bgvDecrypt t Finset.univ ct
    (fun i => bgvPartial t ct (castPoly (s i)) (e_sm i)) ≠ out))

private theorem toOuterMeasure_thresholdRkgBgvLt_le
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_a B_b B_sm : ℕ} [Fact t.Prime] [NeZero q]
    (hd : d ≠ 0) (b : ℕ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (errALaw errBLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (x_a x_b x_b' : ZMod t) (shiftB : Negacyclic ℤ d) (B_effB : ℕ)
    (ha_range : 3 ≤ t → x_a.val ≤ (t - 1) / 2) (hb'_range : x_b'.val ≤ (t - 1) / 2)
    (hshiftB : 3 ≤ t → ∀ (s a : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d),
      (∀ idx, |e.coeffs idx| ≤ (B_b : ℤ)) →
      ∃ v : Negacyclic ℤ d,
        (BGV.encrypt t s a (e + shiftB) (algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_b)).phase
          s = castPoly v ∧
        castPoly (q := t) v = algebraMap (ZMod t) (Negacyclic (ZMod t) d) x_b' ∧
        ∀ idx : Fin d, |v.coeffs idx| ≤ (B_effB : ℕ))
    (hq_decomp : n ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : 3 ≤ t ∨ n ≠ 0 →
      2 * (BGV.bgvLtNoise d t b ℓ (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2)
        (t / 2 + t * B_a) B_effB + n * t * B_sm) < q)
    (ev : Set Bool) (δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ_a δ_b δ_sm : ℝ≥0)
    (hs : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      sLaw.toOuterMeasure {s | ¬ ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ)} ≤ δ_s)
    (hepk : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.ePkLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.uLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₀Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₀)
    (he₁ : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₁Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₁)
    (hr : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.rLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ)} ≤ δ_r)
    (he₂ : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₂Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₂)
    (he₃ : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.e₃Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₃)
    (ha : 3 ≤ t → errALaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_a : ℤ)} ≤ δ_a)
    (hb : 3 ≤ t → errBLaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_b : ℤ)} ≤ δ_b)
    (hsm : n ≠ 0 →
      smErrLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm)
    (hev : decide ((if x_a.val < x_b'.val then (1 : Negacyclic (ZMod t) d) else 0) ≠
      if x_a.val < x_b.val then 1 else 0) ∉ ev) :
    (thresholdRkgBgvLtDecodeErrorGame (q := q) b sLaw rkgLaws errALaw (errBLaw.map (· + shiftB))
      smErrLaw x_a x_b).toOuterMeasure ev ≤
      (((if 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 then δ_s + δ_pk + δ_r + δ_e₃ else 0) +
        (if 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then δ_u + δ_e₀ + δ_e₁ + δ_e₂ else 0) +
        (if 3 ≤ t then δ_a + δ_b else 0) + (if n = 0 then 0 else δ_sm) : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  unfold thresholdRkgBgvLtDecodeErrorGame
  refine (toOuterMeasure_rkgCond_bind_le (3 ≤ t) t b sLaw rkgLaws _ ev
    δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃
    ((if 3 ≤ t then δ_a + δ_b else 0) + if n = 0 then 0 else δ_sm)
    (fun h => hs ⟨h.1, h.2.1, h.2.2.1⟩) (fun h => hepk ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun h => hu ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) (fun h => he₀ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)
    (fun h => he₁ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) (fun h => hr ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun h => he₂ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) (fun h => he₃ ⟨h.1, h.2.1, h.2.2.1⟩)
    fun s rlk hzero hrlk _ => ?_).trans_eq
    (congrArg ((↑· : ℝ≥0 → ℝ≥0∞)) (by simp [hd, add_assoc]))
  have h := toOuterMeasure_twoInput_cmp_le (q := q) (B_a := B_a) (B_b := B_b) (B_sm := B_sm)
    (¬ 3 ≤ t) errALaw errBLaw smErrLaw 0 shiftB δ_a δ_b δ_sm ev
    (fun a_a e_a a_b e_b e_sm =>
      let ct := BGV.bgvLt t b ℓ rlk
        (BGV.encrypt t (castPoly (∑ i, s i)) a_a e_a (algebraMap (ZMod t) _ x_a))
        (BGV.encrypt t (castPoly (∑ i, s i)) a_b e_b (algebraMap (ZMod t) _ x_b))
      decide (bgvDecrypt t Finset.univ ct (fun i => bgvPartial t ct (castPoly (s i)) (e_sm i)) ≠
        if x_a.val < x_b.val then 1 else 0))
    (fun h3 => ha (not_not.mp h3)) (fun h3 => hb (not_not.mp h3)) hsm
    fun a_a e_a a_b e_b e_sm he_a he_b he_sm => by
    let ct := BGV.bgvLt t b ℓ rlk
      (BGV.encrypt t (castPoly (∑ i, s i)) a_a (e_a + 0) (algebraMap (ZMod t) _ x_a))
      (BGV.encrypt t (castPoly (∑ i, s i)) a_b (e_b + shiftB) (algebraMap (ZMod t) _ x_b))
    have hok : bgvDecrypt t Finset.univ ct (fun i => bgvPartial t ct (castPoly (s i)) (e_sm i)) =
        if x_a.val < x_b'.val then 1 else 0 := by
      by_cases ht3 : 3 ≤ t
      · have hodd : Odd t := (Fact.out : t.Prime).odd_of_ne_two (by omega)
        have ha' := phase_encrypt_scalar_spec (q := q) (castPoly (∑ i, s i)) a_a e_a
          (he_a (not_not.mpr ht3)) x_a
        have hb' := hshiftB ht3 (castPoly (∑ i, s i)) a_b e_b (he_b (not_not.mpr ht3))
        by_cases hn : n = 0
        · subst hn
          have hs0 : castPoly (q := q) (∑ i : Fin 0, s i) = 0 := by simp
          obtain ⟨v, hph, hm, hv⟩ := BGV.bgvLt_phase_zero_rlk hodd b ℓ _ _ _ _
            (fun _ => by simpa only [hs0] using ha') (fun _ => by simpa only [hs0] using hb')
          rw [BGV.aeval_ltPoly_algebraMap (ha_range ht3) hb'_range] at hm
          exact bgv_decrypt_correct _ (fun i => castPoly (s i)) (map_sum _ _ _).symm ct v _ e_sm
            (by simpa only [ct, hs0, add_zero, hzero rfl] using hph) hm
            (by simpa only [rkgNoiseBound, zero_pow two_ne_zero, zero_mul, zero_add] using hv)
            he_sm (hdec (Or.inl ht3))
        · obtain ⟨err, hksk, herr⟩ := hrlk ht3
          obtain ⟨v, hph, hm, hv⟩ := BGV.bgvLt_phase_and_noise_le hodd b ℓ _ (t / 2 + t * B_a)
            B_effB _ rlk err _ _ _ _ (fun _ => by simpa only [add_zero] using ha')
            (fun _ => hb') (fun _ => Nat.zero_lt_of_lt (hdec (Or.inl ht3)))
            (fun _ => hq_decomp hn ht3) (fun _ => hksk) (fun _ => herr)
          rw [BGV.aeval_ltPoly_algebraMap (ha_range ht3) hb'_range] at hm
          exact bgv_decrypt_correct _ (fun i => castPoly (s i)) (map_sum _ _ _).symm ct v _ e_sm
            (by simpa only [ct, add_zero] using hph) hm hv he_sm (hdec (Or.inl ht3))
      · have ht2 : t = 2 := Nat.le_antisymm (by omega) (Fact.out : t.Prime).two_le
        subst ht2
        rw [show x_b'.val = 0 by omega, ite_eq_right (Nat.not_lt_zero _)]
        refine bgvDecrypt_bgvLt_two_eq_zero b s rlk _ _ e_sm he_sm fun hn => ?_
        have hz : ((2 : ZMod 2)⁻¹).valMinAbs = 0 := by
          rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, ZMod.inv_zero, ZMod.valMinAbs_zero]
        simpa only [BGV.bgvLtNoise, hz, Int.natAbs_zero, zero_mul, zero_add] using hdec (Or.inr hn)
    simpa only [ct, hok] using hev
  simp only [show (fun x : Negacyclic ℤ d => x + 0) = id from funext add_zero, PMF.map_id] at h
  exact h.trans_eq (congrArg ((↑· : ℝ≥0 → ℝ≥0∞)) (by by_cases ht3 : 3 ≤ t <;> simp [ht3]))

/-- Tail-union bound for `thresholdRkgBgvLtDecodeErrorGame` over prime `ZMod t`: for half-range
scalars `x_a.val` (guarded on `3 ≤ t →`) and `x_b.val ≤ (t - 1) / 2`, collapses to `0` at
`d = 0 ∨ (t = 2 ∧ n = 0)`, drops RKG tails outside `3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0` (and `u/e₀/e₁/e₂` at
`B_s = 0`), drops input tails at `t = 2`, and drops `δ_sm` at `n = 0`. -/
theorem succProbability_thresholdRkgBgvLtDecodeErrorGame_le
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_a B_b B_sm : ℕ} [Fact t.Prime] [NeZero q] (b : ℕ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (errALaw errBLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (x_a x_b : ZMod t)
    (ha_range : d ≠ 0 → 3 ≤ t → x_a.val ≤ (t - 1) / 2)
    (hb_range : d ≠ 0 → x_b.val ≤ (t - 1) / 2)
    (hq_decomp : d ≠ 0 → n ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 3 ≤ t ∨ n ≠ 0 →
      2 * (BGV.bgvLtNoise d t b ℓ (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2)
        (t / 2 + t * B_a) (t / 2 + t * B_b) + n * t * B_sm) < q)
    (δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ_a δ_b δ_sm : ℝ≥0)
    (hs : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      sLaw.toOuterMeasure {s | ¬ ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ)} ≤ δ_s)
    (hepk : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.ePkLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.uLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ)} ≤ δ_u)
    (he₀ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₀Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₀)
    (he₁ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₁Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ)} ≤ δ_e₁)
    (hr : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.rLaw.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ)} ≤ δ_r)
    (he₂ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      rkgLaws.e₂Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₂)
    (he₃ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      rkgLaws.e₃Law.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ)} ≤ δ_e₃)
    (ha : d ≠ 0 → 3 ≤ t →
      errALaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_a : ℤ)} ≤ δ_a)
    (hb : d ≠ 0 → 3 ≤ t →
      errBLaw.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (B_b : ℤ)} ≤ δ_b)
    (hsm : d ≠ 0 → n ≠ 0 →
      smErrLaw.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)} ≤ δ_sm) :
    (thresholdRkgBgvLtDecodeErrorGame (q := q) b sLaw rkgLaws errALaw errBLaw smErrLaw
      x_a x_b).succProbability ≤
      if d = 0 then 0
      else
        (if 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 then δ_s + δ_pk + δ_r + δ_e₃ else 0) +
        (if 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then δ_u + δ_e₀ + δ_e₁ + δ_e₂ else 0) +
        (if 3 ≤ t then δ_a + δ_b else 0) + (if n = 0 then 0 else δ_sm) := by
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  refine succProbability_cmp_le_of_d_zero
    (fun hd0 => by
      subst hd0
      exact toOuterMeasure_cmp_two_d_zero_le sLaw _ errALaw errBLaw smErrLaw
        (BGV.bgvLt t b ℓ) _ _ _)
    fun hd0 => by
    simpa only [show (fun x : Negacyclic ℤ d => x) = id from rfl, PMF.map_id, add_zero, id_eq] using
      toOuterMeasure_thresholdRkgBgvLt_le hd0 b sLaw rkgLaws errALaw errBLaw smErrLaw x_a x_b x_b 0
        (t / 2 + t * B_b) (ha_range hd0) (hb_range hd0)
        (fun _ s a e he => by simpa only [add_zero] using phase_encrypt_scalar_spec s a e he x_b)
        (hq_decomp hd0) (hdec hd0) {true}
        δ_s δ_pk δ_u δ_e₀ δ_e₁ δ_r δ_e₂ δ_e₃ δ_a δ_b δ_sm
        (hs hd0) (hepk hd0) (hu hd0) (he₀ hd0) (he₁ hd0) (hr hd0) (he₂ hd0) (he₃ hd0)
        (ha hd0) (hb hd0) (hsm hd0) (by simp)

/-- Independent sub-Gaussian tail specialization of
`succProbability_thresholdRkgBgvLtDecodeErrorGame_le` via
`RLWE.toOuterMeasure_poly{,Family,Matrix}OfCoeffLaw_le`. Variance proxies `σ_* : ℝ≥0` are
unguarded (under Lean's total-division convention, `-x ^ 2 / 0 = 0`, giving
`2 * Real.exp 0 = 2`). -/
theorem succProbability_thresholdRkgBgvLtDecodeErrorGame_le_of_subgaussian
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_a B_b B_sm : ℕ} [Fact t.Prime] [NeZero q]
    {Ω_s Ω_pk Ω_u Ω_e₀ Ω_e₁ Ω_r Ω_e₂ Ω_e₃ Ω_a Ω_b Ω_sm : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_pk] [MeasurableSpace Ω_pk] [MeasurableSingletonClass Ω_pk]
    [Finite Ω_u] [MeasurableSpace Ω_u] [MeasurableSingletonClass Ω_u]
    [Finite Ω_e₀] [MeasurableSpace Ω_e₀] [MeasurableSingletonClass Ω_e₀]
    [Finite Ω_e₁] [MeasurableSpace Ω_e₁] [MeasurableSingletonClass Ω_e₁]
    [Finite Ω_r] [MeasurableSpace Ω_r] [MeasurableSingletonClass Ω_r]
    [Finite Ω_e₂] [MeasurableSpace Ω_e₂] [MeasurableSingletonClass Ω_e₂]
    [Finite Ω_e₃] [MeasurableSpace Ω_e₃] [MeasurableSingletonClass Ω_e₃]
    [Finite Ω_a] [MeasurableSpace Ω_a] [MeasurableSingletonClass Ω_a]
    [Finite Ω_b] [MeasurableSpace Ω_b] [MeasurableSingletonClass Ω_b]
    [Finite Ω_sm] [MeasurableSpace Ω_sm] [MeasurableSingletonClass Ω_sm]
    (b : ℕ)
    (μ_s : Fin n × Fin d → PMF Ω_s) (val_s : Ω_s → ℤ) (σ_s : ℝ≥0)
    (μ_pk : Fin n × Fin d → PMF Ω_pk) (val_pk : Ω_pk → ℤ) (σ_pk : ℝ≥0)
    (μ_u : (Fin n × Fin ℓ) × Fin d → PMF Ω_u) (val_u : Ω_u → ℤ) (σ_u : ℝ≥0)
    (μ_e₀ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₀) (val_e₀ : Ω_e₀ → ℤ) (σ_e₀ : ℝ≥0)
    (μ_e₁ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₁) (val_e₁ : Ω_e₁ → ℤ) (σ_e₁ : ℝ≥0)
    (μ_r : (Fin n × Fin ℓ) × Fin d → PMF Ω_r) (val_r : Ω_r → ℤ) (σ_r : ℝ≥0)
    (μ_e₂ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₂) (val_e₂ : Ω_e₂ → ℤ) (σ_e₂ : ℝ≥0)
    (μ_e₃ : (Fin n × Fin ℓ) × Fin d → PMF Ω_e₃) (val_e₃ : Ω_e₃ → ℤ) (σ_e₃ : ℝ≥0)
    (μ_a : Fin d → PMF Ω_a) (val_a : Ω_a → ℤ) (σ_a : ℝ≥0)
    (μ_b : Fin d → PMF Ω_b) (val_b : Ω_b → ℤ) (σ_b : ℝ≥0)
    (μ_sm : Fin n × Fin d → PMF Ω_sm) (val_sm : Ω_sm → ℤ) (σ_sm : ℝ≥0)
    (hsub_s : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s p).toMeasure)
    (hsub_pk : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_pk x : ℝ)) (σ_pk ^ 2) (μ_pk p).toMeasure)
    (hsub_u : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_u x : ℝ)) (σ_u ^ 2) (μ_u p).toMeasure)
    (hsub_e₀ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₀ x : ℝ)) (σ_e₀ ^ 2) (μ_e₀ p).toMeasure)
    (hsub_e₁ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₁ x : ℝ)) (σ_e₁ ^ 2) (μ_e₁ p).toMeasure)
    (hsub_r : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_r x : ℝ)) (σ_r ^ 2) (μ_r p).toMeasure)
    (hsub_e₂ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₂ x : ℝ)) (σ_e₂ ^ 2) (μ_e₂ p).toMeasure)
    (hsub_e₃ : d ≠ 0 → 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_e₃ x : ℝ)) (σ_e₃ ^ 2) (μ_e₃ p).toMeasure)
    (hsub_a : d ≠ 0 → 3 ≤ t →
      ∀ idx, HasSubgaussianMGF (fun x => (val_a x : ℝ)) (σ_a ^ 2) (μ_a idx).toMeasure)
    (hsub_b : d ≠ 0 → 3 ≤ t →
      ∀ idx, HasSubgaussianMGF (fun x => (val_b x : ℝ)) (σ_b ^ 2) (μ_b idx).toMeasure)
    (hsub_sm : d ≠ 0 → n ≠ 0 →
      ∀ p, HasSubgaussianMGF (fun x => (val_sm x : ℝ)) (σ_sm ^ 2) (μ_sm p).toMeasure)
    (x_a x_b : ZMod t)
    (ha_range : d ≠ 0 → 3 ≤ t → x_a.val ≤ (t - 1) / 2)
    (hb_range : d ≠ 0 → x_b.val ≤ (t - 1) / 2)
    (hq_decomp : d ≠ 0 → n ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : d ≠ 0 → 3 ≤ t ∨ n ≠ 0 →
      2 * (BGV.bgvLtNoise d t b ℓ (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2)
        (t / 2 + t * B_a) (t / 2 + t * B_b) + n * t * B_sm) < q) :
    let rkgLaws : CollectiveRkgNoiseLaws d ℓ n := ⟨
    (Probability.PMF.pi μ_pk).map fun ω i => Negacyclic.ofCoeffs fun j => val_pk (ω (i, j)),
    (Probability.PMF.pi μ_u).map fun ω i j => Negacyclic.ofCoeffs fun p => val_u (ω ((i, j), p)),
    (Probability.PMF.pi μ_e₀).map fun ω i j => Negacyclic.ofCoeffs fun p => val_e₀ (ω ((i, j), p)),
    (Probability.PMF.pi μ_e₁).map fun ω i j => Negacyclic.ofCoeffs fun p => val_e₁ (ω ((i, j), p)),
    (Probability.PMF.pi μ_r).map fun ω i j => Negacyclic.ofCoeffs fun p => val_r (ω ((i, j), p)),
    (Probability.PMF.pi μ_e₂).map fun ω i j => Negacyclic.ofCoeffs fun p => val_e₂ (ω ((i, j), p)),
    (Probability.PMF.pi μ_e₃).map fun ω i j => Negacyclic.ofCoeffs fun p => val_e₃ (ω ((i, j), p))⟩
    (thresholdRkgBgvLtDecodeErrorGame (q := q) b
      ((Probability.PMF.pi μ_s).map fun ω i => Negacyclic.ofCoeffs fun j => val_s (ω (i, j)))
      rkgLaws
      ((Probability.PMF.pi μ_a).map fun ω => Negacyclic.ofCoeffs fun idx => val_a (ω idx))
      ((Probability.PMF.pi μ_b).map fun ω => Negacyclic.ofCoeffs fun idx => val_b (ω idx))
      ((Probability.PMF.pi μ_sm).map fun ω i => Negacyclic.ofCoeffs fun j => val_sm (ω (i, j)))
      x_a x_b).succProbability ≤
      if d = 0 then 0
      else
        (if 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 then
          Real.toNNReal (((n * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
          Real.toNNReal (((n * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_pk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pk : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_r + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_r : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₃ : ℝ) ^ 2))))
        else 0) +
        (if 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 then
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_u + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_u : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₀ : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e1 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₁ : ℝ) ^ 2)))) +
          Real.toNNReal (((n * ℓ * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_e2 + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e₂ : ℝ) ^ 2))))
        else 0) +
        (if 3 ≤ t then
          Real.toNNReal ((d : ℝ) *
            (2 * Real.exp (-((B_a + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_a : ℝ) ^ 2)))) +
          Real.toNNReal ((d : ℝ) *
            (2 * Real.exp (-((B_b + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_b : ℝ) ^ 2))))
        else 0) +
        (if n = 0 then 0 else
          Real.toNNReal (((n * d : ℕ) : ℝ) *
            (2 * Real.exp (-((B_sm + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_sm : ℝ) ^ 2))))) :=
  succProbability_thresholdRkgBgvLtDecodeErrorGame_le b _ _ _ _ _ x_a x_b ha_range hb_range
    hq_decomp hdec _ _ _ _ _ _ _ _ _ _ _
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyFamilyOfCoeffLaw_le _ _ _ _ (hsub_s hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyFamilyOfCoeffLaw_le _ _ _ _ (hsub_pk hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_u hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_e₀ hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_e₁ hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_r hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_e₂ hd hg))
    (fun hd hg => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyMatrixOfCoeffLaw_le _ _ _ _ (hsub_e₃ hd hg))
    (fun hd ht3 => toOuterMeasure_polyOfCoeffLaw_le μ_a val_a σ_a B_a (hsub_a hd ht3))
    (fun hd ht3 => toOuterMeasure_polyOfCoeffLaw_le μ_b val_b σ_b B_b (hsub_b hd ht3))
    (fun hd hn => by simpa only [Fintype.card_fin] using
      toOuterMeasure_polyFamilyOfCoeffLaw_le _ _ _ _ (hsub_sm hd hn))

/-- Exact `= 1` input-error-shift failure for `thresholdRkgBgvLtDecodeErrorGame`: shifting
`errBLaw` by `((q / t : ℕ) : ℤ) • (c • 1)` (`|c| ≤ 1` when `3 ≤ t`) whenever `x_a` (for `3 ≤ t`)
and `x_b' = x_b - c * (q : ZMod t)` lie in `[0, (t - 1) / 2]` and
`decide (x_a.val < x_b'.val) ≠ decide (x_a.val < x_b.val)` forces semantic `<` decoding failure on
every supported draw, tracking wrap-around noise `+ q % t` for `3 ≤ t` and smudging noise
`2 * (n * 2 * B_sm) < q` for `t = 2, n ≠ 0`. Derives `NeZero q` locally from `hne`. -/
theorem succProbability_thresholdRkgBgvLtDecodeErrorGame_shift_eq_one
    {d t q ℓ n B_s B_pk B_u B_e1 B_r B_e2 B_a B_b B_sm : ℕ} [Fact t.Prime]
    (hd : d ≠ 0) (b : ℕ)
    (sLaw : PMF (Fin n → Negacyclic ℤ d)) (rkgLaws : CollectiveRkgNoiseLaws d ℓ n)
    (errALaw errBLaw : PMF (Negacyclic ℤ d)) (smErrLaw : PMF (Fin n → Negacyclic ℤ d))
    (x_a x_b : ZMod t) (c : ℤ) (hc : 3 ≤ t → |c| ≤ 1)
    (ha_range : 3 ≤ t → x_a.val ≤ (t - 1) / 2)
    (hb'_range : (x_b - (c : ZMod t) * (q : ZMod t)).val ≤ (t - 1) / 2)
    (hne : decide (x_a.val < (x_b - (c : ZMod t) * (q : ZMod t)).val) ≠
      decide (x_a.val < x_b.val))
    (hq_decomp : n ≠ 0 → 3 ≤ t → q ≤ 2 ^ (ℓ * b))
    (hdec : 3 ≤ t ∨ n ≠ 0 →
      2 * (BGV.bgvLtNoise d t b ℓ (rkgNoiseBound n d B_s (n * B_pk) B_u B_e1 B_r B_e2)
        (t / 2 + t * B_a) (t / 2 + t * B_b + q % t) + n * t * B_sm) < q)
    (hs_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ s ∈ sLaw.support, ∀ i idx, |(s i).coeffs idx| ≤ (B_s : ℤ))
    (hepk_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ e ∈ rkgLaws.ePkLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_pk : ℤ))
    (hu_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ rkgLaws.uLaw.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_u : ℤ))
    (he₀_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ rkgLaws.e₀Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ))
    (he₁_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ rkgLaws.e₁Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e1 : ℤ))
    (hr_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ e ∈ rkgLaws.rLaw.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_r : ℤ))
    (he₂_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 ∧ B_s ≠ 0 →
      ∀ e ∈ rkgLaws.e₂Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ))
    (he₃_supp : 3 ≤ t ∧ n ≠ 0 ∧ ℓ ≠ 0 →
      ∀ e ∈ rkgLaws.e₃Law.support, ∀ i j idx, |(e i j).coeffs idx| ≤ (B_e2 : ℤ))
    (ha_supp : 3 ≤ t → ∀ e ∈ errALaw.support, ∀ idx, |e.coeffs idx| ≤ (B_a : ℤ))
    (hb_supp : 3 ≤ t → ∀ e ∈ errBLaw.support, ∀ idx, |e.coeffs idx| ≤ (B_b : ℤ))
    (hsm_supp : n ≠ 0 → ∀ e ∈ smErrLaw.support, ∀ i idx, |(e i).coeffs idx| ≤ (B_sm : ℤ)) :
    let _ : NeZero q := ⟨fun hq => by simp [hq] at hne⟩
    let e_shift : Negacyclic ℤ d := ((q / t : ℕ) : ℤ) • (c • (1 : Negacyclic ℤ d))
    (thresholdRkgBgvLtDecodeErrorGame (q := q) b sLaw rkgLaws errALaw (errBLaw.map (· + e_shift))
      smErrLaw x_a x_b).succProbability = 1 := by
  let _ : NeZero q := ⟨fun hq => by simp [hq] at hne⟩
  have : NeZero t := ⟨(Fact.out : t.Prime).ne_zero⟩
  intro _ e_shift
  have hout_ne := BGV.ite_one_zero_ne_of_decide_ne (R := ZMod t) hd hne
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simpa only [add_zero, ite_self, ENNReal.coe_zero] using
    toOuterMeasure_thresholdRkgBgvLt_le hd b sLaw rkgLaws errALaw errBLaw smErrLaw x_a x_b
      (x_b - (c : ZMod t) * (q : ZMod t)) e_shift (t / 2 + t * B_b + q % t) ha_range hb'_range
      (fun ht3 s a e he => phase_encrypt_scalar_shift_spec s a e c (hc ht3) he x_b)
      hq_decomp hdec {false} 0 0 0 0 0 0 0 0 0 0 0
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hs_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hepk_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hu_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₀_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₁_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hr_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₂_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (he₃_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (ha_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hb_supp h))
      (fun h => toOuterMeasure_bad_le_zero_of_supp (hsm_supp h))
      (by simp [hout_ne])

/-! ### 5. Closed Non-Vacuity, Shift-Failure, and Boundary Witnesses -/

private def cmpCoin (x : Bool) : ℤ := if x then 1 else -1

private def cmpSVal (p : Fin 2 × Bool) : ℤ := (if p.1 = 0 then 1 else 2) * cmpCoin p.2

private theorem abs_cmpCoin_le_one (x : Bool) : |cmpCoin x| ≤ (1 : ℤ) := by
  cases x <;> decide

private theorem cmpCoin_subgaussian :
    HasSubgaussianMGF (fun x : Bool => (cmpCoin x : ℝ)) ((1 : ℝ≥0) ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure :=
  Probability.PMF.hasSubgaussianMGF_fairBoolCoin

private theorem cmpSVal_subgaussian (i : Fin 2) :
    HasSubgaussianMGF (fun x : Fin 2 × Bool => (cmpSVal x : ℝ)) ((2 : ℝ≥0) ^ 2)
      ((PMF.uniformOfFintype Bool).map (i, ·)).toMeasure := by
  have h1 := cmpCoin_subgaussian
  have h1' : HasSubgaussianMGF (fun x : Bool => (cmpCoin x : ℝ))
      ((2 : ℝ≥0) ^ 2) (PMF.uniformOfFintype Bool).toMeasure :=
    ⟨h1.integrable_exp_mul, fun t => (h1.mgf_le t).trans (Real.exp_le_exp.mpr (by
      change (1 : ℝ) ^ 2 * t ^ 2 / 2 ≤ (2 : ℝ) ^ 2 * t ^ 2 / 2
      nlinarith [sq_nonneg t]))⟩
  have h2 : HasSubgaussianMGF (fun x : Bool => (2 : ℝ) * (cmpCoin x : ℝ))
      ((2 : ℝ≥0) ^ 2) (PMF.uniformOfFintype Bool).toMeasure := by
    have hm := h1.const_mul (2 : ℝ)
    refine ⟨hm.integrable_exp_mul, fun t => (hm.mgf_le t).trans_eq ?_⟩
    refine congrArg Real.exp (congrArg (fun x : ℝ => x * t ^ 2 / 2) ?_)
    change (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 = (2 : ℝ) ^ 2
    ring
  rw [← PMF.toMeasure_map _ _ (Measurable.of_discrete)]
  have hcomp : HasSubgaussianMGF ((fun x : Fin 2 × Bool => (cmpSVal x : ℝ)) ∘ (i, ·))
      ((2 : ℝ≥0) ^ 2) (PMF.uniformOfFintype Bool).toMeasure := by
    fin_cases i
    · refine h1'.congr (Filter.Eventually.of_forall fun b => ?_)
      simp [Function.comp_apply, cmpSVal]
    · refine h2.congr (Filter.Eventually.of_forall fun b => ?_)
      simp [Function.comp_apply, cmpSVal]
  have hm : AEMeasurable (fun b : Bool => (i, b)) (PMF.uniformOfFintype Bool).toMeasure :=
    (Measurable.of_discrete).aemeasurable
  refine ⟨fun t => ?_, fun t => ?_⟩
  · exact (MeasureTheory.integrable_map_measure (Measurable.of_discrete).aestronglyMeasurable
      hm).mpr (hcomp.integrable_exp_mul t)
  · have heq := MeasureTheory.integral_map hm
      (f := fun x : Fin 2 × Bool => Real.exp (t * (cmpSVal x : ℝ)))
      (Measurable.of_discrete).aestronglyMeasurable
    simpa only [mgf, heq, Function.comp_apply] using hcomp.mgf_le t

private noncomputable def cmpCoinPoly : PMF (Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
    fun ω => Negacyclic.ofCoeffs fun idx => cmpCoin (ω idx)

private noncomputable def cmpCoinVec : PMF (Fin 2 → Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map
    fun ω i => Negacyclic.ofCoeffs fun idx => cmpCoin (ω (i, idx))

private noncomputable def cmpShareVec : PMF (Fin 2 → Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun p : Fin 2 × Fin 2 =>
    (PMF.uniformOfFintype Bool).map (p.1, ·)).map
    fun ω i => Negacyclic.ofCoeffs fun idx => cmpSVal (ω (i, idx))

private noncomputable def cmpCoinMat : PMF (Fin 2 → Fin 15 → Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : (Fin 2 × Fin 15) × Fin 2 => PMF.uniformOfFintype Bool).map
    fun ω i j => Negacyclic.ofCoeffs fun idx => cmpCoin (ω ((i, j), idx))

private noncomputable def cmpCoinRkgLaws : CollectiveRkgNoiseLaws 2 15 2 :=
  ⟨cmpCoinVec, cmpCoinMat, cmpCoinMat, cmpCoinMat, cmpCoinMat, cmpCoinMat, cmpCoinMat⟩

private theorem cmpShareVec_distinct_nonzero {s : Fin 2 → Negacyclic ℤ 2}
    (hs : s ∈ cmpShareVec.support) : s 0 ≠ s 1 ∧ s 0 ≠ 0 ∧ s 1 ≠ 0 := by
  rw [cmpShareVec, PMF.mem_support_map_iff] at hs
  obtain ⟨ω, hω, rfl⟩ := hs
  have hmem : ∀ i idx, (ω (i, idx)).1 = i := fun i idx => by
    have hp := (Probability.PMF.mem_support_pi_iff _ _).mp hω (i, idx)
    rw [PMF.mem_support_map_iff] at hp
    obtain ⟨b, -, hb⟩ := hp
    exact congrArg Prod.fst hb |>.symm
  have h0 : |(Negacyclic.ofCoeffs fun idx => cmpSVal (ω (0, idx))).coeffs 0| = 1 := by
    rw [Negacyclic.coeffs_ofCoeffs]
    simp only [cmpSVal, hmem 0 0, ↓reduceIte, one_mul]
    cases (ω (0, 0)).2 <;> decide
  have h1 : |(Negacyclic.ofCoeffs fun idx => cmpSVal (ω (1, idx))).coeffs 0| = 2 := by
    rw [Negacyclic.coeffs_ofCoeffs]
    simp only [cmpSVal, hmem 1 0, Fin.one_eq_zero_iff]
    cases (ω (1, 0)).2 <;> decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have he := congrArg (fun p : Negacyclic ℤ 2 => |p.coeffs 0|) h
    dsimp only at he
    rw [h0, h1] at he
    omega
  · have he := congrArg (fun p : Negacyclic ℤ 2 => |p.coeffs 0|) h
    dsimp only at he
    rw [h0, show |(0 : Negacyclic ℤ 2).coeffs 0| = 0 by decide] at he
    omega
  · have he := congrArg (fun p : Negacyclic ℤ 2 => |p.coeffs 0|) h
    dsimp only at he
    rw [h1, show |(0 : Negacyclic ℤ 2).coeffs 0| = 0 by decide] at he
    omega

private theorem cmpSVal_abs_le_seven (p : Fin 2 × Bool) : |cmpSVal p| ≤ (7 : ℤ) := by
  rcases p with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

private theorem cmpShareVec_supp {s : Fin 2 → Negacyclic ℤ 2} (hs : s ∈ cmpShareVec.support)
    (i idx : Fin 2) : |(s i).coeffs idx| ≤ (7 : ℤ) := by
  rw [cmpShareVec, PMF.mem_support_map_iff] at hs
  obtain ⟨ω, -, rfl⟩ := hs
  exact cmpSVal_abs_le_seven (ω (i, idx))

private theorem cmpCoinPoly_supp {e : Negacyclic ℤ 2} (he : e ∈ cmpCoinPoly.support)
    (idx : Fin 2) : |e.coeffs idx| ≤ (5 : ℤ) := by
  rw [cmpCoinPoly, PMF.mem_support_map_iff] at he
  obtain ⟨ω, -, rfl⟩ := he
  exact (abs_cmpCoin_le_one (ω idx)).trans (by decide)

private theorem cmpCoinVec_supp {e : Fin 2 → Negacyclic ℤ 2} (he : e ∈ cmpCoinVec.support)
    (i idx : Fin 2) : |(e i).coeffs idx| ≤ (5 : ℤ) := by
  rw [cmpCoinVec, PMF.mem_support_map_iff] at he
  obtain ⟨ω, -, rfl⟩ := he
  exact (abs_cmpCoin_le_one (ω (i, idx))).trans (by decide)

private theorem cmpCoinMat_supp {e : Fin 2 → Fin 15 → Negacyclic ℤ 2}
    (he : e ∈ cmpCoinMat.support) (i : Fin 2) (j : Fin 15) (idx : Fin 2) :
    |(e i j).coeffs idx| ≤ (5 : ℤ) := by
  rw [cmpCoinMat, PMF.mem_support_map_iff] at he
  obtain ⟨ω, -, rfl⟩ := he
  exact (abs_cmpCoin_le_one (ω ((i, j), idx))).trans (by decide)

private theorem cmp_rkg_bd : rkgNoiseBound 2 2 7 (2 * 5) 5 5 5 5 = 14210 := by
  norm_num [rkgNoiseBound, PublicKey.pkNoiseBound]

private theorem cmp_pow2_le {B : ℕ} (hB : B ≤ 56) :
    BGV.bgvPowNoise 2 5 4 15 14210 B 2 ≤ 32000000 := by
  rw [BGV.bgvPowNoise]
  norm_num [BGV.bgvPowNoise]
  nlinarith

private theorem cmp_pow4_le {B : ℕ} (hB : B ≤ 56) :
    BGV.bgvPowNoise 2 5 4 15 14210 B 4 ≤ 2100000000000000 := by
  have h2 := cmp_pow2_le hB
  have hstep : BGV.bgvPowNoise 2 5 4 15 14210 B 4 =
      2 * BGV.bgvPowNoise 2 5 4 15 14210 B 2 * BGV.bgvPowNoise 2 5 4 15 14210 B 2 +
        31972500 := by
    rw [BGV.bgvPowNoise]
    simp only [↓reduceIte, show (4 / 2 : ℕ) = 2 from rfl]
    norm_num
  rw [hstep]
  nlinarith

private theorem cmp_signPolyCoeff_5_0 : signPolyCoeff 5 0 = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  decide

private theorem cmp_signPolyCoeff_5_1 : signPolyCoeff 5 1 = 4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  decide

private theorem cmp_signPolyCoeff_3_0 : signPolyCoeff 3 0 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  decide

private theorem cmp_valMinAbs_5_2 : (2 : ZMod 5).valMinAbs = 2 := by decide
private theorem cmp_valMinAbs_5_4 : (4 : ZMod 5).valMinAbs = -1 := by decide
private theorem cmp_valMinAbs_3_1 : (1 : ZMod 3).valMinAbs = 1 := by decide
private theorem cmp_zmod5_2_ne : (2 : ZMod 5) ≠ 0 := by decide
private theorem cmp_zmod5_4_ne : (4 : ZMod 5) ≠ 0 := by decide
private theorem cmp_zmod3_1_ne : (1 : ZMod 3) ≠ 0 := by decide
private theorem cmp_eq_shift_ne :
    decide ((0 : ZMod 5) - ((1 : ℤ) : ZMod 5) * ((2 ^ 60 : ℕ) : ZMod 5) = 0) ≠
      decide ((0 : ZMod 5) = 0) := by decide
private theorem cmp_sgn_shift_ne :
    BGV.signZMod ((1 : ZMod 5) - ((1 : ℤ) : ZMod 5) * ((2 ^ 60 : ℕ) : ZMod 5)) ≠
      BGV.signZMod (1 : ZMod 5) := by decide
private theorem cmp_lt5_shift_ne :
    decide ((0 : ZMod 5).val < ((1 : ZMod 5) - ((1 : ℤ) : ZMod 5) * ((2 ^ 60 : ℕ) : ZMod 5)).val) ≠
      decide ((0 : ZMod 5).val < (1 : ZMod 5).val) := by decide
private theorem cmp_lt5_hb'_le :
    ((1 : ZMod 5) - ((1 : ℤ) : ZMod 5) * ((2 ^ 60 : ℕ) : ZMod 5)).val ≤ (5 - 1) / 2 := by decide
private theorem cmp_val5_0_le : (0 : ZMod 5).val ≤ (5 - 1) / 2 := by decide
private theorem cmp_val5_1_le : (1 : ZMod 5).val ≤ (5 - 1) / 2 := by decide
private theorem cmp_val2_0_le : (0 : ZMod 2).val ≤ (2 - 1) / 2 := by decide
private theorem cmp_lt2_shift_ne :
    decide ((0 : ZMod 2).val < ((1 : ZMod 2) - ((1 : ℤ) : ZMod 2) * ((101 : ℕ) : ZMod 2)).val) ≠
      decide ((0 : ZMod 2).val < (1 : ZMod 2).val) := by decide
private theorem cmp_lt2_hb'_le :
    ((1 : ZMod 2) - ((1 : ℤ) : ZMod 2) * ((101 : ℕ) : ZMod 2)).val ≤ (2 - 1) / 2 := by decide

private theorem cmp_sign_le {B : ℕ} (hB : B ≤ 56) :
    BGV.bgvSignNoise 2 5 4 15 14210 B ≤ 4000000000 := by
  have h2 := cmp_pow2_le hB
  have h3 : BGV.bgvPowNoise 2 5 4 15 14210 B 3 ≤ 3700000000 := by
    have heq : BGV.bgvPowNoise 2 5 4 15 14210 B 3 =
        2 * BGV.bgvPowNoise 2 5 4 15 14210 B 2 * B + 31972500 := by
      rw [BGV.bgvPowNoise]
      simp only [show (3 / 2 : ℕ) = 1 from rfl, BGV.bgvPowNoise.eq_2]
      norm_num
      left
      rw [BGV.bgvPowNoise]
      simp only [show (2 / 2 : ℕ) = 1 from rfl, BGV.bgvPowNoise.eq_2]
      norm_num
    rw [heq]
    nlinarith
  simp only [BGV.bgvSignNoise, BGV.bgvOddSumNoise, Nat.reduceSub, Nat.reduceDiv, Nat.reduceAdd,
    Nat.reduceMul, cmp_signPolyCoeff_5_0, cmp_signPolyCoeff_5_1, cmp_zmod5_2_ne, cmp_zmod5_4_ne,
    ↓reduceIte, cmp_valMinAbs_5_2, cmp_valMinAbs_5_4, BGV.bgvPowNoise.eq_2]
  norm_num
  omega

private theorem cmp_lt_hdec {B_a B_b : ℕ} (ha : B_a ≤ 28) (hb : B_b ≤ 28) :
    2 * (BGV.bgvLtNoise 2 5 4 15 14210 B_a B_b + 2 * 5 * 5) < 2 ^ 60 := by
  have hinv : ((2 : ZMod 5)⁻¹).valMinAbs = -2 := by
    rw [ZMod.inv_eq_of_mul_eq_one 5 2 3 (by decide)]
    decide
  have hs := cmp_sign_le (B := B_b + B_a) (by omega)
  have hp := cmp_pow4_le (B := B_b + B_a) (by omega)
  rw [BGV.bgvLtNoise]
  dsimp only
  rw [hinv, show (5 - 1 : ℕ) = 4 from rfl]
  change 2 * (2 * (BGV.bgvSignNoise 2 5 4 15 14210 (B_b + B_a) +
    BGV.bgvPowNoise 2 5 4 15 14210 (B_b + B_a) 4) + 50) < 2 ^ 60
  norm_num
  omega

private theorem cmp_tail_sum_lt_one :
    let t (k : ℕ) (B : ℕ) (σ : ℝ≥0) : ℝ≥0 :=
      Real.toNNReal ((k : ℝ) * (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (t 4 7 2 + t 4 5 1 + t 60 5 1 + t 60 5 1) +
    (t 60 5 1 + t 60 5 1 + t 60 5 1 + t 60 5 1) + (t 2 5 1 + t 2 5 1) + t 4 5 1 < 1 := by
  have h8 := Real.exp_le_half_pow 8 (x := -8) (by norm_num)
  have h18 := Real.exp_le_half_pow 18 (x := -18) (by norm_num)
  dsimp only
  rw [← NNReal.coe_lt_coe]
  push_cast
  norm_num at h8 h18 ⊢
  have he8 : 0 ≤ Real.exp (-8) := (Real.exp_pos _).le
  have he18 : 0 ≤ Real.exp (-18) := (Real.exp_pos _).le
  simp only [max_eq_left (by linarith : 0 ≤ 4 * (2 * Real.exp (-8))),
    max_eq_left (by linarith : 0 ≤ 2 * (2 * Real.exp (-18))),
    max_eq_left (by linarith : 0 ≤ 4 * (2 * Real.exp (-18))),
    max_eq_left (by linarith : 0 ≤ 60 * (2 * Real.exp (-18)))]
  linarith

-- W1a: Active collective-RKG `bgvEq` (`n = 2, d = 2, t = 5, q = 2 ^ 60, b = 4, ℓ = 15, σ_s = 2,
-- σ_* = 1, B_s = 7, B = 5`): distinct nonzero shares on every draw, live `rkgNoiseBound = 14210`,
-- sub-Gaussian `< 1`, and exact `= 1` true-target input-noise shift.
private example :
    let e_shift : Negacyclic ℤ 2 := ((2 ^ 60 / 5 : ℕ) : ℤ) • ((1 : ℤ) • (1 : Negacyclic ℤ 2))
    (∀ s ∈ cmpShareVec.support, s 0 ≠ s 1 ∧ s 0 ≠ 0 ∧ s 1 ≠ 0) ∧
    rkgNoiseBound 2 2 7 (2 * 5) 5 5 5 5 = 14210 ∧
    (thresholdRkgBgvEqDecodeErrorGame (t := 5) (q := 2 ^ 60) 4 cmpShareVec cmpCoinRkgLaws
      cmpCoinPoly cmpCoinPoly cmpCoinVec 0 0).succProbability < 1 ∧
    (thresholdRkgBgvEqDecodeErrorGame (t := 5) (q := 2 ^ 60) 4 cmpShareVec cmpCoinRkgLaws
      (cmpCoinPoly.map (· + e_shift)) cmpCoinPoly cmpCoinVec 0 0).succProbability = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdec {B : ℕ} (hB : B ≤ 28) :
      2 * (BGV.bgvEqNoise 2 5 4 15 (rkgNoiseBound 2 2 7 (2 * 5) 5 5 5 5) B 27 + 2 * 5 * 5) <
        2 ^ 60 := by
    rw [cmp_rkg_bd, BGV.bgvEqNoise, show (5 - 1 : ℕ) = 4 from rfl]
    have hp := cmp_pow4_le (B := B + 27) (by omega)
    omega
  have hlt := succProbability_thresholdRkgBgvEqDecodeErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 2 ^ 60) (ℓ := 15) (n := 2)
    (B_s := 7) (B_pk := 5) (B_u := 5) (B_e1 := 5) (B_r := 5) (B_e2 := 5) (B_a := 5) (B_b := 5)
    (B_sm := 5) 4 _ cmpSVal 2 _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1
    _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1
    (fun _ _ p => cmpSVal_subgaussian p.1) (fun _ _ _ => cmpCoin_subgaussian)
    (fun _ _ _ => cmpCoin_subgaussian) (fun _ _ _ => cmpCoin_subgaussian)
    (fun _ _ _ => cmpCoin_subgaussian) (fun _ _ _ => cmpCoin_subgaussian)
    (fun _ _ _ => cmpCoin_subgaussian) (fun _ _ _ => cmpCoin_subgaussian)
    (fun _ _ => cmpCoin_subgaussian) (fun _ _ => cmpCoin_subgaussian)
    (fun _ _ _ => cmpCoin_subgaussian) 0 0 (fun _ _ _ => by decide) (fun _ => hdec (by omega))
  exact ⟨fun _ => cmpShareVec_distinct_nonzero, cmp_rkg_bd,
    hlt.trans_lt (by
      have h := cmp_tail_sum_lt_one
      dsimp only at h
      norm_num at h ⊢
      exact h),
    succProbability_thresholdRkgBgvEqDecodeErrorGame_shift_eq_one
      (B_s := 7) (B_pk := 5) (B_u := 5) (B_e1 := 5) (B_r := 5) (B_e2 := 5) (B_a := 5) (B_b := 5)
      (B_sm := 5) (by decide) 4 cmpShareVec cmpCoinRkgLaws cmpCoinPoly cmpCoinPoly cmpCoinVec
      0 0 1 (by decide) cmp_eq_shift_ne (fun _ _ => by decide) (hdec (by omega))
      (fun _ _ => cmpShareVec_supp) (fun _ _ => cmpCoinVec_supp) (fun _ _ => cmpCoinMat_supp)
      (fun _ _ => cmpCoinMat_supp) (fun _ _ => cmpCoinMat_supp) (fun _ _ => cmpCoinMat_supp)
      (fun _ _ => cmpCoinMat_supp) (fun _ _ => cmpCoinMat_supp) (fun _ => cmpCoinPoly_supp)
      (fun _ => cmpCoinPoly_supp) (fun _ _ => cmpCoinVec_supp)⟩

-- W1b: Active collective-RKG `bgvSign` (`n = 2, d = 2, t = 5, q = 2 ^ 60, b = 4, ℓ = 15, σ_s = 2,
-- σ_* = 1, B_s = 7, B = 5, x = 1`): sub-Gaussian `< 1` and exact `= 1` true-target input shift.
private example :
    let e_shift : Negacyclic ℤ 2 := ((2 ^ 60 / 5 : ℕ) : ℤ) • ((1 : ℤ) • (1 : Negacyclic ℤ 2))
    (thresholdRkgBgvSignDecodeErrorGame (t := 5) (q := 2 ^ 60) 4 cmpShareVec cmpCoinRkgLaws
      cmpCoinPoly cmpCoinVec 1).succProbability < 1 ∧
    (thresholdRkgBgvSignDecodeErrorGame (t := 5) (q := 2 ^ 60) 4 cmpShareVec cmpCoinRkgLaws
      (cmpCoinPoly.map (· + e_shift)) cmpCoinVec 1).succProbability = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hodd : Odd 5 := ⟨2, by decide⟩
  have hdec {B : ℕ} (hB : B ≤ 28) :
      2 * (BGV.bgvSignNoise 2 5 4 15 (rkgNoiseBound 2 2 7 (2 * 5) 5 5 5 5) B + 2 * 5 * 5) <
        2 ^ 60 := by
    rw [cmp_rkg_bd]
    have hs := cmp_sign_le (B := B) (by omega)
    omega
  have hlt := succProbability_thresholdRkgBgvSignDecodeErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 2 ^ 60) (ℓ := 15) (n := 2)
    (B_s := 7) (B_pk := 5) (B_u := 5) (B_e1 := 5) (B_r := 5) (B_e2 := 5) (B_in := 5) (B_sm := 5)
    (fun _ => hodd) 4 _ cmpSVal 2 _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1
    _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1
    (fun _ _ p => cmpSVal_subgaussian p.1) (fun _ _ _ => cmpCoin_subgaussian)
    (fun _ _ _ => cmpCoin_subgaussian) (fun _ _ _ => cmpCoin_subgaussian)
    (fun _ _ _ => cmpCoin_subgaussian) (fun _ _ _ => cmpCoin_subgaussian)
    (fun _ _ _ => cmpCoin_subgaussian) (fun _ _ _ => cmpCoin_subgaussian)
    (fun _ _ => cmpCoin_subgaussian) (fun _ _ _ => cmpCoin_subgaussian) 1
    (fun _ _ _ => by decide) (fun _ => hdec (by omega))
  exact ⟨hlt.trans_lt (by
      have h := cmp_tail_sum_lt_one
      dsimp only at h
      norm_num at h ⊢
      exact (add_le_add_left (add_le_add_right le_self_add _) _).trans_lt h),
    succProbability_thresholdRkgBgvSignDecodeErrorGame_shift_eq_one
      (B_s := 7) (B_pk := 5) (B_u := 5) (B_e1 := 5) (B_r := 5) (B_e2 := 5) (B_in := 5) (B_sm := 5)
      hodd (by decide) 4 cmpShareVec cmpCoinRkgLaws cmpCoinPoly cmpCoinVec 1 1 (by decide)
      cmp_sgn_shift_ne (fun _ _ => by decide) (hdec (by omega)) (fun _ _ => cmpShareVec_supp)
      (fun _ _ => cmpCoinVec_supp) (fun _ _ => cmpCoinMat_supp) (fun _ _ => cmpCoinMat_supp)
      (fun _ _ => cmpCoinMat_supp) (fun _ _ => cmpCoinMat_supp) (fun _ _ => cmpCoinMat_supp)
      (fun _ _ => cmpCoinMat_supp) (fun _ => cmpCoinPoly_supp) (fun _ _ => cmpCoinVec_supp)⟩

-- W1c: Active collective-RKG `bgvLt` (`n = 2, d = 2, t = 5, q = 2 ^ 60, b = 4, ℓ = 15, σ_s = 2,
-- σ_* = 1, B_s = 7, B = 5`): sub-Gaussian `< 1` and exact `= 1` true-target input-noise shift.
private example :
    let e_shift : Negacyclic ℤ 2 := ((2 ^ 60 / 5 : ℕ) : ℤ) • ((1 : ℤ) • (1 : Negacyclic ℤ 2))
    (thresholdRkgBgvLtDecodeErrorGame (t := 5) (q := 2 ^ 60) 4 cmpShareVec cmpCoinRkgLaws
      cmpCoinPoly cmpCoinPoly cmpCoinVec 0 1).succProbability < 1 ∧
    (thresholdRkgBgvLtDecodeErrorGame (t := 5) (q := 2 ^ 60) 4 cmpShareVec cmpCoinRkgLaws
      cmpCoinPoly (cmpCoinPoly.map (· + e_shift)) cmpCoinVec 0 1).succProbability = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hlt := succProbability_thresholdRkgBgvLtDecodeErrorGame_le_of_subgaussian
    (d := 2) (t := 5) (q := 2 ^ 60) (ℓ := 15) (n := 2)
    (B_s := 7) (B_pk := 5) (B_u := 5) (B_e1 := 5) (B_r := 5) (B_e2 := 5) (B_a := 5) (B_b := 5)
    (B_sm := 5) 4 _ cmpSVal 2 _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1
    _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1 _ cmpCoin 1
    (fun _ _ p => cmpSVal_subgaussian p.1) (fun _ _ _ => cmpCoin_subgaussian)
    (fun _ _ _ => cmpCoin_subgaussian) (fun _ _ _ => cmpCoin_subgaussian)
    (fun _ _ _ => cmpCoin_subgaussian) (fun _ _ _ => cmpCoin_subgaussian)
    (fun _ _ _ => cmpCoin_subgaussian) (fun _ _ _ => cmpCoin_subgaussian)
    (fun _ _ _ => cmpCoin_subgaussian) (fun _ _ _ => cmpCoin_subgaussian)
    (fun _ _ _ => cmpCoin_subgaussian) 0 1 (fun _ _ => cmp_val5_0_le) (fun _ => cmp_val5_1_le)
    (fun _ _ _ => by decide) (fun _ _ => cmp_rkg_bd ▸ cmp_lt_hdec (by omega) (by omega))
  exact ⟨hlt.trans_lt (by
      have h := cmp_tail_sum_lt_one
      dsimp only at h
      norm_num at h ⊢
      exact h),
    succProbability_thresholdRkgBgvLtDecodeErrorGame_shift_eq_one
      (B_s := 7) (B_pk := 5) (B_u := 5) (B_e1 := 5) (B_r := 5) (B_e2 := 5) (B_a := 5) (B_b := 5)
      (B_sm := 5) (by decide) 4 cmpShareVec cmpCoinRkgLaws cmpCoinPoly cmpCoinPoly cmpCoinVec
      0 1 1 (fun _ => by decide) (fun _ => cmp_val5_0_le) cmp_lt5_hb'_le cmp_lt5_shift_ne
      (fun _ _ => by decide) (fun _ => cmp_rkg_bd ▸ cmp_lt_hdec (by omega) (by omega))
      (fun _ _ => cmpShareVec_supp) (fun _ _ => cmpCoinVec_supp) (fun _ _ => cmpCoinMat_supp)
      (fun _ _ => cmpCoinMat_supp) (fun _ _ => cmpCoinMat_supp) (fun _ _ => cmpCoinMat_supp)
      (fun _ _ => cmpCoinMat_supp) (fun _ _ => cmpCoinMat_supp) (fun _ _ => cmpCoinPoly_supp)
      (fun _ _ => cmpCoinPoly_supp) (fun _ _ => cmpCoinVec_supp)⟩

-- W2a: Degenerate `d = 0` boundaries (live `δ = 1` on every hypothesis drops to `0`) for all
-- three games over arbitrary laws, including `t = 2` on `bgvSign` (`Odd t` guarded on `d ≠ 0 →`).
private example :
    ∀ (sLaw : PMF (Fin 2 → Negacyclic ℤ 0)) (rkgLaws : CollectiveRkgNoiseLaws 0 1 2)
      (errALaw errBLaw : PMF (Negacyclic ℤ 0)) (smErrLaw : PMF (Fin 2 → Negacyclic ℤ 0)),
    (thresholdRkgBgvEqDecodeErrorGame (t := 5) (q := 17) 0 sLaw rkgLaws errALaw errBLaw
      smErrLaw 0 0).succProbability = 0 ∧
    (thresholdRkgBgvSignDecodeErrorGame (t := 2) (q := 17) 0 sLaw rkgLaws errALaw
      smErrLaw 0).succProbability = 0 ∧
    (thresholdRkgBgvLtDecodeErrorGame (t := 5) (q := 17) 0 sLaw rkgLaws errALaw errBLaw
      smErrLaw 0 0).succProbability = 0 := by
  intro sLaw rkgLaws errALaw errBLaw smErrLaw
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h1 : ∀ {α} (p : PMF α) (S : Set α), p.toOuterMeasure S ≤ ((1 : ℝ≥0) : ℝ≥0∞) :=
    fun p S => by simpa only [ENNReal.coe_one] using PMF.toOuterMeasure_le_one p S
  have heq := succProbability_thresholdRkgBgvEqDecodeErrorGame_le (t := 5) (q := 17)
    (B_s := 0) (B_pk := 0) (B_u := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0) (B_a := 0) (B_b := 0)
    (B_sm := 0) 0 sLaw rkgLaws errALaw errBLaw smErrLaw 0 0 (fun h => absurd rfl h)
    (fun h => absurd rfl h) 1 1 1 1 1 1 1 1 1 1 1 (fun _ _ => h1 _ _) (fun _ _ => h1 _ _)
    (fun _ _ => h1 _ _) (fun _ _ => h1 _ _) (fun _ _ => h1 _ _) (fun _ _ => h1 _ _)
    (fun _ _ => h1 _ _) (fun _ _ => h1 _ _) (fun _ => h1 _ _) (fun _ => h1 _ _) (fun _ _ => h1 _ _)
  have hsgn := succProbability_thresholdRkgBgvSignDecodeErrorGame_le (t := 2) (q := 17)
    (B_s := 0) (B_pk := 0) (B_u := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0) (B_in := 0) (B_sm := 0)
    (fun h => absurd rfl h) 0 sLaw rkgLaws errALaw smErrLaw 0 (fun h => absurd rfl h)
    (fun h => absurd rfl h) 1 1 1 1 1 1 1 1 1 1 (fun _ _ => h1 _ _) (fun _ _ => h1 _ _)
    (fun _ _ => h1 _ _) (fun _ _ => h1 _ _) (fun _ _ => h1 _ _) (fun _ _ => h1 _ _)
    (fun _ _ => h1 _ _) (fun _ _ => h1 _ _) (fun _ => h1 _ _) (fun _ _ => h1 _ _)
  have hlt := succProbability_thresholdRkgBgvLtDecodeErrorGame_le (t := 5) (q := 17)
    (B_s := 0) (B_pk := 0) (B_u := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0) (B_a := 0) (B_b := 0)
    (B_sm := 0) 0 sLaw rkgLaws errALaw errBLaw smErrLaw 0 0 (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) 1 1 1 1 1 1 1 1 1 1 1
    (fun _ _ => h1 _ _) (fun _ _ => h1 _ _) (fun _ _ => h1 _ _) (fun _ _ => h1 _ _)
    (fun _ _ => h1 _ _) (fun _ _ => h1 _ _) (fun _ _ => h1 _ _) (fun _ _ => h1 _ _)
    (fun _ _ => h1 _ _) (fun _ _ => h1 _ _) (fun _ _ => h1 _ _)
  exact ⟨le_antisymm (by simpa using heq) zero_le, le_antisymm (by simpa using hsgn) zero_le,
    le_antisymm (by simpa using hlt) zero_le⟩

private theorem cmp_coin_tail_exp_le :
    2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 / 10000 := by
  have h18 := Real.exp_le_half_pow 18 (x := -18) (by norm_num)
  norm_num at h18 ⊢
  linarith

private theorem cmp_coinPoly_tail_le :
    cmpCoinPoly.toOuterMeasure {e | ¬ ∀ idx, |e.coeffs idx| ≤ (5 : ℤ)} ≤
      ((1 / 1000 : ℝ≥0) : ℝ≥0∞) :=
  (toOuterMeasure_polyOfCoeffLaw_le _ cmpCoin 1 5 fun _ => cmpCoin_subgaussian).trans
    (ENNReal.coe_le_coe.mpr (by
      rw [← NNReal.coe_le_coe]
      have h := cmp_coin_tail_exp_le
      push_cast
      norm_num at h ⊢
      linarith))

private theorem cmp_coinVec_tail_le :
    cmpCoinVec.toOuterMeasure {e | ¬ ∀ i idx, |(e i).coeffs idx| ≤ (5 : ℤ)} ≤
      ((1 / 1000 : ℝ≥0) : ℝ≥0∞) := by
  have hraw := toOuterMeasure_polyFamilyOfCoeffLaw_le
    (fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool) cmpCoin 1 5
    fun _ => cmpCoin_subgaussian
  rw [Fintype.card_fin] at hraw
  refine hraw.trans (ENNReal.coe_le_coe.mpr (by
    rw [← NNReal.coe_le_coe]
    have h := cmp_coin_tail_exp_le
    push_cast
    norm_num at h ⊢
    linarith))

private theorem cmp_coinMat_tail_le :
    cmpCoinMat.toOuterMeasure {e | ¬ ∀ i j idx, |(e i j).coeffs idx| ≤ (5 : ℤ)} ≤
      ((1 / 100 : ℝ≥0) : ℝ≥0∞) := by
  have hraw := toOuterMeasure_polyMatrixOfCoeffLaw_le
    (fun _ : (Fin 2 × Fin 15) × Fin 2 => PMF.uniformOfFintype Bool) cmpCoin 1 5
    fun _ => cmpCoin_subgaussian
  rw [Fintype.card_fin, Fintype.card_fin] at hraw
  refine hraw.trans (ENNReal.coe_le_coe.mpr (by
    rw [← NNReal.coe_le_coe]
    have h := cmp_coin_tail_exp_le
    push_cast
    norm_num at h ⊢
    linarith))

-- W2b: Zero-party (`n = 0, B_s = 0, ℓ = 0`) no-RLK boundaries: `bgvEq` (`t = 5` with `b = 0, ℓ = 0,
-- q = 2 ^ 60` exercising `hq_decomp`'s `n ≠ 0 →` guard), `bgvSign` (`t = 3`), and `bgvLt` (`t = 2,
-- x_a = 1, x_b = 0` exercising `ha_range`'s `3 ≤ t →` guard, plus shift `= 1`), with live `δ = 1`
-- on inactive tails.
private example :
    ∀ (sLaw0 : PMF (Fin 0 → Negacyclic ℤ 2)) (rkg0 : CollectiveRkgNoiseLaws 2 0 0)
      (sm0 : PMF (Fin 0 → Negacyclic ℤ 2)) (errA errB : PMF (Negacyclic ℤ 2)),
    let e_shift2 : Negacyclic ℤ 2 := ((101 / 2 : ℕ) : ℤ) • ((1 : ℤ) • (1 : Negacyclic ℤ 2))
    (thresholdRkgBgvEqDecodeErrorGame (t := 5) (q := 2 ^ 60) 0 sLaw0 rkg0 cmpCoinPoly cmpCoinPoly
      sm0 0 0).succProbability < 1 ∧
    (thresholdRkgBgvSignDecodeErrorGame (t := 3) (q := 101) 0 sLaw0 rkg0 cmpCoinPoly
      sm0 0).succProbability < 1 ∧
    (thresholdRkgBgvLtDecodeErrorGame (t := 2) (q := 101) 0 sLaw0 rkg0 errA errB
      sm0 1 0).succProbability = 0 ∧
    (thresholdRkgBgvLtDecodeErrorGame (t := 2) (q := 101) 0 sLaw0 rkg0 errA
      (errB.map (· + e_shift2)) sm0 0 1).succProbability = 1 := by
  intro sLaw0 rkg0 sm0 errA errB
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have heq_dec : 2 * (BGV.bgvEqNoise 2 5 0 0 (rkgNoiseBound 0 2 0 0 0 0 0 0)
      (5 / 2 + 5 * 5) (5 / 2 + 5 * 5) + 0) < 2 ^ 60 := by
    simp only [rkgNoiseBound, zero_pow two_ne_zero, zero_mul, add_zero, BGV.bgvEqNoise,
      Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, BGV.bgvPowNoise]
    norm_num
  have heq := succProbability_thresholdRkgBgvEqDecodeErrorGame_le (d := 2) (t := 5) (q := 2 ^ 60)
    (B_s := 0) (B_pk := 0) (B_u := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0) (B_a := 5) (B_b := 5)
    (B_sm := 0) 0 sLaw0 rkg0 cmpCoinPoly cmpCoinPoly sm0 0 0 (fun _ h => absurd rfl h)
    (fun _ => by simpa only [zero_mul, add_zero] using heq_dec) 1 1 1 1 1 1 1 1
    (1 / 1000) (1 / 1000) 1 (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
    (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
    (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
    (fun _ => cmp_coinPoly_tail_le) (fun _ => cmp_coinPoly_tail_le) (fun _ h => absurd h (by simp))
  have hsgn_dec : 2 * (BGV.bgvSignNoise 2 3 0 0 (rkgNoiseBound 0 2 0 0 0 0 0 0)
      (3 / 2 + 3 * 5) + 0) < 101 := by
    simp only [rkgNoiseBound, zero_pow two_ne_zero, zero_mul, add_zero, BGV.bgvSignNoise,
      BGV.bgvOddSumNoise, cmp_signPolyCoeff_3_0, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul,
      Nat.reduceAdd, cmp_zmod3_1_ne, ↓reduceIte, BGV.bgvPowNoise.eq_2, cmp_valMinAbs_3_1]
    norm_num
  have hsgn := succProbability_thresholdRkgBgvSignDecodeErrorGame_le (d := 2) (t := 3) (q := 101)
    (B_s := 0) (B_pk := 0) (B_u := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0) (B_in := 5) (B_sm := 0)
    (fun _ => ⟨1, by decide⟩) 0 sLaw0 rkg0 cmpCoinPoly sm0 0 (fun _ h => absurd rfl h)
    (fun _ => by simpa only [zero_mul, add_zero] using hsgn_dec) 1 1 1 1 1 1 1 1 (1 / 1000) 1
    (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
    (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
    (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp)) (fun _ => cmp_coinPoly_tail_le)
    (fun _ h => absurd h (by simp))
  have hlt0 := succProbability_thresholdRkgBgvLtDecodeErrorGame_le (d := 2) (t := 2) (q := 101)
    (B_s := 0) (B_pk := 0) (B_u := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0) (B_a := 0) (B_b := 0)
    (B_sm := 0) 0 sLaw0 rkg0 errA errB sm0 1 0 (fun _ h => by omega) (fun _ => cmp_val2_0_le)
    (fun _ _ h => by omega) (fun _ h => by omega) 1 1 1 1 1 1 1 1 1 1 1
    (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
    (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
    (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp)) (fun _ h => by omega)
    (fun _ h => by omega) (fun _ h => absurd h (by simp))
  have hlt_sh := succProbability_thresholdRkgBgvLtDecodeErrorGame_shift_eq_one
    (d := 2) (t := 2) (q := 101) (B_s := 0) (B_pk := 0) (B_u := 0) (B_e1 := 0) (B_r := 0)
    (B_e2 := 0) (B_a := 0) (B_b := 0) (B_sm := 0) (by decide) 0 sLaw0 rkg0 errA errB sm0 0 1 1
    (fun h => by omega) (fun h => by omega) cmp_lt2_hb'_le cmp_lt2_shift_ne
    (fun _ h => by omega) (fun h => by omega) (fun h => absurd h (by simp))
    (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) (fun h => absurd h (by simp))
    (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) (fun h => absurd h (by simp))
    (fun h => absurd h (by simp)) (fun h => by omega) (fun h => by omega)
    (fun h => absurd h (by simp))
  exact ⟨heq.trans_lt (by norm_num), hsgn.trans_lt (by norm_num),
    le_antisymm (by simpa using hlt0) zero_le, hlt_sh⟩

-- W2c: At `t = 2, n = 2` (`B_s = 0, ℓ = 0`), RKG and input tails with live `δ = 1` drop out for
-- `bgvLt`, leaving only the active smudging tail `δ_sm`.
private example :
    ∀ (sLaw2 : PMF (Fin 2 → Negacyclic ℤ 2)) (rkg2 : CollectiveRkgNoiseLaws 2 0 2)
      (errA errB : PMF (Negacyclic ℤ 2)),
    (thresholdRkgBgvLtDecodeErrorGame (t := 2) (q := 101) 0 sLaw2 rkg2 errA errB
      cmpCoinVec 0 0).succProbability < 1 := by
  intro sLaw2 rkg2 errA errB
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hlt2 := succProbability_thresholdRkgBgvLtDecodeErrorGame_le (d := 2) (t := 2) (q := 101)
    (B_s := 0) (B_pk := 0) (B_u := 0) (B_e1 := 0) (B_r := 0) (B_e2 := 0) (B_a := 0) (B_b := 0)
    (B_sm := 5) 0 sLaw2 rkg2 errA errB cmpCoinVec 0 0 (fun _ h => by omega)
    (fun _ => cmp_val2_0_le) (fun _ _ h => by omega) (fun _ _ => by
      have hz : ((2 : ZMod 2)⁻¹).valMinAbs = 0 := by
        rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, ZMod.inv_zero, ZMod.valMinAbs_zero]
      simp [BGV.bgvLtNoise, hz])
    1 1 1 1 1 1 1 1 1 1 (1 / 1000) (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
    (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
    (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp)) (fun _ h => absurd h (by simp))
    (fun _ h => by omega) (fun _ h => by omega) (fun _ _ => cmp_coinVec_tail_le)
  exact hlt2.trans_lt (by norm_num)

-- W2d: Zero-secret-bound (`B_s = 0`) with active RKG (`n = 2, ℓ = 15, d = 2, t = 5, q = 2 ^ 60`):
-- arbitrary unbounded `u, e₀, e₁, e₂` laws with live `δ = 1` drop out while `ePk, r, e₃, in, sm`
-- remain active.
private example :
    ∀ (uLaw e₀Law e₁Law e₂Law : PMF (Fin 2 → Fin 15 → Negacyclic ℤ 2)),
    let rkgZero : CollectiveRkgNoiseLaws 2 15 2 :=
      ⟨cmpCoinVec, uLaw, e₀Law, e₁Law, cmpCoinMat, e₂Law, cmpCoinMat⟩
    (thresholdRkgBgvSignDecodeErrorGame (t := 5) (q := 2 ^ 60) 4 (PMF.pure 0) rkgZero
      cmpCoinPoly cmpCoinVec 0).succProbability < 1 := by
  intro uLaw e₀Law e₁Law e₂Law rkgZero
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdec : 2 * (BGV.bgvSignNoise 2 5 4 15 (rkgNoiseBound 2 2 0 (2 * 5) 0 0 5 5)
      (5 / 2 + 5 * 5) + 2 * 5 * 5) < 2 ^ 60 := by
    have hr : rkgNoiseBound 2 2 0 (2 * 5) 0 0 5 5 = 210 := by
      norm_num [rkgNoiseBound, PublicKey.pkNoiseBound]
    rw [hr]
    have h3 : BGV.bgvPowNoise 2 5 4 15 210 27 3 ≤ 40000000 := by
      rw [BGV.bgvPowNoise]
      simp only [show (3 / 2 : ℕ) = 1 from rfl, BGV.bgvPowNoise.eq_2]
      norm_num
    simp only [BGV.bgvSignNoise, BGV.bgvOddSumNoise, Nat.reduceSub, Nat.reduceDiv, Nat.reduceAdd,
      Nat.reduceMul, cmp_signPolyCoeff_5_0, cmp_signPolyCoeff_5_1, cmp_zmod5_2_ne, cmp_zmod5_4_ne,
      ↓reduceIte, cmp_valMinAbs_5_2, cmp_valMinAbs_5_4, BGV.bgvPowNoise.eq_2]
    change 2 * ((if (2 : ZMod 5) = 0 then 0 else 2 * 27) +
      1 * BGV.bgvPowNoise 2 5 4 15 210 27 3 + 50) < 2 ^ 60
    rw [ite_eq_right cmp_zmod5_2_ne]
    omega
  have hsgn := succProbability_thresholdRkgBgvSignDecodeErrorGame_le
    (B_s := 0) (B_pk := 5) (B_u := 0) (B_e1 := 0) (B_r := 5) (B_e2 := 5) (B_in := 5) (B_sm := 5)
    (fun _ => ⟨2, by decide⟩) 4 (PMF.pure 0) rkgZero cmpCoinPoly cmpCoinVec 0
    (fun _ _ _ => by decide) (fun _ => hdec) 0 (1 / 1000) 1 1 1 (1 / 100) 1 (1 / 100)
    (1 / 1000) (1 / 1000)
    (fun _ _ => toOuterMeasure_bad_le_zero_of_supp fun s hs _ _ => by
      simp [show s = 0 by simpa [PMF.support_pure] using hs])
    (fun _ _ => cmp_coinVec_tail_le) (fun _ h => absurd rfl h.2.2.2) (fun _ h => absurd rfl h.2.2.2)
    (fun _ h => absurd rfl h.2.2.2) (fun _ _ => cmp_coinMat_tail_le) (fun _ h => absurd rfl h.2.2.2)
    (fun _ _ => cmp_coinMat_tail_le) (fun _ => cmp_coinPoly_tail_le)
    (fun _ _ => cmp_coinVec_tail_le)
  exact hsgn.trans_lt (by norm_num)

end Cslib.Crypto.RLWE.ThresholdFHE
