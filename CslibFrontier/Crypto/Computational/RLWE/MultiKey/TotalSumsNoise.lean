/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Noise
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.TotalSums
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.CKKS.RelinWindowNoise
import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Games for Multi-Key Packed Rotate-and-Sum

Extends `CslibFrontier/Crypto/Computational/RLWE/MultiKey/TotalSums.lean` with probabilistic
1-round smudged decoding-error games, tail union bounds, sub-Gaussian exponential tail corollaries,
and exact `= 1` failure-sharpness theorems under input-noise shifts for multi-key BGV, BFV, and
CKKS packed rotate-and-sum aggregations (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [GentryHaleviSmart2012], [Hoeffding1963],
[SmartVercauteren2014], [Vershynin2018]):

1. **Shared rotation-key sampling law (`mkTotalSumsRotKeysLaw`)**: samples `k` independent
   power-of-two rotation-key tables `Fin k → Fin n → KeySwitchKey (2 ^ m) q ℓ` by composing
   `MultiKey.mkAutKeysLaw` under `Probability.PMF.pi`.
2. **Multi-key BGV total-sum game (`mkTotalSumBGVDecodeErrorGame`)**: short-circuits to
   `PMF.pure false` when `m = 0 ∨ n = 0 ∨ t ≤ 1`; otherwise samples `s ← secretLaw`, `m - 1`
   power-of-two rotation-key tables (`mkTotalSumsRotKeysLaw`), one conjugation swap key
   (`mkAutKeysLaw` at `2 * 2 ^ m - 1`), uniform masks `a`, input noise `e ← errLaw`, and `n`
   independent smudging polynomials, applies `mkTotalSum`, and checks whether `bgvDecrypt` differs
   from the total-sum target polynomial `m_rs + τ_{2 * 2 ^ m - 1}(m_rs)`.
3. **Multi-key BFV total-sum game (`mkTotalSumBFVDecodeErrorGame`)**: same structure at scale
   `η = 1` over `BFV.delta q t • BFV.plainLift m_in + e`, checking whether `bfvDecrypt` differs
   from `m_rs + τ_{2 * 2 ^ m - 1}(m_rs)`.
4. **Multi-key CKKS total-sum game (`mkTotalSumsCKKSDecodeErrorGame`)**: short-circuits to
   `PMF.pure false` when `m = 0 ∨ n = 0`; otherwise samples `s`, `m - 1` power-of-two rotation-key
   tables (no conjugation key), uniform masks, input noise, and `n` smudging polynomials, applies
   `mkTotalSumsCt`, and checks whether some complex slot deviates from `∑ j', z j'` by strictly
   more than `ε`.

## Scope

* Reuses `mkAutKeysLaw`, `toOuterMeasure_mkAutKeyTable_bad_le`,
  `toOuterMeasure_mkSingleEnc_bind_le`, and `mem_support_iid_polyUniform` from
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Noise.lean`, `mkTotalSumsCt`, `mkTotalSum`,
  `mkTotalSumsNoiseBound`, `mkCKKSTotalSumsErr`, `mkTotalSum_phase_and_noise_le`, and
  `mkCKKSTotalSums_decrypt_error_le` from
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/TotalSums.lean`,
  `BGV.sub_natSmul_ne_self_of_not_dvd` from
  `CslibFrontier/Crypto/Computational/RLWE/BGV/Basic.lean`,
  `CKKS.norm_sub_triangle_of_lt` from
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/RelinWindowNoise.lean`,
  `ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp` from
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Noise.lean`,
  `RLWE.toOuterMeasure_polyOfCoeffLaw_le` / `toOuterMeasure_polyMatrixOfCoeffLaw_le` from
  `CslibFrontier/Crypto/Computational/RLWE/SubGaussian.lean`, and `Real.exp_le_half_pow` from
  `CslibFrontier/Foundations/Analysis/SpecialFunctions/ExpBounds.lean`.
* All BGV and BFV theorems operate directly in `Negacyclic (ZMod t) (2 ^ m)` without requiring
  `t.Prime` or a primitive root `ζ`. All games leave `secretLaw` unconstrained (no secret norm
  bound `B_s`). `[NeZero q]` is required by uniform mask sampling. On BGV/BFV tail bounds,
  non-vacuous premises (`hq_decomp`, `hbudget`, `hδe`, `hsub_e`) are guarded on
  `m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 →`, `hδrot` / `hsub_rot` on `2 ≤ m → n ≠ 0 → ¬ t ≤ 1 → ℓ ≠ 0 →`, and
  `hδswap` / `hsub_swap` on `m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 → ℓ ≠ 0 →`, with the upper bound collapsing to
  `0` on `m = 0 ∨ n = 0 ∨ t ≤ 1`. On CKKS tail bounds, `hq_decomp` is guarded on `2 ≤ m → n ≠ 0 →`,
  `hE` on `n ≠ 0 →`, `hΔ`, `hnowrap`, `hε`, `hδe`, `hsub_e` on `m ≠ 0 → n ≠ 0 →`, and
  `hδrot` / `hsub_rot` on `2 ≤ m → n ≠ 0 → ℓ ≠ 0 →`. BGV `shift_eq_one` requires `¬ t ∣ 2 ^ m * q`
  (deriving `2 ≤ t` from `hbudget` and `hdvd`); BFV `shift_eq_one` takes `[NeZero t]` and checks
  `δ_rs + τ_{2 * 2 ^ m - 1}(δ_rs) ≠ 0` directly (deriving `2 ≤ t`).
* Sub-Gaussian corollaries require no positivity guards on `σ_rot, σ_swap, σ_e : ℝ≥0`: at `σ = 0`,
  Lean's real division yields `-(B + 1) ^ 2 / 0 = 0`, so `2 * exp 0 = 2`, giving a valid trivial
  upper bound.
* Computational RLWE/KDM security, adaptive `IND-CPA^D`, RNS decomposition, and multi-key
  bootstrapping are out of scope. All `PMF`-valued laws and `Game`s are `noncomputable`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkTotalSumsRotKeysLaw`: sampling law for `k` independent
  power-of-two multi-key rotation-key tables built from `mkAutKeysLaw`.
* `Cslib.Crypto.RLWE.MultiKey.mkTotalSumBGVDecodeErrorGame`: 1-round smudged decoding-error `Game`
  for multi-key BGV `mkTotalSum`.
* `Cslib.Crypto.RLWE.MultiKey.mkTotalSumBFVDecodeErrorGame`: 1-round smudged decoding-error `Game`
  for multi-key BFV `mkTotalSum`.
* `Cslib.Crypto.RLWE.MultiKey.mkTotalSumsCKKSDecodeErrorGame`: 1-round smudged approximate
  decoding-error `Game` for multi-key CKKS `mkTotalSumsCt`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkTotalSumBGVDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkTotalSumBGVDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkTotalSumBGVDecodeErrorGame_shift_eq_one`: BGV tail
  union bound, sub-Gaussian specialization, and exact `= 1` overflow-shift sharpness.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkTotalSumBFVDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkTotalSumBFVDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkTotalSumBFVDecodeErrorGame_shift_eq_one`: BFV tail
  union bound, sub-Gaussian specialization, and exact `= 1` overflow-shift sharpness.
* `Cslib.Crypto.RLWE.MultiKey.succProbability_mkTotalSumsCKKSDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkTotalSumsCKKSDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.MultiKey.succProbability_mkTotalSumsCKKSDecodeErrorGame_shift_eq_one`: CKKS
  tail union bound, sub-Gaussian specialization, and exact `= 1` shift sharpness.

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
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory,
  6(3), pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237,
  pp. 465–482, Springer, 2012.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random
  Variables*][Hoeffding1963], Journal of the American Statistical Association 58(301), pp. 13–30,
  1963.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography, 71(1), pp. 57–81, 2014.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Probability
open ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Shared Rotation-Key Sampling Law and Tail Peelers -/

/-- Sampling law for `k` independent power-of-two rotation-key tables at noise scale `η`: draws
the `r`-th step key table via `mkAutKeysLaw` at `Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)` under
`Probability.PMF.pi`. -/
@[expose] noncomputable def mkTotalSumsRotKeysLaw {n m q ℓ k : ℕ} [NeZero q] (η b : ℕ)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotErrLaw : Fin k → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))) :
    PMF (Fin k → Fin n → KeySwitchKey (2 ^ m) q ℓ) :=
  Probability.PMF.pi fun r =>
    mkAutKeysLaw η b (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ r.val))
      s (rotErrLaw r)

private theorem toOuterMeasure_mkTotalSumsRotKeys_bind_le {n m q ℓ k B_rot : ℕ} [NeZero q]
    (η b : ℕ) (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotErrLaw : Fin k → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (ev : Set Bool) (cont : (Fin k → Fin n → KeySwitchKey (2 ^ m) q ℓ) → PMF Bool)
    {δ_rot errRest : ℝ≥0}
    (hrot : k ≠ 0 → n ≠ 0 → ℓ ≠ 0 → ∀ r,
      (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ δ_rot)
    (hgood : ∀ rotKeys, (∃ e_rot : Fin k → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m),
      (∀ r i, IsKSK b (s i) (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
        (odd_powMod_five m (2 ^ r.val)) (s i)) (rotKeys r i) (fun j => (η : ℤ) • e_rot r i j)) ∧
      ∀ r i j l, |(e_rot r i j).coeffs l| ≤ (B_rot : ℤ)) →
      (cont rotKeys).toOuterMeasure ev ≤ errRest) :
    ((mkTotalSumsRotKeysLaw η b s rotErrLaw).bind cont).toOuterMeasure ev ≤
      (((if k = 0 ∨ n = 0 ∨ ℓ = 0 then 0 else (k : ℝ≥0) * δ_rot) + errRest : ℝ≥0) : ℝ≥0∞) := by
  let goodRk (r : Fin k) (rk : Fin n → KeySwitchKey (2 ^ m) q ℓ) : Prop :=
    ∃ e : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m),
      (∀ i, IsKSK b (s i) (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
        (odd_powMod_five m (2 ^ r.val)) (s i)) (rk i) (fun j => (η : ℤ) • e i j)) ∧
      ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)
  rw [ENNReal.coe_add]
  refine (Probability.PMF.toOuterMeasure_bind_failure_le _ _ {rks | ∀ r, goodRk r (rks r)} ev
    (errRest : ℝ≥0∞) fun rks _ hrks => by
      choose e he_ksk he_bd using hrks
      exact hgood rks ⟨e, he_ksk, he_bd⟩).trans (add_le_add ?_ le_rfl)
  by_cases htriv : k = 0 ∨ n = 0 ∨ ℓ = 0
  · simp only [htriv, ↓reduceIte, ENNReal.coe_zero]
    have hsub : {rks : Fin k → Fin n → KeySwitchKey (2 ^ m) q ℓ | ¬ ∀ r, goodRk r (rks r)} ⊆
        {rks | ∃ r, ¬ goodRk r (rks r)} := fun _ h => not_forall.mp h
    refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
      ((Probability.PMF.toOuterMeasure_pi_exists_le _ fun r => {rk | ¬ goodRk r rk}).trans ?_)
    have h0 : ∀ r : Fin k, (mkAutKeysLaw η b (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
        (odd_powMod_five m (2 ^ r.val)) s (rotErrLaw r)).toOuterMeasure {rk | ¬ goodRk r rk} ≤
        0 := fun r => by
      rcases htriv with rfl | hn0 | hℓ0
      · exact r.elim0
      · simpa only [hn0, true_or, ↓reduceIte, ENNReal.coe_zero] using
          toOuterMeasure_mkAutKeyTable_bad_le (B_rot := B_rot) (δ := 0) η b _ _ s (rotErrLaw r)
            (fun hn _ => absurd hn0 hn)
      · simpa only [hℓ0, or_true, ↓reduceIte, ENNReal.coe_zero] using
          toOuterMeasure_mkAutKeyTable_bad_le (B_rot := B_rot) (δ := 0) η b _ _ s (rotErrLaw r)
            (fun _ hℓ => absurd hℓ0 hℓ)
    exact (Finset.sum_le_sum fun r _ => h0 r).trans_eq (by simp)
  · push Not at htriv
    obtain ⟨hk0, hn0, hℓ0⟩ := htriv
    simp only [hk0, hn0, hℓ0, or_self, ↓reduceIte]
    have hsub : {rks : Fin k → Fin n → KeySwitchKey (2 ^ m) q ℓ | ¬ ∀ r, goodRk r (rks r)} ⊆
        {rks | ∃ r, ¬ goodRk r (rks r)} := fun _ h => not_forall.mp h
    refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
      ((Probability.PMF.toOuterMeasure_pi_exists_le _ fun r => {rk | ¬ goodRk r rk}).trans ?_)
    refine (Finset.sum_le_sum fun r _ => by
      simpa only [hn0, hℓ0, or_self, ↓reduceIte] using
        toOuterMeasure_mkAutKeyTable_bad_le (B_rot := B_rot) η b _ _ s (rotErrLaw r)
          (fun _ _ => hrot hk0 hn0 hℓ0 r)).trans_eq ?_
    simp [ENNReal.coe_mul, ENNReal.coe_natCast]

private theorem toOuterMeasure_mkTotalSum_withSwap_le {n m q ℓ b B_rot B_sm : ℕ} [NeZero q]
    (η : ℕ) (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (goodE : Negacyclic ℤ (2 ^ m) → Prop)
    (ev : Set Bool) (δ_rot δ_swap δ_e : ℝ≥0)
    (hδrot : 2 ≤ m → n ≠ 0 → ℓ ≠ 0 → ∀ r,
      (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ δ_rot)
    (hδswap : n ≠ 0 → ℓ ≠ 0 →
      swapErrLaw.toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ δ_swap)
    (hδe : errLaw.toOuterMeasure {e | ¬ goodE e} ≤ δ_e)
    (pred : (Fin n → Negacyclic (ZMod q) (2 ^ m)) →
      (Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ) →
      (Fin n → KeySwitchKey (2 ^ m) q ℓ) →
      (Fin n → Negacyclic (ZMod q) (2 ^ m)) → Negacyclic ℤ (2 ^ m) →
      (Fin n → Negacyclic ℤ (2 ^ m)) → Bool)
    (hgood : ∀ s rotKeys swapKey (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
      (e_swap : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)) a e e_sm,
      (∀ r i, IsKSK b (s i) (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
        (odd_powMod_five m (2 ^ r.val)) (s i)) (rotKeys r i) (fun j => (η : ℤ) • e_rot r i j)) →
      (∀ r i j l, |(e_rot r i j).coeffs l| ≤ (B_rot : ℤ)) →
      (∀ i, IsKSK b (s i) (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (s i))
        (swapKey i) (fun j => (η : ℤ) • e_swap i j)) →
      (∀ i j l, |(e_swap i j).coeffs l| ≤ (B_rot : ℤ)) →
      goodE e → (∀ i l, |(e_sm i).coeffs l| ≤ (B_sm : ℤ)) →
      pred s rotKeys swapKey a e e_sm ∉ ev) :
    (secretLaw.bind fun s =>
      (mkTotalSumsRotKeysLaw η b s rotErrLaw).bind fun rotKeys =>
        (mkAutKeysLaw η b (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s swapErrLaw).bind
          fun swapKey =>
            (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
              errLaw.bind fun e =>
                (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
                  _root_.PMF.pure (pred s rotKeys swapKey a e e_sm)).toOuterMeasure ev ≤
      (((if m - 1 = 0 ∨ n = 0 ∨ ℓ = 0 then 0 else ((m - 1 : ℕ) : ℝ≥0) * δ_rot) +
        (if n = 0 ∨ ℓ = 0 then 0 else δ_swap) + δ_e : ℝ≥0) : ℝ≥0∞) := by
  refine Probability.PMF.toOuterMeasure_bind_le secretLaw _ ev fun s => ?_
  rw [add_assoc]
  refine toOuterMeasure_mkTotalSumsRotKeys_bind_le (B_rot := B_rot) η b s rotErrLaw ev _
    (fun hk => hδrot (by omega)) fun rotKeys ⟨e_rot, hrot, he_rot⟩ => ?_
  let goodSw (sw : Fin n → KeySwitchKey (2 ^ m) q ℓ) : Prop :=
    ∃ e : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m),
      (∀ i, IsKSK b (s i) (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (s i))
        (sw i) (fun j => (η : ℤ) • e i j)) ∧
      ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)
  rw [ENNReal.coe_add]
  refine (Probability.PMF.toOuterMeasure_bind_failure_le _ _ {sw | goodSw sw} ev (δ_e : ℝ≥0∞)
    fun swapKey _ ⟨e_swap, hsw, he_sw⟩ =>
      toOuterMeasure_mkSingleEnc_bind_le (B_sm := B_sm) errLaw goodE ev δ_e hδe _
        fun a e e_sm he hsm =>
          hgood s rotKeys swapKey e_rot e_swap a e e_sm hrot he_rot hsw he_sw he hsm).trans
    (add_le_add (toOuterMeasure_mkAutKeyTable_bad_le (B_rot := B_rot) η b _ _ s swapErrLaw
      hδswap) le_rfl)

private theorem toOuterMeasure_shift_bad_le_zero {d B : ℕ}
    (errLaw : PMF (Negacyclic ℤ d)) (e_shift : Negacyclic ℤ d)
    (herr : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B : ℤ)} ≤ 0) :
    (errLaw.map (· + e_shift)).toOuterMeasure {e | ¬ ∀ l, |(e - e_shift).coeffs l| ≤ (B : ℤ)} ≤
      0 := by
  have heq : (errLaw.map (· + e_shift)).toOuterMeasure
        {e | ¬ ∀ l, |(e - e_shift).coeffs l| ≤ (B : ℤ)} =
      errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B : ℤ)} := by
    rw [PMF.toOuterMeasure_map_apply]
    congr 1
    ext e
    simp [add_sub_cancel_right]
  exact heq.trans_le herr

private theorem mkTotalSum_bgvDecrypt_eq {n m t q : ℕ} (hm : 1 ≤ m)
    (b ℓ B_ksk B_v B_sm : ℕ) (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r i, IsKSK b (s i)
      (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ r.val)) (s i))
      (rotKeys r i) (fun j => (t : ℤ) • e_rot r i j))
    (he_rot : ∀ r i j l, |(e_rot r i j).coeffs l| ≤ B_ksk)
    (swapKey : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_swap : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : ∀ i, IsKSK b (s i)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (s i))
      (swapKey i) (fun j => (t : ℤ) • e_swap i j))
    (he_swap : ∀ i j l, |(e_swap i j).coeffs l| ≤ B_ksk)
    (ct : MKCiphertext n (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m))
    (m_msg : Negacyclic (ZMod t) (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly v) (hmu : castPoly (q := t) v = m_msg)
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ B_v) (hsm : ∀ i l, |(e_sm i).coeffs l| ≤ B_sm)
    (hdec : 2 * (2 ^ m * B_v + t * ((2 ^ m - 1) * mkAutomorphNoiseBound n (2 ^ m) b ℓ B_ksk) +
      t * n * B_sm) < q) :
    let m_rs := totalSumsPoly m (m - 1) m_msg
    let ct' := mkTotalSum b ℓ rotKeys swapKey ct
    bgvDecrypt t ct' (fun i => mkPartial t ct' i (s i) (e_sm i)) =
      m_rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) m_rs := by
  let g_sw := 2 * 2 ^ m - 1
  have hodd_sw : Odd g_sw := odd_two_mul_two_pow_sub_one m
  obtain ⟨e_ks, hph_out, hbd_ks⟩ := mkTotalSum_phase_and_noise_le hm b ℓ t B_ksk 0
    (fun _ => by omega) hq_decomp s rotKeys e_rot hrot he_rot swapKey e_swap hswap he_swap ct
    (castPoly v) 0 (by simpa only [smul_zero, map_zero, add_zero] using hph) (fun _ => by simp)
  let v_rs := totalSumsPoly m (m - 1) v
  let m_rs := totalSumsPoly m (m - 1) m_msg
  exact bgvDecrypt_correct s (mkTotalSum b ℓ rotKeys swapKey ct)
    (v_rs + galoisAutomorph g_sw hodd_sw v_rs + (t : ℤ) • e_ks)
    (m_rs + galoisAutomorph g_sw hodd_sw m_rs) e_sm
    (by
      rw [hph_out, map_add, map_add, mapPoly_totalSumsPoly, mapPoly_galoisAutomorph,
        mapPoly_totalSumsPoly])
    (by
      rw [map_add, map_add, mapPoly_totalSumsPoly, hmu, mapPoly_galoisAutomorph,
        mapPoly_totalSumsPoly, hmu, castPoly_smul_self, add_zero])
    (fun l => Negacyclic.abs_add_coeffs_le
      (fun r => (SlotBatching.abs_add_swap_le (abs_totalSumsPoly_le (m - 1) hv) r).trans_eq
        (congrArg Nat.cast (by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm])))
      (BGV.abs_natSmul_coeffs_le (t := t)
        fun r => by simpa only [mkTotalSumsNoiseBound, mul_zero, zero_add] using hbd_ks r) l)
    hsm hdec

private theorem mkTotalSum_bfvDecrypt_eq {n m t q : ℕ} [NeZero t] (hm : 1 ≤ m)
    (b ℓ B_ksk B_v B_sm : ℕ) (hq_decomp : n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
    (rotKeys : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hrot : ∀ r i, IsKSK b (s i)
      (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m)) (odd_powMod_five m (2 ^ r.val)) (s i))
      (rotKeys r i) (fun j => (1 : ℤ) • e_rot r i j))
    (he_rot : ∀ r i j l, |(e_rot r i j).coeffs l| ≤ B_ksk)
    (swapKey : Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (e_swap : Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m))
    (hswap : ∀ i, IsKSK b (s i)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (s i))
      (swapKey i) (fun j => (1 : ℤ) • e_swap i j))
    (he_swap : ∀ i j l, |(e_swap i j).coeffs l| ≤ B_ksk)
    (ct : MKCiphertext n (2 ^ m) q) (m_msg : Negacyclic (ZMod t) (2 ^ m))
    (v : Negacyclic ℤ (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m))
    (hph : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m_msg + v))
    (hv : ∀ l : Fin (2 ^ m), |v.coeffs l| ≤ B_v) (hsm : ∀ i l, |(e_sm i).coeffs l| ≤ B_sm)
    (hdec : 2 * (t * (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_v m + n * B_sm) +
      (q % t) * (2 ^ m * (t - 1))) < q) :
    let m_rs := totalSumsPoly m (m - 1) m_msg
    let ct' := mkTotalSum b ℓ rotKeys swapKey ct
    bfvDecrypt t ct' (fun i => mkPartial 1 ct' i (s i) (e_sm i)) =
      m_rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) m_rs := by
  let g_sw := 2 * 2 ^ m - 1
  have hodd_sw : Odd g_sw := odd_two_mul_two_pow_sub_one m
  let m_rs_i := totalSumsPoly m (m - 1) (BFV.plainLift m_msg)
  let m_int := m_rs_i + galoisAutomorph g_sw hodd_sw m_rs_i
  obtain ⟨e_out, hph_out, hbd_out⟩ := mkTotalSum_phase_and_noise_le hm b ℓ 1 B_ksk B_v
    (fun _ => by omega) hq_decomp s rotKeys e_rot
    (by simpa only [Nat.cast_one] using hrot) he_rot swapKey e_swap
    (by simpa only [Nat.cast_one] using hswap) he_swap ct
    (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m_msg)) v
    (by simpa only [map_add, Nat.cast_one, one_smul] using hph) hv
  have hdec' := bfvDecrypt_correct_int (B_m := 2 ^ m * (t - 1))
    (B_v := mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_ksk B_v m) s
    (mkTotalSum b ℓ rotKeys swapKey ct) m_int e_out e_sm
    (by
      simp only [hph_out, ← mapPoly_totalSumsPoly, ← mapPoly_galoisAutomorph, map_add,
        Nat.cast_one, one_smul, m_int]
      rw [show totalSumsPoly m (m - 1) ((BFV.delta q t : ℤ) • BFV.plainLift m_msg) =
          (BFV.delta q t : ℤ) • m_rs_i by
        simp only [totalSumsPoly_eq_sum, m_rs_i, Finset.smul_sum, galoisAutomorph_smul],
        galoisAutomorph_smul, ← map_add, ← smul_add])
    (fun l => (SlotBatching.abs_add_swap_le
      (abs_totalSumsPoly_le (m - 1) (BFV.abs_plainLift_le m_msg)) l).trans_eq
      (congrArg Nat.cast (by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm])))
    hbd_out hsm hdec
  dsimp only
  rw [hdec', map_add, mapPoly_totalSumsPoly, mapPoly_galoisAutomorph,
    mapPoly_totalSumsPoly, BFV.castPoly_plainLift]

private theorem totalSumsPoly_add {R : Type*} [CommRing R] (m k : ℕ)
    (p₁ p₂ : Negacyclic R (2 ^ m)) :
    totalSumsPoly m k (p₁ + p₂) = totalSumsPoly m k p₁ + totalSumsPoly m k p₂ := by
  simp only [totalSumsPoly_eq_sum, map_add, Finset.sum_add_distrib]

private theorem totalSumsPoly_sub {R : Type*} [CommRing R] (m k : ℕ)
    (p₁ p₂ : Negacyclic R (2 ^ m)) :
    totalSumsPoly m k (p₁ - p₂) = totalSumsPoly m k p₁ - totalSumsPoly m k p₂ := by
  simp only [totalSumsPoly_eq_sum, map_sub, Finset.sum_sub_distrib]

private theorem totalSumsPoly_natCast {R : Type*} [CommRing R] (m k c : ℕ) :
    totalSumsPoly m k (c : Negacyclic R (2 ^ m)) = ((2 ^ k * c : ℕ) : Negacyclic R (2 ^ m)) := by
  simp only [totalSumsPoly_eq_sum, map_natCast, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]

private theorem totalSum_add_swap_one_ne_zero {m t : ℕ} (hm : 1 ≤ m) (hndvd : ¬ t ∣ 2 ^ m) :
    let δ_rs := totalSumsPoly m (m - 1) (1 : Negacyclic (ZMod t) (2 ^ m))
    δ_rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) δ_rs ≠ 0 := by
  intro δ_rs heq
  have h0 := congrArg (fun p : Negacyclic (ZMod t) (2 ^ m) => p.coeffs ⟨0, pow_pos two_pos m⟩) heq
  have hsum : δ_rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) δ_rs =
      ((2 ^ m : ℕ) : Negacyclic (ZMod t) (2 ^ m)) := by
    have h1 := totalSumsPoly_natCast (R := ZMod t) m (m - 1) 1
    rw [Nat.cast_one, mul_one] at h1
    dsimp only [δ_rs]
    rw [h1, map_natCast, ← Nat.cast_add, ← two_mul, ← pow_succ', Nat.sub_add_cancel hm]
  rw [hsum] at h0
  have hc : (((2 ^ m : ℕ) : Negacyclic (ZMod t) (2 ^ m)).coeffs ⟨0, pow_pos two_pos m⟩) =
      ((2 ^ m : ℕ) : ZMod t) := by
    rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul (ZMod t), Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, show (1 : Negacyclic (ZMod t) (2 ^ m)).coeffs ⟨0, pow_pos two_pos m⟩ = 1 by
        simp [Negacyclic.coeffs_one], mul_one]
  rw [hc, Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.natCast_eq_zero_iff] at h0
  exact hndvd h0

/-! ### 2. Multi-Key BGV Total-Sum Decoding-Error Games -/

/-- Probabilistic 1-round smudged decoding-error `Game` for multi-key BGV `mkTotalSum`:
short-circuits to `PMF.pure false` when `m = 0 ∨ n = 0 ∨ t ≤ 1`; otherwise samples secrets `s`,
`m - 1` power-of-two rotation keys (`mkTotalSumsRotKeysLaw`), a conjugation swap key
(`mkAutKeysLaw`), uniform masks `a`, input error `e`, and `n` smudging polynomials, and tests
whether `bgvDecrypt` fails to recover the total-sum target polynomial
`m_rs + τ_{2 * 2 ^ m - 1}(m_rs)`. -/
@[expose] noncomputable def mkTotalSumBGVDecodeErrorGame {n m t q ℓ : ℕ} [NeZero q] (b B_sm : ℕ)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (m_in : Negacyclic (ZMod t) (2 ^ m)) : Game :=
  if m = 0 ∨ n = 0 ∨ t ≤ 1 then _root_.PMF.pure false
  else
    let m_rs := totalSumsPoly m (m - 1) m_in
    let m_tot := m_rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) m_rs
    secretLaw.bind fun s =>
      (mkTotalSumsRotKeysLaw t b s rotErrLaw).bind fun rotKeys =>
        (mkAutKeysLaw t b (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s swapErrLaw).bind
          fun swapKey =>
            (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
              errLaw.bind fun e =>
                (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
                  let ct : MKCiphertext n (2 ^ m) q :=
                    ⟨a, (∑ i, a i * s i) + castPoly (centerLiftPoly m_in + (t : ℤ) • e)⟩
                  let ct' := mkTotalSum b ℓ rotKeys swapKey ct
                  _root_.PMF.pure (decide
                    (bgvDecrypt t ct' (fun i => mkPartial t ct' i (s i) (e_sm i)) ≠ m_tot))

/-- Guarded tail union bound for `mkTotalSumBGVDecodeErrorGame`: charges `(m - 1) * δ_rot` only
when `2 ≤ m ∧ n ≠ 0 ∧ ℓ ≠ 0`, `δ_swap` only when `m ≠ 0 ∧ n ≠ 0 ∧ ℓ ≠ 0`, and `δ_e` only when
`m ≠ 0 ∧ n ≠ 0`, leaving `secretLaw` unconstrained. -/
theorem succProbability_mkTotalSumBGVDecodeErrorGame_le
    {n m t q ℓ b B_rot B_e B_sm : ℕ} [NeZero q]
    (hq_decomp : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (m_in : Negacyclic (ZMod t) (2 ^ m))
    (hbudget : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 →
      2 * (2 ^ m * (t / 2 + t * B_e) +
        t * ((2 ^ m - 1) * mkAutomorphNoiseBound n (2 ^ m) b ℓ B_rot) + t * n * B_sm) < q)
    {δ_rot δ_swap δ_e : ℝ≥0}
    (hδrot : 2 ≤ m → n ≠ 0 → ¬ t ≤ 1 → ℓ ≠ 0 → ∀ r,
      (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ δ_rot)
    (hδswap : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 → ℓ ≠ 0 →
      swapErrLaw.toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ δ_swap)
    (hδe : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 →
      errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e) :
    (mkTotalSumBGVDecodeErrorGame b B_sm secretLaw rotErrLaw swapErrLaw errLaw
      m_in).succProbability ≤
      if m = 0 ∨ n = 0 ∨ t ≤ 1 then 0 else
        (if 2 ≤ m ∧ ℓ ≠ 0 then ((m - 1 : ℕ) : ℝ≥0) * δ_rot else 0) +
        (if ℓ ≠ 0 then δ_swap else 0) + δ_e := by
  by_cases htriv : m = 0 ∨ n = 0 ∨ t ≤ 1
  · simp [mkTotalSumBGVDecodeErrorGame, htriv, Game.succProbability_pure_false]
  push Not at htriv
  obtain ⟨hm0, hn0, ht2⟩ := htriv
  have ht2' : ¬ t ≤ 1 := Nat.not_le_of_lt ht2
  have : NeZero t := ⟨by omega⟩
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  simp only [mkTotalSumBGVDecodeErrorGame, hm0, hn0, ht2', or_self, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  refine (toOuterMeasure_mkTotalSum_withSwap_le (B_rot := B_rot) (B_sm := B_sm) t secretLaw
    rotErrLaw swapErrLaw errLaw (fun e => ∀ l, |e.coeffs l| ≤ (B_e : ℤ)) {true} δ_rot δ_swap δ_e
    (fun h2 hn' => hδrot h2 hn' ht2') (fun hn' => hδswap hm0 hn' ht2') (hδe hm0 hn0 ht2') _
    fun s rotKeys swapKey e_rot e_swap a e e_sm hrot he_rot hsw he_sw he hsm => ?_).trans_eq ?_
  · simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
    exact mkTotalSum_bgvDecrypt_eq hm b ℓ B_rot (t / 2 + t * B_e) B_sm
      (fun _ => hq_decomp hm0 hn0 ht2') s rotKeys e_rot hrot he_rot swapKey e_swap hsw he_sw
      ⟨a, (∑ i, a i * s i) + castPoly (centerLiftPoly m_in + (t : ℤ) • e)⟩
      (centerLiftPoly m_in + (t : ℤ) • e) m_in e_sm (by simp [MKCiphertext.phase])
      (by rw [map_add, castPoly_centerLiftPoly,
            show castPoly (q := t) ((t : ℤ) • e) = 0 from castPoly_smul_self e, add_zero])
      (BGV.abs_encrypt_phase_le m_in he) hsm (hbudget hm0 hn0 ht2')
  · congr 1
    by_cases hℓ : ℓ = 0
    · simp [hℓ]
    · by_cases h2 : 2 ≤ m
      · have hne : m - 1 ≠ 0 := by omega
        simp [hn0, hℓ, h2, hne]
      · have heq : m - 1 = 0 := by omega
        simp [hn0, hℓ, h2, heq]

/-- Sub-Gaussian exponential tail corollary for `mkTotalSumBGVDecodeErrorGame`: requires no
positivity guards on `σ_rot, σ_swap, σ_e : ℝ≥0`. -/
theorem succProbability_mkTotalSumBGVDecodeErrorGame_le_of_subgaussian
    {n m t q ℓ b B_rot B_e B_sm : ℕ} [NeZero q]
    {Ω_rot Ω_swap Ω_e : Type*} [Finite Ω_rot] [Finite Ω_swap] [Finite Ω_e]
    [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    [MeasurableSpace Ω_swap] [MeasurableSingletonClass Ω_swap]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    (hq_decomp : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (val_rot : Ω_rot → ℤ)
    (μ_rot : Fin (m - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_rot) (σ_rot : ℝ≥0)
    (hsub_rot : 2 ≤ m → n ≠ 0 → ¬ t ≤ 1 → ℓ ≠ 0 → ∀ r ikl,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot r ikl).toMeasure)
    (val_swap : Ω_swap → ℤ) (μ_swap : (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_swap) (σ_swap : ℝ≥0)
    (hsub_swap : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 → ℓ ≠ 0 → ∀ ikl,
      HasSubgaussianMGF (fun x => (val_swap x : ℝ)) (σ_swap ^ 2) (μ_swap ikl).toMeasure)
    (val_e : Ω_e → ℤ) (μ_e : Fin (2 ^ m) → PMF Ω_e) (σ_e : ℝ≥0)
    (hsub_e : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 → ∀ l,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (m_in : Negacyclic (ZMod t) (2 ^ m))
    (hbudget : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 →
      2 * (2 ^ m * (t / 2 + t * B_e) +
        t * ((2 ^ m - 1) * mkAutomorphNoiseBound n (2 ^ m) b ℓ B_rot) + t * n * B_sm) < q) :
    let tail (c : ℕ) (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal ((c : ℝ) * (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (mkTotalSumBGVDecodeErrorGame b B_sm secretLaw
      (fun r => (Probability.PMF.pi (μ_rot r)).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_rot (ω ((i, k), l)))
      ((Probability.PMF.pi μ_swap).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_swap (ω ((i, k), l)))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l))
      m_in).succProbability ≤
      if m = 0 ∨ n = 0 ∨ t ≤ 1 then 0 else
        (if 2 ≤ m ∧ ℓ ≠ 0 then ((m - 1 : ℕ) : ℝ≥0) * tail (n * ℓ * 2 ^ m) B_rot σ_rot else 0) +
        (if ℓ ≠ 0 then tail (n * ℓ * 2 ^ m) B_rot σ_swap else 0) +
        tail (2 ^ m) B_e σ_e :=
  succProbability_mkTotalSumBGVDecodeErrorGame_le hq_decomp secretLaw _ _ _ m_in hbudget
    (fun h2 hn0 ht2 hℓ0 r => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_rot r) val_rot σ_rot B_rot
          (hsub_rot h2 hn0 ht2 hℓ0 r))
    (fun hm0 hn0 ht2 hℓ0 => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le μ_swap val_swap σ_swap B_rot
          (hsub_swap hm0 hn0 ht2 hℓ0))
    (fun hm0 hn0 ht2 =>
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hm0 hn0 ht2))

/-- Exact `= 1` overflow-shift sharpness for `mkTotalSumBGVDecodeErrorGame`: shifting `errLaw` by
`((q / t : ℕ) : ℤ) • 1` when `¬ t ∣ 2 ^ m * q` shifts the total-sum polynomial by
`-((2 ^ m * q : ℕ) : ZMod t) • 1 ≠ 0`, forcing failure probability `1`. -/
theorem succProbability_mkTotalSumBGVDecodeErrorGame_shift_eq_one
    {n m t q ℓ b B_rot B_e B_sm : ℕ} [NeZero q] (hm : 1 ≤ m) (hn : n ≠ 0)
    (hdvd : ¬ t ∣ 2 ^ m * q) (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (m_in : Negacyclic (ZMod t) (2 ^ m))
    (hbudget : 2 * (2 ^ m * (t / 2 + t * B_e + q % t) +
      t * ((2 ^ m - 1) * mkAutomorphNoiseBound n (2 ^ m) b ℓ B_rot) + t * n * B_sm) < q)
    (hδrot : 2 ≤ m → ℓ ≠ 0 → ∀ r,
      (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ 0)
    (hδswap : ℓ ≠ 0 →
      swapErrLaw.toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ 0)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ (2 ^ m) := ((q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ (2 ^ m))
    (mkTotalSumBGVDecodeErrorGame b B_sm secretLaw rotErrLaw swapErrLaw
      (errLaw.map (· + e_shift)) m_in).succProbability = 1 := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have ht0 : t ≠ 0 := fun h0 => by
    subst h0
    simp only [Nat.mod_zero, Nat.zero_div, zero_mul, add_zero] at hbudget
    rw [zero_add] at hbudget
    have hq_le : q ≤ 2 ^ m * q := Nat.le_mul_of_pos_left q (pow_pos two_pos m)
    omega
  have ht1 : t ≠ 1 := fun h1 => hdvd (h1 ▸ one_dvd _)
  have ht2 : ¬ t ≤ 1 := by omega
  have : NeZero t := ⟨ht0⟩
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simp only [mkTotalSumBGVDecodeErrorGame, hm0, hn, ht2, or_self, ↓reduceIte]
  refine (toOuterMeasure_mkTotalSum_withSwap_le (B_rot := B_rot) (B_sm := B_sm) t secretLaw
    rotErrLaw swapErrLaw (errLaw.map (· + e_shift))
    (fun e => ∀ l, |(e - e_shift).coeffs l| ≤ (B_e : ℤ)) {false} 0 0 0
    (fun h2 _ hℓ => hδrot h2 hℓ) (fun _ hℓ => hδswap hℓ)
    (toOuterMeasure_shift_bad_le_zero errLaw e_shift hδe) _
    fun s rotKeys swapKey e_rot e_swap a e e_sm hrot he_rot hsw he_sw he hsm => ?_).trans_eq
    (by simp)
  obtain ⟨hph0, hmv, hvb⟩ := BGV.phase_encrypt_add_shift (0 : Negacyclic (ZMod q) (2 ^ m)) 0
    (e - e_shift) 1 he Negacyclic.abs_one_coeffs_le m_in
  have hdec := mkTotalSum_bgvDecrypt_eq hm b ℓ B_rot (t / 2 + t * B_e + q % t) B_sm
    (fun _ => hq_decomp) s rotKeys e_rot hrot he_rot swapKey e_swap hsw he_sw
    ⟨a, (∑ i, a i * s i) + castPoly (centerLiftPoly m_in + (t : ℤ) • e)⟩
    _ (m_in - (q : ZMod t) • castPoly 1) e_sm
    (by
      rw [MKCiphertext.phase]
      dsimp only
      rw [add_sub_cancel_left,
        show e = (e - e_shift) + ((q / t : ℕ) : ℤ) • 1 from (sub_add_cancel e e_shift).symm]
      simpa only [e_shift, add_sub_cancel_right] using
        (BGV.phase_encrypt t (0 : Negacyclic (ZMod q) (2 ^ m)) 0
          ((e - e_shift) + ((q / t : ℕ) : ℤ) • 1) m_in).symm.trans hph0)
    hmv hvb hsm hbudget
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  intro heq
  rw [hdec] at heq
  have hq1 : (q : ZMod t) • castPoly (q := t) (1 : Negacyclic ℤ (2 ^ m)) =
      ((q : ℕ) : Negacyclic (ZMod t) (2 ^ m)) := by
    rw [map_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
  have h2m : 2 ^ (m - 1) * q + 2 ^ (m - 1) * q = 2 ^ m * q := by
    rw [← two_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
  rw [hq1, totalSumsPoly_sub, totalSumsPoly_natCast, map_sub, map_natCast, sub_add_sub_comm,
    ← Nat.cast_add, h2m, ← nsmul_one, ← Nat.cast_smul_eq_nsmul (ZMod t)] at heq
  exact BGV.sub_natSmul_ne_self_of_not_dvd _ 1 ⟨0, pow_pos two_pos m⟩
    (by simp [Negacyclic.coeffs_one]) hdvd heq

/-! ### 3. Multi-Key BFV Total-Sum Decoding-Error Games -/

/-- Probabilistic 1-round smudged decoding-error `Game` for multi-key BFV `mkTotalSum`:
short-circuits to `PMF.pure false` when `m = 0 ∨ n = 0 ∨ t ≤ 1`; otherwise samples secrets `s`,
`m - 1` power-of-two rotation keys (`mkTotalSumsRotKeysLaw`), a conjugation swap key
(`mkAutKeysLaw`), uniform masks `a`, input error `e`, and `n` smudging polynomials, and tests
whether `bfvDecrypt` fails to recover `m_rs + τ_{2 * 2 ^ m - 1}(m_rs)`. -/
@[expose] noncomputable def mkTotalSumBFVDecodeErrorGame {n m t q ℓ : ℕ} [NeZero q] (b B_sm : ℕ)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (m_in : Negacyclic (ZMod t) (2 ^ m)) : Game :=
  if m = 0 ∨ n = 0 ∨ t ≤ 1 then _root_.PMF.pure false
  else
    let m_rs := totalSumsPoly m (m - 1) m_in
    let m_tot := m_rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) m_rs
    secretLaw.bind fun s =>
      (mkTotalSumsRotKeysLaw 1 b s rotErrLaw).bind fun rotKeys =>
        (mkAutKeysLaw 1 b (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s swapErrLaw).bind
          fun swapKey =>
            (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
              errLaw.bind fun e =>
                (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
                  let ct : MKCiphertext n (2 ^ m) q :=
                    ⟨a, (∑ i, a i * s i) + castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m_in + e)⟩
                  let ct' := mkTotalSum b ℓ rotKeys swapKey ct
                  _root_.PMF.pure (decide
                    (bfvDecrypt t ct' (fun i => mkPartial 1 ct' i (s i) (e_sm i)) ≠ m_tot))

/-- Guarded tail union bound for `mkTotalSumBFVDecodeErrorGame`: charges `(m - 1) * δ_rot` only
when `2 ≤ m ∧ n ≠ 0 ∧ ℓ ≠ 0`, `δ_swap` only when `m ≠ 0 ∧ n ≠ 0 ∧ ℓ ≠ 0`, and `δ_e` only when
`m ≠ 0 ∧ n ≠ 0`, leaving `secretLaw` unconstrained. -/
theorem succProbability_mkTotalSumBFVDecodeErrorGame_le
    {n m t q ℓ b B_rot B_e B_sm : ℕ} [NeZero q]
    (hq_decomp : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (m_in : Negacyclic (ZMod t) (2 ^ m))
    (hbudget : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 →
      2 * (t * (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_rot B_e m + n * B_sm) +
        (q % t) * (2 ^ m * (t - 1))) < q)
    {δ_rot δ_swap δ_e : ℝ≥0}
    (hδrot : 2 ≤ m → n ≠ 0 → ¬ t ≤ 1 → ℓ ≠ 0 → ∀ r,
      (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ δ_rot)
    (hδswap : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 → ℓ ≠ 0 →
      swapErrLaw.toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ δ_swap)
    (hδe : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 →
      errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e) :
    (mkTotalSumBFVDecodeErrorGame b B_sm secretLaw rotErrLaw swapErrLaw errLaw
      m_in).succProbability ≤
      if m = 0 ∨ n = 0 ∨ t ≤ 1 then 0 else
        (if 2 ≤ m ∧ ℓ ≠ 0 then ((m - 1 : ℕ) : ℝ≥0) * δ_rot else 0) +
        (if ℓ ≠ 0 then δ_swap else 0) + δ_e := by
  by_cases htriv : m = 0 ∨ n = 0 ∨ t ≤ 1
  · simp [mkTotalSumBFVDecodeErrorGame, htriv, Game.succProbability_pure_false]
  push Not at htriv
  obtain ⟨hm0, hn0, ht2⟩ := htriv
  have ht2' : ¬ t ≤ 1 := Nat.not_le_of_lt ht2
  have : NeZero t := ⟨by omega⟩
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  simp only [mkTotalSumBFVDecodeErrorGame, hm0, hn0, ht2', or_self, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  refine (toOuterMeasure_mkTotalSum_withSwap_le (B_rot := B_rot) (B_sm := B_sm) 1 secretLaw
    rotErrLaw swapErrLaw errLaw (fun e => ∀ l, |e.coeffs l| ≤ (B_e : ℤ)) {true} δ_rot δ_swap δ_e
    (fun h2 hn' => hδrot h2 hn' ht2') (fun hn' => hδswap hm0 hn' ht2') (hδe hm0 hn0 ht2') _
    fun s rotKeys swapKey e_rot e_swap a e e_sm hrot he_rot hsw he_sw he hsm => ?_).trans_eq ?_
  · simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
    exact mkTotalSum_bfvDecrypt_eq hm b ℓ B_rot B_e B_sm (fun _ => hq_decomp hm0 hn0 ht2') s
      rotKeys e_rot (by simpa only [Nat.cast_one] using hrot) he_rot swapKey e_swap
      (by simpa only [Nat.cast_one] using hsw) he_sw
      ⟨a, (∑ i, a i * s i) + castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m_in + e)⟩
      m_in e e_sm (by simp [MKCiphertext.phase]) he hsm (hbudget hm0 hn0 ht2')
  · congr 1
    by_cases hℓ : ℓ = 0
    · simp [hℓ]
    · by_cases h2 : 2 ≤ m
      · have hne : m - 1 ≠ 0 := by omega
        simp [hn0, hℓ, h2, hne]
      · have heq : m - 1 = 0 := by omega
        simp [hn0, hℓ, h2, heq]

/-- Sub-Gaussian exponential tail corollary for `mkTotalSumBFVDecodeErrorGame`: requires no
positivity guards on `σ_rot, σ_swap, σ_e : ℝ≥0`. -/
theorem succProbability_mkTotalSumBFVDecodeErrorGame_le_of_subgaussian
    {n m t q ℓ b B_rot B_e B_sm : ℕ} [NeZero q]
    {Ω_rot Ω_swap Ω_e : Type*} [Finite Ω_rot] [Finite Ω_swap] [Finite Ω_e]
    [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    [MeasurableSpace Ω_swap] [MeasurableSingletonClass Ω_swap]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    (hq_decomp : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (val_rot : Ω_rot → ℤ)
    (μ_rot : Fin (m - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_rot) (σ_rot : ℝ≥0)
    (hsub_rot : 2 ≤ m → n ≠ 0 → ¬ t ≤ 1 → ℓ ≠ 0 → ∀ r ikl,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot r ikl).toMeasure)
    (val_swap : Ω_swap → ℤ) (μ_swap : (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_swap) (σ_swap : ℝ≥0)
    (hsub_swap : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 → ℓ ≠ 0 → ∀ ikl,
      HasSubgaussianMGF (fun x => (val_swap x : ℝ)) (σ_swap ^ 2) (μ_swap ikl).toMeasure)
    (val_e : Ω_e → ℤ) (μ_e : Fin (2 ^ m) → PMF Ω_e) (σ_e : ℝ≥0)
    (hsub_e : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 → ∀ l,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (m_in : Negacyclic (ZMod t) (2 ^ m))
    (hbudget : m ≠ 0 → n ≠ 0 → ¬ t ≤ 1 →
      2 * (t * (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_rot B_e m + n * B_sm) +
        (q % t) * (2 ^ m * (t - 1))) < q) :
    let tail (c : ℕ) (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal ((c : ℝ) * (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (mkTotalSumBFVDecodeErrorGame b B_sm secretLaw
      (fun r => (Probability.PMF.pi (μ_rot r)).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_rot (ω ((i, k), l)))
      ((Probability.PMF.pi μ_swap).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_swap (ω ((i, k), l)))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l))
      m_in).succProbability ≤
      if m = 0 ∨ n = 0 ∨ t ≤ 1 then 0 else
        (if 2 ≤ m ∧ ℓ ≠ 0 then ((m - 1 : ℕ) : ℝ≥0) * tail (n * ℓ * 2 ^ m) B_rot σ_rot else 0) +
        (if ℓ ≠ 0 then tail (n * ℓ * 2 ^ m) B_rot σ_swap else 0) +
        tail (2 ^ m) B_e σ_e :=
  succProbability_mkTotalSumBFVDecodeErrorGame_le hq_decomp secretLaw _ _ _ m_in hbudget
    (fun h2 hn0 ht2 hℓ0 r => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_rot r) val_rot σ_rot B_rot
          (hsub_rot h2 hn0 ht2 hℓ0 r))
    (fun hm0 hn0 ht2 hℓ0 => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le μ_swap val_swap σ_swap B_rot
          (hsub_swap hm0 hn0 ht2 hℓ0))
    (fun hm0 hn0 ht2 =>
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hm0 hn0 ht2))

/-- Exact `= 1` overflow-shift sharpness for `mkTotalSumBFVDecodeErrorGame`: shifting `errLaw` by
`(BFV.delta q t : ℤ) • BFV.plainLift δm` where `δ_rs + τ_{2 * 2 ^ m - 1}(δ_rs) ≠ 0` (for
`δ_rs = totalSumsPoly m (m - 1) δm`) shifts the total-sum polynomial away from the target, forcing
failure probability `1`. -/
theorem succProbability_mkTotalSumBFVDecodeErrorGame_shift_eq_one
    {n m t q ℓ b B_rot B_e B_sm : ℕ} [NeZero t] [NeZero q] (hm : 1 ≤ m) (hn : n ≠ 0)
    (hq_decomp : q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (swapErrLaw : PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (m_in δm : Negacyclic (ZMod t) (2 ^ m))
    (hδ_ne :
      let δ_rs := totalSumsPoly m (m - 1) δm
      δ_rs + galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) δ_rs ≠ 0)
    (hbudget : 2 * (t * (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_rot (B_e + q % t) m + n * B_sm) +
      (q % t) * (2 ^ m * (t - 1))) < q)
    (hδrot : 2 ≤ m → ℓ ≠ 0 → ∀ r,
      (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ 0)
    (hδswap : ℓ ≠ 0 →
      swapErrLaw.toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ 0)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ 0) :
    let e_shift : Negacyclic ℤ (2 ^ m) := (BFV.delta q t : ℤ) • BFV.plainLift δm
    (mkTotalSumBFVDecodeErrorGame b B_sm secretLaw rotErrLaw swapErrLaw
      (errLaw.map (· + e_shift)) m_in).succProbability = 1 := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have ht1 : t ≠ 1 := fun h1 => by
    subst h1
    exact hδ_ne (Negacyclic.ext (funext fun _ => Subsingleton.elim _ _))
  have ht0 : t ≠ 0 := NeZero.ne t
  have ht2 : ¬ t ≤ 1 := by omega
  intro e_shift
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simp only [mkTotalSumBFVDecodeErrorGame, hm0, hn, ht2, or_self, ↓reduceIte]
  refine (toOuterMeasure_mkTotalSum_withSwap_le (B_rot := B_rot) (B_sm := B_sm) 1 secretLaw
    rotErrLaw swapErrLaw (errLaw.map (· + e_shift))
    (fun e => ∀ l, |(e - e_shift).coeffs l| ≤ (B_e : ℤ)) {false} 0 0 0
    (fun h2 _ hℓ => hδrot h2 hℓ) (fun _ hℓ => hδswap hℓ)
    (toOuterMeasure_shift_bad_le_zero errLaw e_shift hδe) _
    fun s rotKeys swapKey e_rot e_swap a e e_sm hrot he_rot hsw he_sw he hsm => ?_).trans_eq
    (by simp)
  obtain ⟨hv_ph, hv_bd⟩ := BFV.phase_encrypt_add_shift (0 : Negacyclic (ZMod q) (2 ^ m)) 0
    (e - e_shift) he m_in δm
  have hdec := mkTotalSum_bfvDecrypt_eq hm b ℓ B_rot (B_e + q % t) B_sm (fun _ => hq_decomp) s
    rotKeys e_rot (by simpa only [Nat.cast_one] using hrot) he_rot swapKey e_swap
    (by simpa only [Nat.cast_one] using hsw) he_sw
    ⟨a, (∑ i, a i * s i) + castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m_in + e)⟩
    (m_in + δm) _ e_sm
    (by
      rw [MKCiphertext.phase]
      dsimp only
      rw [add_sub_cancel_left,
        show e = (e - e_shift) + e_shift from (sub_add_cancel e e_shift).symm]
      simpa [e_shift, BFV.encrypt, Ciphertext.phase] using hv_ph)
    hv_bd hsm hbudget
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not]
  intro heq
  rw [hdec, totalSumsPoly_add, map_add, add_add_add_comm] at heq
  exact hδ_ne (add_eq_left.mp heq)

/-! ### 4. Multi-Key CKKS Total-Sum Decoding-Error Games -/

open Classical in
/-- Probabilistic 1-round smudged approximate decoding-error `Game` for multi-key CKKS
`mkTotalSumsCt`: short-circuits to `PMF.pure false` when `m = 0 ∨ n = 0`; otherwise samples secrets
`s`, `m - 1` power-of-two rotation-key tables (`mkTotalSumsRotKeysLaw`, no conjugation key),
uniform masks `a`, input error `e`, and `n` smudging polynomials, and returns `true` iff some slot
of `mkCKKSDecrypt` deviates from `∑ j', z j'` by strictly more than `ε`. -/
@[expose] noncomputable def mkTotalSumsCKKSDecodeErrorGame {n m q ℓ : ℕ} [NeZero q] (b B_sm : ℕ)
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (v_msg : Negacyclic ℤ (2 ^ m)) (Δ : ℝ)
    (z : Fin (2 ^ m / 2) → ℂ) (ε : ℝ) : Game :=
  if m = 0 ∨ n = 0 then _root_.PMF.pure false
  else
    secretLaw.bind fun s =>
      (mkTotalSumsRotKeysLaw 1 b s rotErrLaw).bind fun rotKeys =>
        (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
          errLaw.bind fun e =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
              let ct : MKCiphertext n (2 ^ m) q := ⟨a, (∑ i, a i * s i) + castPoly (v_msg + e)⟩
              let ct' := mkTotalSumsCt b ℓ rotKeys ct
              let dec := mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ ct'
                (fun i => mkPartial 1 ct' i (s i) (e_sm i))
              _root_.PMF.pure (decide (∃ j : Fin (2 ^ m / 2), ε < ‖dec j - ∑ j', z j'‖))

/-- Guarded tail union bound for `mkTotalSumsCKKSDecodeErrorGame`: charges `(m - 1) * δ_rot` only
when `2 ≤ m ∧ n ≠ 0 ∧ ℓ ≠ 0` and `δ_e` only when `m ≠ 0 ∧ n ≠ 0`, leaving `secretLaw`
unconstrained. -/
theorem succProbability_mkTotalSumsCKKSDecodeErrorGame_le
    {n m q ℓ b B_rot B_e B_sm : ℕ} [NeZero q]
    (hq_decomp : 2 ≤ m → n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (v_msg : Negacyclic ℤ (2 ^ m))
    {Δ ε_m ε : ℝ} (hΔ : m ≠ 0 → n ≠ 0 → 0 < Δ) (z : Fin (2 ^ m / 2) → ℂ)
    (hE : n ≠ 0 → ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_msg j - (Δ : ℂ) * z j‖ ≤ ε_m)
    (hnowrap : m ≠ 0 → n ≠ 0 → Δ * ‖∑ j', z j'‖ + (2 : ℝ) ^ (m - 1) * ε_m +
      (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_rot B_e (m - 1) : ℝ) + (n : ℝ) * (B_sm : ℝ) <
      (q : ℝ) / 2)
    (hε : m ≠ 0 → n ≠ 0 → mkCKKSTotalSumsErr n m b ℓ B_rot B_e B_sm ε_m Δ ≤ ε)
    {δ_rot δ_e : ℝ≥0}
    (hδrot : 2 ≤ m → n ≠ 0 → ℓ ≠ 0 → ∀ r,
      (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ δ_rot)
    (hδe : m ≠ 0 → n ≠ 0 →
      errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ δ_e) :
    (mkTotalSumsCKKSDecodeErrorGame b B_sm secretLaw rotErrLaw errLaw v_msg Δ z
      ε).succProbability ≤
      if m = 0 ∨ n = 0 then 0 else
        (if 2 ≤ m ∧ ℓ ≠ 0 then ((m - 1 : ℕ) : ℝ≥0) * δ_rot else 0) + δ_e := by
  by_cases htriv : m = 0 ∨ n = 0
  · rcases htriv with rfl | rfl <;>
      simp [mkTotalSumsCKKSDecodeErrorGame, Game.succProbability_pure_false]
  push Not at htriv
  obtain ⟨hm0, hn0⟩ := htriv
  simp only [mkTotalSumsCKKSDecodeErrorGame, hm0, hn0, or_self, ↓reduceIte]
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  refine (Probability.PMF.toOuterMeasure_bind_le secretLaw _ {true} fun s =>
    toOuterMeasure_mkTotalSumsRotKeys_bind_le (B_rot := B_rot) 1 b s rotErrLaw {true} _
      (fun hk => hδrot (by omega)) fun rotKeys ⟨e_rot, hrot, he_rot⟩ =>
        toOuterMeasure_mkSingleEnc_bind_le (B_sm := B_sm) errLaw
          (fun e => ∀ l, |e.coeffs l| ≤ (B_e : ℤ)) {true} δ_e (hδe hm0 hn0) _
          fun a e e_sm he hsm => by
            simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_exists, not_lt]
            exact fun j => (mkCKKSTotalSums_decrypt_error_le b ℓ B_rot B_e B_sm (hΔ hm0 hn0)
              (fun h1 => hq_decomp h1) s rotKeys e_rot
              (by simpa only [Nat.cast_one, one_smul] using hrot) he_rot
              ⟨a, (∑ i, a i * s i) + castPoly (v_msg + e)⟩ v_msg e z e_sm
              (by simp [MKCiphertext.phase]) he (hE hn0) hsm (hnowrap hm0 hn0) j).trans
              (hε hm0 hn0)).trans_eq ?_
  congr 1
  by_cases h2 : 2 ≤ m
  · have hne : m - 1 ≠ 0 := by omega
    by_cases hℓ : ℓ = 0 <;> simp [hn0, h2, hne, hℓ]
  · have heq : m - 1 = 0 := by omega
    simp [hn0, h2, heq]

/-- Sub-Gaussian exponential tail corollary for `mkTotalSumsCKKSDecodeErrorGame`: requires no
positivity guards on `σ_rot, σ_e : ℝ≥0`. -/
theorem succProbability_mkTotalSumsCKKSDecodeErrorGame_le_of_subgaussian
    {n m q ℓ b B_rot B_e B_sm : ℕ} [NeZero q]
    {Ω_rot Ω_e : Type*} [Finite Ω_rot] [Finite Ω_e]
    [MeasurableSpace Ω_rot] [MeasurableSingletonClass Ω_rot]
    [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    (hq_decomp : 2 ≤ m → n ≠ 0 → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (val_rot : Ω_rot → ℤ)
    (μ_rot : Fin (m - 1) → (Fin n × Fin ℓ) × Fin (2 ^ m) → PMF Ω_rot) (σ_rot : ℝ≥0)
    (hsub_rot : 2 ≤ m → n ≠ 0 → ℓ ≠ 0 → ∀ r ikl,
      HasSubgaussianMGF (fun x => (val_rot x : ℝ)) (σ_rot ^ 2) (μ_rot r ikl).toMeasure)
    (val_e : Ω_e → ℤ) (μ_e : Fin (2 ^ m) → PMF Ω_e) (σ_e : ℝ≥0)
    (hsub_e : m ≠ 0 → n ≠ 0 → ∀ l,
      HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e l).toMeasure)
    (v_msg : Negacyclic ℤ (2 ^ m)) {Δ ε_m ε : ℝ} (hΔ : m ≠ 0 → n ≠ 0 → 0 < Δ)
    (z : Fin (2 ^ m / 2) → ℂ)
    (hE : n ≠ 0 → ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_msg j - (Δ : ℂ) * z j‖ ≤ ε_m)
    (hnowrap : m ≠ 0 → n ≠ 0 → Δ * ‖∑ j', z j'‖ + (2 : ℝ) ^ (m - 1) * ε_m +
      (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_rot B_e (m - 1) : ℝ) + (n : ℝ) * (B_sm : ℝ) <
      (q : ℝ) / 2)
    (hε : m ≠ 0 → n ≠ 0 → mkCKKSTotalSumsErr n m b ℓ B_rot B_e B_sm ε_m Δ ≤ ε) :
    let tail (c : ℕ) (B : ℕ) (σ : ℝ≥0) :=
      Real.toNNReal ((c : ℝ) * (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))))
    (mkTotalSumsCKKSDecodeErrorGame b B_sm secretLaw
      (fun r => (Probability.PMF.pi (μ_rot r)).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => val_rot (ω ((i, k), l)))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun l => val_e (ω l))
      v_msg Δ z ε).succProbability ≤
      if m = 0 ∨ n = 0 then 0 else
        (if 2 ≤ m ∧ ℓ ≠ 0 then ((m - 1 : ℕ) : ℝ≥0) * tail (n * ℓ * 2 ^ m) B_rot σ_rot else 0) +
        tail (2 ^ m) B_e σ_e :=
  succProbability_mkTotalSumsCKKSDecodeErrorGame_le hq_decomp secretLaw _ _ v_msg hΔ z hE hnowrap hε
    (fun h2 hn0 hℓ0 r => by
      simpa only [Fintype.card_fin, mul_assoc] using
        RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le (μ_rot r) val_rot σ_rot B_rot
          (hsub_rot h2 hn0 hℓ0 r))
    (fun hm0 hn0 => RLWE.toOuterMeasure_polyOfCoeffLaw_le μ_e val_e σ_e B_e (hsub_e hm0 hn0))

/-- Exact `= 1` failure sharpness for `mkTotalSumsCKKSDecodeErrorGame`: shifting `errLaw` by
`e_shift` (so `v_msg + e_shift` approximates `Δ * z'` within `ε_m`) forces every supported sample
to fail whenever `ε + mkCKKSTotalSumsErr ... < ‖∑ j', z' j' - ∑ j', z j'‖`. -/
theorem succProbability_mkTotalSumsCKKSDecodeErrorGame_shift_eq_one
    {n m q ℓ b B_rot B_e B_sm : ℕ} [NeZero q] (hm : 1 ≤ m) (hn : n ≠ 0)
    (hq_decomp : 2 ≤ m → q ≤ 2 ^ (ℓ * b))
    (secretLaw : PMF (Fin n → Negacyclic (ZMod q) (2 ^ m)))
    (rotErrLaw : Fin (m - 1) → PMF (Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m)))
    (errLaw : PMF (Negacyclic ℤ (2 ^ m))) (v_msg e_shift : Negacyclic ℤ (2 ^ m))
    {Δ ε_m ε : ℝ} (hΔ : 0 < Δ) (z z' : Fin (2 ^ m / 2) → ℂ)
    (hE' : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (v_msg + e_shift) j - (Δ : ℂ) * z' j‖ ≤ ε_m)
    (hnowrap : Δ * ‖∑ j', z' j'‖ + (2 : ℝ) ^ (m - 1) * ε_m +
      (mkTotalSumsNoiseBound n (2 ^ m) b ℓ B_rot B_e (m - 1) : ℝ) + (n : ℝ) * (B_sm : ℝ) <
      (q : ℝ) / 2)
    (hshift : ε + mkCKKSTotalSumsErr n m b ℓ B_rot B_e B_sm ε_m Δ <
      ‖(∑ j', z' j') - ∑ j', z j'‖)
    (hδrot : 2 ≤ m → ℓ ≠ 0 → ∀ r,
      (rotErrLaw r).toOuterMeasure {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (B_rot : ℤ)} ≤ 0)
    (hδe : errLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (B_e : ℤ)} ≤ 0) :
    (mkTotalSumsCKKSDecodeErrorGame b B_sm secretLaw rotErrLaw
      (errLaw.map (· + e_shift)) v_msg Δ z ε).succProbability = 1 := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simp only [mkTotalSumsCKKSDecodeErrorGame, hm0, hn, or_self, ↓reduceIte]
  let pred (s : Fin n → Negacyclic (ZMod q) (2 ^ m))
      (rotKeys : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
      (a : Fin n → Negacyclic (ZMod q) (2 ^ m)) (e : Negacyclic ℤ (2 ^ m))
      (e_sm : Fin n → Negacyclic ℤ (2 ^ m)) : Bool :=
    let ct : MKCiphertext n (2 ^ m) q := ⟨a, (∑ i, a i * s i) + castPoly (v_msg + e)⟩
    let ct' := mkTotalSumsCt b ℓ rotKeys ct
    let dec := mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ ct'
      (fun i => mkPartial 1 ct' i (s i) (e_sm i))
    decide (∃ j : Fin (2 ^ m / 2), ε < ‖dec j - ∑ j', z j'‖)
  let errS : PMF (Negacyclic ℤ (2 ^ m)) := errLaw.map (· + e_shift)
  let goodE (e : Negacyclic ℤ (2 ^ m)) : Prop := ∀ l, |(e - e_shift).coeffs l| ≤ (B_e : ℤ)
  have hδe' : errS.toOuterMeasure {e | ¬ goodE e} ≤ ((0 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_zero]
    exact toOuterMeasure_shift_bad_le_zero errLaw e_shift hδe
  have hstep : ∀ s : Fin n → Negacyclic (ZMod q) (2 ^ m),
      ((mkTotalSumsRotKeysLaw 1 b s rotErrLaw).bind fun rotKeys =>
        (Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
          errS.bind fun e =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
              _root_.PMF.pure (pred s rotKeys a e e_sm)).toOuterMeasure {false} ≤ 0 := fun s => by
    have hinner : ∀ rotKeys, (∃ e_rot : Fin (m - 1) → Fin n → Fin ℓ → Negacyclic ℤ (2 ^ m),
        (∀ r i, IsKSK b (s i) (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ m))
          (odd_powMod_five m (2 ^ r.val)) (s i)) (rotKeys r i) (fun j => (1 : ℤ) • e_rot r i j)) ∧
        ∀ r i j l, |(e_rot r i j).coeffs l| ≤ (B_rot : ℤ)) →
        ((Probability.PMF.uniformOfFintype (Fin n → Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
          errS.bind fun e =>
            (Probability.PMF.iid (ThresholdFHE.polyUniformPMF (2 ^ m) B_sm) n).bind fun e_sm =>
              _root_.PMF.pure (pred s rotKeys a e e_sm)).toOuterMeasure {false} ≤
          ((0 : ℝ≥0) : ℝ≥0∞) := fun rotKeys ⟨e_rot, hrot, he_rot⟩ =>
      toOuterMeasure_mkSingleEnc_bind_le (n := n) (d := 2 ^ m) (q := q) (B_sm := B_sm)
        errS goodE {false} 0 hδe' (pred s rotKeys)
        fun a e e_sm he hsm => by
          let j0 : Fin (2 ^ m / 2) := ⟨0, halfDim_pos hm⟩
          let ct : MKCiphertext n (2 ^ m) q := ⟨a, (∑ i, a i * s i) + castPoly (v_msg + e)⟩
          let ct' := mkTotalSumsCt b ℓ rotKeys ct
          let dec := mkCKKSDecrypt (pow_ne_zero m two_ne_zero) Δ ct'
            (fun i => mkPartial 1 ct' i (s i) (e_sm i)) j0
          have hdec : ‖dec - ∑ j', z' j'‖ ≤
              mkCKKSTotalSumsErr n m b ℓ B_rot B_e B_sm ε_m Δ :=
            mkCKKSTotalSums_decrypt_error_le b ℓ B_rot B_e B_sm hΔ
              (fun h1 _ => hq_decomp h1) s rotKeys e_rot
              (by simpa only [Nat.cast_one, one_smul] using hrot) he_rot
              ct (v_msg + e_shift) (e - e_shift) z' e_sm
              (by simp [ct, MKCiphertext.phase, add_add_sub_cancel]) he hE' hsm hnowrap j0
          have hgt : ε < ‖dec - ∑ j', z j'‖ := CKKS.norm_sub_triangle_of_lt hdec hshift
          exact fun hf => (decide_eq_false_iff_not.mp (Set.mem_singleton_iff.mp hf)) ⟨j0, hgt⟩
    exact (toOuterMeasure_mkTotalSumsRotKeys_bind_le (B_rot := B_rot) 1 b s rotErrLaw {false} _
      (fun hk _ hℓ => hδrot (by omega) hℓ) (by simpa only [Nat.cast_one] using hinner)).trans_eq
      (by simp only [mul_zero, ite_self, add_zero, ENNReal.coe_zero])
  exact Probability.PMF.toOuterMeasure_bind_le secretLaw _ {false} hstep

/-! ### 5. Concrete Non-Degenerate and Boundary Witnesses -/

private def witTsCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem witTsCoin_poly_tail_zero {d : ℕ} :
    ((Probability.PMF.pi fun _ : Fin d => Probability.PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun l => witTsCoin (ω l)).toOuterMeasure
        {e | ¬ ∀ l, |e.coeffs l| ≤ (1 : ℤ)} ≤ 0 :=
  ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
    obtain ⟨ω, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp he
    exact fun l => by cases h : ω l <;> simp [witTsCoin, h]

private theorem witTsCoin_mat_tail_zero {n ℓ d : ℕ} :
    ((Probability.PMF.pi fun _ : (Fin n × Fin ℓ) × Fin d =>
        Probability.PMF.uniformOfFintype Bool).map
      fun ω i k => Negacyclic.ofCoeffs fun l => witTsCoin (ω ((i, k), l))).toOuterMeasure
        {e | ¬ ∀ i j l, |(e i j).coeffs l| ≤ (1 : ℤ)} ≤ 0 :=
  ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
    obtain ⟨ω, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp he
    exact fun i j l => by cases h : ω ((i, j), l) <;> simp [witTsCoin, h]

private theorem witTs_tail_lt_one {k c d : ℕ} (h : 2 * ((k + 1) * c + d) < 2 ^ 18) :
    let tail (a : ℕ) := Real.toNNReal ((a : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))
    ((k : ℝ≥0) * tail c) + tail c + tail d < 1 := by
  have hinv : Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 18 := by
    rw [NNReal.coe_one]
    exact Real.exp_le_half_pow 18 (by norm_num)
  have hsum_r : ((k : ℝ) * c + c + d) * (2 * (1 / 2 : ℝ) ^ 18) < 1 := by
    have hr : (2 : ℝ) * (((k : ℝ) + 1) * c + d) < (2 : ℝ) ^ 18 := by exact_mod_cast h
    norm_num at hr ⊢
    linarith
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one] at hinv ⊢
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2))
    (Nat.cast_nonneg c)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2))
    (Nat.cast_nonneg d)
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

-- W1a: Non-degenerate `n = 2, m = 3, d = 8, t = 17, q = 2 ^ 30, b = 1, ℓ = 30`, fair `±1`
-- Rademacher coins (`σ = 1, B = 5`): `< 1` sub-Gaussian tail for BGV and BFV `mkTotalSum`.
private example :
    let q : ℕ := 2 ^ 30
    let sLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod q) (2 ^ 3))
    let rLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 30) × Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => witTsCoin (ω ((i, k), l))
    let eLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witTsCoin (ω l)
    let mIn : Negacyclic (ZMod 17) (2 ^ 3) := Negacyclic.ofCoeffs ![1, 2, 0, 3, 4, 1, 2, 1]
    (mkTotalSumBGVDecodeErrorGame (q := q) 1 1 sLaw (fun _ => rLaw) rLaw eLaw mIn).succProbability
      < 1 ∧
    (mkTotalSumBFVDecodeErrorGame (q := q) 1 1 sLaw (fun _ => rLaw) rLaw eLaw mIn).succProbability
      < 1 := by
  intro q sLaw rLaw eLaw mIn
  have hlt := witTs_tail_lt_one (k := 2) (c := 2 * 30 * 2 ^ 3) (d := 2 ^ 3) (by decide)
  have hbgv := succProbability_mkTotalSumBGVDecodeErrorGame_le_of_subgaussian
    (n := 2) (m := 3) (t := 17) (q := q) (ℓ := 30) (b := 1) (B_rot := 5) (B_e := 5) (B_sm := 1)
    (fun _ _ _ => by decide) sLaw witTsCoin (fun _ _ => Probability.PMF.uniformOfFintype Bool)
    1 (fun _ _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witTsCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witTsCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) mIn
    (fun _ _ _ => by norm_num [mkAutomorphNoiseBound, q])
  have hbfv := succProbability_mkTotalSumBFVDecodeErrorGame_le_of_subgaussian
    (n := 2) (m := 3) (t := 17) (q := q) (ℓ := 30) (b := 1) (B_rot := 5) (B_e := 5) (B_sm := 1)
    (fun _ _ _ => by decide) sLaw witTsCoin (fun _ _ => Probability.PMF.uniformOfFintype Bool)
    1 (fun _ _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witTsCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witTsCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) mIn
    (fun _ _ _ => by norm_num [mkTotalSumsNoiseBound, mkAutomorphNoiseBound, q])
  exact ⟨lt_of_le_of_lt (by
      simpa only [(show ¬ ((3 : ℕ) = 0 ∨ (2 : ℕ) = 0 ∨ (17 : ℕ) ≤ 1) by decide),
        (show 2 ≤ (3 : ℕ) by decide), (show (30 : ℕ) ≠ 0 by decide),
        (show (3 - 1 : ℕ) = 2 by decide), true_and, ne_eq, not_false_eq_true, ↓reduceIte] using
        hbgv) hlt,
    lt_of_le_of_lt (by
      simpa only [(show ¬ ((3 : ℕ) = 0 ∨ (2 : ℕ) = 0 ∨ (17 : ℕ) ≤ 1) by decide),
        (show 2 ≤ (3 : ℕ) by decide), (show (30 : ℕ) ≠ 0 by decide),
        (show (3 - 1 : ℕ) = 2 by decide), true_and, ne_eq, not_false_eq_true, ↓reduceIte] using
        hbfv) hlt⟩

-- W1b: Exact `= 1` overflow-shift failure for BOTH BGV and BFV `mkTotalSum` at `n = 2, m = 3`,
-- `d = 8, t = 17, q = 2 ^ 30, b = 1, ℓ = 30`, fair `±1` Rademacher coins.
private example :
    let q : ℕ := 2 ^ 30
    let sLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod q) (2 ^ 3))
    let rLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 30) × Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => witTsCoin (ω ((i, k), l))
    let eLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witTsCoin (ω l)
    let mIn : Negacyclic (ZMod 17) (2 ^ 3) := Negacyclic.ofCoeffs ![1, 2, 0, 3, 4, 1, 2, 1]
    let eBGV : Negacyclic ℤ (2 ^ 3) := ((q / 17 : ℕ) : ℤ) • 1
    let eBFV : Negacyclic ℤ (2 ^ 3) :=
      (BFV.delta q 17 : ℤ) • BFV.plainLift (1 : Negacyclic (ZMod 17) (2 ^ 3))
    (mkTotalSumBGVDecodeErrorGame (q := q) 1 1 sLaw (fun _ => rLaw) rLaw
      (eLaw.map (· + eBGV)) mIn).succProbability = 1 ∧
    (mkTotalSumBFVDecodeErrorGame (q := q) 1 1 sLaw (fun _ => rLaw) rLaw
      (eLaw.map (· + eBFV)) mIn).succProbability = 1 := by
  intro q sLaw rLaw eLaw mIn eBGV eBFV
  exact ⟨succProbability_mkTotalSumBGVDecodeErrorGame_shift_eq_one
      (n := 2) (m := 3) (t := 17) (q := q) (ℓ := 30) (b := 1) (B_rot := 1) (B_e := 1) (B_sm := 1)
      (by decide) (by decide) (by decide) (by decide) sLaw (fun _ => rLaw) rLaw eLaw mIn
      (by norm_num [mkAutomorphNoiseBound, q]) (fun _ _ _ => witTsCoin_mat_tail_zero)
      (fun _ => witTsCoin_mat_tail_zero) witTsCoin_poly_tail_zero,
    succProbability_mkTotalSumBFVDecodeErrorGame_shift_eq_one
      (n := 2) (m := 3) (t := 17) (q := q) (ℓ := 30) (b := 1) (B_rot := 1) (B_e := 1) (B_sm := 1)
      (by decide) (by decide) (by decide) sLaw (fun _ => rLaw) rLaw eLaw mIn 1
      (totalSum_add_swap_one_ne_zero (by decide) (by decide))
      (by norm_num [mkTotalSumsNoiseBound, mkAutomorphNoiseBound, q])
      (fun _ _ _ => witTsCoin_mat_tail_zero) (fun _ => witTsCoin_mat_tail_zero)
      witTsCoin_poly_tail_zero⟩

-- W1c: Non-degenerate `n = 2, m = 3, d = 8, q = 2 ^ 40, b = 1, ℓ = 40, Δ = 2 ^ 25`, fair `±1`
-- Rademacher coins (`σ = 1`): `< 1` sub-Gaussian tail AND exact `= 1` shift failure for CKKS.
private example :
    let q : ℕ := 2 ^ 40
    let Δ : ℝ := 2 ^ 25
    let z : Fin 4 → ℂ := ![3, -1, 2, 1]
    let zShift : Fin 4 → ℂ := ![1, 0, 0, 0]
    let vMsg := encode (m := 3) (by decide) Δ z
    let eShift := encode (m := 3) (by decide) Δ zShift
    let sLaw := Probability.PMF.uniformOfFintype (Fin 2 → Negacyclic (ZMod q) (2 ^ 3))
    let rLaw := (Probability.PMF.pi fun _ : (Fin 2 × Fin 40) × Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω i k =>
        Negacyclic.ofCoeffs fun l => witTsCoin (ω ((i, k), l))
    let eLaw := (Probability.PMF.pi fun _ : Fin (2 ^ 3) =>
      Probability.PMF.uniformOfFintype Bool).map fun ω =>
        Negacyclic.ofCoeffs fun l => witTsCoin (ω l)
    (mkTotalSumsCKKSDecodeErrorGame (q := q) 1 1 sLaw (fun _ => rLaw) eLaw vMsg Δ z
      (1 / 100)).succProbability < 1 ∧
    (mkTotalSumsCKKSDecodeErrorGame (q := q) 1 1 sLaw (fun _ => rLaw) (eLaw.map (· + eShift))
      vMsg Δ z (1 / 100)).succProbability = 1 := by
  intro q Δ z zShift vMsg eShift sLaw rLaw eLaw
  let z' : Fin 4 → ℂ := ![4, -1, 2, 1]
  have hE j : ‖embedInt (pow_ne_zero 3 two_ne_zero) vMsg j - (Δ : ℂ) * z j‖ ≤ 4 :=
    (norm_embedInt_encode_sub_le (m := 3) (by decide) Δ z j).trans (by norm_num)
  have hE' j : ‖embedInt (pow_ne_zero 3 two_ne_zero) (vMsg + eShift) j - (Δ : ℂ) * z' j‖ ≤ 8 := by
    have hsp : z' j = z j + zShift j := by
      fin_cases j <;> simp [z, zShift, z']
      norm_num
    have h2 := (norm_embedInt_encode_sub_le (m := 3) (by decide) Δ zShift j).trans
      (by norm_num : _ ≤ (4 : ℝ))
    rw [map_add, Pi.add_apply, hsp, mul_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add (hE j) h2).trans_eq (by norm_num))
  have hsz : ‖∑ j' : Fin 4, z j'‖ = 5 := by
    norm_num [Fin.sum_univ_four, z]
  have hsz' : ‖∑ j' : Fin 4, z' j'‖ = 6 := by
    norm_num [Fin.sum_univ_four, z']
  have hsep : ‖(∑ j' : Fin 4, z' j') - ∑ j' : Fin 4, z j'‖ = 1 := by
    norm_num [Fin.sum_univ_four, z, z']
  have hle := succProbability_mkTotalSumsCKKSDecodeErrorGame_le_of_subgaussian
    (n := 2) (m := 3) (q := q) (ℓ := 40) (b := 1) (B_rot := 5) (B_e := 5) (B_sm := 1)
    (fun _ _ => by decide) sLaw witTsCoin (fun _ _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witTsCoin (fun _ => Probability.PMF.uniformOfFintype Bool) 1
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) vMsg (Δ := Δ) (ε_m := 4)
    (ε := 1 / 100) (fun _ _ => by norm_num [Δ]) z (fun _ => hE)
    (fun _ _ => by
      change Δ * ‖∑ j' : Fin 4, z j'‖ + _ + _ + _ < _
      rw [hsz]
      norm_num [Δ, mkTotalSumsNoiseBound, mkAutomorphNoiseBound, q])
    (fun _ _ => by norm_num [Δ, mkCKKSTotalSumsErr, mkTotalSumsNoiseBound, mkAutomorphNoiseBound])
  have hlt_full := witTs_tail_lt_one (k := 2) (c := 2 * 40 * 2 ^ 3) (d := 2 ^ 3) (by decide)
  have hlt : ((2 : ℝ≥0) * Real.toNNReal (((2 * 40 * 2 ^ 3 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))) +
      Real.toNNReal (((2 ^ 3 : ℕ) : ℝ) *
        (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)))) < 1 := by
    have hle' : ∀ x y w : ℝ≥0, x + w ≤ x + y + w := fun x y w =>
      add_le_add le_self_add le_rfl
    exact lt_of_le_of_lt (hle' _ _ _) hlt_full
  refine ⟨lt_of_le_of_lt (by
      simpa only [(show ¬ ((3 : ℕ) = 0 ∨ (2 : ℕ) = 0) by decide), (show 2 ≤ (3 : ℕ) by decide),
        (show (40 : ℕ) ≠ 0 by decide), (show (3 - 1 : ℕ) = 2 by decide),
        true_and, ne_eq, not_false_eq_true, ↓reduceIte, Nat.cast_ofNat] using hle) hlt,
    succProbability_mkTotalSumsCKKSDecodeErrorGame_shift_eq_one
      (n := 2) (m := 3) (q := q) (ℓ := 40) (b := 1) (B_rot := 1) (B_e := 1) (B_sm := 1)
      (by decide) (by decide) (fun _ => by decide) sLaw (fun _ => rLaw) eLaw vMsg eShift
      (by norm_num [Δ]) z z' hE'
      (by
        change Δ * ‖∑ j' : Fin 4, z' j'‖ + _ + _ + _ < _
        rw [hsz']
        norm_num [Δ, mkTotalSumsNoiseBound, mkAutomorphNoiseBound, q])
      (by
        change _ < ‖(∑ j' : Fin 4, z' j') - ∑ j' : Fin 4, z j'‖
        rw [hsep]
        norm_num [Δ, mkCKKSTotalSumsErr, mkTotalSumsNoiseBound, mkAutomorphNoiseBound])
      (fun _ _ _ => witTsCoin_mat_tail_zero) witTsCoin_poly_tail_zero⟩

-- W2: Boundary witnesses — rotation-free `m = 1` CKKS (`b = ℓ = 0`, arbitrary `rotErrLaw`), plus
-- exact `= 0` regimes (`n = 0`, `m = 0`, and `t = 1` for BGV/BFV).
private example :
    (∀ (sLaw : PMF (Fin 1 → Negacyclic (ZMod 4099) (2 ^ 1)))
      (rLaw1 : Fin 0 → PMF (Fin 1 → Fin 0 → Negacyclic ℤ (2 ^ 1)))
      (eLaw : PMF (Negacyclic ℤ (2 ^ 1))) (δ_e : ℝ≥0),
      eLaw.toOuterMeasure {e | ¬ ∀ l, |e.coeffs l| ≤ (0 : ℤ)} ≤ δ_e →
      (mkTotalSumsCKKSDecodeErrorGame (q := 4099) 0 0 sLaw rLaw1 eLaw ((3 : ℤ) • 1) 1
        (fun _ => 3) 0).succProbability ≤ δ_e) ∧
    (∀ (s0 : PMF (Fin 0 → Negacyclic (ZMod 1) (2 ^ 2)))
      (r0 : Fin 1 → PMF (Fin 0 → Fin 0 → Negacyclic ℤ (2 ^ 2)))
      (sw0 : PMF (Fin 0 → Fin 0 → Negacyclic ℤ (2 ^ 2)))
      (e0 : PMF (Negacyclic ℤ (2 ^ 2))) (m0 : Negacyclic (ZMod 17) (2 ^ 2))
      (sT1 : PMF (Fin 2 → Negacyclic (ZMod 1) (2 ^ 2)))
      (rT1 : Fin 1 → PMF (Fin 2 → Fin 0 → Negacyclic ℤ (2 ^ 2)))
      (swT1 : PMF (Fin 2 → Fin 0 → Negacyclic ℤ (2 ^ 2)))
      (mT1 : Negacyclic (ZMod 1) (2 ^ 2))
      (sM0 : PMF (Fin 2 → Negacyclic (ZMod 1) (2 ^ 0)))
      (rM0 : Fin 0 → PMF (Fin 2 → Fin 0 → Negacyclic ℤ (2 ^ 0)))
      (swM0 : PMF (Fin 2 → Fin 0 → Negacyclic ℤ (2 ^ 0)))
      (eM0 : PMF (Negacyclic ℤ (2 ^ 0))) (mM0 : Negacyclic (ZMod 17) (2 ^ 0))
      (vM0 : Negacyclic ℤ (2 ^ 0)) (zM0 : Fin (2 ^ 0 / 2) → ℂ) (ε : ℝ),
      (mkTotalSumBGVDecodeErrorGame (q := 1) 0 0 s0 r0 sw0 e0 m0).succProbability = 0 ∧
      (mkTotalSumBFVDecodeErrorGame (q := 1) 0 0 s0 r0 sw0 e0 m0).succProbability = 0 ∧
      (mkTotalSumsCKKSDecodeErrorGame (q := 1) 0 0 s0 r0 e0 0 1 (fun _ => 0) ε).succProbability
        = 0 ∧
      (mkTotalSumBGVDecodeErrorGame (q := 1) 0 0 sT1 rT1 swT1 e0 mT1).succProbability = 0 ∧
      (mkTotalSumBFVDecodeErrorGame (q := 1) 0 0 sT1 rT1 swT1 e0 mT1).succProbability = 0 ∧
      (mkTotalSumBGVDecodeErrorGame (q := 1) 0 0 sM0 rM0 swM0 eM0 mM0).succProbability = 0 ∧
      (mkTotalSumBFVDecodeErrorGame (q := 1) 0 0 sM0 rM0 swM0 eM0 mM0).succProbability = 0 ∧
      (mkTotalSumsCKKSDecodeErrorGame (q := 1) 0 0 sM0 rM0 eM0 vM0 1 zM0 ε).succProbability
        = 0) := by
  refine ⟨fun sLaw rLaw1 eLaw δ_e hδe => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    simp [mkTotalSumBGVDecodeErrorGame, mkTotalSumBFVDecodeErrorGame,
      mkTotalSumsCKKSDecodeErrorGame, Game.succProbability_pure_false]⟩
  have hE : ∀ j : Fin (2 ^ 1 / 2),
      ‖embedInt (pow_ne_zero 1 two_ne_zero) ((3 : ℤ) • (1 : Negacyclic ℤ (2 ^ 1))) j -
        ((1 : ℝ) : ℂ) * (3 : ℂ)‖ ≤ (0 : ℝ) := fun j => by
    rw [map_zsmul, map_one]
    simp
  simpa only [show ¬ ((1 : ℕ) = 0 ∨ (1 : ℕ) = 0) by decide,
    show ¬ (2 ≤ (1 : ℕ) ∧ (0 : ℕ) ≠ 0) by decide, ↓reduceIte, zero_add] using
    succProbability_mkTotalSumsCKKSDecodeErrorGame_le (n := 1) (m := 1) (q := 4099) (ℓ := 0)
      (b := 0) (B_rot := 0) (B_e := 0) (B_sm := 0) (fun h _ => by omega) sLaw rLaw1 eLaw
      ((3 : ℤ) • 1) (Δ := 1) (ε_m := 0) (ε := 0) (fun _ _ => by norm_num) (fun _ => 3)
      (fun _ => hE)
      (fun _ _ => by norm_num [mkTotalSumsNoiseBound, mkAutomorphNoiseBound])
      (fun _ _ => by norm_num [mkCKKSTotalSumsErr, mkTotalSumsNoiseBound, mkAutomorphNoiseBound])
      (δ_rot := 0) (δ_e := δ_e) (fun h _ _ => by omega) (fun _ _ => hδe)

end Cslib.Crypto.RLWE.MultiKey
