/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixBitwise
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArithNoise
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Nat.OfDigits
import CslibFrontier.Foundations.Data.Nat.Radix.Bitwise
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games for TFHE Radix-`2 ^ w` Bitwise Logic and Shifts

Companion to `CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixArithNoise` and
`CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixBitwise`, defining probabilistic decoding-error
games, tail union bounds, independent sub-Gaussian specializations, and exact `= 1` limb-`0`
noise-shift failure sharpness for `k`-limb radix-`2 ^ w` TFHE bitwise complement
(`tfheRadixBitNot`), binary bitwise logic (`tfheRadixBitOp`, `tfheRadixBitAnd`, `tfheRadixBitOr`,
`tfheRadixBitXor`), and constant-amount logical shifts (`tfheRadixShl`, `tfheRadixShr`)
(background: [ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013], [Hoeffding1963],
[Vershynin2018]):

1. **Key-free bitwise complement (`tfheRadixBitNotDecodeErrorGame`)**: samples binary secret `s_in`
   and input error vector `e_A` (no RLWE secret or bootstrapping keys). Short-circuits only on
   `k = 0` (not `w = 0`, because `negateLimb` propagates input noise even at `w = 0`).
2. **Unified binary bitwise evaluator and specializations (`tfheRadixBitOpDecodeErrorGame`,
   `tfheRadixBitAndDecodeErrorGame`, `tfheRadixBitOrDecodeErrorGame`,
   `tfheRadixBitXorDecodeErrorGame`)**: short-circuits only on genuinely zero-error `w = 0 ∨ k = 0`
   (matching `Fin.foldl 0 _ (lweConst 2 q 0)`), reuses `margin_of_flat_margin`,
   `toOuterMeasure_radixPairNoCin_le`, `radixSubgaussian_tails`, `validFDPBSKeys_of_parts`,
   `encryptsLimb_of_lweEncrypt`, and `succProbability_radixPairErrorGame_shift_eq_one` from
   `CslibFrontier/Crypto/Computational/RLWE/TFHE/RadixArithNoise.lean`, and omits `hmargin`
   (derived from `hflat_margin` whenever `w ≠ 0`).
3. **Constant-amount logical shifts (`tfheRadixShlDecodeErrorGame`,
   `tfheRadixShrDecodeErrorGame`)**: single-input games delegating to the shared radix-pair
   helpers via `PMF.bind_const` and `PMF.pure_bind`, guarding all key/divisibility/digit/tail
   premises sharply on `s < w * k →` (never short-circuiting on `s = 0` when `0 < w * k`).
   `tfheRadixShlDecodeErrorGame` short-circuits on `w * k ≤ s` (unconditionally zero modulo
   `2 ^ (w * k)`), whereas `tfheRadixShrDecodeErrorGame` short-circuits only on `w = 0 ∨ k = 0`
   (when `w ≠ 0`, `k ≠ 0`, and `w * k ≤ s`, out-of-range limbs can produce a nonzero quotient, so
   the `= 0` bound is proved honestly from `ha_lt : w ≠ 0 → ∀ i, a i < 2 ^ w`).

## Scope

* All upper bounds feed the deterministic guarantees of `tfheRadixBitNot_correct`,
  `tfheRadixBitOp_correct`, `tfheRadixShl_correct`, and `tfheRadixShr_correct` with independent
  randomness conditional on `(s_in, S)`.
* `[NeZero q]` stays on every game for uniform mask sampling; `[NeZero d]` stays on every game
  that uses `fullDomainPBS` (omitted on `tfheRadixBitNotDecodeErrorGame`).
* Sub-Gaussian theorems allow `σ_* = 0` without positivity hypotheses: at `σ = 0`, Lean's division
  gives `-t ^ 2 / 0 = 0`, reducing each per-coordinate tail to `2 * exp 0 = 2`.
* In every `shift_eq_one` theorem, `ha0 : a ⟨0, _⟩ + 1 < 2 ^ w` implies `w ≠ 0`, so no separate
  `hw : w ≠ 0` hypothesis is taken. For `tfheRadixShl` (with `s < w * k`) and `tfheRadixBitXor`,
  no extra flip condition on `a` or `b` is needed.
* All game definitions are `noncomputable`. Runtime certificates, variance-based noise bounds,
  arithmetic right shift, variable (encrypted) shift amounts, and computational or circular
  security assumptions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.tfheRadixBitNotDecodeErrorGame`: decoding-error game for
  `tfheRadixBitNot`.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixBitOpDecodeErrorGame`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixBitAndDecodeErrorGame`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixBitOrDecodeErrorGame`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixBitXorDecodeErrorGame`: unified and specialized decoding-error
  games for `tfheRadixBitOp`, `tfheRadixBitAnd`, `tfheRadixBitOr`, and `tfheRadixBitXor`.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixShlDecodeErrorGame`,
  `Cslib.Crypto.RLWE.TFHE.tfheRadixShrDecodeErrorGame`: decoding-error games for `tfheRadixShl`
  and `tfheRadixShr`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixBitNotDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixBitNotDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixBitNotDecodeErrorGame_shift_eq_one`: union
  bound, sub-Gaussian specialization, and exact `= 1` limb-`0` shift failure for `tfheRadixBitNot`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixBitOpDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixBitOpDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixBitOpDecodeErrorGame_shift_eq_one`, and their
  BitAnd, BitOr, and BitXor specializations:
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixBitAndDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixBitAndDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixBitAndDecodeErrorGame_shift_eq_one`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixBitOrDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixBitOrDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixBitOrDecodeErrorGame_shift_eq_one`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixBitXorDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixBitXorDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixBitXorDecodeErrorGame_shift_eq_one`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixShlDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixShlDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixShlDecodeErrorGame_shift_eq_one`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixShrDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixShrDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.TFHE.succProbability_tfheRadixShrDecodeErrorGame_shift_eq_one`: union bounds,
  sub-Gaussian specializations, and exact `= 1` limb-`0` shift failures for shifts.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, pp. 3–33, Springer, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], CRYPTO
  2013, LNCS 8042, pp. 75–92, Springer, 2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), pp. 13–30, 1963.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Shared Private Helpers -/

private theorem lt_two_pow_of_testBit_eq_false : ∀ {m n : ℕ},
    (∀ j, m ≤ j → n.testBit j = false) → n < 2 ^ m
  | 0, n, h => by
    have h0 : n = 0 := Nat.eq_of_testBit_eq fun j => by
      simpa only [Nat.zero_testBit] using h j (Nat.zero_le j)
    simp [h0]
  | m + 1, n, h => by
    have ih := lt_two_pow_of_testBit_eq_false (m := m) (n := n / 2) fun j hj => by
      simpa only [Nat.testBit_succ] using h (j + 1) (Nat.succ_le_succ hj)
    have := Nat.div_add_mod n 2
    have := Nat.mod_lt n two_pos
    rw [pow_succ']
    omega

private theorem toOuterMeasure_singleSubgaussian_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (B_in B_br B_pf B_ks : ℕ) (val_in : Ω_in → ℤ) (μ_A : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_A : k ≠ 0 → ∀ i, HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
    (hsub_bk : k ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : k ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure) :
    let δ_in := Real.toNNReal ((k : ℝ) *
      (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2))))
    let δ_bk := Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
      (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2))))
    let δ_pm := Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
      (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2))))
    let δ_pb := Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
      (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2))))
    let δ_ks := Real.toNNReal ((d * ℓ_ks : ℝ) *
      (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))))
    (k ≠ 0 → ((PMF.pi μ_A).map fun ω i => val_in (ω i)).toOuterMeasure
      {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_in) ∧
    (k ≠ 0 → (bkErrLawOfCoeff val_bk μ_bk).toOuterMeasure
      {err | ¬ ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk) ∧
    (k ≠ 0 → (pfksErrLawOfCoeff val_pm μ_pm).toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm) ∧
    (k ≠ 0 → (pfksErrLawOfCoeff val_pb μ_pb).toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb) ∧
    (k ≠ 0 → ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))).toOuterMeasure
      {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ks) := by
  let _ := q
  obtain ⟨hA, -, hbk, hpm, hpb, hks⟩ := radixSubgaussian_tails B_in B_br B_pf B_ks
    val_in μ_A μ_A σ_in val_bk μ_bk σ_bk val_pm μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks
    hsub_A hsub_A hsub_bk hsub_pm hsub_pb hsub_ks
  exact ⟨hA, hbk, hpm, hpb, hks⟩

private theorem toOuterMeasure_radixSingleNoCin_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero q] (B b_br b_ks b_pf W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a : Fin k → ℕ) (badA : Set (Fin k → ℤ))
    (δ_sIn δ_S δ_A δ_bk δ_pm δ_pb δ_ksk : ℝ≥0) (ev : Set Bool)
    (fail : (Fin n → Bool) → (Fin k → LWECiphertext n q) →
      CircuitBootKey n d q ℓ_br ℓ_pf → LWEKeySwitchKey d n q ℓ_ks → Bool)
    (hsIn : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : aErrLaw.toOuterMeasure badA ≤ δ_A) (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : pfksMaskErrLaw.toOuterMeasure {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm) (hpb : pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk)
    (hgood : ∀ (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (a_A : Fin k → Fin n → ZMod q)
      (e_A : Fin k → ℤ) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks),
      BitString.weight s_in ≤ W → (∀ r, |S.coeffs r| ≤ (B_S : ℤ)) → e_A ∉ badA →
      (∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
        (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
        IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
        (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
        (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
        (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf)) →
      (∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
        IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
        ∀ j r, |e_ksk j r| ≤ B_ks) →
      fail s_in (fun i => lweEncrypt (binarySecret q s_in) (a_A i)
        (((a i * (q / (2 * B)) : ℕ) : ZMod q) + (e_A i : ZMod q))) cbk ksk ∉ ev) :
    (do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_A ← aErrLaw
      let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
      let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
      pure (fail s_in (fun i => lweEncrypt (binarySecret q s_in) (a_A i)
        (((a i * (q / (2 * B)) : ℕ) : ZMod q) + (e_A i : ZMod q))) cbk ksk)).toOuterMeasure ev ≤
      ↑(δ_sIn + δ_S + δ_A + δ_bk + δ_pm + δ_pb + δ_ksk) := by
  have h := toOuterMeasure_radixPairNoCin_le (q := q) (k := k) B b_br b_ks b_pf W B_S
    B_br B_pf B_ks sInLaw sRLWELaw aErrLaw (PMF.pure 0) bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
    kskErrLaw a (fun _ => 0) badA ∅ δ_sIn δ_S δ_A 0 δ_bk δ_pm δ_pb δ_ksk ev
    (fun s_in A _ cbk ksk => fail s_in A cbk ksk) hsIn hS hA
    (by simp only [PMF.toOuterMeasure_pure_apply, Set.mem_empty_iff_false, ↓reduceIte,
      ENNReal.coe_zero, le_rfl])
    hbk hpm hpb hks (fun s_in S a_A e_A _ _ cbk ksk hW hS' he_A _ hcbk hksk =>
      hgood s_in S a_A e_A cbk ksk hW hS' he_A hcbk hksk)
  have hsum : δ_sIn + δ_S + δ_A + 0 + δ_bk + δ_pm + δ_pb + δ_ksk =
      δ_sIn + δ_S + δ_A + δ_bk + δ_pm + δ_pb + δ_ksk := by ring
  simpa only [pmf_norm, PMF.bind_const, PMF.pure_bind, hsum] using h

private theorem succProbability_radixSingle_shift_eq_one {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero q] (hk : k ≠ 0) (B B_in b_br b_ks b_pf W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a : Fin k → ℕ)
    (fail : (Fin n → Bool) → (Fin k → LWECiphertext n q) →
      CircuitBootKey n d q ℓ_br ℓ_pf → LWEKeySwitchKey d n q ℓ_ks → Bool)
    (ha_lt : ∀ i, a i < B) (ha0 : a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1 < B)
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) (hgood :
      let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
      let a' : Fin k → ℕ := Function.update a i0 (a i0 + 1)
      ∀ (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (a_A : Fin k → Fin n → ZMod q)
        (e₀ : Fin k → ℤ) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks),
        (∀ i, a' i < B) → BitString.weight s_in ≤ W → (∀ r, |S.coeffs r| ≤ (B_S : ℤ)) →
        (∃ (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
          (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d),
          IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1 ∧
          (∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br) ∧ (∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br) ∧
          (∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb0 j).coeffs r| ≤ B_pf) ∧
          (∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) ∧ (∀ j r, |(eb1 j).coeffs r| ≤ B_pf)) →
        (∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
          IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk ∧
          ∀ j r, |e_ksk j r| ≤ B_ks) →
        let ctA := fun i => lweEncrypt (binarySecret q s_in) (a_A i)
          (((a i * (q / (2 * B)) : ℕ) : ZMod q) +
            (Function.update e₀ i0 (e₀ i0 + ((q / (2 * B) : ℕ) : ℤ)) i : ZMod q))
        (∀ i, EncryptsLimb (2 * B) s_in B_in (ctA i) (a' i)) → fail s_in ctA cbk ksk = true) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    Game.succProbability (do
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_A ← aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * B) : ℕ) : ℤ))
      let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
      let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
      pure (fail s_in (fun i => lweEncrypt (binarySecret q s_in) (a_A i)
        (((a i * (q / (2 * B)) : ℕ) : ZMod q) + (e_A i : ZMod q))) cbk ksk)) = 1 := by
  intro i0
  have h := succProbability_radixPairErrorGame_shift_eq_one (q := q) (k := k) hk B B_in b_br b_ks
    b_pf W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw (PMF.pure 0) bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw a (fun _ => 0) (fun s_in A _ cbk ksk => fail s_in A cbk ksk)
    ha_lt ha0 hsIn_supp hS_supp hA_supp
    (fun e he i => by rw [PMF.support_pure, Set.mem_singleton_iff] at he
                      simp [he])
    hbk_supp hpm_supp hpb_supp hks_supp (by
      intro _ a' s_in S a_A e₀ _ _ cbk ksk _ ha'_lt hW hS' _ hcbk hksk _ hA_enc
      exact hgood s_in S a_A e₀ cbk ksk ha'_lt hW hS' hcbk hksk hA_enc)
  simpa only [pmf_norm, PMF.bind_const, PMF.pure_bind] using h

/-! ### 2. Key-Free Bitwise Complement (`tfheRadixBitNot`) -/

/-- Probabilistic decoding-error game for noise-free `tfheRadixBitNot`: samples binary secret `s_in`
and input errors `e_A` (no RLWE secret or bootstrapping keys), and returns `true` iff any output
limb fails to decode to `2 ^ w - 1 - a i`. Short-circuits only on `k = 0` (not `w = 0`, because
`negateLimb` propagates input noise). -/
@[expose] noncomputable def tfheRadixBitNotDecodeErrorGame {n k : ℕ}
    (q : ℕ) [NeZero q] (w : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (aErrLaw : PMF (Fin k → ℤ)) (a : Fin k → ℕ) : Game :=
  if k = 0 then pure false
  else do
    let B := 2 ^ w
    let s_in ← sInLaw
    let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_A ← aErrLaw
    let mk := fun i => lweEncrypt (binarySecret q s_in) (a_A i)
      (((a i * (q / (2 * B)) : ℕ) : ZMod q) + (e_A i : ZMod q))
    let N := Nat.ofDigits B (List.ofFn fun i => B - 1 - a i)
    let res := tfheRadixBitNot w mk
    pure (decide (¬ ∀ i : Fin k,
      ZMod.modulusSwitch (2 * B) ((res.get i).phase (binarySecret q s_in)) =
        (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))))

/-- Tail union bound on `tfheRadixBitNotDecodeErrorGame`: requires no bootstrapping keys,
divisibility, or `Odd q`, and guards every premise sharply on `k ≠ 0 →`. -/
theorem succProbability_tfheRadixBitNotDecodeErrorGame_le {n q k : ℕ} [NeZero q]
    (w B_in : ℕ) (sInLaw : PMF (Fin n → Bool)) (aErrLaw : PMF (Fin k → ℤ)) (a : Fin k → ℕ)
    (ha_lt : ∀ i, a i < 2 ^ w) (hbudget : k ≠ 0 →
      2 * (2 * 2 ^ w) * B_in + 2 * (2 * 2 ^ w - 1) * (q % (2 * 2 ^ w)) < q)
    (δ_A : ℝ≥0) (hA : k ≠ 0 → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A) :
    (tfheRadixBitNotDecodeErrorGame q w sInLaw aErrLaw a).succProbability ≤
      if k = 0 then 0 else δ_A := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hk : k = 0
  · subst hk
    simp [tfheRadixBitNotDecodeErrorGame]
  · simp only [tfheRadixBitNotDecodeErrorGame, hk, ↓reduceIte, pmf_norm]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun s_in =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_A =>
        (ThresholdFHE.toOuterMeasure_bind_tail_le (err := 0) aErrLaw _
          (fun e => ∀ i, |e i| ≤ (B_in : ℤ)) {true} (hA hk) fun e_A he_A => ?_).trans_eq (by simp)
    obtain ⟨hres_lt, hres_enc, -, -, -⟩ := tfheRadixBitNot_correct w B_in s_in _ a ha_lt
      fun i => encryptsLimb_of_lweEncrypt
        (lt_of_lt_of_le (ha_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_A i)
    have hdec : ∀ i : Fin k, ZMod.modulusSwitch (2 * 2 ^ w)
        (((tfheRadixBitNot w fun j => lweEncrypt (binarySecret q s_in) (a_A j)
          (((a j * (q / (2 * 2 ^ w)) : ℕ) : ZMod q) + (e_A j : ZMod q))).get i).phase
          (binarySecret q s_in)) = (((Nat.ofDigits (2 ^ w) (List.ofFn fun j => 2 ^ w - 1 - a j) /
          (2 ^ w) ^ i.val) % 2 ^ w : ℕ) : ZMod (2 * 2 ^ w)) := fun i =>
      (encryptsLimb_decode (hres_enc i) (hbudget hk)).trans
        (by rw [Nat.ofDigits_ofFn_div_mod (B := 2 ^ w) (fun j => 2 ^ w - 1 - a j) hres_lt i])
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff]
    rw [ite_eq_right (by simpa only [decide_eq_true_eq, not_not] using hdec)]
    exact le_rfl

/-- Independent sub-Gaussian specialization of `succProbability_tfheRadixBitNotDecodeErrorGame_le`,
allowing `σ_in = 0` without positivity hypotheses. -/
theorem succProbability_tfheRadixBitNotDecodeErrorGame_le_of_subgaussian {n q k : ℕ} [NeZero q]
    {Ω_in : Type*} [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    (w B_in : ℕ) (sInLaw : PMF (Fin n → Bool))
    (val_in : Ω_in → ℤ) (μ_A : Fin k → PMF Ω_in) (σ_in : ℝ≥0) (hsub_A : k ≠ 0 → ∀ i,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
    (a : Fin k → ℕ) (ha_lt : ∀ i, a i < 2 ^ w) (hbudget : k ≠ 0 →
      2 * (2 * 2 ^ w) * B_in + 2 * (2 * 2 ^ w - 1) * (q % (2 * 2 ^ w)) < q) :
    (tfheRadixBitNotDecodeErrorGame q w sInLaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) a).succProbability ≤
      if k = 0 then 0 else Real.toNNReal ((k : ℝ) *
        (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) := by
  refine succProbability_tfheRadixBitNotDecodeErrorGame_le w B_in sInLaw _ a ha_lt hbudget _
    fun hk => ?_
  exact (PMF.toOuterMeasure_map_pi_le_of_subgaussian μ_A val_in σ_in B_in (hsub_A hk)
    (fun ω i => val_in (ω i)) {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)}
    fun _ hω hall => hω hall).trans_eq (by simp only [Fintype.card_fin])

/-- Exact `= 1` failure of `tfheRadixBitNotDecodeErrorGame` under a unit-limb shift
`q / (2 * 2 ^ w)` on limb `0` of `aErrLaw` (`k ≠ 0`, `a 0 + 1 < 2 ^ w`). -/
theorem succProbability_tfheRadixBitNotDecodeErrorGame_shift_eq_one {n q k : ℕ} [NeZero q]
    (hk : k ≠ 0) (w B_in : ℕ) (sInLaw : PMF (Fin n → Bool)) (aErrLaw : PMF (Fin k → ℤ))
    (a : Fin k → ℕ) (ha_lt : ∀ i, a i < 2 ^ w) (ha0 : a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1 < 2 ^ w)
    (hbudget : 2 * (2 * 2 ^ w) * B_in + 2 * (2 * 2 ^ w - 1) * (q % (2 * 2 ^ w)) < q)
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    (tfheRadixBitNotDecodeErrorGame q w sInLaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * 2 ^ w) : ℕ) : ℤ)))
      a).succProbability = 1 := by
  intro i0
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simp only [tfheRadixBitNotDecodeErrorGame, hk, ↓reduceIte, pmf_norm,
    _root_.PMF.bind_map, Function.comp_def]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun s_in =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_A =>
      (ThresholdFHE.toOuterMeasure_bind_tail_le (δ := 0) (err := 0) aErrLaw _
        (fun e₀ => ∀ i, |e₀ i| ≤ (B_in : ℤ)) {false}
        (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hA_supp) fun e₀ he₀ => ?_).trans_eq
        (by simp)
  let a' := Function.update a i0 (a i0 + 1)
  have ha'_lt : ∀ i, a' i < 2 ^ w := fun i => by
    by_cases hi : i = i0
    · simpa only [a', hi, Function.update_self] using ha0
    · simpa only [a', Function.update_of_ne hi] using ha_lt i
  have hA_enc : ∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in
      (lweEncrypt (binarySecret q s_in) (a_A i) (((a i * (q / (2 * 2 ^ w)) : ℕ) : ZMod q) +
          (Function.update e₀ i0 (e₀ i0 + ((q / (2 * 2 ^ w) : ℕ) : ℤ)) i : ZMod q))) (a' i) :=
    fun i => by
      by_cases hi : i = i0
      · subst hi
        refine ⟨lt_of_lt_of_le ha0 (Nat.le_mul_of_pos_left _ two_pos), e₀ i0, ?_, he₀ i0⟩
        rw [phase_lweEncrypt]
        simp only [a', Function.update_self, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
          Int.cast_add, Int.cast_mul, Int.cast_natCast]
        ring
      · simpa only [a', Function.update_of_ne hi] using encryptsLimb_of_lweEncrypt
          (lt_of_lt_of_le (ha_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he₀ i)
  obtain ⟨hres'_lt, hres'_enc, -, -, -⟩ := tfheRadixBitNot_correct w B_in s_in _ a' ha'_lt hA_enc
  have hne : 2 ^ w - 1 - a' i0 ≠ 2 ^ w - 1 - a i0 := by
    have hai0 : a i0 + 1 < 2 ^ w := ha0
    simp only [a', Function.update_self]
    omega
  have hnot : ¬ ∀ i : Fin k, ZMod.modulusSwitch (2 * 2 ^ w)
      (((tfheRadixBitNot w fun j => lweEncrypt (binarySecret q s_in) (a_A j)
        (((a j * (q / (2 * 2 ^ w)) : ℕ) : ZMod q) +
          (Function.update e₀ i0 (e₀ i0 + ((q / (2 * 2 ^ w) : ℕ) : ℤ)) j : ZMod q))).get i).phase
        (binarySecret q s_in)) = (((Nat.ofDigits (2 ^ w) (List.ofFn fun j => 2 ^ w - 1 - a j) /
        (2 ^ w) ^ i.val) % 2 ^ w : ℕ) : ZMod (2 * 2 ^ w)) := fun hall => by
    have hval := congrArg ZMod.val
      ((encryptsLimb_decode (hres'_enc i0) hbudget).symm.trans (hall i0))
    have hexp := Nat.ofDigits_ofFn_div_mod (B := 2 ^ w) (fun j => 2 ^ w - 1 - a j)
      (fun j => by
        have := Nat.one_le_two_pow (n := w)
        have := ha_lt j
        omega) i0
    have h1 := lt_of_lt_of_le (hres'_lt i0) (Nat.le_mul_of_pos_left _ two_pos)
    have h2 : 2 ^ w - 1 - a i0 < 2 * 2 ^ w := by
      have := Nat.one_le_two_pow (n := w)
      omega
    dsimp only at hval
    rw [hexp] at hval
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
    exact hne hval
  simp only [PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff]
  rw [ite_eq_right (by simpa only [decide_eq_false_iff_not, not_not] using hnot)]
  exact le_rfl

/-! ### 3. Unified Binary Bitwise Operations and `And`/`Or`/`Xor` Specializations -/

/-- Unified probabilistic decoding-error game for `tfheRadixBitOp`: returns `true` iff any output
limb fails to match the canonical base-`2 ^ w` digits of `natOp a_val b_val` under
`ZMod.modulusSwitch (2 * 2 ^ w)`. Short-circuits only on genuinely zero-error `w = 0 ∨ k = 0`. -/
@[expose] noncomputable def tfheRadixBitOpDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (w : ℕ) (bitLUT : ℕ → ℕ) (natOp : ℕ → ℕ → ℕ)
    (b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a b : Fin k → ℕ) : Game :=
  if w = 0 ∨ k = 0 then pure false
  else do
    let B := 2 ^ w
    let s_in ← sInLaw
    let S ← sRLWELaw
    let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_A ← aErrLaw
    let a_B ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_B ← bErrLaw
    let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
    let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
    let mk (av : Fin k → Fin n → ZMod q) (ev : Fin k → ℤ) (vals : Fin k → ℕ) :=
      fun i => lweEncrypt (binarySecret q s_in) (av i)
        (((vals i * (q / (2 * B)) : ℕ) : ZMod q) + (ev i : ZMod q))
    let N := natOp (Nat.ofDigits B (List.ofFn a)) (Nat.ofDigits B (List.ofFn b))
    let res := tfheRadixBitOp w bitLUT b_br b_ks b_pf b_out ℓ_out cbk ksk (mk a_A e_A a)
      (mk a_B e_B b)
    pure (decide (¬ ∀ i : Fin k,
      ZMod.modulusSwitch (2 * B) ((res.get i).phase (binarySecret q s_in)) =
        (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))))

/-- Decoding-error game for `tfheRadixBitAnd` (`u = 2`, `Nat.land`). -/
@[expose] noncomputable def tfheRadixBitAndDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a b : Fin k → ℕ) : Game :=
  tfheRadixBitOpDecodeErrorGame q w (fun u => if u = 2 then 1 else 0) (· &&& ·)
    b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw a b

/-- Decoding-error game for `tfheRadixBitOr` (`1 ≤ u`, `Nat.lor`). -/
@[expose] noncomputable def tfheRadixBitOrDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a b : Fin k → ℕ) : Game :=
  tfheRadixBitOpDecodeErrorGame q w (fun u => if 1 ≤ u then 1 else 0) (· ||| ·)
    b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw a b

/-- Decoding-error game for `tfheRadixBitXor` (`u = 1`, `Nat.xor`). -/
@[expose] noncomputable def tfheRadixBitXorDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a b : Fin k → ℕ) : Game :=
  tfheRadixBitOpDecodeErrorGame q w (fun u => if u = 1 then 1 else 0) (· ^^^ ·)
    b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw a b

/-- Tail union bound on `tfheRadixBitOpDecodeErrorGame` with sharp `w ≠ 0 → k ≠ 0 →` guards and
no separate `hmargin` premise. -/
theorem succProbability_tfheRadixBitOpDecodeErrorGame_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero d] [NeZero q] (w : ℕ) (bitLUT : ℕ → ℕ) (natOp : ℕ → ℕ → ℕ) (f : Bool → Bool → Bool)
    (hLUT : w ≠ 0 → k ≠ 0 → ∀ u ≤ 2, bitLUT u ≤ 1) (hf0 : w ≠ 0 → k ≠ 0 → f false false = false)
    (hmatch : w ≠ 0 → k ≠ 0 → ∀ x y : ℕ,
      (bitLUT (x % 2 + y % 2) == 1) = f (decide (x % 2 = 1)) (decide (y % 2 = 1)))
    (hnat : w ≠ 0 → k ≠ 0 → ∀ x y j, (natOp x y).testBit j = f (x.testBit j) (y.testBit j))
    (B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a b : Fin k → ℕ)
    (ha_lt : w ≠ 0 → ∀ i, a i < 2 ^ w) (hb_lt : w ≠ 0 → ∀ i, b i < 2 ^ w)
    (hBd : w ≠ 0 → k ≠ 0 → 2 ^ w ∣ d) (hq_odd : w ≠ 0 → k ≠ 0 → Odd q)
    (hq_br : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out)) (hflat_margin : w ≠ 0 → k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max B_in (2 * B_fd) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + W) < q * (d / 2 ^ w)) (δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (hsIn : w ≠ 0 → k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : w ≠ 0 → k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : w ≠ 0 → k ≠ 0 → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A)
    (hB_err : w ≠ 0 → k ≠ 0 → bErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_B)
    (hbk : w ≠ 0 → k ≠ 0 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : w ≠ 0 → k ≠ 0 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : w ≠ 0 → k ≠ 0 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb) (hks : w ≠ 0 → k ≠ 0 →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk) :
    (tfheRadixBitOpDecodeErrorGame q w bitLUT natOp b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability ≤
      if w = 0 ∨ k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  by_cases hwk : w = 0 ∨ k = 0
  · simp [tfheRadixBitOpDecodeErrorGame, hwk]
  · obtain ⟨hw, hk⟩ := not_or.mp hwk
    simp only [tfheRadixBitOpDecodeErrorGame, hwk, ↓reduceIte]
    refine (toOuterMeasure_radixPairNoCin_le (q := q) (k := k) (2 ^ w) b_br b_ks b_pf W B_S
      B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
      kskErrLaw a b {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)}
      δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk {true}
      (fun s_in A B_ct cbk ksk =>
        let N := natOp (Nat.ofDigits (2 ^ w) (List.ofFn a)) (Nat.ofDigits (2 ^ w) (List.ofFn b))
        let res := tfheRadixBitOp w bitLUT b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
        decide (¬ ∀ i : Fin k, ZMod.modulusSwitch (2 * 2 ^ w)
          ((res.get i).phase (binarySecret q s_in)) =
          (((N / (2 ^ w) ^ i.val) % 2 ^ w : ℕ) : ZMod (2 * 2 ^ w))))
      (hsIn hw hk) (hS hw hk) (hA hw hk) (hB_err hw hk)
      (hbk hw hk) (hpm hw hk) (hpb hw hk) (hks hw hk) ?_).trans_eq (by
        simp only [ENNReal.coe_add])
    intro s_in S a_A e_A a_B e_B cbk ksk hW hS' he_A he_B hcbk hksk
    have hm := margin_of_flat_margin
      (by simpa using Nat.pow_le_pow_right two_pos (Nat.pos_of_ne_zero hw))
      ((Nat.le_mul_of_pos_left _ two_pos).trans (le_max_right B_in _)) (hflat_margin hw hk)
    have hfw := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
      (Nat.add_le_add_left hW 1)) _) (hflat_margin hw hk)
    have hbud := budget_of_flat_margin (by
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      exact (Nat.le_mul_of_pos_left B_fd two_pos).trans (le_max_right B_in _)) (hflat_margin hw hk)
    obtain ⟨res, hres_lt, hres_enc, hres_bit⟩ := tfheRadixBitOp_correct w B_in b_br b_ks b_pf
      b_out ℓ_out B_br B_S B_ks B_pf (fun _ _ => hBd hw hk) s_in cbk ksk
      (fun _ _ => validFDPBSKeys_of_parts (hq_odd hw hk) (hq_br hw hk) (hq_ks hw hk)
        (hq_pf hw hk) (hq_out hw hk) hW hS' hcbk hksk hm)
      (fun _ _ => hfw) bitLUT (hLUT hw hk) _ _ a b (fun i => encryptsLimb_of_lweEncrypt
        (lt_of_lt_of_le (ha_lt hw i) (Nat.le_mul_of_pos_left _ two_pos)) (not_not.mp he_A i))
      (fun i => encryptsLimb_of_lweEncrypt
        (lt_of_lt_of_le (hb_lt hw i) (Nat.le_mul_of_pos_left _ two_pos)) (not_not.mp he_B i))
    have hval : Nat.ofDigits (2 ^ w) (List.ofFn res) =
        natOp (Nat.ofDigits (2 ^ w) (List.ofFn a)) (Nat.ofDigits (2 ^ w) (List.ofFn b)) :=
      Nat.eq_of_testBit_eq fun j => (hnat hw hk _ _ j).symm ▸
        Cslib.ForMathlib.Nat.ofDigits_bitOp_eq a b res (ha_lt hw) (hb_lt hw) hres_lt f (hf0 hw hk)
          (fun i t ht => by
            rw [hres_bit i t ht, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            exact hmatch hw hk (a i / 2 ^ t) (b i / 2 ^ t)) j
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
    exact fun i => (encryptsLimb_decode (hres_enc i) hbud).trans
      (by rw [← hval, Nat.ofDigits_ofFn_div_mod res hres_lt i])

/-- Independent sub-Gaussian specialization of `succProbability_tfheRadixBitOpDecodeErrorGame_le`,
allowing `σ_* = 0` without positivity hypotheses. -/
theorem succProbability_tfheRadixBitOpDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q] {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (w : ℕ) (bitLUT : ℕ → ℕ) (natOp : ℕ → ℕ → ℕ) (f : Bool → Bool → Bool)
    (hLUT : w ≠ 0 → k ≠ 0 → ∀ u ≤ 2, bitLUT u ≤ 1) (hf0 : w ≠ 0 → k ≠ 0 → f false false = false)
    (hmatch : w ≠ 0 → k ≠ 0 → ∀ x y : ℕ,
      (bitLUT (x % 2 + y % 2) == 1) = f (decide (x % 2 = 1)) (decide (y % 2 = 1)))
    (hnat : w ≠ 0 → k ≠ 0 → ∀ x y j, (natOp x y).testBit j = f (x.testBit j) (y.testBit j))
    (B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (val_in : Ω_in → ℤ) (μ_A μ_B : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_A : w ≠ 0 → k ≠ 0 → ∀ i,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
    (hsub_B : w ≠ 0 → k ≠ 0 → ∀ i,
      HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_B i).toMeasure)
    (hsub_bk : w ≠ 0 → k ≠ 0 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : w ≠ 0 → k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : w ≠ 0 → k ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : w ≠ 0 → k ≠ 0 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (a b : Fin k → ℕ) (ha_lt : w ≠ 0 → ∀ i, a i < 2 ^ w) (hb_lt : w ≠ 0 → ∀ i, b i < 2 ^ w)
    (hBd : w ≠ 0 → k ≠ 0 → 2 ^ w ∣ d) (hq_odd : w ≠ 0 → k ≠ 0 → Odd q)
    (hq_br : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out)) (hflat_margin : w ≠ 0 → k ≠ 0 →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max B_in (2 * B_fd) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + W) < q * (d / 2 ^ w)) (δ_sIn δ_S : ℝ≥0)
    (hsIn : w ≠ 0 → k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : w ≠ 0 → k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S) :
    (tfheRadixBitOpDecodeErrorGame q w bitLUT natOp b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) ((PMF.pi μ_B).map fun ω i => val_in (ω i))
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm) (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a b).succProbability ≤
      if w = 0 ∨ k = 0 then 0 else δ_sIn + δ_S +
        2 * Real.toNNReal ((k : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) := by
  by_cases hwk : w = 0 ∨ k = 0
  · refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    simp [tfheRadixBitOpDecodeErrorGame, hwk]
  · obtain ⟨hw, hk⟩ := not_or.mp hwk
    obtain ⟨hA', hB', hbk', hpm', hpb', hks'⟩ := radixSubgaussian_tails B_in B_br B_pf B_ks
      val_in μ_A μ_B σ_in val_bk μ_bk σ_bk val_pm μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks
      (hsub_A hw) (hsub_B hw) (hsub_bk hw) (hsub_pm hw) (hsub_pb hw) (hsub_ks hw)
    refine (succProbability_tfheRadixBitOpDecodeErrorGame_le w bitLUT natOp f hLUT hf0 hmatch hnat
      B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks sInLaw sRLWELaw _ _ _ _ _ _ a b
      ha_lt hb_lt hBd hq_odd hq_br hq_ks hq_pf hq_out hflat_margin δ_sIn δ_S _ _ _ _ _ _
      hsIn hS (fun _ => hA') (fun _ => hB') (fun _ => hbk') (fun _ => hpm') (fun _ => hpb')
      (fun _ => hks')).trans_eq ?_
    simp only [hwk, ↓reduceIte]
    ring

/-- Exact `= 1` failure of `tfheRadixBitOpDecodeErrorGame` under a unit-limb shift
`q / (2 * 2 ^ w)` on limb `0` of `aErrLaw` (`k ≠ 0`, `a 0 + 1 < 2 ^ w`, and exact flip
`natOp (a_val + 1) b_val ≠ natOp a_val b_val`). -/
theorem succProbability_tfheRadixBitOpDecodeErrorGame_shift_eq_one
    {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q] (hk : k ≠ 0)
    (w : ℕ) (bitLUT : ℕ → ℕ) (natOp : ℕ → ℕ → ℕ) (f : Bool → Bool → Bool)
    (hLUT : ∀ u ≤ 2, bitLUT u ≤ 1) (hf0 : f false false = false) (hmatch : ∀ x y : ℕ,
      (bitLUT (x % 2 + y % 2) == 1) = f (decide (x % 2 = 1)) (decide (y % 2 = 1)))
    (hnat : ∀ x y j, (natOp x y).testBit j = f (x.testBit j) (y.testBit j))
    (B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (aErrLaw bErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a b : Fin k → ℕ)
    (ha_lt : ∀ i, a i < 2 ^ w) (hb_lt : ∀ i, b i < 2 ^ w)
    (ha0 : a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1 < 2 ^ w)
    (hflip : natOp (Nat.ofDigits (2 ^ w) (List.ofFn a) + 1) (Nat.ofDigits (2 ^ w) (List.ofFn b)) ≠
      natOp (Nat.ofDigits (2 ^ w) (List.ofFn a)) (Nat.ofDigits (2 ^ w) (List.ofFn b)))
    (hBd : 2 ^ w ∣ d) (hq_odd : Odd q) (hq_br : q ≤ 2 ^ (ℓ_br * b_br))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out)) (hflat_margin :
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max B_in (2 * B_fd) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + W) < q * (d / 2 ^ w)) (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hB_supp : ∀ e ∈ bErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    (tfheRadixBitOpDecodeErrorGame q w bitLUT natOp b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * 2 ^ w) : ℕ) : ℤ))) bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability = 1 := by
  intro i0
  have hw : w ≠ 0 := fun h0 => by
    simp only [h0, pow_zero] at ha0
    omega
  have hwk : ¬ (w = 0 ∨ k = 0) := not_or.mpr ⟨hw, hk⟩
  have hmargin := margin_of_flat_margin
    (by simpa using Nat.pow_le_pow_right two_pos (Nat.pos_of_ne_zero hw))
    ((Nat.le_mul_of_pos_left _ two_pos).trans (le_max_right B_in _)) hflat_margin
  have hbud := budget_of_flat_margin
    ((Nat.le_mul_of_pos_left _ two_pos).trans (le_max_right B_in _)) hflat_margin
  unfold tfheRadixBitOpDecodeErrorGame
  dsimp only
  rw [ite_eq_right hwk]
  refine succProbability_radixPairErrorGame_shift_eq_one (q := q) (k := k) hk (2 ^ w) B_in b_br
    b_ks b_pf W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw a b
    (fun s_in A B_ct cbk ksk =>
      let N := natOp (Nat.ofDigits (2 ^ w) (List.ofFn a)) (Nat.ofDigits (2 ^ w) (List.ofFn b))
      let res := tfheRadixBitOp w bitLUT b_br b_ks b_pf b_out ℓ_out cbk ksk A B_ct
      decide (¬ ∀ i : Fin k, ZMod.modulusSwitch (2 * 2 ^ w)
        ((res.get i).phase (binarySecret q s_in)) =
        (((N / (2 ^ w) ^ i.val) % 2 ^ w : ℕ) : ZMod (2 * 2 ^ w))))
    ha_lt ha0 hsIn_supp hS_supp hA_supp hB_supp hbk_supp hpm_supp hpb_supp hks_supp ?_
  intro _ a' s_in S a_A e₀ a_B e_B cbk ksk _ ha'_lt hW hS' he_B hcbk hksk mk hA_enc
  have hfw := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
    (Nat.add_le_add_left hW 1)) _) hflat_margin
  obtain ⟨res', hres'_lt, hres'_enc, hres'_bit⟩ := tfheRadixBitOp_correct w B_in b_br b_ks b_pf
    b_out ℓ_out B_br B_S B_ks B_pf (fun _ _ => hBd) s_in cbk ksk
    (fun _ _ => validFDPBSKeys_of_parts hq_odd hq_br hq_ks hq_pf hq_out hW hS' hcbk hksk hmargin)
    (fun _ _ => hfw) bitLUT hLUT _ _ a' b hA_enc (fun i => encryptsLimb_of_lweEncrypt
      (lt_of_lt_of_le (hb_lt i) (Nat.le_mul_of_pos_left _ two_pos)) (he_B i))
  have hval' : Nat.ofDigits (2 ^ w) (List.ofFn res') =
      natOp (Nat.ofDigits (2 ^ w) (List.ofFn a')) (Nat.ofDigits (2 ^ w) (List.ofFn b)) :=
    Nat.eq_of_testBit_eq fun j => (hnat _ _ j).symm ▸
      Cslib.ForMathlib.Nat.ofDigits_bitOp_eq a' b res' ha'_lt hb_lt hres'_lt f hf0
        (fun i t ht => by
          rw [hres'_bit i t ht, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          exact hmatch (a' i / 2 ^ t) (b i / 2 ^ t)) j
  have hN_lt : natOp (Nat.ofDigits (2 ^ w) (List.ofFn a))
      (Nat.ofDigits (2 ^ w) (List.ofFn b)) < (2 ^ w) ^ k := by
    rw [← pow_mul]
    refine lt_two_pow_of_testBit_eq_false fun j hj => ?_
    rw [hnat, Nat.testBit_lt_two_pow ((pow_mul 2 w k ▸ Nat.ofDigits_ofFn_lt a ha_lt).trans_le
        (Nat.pow_le_pow_right two_pos hj)),
      Nat.testBit_lt_two_pow ((pow_mul 2 w k ▸ Nat.ofDigits_ofFn_lt b hb_lt).trans_le
        (Nat.pow_le_pow_right two_pos hj)), hf0]
  simp only [decide_eq_true_eq]
  intro hall
  have hid := ofDigits_eq_of_decode_eq hres'_lt hN_lt
    fun i => (encryptsLimb_decode (hres'_enc i) hbud).symm.trans (hall i)
  rw [hval', Cslib.ForMathlib.Nat.ofDigits_ofFn_update_zero_succ hk a] at hid
  exact hflip hid

private theorem bitAnd_match (x y : ℕ) :
    ((if x % 2 + y % 2 = 2 then 1 else 0) == 1) = (decide (x % 2 = 1) && decide (y % 2 = 1)) := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]

private theorem bitOr_match (x y : ℕ) :
    ((if 1 ≤ x % 2 + y % 2 then 1 else 0) == 1) = (decide (x % 2 = 1) || decide (y % 2 = 1)) := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]

private theorem bitXor_match (x y : ℕ) :
    ((if x % 2 + y % 2 = 1 then 1 else 0) == 1) =
      xor (decide (x % 2 = 1)) (decide (y % 2 = 1)) := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]

section BitwiseSpecLe
variable {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
  (w B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
  (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
  (aErrLaw bErrLaw : PMF (Fin k → ℤ))
  (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
  (pfksMaskErrLaw pfksBodyErrLaw :
    PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
  (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a b : Fin k → ℕ)
  (ha_lt : w ≠ 0 → ∀ i, a i < 2 ^ w) (hb_lt : w ≠ 0 → ∀ i, b i < 2 ^ w)
  (hBd : w ≠ 0 → k ≠ 0 → 2 ^ w ∣ d) (hq_odd : w ≠ 0 → k ≠ 0 → Odd q)
  (hq_br : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
  (hq_pf : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf))
  (hq_out : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out)) (hflat_margin : w ≠ 0 → k ≠ 0 →
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    2 * (2 * d * max B_in (2 * B_fd) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
      q * (1 + W) < q * (d / 2 ^ w)) (δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
  (hsIn : w ≠ 0 → k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
  (hS : w ≠ 0 → k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
  (hA : w ≠ 0 → k ≠ 0 → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A)
  (hB_err : w ≠ 0 → k ≠ 0 → bErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_B)
  (hbk : w ≠ 0 → k ≠ 0 → bkErrLaw.toOuterMeasure
    {err | ¬ ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
  (hpm : w ≠ 0 → k ≠ 0 → pfksMaskErrLaw.toOuterMeasure
    {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
      ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
  (hpb : w ≠ 0 → k ≠ 0 → pfksBodyErrLaw.toOuterMeasure
    {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
      ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb) (hks : w ≠ 0 → k ≠ 0 →
    kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk)
include ha_lt hb_lt hBd hq_odd hq_br hq_ks hq_pf hq_out hflat_margin hsIn hS hA hB_err hbk hpm
  hpb hks

/-- Tail union bound on `tfheRadixBitAndDecodeErrorGame`. -/
theorem succProbability_tfheRadixBitAndDecodeErrorGame_le :
    (tfheRadixBitAndDecodeErrorGame q w b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability ≤
      if w = 0 ∨ k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk :=
  succProbability_tfheRadixBitOpDecodeErrorGame_le w (fun u => if u = 2 then 1 else 0) (· &&& ·) and
    (fun _ _ _ _ => by split_ifs <;> omega) (fun _ _ => rfl) (fun _ _ => bitAnd_match)
    (fun _ _ => Nat.testBit_and) B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks sInLaw
    sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b ha_lt hb_lt hBd
    hq_odd hq_br hq_ks hq_pf hq_out hflat_margin δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk hsIn hS hA
    hB_err hbk hpm hpb hks

/-- Tail union bound on `tfheRadixBitOrDecodeErrorGame`. -/
theorem succProbability_tfheRadixBitOrDecodeErrorGame_le :
    (tfheRadixBitOrDecodeErrorGame q w b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability ≤
      if w = 0 ∨ k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk :=
  succProbability_tfheRadixBitOpDecodeErrorGame_le w (fun u => if 1 ≤ u then 1 else 0) (· ||| ·) or
    (fun _ _ _ _ => by split_ifs <;> omega) (fun _ _ => rfl) (fun _ _ => bitOr_match)
    (fun _ _ => Nat.testBit_or) B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks sInLaw
    sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b ha_lt hb_lt hBd
    hq_odd hq_br hq_ks hq_pf hq_out hflat_margin δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk hsIn hS hA
    hB_err hbk hpm hpb hks

/-- Tail union bound on `tfheRadixBitXorDecodeErrorGame`. -/
theorem succProbability_tfheRadixBitXorDecodeErrorGame_le :
    (tfheRadixBitXorDecodeErrorGame q w b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability ≤
      if w = 0 ∨ k = 0 then 0 else δ_sIn + δ_S + δ_A + δ_B + δ_bk + δ_pm + δ_pb + δ_ksk :=
  succProbability_tfheRadixBitOpDecodeErrorGame_le w (fun u => if u = 1 then 1 else 0) (· ^^^ ·) xor
    (fun _ _ _ _ => by split_ifs <;> omega) (fun _ _ => rfl) (fun _ _ => bitXor_match)
    (fun _ _ => Nat.testBit_xor) B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks sInLaw
    sRLWELaw aErrLaw bErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b ha_lt hb_lt hBd
    hq_odd hq_br hq_ks hq_pf hq_out hflat_margin δ_sIn δ_S δ_A δ_B δ_bk δ_pm δ_pb δ_ksk hsIn hS hA
    hB_err hbk hpm hpb hks
end BitwiseSpecLe

section BitwiseSpecSub
variable {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
  {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
  [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
  [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
  [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
  [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
  [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
  (w B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
  (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
  (val_in : Ω_in → ℤ) (μ_A μ_B : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
  (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
  (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
  (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
  (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
  (hsub_A : w ≠ 0 → k ≠ 0 → ∀ i,
    HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
  (hsub_B : w ≠ 0 → k ≠ 0 → ∀ i,
    HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_B i).toMeasure)
  (hsub_bk : w ≠ 0 → k ≠ 0 → ∀ i idx,
    HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
  (hsub_pm : w ≠ 0 → k ≠ 0 → ∀ idx,
    HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
  (hsub_pb : w ≠ 0 → k ≠ 0 → ∀ idx,
    HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
  (hsub_ks : w ≠ 0 → k ≠ 0 → ∀ jr,
    HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
  (a b : Fin k → ℕ) (ha_lt : w ≠ 0 → ∀ i, a i < 2 ^ w) (hb_lt : w ≠ 0 → ∀ i, b i < 2 ^ w)
  (hBd : w ≠ 0 → k ≠ 0 → 2 ^ w ∣ d) (hq_odd : w ≠ 0 → k ≠ 0 → Odd q)
  (hq_br : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_ks * b_ks))
  (hq_pf : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_pf * b_pf))
  (hq_out : w ≠ 0 → k ≠ 0 → q ≤ 2 ^ (ℓ_out * b_out)) (hflat_margin : w ≠ 0 → k ≠ 0 →
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    2 * (2 * d * max B_in (2 * B_fd) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
      q * (1 + W) < q * (d / 2 ^ w)) (δ_sIn δ_S : ℝ≥0)
  (hsIn : w ≠ 0 → k ≠ 0 → sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
  (hS : w ≠ 0 → k ≠ 0 → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
include hsub_A hsub_B hsub_bk hsub_pm hsub_pb hsub_ks ha_lt hb_lt hBd hq_odd hq_br hq_ks hq_pf
  hq_out hflat_margin hsIn hS

/-- Independent sub-Gaussian specialization of
`succProbability_tfheRadixBitAndDecodeErrorGame_le`, allowing `σ_* = 0` without positivity
hypotheses. -/
theorem succProbability_tfheRadixBitAndDecodeErrorGame_le_of_subgaussian :
    (tfheRadixBitAndDecodeErrorGame q w b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) ((PMF.pi μ_B).map fun ω i => val_in (ω i))
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm) (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a b).succProbability ≤
      if w = 0 ∨ k = 0 then 0 else δ_sIn + δ_S +
        2 * Real.toNNReal ((k : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) :=
  succProbability_tfheRadixBitOpDecodeErrorGame_le_of_subgaussian w
    (fun u => if u = 2 then 1 else 0) (· &&& ·) and (fun _ _ _ _ => by split_ifs <;> omega)
    (fun _ _ => rfl) (fun _ _ => bitAnd_match) (fun _ _ => Nat.testBit_and) B_in b_br b_ks b_pf
    b_out ℓ_out W B_S B_br B_pf B_ks sInLaw sRLWELaw val_in μ_A μ_B σ_in val_bk μ_bk σ_bk val_pm
    μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks hsub_A hsub_B hsub_bk hsub_pm hsub_pb hsub_ks a b
    ha_lt hb_lt hBd hq_odd hq_br hq_ks hq_pf hq_out hflat_margin δ_sIn δ_S hsIn hS

/-- Independent sub-Gaussian specialization of
`succProbability_tfheRadixBitOrDecodeErrorGame_le`, allowing `σ_* = 0` without positivity
hypotheses. -/
theorem succProbability_tfheRadixBitOrDecodeErrorGame_le_of_subgaussian :
    (tfheRadixBitOrDecodeErrorGame q w b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) ((PMF.pi μ_B).map fun ω i => val_in (ω i))
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm) (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a b).succProbability ≤
      if w = 0 ∨ k = 0 then 0 else δ_sIn + δ_S +
        2 * Real.toNNReal ((k : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) :=
  succProbability_tfheRadixBitOpDecodeErrorGame_le_of_subgaussian w
    (fun u => if 1 ≤ u then 1 else 0) (· ||| ·) or (fun _ _ _ _ => by split_ifs <;> omega)
    (fun _ _ => rfl) (fun _ _ => bitOr_match) (fun _ _ => Nat.testBit_or) B_in b_br b_ks b_pf
    b_out ℓ_out W B_S B_br B_pf B_ks sInLaw sRLWELaw val_in μ_A μ_B σ_in val_bk μ_bk σ_bk val_pm
    μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks hsub_A hsub_B hsub_bk hsub_pm hsub_pb hsub_ks a b
    ha_lt hb_lt hBd hq_odd hq_br hq_ks hq_pf hq_out hflat_margin δ_sIn δ_S hsIn hS

/-- Independent sub-Gaussian specialization of
`succProbability_tfheRadixBitXorDecodeErrorGame_le`, allowing `σ_* = 0` without positivity
hypotheses. -/
theorem succProbability_tfheRadixBitXorDecodeErrorGame_le_of_subgaussian :
    (tfheRadixBitXorDecodeErrorGame q w b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) ((PMF.pi μ_B).map fun ω i => val_in (ω i))
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm) (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a b).succProbability ≤
      if w = 0 ∨ k = 0 then 0 else δ_sIn + δ_S +
        2 * Real.toNNReal ((k : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) :=
  succProbability_tfheRadixBitOpDecodeErrorGame_le_of_subgaussian w
    (fun u => if u = 1 then 1 else 0) (· ^^^ ·) xor (fun _ _ _ _ => by split_ifs <;> omega)
    (fun _ _ => rfl) (fun _ _ => bitXor_match) (fun _ _ => Nat.testBit_xor) B_in b_br b_ks b_pf
    b_out ℓ_out W B_S B_br B_pf B_ks sInLaw sRLWELaw val_in μ_A μ_B σ_in val_bk μ_bk σ_bk val_pm
    μ_pm σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks hsub_A hsub_B hsub_bk hsub_pm hsub_pb hsub_ks a b
    ha_lt hb_lt hBd hq_odd hq_br hq_ks hq_pf hq_out hflat_margin δ_sIn δ_S hsIn hS
end BitwiseSpecSub

section BitwiseSpecShift
variable {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q] (hk : k ≠ 0)
  (w B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
  (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
  (aErrLaw bErrLaw : PMF (Fin k → ℤ))
  (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
  (pfksMaskErrLaw pfksBodyErrLaw :
    PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
  (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
  (a b : Fin k → ℕ) (ha_lt : ∀ i, a i < 2 ^ w) (hb_lt : ∀ i, b i < 2 ^ w)
  (ha0 : a ⟨0, Nat.pos_of_ne_zero hk⟩ + 1 < 2 ^ w)
include ha_lt hb_lt ha0

/-- Exact `= 1` failure of `tfheRadixBitAndDecodeErrorGame` under a unit-limb shift. -/
theorem succProbability_tfheRadixBitAndDecodeErrorGame_shift_eq_one
    (hflip : (Nat.ofDigits (2 ^ w) (List.ofFn a) + 1) &&& Nat.ofDigits (2 ^ w) (List.ofFn b) ≠
      Nat.ofDigits (2 ^ w) (List.ofFn a) &&& Nat.ofDigits (2 ^ w) (List.ofFn b))
    (hBd : 2 ^ w ∣ d) (hq_odd : Odd q) (hq_br : q ≤ 2 ^ (ℓ_br * b_br))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out)) (hflat_margin :
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max B_in (2 * B_fd) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + W) < q * (d / 2 ^ w)) (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hB_supp : ∀ e ∈ bErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    (tfheRadixBitAndDecodeErrorGame q w b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * 2 ^ w) : ℕ) : ℤ))) bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability = 1 :=
  succProbability_tfheRadixBitOpDecodeErrorGame_shift_eq_one hk w (fun u => if u = 2 then 1 else 0)
    (· &&& ·) and (fun _ _ => by split_ifs <;> omega) rfl bitAnd_match Nat.testBit_and B_in b_br
    b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw
    pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b ha_lt hb_lt ha0 hflip hBd hq_odd hq_br hq_ks hq_pf
    hq_out hflat_margin hsIn_supp hS_supp hA_supp hB_supp hbk_supp hpm_supp hpb_supp hks_supp

/-- Exact `= 1` failure of `tfheRadixBitOrDecodeErrorGame` under a unit-limb shift. -/
theorem succProbability_tfheRadixBitOrDecodeErrorGame_shift_eq_one
    (hflip : (Nat.ofDigits (2 ^ w) (List.ofFn a) + 1) ||| Nat.ofDigits (2 ^ w) (List.ofFn b) ≠
      Nat.ofDigits (2 ^ w) (List.ofFn a) ||| Nat.ofDigits (2 ^ w) (List.ofFn b))
    (hBd : 2 ^ w ∣ d) (hq_odd : Odd q) (hq_br : q ≤ 2 ^ (ℓ_br * b_br))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out)) (hflat_margin :
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max B_in (2 * B_fd) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + W) < q * (d / 2 ^ w)) (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hB_supp : ∀ e ∈ bErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    (tfheRadixBitOrDecodeErrorGame q w b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * 2 ^ w) : ℕ) : ℤ))) bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability = 1 :=
  succProbability_tfheRadixBitOpDecodeErrorGame_shift_eq_one hk w (fun u => if 1 ≤ u then 1 else 0)
    (· ||| ·) or (fun _ _ => by split_ifs <;> omega) rfl bitOr_match Nat.testBit_or B_in b_br
    b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw
    pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b ha_lt hb_lt ha0 hflip hBd hq_odd hq_br hq_ks hq_pf
    hq_out hflat_margin hsIn_supp hS_supp hA_supp hB_supp hbk_supp hpm_supp hpb_supp hks_supp

/-- Exact `= 1` failure of `tfheRadixBitXorDecodeErrorGame` under a unit-limb shift: requires no
extra condition on `a` or `b` because `x ↦ x ^^^ b_val` is injective. -/
theorem succProbability_tfheRadixBitXorDecodeErrorGame_shift_eq_one
    (hBd : 2 ^ w ∣ d) (hq_odd : Odd q) (hq_br : q ≤ 2 ^ (ℓ_br * b_br))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out)) (hflat_margin :
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max B_in (2 * B_fd) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + W) < q * (d / 2 ^ w)) (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hB_supp : ∀ e ∈ bErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    (tfheRadixBitXorDecodeErrorGame q w b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * 2 ^ w) : ℕ) : ℤ))) bErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b).succProbability = 1 :=
  succProbability_tfheRadixBitOpDecodeErrorGame_shift_eq_one hk w (fun u => if u = 1 then 1 else 0)
    (· ^^^ ·) xor (fun _ _ => by split_ifs <;> omega) rfl bitXor_match Nat.testBit_xor B_in b_br
    b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bErrLaw bkErrLaw
    pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a b ha_lt hb_lt ha0 (fun h => by
      have := congrArg (· ^^^ Nat.ofDigits (2 ^ w) (List.ofFn b)) h
      simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
      omega) hBd hq_odd hq_br hq_ks hq_pf hq_out hflat_margin hsIn_supp hS_supp hA_supp hB_supp
    hbk_supp hpm_supp hpb_supp hks_supp
end BitwiseSpecShift

/-! ### 4. Constant-Amount Logical Shifts (`tfheRadixShl`, `tfheRadixShr`) -/

/-- Probabilistic decoding-error game for `tfheRadixShl`: returns `true` iff any output limb fails
to decode to `(a_val * 2 ^ s) % 2 ^ (w * k)`. Short-circuits only on genuinely zero-error
`w * k ≤ s` (never on `s = 0` when `0 < w * k`). -/
@[expose] noncomputable def tfheRadixShlDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (w s b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a : Fin k → ℕ) : Game :=
  if w * k ≤ s then pure false
  else do
    let B := 2 ^ w
    let s_in ← sInLaw
    let S ← sRLWELaw
    let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_A ← aErrLaw
    let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
    let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
    let mk := fun i => lweEncrypt (binarySecret q s_in) (a_A i)
      (((a i * (q / (2 * B)) : ℕ) : ZMod q) + (e_A i : ZMod q))
    let N := (Nat.ofDigits B (List.ofFn a) * 2 ^ s) % 2 ^ (w * k)
    let res := tfheRadixShl w s b_br b_ks b_pf b_out ℓ_out cbk ksk mk
    pure (decide (¬ ∀ i : Fin k,
      ZMod.modulusSwitch (2 * B) ((res.get i).phase (binarySecret q s_in)) =
        (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))))

/-- Probabilistic decoding-error game for `tfheRadixShr`: returns `true` iff any output limb fails
to decode to `a_val / 2 ^ s`. Short-circuits only on unconditionally zero-error `w = 0 ∨ k = 0`
(executing honestly whenever `w ≠ 0 ∧ k ≠ 0`, even when `w * k ≤ s` or `s = 0`). -/
@[expose] noncomputable def tfheRadixShrDecodeErrorGame {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (w s b_br b_ks b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a : Fin k → ℕ) : Game :=
  if w = 0 ∨ k = 0 then pure false
  else do
    let B := 2 ^ w
    let s_in ← sInLaw
    let S ← sRLWELaw
    let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
    let e_A ← aErrLaw
    let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
    let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
    let mk := fun i => lweEncrypt (binarySecret q s_in) (a_A i)
      (((a i * (q / (2 * B)) : ℕ) : ZMod q) + (e_A i : ZMod q))
    let N := Nat.ofDigits B (List.ofFn a) / 2 ^ s
    let res := tfheRadixShr w s b_br b_ks b_pf b_out ℓ_out cbk ksk mk
    pure (decide (¬ ∀ i : Fin k,
      ZMod.modulusSwitch (2 * B) ((res.get i).phase (binarySecret q s_in)) =
        (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))))

private theorem hw_of_lt_mul {w s k : ℕ} (h : s < w * k) : w ≠ 0 := fun h0 => by
  simp only [h0, zero_mul] at h
  exact (Nat.not_lt_zero s h).elim

private theorem hk_of_lt_mul {w s k : ℕ} (h : s < w * k) : k ≠ 0 := fun h0 => by
  simp only [h0, mul_zero] at h
  exact (Nat.not_lt_zero s h).elim

private theorem succProbability_radixShift_le {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ}
    [NeZero q] (w s B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ) (hlt : s < w * k)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a : Fin k → ℕ)
    (op : CircuitBootKey n d q ℓ_br ℓ_pf → LWEKeySwitchKey d n q ℓ_ks →
      (Fin k → LWECiphertext n q) → Vector (LWECiphertext n q) k)
    (N : ℕ) (ha_lt : s < w * k → ∀ i, a i < 2 ^ w)
    (hq_odd : s < w * k → Odd q)
    (hq_br : s < w * k → q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : s < w * k → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : s < w * k → q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : s < w * k → q ≤ 2 ^ (ℓ_out * b_out))
    (hflat_margin : s < w * k →
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max B_in (2 * B_fd) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + W) < q * (d / 2 ^ w))
    (hcorrect : s < w * k → ∀ (s_in : Fin n → Bool) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
      (ksk : LWEKeySwitchKey d n q ℓ_ks) (ctA : Fin k → LWECiphertext n q),
      ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk →
      (2 * (2 * d * max B_in (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
            b_pf ℓ_pf B_pf b_out ℓ_out) +
          (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w)) →
      (∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (ctA i) (a i)) →
      ∃ res : Fin k → ℕ, (∀ i, res i < 2 ^ w) ∧
        (∀ i, EncryptsLimb (2 * 2 ^ w) s_in (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S
          b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out) ((op cbk ksk ctA).get i) (res i)) ∧
        Nat.ofDigits (2 ^ w) (List.ofFn res) = N)
    (δ_sIn δ_S δ_A δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (hsIn : s < w * k → sInLaw.toOuterMeasure {s' | ¬ BitString.weight s' ≤ W} ≤ δ_sIn)
    (hS : s < w * k → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hA : s < w * k → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A)
    (hbk : s < w * k → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : s < w * k → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : s < w * k → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : s < w * k → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk) :
    Game.succProbability (do
      let B := 2 ^ w
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_A ← aErrLaw
      let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw
      let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
      let res := op cbk ksk fun i => lweEncrypt (binarySecret q s_in) (a_A i)
        (((a i * (q / (2 * B)) : ℕ) : ZMod q) + (e_A i : ZMod q))
      pure (decide (¬ ∀ i : Fin k, ZMod.modulusSwitch (2 * B)
        ((res.get i).phase (binarySecret q s_in)) = (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))))) ≤
      δ_sIn + δ_S + δ_A + δ_bk + δ_pm + δ_pb + δ_ksk := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  refine (toOuterMeasure_radixSingleNoCin_le (q := q) (k := k) (2 ^ w) b_br b_ks b_pf W B_S
    B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a
    {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} δ_sIn δ_S δ_A δ_bk δ_pm δ_pb δ_ksk {true}
    (fun s_in A cbk ksk => decide (¬ ∀ i : Fin k, ZMod.modulusSwitch (2 * 2 ^ w)
      (((op cbk ksk A).get i).phase (binarySecret q s_in)) =
        (((N / (2 ^ w) ^ i.val) % 2 ^ w : ℕ) : ZMod (2 * 2 ^ w))))
    (hsIn hlt) (hS hlt) (hA hlt) (hbk hlt) (hpm hlt) (hpb hlt) (hks hlt) ?_).trans_eq
    (by simp only [ENNReal.coe_add])
  intro s_in S a_A e_A cbk ksk hW hS' he_A hcbk hksk
  have hm := margin_of_flat_margin
    (by simpa using Nat.pow_le_pow_right two_pos (Nat.pos_of_ne_zero (hw_of_lt_mul hlt)))
    ((Nat.le_mul_of_pos_left _ two_pos).trans (le_max_right B_in _)) (hflat_margin hlt)
  have hfw := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
    (Nat.add_le_add_left hW 1)) _) (hflat_margin hlt)
  have hbud := budget_of_flat_margin
    ((Nat.le_mul_of_pos_left _ two_pos).trans (le_max_right B_in _)) (hflat_margin hlt)
  obtain ⟨res, hres_lt, hres_enc, hres_val⟩ := hcorrect hlt s_in cbk ksk _
    (validFDPBSKeys_of_parts (hq_odd hlt) (hq_br hlt) (hq_ks hlt)
      (hq_pf hlt) (hq_out hlt) hW hS' hcbk hksk hm) hfw fun i => encryptsLimb_of_lweEncrypt
      (lt_of_lt_of_le (ha_lt hlt i) (Nat.le_mul_of_pos_left _ two_pos)) (not_not.mp he_A i)
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, not_not]
  exact fun i => (encryptsLimb_decode (hres_enc i) hbud).trans
    (by rw [← hres_val, Nat.ofDigits_ofFn_div_mod res hres_lt i])

private theorem succProbability_radixShift_shift_eq_one {n d q ℓ_br ℓ_ks ℓ_pf k w s : ℕ}
    [NeZero q] (hlt : s < w * k)
    (B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (aErrLaw : PMF (Fin k → ℤ))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a : Fin k → ℕ)
    (op : CircuitBootKey n d q ℓ_br ℓ_pf → LWEKeySwitchKey d n q ℓ_ks →
      (Fin k → LWECiphertext n q) → Vector (LWECiphertext n q) k)
    (N : ℕ) (hN_lt : N < (2 ^ w) ^ k) (f : ℕ → ℕ)
    (hflip : f (Nat.ofDigits (2 ^ w) (List.ofFn a) + 1) ≠ N) (ha_lt : ∀ i, a i < 2 ^ w)
    (ha0 : a ⟨0, Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hlt)⟩ + 1 < 2 ^ w)
    (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf)) (hq_out : q ≤ 2 ^ (ℓ_out * b_out)) (hflat_margin :
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max B_in (2 * B_fd) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + W) < q * (d / 2 ^ w))
    (hcorrect : ∀ (a' : Fin k → ℕ) (s_in : Fin n → Bool) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
      (ksk : LWEKeySwitchKey d n q ℓ_ks) (ctA : Fin k → LWECiphertext n q),
      ValidFDPBSKeys b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf s_in cbk ksk →
      (2 * (2 * d * max B_in (2 * fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks
            b_pf ℓ_pf B_pf b_out ℓ_out) +
          (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + BitString.weight s_in) < q * (d / 2 ^ w)) →
      (∀ i, a' i < 2 ^ w) → (∀ i, EncryptsLimb (2 * 2 ^ w) s_in B_in (ctA i) (a' i)) →
      ∃ res : Fin k → ℕ, (∀ i, res i < 2 ^ w) ∧
        (∀ i, EncryptsLimb (2 * 2 ^ w) s_in (fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S
          b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf b_out ℓ_out) ((op cbk ksk ctA).get i) (res i)) ∧
        Nat.ofDigits (2 ^ w) (List.ofFn res) = f (Nat.ofDigits (2 ^ w) (List.ofFn a')))
    (hsIn_supp : ∀ s' ∈ sInLaw.support, BitString.weight s' ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hlt)⟩
    Game.succProbability (do
      let B := 2 ^ w
      let s_in ← sInLaw
      let S ← sRLWELaw
      let a_A ← PMF.uniformOfFintype (Fin k → Fin n → ZMod q)
      let e_A ← aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * B) : ℕ) : ℤ))
      let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw
        pfksBodyErrLaw
      let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
      let res := op cbk ksk fun i => lweEncrypt (binarySecret q s_in) (a_A i)
        (((a i * (q / (2 * B)) : ℕ) : ZMod q) + (e_A i : ZMod q))
      pure (decide (¬ ∀ i : Fin k, ZMod.modulusSwitch (2 * B)
        ((res.get i).phase (binarySecret q s_in)) =
          (((N / B ^ i.val) % B : ℕ) : ZMod (2 * B))))) = 1 := by
  intro i0
  have hmargin := margin_of_flat_margin
    (by simpa using Nat.pow_le_pow_right two_pos (Nat.pos_of_ne_zero (hw_of_lt_mul hlt)))
    ((Nat.le_mul_of_pos_left _ two_pos).trans (le_max_right B_in _)) hflat_margin
  have hbud := budget_of_flat_margin
    ((Nat.le_mul_of_pos_left _ two_pos).trans (le_max_right B_in _)) hflat_margin
  refine succProbability_radixSingle_shift_eq_one (q := q) (k := k) (hk_of_lt_mul hlt) (2 ^ w)
    B_in b_br b_ks b_pf W B_S B_br B_pf B_ks sInLaw sRLWELaw aErrLaw bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw a
    (fun s_in A cbk ksk => decide (¬ ∀ i : Fin k, ZMod.modulusSwitch (2 * 2 ^ w)
      (((op cbk ksk A).get i).phase (binarySecret q s_in)) =
        (((N / (2 ^ w) ^ i.val) % 2 ^ w : ℕ) : ZMod (2 * 2 ^ w))))
    ha_lt ha0 hsIn_supp hS_supp hA_supp hbk_supp hpm_supp hpb_supp hks_supp ?_
  intro _ a' s_in S a_A e₀ cbk ksk ha'_lt hW hS' hcbk hksk ctA hA_enc
  have hfw := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q
    (Nat.add_le_add_left hW 1)) _) hflat_margin
  obtain ⟨res', hres'_lt, hres'_enc, hres'_val⟩ := hcorrect a' s_in cbk ksk ctA
    (validFDPBSKeys_of_parts hq_odd hq_br hq_ks hq_pf hq_out hW hS' hcbk hksk hmargin)
    hfw ha'_lt hA_enc
  simp only [decide_eq_true_eq]
  intro hall
  have hid := ofDigits_eq_of_decode_eq hres'_lt hN_lt
    fun i => (encryptsLimb_decode (hres'_enc i) hbud).symm.trans (hall i)
  rw [hres'_val, Cslib.ForMathlib.Nat.ofDigits_ofFn_update_zero_succ (hk_of_lt_mul hlt) a] at hid
  exact hflip hid

section ShiftLe
variable {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
  (w s B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
  (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (aErrLaw : PMF (Fin k → ℤ))
  (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
  (pfksMaskErrLaw pfksBodyErrLaw :
    PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
  (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a : Fin k → ℕ)
  (ha_lt : s < w * k → ∀ i, a i < 2 ^ w) (hBd : s < w * k → 2 ^ w ∣ d)
  (hq_odd : s < w * k → Odd q) (hq_br : s < w * k → q ≤ 2 ^ (ℓ_br * b_br))
  (hq_ks : s < w * k → q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pf : s < w * k → q ≤ 2 ^ (ℓ_pf * b_pf))
  (hq_out : s < w * k → q ≤ 2 ^ (ℓ_out * b_out)) (hflat_margin : s < w * k →
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    2 * (2 * d * max B_in (2 * B_fd) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
      q * (1 + W) < q * (d / 2 ^ w)) (δ_sIn δ_S δ_A δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
  (hsIn : s < w * k → sInLaw.toOuterMeasure {s' | ¬ BitString.weight s' ≤ W} ≤ δ_sIn)
  (hS : s < w * k → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
  (hA : s < w * k → aErrLaw.toOuterMeasure {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A)
  (hbk : s < w * k → bkErrLaw.toOuterMeasure
    {err | ¬ ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
  (hpm : s < w * k → pfksMaskErrLaw.toOuterMeasure
    {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
      ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm) (hpb : s < w * k → pfksBodyErrLaw.toOuterMeasure
    {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
      ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
  (hks : s < w * k → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk)
include ha_lt hBd hq_odd hq_br hq_ks hq_pf hq_out hflat_margin hsIn hS hA hbk hpm hpb hks

/-- Tail union bound on `tfheRadixShlDecodeErrorGame`, guarding every hypothesis sharply on
`s < w * k →`. -/
theorem succProbability_tfheRadixShlDecodeErrorGame_le :
    (tfheRadixShlDecodeErrorGame q w s b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a).succProbability ≤
      if w * k ≤ s then 0 else δ_sIn + δ_S + δ_A + δ_bk + δ_pm + δ_pb + δ_ksk := by
  by_cases hswk : w * k ≤ s
  · refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    simp [tfheRadixShlDecodeErrorGame, hswk]
  · have hlt : s < w * k := Nat.lt_of_not_ge hswk
    simp only [tfheRadixShlDecodeErrorGame, hswk, ↓reduceIte]
    exact succProbability_radixShift_le w s B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks
      hlt sInLaw sRLWELaw aErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a
      (tfheRadixShl w s b_br b_ks b_pf b_out ℓ_out)
      ((Nat.ofDigits (2 ^ w) (List.ofFn a) * 2 ^ s) % 2 ^ (w * k))
      ha_lt hq_odd hq_br hq_ks hq_pf hq_out hflat_margin
      (fun hlt s_in cbk ksk ctA hval hfw hA_enc =>
        tfheRadixShl_correct w s B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
          (fun _ => hBd hlt) s_in cbk ksk (fun _ => hval) (fun _ => hfw) ctA a (ha_lt hlt) hA_enc)
      δ_sIn δ_S δ_A δ_bk δ_pm δ_pb δ_ksk hsIn hS hA hbk hpm hpb hks

omit ha_lt in
/-- Tail union bound on `tfheRadixShrDecodeErrorGame`, guarding `ha_lt` on `w ≠ 0 →` (so full-width
shifts `w * k ≤ s` with `w ≠ 0 ∧ k ≠ 0` prove `0` honestly without short-circuiting) and all other
premises sharply on `s < w * k →`. -/
theorem succProbability_tfheRadixShrDecodeErrorGame_le (ha_lt : w ≠ 0 → ∀ i, a i < 2 ^ w) :
    (tfheRadixShrDecodeErrorGame q w s b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw aErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a).succProbability ≤
      if w * k ≤ s then 0 else δ_sIn + δ_S + δ_A + δ_bk + δ_pm + δ_pb + δ_ksk := by
  by_cases hswk : w * k ≤ s
  · refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    by_cases hwk0 : w = 0 ∨ k = 0
    · simp [tfheRadixShrDecodeErrorGame, hwk0, hswk]
    · obtain ⟨hw, hk⟩ := not_or.mp hwk0
      have hN0 : Nat.ofDigits (2 ^ w) (List.ofFn a) / 2 ^ s = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.ofDigits_ofFn_lt a (ha_lt hw))
          (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos hswk))
      simp only [tfheRadixShrDecodeErrorGame, hw, hk, or_self, ↓reduceIte, hswk, pmf_norm]
      refine PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
        PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
        PMF.toOuterMeasure_bind_le _ _ _ fun _ => PMF.toOuterMeasure_bind_le _ _ _ fun _ => ?_
      simp [tfheRadixShr, hswk, hN0, lweConst, LWECiphertext.phase, ZMod.modulusSwitch,
        Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
  · have hlt : s < w * k := Nat.lt_of_not_ge hswk
    simp only [tfheRadixShrDecodeErrorGame, hw_of_lt_mul hlt, hk_of_lt_mul hlt, or_self, hswk,
      ↓reduceIte]
    exact succProbability_radixShift_le w s B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks
      hlt sInLaw sRLWELaw aErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a
      (tfheRadixShr w s b_br b_ks b_pf b_out ℓ_out) (Nat.ofDigits (2 ^ w) (List.ofFn a) / 2 ^ s)
      (fun h => ha_lt (hw_of_lt_mul h)) hq_odd hq_br hq_ks hq_pf hq_out hflat_margin
      (fun h s_in cbk ksk ctA hval hfw hA_enc =>
        tfheRadixShr_correct w s B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
          (fun _ => hBd h) s_in cbk ksk (fun _ => hval) (fun _ => hfw) ctA a
          (ha_lt (hw_of_lt_mul h)) hA_enc)
      δ_sIn δ_S δ_A δ_bk δ_pm δ_pb δ_ksk hsIn hS hA hbk hpm hpb hks
end ShiftLe

section ShiftSub
variable {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d] [NeZero q]
  {Ω_in Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
  [Finite Ω_in] [MeasurableSpace Ω_in] [MeasurableSingletonClass Ω_in]
  [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
  [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
  [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
  [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
  (w s B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
  (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
  (val_in : Ω_in → ℤ) (μ_A : Fin k → PMF Ω_in) (σ_in : ℝ≥0)
  (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
  (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
  (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
  (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0) (hsub_A : s < w * k → ∀ i,
    HasSubgaussianMGF (fun x => (val_in x : ℝ)) (σ_in ^ 2) (μ_A i).toMeasure)
  (hsub_bk : s < w * k → ∀ i idx,
    HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
  (hsub_pm : s < w * k → ∀ idx,
    HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
  (hsub_pb : s < w * k → ∀ idx,
    HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
  (hsub_ks : s < w * k → ∀ jr,
    HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
  (a : Fin k → ℕ) (ha_lt : s < w * k → ∀ i, a i < 2 ^ w) (hBd : s < w * k → 2 ^ w ∣ d)
  (hq_odd : s < w * k → Odd q) (hq_br : s < w * k → q ≤ 2 ^ (ℓ_br * b_br))
  (hq_ks : s < w * k → q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pf : s < w * k → q ≤ 2 ^ (ℓ_pf * b_pf))
  (hq_out : s < w * k → q ≤ 2 ^ (ℓ_out * b_out)) (hflat_margin : s < w * k →
    let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
      b_out ℓ_out
    2 * (2 * d * max B_in (2 * B_fd) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
      q * (1 + W) < q * (d / 2 ^ w)) (δ_sIn δ_S : ℝ≥0)
  (hsIn : s < w * k → sInLaw.toOuterMeasure {s' | ¬ BitString.weight s' ≤ W} ≤ δ_sIn)
  (hS : s < w * k → sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
include hsub_A hsub_bk hsub_pm hsub_pb hsub_ks ha_lt hBd hq_odd hq_br hq_ks hq_pf hq_out
  hflat_margin hsIn hS

omit [NeZero d] [NeZero q] ha_lt hBd hq_odd hq_br hq_ks hq_pf hq_out hflat_margin hsIn hS in
private theorem succProbability_radixShift_le_of_sub (g : Game)
    (hg0 : w * k ≤ s → g.succProbability ≤ 0)
    (hgle : ∀ (δ_A δ_bk δ_pm δ_pb δ_ksk : ℝ≥0),
      (s < w * k → ((PMF.pi μ_A).map fun ω i => val_in (ω i)).toOuterMeasure
        {e | ¬ ∀ i, |e i| ≤ (B_in : ℤ)} ≤ δ_A) →
      (s < w * k → (bkErrLawOfCoeff val_bk μ_bk).toOuterMeasure
        {err | ¬ ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk) →
      (s < w * k → (pfksErrLawOfCoeff val_pm μ_pm).toOuterMeasure
        {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)}
        ≤ δ_pm) →
      (s < w * k → (pfksErrLawOfCoeff val_pb μ_pb).toOuterMeasure
        {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)}
        ≤ δ_pb) →
      (s < w * k → ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))).toOuterMeasure
        {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk) →
      g.succProbability ≤ if w * k ≤ s then 0 else δ_sIn + δ_S + δ_A + δ_bk + δ_pm + δ_pb + δ_ksk) :
    g.succProbability ≤ if w * k ≤ s then 0 else δ_sIn + δ_S +
      Real.toNNReal ((k : ℝ) * (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
      Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
        (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
      Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
        (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
      Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
        (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
      Real.toNNReal ((d * ℓ_ks : ℝ) *
        (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) := by
  by_cases hswk : w * k ≤ s
  · simpa only [hswk, ↓reduceIte] using hg0 hswk
  · have hlt : s < w * k := Nat.lt_of_not_ge hswk
    obtain ⟨hA', hbk', hpm', hpb', hks'⟩ := toOuterMeasure_singleSubgaussian_le (q := 0)
      B_in B_br B_pf B_ks val_in μ_A σ_in val_bk μ_bk σ_bk val_pm μ_pm σ_pm val_pb μ_pb σ_pb
      val_ks μ_ks σ_ks (fun _ => hsub_A hlt) (fun _ => hsub_bk hlt) (fun _ => hsub_pm hlt)
      (fun _ => hsub_pb hlt) (fun _ => hsub_ks hlt)
    exact hgle _ _ _ _ _ (fun _ => hA' (hk_of_lt_mul hlt)) (fun _ => hbk' (hk_of_lt_mul hlt))
      (fun _ => hpm' (hk_of_lt_mul hlt)) (fun _ => hpb' (hk_of_lt_mul hlt))
      (fun _ => hks' (hk_of_lt_mul hlt))

/-- Independent sub-Gaussian specialization of `succProbability_tfheRadixShlDecodeErrorGame_le`,
allowing `σ_* = 0` without positivity hypotheses. -/
theorem succProbability_tfheRadixShlDecodeErrorGame_le_of_subgaussian :
    (tfheRadixShlDecodeErrorGame q w s b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) (bkErrLawOfCoeff val_bk μ_bk)
      (pfksErrLawOfCoeff val_pm μ_pm) (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a).succProbability ≤
      if w * k ≤ s then 0 else δ_sIn + δ_S +
        Real.toNNReal ((k : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) :=
  succProbability_radixShift_le_of_sub (n := n) (d := d) (ℓ_br := ℓ_br) (ℓ_ks := ℓ_ks)
    (ℓ_pf := ℓ_pf) (k := k) w s B_in B_br B_pf B_ks val_in μ_A σ_in val_bk μ_bk σ_bk val_pm μ_pm
    σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks hsub_A hsub_bk hsub_pm hsub_pb hsub_ks δ_sIn δ_S _
    (fun h => by simp [tfheRadixShlDecodeErrorGame, h, Game.succProbability_pure_false])
    fun _ _ _ _ _ hA hbk hpm hpb hks =>
      succProbability_tfheRadixShlDecodeErrorGame_le w s B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br
        B_pf B_ks sInLaw sRLWELaw _ _ _ _ _ a ha_lt hBd hq_odd hq_br hq_ks hq_pf hq_out hflat_margin
        δ_sIn δ_S _ _ _ _ _ hsIn hS hA hbk hpm hpb hks

omit ha_lt in
/-- Independent sub-Gaussian specialization of `succProbability_tfheRadixShrDecodeErrorGame_le`,
allowing `σ_* = 0` without positivity hypotheses. -/
theorem succProbability_tfheRadixShrDecodeErrorGame_le_of_subgaussian
    (ha_lt : w ≠ 0 → ∀ i, a i < 2 ^ w) :
    (tfheRadixShrDecodeErrorGame q w s b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      ((PMF.pi μ_A).map fun ω i => val_in (ω i)) (bkErrLawOfCoeff val_bk μ_bk)
      (pfksErrLawOfCoeff val_pm μ_pm) (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) a).succProbability ≤
      if w * k ≤ s then 0 else δ_sIn + δ_S +
        Real.toNNReal ((k : ℝ) *
          (2 * Real.exp (-((B_in + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_in : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
          (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
        Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
          (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
        Real.toNNReal ((d * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2)))) :=
  succProbability_radixShift_le_of_sub (n := n) (d := d) (ℓ_br := ℓ_br) (ℓ_ks := ℓ_ks)
    (ℓ_pf := ℓ_pf) (k := k) w s B_in B_br B_pf B_ks val_in μ_A σ_in val_bk μ_bk σ_bk val_pm μ_pm
    σ_pm val_pb μ_pb σ_pb val_ks μ_ks σ_ks hsub_A hsub_bk hsub_pm hsub_pb hsub_ks δ_sIn δ_S _
    (fun hswk => by
      simpa only [hswk, ↓reduceIte] using succProbability_tfheRadixShrDecodeErrorGame_le w s B_in
        b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks sInLaw sRLWELaw _ _ _ _ _ a hBd hq_odd
        hq_br hq_ks hq_pf hq_out hflat_margin 0 0 0 0 0 0 0 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) ha_lt)
    fun _ _ _ _ _ hA hbk hpm hpb hks =>
      succProbability_tfheRadixShrDecodeErrorGame_le w s B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br
        B_pf B_ks sInLaw sRLWELaw _ _ _ _ _ a hBd hq_odd hq_br hq_ks hq_pf hq_out hflat_margin
        δ_sIn δ_S _ _ _ _ _ hsIn hS hA hbk hpm hpb hks ha_lt
end ShiftSub

section ShiftEqOne
variable {n d q ℓ_br ℓ_ks ℓ_pf k w s : ℕ} [NeZero d] [NeZero q] (hlt : s < w * k)
  (B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf B_ks : ℕ)
  (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (aErrLaw : PMF (Fin k → ℤ))
  (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
  (pfksMaskErrLaw pfksBodyErrLaw :
    PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
  (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (a : Fin k → ℕ) (ha_lt : ∀ i, a i < 2 ^ w)
  (ha0 : a ⟨0, Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hlt)⟩ + 1 < 2 ^ w)
include ha_lt ha0

/-- Exact `= 1` failure of `tfheRadixShlDecodeErrorGame` under a unit-limb shift `q / (2 * 2 ^ w)`
on limb `0` of `aErrLaw` (`s < w * k`, `a 0 + 1 < 2 ^ w`; no extra condition on `a` or `s`). -/
theorem succProbability_tfheRadixShlDecodeErrorGame_shift_eq_one
    (hBd : 2 ^ w ∣ d) (hq_odd : Odd q) (hq_br : q ≤ 2 ^ (ℓ_br * b_br))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out)) (hflat_margin :
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max B_in (2 * B_fd) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + W) < q * (d / 2 ^ w)) (hsIn_supp : ∀ s' ∈ sInLaw.support, BitString.weight s' ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hlt)⟩
    (tfheRadixShlDecodeErrorGame q w s b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * 2 ^ w) : ℕ) : ℤ)))
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a).succProbability = 1 := by
  intro i0
  simp only [tfheRadixShlDecodeErrorGame, not_le.mpr hlt, ↓reduceIte]
  exact succProbability_radixShift_shift_eq_one hlt B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf
    B_ks sInLaw sRLWELaw aErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a
    (tfheRadixShl w s b_br b_ks b_pf b_out ℓ_out)
    ((Nat.ofDigits (2 ^ w) (List.ofFn a) * 2 ^ s) % 2 ^ (w * k)) (by
      rw [← pow_mul]
      exact Nat.mod_lt _ (Nat.two_pow_pos _))
    (fun x => (x * 2 ^ s) % 2 ^ (w * k)) (by
      rw [Nat.add_mul, one_mul, Nat.add_mod,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two hlt)]
      have h2s_pos : 0 < 2 ^ s := Nat.two_pow_pos s
      have hmod_lt := Nat.mod_lt (Nat.ofDigits (2 ^ w) (List.ofFn a) * 2 ^ s)
        (Nat.two_pow_pos (w * k))
      have h2s_lt := Nat.pow_lt_pow_right one_lt_two hlt
      by_cases hsum : (Nat.ofDigits (2 ^ w) (List.ofFn a) * 2 ^ s) % 2 ^ (w * k) + 2 ^ s <
          2 ^ (w * k)
      · rw [Nat.mod_eq_of_lt hsum]
        omega
      · rw [Nat.mod_eq_sub_mod (not_lt.mp hsum), Nat.mod_eq_of_lt (by omega)]
        omega)
    ha_lt ha0 hq_odd hq_br hq_ks hq_pf hq_out hflat_margin
    (fun a' s_in cbk ksk ctA hval hfw ha'_lt hA_enc =>
      tfheRadixShl_correct w s B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
        (fun _ => hBd) s_in cbk ksk (fun _ => hval) (fun _ => hfw) ctA a' ha'_lt hA_enc)
    hsIn_supp hS_supp hA_supp hbk_supp hpm_supp hpb_supp hks_supp

/-- Exact `= 1` failure of `tfheRadixShrDecodeErrorGame` under a unit-limb shift `q / (2 * 2 ^ w)`
on limb `0` of `aErrLaw` (`s < w * k`, `a 0 + 1 < 2 ^ w`, and exact flip
`(a_val + 1) / 2 ^ s ≠ a_val / 2 ^ s`). -/
theorem succProbability_tfheRadixShrDecodeErrorGame_shift_eq_one
    (hflip : (Nat.ofDigits (2 ^ w) (List.ofFn a) + 1) / 2 ^ s ≠
      Nat.ofDigits (2 ^ w) (List.ofFn a) / 2 ^ s)
    (hBd : 2 ^ w ∣ d) (hq_odd : Odd q) (hq_br : q ≤ 2 ^ (ℓ_br * b_br))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out)) (hflat_margin :
      let B_fd := fullDomainPBSNoiseBound n d b_br ℓ_br B_br B_S b_ks ℓ_ks B_ks b_pf ℓ_pf B_pf
        b_out ℓ_out
      2 * (2 * d * max B_in (2 * B_fd) + (2 * 2 ^ w - 1) * (d / 2 ^ w) * (q % (2 * 2 ^ w))) +
        q * (1 + W) < q * (d / 2 ^ w)) (hsIn_supp : ∀ s' ∈ sInLaw.support, BitString.weight s' ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (hA_supp : ∀ e ∈ aErrLaw.support, ∀ i, |e i| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ)) :
    let i0 : Fin k := ⟨0, Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hlt)⟩
    (tfheRadixShrDecodeErrorGame q w s b_br b_ks b_pf b_out ℓ_out sInLaw sRLWELaw
      (aErrLaw.map fun e => Function.update e i0 (e i0 + ((q / (2 * 2 ^ w) : ℕ) : ℤ)))
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a).succProbability = 1 := by
  intro i0
  simp only [tfheRadixShrDecodeErrorGame, hw_of_lt_mul hlt, hk_of_lt_mul hlt, or_self, ↓reduceIte]
  exact succProbability_radixShift_shift_eq_one hlt B_in b_br b_ks b_pf b_out ℓ_out W B_S B_br B_pf
    B_ks sInLaw sRLWELaw aErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw a
    (tfheRadixShr w s b_br b_ks b_pf b_out ℓ_out) (Nat.ofDigits (2 ^ w) (List.ofFn a) / 2 ^ s)
    (lt_of_le_of_lt (Nat.div_le_self _ (2 ^ s)) (Nat.ofDigits_ofFn_lt a ha_lt)) (· / 2 ^ s) hflip
    ha_lt ha0 hq_odd hq_br hq_ks hq_pf hq_out hflat_margin
    (fun a' s_in cbk ksk ctA hval hfw ha'_lt hA_enc =>
      tfheRadixShr_correct w s B_in b_br b_ks b_pf b_out ℓ_out B_br B_S B_ks B_pf
        (fun _ => hBd) s_in cbk ksk (fun _ => hval) (fun _ => hfw) ctA a' ha'_lt hA_enc)
    hsIn_supp hS_supp hA_supp hbk_supp hpm_supp hpb_supp hks_supp
end ShiftEqOne

/-! ### 5. Concrete Non-Degenerate and Boundary Witnesses -/

private def witBW_rad (b : Bool) : ℤ := if b then 1 else -1
private noncomputable abbrev witBW_u : PMF Bool := PMF.uniformOfFintype Bool

private noncomputable def witBW_sInLaw : PMF (Fin 2 → Bool) :=
  witBW_u.map fun b => if b then ![true, false] else ![false, true]

private noncomputable def witBW_sRLWELaw : PMF (Negacyclic ℤ 16) :=
  (PMF.pi fun _ : Fin 16 => witBW_u).map fun ω => Negacyclic.ofCoeffs fun r => witBW_rad (ω r)

private noncomputable def witBW_vecErrLaw : PMF (Fin 2 → ℤ) :=
  (PMF.pi fun _ : Fin 2 => witBW_u).map fun ω i => witBW_rad (ω i)

private noncomputable def witBW_bkLaw :=
  bkErrLawOfCoeff (n := 2) (d := 16) (ℓ := 35) witBW_rad (fun _ _ => witBW_u)

private noncomputable def witBW_pfksLaw :=
  pfksErrLawOfCoeff (n := 16) (d := 16) (ℓ := 35) witBW_rad (fun _ => witBW_u)

private noncomputable def witBW_kskLaw : PMF (Fin 16 → Fin 35 → ℤ) :=
  (PMF.pi fun _ : Fin 16 × Fin 35 => witBW_u).map fun ω j r => witBW_rad (ω (j, r))

private theorem witBW_abs_rad (b : Bool) : |witBW_rad b| ≤ (5 : ℤ) := by
  cases b <;> decide

private theorem witBW_supps :
    (∀ s ∈ witBW_sInLaw.support, BitString.weight s ≤ 1) ∧
    (∀ S ∈ witBW_sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (1 : ℤ)) ∧
    (∀ e ∈ witBW_vecErrLaw.support, ∀ i, |e i| ≤ (5 : ℤ)) ∧ (∀ err ∈ witBW_bkLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ (5 : ℤ) ∧ |(err.2 i j).coeffs r| ≤ (5 : ℤ)) ∧
    (∀ err ∈ witBW_pfksLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ (5 : ℤ)) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ (5 : ℤ)) ∧
    (∀ err ∈ witBW_kskLaw.support, ∀ j r, |err j r| ≤ (5 : ℤ)) :=
  ⟨fun _ h => by
     supp_cases h [witBW_sInLaw] with ⟨b, _, rfl⟩
     cases b <;> decide,
   fun _ h r => by
     supp_cases h [witBW_sRLWELaw] with ⟨ω, _, rfl⟩
     change |witBW_rad (ω r)| ≤ (1 : ℤ)
     cases ω r <;> decide,
   fun _ h i => by
     supp_cases h [witBW_vecErrLaw] with ⟨ω, _, rfl⟩
     exact witBW_abs_rad (ω i),
   fun _ h _ _ _ => by
     supp_cases h [witBW_bkLaw, bkErrLawOfCoeff]
     exact ⟨witBW_abs_rad _, witBW_abs_rad _⟩,
   fun _ h => by
     supp_cases h [witBW_pfksLaw, pfksErrLawOfCoeff]
     exact ⟨fun _ _ _ => witBW_abs_rad _, fun _ _ => witBW_abs_rad _⟩,
   fun _ h _ _ => by
     supp_cases h [witBW_kskLaw]
     exact witBW_abs_rad _⟩

private theorem witBW_hsub :
    HasSubgaussianMGF (fun x => (witBW_rad x : ℝ)) ((1 : ℝ≥0) ^ 2) witBW_u.toMeasure :=
  Probability.PMF.hasSubgaussianMGF_fairBoolCoin

private theorem witBW_exp_le :
    Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ 18 :=
  Real.exp_le_half_pow 18 (by norm_num)

private theorem witBW_odd : Odd 34359738367 := ⟨17179869183, by decide⟩

private theorem witBW_pair_tail_lt_one :
    let t := Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
    2 * Real.toNNReal ((2 : ℝ) * (2 * t)) +
      Real.toNNReal ((2 * 2 * 35 * 16 : ℝ) * (2 * t)) +
      Real.toNNReal (((16 + 1) * 35 * 16 : ℝ) * (2 * t)) +
      Real.toNNReal (((16 + 1) * 35 * 16 : ℝ) * (2 * t)) +
      Real.toNNReal ((16 * 35 : ℝ) * (2 * t)) < 1 := by
  intro t
  have hexp : t ≤ (1 / 2 : ℝ) ^ 18 := witBW_exp_le
  rw [← NNReal.coe_lt_coe]
  have ht : (0 : ℝ) ≤ t := (Real.exp_pos _).le
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (2 : ℝ) * (2 * t)),
    Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (2 * 2 * 35 * 16 : ℝ) * (2 * t)),
    Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ ((16 + 1) * 35 * 16 : ℝ) * (2 * t)),
    Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (16 * 35 : ℝ) * (2 * t))]
  linarith [show (21844 : ℝ) * (2 * (1 / 2 : ℝ) ^ 18) < 1 by norm_num]

private theorem witBW_single_tail_lt_one :
    let t := Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
    Real.toNNReal ((2 : ℝ) * (2 * t)) +
      Real.toNNReal ((2 * 2 * 35 * 16 : ℝ) * (2 * t)) +
      Real.toNNReal (((16 + 1) * 35 * 16 : ℝ) * (2 * t)) +
      Real.toNNReal (((16 + 1) * 35 * 16 : ℝ) * (2 * t)) +
      Real.toNNReal ((16 * 35 : ℝ) * (2 * t)) < 1 := by
  have hle : Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 /
      (2 * (1 : ℝ) ^ 2)))) ≤ 2 * Real.toNNReal ((2 : ℝ) * (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 /
      (2 * (1 : ℝ) ^ 2)))) := le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0) ≤ 2)
  exact lt_of_le_of_lt (by gcongr) witBW_pair_tail_lt_one

-- W1a (`BitNot`): `w = 2, k = 2, q = 2 ^ 35 - 1`, `a = ![0, 1]`, `< 1` & exact `= 1`.
private example :
    let q := 34359738367
    (tfheRadixBitNotDecodeErrorGame q 2 witBW_sInLaw witBW_vecErrLaw ![0, 1]).succProbability < 1 ∧
    (tfheRadixBitNotDecodeErrorGame q 2 witBW_sInLaw
      (witBW_vecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 8 : ℕ) : ℤ)))
      ![0, 1]).succProbability = 1 := by
  have hlt := succProbability_tfheRadixBitNotDecodeErrorGame_le_of_subgaussian
    (n := 2) (q := 34359738367) (k := 2) 2 5 witBW_sInLaw witBW_rad (fun _ => witBW_u) 1
    (fun _ _ => witBW_hsub) ![0, 1] (by decide) (fun _ => by decide)
  have heq := succProbability_tfheRadixBitNotDecodeErrorGame_shift_eq_one
    (n := 2) (q := 34359738367) (k := 2) (by decide) 2 5 witBW_sInLaw witBW_vecErrLaw
    ![0, 1] (by decide) (by decide) (by decide) witBW_supps.2.2.1
  have htail : Real.toNNReal ((2 : ℝ) *
      (2 * Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)))) < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
    linarith [witBW_exp_le, show (2 : ℝ) * (2 * (1 / 2 : ℝ) ^ 18) < 1 by norm_num]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at hlt
  exact ⟨hlt.trans_lt htail, heq⟩

-- W1b (`BitAnd`): `w = 2, k = 2, d = 16, n = 2, q = 2 ^ 35 - 1`, `4 &&& 1 = 0 ≠ 1`, `< 1` & `= 1`.
private example :
    let q := 34359738367
    (tfheRadixBitAndDecodeErrorGame q 2 1 1 1 1 35 witBW_sInLaw witBW_sRLWELaw witBW_vecErrLaw
      witBW_vecErrLaw witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw
      ![0, 1] ![1, 0]).succProbability < 1 ∧
    (tfheRadixBitAndDecodeErrorGame q 2 1 1 1 1 35 witBW_sInLaw witBW_sRLWELaw
      (witBW_vecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 8 : ℕ) : ℤ)))
      witBW_vecErrLaw witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw
      ![0, 1] ![1, 0]).succProbability = 1 := by
  obtain ⟨hs, hS, hV, hBK, hPF, hKS⟩ := witBW_supps
  have hlt := succProbability_tfheRadixBitAndDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 16) (q := 34359738367) (ℓ_br := 35) (ℓ_ks := 35) (ℓ_pf := 35) (k := 2)
    2 5 1 1 1 1 35 1 1 5 5 5 witBW_sInLaw witBW_sRLWELaw witBW_rad (fun _ => witBW_u)
    (fun _ => witBW_u) 1 witBW_rad (fun _ _ => witBW_u) 1 witBW_rad (fun _ => witBW_u) 1
    witBW_rad (fun _ => witBW_u) 1 witBW_rad (fun _ => witBW_u) 1 (fun _ _ _ => witBW_hsub)
    (fun _ _ _ => witBW_hsub) (fun _ _ _ _ => witBW_hsub) (fun _ _ _ => witBW_hsub)
    (fun _ _ _ => witBW_hsub) (fun _ _ _ => witBW_hsub) ![0, 1] ![1, 0] (by decide) (by decide)
    (by decide) (fun _ _ => witBW_odd) (by decide) (by decide) (by decide) (by decide) (by decide)
    0 0 (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
  have heq := succProbability_tfheRadixBitAndDecodeErrorGame_shift_eq_one
    (n := 2) (d := 16) (q := 34359738367) (ℓ_br := 35) (ℓ_ks := 35) (ℓ_pf := 35) (k := 2)
    (by decide) 2 5 1 1 1 1 35 1 1 5 5 5 witBW_sInLaw witBW_sRLWELaw witBW_vecErrLaw
    witBW_vecErrLaw witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw ![0, 1] ![1, 0]
    (by decide) (by decide) (by decide) (by decide) (by decide) witBW_odd (by decide) (by decide)
    (by decide) (by decide) (by decide) hs hS hV hV hBK hPF hPF hKS
  simp only [OfNat.ofNat_ne_zero, or_self, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witBW_pair_tail_lt_one, heq⟩

-- W1c (`BitOr`): `w = 2, k = 2, d = 16, n = 2, q = 2 ^ 35 - 1`, `0 ||| 4 = 4 ≠ 5`, `< 1` & `= 1`.
private example :
    let q := 34359738367
    (tfheRadixBitOrDecodeErrorGame q 2 1 1 1 1 35 witBW_sInLaw witBW_sRLWELaw witBW_vecErrLaw
      witBW_vecErrLaw witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw
      ![0, 0] ![0, 1]).succProbability < 1 ∧
    (tfheRadixBitOrDecodeErrorGame q 2 1 1 1 1 35 witBW_sInLaw witBW_sRLWELaw
      (witBW_vecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 8 : ℕ) : ℤ)))
      witBW_vecErrLaw witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw
      ![0, 0] ![0, 1]).succProbability = 1 := by
  obtain ⟨hs, hS, hV, hBK, hPF, hKS⟩ := witBW_supps
  have hlt := succProbability_tfheRadixBitOrDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 16) (q := 34359738367) (ℓ_br := 35) (ℓ_ks := 35) (ℓ_pf := 35) (k := 2)
    2 5 1 1 1 1 35 1 1 5 5 5 witBW_sInLaw witBW_sRLWELaw witBW_rad (fun _ => witBW_u)
    (fun _ => witBW_u) 1 witBW_rad (fun _ _ => witBW_u) 1 witBW_rad (fun _ => witBW_u) 1
    witBW_rad (fun _ => witBW_u) 1 witBW_rad (fun _ => witBW_u) 1 (fun _ _ _ => witBW_hsub)
    (fun _ _ _ => witBW_hsub) (fun _ _ _ _ => witBW_hsub) (fun _ _ _ => witBW_hsub)
    (fun _ _ _ => witBW_hsub) (fun _ _ _ => witBW_hsub) ![0, 0] ![0, 1] (by decide) (by decide)
    (by decide) (fun _ _ => witBW_odd) (by decide) (by decide) (by decide) (by decide) (by decide)
    0 0 (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
  have heq := succProbability_tfheRadixBitOrDecodeErrorGame_shift_eq_one
    (n := 2) (d := 16) (q := 34359738367) (ℓ_br := 35) (ℓ_ks := 35) (ℓ_pf := 35) (k := 2)
    (by decide) 2 5 1 1 1 1 35 1 1 5 5 5 witBW_sInLaw witBW_sRLWELaw witBW_vecErrLaw
    witBW_vecErrLaw witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw ![0, 0] ![0, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide) witBW_odd (by decide) (by decide)
    (by decide) (by decide) (by decide) hs hS hV hV hBK hPF hPF hKS
  simp only [OfNat.ofNat_ne_zero, or_self, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witBW_pair_tail_lt_one, heq⟩

-- W1d (`BitXor`): `w = 2, k = 2, d = 16, n = 2, q = 2 ^ 35 - 1`, `4 ^^^ 1 = 5 ≠ 4`, `< 1` & `= 1`.
private example :
    let q := 34359738367
    (tfheRadixBitXorDecodeErrorGame q 2 1 1 1 1 35 witBW_sInLaw witBW_sRLWELaw witBW_vecErrLaw
      witBW_vecErrLaw witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw
      ![0, 1] ![1, 0]).succProbability < 1 ∧
    (tfheRadixBitXorDecodeErrorGame q 2 1 1 1 1 35 witBW_sInLaw witBW_sRLWELaw
      (witBW_vecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 8 : ℕ) : ℤ)))
      witBW_vecErrLaw witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw
      ![0, 1] ![1, 0]).succProbability = 1 := by
  obtain ⟨hs, hS, hV, hBK, hPF, hKS⟩ := witBW_supps
  have hlt := succProbability_tfheRadixBitXorDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 16) (q := 34359738367) (ℓ_br := 35) (ℓ_ks := 35) (ℓ_pf := 35) (k := 2)
    2 5 1 1 1 1 35 1 1 5 5 5 witBW_sInLaw witBW_sRLWELaw witBW_rad (fun _ => witBW_u)
    (fun _ => witBW_u) 1 witBW_rad (fun _ _ => witBW_u) 1 witBW_rad (fun _ => witBW_u) 1
    witBW_rad (fun _ => witBW_u) 1 witBW_rad (fun _ => witBW_u) 1 (fun _ _ _ => witBW_hsub)
    (fun _ _ _ => witBW_hsub) (fun _ _ _ _ => witBW_hsub) (fun _ _ _ => witBW_hsub)
    (fun _ _ _ => witBW_hsub) (fun _ _ _ => witBW_hsub) ![0, 1] ![1, 0] (by decide) (by decide)
    (by decide) (fun _ _ => witBW_odd) (by decide) (by decide) (by decide) (by decide) (by decide)
    0 0 (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
  have heq := succProbability_tfheRadixBitXorDecodeErrorGame_shift_eq_one
    (n := 2) (d := 16) (q := 34359738367) (ℓ_br := 35) (ℓ_ks := 35) (ℓ_pf := 35) (k := 2)
    (by decide) 2 5 1 1 1 1 35 1 1 5 5 5 witBW_sInLaw witBW_sRLWELaw witBW_vecErrLaw
    witBW_vecErrLaw witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw ![0, 1] ![1, 0]
    (by decide) (by decide) (by decide) (by decide) witBW_odd (by decide) (by decide) (by decide)
    (by decide) (by decide) hs hS hV hV hBK hPF hPF hKS
  simp only [OfNat.ofNat_ne_zero, or_self, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witBW_pair_tail_lt_one, heq⟩

-- W1e (`Shl`): `w = 2, k = 2`, cross-limb `s = 3` and un-short-circuited `s = 0`.
private example :
    let q := 34359738367
    (tfheRadixShlDecodeErrorGame q 2 3 1 1 1 1 35 witBW_sInLaw witBW_sRLWELaw witBW_vecErrLaw
        witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw ![1, 1]).succProbability < 1 ∧
    (tfheRadixShlDecodeErrorGame q 2 3 1 1 1 1 35 witBW_sInLaw witBW_sRLWELaw
        (witBW_vecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 8 : ℕ) : ℤ)))
        witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw ![1, 1]).succProbability = 1 ∧
    (tfheRadixShlDecodeErrorGame q 2 0 1 1 1 1 35 witBW_sInLaw witBW_sRLWELaw
        (witBW_vecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 8 : ℕ) : ℤ)))
        witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw ![1, 1]).succProbability = 1 := by
  obtain ⟨hs, hS, hV, hBK, hPF, hKS⟩ := witBW_supps
  have hlt := succProbability_tfheRadixShlDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 16) (q := 34359738367) (ℓ_br := 35) (ℓ_ks := 35) (ℓ_pf := 35) (k := 2)
    2 3 5 1 1 1 1 35 1 1 5 5 5 witBW_sInLaw witBW_sRLWELaw witBW_rad (fun _ => witBW_u) 1
    witBW_rad (fun _ _ => witBW_u) 1 witBW_rad (fun _ => witBW_u) 1 witBW_rad (fun _ => witBW_u) 1
    witBW_rad (fun _ => witBW_u) 1 (fun _ _ => witBW_hsub) (fun _ _ _ => witBW_hsub)
    (fun _ _ => witBW_hsub) (fun _ _ => witBW_hsub) (fun _ _ => witBW_hsub) ![1, 1] (by decide)
    (by decide) (fun _ => witBW_odd) (by decide) (by decide) (by decide) (by decide) (by decide) 0 0
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
  have heq := succProbability_tfheRadixShlDecodeErrorGame_shift_eq_one
    (n := 2) (d := 16) (q := 34359738367) (ℓ_br := 35) (ℓ_ks := 35) (ℓ_pf := 35) (k := 2)
    (w := 2) (s := 3) (by decide) 5 1 1 1 1 35 1 1 5 5 5 witBW_sInLaw witBW_sRLWELaw
    witBW_vecErrLaw witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw ![1, 1] (by decide)
    (by decide) (by decide) witBW_odd (by decide) (by decide) (by decide) (by decide) (by decide)
    hs hS hV hBK hPF hPF hKS
  have h0 := succProbability_tfheRadixShlDecodeErrorGame_shift_eq_one
    (n := 2) (d := 16) (q := 34359738367) (ℓ_br := 35) (ℓ_ks := 35) (ℓ_pf := 35) (k := 2)
    (w := 2) (s := 0) (by decide) 5 1 1 1 1 35 1 1 5 5 5 witBW_sInLaw witBW_sRLWELaw
    witBW_vecErrLaw witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw ![1, 1] (by decide)
    (by decide) (by decide) witBW_odd (by decide) (by decide) (by decide) (by decide) (by decide)
    hs hS hV hBK hPF hPF hKS
  simp only [show ¬ (2 * 2 ≤ 3) by decide, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witBW_single_tail_lt_one, heq, h0⟩

-- W1f (`Shr`): `w = 2, k = 2`, cross-limb `s = 1` and un-short-circuited `s = 0`.
private example :
    let q := 34359738367
    (tfheRadixShrDecodeErrorGame q 2 1 1 1 1 1 35 witBW_sInLaw witBW_sRLWELaw witBW_vecErrLaw
        witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw ![1, 1]).succProbability < 1 ∧
    (tfheRadixShrDecodeErrorGame q 2 1 1 1 1 1 35 witBW_sInLaw witBW_sRLWELaw
        (witBW_vecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 8 : ℕ) : ℤ)))
        witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw ![1, 1]).succProbability = 1 ∧
    (tfheRadixShrDecodeErrorGame q 2 0 1 1 1 1 35 witBW_sInLaw witBW_sRLWELaw
        (witBW_vecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 8 : ℕ) : ℤ)))
        witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw ![1, 1]).succProbability = 1 := by
  obtain ⟨hs, hS, hV, hBK, hPF, hKS⟩ := witBW_supps
  have hlt := succProbability_tfheRadixShrDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 16) (q := 34359738367) (ℓ_br := 35) (ℓ_ks := 35) (ℓ_pf := 35) (k := 2)
    2 1 5 1 1 1 1 35 1 1 5 5 5 witBW_sInLaw witBW_sRLWELaw witBW_rad (fun _ => witBW_u) 1
    witBW_rad (fun _ _ => witBW_u) 1 witBW_rad (fun _ => witBW_u) 1 witBW_rad (fun _ => witBW_u) 1
    witBW_rad (fun _ => witBW_u) 1 (fun _ _ => witBW_hsub) (fun _ _ _ => witBW_hsub)
    (fun _ _ => witBW_hsub) (fun _ _ => witBW_hsub) (fun _ _ => witBW_hsub) ![1, 1] (by decide)
    (fun _ => witBW_odd) (by decide) (by decide) (by decide) (by decide) (by decide) 0 0
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS) (by decide)
  have heq := succProbability_tfheRadixShrDecodeErrorGame_shift_eq_one
    (n := 2) (d := 16) (q := 34359738367) (ℓ_br := 35) (ℓ_ks := 35) (ℓ_pf := 35) (k := 2)
    (w := 2) (s := 1) (by decide) 5 1 1 1 1 35 1 1 5 5 5 witBW_sInLaw witBW_sRLWELaw
    witBW_vecErrLaw witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw ![1, 1] (by decide)
    (by decide) (by decide) (by decide) witBW_odd (by decide) (by decide) (by decide) (by decide)
    (by decide) hs hS hV hBK hPF hPF hKS
  have h0 := succProbability_tfheRadixShrDecodeErrorGame_shift_eq_one
    (n := 2) (d := 16) (q := 34359738367) (ℓ_br := 35) (ℓ_ks := 35) (ℓ_pf := 35) (k := 2)
    (w := 2) (s := 0) (by decide) 5 1 1 1 1 35 1 1 5 5 5 witBW_sInLaw witBW_sRLWELaw
    witBW_vecErrLaw witBW_bkLaw witBW_pfksLaw witBW_pfksLaw witBW_kskLaw ![1, 1] (by decide)
    (by decide) (by decide) (by decide) witBW_odd (by decide) (by decide) (by decide) (by decide)
    (by decide) hs hS hV hBK hPF hPF hKS
  simp only [show ¬ (2 * 2 ≤ 1) by decide, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witBW_single_tail_lt_one, heq, h0⟩

-- W2: Genuine `= 0` boundaries (`BitNot` `k = 0` & un-short-circuited `w = 0, k = 1`; `BitAnd`
-- `w = 0`, `k = 0`; `Shl` `w * k ≤ s`; `Shr` `w = 2, k = 2, s = 4` `![3, 3]`, `w = 0`, `k = 0`).
private example (sInLaw : PMF (Fin 2 → Bool)) (sRLWELaw : PMF (Negacyclic ℤ 3))
    (aErrLaw2 bErrLaw2 : PMF (Fin 2 → ℤ)) (aErrLaw0 bErrLaw0 : PMF (Fin 0 → ℤ))
    (bkErrLaw : PMF ((Fin 2 → Fin 1 → Negacyclic ℤ 3) × (Fin 2 → Fin 1 → Negacyclic ℤ 3)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin 3 → Fin 1 → Negacyclic ℤ 3) × (Fin 1 → Negacyclic ℤ 3)))
    (kskErrLaw : PMF (Fin 3 → Fin 1 → ℤ)) :
    (tfheRadixBitNotDecodeErrorGame 4 2 sInLaw aErrLaw0 Fin.elim0).succProbability ≤ 0 ∧
    (tfheRadixBitNotDecodeErrorGame 100 0 sInLaw (PMF.pure 0) ![0]).succProbability ≤ 0 ∧
    (tfheRadixBitAndDecodeErrorGame 4 0 0 0 0 1 1 sInLaw sRLWELaw aErrLaw2 bErrLaw2
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw ![9, 9] ![9, 9]).succProbability ≤ 0 ∧
    (tfheRadixBitAndDecodeErrorGame 4 1 0 0 0 1 1 sInLaw sRLWELaw aErrLaw0 bErrLaw0
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0 Fin.elim0).succProbability ≤ 0 ∧
    (tfheRadixShlDecodeErrorGame 4 0 0 0 0 0 1 1 sInLaw sRLWELaw aErrLaw2
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw ![9, 9]).succProbability ≤ 0 ∧
    (tfheRadixShrDecodeErrorGame 4 2 4 0 0 0 1 1 sInLaw sRLWELaw aErrLaw2
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw ![3, 3]).succProbability ≤ 0 ∧
    (tfheRadixShrDecodeErrorGame 4 0 0 0 0 0 1 1 sInLaw sRLWELaw aErrLaw2
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw ![9, 9]).succProbability = 0 ∧
    (tfheRadixShrDecodeErrorGame 4 2 0 0 0 0 1 1 sInLaw sRLWELaw aErrLaw0
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw Fin.elim0).succProbability = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    by simp [tfheRadixShrDecodeErrorGame, Game.succProbability_pure_false],
    by simp [tfheRadixShrDecodeErrorGame, Game.succProbability_pure_false]⟩
  · simpa only [↓reduceIte] using
      succProbability_tfheRadixBitNotDecodeErrorGame_le (k := 0) (q := 4) 2 0 sInLaw aErrLaw0
        Fin.elim0 (fun i => i.elim0) (by simp) 100 (by simp)
  · simpa only [one_ne_zero, ↓reduceIte] using
      succProbability_tfheRadixBitNotDecodeErrorGame_le (k := 1) (q := 100) 0 5 sInLaw (PMF.pure 0)
        ![0] (by decide) (fun _ => by decide) 0 fun _ =>
          ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he i => by
            rw [PMF.support_pure, Set.mem_singleton_iff] at he
            simp [he]
  · simpa only [true_or, ↓reduceIte] using
      succProbability_tfheRadixBitAndDecodeErrorGame_le (k := 2) (d := 3) (q := 4) 0 0 0 0 0 1 1 0
        0 0 0 0 sInLaw sRLWELaw aErrLaw2 bErrLaw2 bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
        ![9, 9] ![9, 9] (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) 100 100 100 100 100 100 100 100 (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp)
  · simpa only [or_true, ↓reduceIte] using
      succProbability_tfheRadixBitAndDecodeErrorGame_le (k := 0) (d := 3) (q := 4) 1 0 0 0 0 1 1 0
        0 0 0 0 sInLaw sRLWELaw aErrLaw0 bErrLaw0 bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
        Fin.elim0 Fin.elim0 (fun _ i => i.elim0) (fun _ i => i.elim0) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) 100 100 100 100 100 100 100 100 (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · simpa only [zero_mul, le_refl, ↓reduceIte] using
      succProbability_tfheRadixShlDecodeErrorGame_le (k := 2) (d := 3) (q := 4) 0 0 0 0 0 0 1 1 0
        0 0 0 0 sInLaw sRLWELaw aErrLaw2 bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw ![9, 9]
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) 100 100 100
        100 100 100 100 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · simpa only [Nat.reduceMul, le_refl, ↓reduceIte] using
      succProbability_tfheRadixShrDecodeErrorGame_le (k := 2) (d := 3) (q := 4) 2 4 0 0 0 0 1 1 0
        0 0 0 0 sInLaw sRLWELaw aErrLaw2 bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw ![3, 3]
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) 100 100 100
        100 100 100 100 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun _ => by decide)

end Cslib.Crypto.RLWE.TFHE
