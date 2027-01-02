/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.TFHEAutomorphic.KeyGen
public import CslibFrontier.Init

import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Public-Key IND-CPA and Decryption-Error Games for Automorphic TFHE

Extends `CslibFrontier/Crypto/Computational/RLWE/PublicKey/TFHEAutomorphic/KeyGen.lean` with
end-to-end public-key correctness, conditional `Encryption.INDCPAOn` security with actual public
evaluation keys, and public-key PBS decryption-error games for two-key (`AutBootKey`, `autPBS`)
and windowed `w`-key (`WindowedAutBootKey`, `windowedAutPBS`) automorphic TFHE bootstrapping
(background: [ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013],
[Hoeffding1963], [LyubashevskyPeikertRegev2010], [Vershynin2018]; Lee et al., IACR ePrint
2022/198):

1. **Public-key PBS correctness** (`tfhePK_autPBS_decode_correct`,
   `tfhePK_windowedAutPBS_decode_correct`): composes `tfhePKEncrypt_phase_and_noise_le` with
   `autPBS_correct` / `windowedAutPBS_correct` (wrapping the `n ≠ 0 →` relaxation proved in this
   module) and closes with `ZMod.modulusSwitch_scale_add_val_eq`.
2. **Conditional `Encryption.INDCPAOn`** (`automorphicTFHE_indCPAOn_of_evalKeyInd`,
   `windowedAutomorphicTFHE_indCPAOn_of_evalKeyInd`): keeps the circular/KDM
   `ComputationallyIndistinguishable` premise (real `(evk, pk)` vs uniform `(evk_unif, pk)` with a
   real rank-`1` RLWE sample) strictly separate from rank-`1` one-sample `DecisionModuleLWEWith`
   on `pk` and rank-`1` two-sample `DecisionModuleLWEWith` on `encryptWithAuxKey F`.
3. **Public-key PBS decryption-error games** (`automorphicTFHEPKPBSGame`,
   `windowedAutomorphicTFHEPKPBSGame`): shares the sampled LWE key-switching key between
   `tfhePKEncrypt` and `autPBS` or `windowedAutPBS`, proving tail union bounds, unguarded-variance
   sub-Gaussian specializations, and exact `= 1` half-modulus failure witnesses.

## Scope

* No new named hardness assumption is introduced; circular/KDM indistinguishability uses the
  vocabulary predicate `ComputationallyIndistinguishable` directly and remains separate from both
  `DecisionModuleLWEWith` hypotheses.
* Concrete witnesses live in `CslibFrontierTests.Crypto.TFHE`.

Registered under `public-key-tfhe-automorphic` in
`CslibFrontierResults.Entries.PublicKeyTFHEAutomorphic`.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.automorphicTFHEPKPBSGame`,
  `Cslib.Crypto.RLWE.PublicKey.windowedAutomorphicTFHEPKPBSGame`

## Main results

* `Cslib.Crypto.RLWE.PublicKey.tfhePK_autPBS_decode_correct`,
  `Cslib.Crypto.RLWE.PublicKey.tfhePK_windowedAutPBS_decode_correct`
* `Cslib.Crypto.RLWE.PublicKey.automorphicTFHE_indCPAOn_of_evalKeyInd`,
  `Cslib.Crypto.RLWE.PublicKey.windowedAutomorphicTFHE_indCPAOn_of_evalKeyInd`
* `Cslib.Crypto.RLWE.PublicKey.succProbability_automorphicTFHEPKPBSGame_le`,
  `Cslib.Crypto.RLWE.PublicKey.succProbability_automorphicTFHEPKPBSGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.PublicKey.succProbability_automorphicTFHEPKPBSGame_eq_one`
* `Cslib.Crypto.RLWE.PublicKey.succProbability_windowedAutomorphicTFHEPKPBSGame_le`,
  `Cslib.Crypto.RLWE.PublicKey.succProbability_windowedAutomorphicTFHEPKPBSGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.PublicKey.succProbability_windowedAutomorphicTFHEPKPBSGame_eq_one`

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13–30.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Crypto.RLWE.TFHE Cslib.Negacyclic
open Probability ProbabilityTheory Turing.MultiTapeTM
open scoped BigOperators NNReal ENNReal

/-! ### 1. End-to-End Public-Key Automorphic & Windowed-Automorphic PBS Correctness -/

private theorem pk_phase_and_tol {m n q ℓ_ks : ℕ} [NeZero q]
    (b_ks B_s B_pk B_u B_e' B_ks : ℕ) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S e_pk u e₀ e₁ : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m))
    (s_in : Fin n → ℤ) (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks)
    (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : q ≠ 1 → IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) (castPoly S).coeffs ksk
      e_ksk)
    (hS : q ≠ 1 → ∀ i, |S.coeffs i| ≤ B_s) (he_pk : q ≠ 1 → ∀ i, |e_pk.coeffs i| ≤ B_pk)
    (hu : q ≠ 1 → ∀ i, |u.coeffs i| ≤ B_u) (he₀ : q ≠ 1 → ∀ i, |e₀.coeffs i| ≤ B_e')
    (he₁ : q ≠ 1 → ∀ i, |e₁.coeffs i| ≤ B_e') (he_ksk : q ≠ 1 → ∀ j r, |e_ksk j r| ≤ B_ks)
    (mSlot : ZMod (2 * 2 ^ m)) :
    ∃ μ_q : ℤ,
      (tfhePKEncrypt b_ks (2 * 2 ^ m) (keyGenDet 1 (castPoly S) a (castPoly e_pk)) ksk
          (castPoly u) (castPoly e₀) (castPoly e₁) mSlot).phase (fun i => (s_in i : ZMod q)) =
        (μ_q : ZMod q) ∧
      ∃ k : ℤ, |(2 * 2 ^ m : ℚ) / q * μ_q - ((mSlot.val : ℚ) + (k : ℚ) * (2 * 2 ^ m : ℚ))| ≤
          2 * (2 ^ m : ℚ) / q * (tfhePKNoiseBound (2 ^ m) B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℚ) +
            (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q := by
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  obtain ⟨e, hph, hbd⟩ := tfhePKEncrypt_phase_and_noise_le b_ks B_s B_pk B_u B_e' B_ks hq_ks
    S e_pk u e₀ e₁ a (fun i => (s_in i : ZMod q)) ksk e_ksk hksk hS he_pk hu he₀ he₁ he_ksk mSlot
  refine ⟨(mSlot.val : ℤ) * (q / (2 * 2 ^ m) : ℕ) + e, ?_, ?_⟩
  · rw [hph]
    exact congrArg Int.cast (by ring)
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      exists_abs_scaled_div_sub_le (d := 2 ^ m) (q := q) mSlot (by exact_mod_cast hbd)

private theorem pk_phase_tol_and_ksk {m n q ℓ_ks p : ℕ} [NeZero q]
    (b_ks B_s B_pk B_u B_e' B_ks : ℕ) (hq_ks : p ≠ 1 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hp1 : p ≠ 1) (S e_pk u e₀ e₁ : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m))
    (s_in : Fin n → ℤ) (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks)
    (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : p ≠ 1 → IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) (castPoly S).coeffs ksk
      e_ksk)
    (hS : p ≠ 1 → ∀ i, |S.coeffs i| ≤ B_s) (he_pk : p ≠ 1 → ∀ i, |e_pk.coeffs i| ≤ B_pk)
    (hu : p ≠ 1 → ∀ i, |u.coeffs i| ≤ B_u) (he₀ : p ≠ 1 → ∀ i, |e₀.coeffs i| ≤ B_e')
    (he₁ : p ≠ 1 → ∀ i, |e₁.coeffs i| ≤ B_e') (he_ksk : p ≠ 1 → ∀ j r, |e_ksk j r| ≤ B_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (mSlot : ZMod (2 * 2 ^ m))
    (hflat : p ≠ 1 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * (2 ^ m : ℚ) / q * (tfhePKNoiseBound (2 ^ m) B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℚ) +
          (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q) +
        (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|) → f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot) :
    have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
    ∃ μ_q : ℤ,
      (tfhePKEncrypt b_ks (2 * 2 ^ m) (keyGenDet 1 (castPoly S) a (castPoly e_pk)) ksk
        (castPoly u) (castPoly e₀) (castPoly e₁) mSlot).phase (fun i => (s_in i : ZMod q)) =
        (μ_q : ZMod q) ∧
      (∃ k : ℤ,
        |(2 * (2 ^ m : ℚ)) / q * (μ_q : ℚ) -
          ((mSlot.val : ℚ) + (k : ℚ) * (2 * (2 ^ m : ℚ)))| ≤
        2 * (2 ^ m : ℚ) / q * (tfhePKNoiseBound (2 ^ m) B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℚ) +
          (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q) ∧
      (∀ δ : ℤ, |(δ : ℚ)| ≤
        (2 * (2 ^ m : ℚ) / q * (tfhePKNoiseBound (2 ^ m) B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℚ) +
          (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q) +
        (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|) →
        f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot) ∧
      IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) (castPoly S).coeffs ksk e_ksk := by
  let _ : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  obtain ⟨μ_q, hph, htol⟩ := pk_phase_and_tol b_ks B_s B_pk B_u B_e' B_ks (hq_ks hp1)
    S e_pk u e₀ e₁ a s_in ksk e_ksk (fun _ => hksk hp1) (fun _ => hS hp1) (fun _ => he_pk hp1)
    (fun _ => hu hp1) (fun _ => he₀ hp1) (fun _ => he₁ hp1) (fun _ => he_ksk hp1) mSlot
  exact ⟨μ_q, hph, htol, hflat hp1, hksk hp1⟩

private theorem autBlindRotate_zero_n {m q ℓ_g ℓ_ak : ℕ} (b_g b_ak : ℕ)
    (abk : AutBootKey m q ℓ_g ℓ_ak 0) (b : ZMod (2 * 2 ^ m))
    (tv : Negacyclic (ZMod q) (2 ^ m)) :
    autBlindRotate b_g b_ak abk Fin.elim0 b tv =
      ⟨0, negacyclicMonomial (2 * 2 ^ m - b.val) * tv⟩ := by
  have hfold (r k : ℕ) (hk : Odd k) (ksk : KeySwitchKey (2 ^ m) q ℓ_ak)
      (p : Negacyclic (ZMod q) (2 ^ m)) :
      Fin.foldl r (fun acc _ => automorphKeySwitch b_ak ℓ_ak k hk ksk acc) ⟨0, p⟩ =
        ⟨0, galoisAutomorph (k ^ r) hk.pow p⟩ := by
    induction r generalizing p with
    | zero => simp
    | succ r ih =>
      rw [Fin.foldl_succ_last, ih, automorphKeySwitch_zero_mask b_ak k hk ksk _ rfl,
        Ciphertext.mapAut, map_zero, galoisAutomorph_comp]
      exact congrArg (Ciphertext.mk 0) (galoisAutomorph_congr _ _ (by rw [pow_succ']) p)
  have hneg := hfold (2 ^ m / 2) 5 odd_five abk.ak5
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) tv)
  have hpos := hfold (2 ^ m / 2) 5 odd_five abk.ak5
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m)
      (galoisAutomorph (5 ^ (2 ^ m / 2)) odd_five.pow
        (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) tv)))
  have h5 : (5 ^ (2 ^ m / 2) : ZMod (2 * 2 ^ m)) = 1 := by
    cases m with
    | zero => simp
    | succ m => simpa using zmod_five_pow_halfDim_eq_one (m := m + 1) (by omega)
  have hneg1 : ((2 * 2 ^ m - 1 : ℕ) : ZMod (2 * 2 ^ m)) = -1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt (by positivity)), ZMod.natCast_self, Nat.cast_one,
      zero_sub]
  have hmod : (5 ^ (2 ^ m / 2) * ((2 * 2 ^ m - 1) * (5 ^ (2 ^ m / 2) * (2 * 2 ^ m - 1)))) %
      (2 * 2 ^ m) = 1 % (2 * 2 ^ m) := by
    have : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
    have hv := congrArg ZMod.val (show ((5 ^ (2 ^ m / 2) *
        ((2 * 2 ^ m - 1) * (5 ^ (2 ^ m / 2) * (2 * 2 ^ m - 1))) : ℕ) : ZMod (2 * 2 ^ m)) = 1 by
      push_cast
      rw [h5, hneg1]
      ring)
    simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod] using hv
  rw [autBlindRotate_eq]
  simp only [mulBucket, Fin.foldl_zero]
  rw [hneg, automorphKeySwitch_zero_mask b_ak (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m)
    abk.akNeg _ rfl]
  simp only [Ciphertext.mapAut, map_zero]
  rw [hpos]
  simp only [Ciphertext.mulConst, mul_zero, galoisAutomorph_comp]
  rw [galoisAutomorph_congr _ odd_one hmod, galoisAutomorph_one]

private theorem zero_mask_pbs_correct {m q ℓ_ks : ℕ} [NeZero q]
    (b_ks : ℕ) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin 0 → ℤ)
    (ksk : LWEKeySwitchKey (2 ^ m) 0 q ℓ_ks) (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) S.coeffs ksk e_ksk)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (ct : LWECiphertext 0 q) (mSlot : ZMod (2 * 2 ^ m)) (μ_q : ℤ) (η : ℚ)
    (hph : ct.phase (fun i => (s_in i : ZMod q)) = (μ_q : ZMod q))
    (htol : ∃ k : ℤ,
      |(2 * (2 ^ m : ℚ)) / q * (μ_q : ℚ) - ((mSlot.val : ℚ) + (k : ℚ) * (2 * (2 ^ m : ℚ)))| ≤ η)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ η + (1 / 2 + ∑ i : Fin 0, |(s_in i : ℚ)|) →
      f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot) {B_out : ℕ} :
    have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
    let ct_ms := lweModSwitchOdd (2 * 2 ^ m) ct
    ∃ e_out : ℤ,
      (lweKeySwitch b_ks ksk (sampleExtract
        ⟨0, negacyclicMonomial (2 * 2 ^ m - ct_ms.body.val) * testPoly f⟩)).phase
        (fun i => (s_in i : ZMod q)) = f mSlot + (e_out : ZMod q) ∧ |e_out| ≤ B_out := by
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitchOdd_error_le (NeZero.pos q) (Q := 2 * 2 ^ m)
    s_in ct μ_q hph
  have hbody : (lweModSwitchOdd (2 * 2 ^ m) ct).body = (μ_ms : ZMod (2 * 2 ^ m)) := by
    simpa [LWECiphertext.phase, dotProduct] using hms_ph
  obtain ⟨δ, hδ, hwrap⟩ := exists_offset_mod_eq μ_ms mSlot
    ((2 * 2 ^ m : ℚ) / q * μ_q) η (1 / 2 + ∑ i : Fin 0, |(s_in i : ℚ)|)
    (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hms_bd)
    (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using htol)
  refine ⟨0, ?_, by simp⟩
  have hmask : (sampleExtract (⟨0, negacyclicMonomial
      (2 * 2 ^ m - (lweModSwitchOdd (2 * 2 ^ m) ct).body.val) * testPoly f⟩ :
      Ciphertext (2 ^ m) q)).mask = 0 := funext fun j => by
    simp [sampleExtract_mask]
  rw [phase_lweKeySwitch b_ks hq_ks _ S.coeffs ksk e_ksk hksk, phase_sampleExtract, hmask]
  simp only [lweKSNoise, Cslib.Radix.digit_eq_div_pow_mod, Pi.zero_apply, ZMod.val_zero,
    Nat.zero_div, Nat.zero_mod, CharP.cast_eq_zero, zero_mul, Finset.sum_const_zero, Int.cast_zero,
    sub_zero, add_zero, Ciphertext.phase, coeffs_zero_negacyclicMonomial_mul_testPoly f hf,
    hbody, hwrap, hflat δ hδ]

private theorem autPBS_correct_nGuard {m n q ℓ_g ℓ_ak ℓ_ks : ℕ} [NeZero q]
    (hm : n ≠ 0 → 1 ≤ m) (b_g b_ak b_ks B_rgsw B_ak B_ks : ℕ)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : n ≠ 0 → q ≤ 2 ^ (ℓ_ak * b_ak))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n)
    (habk_pos : n ≠ 0 → ∃ (e_bk₀ e_bk₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
      (e₅ e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m)),
      IsAutBootKey b_g b_ak S s_in abk e_bk₀ e_bk₁ e₅ e_neg ∧
      (∀ k j i, |(e_bk₀ k j).coeffs i| ≤ B_rgsw) ∧ (∀ k j i, |(e_bk₁ k j).coeffs i| ≤ B_rgsw) ∧
      (∀ j i, |(e₅ j).coeffs i| ≤ B_ak) ∧ (∀ j i, |(e_neg j).coeffs i| ≤ B_ak))
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks) (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_ks) (f : ZMod (2 * 2 ^ m) → ZMod q)
    (hf : IsNegacyclicLUT (2 ^ m) q f) (ct : LWECiphertext n q)
    (mSlot : ZMod (2 * 2 ^ m)) (μ_q : ℤ) (η : ℚ)
    (hph : ct.phase (fun i => (s_in i : ZMod q)) = (μ_q : ZMod q))
    (htol : ∃ k : ℤ,
      |(2 * (2 ^ m : ℚ)) / q * (μ_q : ℚ) - ((mSlot.val : ℚ) + (k : ℚ) * (2 * (2 ^ m : ℚ)))| ≤ η)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ η + (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|) →
      f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot) :
    have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
    ∃ e_out : ℤ, (autPBS b_g b_ak b_ks abk ksk f ct).phase (fun i => (s_in i : ZMod q)) =
        f mSlot + (e_out : ZMod q) ∧
      |e_out| ≤ autPBSNoiseBound m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_ks := by
  let _ : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  by_cases hn0 : n = 0
  · subst hn0
    rw [autPBS_eq, Subsingleton.elim (lweModSwitchOdd (2 * 2 ^ m) ct).mask Fin.elim0,
      autBlindRotate_zero_n]
    exact zero_mask_pbs_correct b_ks hq_ks S s_in ksk e_ksk hksk f hf ct mSlot μ_q η hph htol
      hflat
  · obtain ⟨e_bk₀, e_bk₁, e₅, e_neg, habk, hb0, hb1, h5, hneg⟩ := habk_pos hn0
    exact autPBS_correct (hm hn0) b_g b_ak b_ks B_rgsw B_ak B_ks (hq_g hn0) (hq_ak hn0) hq_ks S
      s_in abk e_bk₀ e_bk₁ e₅ e_neg habk hb0 hb1 h5 hneg ksk e_ksk hksk he_ksk f hf ct mSlot μ_q
      η hph htol hflat

private theorem windowedAutPBS_correct_nGuard {w m n q ℓ_g ℓ_ak ℓ_ks : ℕ} [NeZero q]
    (hm : n ≠ 0 → 1 ≤ m) (hw : n ≠ 0 → 1 ≤ w) (b_g b_ak b_ks B_rgsw B_ak B_ks : ℕ)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : n ≠ 0 → q ≤ 2 ^ (ℓ_ak * b_ak))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n)
    (hwbk_pos : n ≠ 0 → ∃ (e_bk₀ e_bk₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
      (e_ak : Fin w → Fin ℓ_ak → Negacyclic ℤ (2 ^ m)) (e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m)),
      IsWindowedAutBootKey b_g b_ak S s_in wbk e_bk₀ e_bk₁ e_ak e_neg ∧
      (∀ k j i, |(e_bk₀ k j).coeffs i| ≤ B_rgsw) ∧ (∀ k j i, |(e_bk₁ k j).coeffs i| ≤ B_rgsw) ∧
      (∀ r j i, |(e_ak r j).coeffs i| ≤ B_ak) ∧ (∀ j i, |(e_neg j).coeffs i| ≤ B_ak))
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks) (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_ks) (f : ZMod (2 * 2 ^ m) → ZMod q)
    (hf : IsNegacyclicLUT (2 ^ m) q f) (ct : LWECiphertext n q)
    (mSlot : ZMod (2 * 2 ^ m)) (μ_q : ℤ) (η : ℚ)
    (hph : ct.phase (fun i => (s_in i : ZMod q)) = (μ_q : ZMod q))
    (htol : ∃ k : ℤ,
      |(2 * (2 ^ m : ℚ)) / q * (μ_q : ℚ) - ((mSlot.val : ℚ) + (k : ℚ) * (2 * (2 ^ m : ℚ)))| ≤ η)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ η + (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|) →
      f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot) :
    have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
    ∃ e_out : ℤ, (windowedAutPBS b_g b_ak b_ks wbk ksk f ct).phase (fun i => (s_in i : ZMod q)) =
        f mSlot + (e_out : ZMod q) ∧
      |e_out| ≤ windowedAutPBSNoiseBound w m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_ks := by
  let _ : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hact (t : ℕ → ZMod (2 * 2 ^ m)) (a' : Fin 0 → ZMod (2 * 2 ^ m)) :
        activeIndices a' t = [] := by simp [activeIndices]
    rw [windowedAutPBS_eq]
    simp only [windowedAutBlindRotate_eq, hact, Ciphertext.mulConst, mul_zero]
    exact zero_mask_pbs_correct b_ks hq_ks S s_in ksk e_ksk hksk f hf ct mSlot μ_q η hph htol
      hflat
  · obtain ⟨e_bk₀, e_bk₁, e_ak, e_neg, hwbk, hb0, hb1, hak, hneg⟩ := hwbk_pos hn0
    exact windowedAutPBS_correct (hm hn0) (hw hn0) b_g b_ak b_ks B_rgsw B_ak B_ks (hq_g hn0)
      (hq_ak hn0) hq_ks S s_in wbk e_bk₀ e_bk₁ e_ak e_neg hwbk hb0 hb1 hak hneg ksk e_ksk hksk
      he_ksk f hf ct mSlot μ_q η hph htol hflat

/-- End-to-end public-key automorphic TFHE programmable bootstrapping correctness for integer LWE
secrets `s_in : Fin n → ℤ`, composing `tfhePKEncrypt_phase_and_noise_le` with `autPBS_correct` (via
the `n ≠ 0 →` relaxation proved here) and `ZMod.modulusSwitch_scale_add_val_eq`. -/
theorem tfhePK_autPBS_decode_correct {m n q ℓ_g ℓ_ak ℓ_ks p : ℕ} [NeZero p]
    (hm : p ≠ 1 → n ≠ 0 → 1 ≤ m) (b_g b_ak b_ks B_s B_pk B_u B_e' B_rgsw B_ak B_ks : ℕ)
    (hq_g : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g))
    (hq_ak : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_ak * b_ak)) (hq_ks : p ≠ 1 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S e_pk u e₀ e₁ : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (abk : AutBootKey m q ℓ_g ℓ_ak n) (e_bk₀ e_bk₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e₅ e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (habk : p ≠ 1 → n ≠ 0 → IsAutBootKey b_g b_ak (castPoly S) s_in abk e_bk₀ e_bk₁ e₅ e_neg)
    (he_bk₀ : p ≠ 1 → ∀ k j i, |(e_bk₀ k j).coeffs i| ≤ B_rgsw)
    (he_bk₁ : p ≠ 1 → ∀ k j i, |(e_bk₁ k j).coeffs i| ≤ B_rgsw)
    (he₅ : p ≠ 1 → n ≠ 0 → ∀ j i, |(e₅ j).coeffs i| ≤ B_ak)
    (he_neg : p ≠ 1 → n ≠ 0 → ∀ j i, |(e_neg j).coeffs i| ≤ B_ak)
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks) (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : p ≠ 1 → IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) (castPoly S).coeffs ksk
      e_ksk)
    (hS : p ≠ 1 → ∀ i, |S.coeffs i| ≤ B_s) (he_pk : p ≠ 1 → ∀ i, |e_pk.coeffs i| ≤ B_pk)
    (hu : p ≠ 1 → ∀ i, |u.coeffs i| ≤ B_u) (he₀ : p ≠ 1 → ∀ i, |e₀.coeffs i| ≤ B_e')
    (he₁ : p ≠ 1 → ∀ i, |e₁.coeffs i| ≤ B_e') (he_ksk : p ≠ 1 → ∀ j r, |e_ksk j r| ≤ B_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : p ≠ 1 → IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p)
    (hfm : p ≠ 1 → f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hflat : p ≠ 1 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * (2 ^ m : ℚ) / q * (tfhePKNoiseBound (2 ^ m) B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℚ) +
          (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q) +
        (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|) → f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot)
    (hbudget : p ≠ 1 →
      2 * p * autPBSNoiseBound m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_ks +
        2 * (p - 1) * (q % p) < q) :
    have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
    ZMod.modulusSwitch p ((autPBS b_g b_ak b_ks abk ksk f
      (tfhePKEncrypt b_ks (2 * 2 ^ m) (keyGenDet 1 (castPoly S) a (castPoly e_pk)) ksk
        (castPoly u) (castPoly e₀) (castPoly e₁) mSlot)).phase (fun i => (s_in i : ZMod q))) =
      outMsg := by
  by_cases hp1 : p = 1
  · subst hp1
    exact Subsingleton.elim _ _
  have hbud := hbudget hp1
  have : NeZero q := ⟨by omega⟩
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  obtain ⟨μ_q, hph, htol, hflat', hksk'⟩ := pk_phase_tol_and_ksk b_ks B_s B_pk B_u B_e' B_ks hq_ks
    hp1 S e_pk u e₀ e₁ a s_in ksk e_ksk hksk hS he_pk hu he₀ he₁ he_ksk f mSlot hflat
  obtain ⟨e_out, hph_out, hbd_out⟩ := autPBS_correct_nGuard (hm hp1) b_g b_ak b_ks B_rgsw B_ak B_ks
    (hq_g hp1) (hq_ak hp1) (hq_ks hp1) (castPoly S) s_in abk
    (fun hn0 => ⟨e_bk₀, e_bk₁, e₅, e_neg, habk hp1 hn0, he_bk₀ hp1, he_bk₁ hp1, he₅ hp1 hn0,
      he_neg hp1 hn0⟩) ksk e_ksk hksk' (he_ksk hp1) f (hf hp1) _ mSlot μ_q _ hph htol hflat'
  exact (show ZMod.modulusSwitch p _ = outMsg from by
    rw [hph_out, hfm hp1, mul_comm, ← Int.cast_add]
    exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hbd_out hbud)

/-- End-to-end public-key windowed-automorphic TFHE programmable bootstrapping correctness for
integer LWE secrets `s_in : Fin n → ℤ`, composing `tfhePKEncrypt_phase_and_noise_le` with
`windowedAutPBS_correct` (via the `n ≠ 0 →` relaxation proved here) and
`ZMod.modulusSwitch_scale_add_val_eq`. -/
theorem tfhePK_windowedAutPBS_decode_correct {w m n q ℓ_g ℓ_ak ℓ_ks p : ℕ} [NeZero p]
    (hm : p ≠ 1 → n ≠ 0 → 1 ≤ m) (hw : p ≠ 1 → n ≠ 0 → 1 ≤ w)
    (b_g b_ak b_ks B_s B_pk B_u B_e' B_rgsw B_ak B_ks : ℕ)
    (hq_g : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g))
    (hq_ak : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_ak * b_ak)) (hq_ks : p ≠ 1 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S e_pk u e₀ e₁ : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (wbk : WindowedAutBootKey w m q ℓ_g ℓ_ak n)
    (e_bk₀ e_bk₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (e_ak : Fin w → Fin ℓ_ak → Negacyclic ℤ (2 ^ m)) (e_neg : Fin ℓ_ak → Negacyclic ℤ (2 ^ m))
    (hwbk : p ≠ 1 → n ≠ 0 →
      IsWindowedAutBootKey b_g b_ak (castPoly S) s_in wbk e_bk₀ e_bk₁ e_ak e_neg)
    (he_bk₀ : p ≠ 1 → ∀ k j i, |(e_bk₀ k j).coeffs i| ≤ B_rgsw)
    (he_bk₁ : p ≠ 1 → ∀ k j i, |(e_bk₁ k j).coeffs i| ≤ B_rgsw)
    (he_ak : p ≠ 1 → n ≠ 0 → ∀ r j i, |(e_ak r j).coeffs i| ≤ B_ak)
    (he_neg : p ≠ 1 → n ≠ 0 → ∀ j i, |(e_neg j).coeffs i| ≤ B_ak)
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks) (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : p ≠ 1 → IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) (castPoly S).coeffs ksk
      e_ksk)
    (hS : p ≠ 1 → ∀ i, |S.coeffs i| ≤ B_s) (he_pk : p ≠ 1 → ∀ i, |e_pk.coeffs i| ≤ B_pk)
    (hu : p ≠ 1 → ∀ i, |u.coeffs i| ≤ B_u) (he₀ : p ≠ 1 → ∀ i, |e₀.coeffs i| ≤ B_e')
    (he₁ : p ≠ 1 → ∀ i, |e₁.coeffs i| ≤ B_e') (he_ksk : p ≠ 1 → ∀ j r, |e_ksk j r| ≤ B_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : p ≠ 1 → IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p)
    (hfm : p ≠ 1 → f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hflat : p ≠ 1 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * (2 ^ m : ℚ) / q * (tfhePKNoiseBound (2 ^ m) B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℚ) +
          (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q) +
        (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|) → f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot)
    (hbudget : p ≠ 1 →
      2 * p * windowedAutPBSNoiseBound w m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_ks +
        2 * (p - 1) * (q % p) < q) :
    have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
    ZMod.modulusSwitch p ((windowedAutPBS b_g b_ak b_ks wbk ksk f
      (tfhePKEncrypt b_ks (2 * 2 ^ m) (keyGenDet 1 (castPoly S) a (castPoly e_pk)) ksk
        (castPoly u) (castPoly e₀) (castPoly e₁) mSlot)).phase (fun i => (s_in i : ZMod q))) =
      outMsg := by
  by_cases hp1 : p = 1
  · subst hp1
    exact Subsingleton.elim _ _
  have hbud := hbudget hp1
  have : NeZero q := ⟨by omega⟩
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  obtain ⟨μ_q, hph, htol, hflat', hksk'⟩ := pk_phase_tol_and_ksk b_ks B_s B_pk B_u B_e' B_ks hq_ks
    hp1 S e_pk u e₀ e₁ a s_in ksk e_ksk hksk hS he_pk hu he₀ he₁ he_ksk f mSlot hflat
  obtain ⟨e_out, hph_out, hbd_out⟩ := windowedAutPBS_correct_nGuard (hm hp1) (hw hp1) b_g b_ak b_ks
    B_rgsw B_ak B_ks (hq_g hp1) (hq_ak hp1) (hq_ks hp1) (castPoly S) s_in wbk
    (fun hn0 => ⟨e_bk₀, e_bk₁, e_ak, e_neg, hwbk hp1 hn0, he_bk₀ hp1, he_bk₁ hp1, he_ak hp1 hn0,
      he_neg hp1 hn0⟩) ksk e_ksk hksk' (he_ksk hp1) f (hf hp1) _ mSlot μ_q _ hph htol hflat'
  exact (show ZMod.modulusSwitch p _ = outMsg from by
    rw [hph_out, hfm hp1, mul_comm, ← Int.cast_add]
    exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hbd_out hbud)

/-! ### 2. Conditional `Encryption.INDCPAOn` with Public Evaluation Keys -/

private theorem closeTo_samplePKWord_pair (F : Family) (κ d' : ℕ) (hd : F.d κ = d')
    (s : List ℕ) (evk : List Bool) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate d'
          (ProbComp.sampleModNat (κ + d' + (F.q κ).size) (F.q κ)))).bind fun aL =>
        (ProbComp.eval (F.sampleEPk κ)).bind fun eL =>
          PMF.pure (encProd encBits encBits (evk, encodeCiphertext (keyGenDet 1
            (decodePolyResidues d' (F.q κ) s) (decodePolyResidues d' (F.q κ) aL)
            (decodePolyResidues d' (F.q κ) eL)))))
      ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (F.d κ) → ZMod (F.q κ)))).bind fun A =>
        (ProbComp.eval (F.sampleEPk κ)).bind fun e =>
          PMF.pure (encProd encBits encBits (evk, ModuleLWE.encodeSample (A,
            ModuleLWE.sample A (fun _ => (decodePolyResidues (F.d κ) (F.q κ) s).coeffs)
              (fun _ => (decodePolyResidues (F.d κ) (F.q κ) e).coeffs)))))
      (1 / 2 ^ κ) := by
  subst hd
  have hpk := (Family.closeTo_samplePKWord { F with η := fun _ => 1 } κ s).map
    fun pk => encProd encBits encBits (evk, pk)
  rw [idealPKWord_eq_moduleLWE F κ s] at hpk
  simpa only [pmf_norm, Family.eval_samplePKWord, Function.comp_def] using hpk

private theorem isPPTOn_sampleIdealAutEvalKey {βAk : Type} {encAk : βAk ↪ List Bool}
    {F : Family} {n ℓ_g ℓ_ak ℓ_ks : ℕ → ℕ} {sampleAk : ℕ → ProbComp βAk}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓg : ComputableInPolyTime ℓ_g encUnary encUnary)
    (hℓak : ComputableInPolyTime ℓ_ak encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hsampleAk : IsPPTOn encUnary encAk sampleAk) :
    IsPPTOn encUnary encBits (fun κ => do
      let d := F.d κ
      let q := F.q κ
      let bkRes ← OracleComp.replicate (bkResidueCount d (n κ) (ℓ_g κ))
        (ProbComp.sampleModNat (κ + bkResidueCount d (n κ) (ℓ_g κ) + q.size) q)
      let akRes ← sampleAk κ
      let akNegRes ← sampleUniformKSKRes κ d q (ℓ_ak κ)
      let kskRes ← OracleComp.replicate (kskResidueCount d (n κ) (ℓ_ks κ))
        (ProbComp.sampleModNat (κ + kskResidueCount d (n κ) (ℓ_ks κ) + q.size) q)
      pure (encProd (encProd (encList encNat) (encProd encAk encKeySwitchKeyResidues))
        (encList encNat) ((bkRes, (akRes, akNegRes)), kskRes))) := by
  let eL := encList encNat
  let eOut := encProd (encProd eL (encProd encAk encKeySwitchKeyResidues)) eL
  have hcBk : ComputableInPolyTime (fun κ => bkResidueCount (F.d κ) (n κ) (ℓ_g κ))
      encUnary encUnary := by realize_ppt [bkResidueCount]
  have hcKs : ComputableInPolyTime (fun κ => kskResidueCount (F.d κ) (n κ) (ℓ_ks κ))
      encUnary encUnary := by realize_ppt [kskResidueCount]
  let mkRep {c : ℕ → ℕ} (hc : ComputableInPolyTime c encUnary encUnary) :=
    (isPPTOn_sampleModNat (by realize_ppt : ComputableInPolyTime
      (fun κ => κ + c κ + (F.q κ).size) encUnary encUnary) hq).replicate hc
  exact ((((mkRep hcBk).prod_indep hsampleAk).prod_indep (isPPTOn_sampleUniformKSKRes hd hq hℓak)
    ).prod_indep (mkRep hcKs)).map ((ComputableInPolyTime.of_eq (fun _ => rfl) :
    ComputableInPolyTime eOut eOut encBits).comp (by fun_prop : ComputableInPolyTime
      (fun p => ((p.1.1.1, (p.1.1.2, p.1.2)), p.2)) _ eOut))
    |>.congr fun κ => by simp [eOut, eL, bind_assoc]

private theorem stat_sampleIdealAutEvalKey {βAk : Type} {encAk : βAk ↪ List Bool}
    {F : Family} {m n ℓ_g ℓ_ak ℓ_ks : ℕ → ℕ} {sampleAk : ℕ → ProbComp βAk}
    {idealAk : ℕ → PMF βAk} {εAk : ℕ → ℝ≥0}
    (hm : ∀ κ, F.d κ = 2 ^ m κ) (hεAk_neg : Negligible εAk)
    (hsampleAk_stat : ∀ κ, CloseTo (ProbComp.eval (sampleAk κ)) (idealAk κ) (εAk κ)) :
    StatisticallyIndistinguishable
      (fun κ => ProbComp.eval do
        let d := F.d κ
        let q := F.q κ
        let bkRes ← OracleComp.replicate (bkResidueCount d (n κ) (ℓ_g κ))
          (ProbComp.sampleModNat (κ + bkResidueCount d (n κ) (ℓ_g κ) + q.size) q)
        let akRes ← sampleAk κ
        let akNegRes ← sampleUniformKSKRes κ d q (ℓ_ak κ)
        let kskRes ← OracleComp.replicate (kskResidueCount d (n κ) (ℓ_ks κ))
          (ProbComp.sampleModNat (κ + kskResidueCount d (n κ) (ℓ_ks κ) + q.size) q)
        pure (encProd (encProd (encList encNat) (encProd encAk encKeySwitchKeyResidues))
          (encList encNat) ((bkRes, (akRes, akNegRes)), kskRes)))
      (fun κ =>
        (PMF.uniformOfFintype (Fin (bkResidueCount (2 ^ m κ) (n κ) (ℓ_g κ)) → ZMod (F.q κ))).bind
          fun bkV =>
        (idealAk κ).bind fun akRes =>
        (uniformKSK (2 ^ m κ) (F.q κ) (ℓ_ak κ)).bind fun akNeg =>
        (PMF.uniformOfFintype
          (Fin (kskResidueCount (2 ^ m κ) (n κ) (ℓ_ks κ)) → ZMod (F.q κ))).map fun kskV =>
          encProd (encProd (encList encNat) (encProd encAk encKeySwitchKeyResidues))
            (encList encNat)
            ((encBkResidues ((bkVectorEquiv (2 ^ m κ) (n κ) (F.q κ) (ℓ_g κ)).symm bkV),
              (akRes, kskResidues akNeg)),
             encKskResidues ((kskVectorEquiv (2 ^ m κ) (n κ) (F.q κ) (ℓ_ks κ)).symm kskV))) := by
  refine ⟨fun κ => (1 / 2 ^ κ + 1 / 2 ^ κ) + (εAk κ + 1 / 2 ^ κ), by negligible, fun κ => ?_⟩
  have h := (closeTo_uniform_evalKey_pair (m := m κ) (n := n κ) (q := F.q κ)
    (ℓ_g := ℓ_g κ) (ℓ_ks := ℓ_ks κ) κ).bind fun p _ => (hsampleAk_stat κ).bind fun rA _ =>
    (closeTo_sampleUniformKSKRes κ (2 ^ m κ) (F.q κ) (ℓ_ak κ)).map fun rN =>
      encProd (encProd (encList encNat) (encProd encAk encKeySwitchKeyResidues))
        (encList encNat) ((p.1, (rA, rN)), p.2)
  have h' : CloseTo _ _ ((((1 / 2 ^ κ + 1 / 2 ^ κ) + (εAk κ + 1 / 2 ^ κ) : ℝ≥0) : ℝ≥0∞)) :=
    h.mono (le_of_eq (by simp [ENNReal.coe_add, one_div]))
  convert h' using 1
  · simp only [hm κ, pmf_norm]
    pmf_swap
  · simp only [pmf_norm, Function.comp_def]
    pmf_swap

private def decodeBkSlice (d q n ℓ_g : ℕ) (r : List ℕ) (i : Fin n) (j : Fin ℓ_g) :
    Negacyclic (ZMod q) d :=
  decodePolyResidues d q ((r.drop ((i.val * ℓ_g + j.val) * d)).take d)

private theorem decodeBkSlice_ofFn {d q n ℓ_g : ℕ} [NeZero q]
    (v : Fin (n * ℓ_g * d) → ZMod q) :
    decodeBkSlice d q n ℓ_g (List.ofFn fun i => (v i).val) =
      flatToBkMasksEquiv n ℓ_g d q v :=
  funext fun i => funext fun j => decode_bkMask_eq v i j

private abbrev decodeAkSlice (d q ℓ_ak : ℕ) (r : List ℕ) (j : Fin ℓ_ak) :
    Negacyclic (ZMod q) d :=
  decodePolyResidues d q ((r.drop (j.val * d)).take d)

private abbrev autBkFromRaw (m n q ℓ_g b_g : ℕ) (sIn : List ℤ) (s : List ℕ)
    (a0 a1 : Fin n → Fin ℓ_g → Negacyclic (ZMod q) (2 ^ m))
    (be : List (List ℕ) × List (List ℕ)) : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g :=
  fun i => rgswEncrypt b_g (decodePolyResidues (2 ^ m) q s)
    (negacyclicMonomial (sIn.getD i.val 0 : ZMod (2 * 2 ^ m)).val) (a0 i) (a1 i)
    (fun j => centerLiftPoly (decodePolyResidues (2 ^ m) q (be.1.getD (i.val * ℓ_g + j.val) [])))
    (fun j => centerLiftPoly (decodePolyResidues (2 ^ m) q (be.2.getD (i.val * ℓ_g + j.val) [])))

private abbrev autKskFromRaw (m n q ℓ_ks b_ks : ℕ) (sIn : List ℤ) (s : List ℕ)
    (aKs : Fin (2 ^ m) → Fin ℓ_ks → Fin n → ZMod q) (ke : List ℕ) :
    LWEKeySwitchKey (2 ^ m) n q ℓ_ks :=
  ⟨fun j r => lweEncrypt (fun i => (sIn.getD i.val 0 : ZMod q)) (aKs j r)
    (2 ^ (r.val * b_ks) * (decodePolyResidues (2 ^ m) q s).coeffs j +
      (valMinAbsResidue q (ke.getD (j.val * ℓ_ks + r.val) 0) : ZMod q))⟩

private abbrev autRealEvk (m n q ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ) (sIn : List ℤ) (s : List ℕ)
    (a0 a1 : Fin n → Fin ℓ_g → Negacyclic (ZMod q) (2 ^ m))
    (be : List (List ℕ) × List (List ℕ))
    (a5 aN : Fin ℓ_ak → Negacyclic (ZMod q) (2 ^ m)) (ae : List (List ℕ) × List (List ℕ))
    (aKs : Fin (2 ^ m) → Fin ℓ_ks → Fin n → ZMod q) (ke : List ℕ) : List Bool :=
  let S := decodePolyResidues (2 ^ m) q s
  encodeAutEvalKey
    ⟨⟨autBkFromRaw m n q ℓ_g b_g sIn s a0 a1 be,
      kskEncrypt b_ak S (galoisAutomorph 5 odd_five S) a5
        (fun j => centerLiftPoly (decodePolyResidues (2 ^ m) q (ae.1.getD j.val []))),
      kskEncrypt b_ak S (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) S) aN
        (fun j => centerLiftPoly (decodePolyResidues (2 ^ m) q (ae.2.getD j.val [])))⟩,
     autKskFromRaw m n q ℓ_ks b_ks sIn s aKs ke⟩

private abbrev windowedAutRealEvk (m n q ℓ_g ℓ_ak ℓ_ks b_g b_ks : ℕ) (sIn : List ℤ) (s : List ℕ)
    (a0 a1 : Fin n → Fin ℓ_g → Negacyclic (ZMod q) (2 ^ m))
    (be : List (List ℕ) × List (List ℕ))
    (akL : List (KeySwitchKey (2 ^ m) q ℓ_ak)) (akNeg : KeySwitchKey (2 ^ m) q ℓ_ak)
    (aKs : Fin (2 ^ m) → Fin ℓ_ks → Fin n → ZMod q) (ke : List ℕ) : List Bool :=
  encProd (encProd (encList encNat)
      (encProd (encList encKeySwitchKeyResidues) encKeySwitchKeyResidues)) (encList encNat)
    ((encBkResidues (autBkFromRaw m n q ℓ_g b_g sIn s a0 a1 be),
      (akL.map kskResidues, kskResidues akNeg)),
     encKskResidues (autKskFromRaw m n q ℓ_ks b_ks sIn s aKs ke))

private noncomputable def autRealTailRep (F : Family) (m n ℓ_ks : ℕ → ℕ)
    (sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ) (s : List ℕ)
    (fEvk : (Fin (2 ^ m κ) → Fin (ℓ_ks κ) → Fin (n κ) → ZMod (F.q κ)) → List ℕ → List Bool) :
    PMF (List Bool) :=
  (ProbComp.eval (OracleComp.replicate (2 ^ m κ * ℓ_ks κ * n κ)
    (ProbComp.sampleModNat (κ + 2 ^ m κ * ℓ_ks κ * n κ + (F.q κ).size) (F.q κ)))).bind fun rk =>
  (ProbComp.eval (sampleKskErr κ)).bind fun ke =>
  (ProbComp.eval (OracleComp.replicate (2 ^ m κ)
    (ProbComp.sampleModNat (κ + 2 ^ m κ + (F.q κ).size) (F.q κ)))).bind fun aL =>
  (ProbComp.eval (F.sampleEPk κ)).bind fun eL =>
    PMF.pure (encProd encBits encBits
      (fEvk (fun j r' k =>
        ((rk.getD ((j.val * ℓ_ks κ + r'.val) * n κ + k.val) 0 : ℕ) : ZMod (F.q κ))) ke,
       encodeCiphertext (keyGenDet 1 (decodePolyResidues (2 ^ m κ) (F.q κ) s)
         (decodePolyResidues (2 ^ m κ) (F.q κ) aL)
         (decodePolyResidues (2 ^ m κ) (F.q κ) eL))))

private noncomputable def autRealTailIdeal (F : Family) (m n ℓ_ks : ℕ → ℕ)
    (sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ) (s : List ℕ)
    (fEvk : (Fin (2 ^ m κ) → Fin (ℓ_ks κ) → Fin (n κ) → ZMod (F.q κ)) → List ℕ → List Bool) :
    PMF (List Bool) :=
  (PMF.uniformOfFintype (Fin (2 ^ m κ) → Fin (ℓ_ks κ) → Fin (n κ) → ZMod (F.q κ))).bind fun aKs =>
  (ProbComp.eval (sampleKskErr κ)).bind fun ke =>
  (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (F.d κ) → ZMod (F.q κ)))).bind fun A =>
  (ProbComp.eval (F.sampleEPk κ)).bind fun e =>
    PMF.pure (encProd encBits encBits (fEvk aKs ke,
      ModuleLWE.encodeSample (A,
        ModuleLWE.sample A (fun _ => (decodePolyResidues (F.d κ) (F.q κ) s).coeffs)
          (fun _ => (decodePolyResidues (F.d κ) (F.q κ) e).coeffs))))

private theorem closeTo_autRealPrefix {F : Family} {m n ℓ_g : ℕ → ℕ}
    {sampleSIn : ℕ → ProbComp (List ℤ)}
    {sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ))}
    (κ : ℕ) (hd_eq : F.d κ = 2 ^ m κ) {εMid : ℝ≥0}
    {lhs rhs : List ℤ → List ℕ → List ℕ → List ℕ → (List (List ℕ) × List (List ℕ)) →
      PMF (List Bool)}
    {lhsU : List ℤ → List ℕ → (Fin (n κ) → Fin (ℓ_g κ) → Negacyclic (ZMod (F.q κ)) (2 ^ m κ)) →
      (Fin (n κ) → Fin (ℓ_g κ) → Negacyclic (ZMod (F.q κ)) (2 ^ m κ)) →
      (List (List ℕ) × List (List ℕ)) → PMF (List Bool)}
    (hmid : ∀ sIn s r0 r1 be,
      CloseTo (lhs sIn s r0 r1 be) (rhs sIn s r0 r1 be) (εMid : ℝ≥0∞))
    (hrhs_eq : ∀ sIn s a0 a1 be,
      rhs sIn s (List.ofFn fun i => (a0 i).val) (List.ofFn fun i => (a1 i).val) be =
        lhsU sIn s (flatToBkMasksEquiv (n κ) (ℓ_g κ) (2 ^ m κ) (F.q κ) a0)
          (flatToBkMasksEquiv (n κ) (ℓ_g κ) (2 ^ m κ) (F.q κ) a1) be) :
    CloseTo
      ((ProbComp.eval (sampleSIn κ)).bind fun sIn =>
        (ProbComp.eval (F.sampleS κ)).bind fun s =>
        (ProbComp.eval (OracleComp.replicate (n κ * ℓ_g κ * 2 ^ m κ)
          (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * 2 ^ m κ + (F.q κ).size) (F.q κ)))).bind
            fun r0 =>
        (ProbComp.eval (OracleComp.replicate (n κ * ℓ_g κ * 2 ^ m κ)
          (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * 2 ^ m κ + (F.q κ).size) (F.q κ)))).bind
            fun r1 =>
        (ProbComp.eval (sampleBkErr κ)).bind fun be => lhs sIn s r0 r1 be)
      ((ProbComp.eval (sampleSIn κ)).bind fun sIn =>
        (ProbComp.eval (F.sampleS κ)).bind fun s =>
        (PMF.uniformOfFintype (Fin (n κ) → Fin (ℓ_g κ) → Negacyclic (ZMod (F.q κ)) (2 ^ m κ))).bind
          fun a0 =>
        (PMF.uniformOfFintype (Fin (n κ) → Fin (ℓ_g κ) → Negacyclic (ZMod (F.q κ)) (2 ^ m κ))).bind
          fun a1 =>
        (ProbComp.eval (sampleBkErr κ)).bind fun be => lhsU sIn s a0 a1 be)
      (((1 / 2 ^ κ + (1 / 2 ^ κ + εMid) : ℝ≥0) : ℝ≥0∞)) := by
  have _ := hd_eq
  have hbk_c := (ProbComp.closeTo_replicate_sampleModNat_add_size (n κ * ℓ_g κ * 2 ^ m κ) κ
    (F.q κ)).symm
  have hbk := bind_uniformOfFintype_decode_eq
    (flatToBkMasksEquiv (n κ) (ℓ_g κ) (2 ^ m κ) (F.q κ))
    (fun r i j => decodePolyResidues (2 ^ m κ) (F.q κ)
      ((r.drop ((i.val * ℓ_g κ + j.val) * 2 ^ m κ)).take (2 ^ m κ)))
    (fun v => funext fun i => funext fun j => decode_bkMask_eq v i j)
  peel_binds
  simp only [ENNReal.coe_add]
  rw [hbk]
  have h1 := hbk_c.bind fun r0 _ =>
    hbk_c.bind fun r1 _ =>
    CloseTo.bind_right (ProbComp.eval (sampleBkErr κ)) fun be _ => hmid sIn s r0 r1 be
  have h1' : CloseTo _ _ (((1 / 2 ^ κ + (1 / 2 ^ κ + εMid) : ℝ≥0) : ℝ≥0∞)) :=
    h1.mono (by
      push_cast
      simp only [one_div]
      exact le_rfl)
  convert h1' using 1
  · simp only [PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun a0 => ?_)
    rw [hbk]
    simp only [PMF.bind_map, Function.comp_def, decode_bkMask_eq]
    exact congrArg _ (funext fun a1 => congrArg _ (funext fun be => (hrhs_eq sIn s a0 a1 be).symm))
  · push_cast
    rfl

private theorem stat_autRealOfPrefix {F : Family} {m n ℓ_g : ℕ → ℕ}
    {sampleSIn : ℕ → ProbComp (List ℤ)}
    {sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ))}
    {realKeyGen : ℕ → ProbComp (List Bool × List Bool)} {realBase : ℕ → PMF (List Bool)}
    {εMid : ℕ → ℝ≥0} {εMidE : ℕ → ℝ≥0∞}
    (hm : ∀ κ, F.d κ = 2 ^ m κ)
    (hε : Negligible (fun κ => 1 / 2 ^ κ + (1 / 2 ^ κ + εMid κ)))
    (hεLe : ∀ κ, εMidE κ ≤ (εMid κ : ℝ≥0∞))
    (lhs rhs : ℕ → List ℤ → List ℕ → List ℕ → List ℕ → (List (List ℕ) × List (List ℕ)) →
      PMF (List Bool))
    (lhsU : ∀ κ, List ℤ → List ℕ →
      (Fin (n κ) → Fin (ℓ_g κ) → Negacyclic (ZMod (F.q κ)) (2 ^ m κ)) →
      (Fin (n κ) → Fin (ℓ_g κ) → Negacyclic (ZMod (F.q κ)) (2 ^ m κ)) →
      (List (List ℕ) × List (List ℕ)) → PMF (List Bool))
    (hmid : ∀ κ sIn s r0 r1 be,
      CloseTo (lhs κ sIn s r0 r1 be) (rhs κ sIn s r0 r1 be) (εMidE κ))
    (hrhs_eq : ∀ κ sIn s a0 a1 be,
      rhs κ sIn s (List.ofFn fun i => (a0 i).val) (List.ofFn fun i => (a1 i).val) be =
        lhsU κ sIn s (flatToBkMasksEquiv (n κ) (ℓ_g κ) (2 ^ m κ) (F.q κ) a0)
          (flatToBkMasksEquiv (n κ) (ℓ_g κ) (2 ^ m κ) (F.q κ) a1) be)
    (hmatch : ∀ κ,
      (ProbComp.eval (realKeyGen κ)).map Prod.fst =
        ((ProbComp.eval (sampleSIn κ)).bind fun sIn => (ProbComp.eval (F.sampleS κ)).bind fun s =>
          (ProbComp.eval (OracleComp.replicate (n κ * ℓ_g κ * 2 ^ m κ)
            (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * 2 ^ m κ + (F.q κ).size) (F.q κ)))).bind
              fun r0 =>
          (ProbComp.eval (OracleComp.replicate (n κ * ℓ_g κ * 2 ^ m κ)
            (ProbComp.sampleModNat (κ + n κ * ℓ_g κ * 2 ^ m κ + (F.q κ).size) (F.q κ)))).bind
              fun r1 =>
          (ProbComp.eval (sampleBkErr κ)).bind fun be => lhs κ sIn s r0 r1 be) ∧
      realBase κ =
        ((ProbComp.eval (sampleSIn κ)).bind fun sIn => (ProbComp.eval (F.sampleS κ)).bind fun s =>
          (PMF.uniformOfFintype
            (Fin (n κ) → Fin (ℓ_g κ) → Negacyclic (ZMod (F.q κ)) (2 ^ m κ))).bind fun a0 =>
          (PMF.uniformOfFintype
            (Fin (n κ) → Fin (ℓ_g κ) → Negacyclic (ZMod (F.q κ)) (2 ^ m κ))).bind fun a1 =>
          (ProbComp.eval (sampleBkErr κ)).bind fun be => lhsU κ sIn s a0 a1 be)) :
    StatisticallyIndistinguishable (fun κ => (ProbComp.eval (realKeyGen κ)).map Prod.fst)
      realBase := by
  refine ⟨fun κ => 1 / 2 ^ κ + (1 / 2 ^ κ + εMid κ), hε, fun κ => ?_⟩
  obtain ⟨hl, hr⟩ := hmatch κ
  dsimp only
  rw [hl, hr]
  exact closeTo_autRealPrefix (F := F) (m := m) (n := n) (ℓ_g := ℓ_g)
    (sampleSIn := sampleSIn) (sampleBkErr := sampleBkErr) κ (hm κ)
    (fun sIn s r0 r1 be => (hmid κ sIn s r0 r1 be).mono (hεLe κ)) (hrhs_eq κ)

private theorem closeTo_autRealTail {F : Family} {m n ℓ_ks : ℕ → ℕ}
    {sampleKskErr : ℕ → ProbComp (List ℕ)} (κ : ℕ) (hd_eq : F.d κ = 2 ^ m κ)
    (s : List ℕ) (fEvk : (Fin (2 ^ m κ) → Fin (ℓ_ks κ) → Fin (n κ) → ZMod (F.q κ)) →
      List ℕ → List Bool) :
    CloseTo (autRealTailRep F m n ℓ_ks sampleKskErr κ s fEvk)
      (autRealTailIdeal F m n ℓ_ks sampleKskErr κ s fEvk)
      (((1 / 2 ^ κ + 1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) := by
  have hksk_c := (ProbComp.closeTo_replicate_sampleModNat_add_size (2 ^ m κ * ℓ_ks κ * n κ) κ
    (F.q κ)).symm
  unfold autRealTailRep autRealTailIdeal
  rw [bind_uniformOfFintype_decode_eq (flatToKskMasksEquiv (2 ^ m κ) (ℓ_ks κ) (n κ) (F.q κ))
    (fun r j r' k => ((r.getD ((j.val * ℓ_ks κ + r'.val) * n κ + k.val) 0 : ℕ) : ZMod (F.q κ)))
    (fun v => funext fun j => funext fun r' => funext fun k => decode_kskMask_eq v j r' k)]
  refine (hksk_c.bind fun rk _ => CloseTo.bind_right (ProbComp.eval (sampleKskErr κ)) fun ke _ =>
    closeTo_samplePKWord_pair F κ (2 ^ m κ) hd_eq s _).mono ?_
  push_cast
  simp only [one_div]
  exact le_rfl

private theorem indCPAOn_of_autEvalKeyReal {F : Family} {m n ℓ_g ℓ_ak ℓ_ks : ℕ → ℕ}
    {αAk : Type} {βAk : ℕ → Type} {encAk : αAk ↪ List Bool}
    {sampleAk : ℕ → ProbComp αAk} {idealAk : ℕ → PMF αAk}
    {εAk : ℕ → ℝ≥0} {realKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {realBase : ℕ → PMF (List Bool)}
    {idealLaw : ∀ κ, PMF (βAk κ)} {encodeEk : ∀ κ, βAk κ → List Bool}
    (hm : ∀ κ, F.d κ = 2 ^ m κ) (hη1 : ∀ κ, F.η κ = 1)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓg : ComputableInPolyTime ℓ_g encUnary encUnary)
    (hℓak : ComputableInPolyTime ℓ_ak encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hsampleAkPPT : IsPPTOn encUnary encAk sampleAk)
    (hεAk : Negligible εAk)
    (hsampleAkClose : ∀ κ, CloseTo (ProbComp.eval (sampleAk κ)) (idealAk κ) (εAk κ))
    (hcirc : ComputationallyIndistinguishable realBase
      (fun κ => (idealLaw κ).bind fun ek =>
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw κ).map
          fun pk => encProd encBits encBits (encodeEk κ ek, pk)))
    (hsampleEq : (fun κ =>
        (PMF.uniformOfFintype (Fin (bkResidueCount (2 ^ m κ) (n κ) (ℓ_g κ)) → ZMod (F.q κ))).bind
          fun bkV =>
        (idealAk κ).bind fun akRes =>
        (uniformKSK (2 ^ m κ) (F.q κ) (ℓ_ak κ)).bind fun akNeg =>
        (PMF.uniformOfFintype
          (Fin (kskResidueCount (2 ^ m κ) (n κ) (ℓ_ks κ)) → ZMod (F.q κ))).map fun kskV =>
          encProd (encProd (encList encNat) (encProd encAk encKeySwitchKeyResidues))
            (encList encNat)
            ((encBkResidues ((bkVectorEquiv (2 ^ m κ) (n κ) (F.q κ) (ℓ_g κ)).symm bkV),
              (akRes, kskResidues akNeg)),
             encKskResidues ((kskVectorEquiv (2 ^ m κ) (n κ) (F.q κ) (ℓ_ks κ)).symm kskV))) =
      fun κ => (idealLaw κ).map (encodeEk κ))
    (hrealStat : StatisticallyIndistinguishable
      (fun κ => (ProbComp.eval (realKeyGen κ)).map Prod.fst) realBase)
    (hpkLWE : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn F.validMessages encBits realKeyGen (encryptWithAuxKey F) := by
  have hsample_ppt := isPPTOn_sampleIdealAutEvalKey (encAk := encAk)
    (F := F) (n := n) (ℓ_g := ℓ_g) (ℓ_ak := ℓ_ak) (ℓ_ks := ℓ_ks)
    hd hq hn hℓg hℓak hℓks hsampleAkPPT
  have hsample_stat := stat_sampleIdealAutEvalKey (encAk := encAk)
    (F := F) (m := m) (n := n) (ℓ_g := ℓ_g) (ℓ_ak := ℓ_ak) (ℓ_ks := ℓ_ks)
    (sampleAk := sampleAk) (idealAk := idealAk) (εAk := εAk) hm hεAk hsampleAkClose
  exact indCPAOn_of_evkKeyInd _ _ _ hsample_ppt (hsampleEq ▸ hsample_stat)
    (hrealStat.computationallyIndistinguishable.trans (by
      simpa only [PMF.bind_map, Function.comp_def] using hcirc))
    hd hq hη1 hU hE0 hE1 hpkLWE henc

private noncomputable def autAkTailRep (F : Family) (m n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ)
    (sampleAkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ)))
    (sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ) (sIn : List ℤ) (s r0 r1 : List ℕ)
    (be : List (List ℕ) × List (List ℕ)) : PMF (List Bool) :=
  (ProbComp.eval (OracleComp.replicate (ℓ_ak κ * 2 ^ m κ)
    (ProbComp.sampleModNat (κ + ℓ_ak κ * 2 ^ m κ + (F.q κ).size) (F.q κ)))).bind fun r5 =>
  (ProbComp.eval (OracleComp.replicate (ℓ_ak κ * 2 ^ m κ)
    (ProbComp.sampleModNat (κ + ℓ_ak κ * 2 ^ m κ + (F.q κ).size) (F.q κ)))).bind fun rN =>
  (ProbComp.eval (sampleAkErr κ)).bind fun ae =>
    autRealTailRep F m n ℓ_ks sampleKskErr κ s
      (autRealEvk (m κ) (n κ) (F.q κ) (ℓ_g κ) (ℓ_ak κ) (ℓ_ks κ) (b_g κ) (b_ak κ) (b_ks κ)
        sIn s (decodeBkSlice (2 ^ m κ) (F.q κ) (n κ) (ℓ_g κ) r0)
        (decodeBkSlice (2 ^ m κ) (F.q κ) (n κ) (ℓ_g κ) r1) be
        (decodeAkSlice (2 ^ m κ) (F.q κ) (ℓ_ak κ) r5)
        (decodeAkSlice (2 ^ m κ) (F.q κ) (ℓ_ak κ) rN) ae)

private noncomputable def autAkTailIdeal (F : Family) (m n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ)
    (sampleAkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ)))
    (sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ) (sIn : List ℤ) (s : List ℕ)
    (a0 a1 : Fin (n κ) → Fin (ℓ_g κ) → Negacyclic (ZMod (F.q κ)) (2 ^ m κ))
    (be : List (List ℕ) × List (List ℕ)) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Fin (ℓ_ak κ) → Negacyclic (ZMod (F.q κ)) (2 ^ m κ))).bind fun a5 =>
  (PMF.uniformOfFintype (Fin (ℓ_ak κ) → Negacyclic (ZMod (F.q κ)) (2 ^ m κ))).bind fun aN =>
  (ProbComp.eval (sampleAkErr κ)).bind fun ae =>
    autRealTailIdeal F m n ℓ_ks sampleKskErr κ s
      (autRealEvk (m κ) (n κ) (F.q κ) (ℓ_g κ) (ℓ_ak κ) (ℓ_ks κ) (b_g κ) (b_ak κ) (b_ks κ)
        sIn s a0 a1 be a5 aN ae)

private noncomputable def windowedAutAkTailRep (F : Family)
    (w m n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ)
    (sampleAkErr sampleAkNegErr sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ)
    (sIn : List ℤ) (s r0 r1 : List ℕ) (be : List (List ℕ) × List (List ℕ)) : PMF (List Bool) :=
  let S := decodePolyResidues (2 ^ m κ) (F.q κ) s
  (ProbComp.eval (OracleComp.replicate (w κ) (OracleComp.replicate (ℓ_ak κ * 2 ^ m κ)
    (ProbComp.sampleModNat (κ + ℓ_ak κ * 2 ^ m κ + (F.q κ).size) (F.q κ))))).bind fun rAk =>
  (ProbComp.eval (OracleComp.replicate (w κ) (OracleComp.replicate (ℓ_ak κ)
    (sampleAkErr κ)))).bind fun eAk =>
  (ProbComp.eval (OracleComp.replicate (ℓ_ak κ * 2 ^ m κ)
    (ProbComp.sampleModNat (κ + ℓ_ak κ * 2 ^ m κ + (F.q κ).size) (F.q κ)))).bind fun rAN =>
  (ProbComp.eval (OracleComp.replicate (ℓ_ak κ) (sampleAkNegErr κ))).bind fun eAN =>
    autRealTailRep F m n ℓ_ks sampleKskErr κ s
      (windowedAutRealEvk (m κ) (n κ) (F.q κ) (ℓ_g κ) (ℓ_ak κ) (ℓ_ks κ) (b_g κ) (b_ks κ) sIn s
        (decodeBkSlice (2 ^ m κ) (F.q κ) (n κ) (ℓ_g κ) r0)
        (decodeBkSlice (2 ^ m κ) (F.q κ) (n κ) (ℓ_g κ) r1) be
        (List.ofFn fun r : Fin (w κ) =>
          kskEncrypt (b_ak κ) S (galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow S)
            (decodeAkSlice (2 ^ m κ) (F.q κ) (ℓ_ak κ) (rAk.getD r.val []))
            (fun j => centerLiftPoly (decodePolyResidues (2 ^ m κ) (F.q κ)
              ((eAk.getD r.val []).getD j.val []))))
        (kskEncrypt (b_ak κ) S (galoisAutomorph (2 * 2 ^ m κ - 1)
          (odd_two_mul_two_pow_sub_one (m κ)) S)
          (decodeAkSlice (2 ^ m κ) (F.q κ) (ℓ_ak κ) rAN)
          (fun j => centerLiftPoly (decodePolyResidues (2 ^ m κ) (F.q κ) (eAN.getD j.val [])))))

private noncomputable def windowedAutAkTailIdeal (F : Family)
    (w m n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ)
    (sampleAkErr sampleAkNegErr sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ)
    (sIn : List ℤ) (s : List ℕ)
    (a0 a1 : Fin (n κ) → Fin (ℓ_g κ) → Negacyclic (ZMod (F.q κ)) (2 ^ m κ))
    (be : List (List ℕ) × List (List ℕ)) : PMF (List Bool) :=
  let S := decodePolyResidues (2 ^ m κ) (F.q κ) s
  (Probability.PMF.pi fun r : Fin (w κ) => kskLaw (ℓ_ak κ) (b_ak κ)
    ((ProbComp.eval (sampleAkErr κ)).map fun l =>
      castPoly (centerLiftPoly (decodePolyResidues (2 ^ m κ) (F.q κ) l)))
    S (galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow S)).bind fun ak =>
  (kskLaw (ℓ_ak κ) (b_ak κ) ((ProbComp.eval (sampleAkNegErr κ)).map fun l =>
      castPoly (centerLiftPoly (decodePolyResidues (2 ^ m κ) (F.q κ) l)))
    S (galoisAutomorph (2 * 2 ^ m κ - 1) (odd_two_mul_two_pow_sub_one (m κ)) S)).bind fun akNeg =>
    autRealTailIdeal F m n ℓ_ks sampleKskErr κ s
      (windowedAutRealEvk (m κ) (n κ) (F.q κ) (ℓ_g κ) (ℓ_ak κ) (ℓ_ks κ)
        (b_g κ) (b_ks κ) sIn s a0 a1 be (List.ofFn ak) akNeg)

/-- Conditional `Encryption.INDCPAOn` security for automorphic TFHE with actual public evaluation
keys `(bk, ak5, akNeg, ksk)` (where encryption is the pre-extraction RLWE ciphertext
`PublicKey.encryptWithAuxKey F` paired with public `(bk, ak5, akNeg, ksk)`), keeping the explicit
circular/KDM `ComputationallyIndistinguishable` premise `hcirc` strictly separate from `hpkLWE` and
`henc`. -/
theorem automorphicTFHE_indCPAOn_of_evalKeyInd
    {F : Family} {m n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ}
    {sampleSIn : ℕ → ProbComp (List ℤ)}
    {sampleBkErr sampleAkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ))}
    {sampleKskErr : ℕ → ProbComp (List ℕ)}
    (hm : ∀ κ, F.d κ = 2 ^ m κ) (hη1 : ∀ κ, F.η κ = 1)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓg : ComputableInPolyTime ℓ_g encUnary encUnary)
    (hℓak : ComputableInPolyTime ℓ_ak encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcirc : ComputationallyIndistinguishable
      (autRealBaseEnsemble F m n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks hm
        sampleSIn sampleBkErr sampleAkErr sampleKskErr)
      (fun κ => (uniformAutEvalKeyLaw (m κ) (n κ) (F.q κ) (ℓ_g κ) (ℓ_ak κ) (ℓ_ks κ)).bind fun ek =>
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw κ).map
          fun pk => encProd encBits encBits (encodeAutEvalKey ek, pk)))
    (hpkLWE : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn F.validMessages encBits
      (automorphicTFHEKeyGenWithEvalKeys F n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks
        sampleSIn sampleBkErr sampleAkErr sampleKskErr) (encryptWithAuxKey F) := by
  refine indCPAOn_of_autEvalKeyReal (encAk := encKeySwitchKeyResidues)
    (sampleAk := fun κ => sampleUniformKSKRes κ (F.d κ) (F.q κ) (ℓ_ak κ))
    (idealAk := fun κ => (uniformKSK (2 ^ m κ) (F.q κ) (ℓ_ak κ)).map kskResidues)
    (idealLaw := fun κ => uniformAutEvalKeyLaw (m κ) (n κ) (F.q κ) (ℓ_g κ) (ℓ_ak κ) (ℓ_ks κ))
    (encodeEk := fun _ => encodeAutEvalKey) (εAk := fun κ => 1 / 2 ^ κ)
    hm hη1 hd hq hn hℓg hℓak hℓks hU hE0 hE1
    (isPPTOn_sampleUniformKSKRes hd hq hℓak) negligible_one_div_two_pow
    (fun κ => by
      convert closeTo_sampleUniformKSKRes κ (2 ^ m κ) (F.q κ) (ℓ_ak κ) using 1
      · rw [hm κ]
      · rfl
      · push_cast
        simp only [one_div])
    hcirc
    (by
      funext κ
      simp only [uniformAutEvalKeyLaw, encodeAutEvalKey, kskResidues, pmf_norm, Function.comp_def]
      pmf_swap)
    ?_ hpkLWE henc
  refine stat_autRealOfPrefix (F := F) (m := m) (n := n) (ℓ_g := ℓ_g)
    (sampleSIn := sampleSIn) (sampleBkErr := sampleBkErr) hm
    (εMid := fun κ => (1 / 2 ^ κ + 1 / 2 ^ κ) + (1 / 2 ^ κ + 1 / 2 ^ κ))
    (εMidE := fun κ => 1 / 2 ^ κ + (1 / 2 ^ κ + (((1 / 2 ^ κ + 1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞))))
    (by negligible)
    (fun κ => le_of_eq (by simp [ENNReal.coe_add, one_div, add_assoc]))
    (fun κ => autAkTailRep F m n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks sampleAkErr sampleKskErr κ)
    (fun κ sIn s r0 r1 be =>
      autAkTailIdeal F m n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks sampleAkErr sampleKskErr κ sIn s
        (decodeBkSlice (2 ^ m κ) (F.q κ) (n κ) (ℓ_g κ) r0)
        (decodeBkSlice (2 ^ m κ) (F.q κ) (n κ) (ℓ_g κ) r1) be)
    (fun κ => autAkTailIdeal F m n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks sampleAkErr sampleKskErr κ)
    (fun κ sIn s r0 r1 be => by
      have hak_c := (ProbComp.closeTo_replicate_sampleModNat_add_size (ℓ_ak κ * 2 ^ m κ) κ
        (F.q κ)).symm
      dsimp only [autAkTailRep, autAkTailIdeal]
      simp_rw [bind_uniformOfFintype_decode_eq (flatToPolysEquiv (ℓ_ak κ) (2 ^ m κ) (F.q κ))
        (decodeAkSlice (2 ^ m κ) (F.q κ) (ℓ_ak κ))
        (fun v => funext fun j => decode_flatToPolysEquiv v j)]
      exact hak_c.bind fun r5 _ => hak_c.bind fun rN _ =>
        CloseTo.bind_right (ProbComp.eval (sampleAkErr κ)) fun ae _ =>
          closeTo_autRealTail (F := F) (m := m) (n := n) (ℓ_ks := ℓ_ks)
            (sampleKskErr := sampleKskErr) κ (hm κ) s _)
    (fun _ _ _ _ _ _ => by simp only [decodeBkSlice_ofFn])
    (fun κ => ⟨by
      simp only [pmf_norm, eval_automorphicTFHEKeyGenWithEvalKeys F n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks
        sampleSIn sampleBkErr sampleAkErr sampleKskErr κ (m κ) (hm κ), autAkTailRep, autRealTailRep]
      rfl, by
      unfold autRealBaseEnsemble autEvalKeyLaw autBootKeyLaw rgswVecLaw lweKskLaw sInIntLawOfSample
        Family.secretLaw bkErrLawOfSample akPairErrLawOfSample kskErrLawOfSample
        Family.pkErrorLaw Family.rankOneLaw
      simp only [pmf_norm, Function.comp_def, autAkTailIdeal, autRealTailIdeal]
      rfl⟩)

/-- Conditional `Encryption.INDCPAOn` security for windowed-automorphic TFHE with actual public
evaluation keys `(bk, ak, akNeg, ksk)` (where encryption is the pre-extraction RLWE ciphertext
`PublicKey.encryptWithAuxKey F` paired with public `(bk, ak, akNeg, ksk)`), keeping the explicit
circular/KDM `ComputationallyIndistinguishable` premise `hcirc` strictly separate from `hpkLWE` and
`henc`. -/
theorem windowedAutomorphicTFHE_indCPAOn_of_evalKeyInd
    {F : Family} {w m n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks : ℕ → ℕ}
    {sampleSIn : ℕ → ProbComp (List ℤ)}
    {sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ))}
    {sampleAkErr sampleAkNegErr sampleKskErr : ℕ → ProbComp (List ℕ)}
    (hm : ∀ κ, F.d κ = 2 ^ m κ) (hη1 : ∀ κ, F.η κ = 1)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓg : ComputableInPolyTime ℓ_g encUnary encUnary)
    (hℓak : ComputableInPolyTime ℓ_ak encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcirc : ComputationallyIndistinguishable
      (windowedAutRealBaseEnsemble F w m n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks hm
        sampleSIn sampleBkErr sampleAkErr sampleAkNegErr sampleKskErr)
      (fun κ => (uniformWindowedAutEvalKeyLaw (w κ) (m κ) (n κ) (F.q κ) (ℓ_g κ) (ℓ_ak κ)
          (ℓ_ks κ)).bind fun p =>
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw κ).map
          fun pk => encProd encBits encBits (encodeWindowedAutEvalKey p.1 p.2, pk)))
    (hpkLWE : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn F.validMessages encBits
      (windowedAutomorphicTFHEKeyGenWithEvalKeys F w n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks
        sampleSIn sampleBkErr sampleAkErr sampleAkNegErr sampleKskErr) (encryptWithAuxKey F) := by
  refine indCPAOn_of_autEvalKeyReal (encAk := encList encKeySwitchKeyResidues)
    (sampleAk := fun κ =>
      OracleComp.replicate (w κ) (sampleUniformKSKRes κ (F.d κ) (F.q κ) (ℓ_ak κ)))
    (idealAk := fun κ => (Probability.PMF.pi fun _ : Fin (w κ) =>
      uniformKSK (2 ^ m κ) (F.q κ) (ℓ_ak κ)).map kskFamilyResidues)
    (idealLaw := fun κ =>
      uniformWindowedAutEvalKeyLaw (w κ) (m κ) (n κ) (F.q κ) (ℓ_g κ) (ℓ_ak κ) (ℓ_ks κ))
    (encodeEk := fun _ p => encodeWindowedAutEvalKey p.1 p.2)
    (εAk := fun κ => (w κ : ℝ≥0) * (2 ^ κ : ℝ≥0)⁻¹) hm hη1 hd hq hn hℓg hℓak hℓks hU hE0 hE1
    ((isPPTOn_sampleUniformKSKRes hd hq hℓak).replicate hw)
    (PolynomiallyBounded.negligible_mul_inv_two_pow hw.polynomiallyBounded)
    (fun κ => by simpa only [hm κ, ENNReal.coe_mul, ENNReal.coe_natCast, one_div,
      ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat] using
      closeTo_uniformKSKRes_rep (w κ) κ (2 ^ m κ) (F.q κ) (ℓ_ak κ))
    hcirc (by
      funext κ
      simp only [uniformWindowedAutEvalKeyLaw, encodeWindowedAutEvalKey, kskResidues, pmf_norm,
        Function.comp_def]
      pmf_swap) ?_ hpkLWE henc
  let idl := windowedAutAkTailIdeal F w m n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks
    sampleAkErr sampleAkNegErr sampleKskErr
  let dBk κ := decodeBkSlice (2 ^ m κ) (F.q κ) (n κ) (ℓ_g κ)
  refine stat_autRealOfPrefix (F := F) (m := m) (n := n) (ℓ_g := ℓ_g)
    (sampleSIn := sampleSIn) (sampleBkErr := sampleBkErr) hm
    (εMid := fun κ => (w κ : ℝ≥0) * (2 ^ κ : ℝ≥0)⁻¹ + (1 / 2 ^ κ + (1 / 2 ^ κ + 1 / 2 ^ κ)))
    (εMidE := fun κ => (((w κ : ℝ≥0) * (1 / 2 ^ κ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) +
      (1 / 2 ^ κ + (((1 / 2 ^ κ + 1 / 2 ^ κ : ℝ≥0) : ℝ≥0∞))))
    (by negligible)
    (fun κ => le_of_eq (by simp [ENNReal.coe_add, one_div]))
    (windowedAutAkTailRep F w m n ℓ_g ℓ_ak ℓ_ks b_g b_ak b_ks
      sampleAkErr sampleAkNegErr sampleKskErr)
    (fun κ sIn s r0 r1 be => idl κ sIn s (dBk κ r0) (dBk κ r1) be) idl
    (fun κ sIn s r0 r1 be => by
      let S := decodePolyResidues (2 ^ m κ) (F.q κ) s
      dsimp only [windowedAutAkTailRep, idl, windowedAutAkTailIdeal]
      have hak_c := closeTo_autKSK_pi (w κ) κ (b_ak κ) (ℓ_ak κ) S
        (fun r => galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow S) (sampleAkErr κ)
      have hak_n_c := closeTo_autKSK_one κ (b_ak κ) (ℓ_ak κ) S
        (galoisAutomorph (2 * 2 ^ m κ - 1) (odd_two_mul_two_pow_sub_one (m κ)) S) (sampleAkNegErr κ)
      simpa only [pmf_norm, Function.comp_def, decodeAkSlice.eq_def, dBk] using
        hak_c.bind fun akL _ => hak_n_c.bind fun akNeg _ =>
          closeTo_autRealTail κ (hm κ) s (windowedAutRealEvk (m κ) (n κ) (F.q κ) (ℓ_g κ)
            (ℓ_ak κ) (ℓ_ks κ) (b_g κ) (b_ks κ) sIn s (dBk κ r0) (dBk κ r1) be akL akNeg))
    (fun _ _ _ _ _ _ => by simp only [dBk, decodeBkSlice_ofFn])
    (fun κ => ⟨by
      simp only [pmf_norm, eval_windowedAutomorphicTFHEKeyGenWithEvalKeys F w n ℓ_g ℓ_ak ℓ_ks
        b_g b_ak b_ks sampleSIn sampleBkErr sampleAkErr sampleAkNegErr sampleKskErr κ (m κ) (hm κ),
        windowedAutAkTailRep, encodeWindowedAutEvalKey, kskFamilyResidues, windowedAutRealEvk,
        autKskFromRaw, autRealTailRep, List.map_ofFn, Function.comp_def]
      pmf_swap, by
      unfold windowedAutRealBaseEnsemble windowedAutBootKeyLaw lweKskLaw rgswVecLaw
        sInIntLawOfSample Family.secretLaw bkErrLawOfSample akPolyErrLawOfSample kskErrLawOfSample
        Family.pkErrorLaw Family.rankOneLaw
      simp only [pmf_norm, idl, windowedAutAkTailIdeal, encodeWindowedAutEvalKey, kskFamilyResidues,
        windowedAutRealEvk, autRealTailIdeal, List.map_ofFn, Function.comp_def, decodePolyResidues]
      rfl⟩)

/-! ### 3. Public-Key Automorphic & Windowed-Automorphic PBS Decryption-Error Games -/

/-- Fresh public-key automorphic TFHE PBS decoding-failure game sharing `ek.ksk` between
`tfhePKEncrypt` and `autPBS`. -/
@[expose] noncomputable def automorphicTFHEPKPBSGame {m n q ℓ_g ℓ_ak ℓ_ks p : ℕ} [NeZero q]
    (b_g b_ak b_ks : ℕ) (sInLaw : PMF (Fin n → ℤ))
    (sLaw ePkLaw uLaw e0Law e1Law : PMF (Negacyclic ℤ (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : PMF ((Fin ℓ_ak → Negacyclic ℤ (2 ^ m)) × (Fin ℓ_ak → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p) : Game :=
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  do
    let s_in ← sInLaw
    let S ← sLaw
    let e_pk ← ePkLaw
    let u ← uLaw
    let e₀ ← e0Law
    let e₁ ← e1Law
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
    let ek ← autEvalKeyLaw b_g b_ak b_ks (castPoly S) s_in bkErrLaw akErrLaw kskErrLaw
    let pk := keyGenDet 1 (castPoly S) a (castPoly e_pk)
    let ct_in := tfhePKEncrypt b_ks (2 * 2 ^ m) pk ek.ksk (castPoly u) (castPoly e₀) (castPoly e₁)
      mSlot
    pure (decide (ZMod.modulusSwitch p
      ((autPBS b_g b_ak b_ks ek.abk ek.ksk f ct_in).phase (fun i => (s_in i : ZMod q))) ≠ outMsg))

/-- Fresh public-key windowed-automorphic TFHE PBS decoding-failure game sharing `ksk` between
`tfhePKEncrypt` and `windowedAutPBS`. -/
@[expose] noncomputable def windowedAutomorphicTFHEPKPBSGame {w m n q ℓ_g ℓ_ks p : ℕ} (ℓ_ak : ℕ)
    [NeZero q] (b_g b_ak b_ks : ℕ) (sInLaw : PMF (Fin n → ℤ))
    (sLaw ePkLaw uLaw e0Law e1Law : PMF (Negacyclic ℤ (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : Fin w → PMF (Negacyclic ℤ (2 ^ m)))
    (akNegErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p) : Game :=
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  do
    let s_in ← sInLaw
    let S ← sLaw
    let e_pk ← ePkLaw
    let u ← uLaw
    let e₀ ← e0Law
    let e₁ ← e1Law
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
    let wbk ← windowedAutBootKeyLaw ℓ_ak b_g b_ak (castPoly S) s_in
      bkErrLaw akErrLaw akNegErrLaw
    let ksk ← lweKskLaw b_ks (fun i => (s_in i : ZMod q)) (castPoly S).coeffs kskErrLaw
    let pk := keyGenDet 1 (castPoly S) a (castPoly e_pk)
    let ct_in := tfhePKEncrypt b_ks (2 * 2 ^ m) pk ksk (castPoly u) (castPoly e₀) (castPoly e₁)
      mSlot
    pure (decide (ZMod.modulusSwitch p
      ((windowedAutPBS b_g b_ak b_ks wbk ksk f ct_in).phase (fun i => (s_in i : ZMod q))) ≠ outMsg))

private theorem toOuterMeasure_pkPrefix_bind_le {m n q : ℕ} [NeZero q]
    (B_s B_pk B_u B_e' : ℕ) (sInLaw : PMF (Fin n → ℤ))
    (sLaw ePkLaw uLaw e0Law e1Law : PMF (Negacyclic ℤ (2 ^ m)))
    (δ_s δ_pk δ_u δ_e0 δ_e1 δ_rest : ℝ≥0) (ev : Set Bool)
    (cont : (Fin n → ℤ) → Negacyclic ℤ (2 ^ m) → Negacyclic ℤ (2 ^ m) →
      Negacyclic ℤ (2 ^ m) → Negacyclic ℤ (2 ^ m) → Negacyclic ℤ (2 ^ m) →
      Negacyclic (ZMod q) (2 ^ m) → PMF Bool)
    (hs : sLaw.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hpk : ePkLaw.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : uLaw.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_u : ℤ)} ≤ δ_u)
    (he0 : e0Law.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_e' : ℤ)} ≤ δ_e0)
    (he1 : e1Law.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_e' : ℤ)} ≤ δ_e1)
    (hgood : ∀ s_in ∈ sInLaw.support, ∀ S e_pk u e₀ e₁ a,
      (∀ i, |S.coeffs i| ≤ (B_s : ℤ)) → (∀ i, |e_pk.coeffs i| ≤ (B_pk : ℤ)) →
      (∀ i, |u.coeffs i| ≤ (B_u : ℤ)) → (∀ i, |e₀.coeffs i| ≤ (B_e' : ℤ)) →
      (∀ i, |e₁.coeffs i| ≤ (B_e' : ℤ)) →
      (cont s_in S e_pk u e₀ e₁ a).toOuterMeasure ev ≤ (δ_rest : ℝ≥0∞)) :
    ((do
      let s_in ← sInLaw
      let S ← sLaw
      let e_pk ← ePkLaw
      let u ← uLaw
      let e₀ ← e0Law
      let e₁ ← e1Law
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      cont s_in S e_pk u e₀ e₁ a).toOuterMeasure ev).toNNReal ≤
      δ_s + δ_pk + δ_u + δ_e0 + δ_e1 + δ_rest := by
  have hle : (do
      let s_in ← sInLaw
      let S ← sLaw
      let e_pk ← ePkLaw
      let u ← uLaw
      let e₀ ← e0Law
      let e₁ ← e1Law
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      cont s_in S e_pk u e₀ e₁ a).toOuterMeasure ev ≤
      ((δ_s + δ_pk + δ_u + δ_e0 + δ_e1 + δ_rest : ℝ≥0) : ℝ≥0∞) := by
    simp only [pmf_norm, ENNReal.coe_add]
    have hbadS : sInLaw.toOuterMeasure {s | s ∉ sInLaw.support} ≤ 0 :=
      (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ h =>
        not_not.mpr h).le
    refine (PMF.toOuterMeasure_bind_le_add sInLaw _ {s | s ∉ sInLaw.support} ev _
        fun s_in _ hs_in =>
      (PMF.toOuterMeasure_bind_le_add sLaw _ _ ev
        ((δ_pk : ℝ≥0∞) + δ_u + δ_e0 + δ_e1 + δ_rest) fun S _ hS =>
      (PMF.toOuterMeasure_bind_le_add ePkLaw _ _ ev
        ((δ_u : ℝ≥0∞) + δ_e0 + δ_e1 + δ_rest) fun e_pk _ he_pk =>
      (PMF.toOuterMeasure_bind_le_add uLaw _ _ ev
        ((δ_e0 : ℝ≥0∞) + δ_e1 + δ_rest) fun u _ hu' =>
      (PMF.toOuterMeasure_bind_le_add e0Law _ _ ev
        ((δ_e1 : ℝ≥0∞) + δ_rest) fun e₀ _ he₀ =>
      (PMF.toOuterMeasure_bind_le_add e1Law _ _ ev (δ_rest : ℝ≥0∞) fun e₁ _ he₁ =>
        PMF.toOuterMeasure_bind_le _ _ _ fun a =>
          hgood s_in (not_not.mp hs_in) S e_pk u e₀ e₁ a (not_not.mp hS) (not_not.mp he_pk)
            (not_not.mp hu') (not_not.mp he₀) (not_not.mp he₁)
      ).trans (add_le_add he1 le_rfl)).trans ((add_le_add he0 le_rfl).trans_eq (by ring))
      ).trans ((add_le_add hu le_rfl).trans_eq (by ring))
      ).trans ((add_le_add hpk le_rfl).trans_eq (by ring))
      ).trans ((add_le_add hs le_rfl).trans_eq (by ring))).trans
      ((add_le_add hbadS le_rfl).trans_eq (zero_add _))
  have hfin : (do
      let s_in ← sInLaw
      let S ← sLaw
      let e_pk ← ePkLaw
      let u ← uLaw
      let e₀ ← e0Law
      let e₁ ← e1Law
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
      cont s_in S e_pk u e₀ e₁ a).toOuterMeasure ev ≠ ⊤ :=
    ((Probability.PMF.toOuterMeasure_le_one _ _).trans_lt ENNReal.one_lt_top).ne
  ennreal_to_nnreal at hle
  exact hle

private theorem pkEncrypt_halfModulus_phase {m n q ℓ_ks : ℕ} [NeZero q] (b_ks : ℕ)
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (S e_pk u e₀ e₁ : Negacyclic ℤ (2 ^ m))
    (a : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ)
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks) (err : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q)) (castPoly S).coeffs ksk err)
    (hnoise : (e_pk * u + e₁ - e₀ * S).coeffs 0 = ((q / 2 : ℕ) : ℤ))
    (herr0 : ∀ j r, err j r = 0) (mSlot : ZMod (2 * 2 ^ m)) :
    have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
    (tfhePKEncrypt b_ks (2 * 2 ^ m) (keyGenDet 1 (castPoly S) a (castPoly e_pk)) ksk
        (castPoly u) (castPoly e₀) (castPoly e₁) mSlot).phase (fun i => (s_in i : ZMod q)) =
      (((mSlot.val : ℤ) * (q / (2 * 2 ^ m) : ℕ) + ((q / 2 : ℕ) : ℤ) : ℤ) : ZMod q) := by
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  dsimp only
  unfold tfhePKEncrypt
  rw [phase_lweKeySwitch b_ks hq_ks _ _ _ err hksk,
    phase_sampleExtract (castPoly S), phase_encryptDet_keyGenDet, Nat.cast_one, one_smul,
    Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_algebraMap, Fin.val_zero,
    ite_eq_left rfl, show lweKSNoise b_ks _ err = 0 by simp [lweKSNoise, herr0],
    Int.cast_zero, sub_zero]
  have hpoly : (castPoly (e_pk * u + e₁ - e₀ * S) : Negacyclic (ZMod q) (2 ^ m)) =
      castPoly e_pk * castPoly u + castPoly e₁ - castPoly e₀ * castPoly S := by
    simp [map_sub, map_add, map_mul]
  rw [show ((castPoly e_pk * castPoly u + castPoly e₁ - castPoly e₀ * castPoly S :
      Negacyclic (ZMod q) (2 ^ m))).coeffs 0 = (((q / 2 : ℕ) : ℤ) : ZMod q) by
    rw [← hpoly]
    exact congrArg Int.cast hnoise]
  rw [show (q / (2 * 2 ^ m) : ℕ) = q / (2 ^ m * 2) by rw [mul_comm]]
  norm_cast
  push_cast
  ring

private theorem exists_isKSK_of_mem_support {d q ℓ b B : ℕ} [NeZero q]
    (errLaw : PMF (Negacyclic ℤ d)) (S payload : Negacyclic (ZMod q) d)
    (hsupp : ∀ e ∈ errLaw.support, ∀ i, |e.coeffs i| ≤ (B : ℤ))
    {ksk : KeySwitchKey d q ℓ} (hk : ksk ∈ (kskLaw ℓ b (errLaw.map (castPoly (q := q)))
      S payload).support) :
    ∃ e : Fin ℓ → Negacyclic ℤ d, IsKSK b S payload ksk e ∧ ∀ j i, |(e j).coeffs i| ≤ (B : ℤ) := by
  obtain ⟨e, he, hmem⟩ := exists_isKSK_of_mem_support_kskLaw hk
  exact ⟨e, he, fun j => hsupp (e j) (hmem j)⟩

/-- Eight-source union bound on `automorphicTFHEPKPBSGame` (unguarded at `p = 1`). -/
theorem succProbability_automorphicTFHEPKPBSGame_le {m n q ℓ_g ℓ_ak ℓ_ks p : ℕ} [NeZero q]
    [NeZero p] (hm : p ≠ 1 → n ≠ 0 → 1 ≤ m) (b_g b_ak b_ks B_s B_pk B_u B_e' B_rgsw B_ak B_ks : ℕ)
    (hq_g : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g))
    (hq_ak : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_ak * b_ak)) (hq_ks : p ≠ 1 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (sInLaw : PMF (Fin n → ℤ))
    (sLaw ePkLaw uLaw e0Law e1Law : PMF (Negacyclic ℤ (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : PMF ((Fin ℓ_ak → Negacyclic ℤ (2 ^ m)) × (Fin ℓ_ak → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : p ≠ 1 → IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p)
    (hfm : p ≠ 1 → f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hflat : p ≠ 1 → ∀ s_in ∈ sInLaw.support, ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * (2 ^ m : ℚ) / q * (tfhePKNoiseBound (2 ^ m) B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℚ) +
          (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q) +
        (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|) → f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot)
    (hbudget : p ≠ 1 →
      2 * p * autPBSNoiseBound m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_ks +
        2 * (p - 1) * (q % p) < q)
    (δ_s δ_pk δ_u δ_e0 δ_e1 δ_bk δ_ak δ_ks : ℝ≥0)
    (hs : p ≠ 1 → sLaw.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hpk : p ≠ 1 → ePkLaw.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : p ≠ 1 → uLaw.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_u : ℤ)} ≤ δ_u)
    (he0 : p ≠ 1 → e0Law.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_e' : ℤ)} ≤ δ_e0)
    (he1 : p ≠ 1 → e1Law.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_e' : ℤ)} ≤ δ_e1)
    (hbk : p ≠ 1 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hak : p ≠ 1 → n ≠ 0 → akErrLaw.toOuterMeasure
      {err | ¬ ∀ j i, |(err.1 j).coeffs i| ≤ B_ak ∧ |(err.2 j).coeffs i| ≤ B_ak} ≤ δ_ak)
    (hks : p ≠ 1 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ks) :
    (automorphicTFHEPKPBSGame b_g b_ak b_ks sInLaw sLaw ePkLaw uLaw e0Law e1Law bkErrLaw akErrLaw
      kskErrLaw f mSlot outMsg).succProbability ≤
      δ_s + δ_pk + δ_u + δ_e0 + δ_e1 + (δ_bk + δ_ak + δ_ks) := by
  by_cases hp1 : p = 1
  · subst hp1
    change ((automorphicTFHEPKPBSGame ..) true).toNNReal ≤ _
    simp [automorphicTFHEPKPBSGame, Subsingleton.elim _ outMsg]
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  change ((automorphicTFHEPKPBSGame ..) true).toNNReal ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton]
  by_cases hn0 : n = 0
  · subst hn0
    refine ((toOuterMeasure_pkPrefix_bind_le B_s B_pk B_u B_e' sInLaw sLaw ePkLaw uLaw e0Law
      e1Law δ_s δ_pk δ_u δ_e0 δ_e1 δ_ks {true} _ (hs hp1) (hpk hp1) (hu hp1) (he0 hp1) (he1 hp1)
      fun s_in hs_in S e_pk u e₀ e₁ a hS he_pk hu' he₀ he₁ => by
        simp only [autEvalKeyLaw, autBootKeyLaw, pmf_norm]
        refine Probability.PMF.toOuterMeasure_bind_le _ _ {true} fun _ =>
          Probability.PMF.toOuterMeasure_bind_le _ _ {true} fun _ =>
          Probability.PMF.toOuterMeasure_bind_le _ _ {true} fun _ =>
          Probability.PMF.toOuterMeasure_bind_le _ _ {true} fun _ =>
          toOuterMeasure_lweKskLaw_bind_le b_ks B_ks (fun i => (s_in i : ZMod q))
            (castPoly S).coeffs kskErrLaw δ_ks {true} _ (hks hp1) fun ksk ⟨e_ksk, hk, he⟩ => by
            rw [tfhePK_autPBS_decode_correct (fun _ h => absurd rfl h) b_g b_ak b_ks
              B_s B_pk B_u B_e' B_rgsw B_ak B_ks hq_g hq_ak hq_ks S e_pk u e₀ e₁ a s_in _
              Fin.elim0 Fin.elim0 (fun _ => 0) (fun _ => 0) (fun _ h => absurd rfl h)
              (fun _ k => k.elim0) (fun _ k => k.elim0) (fun _ h => absurd rfl h)
              (fun _ h => absurd rfl h) ksk e_ksk (fun _ => hk) (fun _ => hS) (fun _ => he_pk)
              (fun _ => hu') (fun _ => he₀) (fun _ => he₁) (fun _ => he) f hf mSlot outMsg hfm
              (fun h => hflat h s_in hs_in) hbudget]
            simp).trans ?_)
    exact_mod_cast add_le_add (le_refl (δ_s + δ_pk + δ_u + δ_e0 + δ_e1))
      (le_add_self : δ_ks ≤ δ_bk + δ_ak + δ_ks)
  exact toOuterMeasure_pkPrefix_bind_le B_s B_pk B_u B_e' sInLaw sLaw ePkLaw uLaw e0Law e1Law
    δ_s δ_pk δ_u δ_e0 δ_e1 (δ_bk + δ_ak + δ_ks) {true} _
    (hs hp1) (hpk hp1) (hu hp1) (he0 hp1) (he1 hp1)
    fun s_in hs_in S e_pk u e₀ e₁ a hS he_pk hu' he₀ he₁ => by
      simp only [autEvalKeyLaw, autBootKeyLaw, pmf_norm, ENNReal.coe_add]
      refine (toOuterMeasure_rgswVec_bind_le b_g B_rgsw (castPoly S)
        (fun i => negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val)
        bkErrLaw δ_bk (δ_ak + δ_ks) {true} _ (hbk hp1) fun bk ⟨e_bk₀, e_bk₁, hbk_eq, hb₀, hb₁⟩ =>
        PMF.toOuterMeasure_bind_le _ _ _ fun a₅ => PMF.toOuterMeasure_bind_le _ _ _ fun a_neg =>
        (PMF.toOuterMeasure_bind_le_add akErrLaw _ _ {true} (δ_ks : ℝ≥0∞) fun akErr _ hakErr =>
          toOuterMeasure_lweKskLaw_bind_le b_ks B_ks (fun i => (s_in i : ZMod q))
            (castPoly S).coeffs kskErrLaw δ_ks {true} _ (hks hp1)
            fun ksk ⟨e_ksk, hksk_eq, he_ksk⟩ => by
            rw [tfhePK_autPBS_decode_correct hm b_g b_ak b_ks B_s B_pk B_u B_e'
              B_rgsw B_ak B_ks hq_g hq_ak hq_ks S e_pk u e₀ e₁ a s_in
              ⟨bk, kskEncrypt b_ak (castPoly S) _ a₅ akErr.1,
                kskEncrypt b_ak (castPoly S) _ a_neg akErr.2⟩ e_bk₀ e_bk₁
              akErr.1 akErr.2 (fun _ _ => ⟨hbk_eq, isKSK_kskEncrypt _ _ _ _ _,
                isKSK_kskEncrypt _ _ _ _ _⟩)
              (fun _ => hb₀) (fun _ => hb₁) (fun _ _ j i => (not_not.mp hakErr j i).1)
              (fun _ _ j i => (not_not.mp hakErr j i).2) ksk e_ksk (fun _ => hksk_eq)
              (fun _ => hS) (fun _ => he_pk) (fun _ => hu') (fun _ => he₀) (fun _ => he₁)
              (fun _ => he_ksk) f hf mSlot outMsg hfm (fun h => hflat h s_in hs_in) hbudget]
            simp).trans (add_le_add (hak hp1 hn0) le_rfl)).trans_eq (by
        simp [ENNReal.coe_add, add_assoc])

/-- Sub-Gaussian specialization of `succProbability_automorphicTFHEPKPBSGame_le` (no positivity
guard on variance proxies). -/
theorem succProbability_automorphicTFHEPKPBSGame_le_of_subgaussian
    {m n q ℓ_g ℓ_ak ℓ_ks p : ℕ} [NeZero q] [NeZero p]
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (hm : p ≠ 1 → n ≠ 0 → 1 ≤ m) (b_g b_ak b_ks B_s B_pk B_u B_e' B_rgsw B_ak B_ks : ℕ)
    (hq_g : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g))
    (hq_ak : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_ak * b_ak)) (hq_ks : p ≠ 1 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (sInLaw : PMF (Fin n → ℤ)) (val : Ω → ℤ)
    (μS μPk μU μE0 μE1 : Fin (2 ^ m) → PMF Ω)
    (μBk : Fin n → RGSWCoeffIdx (2 ^ m) ℓ_g → PMF Ω)
    (μAk : RGSWCoeffIdx (2 ^ m) ℓ_ak → PMF Ω) (μKs : Fin (2 ^ m) × Fin ℓ_ks → PMF Ω)
    (σS σPk σU σE0 σE1 σBk σAk σKs : ℝ≥0)
    (hsubS : p ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σS ^ 2) (μS i).toMeasure)
    (hsubPk : p ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σPk ^ 2) (μPk i).toMeasure)
    (hsubU : p ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σU ^ 2) (μU i).toMeasure)
    (hsubE0 : p ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σE0 ^ 2) (μE0 i).toMeasure)
    (hsubE1 : p ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σE1 ^ 2) (μE1 i).toMeasure)
    (hsubBk : p ≠ 1 → ∀ k idx,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σBk ^ 2) (μBk k idx).toMeasure)
    (hsubAk : p ≠ 1 → n ≠ 0 → ∀ idx,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σAk ^ 2) (μAk idx).toMeasure)
    (hsubKs : p ≠ 1 → ∀ jr, HasSubgaussianMGF (fun x => (val x : ℝ)) (σKs ^ 2) (μKs jr).toMeasure)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : p ≠ 1 → IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p)
    (hfm : p ≠ 1 → f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hflat : p ≠ 1 → ∀ s_in ∈ sInLaw.support, ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * (2 ^ m : ℚ) / q * (tfhePKNoiseBound (2 ^ m) B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℚ) +
          (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q) +
        (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|) → f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot)
    (hbudget : p ≠ 1 →
      2 * p * autPBSNoiseBound m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_ks +
        2 * (p - 1) * (q % p) < q) :
    (automorphicTFHEPKPBSGame b_g b_ak b_ks sInLaw
      ((Probability.PMF.pi μS).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μPk).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μU).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μE0).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μE1).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      (bkErrLawOfCoeff val μBk)
      ((Probability.PMF.pi μAk).map fun ω => (rgswErrPoly₀ val ω, rgswErrPoly₁ val ω))
      ((Probability.PMF.pi μKs).map fun ω j r => val (ω (j, r)))
      f mSlot outMsg).succProbability ≤
      Real.toNNReal ((2 ^ m : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σS : ℝ) ^ 2)))) +
      Real.toNNReal ((2 ^ m : ℝ) * (2 * Real.exp (-((B_pk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σPk : ℝ) ^ 2))))
        +
      Real.toNNReal ((2 ^ m : ℝ) * (2 * Real.exp (-((B_u + 1 : ℕ) : ℝ) ^ 2 / (2 * (σU : ℝ) ^ 2)))) +
      Real.toNNReal ((2 ^ m : ℝ) * (2 * Real.exp (-((B_e' + 1 : ℕ) : ℝ) ^ 2 / (2 * (σE0 : ℝ) ^ 2))))
        +
      Real.toNNReal ((2 ^ m : ℝ) * (2 * Real.exp (-((B_e' + 1 : ℕ) : ℝ) ^ 2 / (2 * (σE1 : ℝ) ^ 2))))
        +
      (Real.toNNReal ((2 * n * ℓ_g * 2 ^ m : ℝ) *
          (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σBk : ℝ) ^ 2)))) +
        Real.toNNReal ((2 * ℓ_ak * 2 ^ m : ℝ) *
          (2 * Real.exp (-((B_ak + 1 : ℕ) : ℝ) ^ 2 / (2 * (σAk : ℝ) ^ 2)))) +
        Real.toNNReal ((2 ^ m * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σKs : ℝ) ^ 2))))) :=
  succProbability_automorphicTFHEPKPBSGame_le hm b_g b_ak b_ks B_s B_pk B_u B_e' B_rgsw
    B_ak B_ks hq_g hq_ak hq_ks sInLaw _ _ _ _ _ _ _ _ f hf mSlot outMsg hfm hflat hbudget
    _ _ _ _ _ _ _ _
    (fun h => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μS val σS B_s (hsubS h))
    (fun h => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μPk val σPk B_pk (hsubPk h))
    (fun h => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μU val σU B_u (hsubU h))
    (fun h => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μE0 val σE0 B_e' (hsubE0 h))
    (fun h => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μE1 val σE1 B_e' (hsubE1 h))
    (fun h => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      bkErrLawOfCoeff_tail_subgaussian_le val μBk σBk B_rgsw (hsubBk h))
    (fun h hn => (Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μAk val σAk B_ak
      (hsubAk h hn) _ _ fun ω hω hall => absurd (fun j i =>
        ⟨hall ⟨false, j, i⟩, hall ⟨true, j, i⟩⟩) hω).trans_eq (by
      simp only [card_rgswCoeffIdx, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]))
    (fun h => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      kskErrLaw_tail_subgaussian_le val μKs σKs B_ks (hsubKs h))

private theorem decide_halfModulus_failure {m n q p : ℕ} [NeZero p]
    (s_in : Fin n → ℤ) (f : ZMod (2 * 2 ^ m) → ZMod q) (mSlot : ZMod (2 * 2 ^ m))
    (outMsg : ZMod p) (ct : LWECiphertext n q) (e_out : ℤ) (B : ℕ)
    (hph : ct.phase (fun i => (s_in i : ZMod q)) = f (mSlot + (2 ^ m : ℕ)) + (e_out : ZMod q))
    (hbd : |e_out| ≤ B) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (hfm : f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget : 2 * p * B + 2 * (p - 1) * (q % p) < q) (hne : outMsg ≠ -outMsg) :
    decide (ZMod.modulusSwitch p (ct.phase (fun i => (s_in i : ZMod q))) ≠ outMsg) = true := by
  refine decide_eq_true ?_
  rw [hph, hf, hfm, modulusSwitch_neg_scaled_add_eq outMsg hbd hbudget]
  exact hne.symm

private theorem halfModulus_scaled_and_tol {m n q : ℕ} [NeZero q] (hdq : 2 * 2 ^ m ∣ q)
    (s_in : Fin n → ℤ) (f : ZMod (2 * 2 ^ m) → ZMod q) (mSlot : ZMod (2 * 2 ^ m))
    (hf : IsNegacyclicLUT (2 ^ m) q f)
    (htol : ∀ δ : ℤ, |(δ : ℚ)| ≤ 1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)| →
      f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot) :
    (∃ k : ℤ,
      |(2 * (2 ^ m : ℚ)) / q *
        (((mSlot.val : ℤ) * (q / (2 * 2 ^ m) : ℕ) + ((q / 2 : ℕ) : ℤ) : ℤ) : ℚ) -
        (((mSlot + (2 ^ m : ℕ)).val : ℚ) + (k : ℚ) * (2 * (2 ^ m : ℚ)))| ≤ 0) ∧
    (∀ δ : ℤ, |(δ : ℚ)| ≤ 0 + (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|) →
      f (mSlot + (2 ^ m : ℕ) + (δ : ZMod (2 * 2 ^ m))) = f (mSlot + (2 ^ m : ℕ))) :=
  ⟨by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      exists_halfModulus_scaled_eq (d := 2 ^ m) hdq mSlot,
   fun δ hδ => by
    rw [add_right_comm, hf, hf, htol δ (by linarith)]⟩

/-- Exact `= 1` half-modulus failure witness for `automorphicTFHEPKPBSGame` when public-key noise
equals `q / 2`, `kskErrLaw` is supported on `0`, `2 * 2 ^ m ∣ q`, and `outMsg ≠ -outMsg`. -/
theorem succProbability_automorphicTFHEPKPBSGame_eq_one {m n q ℓ_g ℓ_ak ℓ_ks p : ℕ} [NeZero q]
    [NeZero p] (hm : n ≠ 0 → 1 ≤ m) (b_g b_ak b_ks B_rgsw B_ak : ℕ) (hdq : 2 * 2 ^ m ∣ q)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : n ≠ 0 → q ≤ 2 ^ (ℓ_ak * b_ak))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (sInLaw : PMF (Fin n → ℤ))
    (sLaw ePkLaw uLaw e0Law e1Law : PMF (Negacyclic ℤ (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : PMF ((Fin ℓ_ak → Negacyclic ℤ (2 ^ m)) × (Fin ℓ_ak → Negacyclic ℤ (2 ^ m))))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (hnoise : ∀ S ∈ sLaw.support, ∀ e_pk ∈ ePkLaw.support, ∀ u ∈ uLaw.support,
      ∀ e₀ ∈ e0Law.support, ∀ e₁ ∈ e1Law.support,
      (e_pk * u + e₁ - e₀ * S).coeffs 0 = ((q / 2 : ℕ) : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ k j i, |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hak_supp : n ≠ 0 → ∀ err ∈ akErrLaw.support,
      ∀ j i, |(err.1 j).coeffs i| ≤ B_ak ∧ |(err.2 j).coeffs i| ≤ B_ak)
    (hksk0 : ∀ err ∈ kskErrLaw.support, ∀ j r, err j r = 0)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p)
    (hfm : f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q)) (hne : outMsg ≠ -outMsg)
    (hbudget : 2 * p * autPBSNoiseBound m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks 0 +
      2 * (p - 1) * (q % p) < q)
    (htol : ∀ s_in ∈ sInLaw.support, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)| →
      f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot) :
    (automorphicTFHEPKPBSGame b_g b_ak b_ks sInLaw sLaw ePkLaw uLaw e0Law e1Law bkErrLaw akErrLaw
      kskErrLaw f mSlot outMsg).succProbability = 1 := by
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  have hgame : automorphicTFHEPKPBSGame b_g b_ak b_ks sInLaw sLaw ePkLaw uLaw e0Law e1Law
      bkErrLaw akErrLaw kskErrLaw f mSlot outMsg = PMF.pure true := by
    unfold automorphicTFHEPKPBSGame autEvalKeyLaw autBootKeyLaw rgswVecLaw lweKskLaw
    simp only [pmf_norm]
    refine PMF.bind_eq_pure_of_forall_mem_support fun s_in hs_in =>
      PMF.bind_eq_pure_of_forall_mem_support fun S hS =>
      PMF.bind_eq_pure_of_forall_mem_support fun e_pk he_pk =>
      PMF.bind_eq_pure_of_forall_mem_support fun u hu =>
      PMF.bind_eq_pure_of_forall_mem_support fun e₀ he₀ =>
      PMF.bind_eq_pure_of_forall_mem_support fun e₁ he₁ =>
      PMF.bind_eq_pure_of_forall_mem_support fun a _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun a₀ _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun a₁ _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun bkErr hbkErr =>
      PMF.bind_eq_pure_of_forall_mem_support fun a₅ _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun a_neg _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun akErr hakErr =>
      PMF.bind_eq_pure_of_forall_mem_support fun a_ks _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun err herr => ?_
    let ak5 := kskEncrypt b_ak (castPoly S) (galoisAutomorph 5 odd_five (castPoly S)) a₅ akErr.1
    let akNeg := kskEncrypt b_ak (castPoly S)
      (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly S)) a_neg akErr.2
    let ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks := ⟨fun j r =>
      lweEncrypt (fun i => (s_in i : ZMod q)) (a_ks j r)
        (2 ^ (r.val * b_ks) * (castPoly S).coeffs j + (err j r : ZMod q))⟩
    have hksk : IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q))
        (castPoly S).coeffs ksk err := fun _ _ => phase_lweEncrypt _ _ _
    obtain ⟨hscaled, hflat_h⟩ := halfModulus_scaled_and_tol hdq s_in f mSlot hf (htol s_in hs_in)
    have hph_in := pkEncrypt_halfModulus_phase b_ks hq_ks S e_pk u e₀ e₁ a s_in ksk err hksk
      (hnoise S hS e_pk he_pk u hu e₀ he₀ e₁ he₁) (hksk0 err herr) mSlot
    obtain ⟨e_out, hph_out, hbd_out⟩ := autPBS_correct_nGuard hm b_g b_ak b_ks B_rgsw B_ak 0 hq_g
      hq_ak hq_ks (castPoly S) s_in ⟨fun i => rgswEncrypt b_g (castPoly S)
        (negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val) (a₀ i) (a₁ i) (bkErr.1 i) (bkErr.2 i),
        ak5, akNeg⟩ (fun hn0 => ⟨bkErr.1, bkErr.2, akErr.1, akErr.2,
          ⟨fun _ => isRGSW_rgswEncrypt _ _ _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _,
            isKSK_kskEncrypt _ _ _ _ _⟩,
          fun k j i => (hbk_supp bkErr hbkErr k j i).1,
          fun k j i => (hbk_supp bkErr hbkErr k j i).2,
          fun j i => (hak_supp hn0 akErr hakErr j i).1,
          fun j i => (hak_supp hn0 akErr hakErr j i).2⟩)
      ksk err hksk (fun j r => by simp [hksk0 err herr]) f hf _ (mSlot + (2 ^ m : ℕ)) _ 0
      hph_in hscaled hflat_h
    exact congrArg (PMF.pure : Bool → PMF Bool)
      (decide_halfModulus_failure s_in f mSlot outMsg _ e_out _ hph_out hbd_out hf hfm hbudget hne)
  simp [hgame, Game.succProbability]

/-- Nine-source union bound on `windowedAutomorphicTFHEPKPBSGame` (unguarded at `p = 1`). -/
theorem succProbability_windowedAutomorphicTFHEPKPBSGame_le
    {w m n q ℓ_g ℓ_ak ℓ_ks p : ℕ} [NeZero q] [NeZero p]
    (hm : p ≠ 1 → n ≠ 0 → 1 ≤ m) (hw : p ≠ 1 → n ≠ 0 → 1 ≤ w)
    (b_g b_ak b_ks B_s B_pk B_u B_e' B_rgsw B_ak B_ks : ℕ)
    (hq_g : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g))
    (hq_ak : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_ak * b_ak)) (hq_ks : p ≠ 1 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (sInLaw : PMF (Fin n → ℤ))
    (sLaw ePkLaw uLaw e0Law e1Law : PMF (Negacyclic ℤ (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : Fin w → PMF (Negacyclic ℤ (2 ^ m)))
    (akNegErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : p ≠ 1 → IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p)
    (hfm : p ≠ 1 → f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hflat : p ≠ 1 → ∀ s_in ∈ sInLaw.support, ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * (2 ^ m : ℚ) / q * (tfhePKNoiseBound (2 ^ m) B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℚ) +
          (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q) +
        (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|) → f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot)
    (hbudget : p ≠ 1 →
      2 * p * windowedAutPBSNoiseBound w m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_ks +
        2 * (p - 1) * (q % p) < q)
    (δ_s δ_pk δ_u δ_e0 δ_e1 δ_bk : ℝ≥0) (δ_ak : Fin w → ℝ≥0) (δ_neg δ_ks : ℝ≥0)
    (hs : p ≠ 1 → sLaw.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hpk : p ≠ 1 → ePkLaw.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : p ≠ 1 → uLaw.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_u : ℤ)} ≤ δ_u)
    (he0 : p ≠ 1 → e0Law.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_e' : ℤ)} ≤ δ_e0)
    (he1 : p ≠ 1 → e1Law.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_e' : ℤ)} ≤ δ_e1)
    (hbk : p ≠ 1 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤ δ_bk)
    (hak : p ≠ 1 → n ≠ 0 → ∀ r : Fin w, (akErrLaw r).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ak : ℤ)} ≤ δ_ak r)
    (hneg : p ≠ 1 → n ≠ 0 →
      akNegErrLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_ak : ℤ)} ≤ δ_neg)
    (hks : p ≠ 1 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ks) :
    (windowedAutomorphicTFHEPKPBSGame ℓ_ak b_g b_ak b_ks sInLaw sLaw ePkLaw uLaw e0Law e1Law
      bkErrLaw akErrLaw akNegErrLaw kskErrLaw f mSlot outMsg).succProbability ≤
      δ_s + δ_pk + δ_u + δ_e0 + δ_e1 +
        (δ_bk + (∑ r : Fin w, (ℓ_ak : ℝ≥0) * δ_ak r) + (ℓ_ak : ℝ≥0) * δ_neg + δ_ks) := by
  by_cases hp1 : p = 1
  · subst hp1
    change ((windowedAutomorphicTFHEPKPBSGame ..) true).toNNReal ≤ _
    simp [windowedAutomorphicTFHEPKPBSGame, Subsingleton.elim _ outMsg]
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  change ((windowedAutomorphicTFHEPKPBSGame ..) true).toNNReal ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton]
  by_cases hn0 : n = 0
  · subst hn0
    refine ((toOuterMeasure_pkPrefix_bind_le B_s B_pk B_u B_e' sInLaw sLaw ePkLaw uLaw e0Law
      e1Law δ_s δ_pk δ_u δ_e0 δ_e1 δ_ks {true} _ (hs hp1) (hpk hp1) (hu hp1) (he0 hp1) (he1 hp1)
      fun s_in hs_in S e_pk u e₀ e₁ a hS he_pk hu' he₀ he₁ => by
        simp only [windowedAutBootKeyLaw, pmf_norm]
        refine Probability.PMF.toOuterMeasure_bind_le _ _ {true} fun _ =>
          Probability.PMF.toOuterMeasure_bind_le _ _ {true} fun _ =>
          Probability.PMF.toOuterMeasure_bind_le _ _ {true} fun _ =>
          toOuterMeasure_lweKskLaw_bind_le b_ks B_ks (fun i => (s_in i : ZMod q))
            (castPoly S).coeffs kskErrLaw δ_ks {true} _ (hks hp1) fun ksk ⟨e_ksk, hk, he⟩ => by
            rw [tfhePK_windowedAutPBS_decode_correct (fun _ h => absurd rfl h)
              (fun _ h => absurd rfl h) b_g b_ak b_ks
              B_s B_pk B_u B_e' B_rgsw B_ak B_ks hq_g hq_ak hq_ks S e_pk u e₀ e₁ a s_in _
              Fin.elim0 Fin.elim0 (fun _ _ => 0) (fun _ => 0) (fun _ h => absurd rfl h)
              (fun _ k => k.elim0) (fun _ k => k.elim0) (fun _ h => absurd rfl h)
              (fun _ h => absurd rfl h) ksk e_ksk (fun _ => hk) (fun _ => hS) (fun _ => he_pk)
              (fun _ => hu') (fun _ => he₀) (fun _ => he₁) (fun _ => he) f hf mSlot outMsg hfm
              (fun h => hflat h s_in hs_in) hbudget]
            simp).trans ?_)
    exact_mod_cast add_le_add (le_refl (δ_s + δ_pk + δ_u + δ_e0 + δ_e1)) (le_add_self :
      δ_ks ≤ δ_bk + (∑ r : Fin w, (ℓ_ak : ℝ≥0) * δ_ak r) + (ℓ_ak : ℝ≥0) * δ_neg + δ_ks)
  refine (toOuterMeasure_pkPrefix_bind_le B_s B_pk B_u B_e' sInLaw sLaw ePkLaw uLaw e0Law
    e1Law δ_s δ_pk δ_u δ_e0 δ_e1
    (δ_bk + ((∑ r : Fin w, (ℓ_ak : ℝ≥0) * δ_ak r) + ((ℓ_ak : ℝ≥0) * δ_neg + δ_ks))) {true} _
    (hs hp1) (hpk hp1) (hu hp1) (he0 hp1) (he1 hp1)
    fun s_in hs_in S e_pk u e₀ e₁ a hS he_pk hu' he₀ he₁ => by
      simp only [windowedAutBootKeyLaw, pmf_norm, ENNReal.coe_add]
      refine (toOuterMeasure_rgswVec_bind_le b_g B_rgsw (castPoly S)
        (fun i => negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val)
        bkErrLaw δ_bk ((∑ r : Fin w, (ℓ_ak : ℝ≥0) * δ_ak r) + ((ℓ_ak : ℝ≥0) * δ_neg + δ_ks))
        {true} _ (hbk hp1) fun bk ⟨e_bk₀, e_bk₁, hbk_eq, hb₀, hb₁⟩ =>
        RLWE.toOuterMeasure_pi_kskLaw_bind_le (ι := Fin w) (q := fun _ => q)
          (ℓ := fun _ => ℓ_ak) b_ak B_ak akErrLaw (fun _ => castPoly S)
          (fun r => galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow (castPoly S)) _ (hak hp1 hn0)
          {true} _ (errRest := (ℓ_ak : ℝ≥0) * δ_neg + δ_ks) fun ak hak_eq =>
        RLWE.toOuterMeasure_kskLaw_bind_le (b := b_ak) (B := B_ak) akNegErrLaw (castPoly S)
          (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) (castPoly S))
          (hneg hp1 hn0) {true} _ (errRest := δ_ks) fun akNeg ⟨e_neg, hakNeg_eq, he_neg⟩ =>
        toOuterMeasure_lweKskLaw_bind_le b_ks B_ks (fun i => (s_in i : ZMod q)) (castPoly S).coeffs
          kskErrLaw δ_ks {true} _ (hks hp1) fun ksk ⟨e_ksk, hksk_eq, he_ksk⟩ => by
          choose e_ak he_ak_eq he_ak_bd using hak_eq
          rw [tfhePK_windowedAutPBS_decode_correct hm hw b_g b_ak b_ks B_s B_pk B_u B_e'
            B_rgsw B_ak B_ks hq_g hq_ak hq_ks S e_pk u e₀ e₁ a s_in ⟨bk, ak, akNeg⟩
            e_bk₀ e_bk₁ e_ak e_neg (fun _ _ => ⟨hbk_eq, he_ak_eq, hakNeg_eq⟩)
            (fun _ => hb₀) (fun _ => hb₁) (fun _ _ => he_ak_bd) (fun _ _ => he_neg) ksk e_ksk
            (fun _ => hksk_eq) (fun _ => hS) (fun _ => he_pk) (fun _ => hu') (fun _ => he₀)
            (fun _ => he₁) (fun _ => he_ksk) f hf mSlot outMsg hfm
            (fun h => hflat h s_in hs_in) hbudget]
          simp).trans_eq (by simp [ENNReal.coe_add])).trans_eq ?_
  ring

/-- Sub-Gaussian specialization of `succProbability_windowedAutomorphicTFHEPKPBSGame_le` (no
positivity guard on variance proxies). -/
theorem succProbability_windowedAutomorphicTFHEPKPBSGame_le_of_subgaussian
    {w m n q ℓ_g ℓ_ak ℓ_ks p : ℕ} [NeZero q] [NeZero p]
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (hm : p ≠ 1 → n ≠ 0 → 1 ≤ m) (hw : p ≠ 1 → n ≠ 0 → 1 ≤ w)
    (b_g b_ak b_ks B_s B_pk B_u B_e' B_rgsw B_ak B_ks : ℕ)
    (hq_g : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g))
    (hq_ak : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ_ak * b_ak)) (hq_ks : p ≠ 1 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (sInLaw : PMF (Fin n → ℤ)) (val : Ω → ℤ)
    (μS μPk μU μE0 μE1 : Fin (2 ^ m) → PMF Ω)
    (μBk : Fin n → RGSWCoeffIdx (2 ^ m) ℓ_g → PMF Ω)
    (μAk : Fin w → Fin (2 ^ m) → PMF Ω) (μNeg : Fin (2 ^ m) → PMF Ω)
    (μKs : Fin (2 ^ m) × Fin ℓ_ks → PMF Ω)
    (σS σPk σU σE0 σE1 σBk σAk σNeg σKs : ℝ≥0)
    (hsubS : p ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σS ^ 2) (μS i).toMeasure)
    (hsubPk : p ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σPk ^ 2) (μPk i).toMeasure)
    (hsubU : p ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σU ^ 2) (μU i).toMeasure)
    (hsubE0 : p ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σE0 ^ 2) (μE0 i).toMeasure)
    (hsubE1 : p ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (val x : ℝ)) (σE1 ^ 2) (μE1 i).toMeasure)
    (hsubBk : p ≠ 1 → ∀ k idx,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σBk ^ 2) (μBk k idx).toMeasure)
    (hsubAk : p ≠ 1 → n ≠ 0 → ∀ r i,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σAk ^ 2) (μAk r i).toMeasure)
    (hsubNeg : p ≠ 1 → n ≠ 0 → ∀ i,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σNeg ^ 2) (μNeg i).toMeasure)
    (hsubKs : p ≠ 1 → ∀ jr, HasSubgaussianMGF (fun x => (val x : ℝ)) (σKs ^ 2) (μKs jr).toMeasure)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : p ≠ 1 → IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p)
    (hfm : p ≠ 1 → f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hflat : p ≠ 1 → ∀ s_in ∈ sInLaw.support, ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * (2 ^ m : ℚ) / q * (tfhePKNoiseBound (2 ^ m) B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℚ) +
          (mSlot.val : ℚ) * ((q % (2 * 2 ^ m) : ℕ) : ℚ) / q) +
        (1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)|) → f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot)
    (hbudget : p ≠ 1 →
      2 * p * windowedAutPBSNoiseBound w m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks B_ks +
        2 * (p - 1) * (q % p) < q) :
    (windowedAutomorphicTFHEPKPBSGame ℓ_ak b_g b_ak b_ks sInLaw
      ((Probability.PMF.pi μS).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μPk).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μU).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μE0).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μE1).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      (bkErrLawOfCoeff val μBk)
      (fun r => (Probability.PMF.pi (μAk r)).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μNeg).map fun ω => Negacyclic.ofCoeffs fun i => val (ω i))
      ((Probability.PMF.pi μKs).map fun ω j r => val (ω (j, r)))
      f mSlot outMsg).succProbability ≤
      Real.toNNReal ((2 ^ m : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σS : ℝ) ^ 2)))) +
      Real.toNNReal ((2 ^ m : ℝ) * (2 * Real.exp (-((B_pk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σPk : ℝ) ^ 2))))
        +
      Real.toNNReal ((2 ^ m : ℝ) * (2 * Real.exp (-((B_u + 1 : ℕ) : ℝ) ^ 2 / (2 * (σU : ℝ) ^ 2)))) +
      Real.toNNReal ((2 ^ m : ℝ) * (2 * Real.exp (-((B_e' + 1 : ℕ) : ℝ) ^ 2 / (2 * (σE0 : ℝ) ^ 2))))
        +
      Real.toNNReal ((2 ^ m : ℝ) * (2 * Real.exp (-((B_e' + 1 : ℕ) : ℝ) ^ 2 / (2 * (σE1 : ℝ) ^ 2))))
        +
      (Real.toNNReal ((2 * n * ℓ_g * 2 ^ m : ℝ) *
          (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σBk : ℝ) ^ 2)))) +
        (w : ℝ≥0) * (ℓ_ak : ℝ≥0) * Real.toNNReal ((2 ^ m : ℝ) *
          (2 * Real.exp (-((B_ak + 1 : ℕ) : ℝ) ^ 2 / (2 * (σAk : ℝ) ^ 2)))) +
        (ℓ_ak : ℝ≥0) * Real.toNNReal ((2 ^ m : ℝ) *
          (2 * Real.exp (-((B_ak + 1 : ℕ) : ℝ) ^ 2 / (2 * (σNeg : ℝ) ^ 2)))) +
        Real.toNNReal ((2 ^ m * ℓ_ks : ℝ) *
          (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σKs : ℝ) ^ 2))))) := by
  have hsum_ak : (∑ _r : Fin w, (ℓ_ak : ℝ≥0) * Real.toNNReal (((2 ^ m : ℕ) : ℝ) *
        (2 * Real.exp (-((B_ak + 1 : ℕ) : ℝ) ^ 2 / (2 * (σAk : ℝ) ^ 2))))) =
      (w : ℝ≥0) * (ℓ_ak : ℝ≥0) * Real.toNNReal ((2 ^ m : ℝ) *
        (2 * Real.exp (-((B_ak + 1 : ℕ) : ℝ) ^ 2 / (2 * (σAk : ℝ) ^ 2)))) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_assoc]
  rw [← hsum_ak]
  exact succProbability_windowedAutomorphicTFHEPKPBSGame_le hm hw b_g b_ak b_ks B_s B_pk B_u B_e'
    B_rgsw B_ak B_ks hq_g hq_ak hq_ks sInLaw _ _ _ _ _ _ _ _ _ f hf mSlot outMsg hfm hflat hbudget
    _ _ _ _ _ _ _ _ _
    (fun h => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μS val σS B_s (hsubS h))
    (fun h => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μPk val σPk B_pk (hsubPk h))
    (fun h => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μU val σU B_u (hsubU h))
    (fun h => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μE0 val σE0 B_e' (hsubE0 h))
    (fun h => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μE1 val σE1 B_e' (hsubE1 h))
    (fun h => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      bkErrLawOfCoeff_tail_subgaussian_le val μBk σBk B_rgsw (hsubBk h))
    (fun h hn r => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le (μAk r) val σAk B_ak (hsubAk h hn r))
    (fun h hn => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      RLWE.toOuterMeasure_polyOfCoeffLaw_le μNeg val σNeg B_ak (hsubNeg h hn))
    (fun h => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      kskErrLaw_tail_subgaussian_le val μKs σKs B_ks (hsubKs h))

/-- Exact `= 1` half-modulus failure witness for `windowedAutomorphicTFHEPKPBSGame` when public-key
noise equals `q / 2`, `kskErrLaw` is supported on `0`, `2 * 2 ^ m ∣ q`, and `outMsg ≠ -outMsg`. -/
theorem succProbability_windowedAutomorphicTFHEPKPBSGame_eq_one
    {w m n q ℓ_g ℓ_ak ℓ_ks p : ℕ} [NeZero q] [NeZero p]
    (hm : n ≠ 0 → 1 ≤ m) (hw : n ≠ 0 → 1 ≤ w) (b_g b_ak b_ks B_rgsw B_ak : ℕ) (hdq : 2 * 2 ^ m ∣ q)
    (hq_g : n ≠ 0 → q ≤ 2 ^ (ℓ_g * b_g)) (hq_ak : n ≠ 0 → q ≤ 2 ^ (ℓ_ak * b_ak))
    (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (sInLaw : PMF (Fin n → ℤ))
    (sLaw ePkLaw uLaw e0Law e1Law : PMF (Negacyclic ℤ (2 ^ m)))
    (bkErrLaw : PMF ((Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m)) ×
      (Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))))
    (akErrLaw : Fin w → PMF (Negacyclic ℤ (2 ^ m)))
    (akNegErrLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (kskErrLaw : PMF (Fin (2 ^ m) → Fin ℓ_ks → ℤ))
    (hnoise : ∀ S ∈ sLaw.support, ∀ e_pk ∈ ePkLaw.support, ∀ u ∈ uLaw.support,
      ∀ e₀ ∈ e0Law.support, ∀ e₁ ∈ e1Law.support,
      (e_pk * u + e₁ - e₀ * S).coeffs 0 = ((q / 2 : ℕ) : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ k j i, |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw)
    (hak_supp : n ≠ 0 → ∀ r, ∀ e ∈ (akErrLaw r).support, ∀ i, |e.coeffs i| ≤ (B_ak : ℤ))
    (hneg_supp : n ≠ 0 → ∀ e ∈ akNegErrLaw.support, ∀ i, |e.coeffs i| ≤ (B_ak : ℤ))
    (hksk0 : ∀ err ∈ kskErrLaw.support, ∀ j r, err j r = 0)
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : ZMod (2 * 2 ^ m)) (outMsg : ZMod p)
    (hfm : f mSlot = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q)) (hne : outMsg ≠ -outMsg)
    (hbudget :
      2 * p * windowedAutPBSNoiseBound w m n b_g ℓ_g B_rgsw b_ak ℓ_ak B_ak b_ks ℓ_ks 0 +
        2 * (p - 1) * (q % p) < q)
    (htol : ∀ s_in ∈ sInLaw.support, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 1 / 2 + ∑ i : Fin n, |(s_in i : ℚ)| →
      f (mSlot + (δ : ZMod (2 * 2 ^ m))) = f mSlot) :
    (windowedAutomorphicTFHEPKPBSGame ℓ_ak b_g b_ak b_ks sInLaw sLaw ePkLaw uLaw e0Law e1Law
      bkErrLaw akErrLaw akNegErrLaw kskErrLaw f mSlot outMsg).succProbability = 1 := by
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  have hgame : windowedAutomorphicTFHEPKPBSGame ℓ_ak b_g b_ak b_ks sInLaw sLaw ePkLaw uLaw e0Law
      e1Law bkErrLaw akErrLaw akNegErrLaw kskErrLaw f mSlot outMsg = PMF.pure true := by
    unfold windowedAutomorphicTFHEPKPBSGame windowedAutBootKeyLaw rgswVecLaw lweKskLaw
    simp only [pmf_norm]
    refine PMF.bind_eq_pure_of_forall_mem_support fun s_in hs_in =>
      PMF.bind_eq_pure_of_forall_mem_support fun S hS =>
      PMF.bind_eq_pure_of_forall_mem_support fun e_pk he_pk =>
      PMF.bind_eq_pure_of_forall_mem_support fun u hu =>
      PMF.bind_eq_pure_of_forall_mem_support fun e₀ he₀ =>
      PMF.bind_eq_pure_of_forall_mem_support fun e₁ he₁ =>
      PMF.bind_eq_pure_of_forall_mem_support fun a _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun a₀ _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun a₁ _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun bkErr hbkErr =>
      PMF.bind_eq_pure_of_forall_mem_support fun ak hak =>
      PMF.bind_eq_pure_of_forall_mem_support fun akNeg hakNeg =>
      PMF.bind_eq_pure_of_forall_mem_support fun a_ks _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun err herr => ?_
    let ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks := ⟨fun j r =>
      lweEncrypt (fun i => (s_in i : ZMod q)) (a_ks j r)
        (2 ^ (r.val * b_ks) * (castPoly S).coeffs j + (err j r : ZMod q))⟩
    have hksk : IsLWEKeySwitchKey b_ks (fun i => (s_in i : ZMod q))
        (castPoly S).coeffs ksk err := fun _ _ => phase_lweEncrypt _ _ _
    obtain ⟨hscaled, hflat_h⟩ := halfModulus_scaled_and_tol hdq s_in f mSlot hf (htol s_in hs_in)
    have hph_in := pkEncrypt_halfModulus_phase b_ks hq_ks S e_pk u e₀ e₁ a s_in ksk err hksk
      (hnoise S hS e_pk he_pk u hu e₀ he₀ e₁ he₁) (hksk0 err herr) mSlot
    let bk := fun i => rgswEncrypt b_g (castPoly S)
      (negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val) (a₀ i) (a₁ i) (bkErr.1 i) (bkErr.2 i)
    obtain ⟨e_out, hph_out, hbd_out⟩ := windowedAutPBS_correct_nGuard hm hw b_g b_ak b_ks B_rgsw
      B_ak 0 hq_g hq_ak hq_ks (castPoly S) s_in ⟨bk, ak, akNeg⟩ (fun hn0 => by
        choose e_ak he_ak_eq he_ak_bd using fun r : Fin w =>
          exists_isKSK_of_mem_support (akErrLaw r) _ _ (hak_supp hn0 r)
            ((Probability.PMF.mem_support_pi_iff _ _).mp hak r)
        obtain ⟨e_neg, he_neg_eq, he_neg_bd⟩ := exists_isKSK_of_mem_support akNegErrLaw _ _
          (hneg_supp hn0) hakNeg
        exact ⟨bkErr.1, bkErr.2, e_ak, e_neg,
          ⟨fun _ => isRGSW_rgswEncrypt _ _ _ _ _ _ _, he_ak_eq, he_neg_eq⟩,
          fun k j i => (hbk_supp bkErr hbkErr k j i).1,
          fun k j i => (hbk_supp bkErr hbkErr k j i).2, he_ak_bd, he_neg_bd⟩)
      ksk err hksk (fun j r => by simp [hksk0 err herr]) f hf _ (mSlot + (2 ^ m : ℕ)) _ 0
      hph_in hscaled hflat_h
    exact congrArg (PMF.pure : Bool → PMF Bool)
      (decide_halfModulus_failure s_in f mSlot outMsg _ e_out _ hph_out hbd_out hf hfm hbudget hne)
  simp [hgame, Game.succProbability]

end Cslib.Crypto.RLWE.PublicKey
