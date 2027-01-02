/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.BFV.CompareNoise
import CslibFrontier.Crypto.Computational.RLWE.BFV.Concrete
import CslibFrontier.Crypto.Computational.RLWE.BFV.LeveledNative
import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Noise
import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic
import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BootstrapIndCPAD
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.SlotBatching
import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.BitonicSort
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.RLWEZeroSecret
meta import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic

/-!
# Concrete Witnesses and Non-Vacuity Tests for BFV Scale-Invariant RLWE FHE

External-module witnesses for `CslibFrontier.Crypto.Computational.RLWE.BFV`:

1. **Direct computable evaluations** (`decide` without theorem rewriting): symmetric BFV
   encryption, `ZMod.modulusSwitch`-based decryption, homomorphic addition, and rounded tensor
   multiplication + relinearization at `d = 2, t = 2, q = 32`.
2. **Primary multi-premise witness at `d = 4, t = 2, q = 2048`** (`Δ = 1024, r_t = 0`,
   `2 ∣ 2048`, `2048 ≤ 2^(6 * 2)`): verifies `decrypt_encrypt`, `decrypt_add` (`‖v_add‖_∞ ≤ 2`),
   and `decrypt_mul` with the sharper `6 * 4 * 3 * 1 = 72` KSK bound (`‖v_mul‖_∞ < 139`).
3. **Nonzero-remainder multi-premise witness at `d = 4, t = 3, q = 2048`** (`Δ = 682, r_t = 2 ≠ 0`):
   reuses the exact same unscaled relinearization key `witnessRlk`, verifying `decrypt_encrypt`,
   `decrypt_add` wrap-around noise (`≤ 4`), and `decrypt_mul` (`‖v_mul‖_∞ < 299`,
   `2 * (3 * 299 + 2 * 2) = 1802 < 2048`).
4. **Failing-instance nonvacuity for `RLWE.BFV.CircularSecure`** (`not_circularSecure_zeroNoise`):
   refutes `CircularSecure` at `d = 1, q = 2, b = 1, ℓ = 1` with zero secret and zero noise via an
   explicit strict-PPT distinguisher achieving constant advantage `1 / 2`.
5. **Packed SIMD BFV bitonic sorting** (`section SlotBatchingBitonicSortWitnesses`): closed
   `m = 2, t = 17, ζ = 9, q = 2 ^ 249, b = 1, ℓ = 249` witness (`q % 17 = 2 ≠ 0`) sorting reversed
   pairs `![5, 2]` and `![7, 1]` simultaneously in one ciphertext.
6. **BFV comparison decoding-error games** (`section BFVCompareNoiseWitnesses`): closed positive
   scalar witnesses over unsplit prime `t = 3, d = 2` (and composite `t = 9` affine `bfvSelect`),
   plus fail-closed (`succProbability = 1`) zero-noise boundary witnesses at odd composite `t = 9`
   (`bfvEq`, `bfvSign`, `bfvLt`) and out-of-half-range prime `t = 5` (`bfvLt`).
7. **Canonical public-key word decryption** (`section PublicKeyCanonicalDecryptTests`): positive
   and fail-closed negative witnesses for `phaseWordResidues`, `bfvDecryptWord`, `bgvDecryptWord`,
   `bfvSlotDecryptWord`, and `bgvSlotDecryptWord`.
8. **Native leveled BFV DAG circuit evaluation** (`section BFVLeveledNativeTests`): active
   multi-output shared-DAG witness exercising all four gate types (`add`, `mul`, `const`,
   `automorph`) with fan-out at least 2, boundary cases (`d = 0`, `q = 0`, `q = 1`, `t = 0`,
   `t = 1`, `m = 0`, `g = 0`, `o = 0`, `n = 0`), and closed `≠` guard-separation witnesses.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Crypto.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.BFV Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Direct Computable Evaluation -/

/-- Direct computable check (proved by `decide` without theorem rewriting) at `d = 2, t = 2, q = 32`
(`b = 2, ℓ = 3`): fresh decryption, homomorphic addition, and multiplication + relinearization
compute the exact plaintext results. -/
example :
    let s : Negacyclic (ZMod 32) 2 := Negacyclic.ofCoeffs ![1, -1]
    let m₁ : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![0, 1]
    let ct₁ := encrypt 2 s (Negacyclic.ofCoeffs ![5, 11]) (Negacyclic.ofCoeffs ![1, 0]) m₁
    let ct₂ := encrypt 2 s (Negacyclic.ofCoeffs ![13, 7]) (Negacyclic.ofCoeffs ![0, -1]) m₂
    let rlkA : Fin 3 → Negacyclic (ZMod 32) 2 :=
      ![Negacyclic.ofCoeffs ![3, 9], Negacyclic.ofCoeffs ![17, 5], Negacyclic.ofCoeffs ![21, 13]]
    let rlk : KeySwitchKey 2 32 3 :=
      ⟨fun j => ⟨rlkA j, rlkA j * s + (2 ^ (j.val * 2) : ZMod 32) • (s ^ 2) +
        castPoly (Negacyclic.ofCoeffs ![1, 0])⟩⟩
    decrypt 2 s ct₁ = m₁ ∧
      decrypt 2 s (ct₁ + ct₂) = m₁ + m₂ ∧
      decrypt 2 s (mul 2 2 3 rlk ct₁ ct₂) = m₁ * m₂ := by
  intro s m₁ m₂ ct₁ ct₂ rlkA rlk
  simp only [decrypt, ZMod.modulusSwitch, mul, BFV.tensorMul, tensorMulInt, roundScalePoly,
    ZMod.round_scale_eq_div (by decide : 0 < 32)]
  decide

/-! ### Multi-Premise Non-Vacuity Witnesses (`r_t = 0` and `r_t ≠ 0`) -/

private def witnessS : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
private def witnessM₁ : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 1, 0, 1]
private def witnessM₂ : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 0, 1, 1]
private def witnessM₁Mod3 : Negacyclic (ZMod 3) 4 := Negacyclic.ofCoeffs ![2, 1, 2, 0]
private def witnessM₂Mod3 : Negacyclic (ZMod 3) 4 := Negacyclic.ofCoeffs ![2, 2, 1, 2]
private def witnessA₁ : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![31, 145, 509, 887]
private def witnessA₂ : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![73, 412, 19, 603]
private def witnessV₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
private def witnessV₂ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, -1, 1, 0]

private def witnessRlkA : Fin 6 → Negacyclic (ZMod 2048) 4 :=
  ![Negacyclic.ofCoeffs ![11, 23, 37, 53], Negacyclic.ofCoeffs ![71, 89, 101, 131],
    Negacyclic.ofCoeffs ![157, 193, 211, 241], Negacyclic.ofCoeffs ![277, 307, 331, 359],
    Negacyclic.ofCoeffs ![401, 439, 463, 503], Negacyclic.ofCoeffs ![547, 577, 607, 641]]

private def witnessERlk : Fin 6 → Negacyclic ℤ 4 :=
  ![Negacyclic.ofCoeffs ![1, 0, -1, 0], Negacyclic.ofCoeffs ![0, 1, 0, -1],
    Negacyclic.ofCoeffs ![-1, 0, 1, 0], Negacyclic.ofCoeffs ![0, -1, 1, 0],
    Negacyclic.ofCoeffs ![1, -1, 0, 1], Negacyclic.ofCoeffs ![-1, 1, 0, -1]]

private def witnessRlk : KeySwitchKey 4 2048 6 :=
  ⟨fun j =>
    let s_q : Negacyclic (ZMod 2048) 4 := castPoly witnessS
    ⟨witnessRlkA j, witnessRlkA j * s_q + (2 ^ (j.val * 2) : ZMod 2048) • (s_q ^ 2) +
      castPoly (witnessERlk j)⟩⟩

private theorem witness_eval_ok {t B_add : ℕ} [NeZero t] {B_mul : ℚ}
    (m₁ m₂ : Negacyclic (ZMod t) 4)
    (hf1 : 2 * (t * 1 + (2048 % t) * (t - 1)) < 2048)
    (hadd_b : 1 + 1 + 2048 % t ≤ B_add)
    (hadd_dec : 2 * (t * (1 + 1 + 2048 % t) + (2048 % t) * (t - 1)) < 2048)
    (hmul_lt : tensorNoiseBound 4 t 2048 1 1 1 + ((6 * 4 * (2 ^ 2 - 1) * 1 : ℕ) : ℚ) < B_mul)
    (hmul_dec : 2 * ((t : ℚ) * (tensorNoiseBound 4 t 2048 1 1 1 +
      ((6 * 4 * (2 ^ 2 - 1) * 1 : ℕ) : ℚ)) + ((2048 % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) <
      (2048 : ℚ)) :
    let s_q : Negacyclic (ZMod 2048) 4 := castPoly witnessS
    let ct₁ := encrypt t s_q witnessA₁ witnessV₁ m₁
    let ct₂ := encrypt t s_q witnessA₂ witnessV₂ m₂
    let ct_mul := mul t 2 6 witnessRlk ct₁ ct₂
    (decrypt t s_q ct₁ = m₁ ∧ decrypt t s_q ct₂ = m₂) ∧
    (decrypt t s_q (ct₁ + ct₂) = m₁ + m₂ ∧
      ∃ v_add : Negacyclic ℤ 4,
        (ct₁ + ct₂).phase s_q =
          castPoly ((delta 2048 t : ℤ) • plainLift (m₁ + m₂) + v_add) ∧
        ∀ i : Fin 4, |v_add.coeffs i| ≤ B_add) ∧
    (decrypt t s_q ct_mul = m₁ * m₂ ∧
      ∃ v_mul : Negacyclic ℤ 4,
        ct_mul.phase s_q =
          castPoly ((delta 2048 t : ℤ) • plainLift (m₁ * m₂) + v_mul) ∧
        ∀ i : Fin 4, |(v_mul.coeffs i : ℚ)| < B_mul) := by
  dsimp only
  set s_q : Negacyclic (ZMod 2048) 4 := castPoly witnessS
  set ct₁ := encrypt t s_q witnessA₁ witnessV₁ m₁
  set ct₂ := encrypt t s_q witnessA₂ witnessV₂ m₂
  have hs : ∀ i : Fin 4, |witnessS.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hv₁ : ∀ i : Fin 4, |witnessV₁.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hv₂ : ∀ i : Fin 4, |witnessV₂.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he : ∀ (j : Fin 6) (i : Fin 4), |(witnessERlk j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have hrlk : IsKSK 2 s_q (s_q ^ 2) witnessRlk witnessERlk := fun j => by
    simp only [Ciphertext.phase, witnessRlk, s_q]
    abel
  have hph₁ := phase_encrypt t s_q witnessA₁ witnessV₁ m₁
  have hph₂ := phase_encrypt t s_q witnessA₂ witnessV₂ m₂
  obtain ⟨hadd_ph, hadd_bd⟩ := phase_add_noise_le s_q ct₁ ct₂ m₁ m₂ _ _ hph₁ hph₂ hv₁ hv₂
  obtain ⟨_, _, v_mul, _, hmul_ph, hmul_bd⟩ := mul_phase_and_noise_le (t := t) 2 6 1 1 1 1
    (by decide) witnessS hs witnessRlk witnessERlk hrlk he ct₁ ct₂ m₁ m₂
    witnessV₁ witnessV₂ hph₁ hph₂ hv₁ hv₂ (by decide) (by decide)
  refine ⟨⟨decrypt_encrypt s_q _ _ _ hv₁ hf1, decrypt_encrypt s_q _ _ _ hv₂ hf1⟩,
    ⟨decrypt_add s_q ct₁ ct₂ _ _ _ _ hph₁ hph₂ hv₁ hv₂ hadd_dec,
      ⟨_, hadd_ph, fun i => (hadd_bd i).trans (Int.ofNat_le.mpr hadd_b)⟩⟩,
    ⟨decrypt_mul (t := t) 2 6 1 1 1 1 (by decide) witnessS hs witnessRlk
        witnessERlk hrlk he ct₁ ct₂ _ _ _ _ hph₁ hph₂ hv₁ hv₂ hmul_dec,
      ⟨v_mul, hmul_ph, fun i => lt_of_le_of_lt (hmul_bd i) hmul_lt⟩⟩⟩

/-- Primary non-vacuity witness at `d = 4, t = 2, q = 2048` (`Δ = 1024, r_t = 0`), exercising
fresh decryption, addition (`‖v_add‖_∞ ≤ 2`), and multiplication + relinearization
(`‖v_mul‖_∞ < 139`). -/
example :
    let s_q : Negacyclic (ZMod 2048) 4 := castPoly witnessS
    let ct₁ := encrypt 2 s_q witnessA₁ witnessV₁ witnessM₁
    let ct₂ := encrypt 2 s_q witnessA₂ witnessV₂ witnessM₂
    let ct_mul := mul 2 2 6 witnessRlk ct₁ ct₂
    (decrypt 2 s_q ct₁ = witnessM₁ ∧ decrypt 2 s_q ct₂ = witnessM₂) ∧
    (decrypt 2 s_q (ct₁ + ct₂) = witnessM₁ + witnessM₂ ∧
      ∃ v_add : Negacyclic ℤ 4,
        (ct₁ + ct₂).phase s_q =
          castPoly ((delta 2048 2 : ℤ) • plainLift (witnessM₁ + witnessM₂) + v_add) ∧
        ∀ i : Fin 4, |v_add.coeffs i| ≤ 2) ∧
    (decrypt 2 s_q ct_mul = witnessM₁ * witnessM₂ ∧
      ∃ v_mul : Negacyclic ℤ 4,
        ct_mul.phase s_q =
          castPoly ((delta 2048 2 : ℤ) • plainLift (witnessM₁ * witnessM₂) + v_mul) ∧
        ∀ i : Fin 4, |(v_mul.coeffs i : ℚ)| < 139) :=
  witness_eval_ok witnessM₁ witnessM₂ (by decide) (by decide) (by decide)
    (by norm_num [tensorNoiseBound, scaledProdNoiseBound])
    (by norm_num [tensorNoiseBound, scaledProdNoiseBound])

/-- Nonzero-remainder non-vacuity witness at `d = 4, t = 3, q = 2048` (`Δ = 682, r_t = 2 ≠ 0`),
reusing the exact same unscaled relinearization key `witnessRlk`, with `‖v_add‖_∞ ≤ 4` and
`‖v_mul‖_∞ < 299` (`2 * (3 * 299 + 2 * 2) = 1802 < 2048`). -/
example :
    let s_q : Negacyclic (ZMod 2048) 4 := castPoly witnessS
    let ct₁ := encrypt 3 s_q witnessA₁ witnessV₁ witnessM₁Mod3
    let ct₂ := encrypt 3 s_q witnessA₂ witnessV₂ witnessM₂Mod3
    let ct_mul := mul 3 2 6 witnessRlk ct₁ ct₂
    (decrypt 3 s_q ct₁ = witnessM₁Mod3 ∧ decrypt 3 s_q ct₂ = witnessM₂Mod3) ∧
    (decrypt 3 s_q (ct₁ + ct₂) = witnessM₁Mod3 + witnessM₂Mod3 ∧
      ∃ v_add : Negacyclic ℤ 4,
        (ct₁ + ct₂).phase s_q =
          castPoly ((delta 2048 3 : ℤ) • plainLift (witnessM₁Mod3 + witnessM₂Mod3) + v_add) ∧
        ∀ i : Fin 4, |v_add.coeffs i| ≤ 4) ∧
    (decrypt 3 s_q ct_mul = witnessM₁Mod3 * witnessM₂Mod3 ∧
      ∃ v_mul : Negacyclic ℤ 4,
        ct_mul.phase s_q =
          castPoly ((delta 2048 3 : ℤ) • plainLift (witnessM₁Mod3 * witnessM₂Mod3) + v_mul) ∧
        ∀ i : Fin 4, |(v_mul.coeffs i : ℚ)| < 299) :=
  witness_eval_ok witnessM₁Mod3 witnessM₂Mod3 (by decide) (by decide) (by decide)
    (by norm_num [tensorNoiseBound, scaledProdNoiseBound])
    (by norm_num [tensorNoiseBound, scaledProdNoiseBound])

/-! ### Failing-Instance Nonvacuity for `RLWE.BFV.CircularSecure` -/

/-- Poly-time distinguisher checking whether the encoded sample's `b` vector equals `[0]`. -/
private def sampleBIsZero : Distinguisher :=
  fun _ word =>
    let sampleWord := ((Decoder.pair Decoder.bits Decoder.bits).decode word).2
    let bList := ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode sampleWord).2
    pure (bList == [0])

private theorem sampleBIsZero_ppt : IsPPT encBool sampleBIsZero := by
  unfold sampleBIsZero
  ppt

private theorem sampleBIsZero_encode (κ : ℕ) {rlk : KeySwitchKey 1 2 1}
    {p : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2)} :
    sampleBIsZero κ (encodeRelinAndSample rlk (ModuleLWE.encodeSample p)) =
      pure ([(p.2 0 0).val] == [0]) := by
  simp only [sampleBIsZero, encodeRelinAndSample, ModuleLWE.encodeSample, Decoder.decode_enc]
  rfl

/-- Failing-instance nonvacuity for `RLWE.BFV.CircularSecure`: at `d = 1, q = 2, b = 1, ℓ = 1`
with zero secret and zero noise, `sampleBIsZero` distinguishes `circularRealEnsemble` from
`circularIdealEnsemble` with constant advantage `1 / 2`. -/
theorem not_circularSecure_zeroNoise :
    ¬ CircularSecure (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
        zeroRank1Law zeroRank1Law := by
  intro h
  have hneg := h sampleBIsZero sampleBIsZero_ppt
  have hreal (κ : ℕ) :
      distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
        zeroRank1Law zeroRank1Law κ) (sampleBIsZero κ) true = 1 := by
    have hpmf : distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1)
        (fun _ => 1) zeroRank1Law zeroRank1Law κ) (sampleBIsZero κ) =
        PMF.pure true := by
      simp only [distinguishingGame_eq_bind, circularRealEnsemble, zeroRank1Law, pmf_norm,
        zeroSecret_sample_eq_zero, sampleBIsZero_encode, ProbComp.eval_pure, PMF.bind_const,
        Pi.zero_apply, ZMod.val_zero]
      rfl
    rw [hpmf, PMF.pure_apply_self]
  have hideal (κ : ℕ) :
      distinguishingGame (circularIdealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) κ)
        (sampleBIsZero κ) true = 2⁻¹ := by
    simp only [distinguishingGame_eq_bind, circularIdealEnsemble, uniformKSK, pmf_norm]
    have hprob := uniform_rank1_mod2_prob_half (fun p => [(p.2 0 0).val] == [0]) (by decide)
    have hinner (rlk : KeySwitchKey 1 2 1) :
        ((PMF.uniformOfFintype
            (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2))).bind fun p =>
          ProbComp.eval (sampleBIsZero κ (encodeRelinAndSample rlk (ModuleLWE.encodeSample p))))
          true = 2⁻¹ := by
      simpa only [sampleBIsZero_encode, ProbComp.eval_pure] using hprob
    simp only [PMF.bind_apply, hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hadv (κ : ℕ) : Game.advantage
      (distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1)
        zeroRank1Law zeroRank1Law κ) (sampleBIsZero κ))
      (distinguishingGame (circularIdealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) κ)
        (sampleBIsZero κ)) = 2⁻¹ := by
    have hs1 : Game.succProbability
        (distinguishingGame (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1)
          (fun _ => 1) zeroRank1Law zeroRank1Law κ) (sampleBIsZero κ)) = 1 := by
      ennreal_to_nnreal [Game.succProbability] using hreal κ
    have hs2 : Game.succProbability
        (distinguishingGame (circularIdealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) κ)
          (sampleBIsZero κ)) = 2⁻¹ := by
      ennreal_to_nnreal [Game.succProbability] using hideal κ
    rw [Game.advantage, hs1, hs2]
    apply NNReal.eq
    rw [coe_nnDist, NNReal.dist_eq]
    norm_num
  exact not_negligible_const (by norm_num) (hneg.congr hadv)

/-! ### Concrete Noise-Margin, Sharpness, and Concrete-Break Checks -/

section Concrete

open Probability.ControlTime

/-- Concrete `bfvDecryptRatio < 1` checks: divisible `t = 2` (`bfvDecryptRatio_dvd`), non-divisible
`t = 3` at `q = 2048` (`bfvDecryptRatio_lt_one_of_delta_lt`), multiplication (`tensorNoiseBound`),
and Galois automorphism noise ratios. -/
example :
    bfvDecryptRatio 2048 2 1 < 1 ∧
      bfvDecryptRatio 2048 3 1 < 1 ∧
      bfvDecryptRatio 2048 2 (tensorNoiseBound 4 2 2048 1 1 1 + (6 * 4 * (2 ^ 2 - 1) * 1 : ℕ)) < 1 ∧
      bfvDecryptRatio 2048 3 (1 + 6 * 4 * (2 ^ 2 - 1) * 1 + 2048 % 3 : ℕ) < 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bfvDecryptRatio_dvd (by decide : 2 ∣ 2048)]
    norm_num
  · exact bfvDecryptRatio_lt_one_of_delta_lt (by norm_num) (by decide) (by norm_num [delta])
  · norm_num [bfvDecryptRatio, tensorNoiseBound, scaledProdNoiseBound, delta]
  · norm_num [bfvDecryptRatio]

/-- Fresh decryption guard strictness at `(d, t, q, B_v) = (1, 2, 4, 1)`: `bfvDecryptRatio = 1`
breaks decryption even for `m = 0`. -/
example :
    bfvDecryptRatio 4 2 1 = 1 ∧
      decrypt 2 (0 : Negacyclic (ZMod 4) 1)
        (encrypt 2 (0 : Negacyclic (ZMod 4) 1) 0 (Negacyclic.ofCoeffs ![1]) 0) ≠ 0 := by
  refine ⟨by norm_num [bfvDecryptRatio], ?_⟩
  simp only [decrypt, ZMod.modulusSwitch, ZMod.round_scale_eq_div (by decide : 0 < 4)]
  decide

/-- Homomorphic addition wrap-around sharpness at `(d, t, q) = (1, 3, 7)`: zero-noise fresh
encryptions of `2` decrypt (`bfvDecryptRatio 7 3 0 = 4 / 7 < 1`), while adding them incurs
`q % t = 1` wrap noise (`bfvDecryptRatio 7 3 1 = 10 / 7 ≥ 1`) and fails decryption. -/
example :
    bfvDecryptRatio 7 3 0 < 1 ∧ 1 ≤ bfvDecryptRatio 7 3 (0 + 0 + 7 % 3 : ℕ) ∧
      let s : Negacyclic (ZMod 7) 1 := 0
      let m : Negacyclic (ZMod 3) 1 := Negacyclic.ofCoeffs ![2]
      let ct := encrypt 3 s 0 0 m
      decrypt 3 s ct = m ∧ decrypt 3 s (ct + ct) ≠ m + m := by
  refine ⟨by norm_num [bfvDecryptRatio], by norm_num [bfvDecryptRatio], ?_⟩
  simp only [decrypt, ZMod.modulusSwitch, ZMod.round_scale_eq_div (by decide : 0 < 7)]
  decide

/-- Sharpness and `q < t` scaling-collapse checks. -/
example :
    (0 : Negacyclic (ZMod 5) 1) ≠ 1 ∧
      decrypt 5 (0 : Negacyclic (ZMod 3) 1) (encrypt 5 (0 : Negacyclic (ZMod 3) 1) 0 0 0) =
        decrypt 5 (0 : Negacyclic (ZMod 3) 1) (encrypt 5 (0 : Negacyclic (ZMod 3) 1) 0 0 1) ∧
      ciphertextLaw (d := 1) (q := 3) (t := 5) (PMF.pure 0) (PMF.pure 0) 0 =
        ciphertextLaw (d := 1) (q := 3) (t := 5) (PMF.pure 0) (PMF.pure 0) 1 :=
  ⟨(decrypt_encrypt_collides_of_lt (d := 1) (q := 3) (t := 5)
      (by decide) (by decide) (by decide) 0 0).1,
   (decrypt_encrypt_collides_of_lt (d := 1) (q := 3) (t := 5)
      (by decide) (by decide) (by decide) 0 0).2,
   ciphertextLaw_eq_of_lt (d := 1) (q := 3) (t := 5) (by decide) _ _ 0 1⟩

/-- Concrete break non-vacuity checks: asymptotic and finite-control refutations without
parameter-computability assumptions on `d, q, t`. -/
example :
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0))
      (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1)) ∧
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (2⁻¹ : ℝ≥0)) ∧
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => 2) (fun _ => 8) (fun _ => 2)
        (fun _ => PMF.uniformOfFintype (Negacyclic (ZMod 8) 2)) (fun _ => PMF.pure 0)
        (fun _ => 0))
      (encodedEnsemble (fun _ => 2) (fun _ => 8) (fun _ => 2)
        (fun _ => PMF.uniformOfFintype (Negacyclic (ZMod 8) 2)) (fun _ => PMF.pure 0)
        (fun _ => 1)) ∧
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (encodedEnsemble (fun _ => 2) (fun _ => 8) (fun _ => 2)
        (fun _ => PMF.uniformOfFintype (Negacyclic (ZMod 8) 2)) (fun _ => PMF.pure 0)
        (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame (encodedEnsemble (fun _ => 2) (fun _ => 8) (fun _ => 2)
        (fun _ => PMF.uniformOfFintype (Negacyclic (ZMod 8) 2)) (fun _ => PMF.pure 0)
        (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (65⁻¹ : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble (fun _ => 2) (fun _ => 4) (fun _ => 1)
        (fun _ => 2) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble (fun _ => 2) (fun _ => 4)
        (fun _ => 2) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (2⁻¹ : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (relinEncodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) κ)
        (W κ))
      (fun W κ => distinguishingGame (relinEncodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) κ)
        (W κ))
      WithinDistinguisherControl (fun _ _ => (2⁻¹ : ℝ≥0)) ∧
    ¬ ComputationallyIndistinguishable
      (relinEncodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2) (fun _ => 1) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0))
      (relinEncodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2) (fun _ => 1) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_oneTime_indistinguishable_zeroSecretZeroNoise (fun _ => 1) (fun _ => 4) (fun _ => 2)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by decide)
  · exact not_oneTimeControlWithin_zeroSecretZeroNoise_of_lt_one (fun _ => 1) (fun _ => 4)
      (fun _ => 2) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by decide)
      fun _ _ => ⟨0, by norm_num⟩
  · exact not_oneTime_indistinguishable_zeroNoise_fixedParams (d := 2) (q := 8) (t := 2)
      (by decide) (by decide) (by decide) _
  · exact not_oneTimeControlWithin_zeroNoise_of_lt_inv (d := 2) (q := 8) (t := 2)
      (by decide) (by decide) (by decide) _ fun _ _ => ⟨0, by norm_num⟩
  · exact not_circularControlWithin_zeroSecretZeroNoise_of_lt (fun _ => 2) (fun _ => 4)
      (fun _ => 1) (fun _ => 2) fun _ _ =>
        ⟨0, by
          have hle : ((4 ^ 2 : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by norm_num
          rw [← NNReal.coe_lt_coe, NNReal.coe_sub hle]
          norm_num⟩
  · exact not_relinOneTimeControlWithin_zeroSecretZeroNoise_of_lt_one (fun _ => 1) (fun _ => 4)
      (fun _ => 2) (fun _ => 1) (fun _ => 2)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by decide)
      fun _ _ => ⟨0, by norm_num⟩
  · exact not_relinOneTime_indistinguishable_zeroSecretZeroNoise (fun _ => 1) (fun _ => 4)
      (fun _ => 2) (fun _ => 1) (fun _ => 2)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by decide)

/-- Exact values of `bfvZeroBodyDistinguisher`, `bfvZeroMaskPlainDistinguisher`, and
`bfvRelinZeroBodyDistinguisher` on concrete instantiations. -/
example :
    Game.advantage
      (distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) 0)
        (bfvZeroBodyDistinguisher 0))
      (distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) 0)
        (bfvZeroBodyDistinguisher 0)) = 1 ∧
    (let zeroMat : List Bool := ModuleSIS.encodeMatrix (0 : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 4))
     let target : List ℕ := coeffResidues (scalePlain (q := 4) (1 : Negacyclic (ZMod 2) 1))
     let W := bfvZeroMaskPlainDistinguisher (fun _ => zeroMat) (fun _ => target)
     Game.advantage
       (distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
         (fun _ => PMF.uniformOfFintype (Negacyclic (ZMod 4) 1)) (fun _ => PMF.pure 0)
         (fun _ => 0) 0) (W 0))
       (distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
         (fun _ => PMF.uniformOfFintype (Negacyclic (ZMod 4) 1)) (fun _ => PMF.pure 0)
         (fun _ => 1) 0) (W 0)) = (4⁻¹ : ℝ≥0)) ∧
    Game.advantage
      (distinguishingGame (circularRealEnsemble (fun _ => 2) (fun _ => 4) (fun _ => 1)
        (fun _ => 2) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) 0)
        (bfvRelinZeroBodyDistinguisher 0))
      (distinguishingGame (circularIdealEnsemble (fun _ => 2) (fun _ => 4) (fun _ => 2) 0)
        (bfvRelinZeroBodyDistinguisher 0)) =
      (1 - 16⁻¹ : ℝ≥0) ∧
    Game.advantage
      (distinguishingGame (relinEncodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 0) 0)
        (bfvRelinZeroBodyDistinguisher 0))
      (distinguishingGame (relinEncodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) (fun _ => 1) 0)
        (bfvRelinZeroBodyDistinguisher 0)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact advantage_bfvZeroBody_zeroSecretZeroNoise_eq_one (fun _ => 1) (fun _ => 4) (fun _ => 2)
      0 le_rfl le_rfl (by decide)
  · simpa using advantage_bfvZeroMaskPlain_zeroNoise_eq_inv (d := 1) (q := 4) (t := 2)
      (by decide) (by decide) (by decide)
      (fun _ => PMF.uniformOfFintype (Negacyclic (ZMod 4) 1)) 0
  · rw [advantage_bfvRelinZeroBody_circular_eq_one_sub_inv]
    norm_num
  · exact advantage_bfvRelinZeroBody_zeroSecretZeroNoise_eq_one (fun _ => 1) (fun _ => 4)
      (fun _ => 2) (fun _ => 1) (fun _ => 2) 0 le_rfl le_rfl (by decide)

end Concrete

/-! ### Concrete Threshold RLWE FHE Smudging, Margin, Transfer, and Break Checks -/

section ThresholdFHEConcrete

open Cslib.Crypto.RLWE.ThresholdFHE Probability.ControlTime

/-- Concrete multi-ciphertext (`Q = 2`) zero-smudging break with non-zero mask (`mask = 1`) at
`n = 2, q = 4, d = 1`. -/
example :
    let C : Finset (Fin 2) := {0}
    let hC : C ≠ Finset.univ := by decide
    let cts : Fin 2 → Ciphertext 1 4 := ![⟨1, 0⟩, ⟨1, 1⟩]
    let test : MultiAdditiveView 1 4 2 C → Bool := fun v =>
      decide ((cts 1).body - (∑ i : C, (cts 1).mask * v.1 i) -
        (∑ i : ↥(Finset.univ \ C), v.2 1 i) ≠ 0)
    Game.advantage ((multiAdditiveReal 1 0 (0 : Negacyclic (ZMod 4) 1) cts C).map test)
      ((multiAdditiveSim 1 0 cts (fun _ => 0) C hC).map test) = 1 := by
  let C : Finset (Fin 2) := {0}
  let hC : C ≠ Finset.univ := by decide
  let cts : Fin 2 → Ciphertext 1 4 := ![⟨1, 0⟩, ⟨1, 1⟩]
  exact multiAdditive_zeroSmudging_advantage_eq_one 1 (0 : Negacyclic (ZMod 4) 1)
    cts (fun _ => 0) 1
    (fun h => by
      have h0 := congrArg (fun p : Negacyclic (ZMod 4) 1 => p.coeffs 0) h
      simp only [cts, Ciphertext.phase, mul_zero, sub_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero, Negacyclic.coeffs_one, Negacyclic.coeffs_zero] at h0
      exact absurd h0 (by decide))
    C hC

/-- Concrete `< 1` threshold BFV and BGV decryption-error games (`e = 1`, `B_e = 1`, `B_sm = 64`)
for instantiated keys `(s, s_share, a, m)` and exact `= 1` full-step overflow failure under
`e = Δ • 1` at `d = 1, t = 2, q = 2048`. -/
example :
    let s : Negacyclic (ZMod 2048) 1 := Negacyclic.ofCoeffs fun _ => 3
    let s_share : Fin 2 → Negacyclic (ZMod 2048) 1 :=
      ![Negacyclic.ofCoeffs fun _ => 1, Negacyclic.ofCoeffs fun _ => 2]
    let a : Negacyclic (ZMod 2048) 1 := Negacyclic.ofCoeffs fun _ => 5
    let m : Negacyclic (ZMod 2) 1 := 1
    let errLaw : PMF (Negacyclic ℤ 1) := PMF.pure (Negacyclic.ofCoeffs fun _ => (1 : ℤ))
    Game.succProbability (bfvThresholdDecodeErrorGame (Finset.univ : Finset (Fin 2)) 64
        s s_share a errLaw m) < 1 ∧
      Game.succProbability (bgvThresholdDecodeErrorGame (Finset.univ : Finset (Fin 2)) 64
        s s_share a errLaw m) < 1 ∧
      Game.succProbability (bfvThresholdDecodeErrorGame (Finset.univ : Finset (Fin 2)) 64
        s s_share a (PMF.pure ((BFV.delta 2048 2 : ℤ) • Negacyclic.ofCoeffs fun _ => (1 : ℤ)))
        m) = 1 := by
  let s : Negacyclic (ZMod 2048) 1 := Negacyclic.ofCoeffs fun _ => 3
  let s_share : Fin 2 → Negacyclic (ZMod 2048) 1 :=
    ![Negacyclic.ofCoeffs fun _ => 1, Negacyclic.ofCoeffs fun _ => 2]
  have hs : ∑ i ∈ (Finset.univ : Finset (Fin 2)), s_share i = s := by
    ext i
    rw [Fin.eq_zero i]
    decide
  let a : Negacyclic (ZMod 2048) 1 := Negacyclic.ofCoeffs fun _ => 5
  let m : Negacyclic (ZMod 2) 1 := 1
  let errLaw : PMF (Negacyclic ℤ 1) := PMF.pure (Negacyclic.ofCoeffs fun _ => (1 : ℤ))
  have htail : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin 1, |e.coeffs k| ≤ (1 : ℤ)} ≤
      ((0 : ℝ≥0) : ENNReal) := by
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  refine ⟨?_, ?_, ?_⟩
  · exact (succProbability_bfvThresholdDecodeErrorGame_le Finset.univ s s_share hs a
      errLaw m (B_e := 1) (by decide) htail).trans_lt (by norm_num)
  · exact (succProbability_bgvThresholdDecodeErrorGame_le Finset.univ s s_share hs a
      errLaw m (B_e := 1) (by decide) htail).trans_lt (by norm_num)
  · exact succProbability_bfvThresholdDecodeErrorGame_shift_eq_one Finset.univ (by decide)
      (by decide) s s_share hs a m (by decide)

/-- Concrete non-vacuous finite-control transfer from uniform-noise rank-1 `ModuleLWE` (checking
the resulting bound `< 1` at `κ = 0`). -/
example :
    let secret : (κ : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (2 ^ (κ + 4))) :=
      fun _ => PMF.uniformOfFintype _
    let error : (κ : ℕ) → PMF (Fin 1 → Fin 1 → ZMod (2 ^ (κ + 4))) :=
      fun _ => PMF.uniformOfFintype _
    ∃ bound : ℕ → ControlProfile → ℝ≥0,
      (∀ B, bound 0 B < 1) ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (corruptShareCtEnsemble (fun _ => 1) (fun κ => 2 ^ (κ + 4)) (fun _ => 2)
            secret error (fun _ => 0) (fun _ => {0}) κ) (W κ))
        (fun W κ => distinguishingGame
          (corruptShareCtEnsemble (fun _ => 1) (fun κ => 2 ^ (κ + 4)) (fun _ => 2)
            secret error (fun _ => 1) (fun _ => {0}) κ) (W κ))
        WithinDistinguisherControl bound := by
  intro secret error
  have hpow : ComputableInPolyTime (fun κ => (2 : ℕ) ^ (κ + 4)) encUnary encNat := by polytime
  have hm0 : ComputableInPolyTime (fun κ => coeffResidues (0 : Negacyclic (ZMod (2 ^ (κ + 4))) 1))
      encUnary (encList encNat) := by
    have heq : (fun κ => coeffResidues (0 : Negacyclic (ZMod (2 ^ (κ + 4))) 1)) =
        fun _ => [0] := funext fun κ => by
      simp [coeffResidues, flattenPolyVec, Function.uncurry]
    rw [heq]
    polytime
  have hm1 : ComputableInPolyTime (fun κ => coeffResidues (1 : Negacyclic (ZMod (2 ^ (κ + 4))) 1))
      encUnary (encList encNat) := by
    have heq : (fun κ => coeffResidues (1 : Negacyclic (ZMod (2 ^ (κ + 4))) 1)) =
        fun _ => [1] := funext fun κ => by
      have : Fact (1 < 2 ^ (κ + 4)) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
      simp only [coeffResidues, flattenPolyVec, Function.comp_apply, Function.uncurry, mul_one,
        List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true]
      have h1 : ∀ i : Fin 1,
          ((1 : Negacyclic (ZMod (2 ^ (κ + 4))) 1).coeffs i).val = 1 := fun i => by
        rw [Fin.eq_zero i]
        simpa using ZMod.val_one (2 ^ (κ + 4))
      exact h1 _
    rw [heq]
    polytime
  obtain ⟨kGlue, sGlue, c, dGlue, _, _, htrans⟩ :=
    corruptShareCt_controlWithin_of_moduleLWE (fun _ => 1) (fun κ => 2 ^ (κ + 4))
      (fun _ => 2) (fun κ => κ + 2) (fun _ => 0) (fun _ => 1) (fun _ => {0})
      (fun _ => by decide) (by polytime) hpow (by polytime) hm0 hm1
  have hLWE : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun κ => 2 ^ (κ + 4)) secret error κ) (W κ))
      (fun W κ => distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun κ => 2 ^ (κ + 4)) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => 0) := by
    intro κ _ W _
    have heq : ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun κ => 2 ^ (κ + 4)) secret error κ =
        ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun κ => 2 ^ (κ + 4)) κ := by
      have hsample : ModuleLWE.sampleLaw (secret κ) (error κ) =
          PMF.uniformOfFintype _ := by
        have hinner (s : Fin 1 → Fin 1 → ZMod (2 ^ (κ + 4)))
            (A : _root_.Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod (2 ^ (κ + 4)))) :
            ((error κ).bind fun e => PMF.pure (A, ModuleLWE.sample A s e)) =
            (PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod (2 ^ (κ + 4)))).map (A, ·) := by
          dsimp only [error, ModuleLWE.sample]
          exact PMF.uniformOfFintype_bind_add_left (moduleSISMap A s)
            (fun b => PMF.pure (A, b))
        unfold ModuleLWE.sampleLaw
        simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
        simp_rw [hinner]
        rw [PMF.bind_const, ← PMF.uniformOfFintype_prod]
      rw [ModuleLWE.realEnsemble, hsample]
      rfl
    dsimp only
    rw [heq, Game.advantage_self]
  exact ⟨fun κ _ => 2 * (0 : ℝ≥0) + 2 * (1 / 2 : ℝ≥0) ^ (κ + 2),
    fun _ => by norm_num, htrans secret error (fun _ _ => 0) hLWE⟩

/-- Concrete positive witness: statistical and computational indistinguishability on full-transcript
ensembles (including public `(q κ, cts κ, targets κ)`) with nonzero mask `ct.mask = 1` and
super-polynomial smudging `B_sm κ = 2 ^ κ`. -/
example :
    let q : ℕ → ℕ := fun κ => 2 ^ (κ + 4)
    let s : (κ : ℕ) → Negacyclic (ZMod (q κ)) 1 := fun _ => Negacyclic.ofCoeffs ![3]
    let cts : (κ : ℕ) → Fin 1 → Ciphertext 1 (q κ) := fun κ _ =>
      ⟨Negacyclic.ofCoeffs ![1],
        Negacyclic.ofCoeffs ![1] * s κ + castPoly ((1 : ℤ) • Negacyclic.ofCoeffs ![1])⟩
    let targets : (κ : ℕ) → Fin 1 → Negacyclic (ZMod (q κ)) 1 := fun _ _ => 0
    StatisticallyIndistinguishable
        (multiAdditiveRealEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
          (fun κ => 2 ^ κ) (fun _ => 1) s cts targets (fun _ => {0}))
        (multiAdditiveSimEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
          (fun κ => 2 ^ κ) (fun _ => 1) cts targets (fun _ => {0}) (fun _ => by decide)) ∧
      ComputationallyIndistinguishable
        (multiAdditiveRealEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
          (fun κ => 2 ^ κ) (fun _ => 1) s cts targets (fun _ => {0}))
        (multiAdditiveSimEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
          (fun κ => 2 ^ κ) (fun _ => 1) cts targets (fun _ => {0}) (fun _ => by decide)) := by
  intro q s cts targets
  have hneg : Negligible fun κ => smudgingError 1 1 (2 ^ κ) := by
    refine negligible_of_le
      (negligible_geometric (ratio := (1 / 2 : ℝ≥0)) (by norm_num)) fun κ => ?_
    have hpow : (2 : ℝ≥0) ^ κ ≤ (2 * 2 ^ κ + 1 : ℕ) := by
      exact_mod_cast (show 2 ^ κ ≤ 2 * 2 ^ κ + 1 by omega)
    rw [smudgingError, one_div, inv_pow, one_mul, Nat.cast_one, one_div]
    exact inv_anti₀ (by positivity) hpow
  have hphase : ∀ κ (k : Fin 1),
      (cts κ k).phase (s κ) = targets κ k + castPoly ((1 : ℤ) • Negacyclic.ofCoeffs ![1]) :=
    fun κ _ => by dsimp only [cts, targets, Ciphertext.phase]; rw [add_sub_cancel_left, zero_add]
  have he : ∀ (_ : ℕ) (_ : Fin 1) (r : Fin 1),
      |(Negacyclic.ofCoeffs ![(1 : ℤ)]).coeffs r| ≤ (1 : ℤ) :=
    fun _ _ r => by rw [Fin.eq_zero r]; simp
  exact ⟨multiAdditive_statisticallyIndistinguishable (fun _ => 1) q (fun _ => 2)
      (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ κ) (fun _ => 1) s cts targets
      (fun _ _ => Negacyclic.ofCoeffs ![1]) hphase he
      (fun _ => {0}) (fun _ => by decide) (PolynomiallyBounded.const 1) hneg,
    multiAdditive_indistinguishable_of_negligible_smudging (fun _ => 1) q (fun _ => 2)
      (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ κ) (fun _ => 1) s cts targets
      (fun _ _ => Negacyclic.ofCoeffs ![1]) hphase he
      (fun _ => {0}) (fun _ => by decide) (PolynomiallyBounded.const 1) hneg⟩

/-- Concrete PPT word-level zero-smudging break refuting `WithinDistinguisherControl` bounds
at `ct.mask = 0`. -/
example :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (multiAdditiveRealEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2) (fun _ => 1)
          (fun _ => 0) (fun _ => 1) (fun _ => 0)
          (fun _ _ => ⟨0, 0 + castPoly ((1 : ℤ) • Negacyclic.ofCoeffs fun _ => 1)⟩)
          (fun _ _ => 0) (fun _ => {0}) κ) (W κ))
      (fun W κ => distinguishingGame
        (multiAdditiveSimEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2) (fun _ => 1)
          (fun _ => 0) (fun _ => 1)
          (fun _ _ => ⟨0, 0 + castPoly ((1 : ℤ) • Negacyclic.ofCoeffs fun _ => 1)⟩)
          (fun _ _ => 0) (fun _ => {0}) (fun _ => by decide) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (2⁻¹ : ℝ≥0)) :=
  not_multiAdditive_controlWithin_zeroSmudging (fun _ => 1) (fun _ => 4) (fun _ => 2)
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => Negacyclic.ofCoeffs fun _ => 1)
    (fun _ h => by
      have h0 := congrArg (fun p : Negacyclic (ZMod 4) 1 => p.coeffs 0) h
      simp only [Negacyclic.coeffs_zero, Pi.zero_apply, castPoly] at h0
      exact absurd h0 (by decide))
    (fun _ => {0}) (fun _ => by decide) (fun _ _ => ⟨0, by norm_num⟩)

/-- Concrete PPT word-level zero-smudging break with nonzero mask (`ct.mask = 1`, `q κ = 2^(κ+1)`,
`e = 2^κ`, `n = 2`, `C = {0}`) refuting both `ComputationallyIndistinguishable` and
`WithinDistinguisherControl` bounds on the full-transcript ensembles. -/
example :
    let q : ℕ → ℕ := fun κ => 2 ^ (κ + 1)
    let s : (κ : ℕ) → Negacyclic (ZMod (q κ)) 1 := fun _ => Negacyclic.ofCoeffs ![1]
    let cts : (κ : ℕ) → Fin 1 → Ciphertext 1 (q κ) := fun κ _ =>
      ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![1 + (2 ^ κ : ZMod (q κ))]⟩
    let targets : (κ : ℕ) → Fin 1 → Negacyclic (ZMod (q κ)) 1 := fun _ _ => 0
    ¬ ComputationallyIndistinguishable
        (multiAdditiveRealEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
          (fun _ => 0) (fun _ => 1) s cts targets (fun _ => {0}))
        (multiAdditiveSimEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
          (fun _ => 0) (fun _ => 1) cts targets (fun _ => {0}) (fun _ => by decide)) ∧
      ¬ Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (multiAdditiveRealEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
            (fun _ => 0) (fun _ => 1) s cts targets (fun _ => {0}) κ) (W κ))
        (fun W κ => distinguishingGame
          (multiAdditiveSimEnsemble (fun _ => 1) q (fun _ => 2) (fun _ => 1)
            (fun _ => 0) (fun _ => 1) cts targets (fun _ => {0}) (fun _ => by decide) κ) (W κ))
        WithinDistinguisherControl (fun _ _ => (2⁻¹ : ℝ≥0)) := by
  intro q s cts targets
  have hne : ∀ κ, (cts κ ⟨0, Nat.zero_lt_one⟩).phase (s κ) ≠ targets κ ⟨0, Nat.zero_lt_one⟩ := by
    intro κ h
    have h0 := congrArg (fun p : Negacyclic (ZMod (q κ)) 1 => p.coeffs 0) h
    have hmul : (Negacyclic.ofCoeffs ![1] * s κ).coeffs 0 = (1 : ZMod (q κ)) := by
      rw [Negacyclic.coeffs_mul, negacyclicMul]
      simp [s, rotMatrix, Matrix.mulVec, dotProduct]
    simp only [cts, targets, Ciphertext.phase, Negacyclic.coeffs_sub, Pi.sub_apply, hmul,
      Matrix.cons_val_zero, add_sub_cancel_left, Negacyclic.coeffs_zero, Pi.zero_apply] at h0
    have hval : ((2 ^ κ : ℕ) : ZMod (q κ)).val = 2 ^ κ :=
      ZMod.val_natCast_of_lt (by
        dsimp only [q]
        rw [pow_succ]
        have := Nat.two_pow_pos κ
        omega)
    have hpow0 : (2 : ℕ) ^ κ = 0 := by
      rw [← hval, Nat.cast_pow, Nat.cast_ofNat, h0, ZMod.val_zero]
    exact pow_ne_zero κ two_ne_zero hpow0
  exact ⟨not_multiAdditive_indistinguishable_zeroSmudging_of_phase_ne q (fun _ => 2) (fun _ => 1)
      (fun _ => 1) s cts targets (fun _ => {0}) (fun _ => by decide) (fun _ => Nat.zero_lt_one)
      (Filter.Frequently.of_forall hne),
    not_multiAdditive_controlWithin_zeroSmudging_of_phase_ne q (fun _ => 2) (fun _ => 1)
      (fun _ => 1) s cts targets (fun _ => {0}) (fun _ => by decide) (fun _ => Nat.zero_lt_one)
      hne (fun _ _ => ⟨0, by norm_num⟩)⟩

/-- Concrete PPT word-level non-degenerate uniform-secret full-corruption break. -/
example :
    ¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (corruptShareCtEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 1)
          (fun _ => PMF.uniformOfFintype _) (fun _ => PMF.pure 0) (fun _ => 0)
          (fun _ => Finset.univ) κ) (W κ))
      (fun W κ => distinguishingGame
        (corruptShareCtEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 1)
          (fun _ => PMF.uniformOfFintype _) (fun _ => PMF.pure 0) (fun _ => 1)
          (fun _ => Finset.univ) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (2⁻¹ : ℝ≥0)) :=
  not_corruptShareCt_controlWithin_fullCorrupt (fun _ => 4) (by polytime)
    (fun _ => PMF.uniformOfFintype _) (fun _ => 1)
    (fun _ h => by
      have h0 := congrArg (fun p : Negacyclic (ZMod 4) 1 => p.coeffs 0) h
      simp only [Negacyclic.coeffs_one, Negacyclic.coeffs_zero] at h0
      exact absurd h0 (by decide))
    (fun _ _ => ⟨0, by norm_num⟩)

end ThresholdFHEConcrete

/-! ### Multi-Key RLWE Relinearization Compiled `@[csimp]` Scaling and Boundary Checks -/

section MultiKeyRelinScaling

open Cslib.Crypto.RLWE.MultiKey

-- Compiled `@[csimp]` evaluation of `MultiKey.bgvMul` at `n = 3, d = 16, q = 67108859, t = 3,
-- b = 9`, multiplying `m₁ = 1 + X^9` (party `0`) by `m₂ = 2 + X^8` (party `2`) across degree-16
-- negacyclic wrap-around `(1 + X^9) * (2 + X^8) = 2 + 2 X + X^8 + 2 X^9` in
-- `(ZMod 3)[X]/(X^16 + 1)`. Succeeds at `ℓ = 3` (`q ≤ 2 ^ 27`, within the worst-case
-- `mkRelinNoiseBound` decryption margin) and fails when under-decomposed at `ℓ = 1` (`q > 2 ^ 9`).
private def checkScaledMultiKeyBGVMul (ℓ : ℕ) : Bool :=
  let q := 67108859
  let t : ℕ := 3
  let b := 9
  let s : Fin 3 → Negacyclic (ZMod q) 16 := fun i =>
    Negacyclic.ofCoeffs fun p => if p.val = i.val then 1 else if p.val = i.val + 1 then -1 else 0
  let r : Fin 3 → Negacyclic (ZMod q) 16 := fun i =>
    Negacyclic.ofCoeffs fun p => if p.val = i.val + 2 then 1 else 0
  let a : Fin ℓ → Negacyclic (ZMod q) 16 := fun k =>
    Negacyclic.ofCoeffs fun p => ((1024 * (k.val + 1) + 17 * p.val + 3 : ℕ) : ZMod q)
  let a' : Fin ℓ → Negacyclic (ZMod q) 16 := fun k =>
    Negacyclic.ofCoeffs fun p => ((2048 * (k.val + 1) + 29 * p.val + 5 : ℕ) : ZMod q)
  let e : Negacyclic ℤ 16 := Negacyclic.ofCoeffs fun p => if p.val = 0 then 1 else 0
  let rks : Fin 3 → MKRelinKey 16 q ℓ := fun i =>
    { bVec := fun k => a k * s i + castPoly ((t : ℤ) • e)
      dVec := fun k => a k * r i + (2 ^ (k.val * b) : ZMod q) • s i + castPoly ((t : ℤ) • e)
      fVec := fun k => a' k * s i + (2 ^ (k.val * b) : ZMod q) • r i + castPoly ((t : ℤ) • e) }
  let m₁ : Negacyclic (ZMod t) 16 :=
    Negacyclic.ofCoeffs fun p => if p.val = 0 then 1 else if p.val = 9 then 1 else 0
  let m₂ : Negacyclic (ZMod t) 16 :=
    Negacyclic.ofCoeffs fun p => if p.val = 0 then 2 else if p.val = 8 then 1 else 0
  let ct₁ : MKCiphertext 3 16 q :=
    MKCiphertext.ofSingle 0 (BGV.encrypt t (s 0)
      (Negacyclic.ofCoeffs fun p => ((5000 * (p.val + 1) + 11 : ℕ) : ZMod q)) e m₁)
  let ct₂ : MKCiphertext 3 16 q :=
    MKCiphertext.ofSingle 2 (BGV.encrypt t (s 2)
      (Negacyclic.ofCoeffs fun p => ((7000 * (p.val + 1) + 13 : ℕ) : ZMod q)) e m₂)
  let v₁ : Negacyclic ℤ 16 := centerLiftPoly m₁ + (t : ℤ) • e
  let v₂ : Negacyclic ℤ 16 := centerLiftPoly m₂ + (t : ℤ) • e
  let prod := bgvMul b a' rks ct₁ ct₂
  decide (∀ p, |v₁.coeffs p| ≤ 4) &&
    decide (∀ p, |v₂.coeffs p| ≤ 2) &&
    (2 * (16 * 4 * 2 + t * mkRelinNoiseBound 3 16 b ℓ 1 1 1 1 1 + t * 3 * 1) < q) &&
    decide (bgvDecrypt t prod (fun i => mkPartial t prod i (s i) e) = m₁ * m₂)

#guard checkScaledMultiKeyBGVMul 3
#guard !checkScaledMultiKeyBGVMul 1

end MultiKeyRelinScaling

section SlotBatchingBitonicSortWitnesses

open Cslib.Crypto.RLWE.SlotBatching Cslib.BitonicSort ForMathlib.Polynomial.FiniteFieldCompare

private theorem bfvWit_mod : 2 ^ 249 % 17 = 2 := by
  rw [show (249 : ℕ) = 4 * 62 + 1 by norm_num, pow_add, pow_mul]
  norm_num [Nat.mul_mod, Nat.pow_mod]

private theorem bfvMulNoise17_le {B₁ B₂ C₁ C₂ : ℕ} (h1 : B₁ ≤ C₁) (h2 : B₂ ≤ C₂)
    (hC₁ : C₁ ≤ 2 ^ 120) (hC₂ : C₂ ≤ 2 ^ 120) :
    mulNoise (2 ^ 2) 17 (2 ^ 249) 1 249 1 1 B₁ B₂ ≤ 268 * (C₁ + C₂) + 2040 := by
  have hprod : ((17 : ℚ) / ((2 ^ 249 : ℕ) : ℚ)) * ((2 ^ 2 : ℚ) * B₁ * B₂) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    have h249 : (2 ^ 249 : ℕ) = 512 * (2 ^ 120 * 2 ^ 120) := by
      rw [show (512 : ℕ) = 2 ^ 9 by norm_num, ← Nat.pow_add, ← Nat.pow_add]
    exact_mod_cast (Nat.mul_le_mul_left 17 (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (h1.trans hC₁))
      (h2.trans hC₂))).trans (by nlinarith)
  have hq : tensorNoiseBound (2 ^ 2) 17 (2 ^ 249) 1 B₁ B₂ ≤
      ((268 * (C₁ + C₂) + 1040 : ℕ) : ℚ) := by
    dsimp only [tensorNoiseBound, scaledProdNoiseBound]
    rw [bfvWit_mod]
    push_cast
    nlinarith [show (B₁ : ℚ) + B₂ ≤ C₁ + C₂ by exact_mod_cast Nat.add_le_add h1 h2]
  exact (Nat.add_le_add (Nat.floor_le_of_le hq) le_rfl).trans (by norm_num)

private theorem bfvPowNoise17_le {Bd : ℕ} (hBd : Bd ≤ 2 ^ 16) :
    ∀ n : ℕ, n ≤ 16 → bfvPowNoise (2 ^ 2) 17 (2 ^ 249) 1 249 1 1 Bd n ≤
      2 ^ (16 + 20 * Nat.log2 n)
  | 0, _ => by
    conv_lhs => rw [bfvPowNoise.eq_1, WellFounded.Nat.fix_eq]
    norm_num
  | 1, _ => by
    conv_lhs => rw [bfvPowNoise.eq_1, WellFounded.Nat.fix_eq]
    exact hBd.trans (Nat.pow_le_pow_right two_pos (by omega))
  | n + 2, hn => by
    have hstep {a b : ℕ} (hab : b ≤ a) (ha : 11 ≤ a) :
        268 * (2 ^ a + 2 ^ b) + 2040 ≤ 2 ^ (a + 10) := by
      nlinarith [Nat.pow_le_pow_right two_pos hab,
        le_trans (by norm_num : 2040 ≤ 2 ^ 11) (Nat.pow_le_pow_right two_pos ha),
        show 2 ^ (a + 10) = 1024 * 2 ^ a by rw [Nat.pow_add, mul_comm]]
    have hlg : Nat.log2 (n + 2) = Nat.log2 ((n + 2) / 2) + 1 := by
      conv_lhs => rw [Nat.log2_def]
      simp
    have hlg_le := Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega : (n + 2) / 2 ≠ 0)).mpr
      (by omega : (n + 2) / 2 < 2 ^ 4))
    have hih := bfvPowNoise17_le hBd ((n + 2) / 2) (by omega)
    have hsq := (bfvMulNoise17_le hih hih (Nat.pow_le_pow_right two_pos (by omega))
      (Nat.pow_le_pow_right two_pos (by omega))).trans (hstep le_rfl (by omega))
    conv_lhs => rw [bfvPowNoise.eq_1, WellFounded.Nat.fix_eq]
    dsimp only
    simp only [← bfvPowNoise.eq_1]
    split_ifs
    · exact hsq.trans (Nat.pow_le_pow_right two_pos (by omega))
    · exact ((bfvMulNoise17_le hsq hBd (Nat.pow_le_pow_right two_pos (by omega))
        (by norm_num)).trans (hstep (by omega) (by omega))).trans_eq (congrArg (2 ^ ·) (by omega))

private theorem bfvOddSum17_le {Bd M : ℕ}
    (hpow : ∀ n, n ≤ 16 → bfvPowNoise (2 ^ 2) 17 (2 ^ 249) 1 249 1 1 Bd n ≤ M) :
    ∀ n, n ≤ 8 → bfvOddSumNoise (2 ^ 2) 17 (2 ^ 249) 1 249 1 1 Bd (signPolyCoeff 17) n ≤
      n * (16 * M + 34)
  | 0, _ => by simp [bfvOddSumNoise]
  | n + 1, hn => by
    rw [bfvOddSumNoise]
    split_ifs
    · exact (bfvOddSum17_le hpow n (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
    · dsimp only [bfvScalarMulNoise]
      rw [bfvWit_mod, add_assoc]
      have hcv := Nat.le_of_lt_succ (ZMod.val_lt (signPolyCoeff 17 n))
      have := Nat.mul_le_mul hcv (hpow (2 * n + 1) (by omega))
      exact (Nat.add_le_add (bfvOddSum17_le hpow n (by omega))
        (by omega : _ ≤ 16 * M + 34)).trans_eq (Nat.succ_mul n (16 * M + 34)).symm

private theorem bfvStage17_lt :
    2 * (17 * slotBitonicSortBFVNoise 2 17 (2 ^ 249) 1 249 1 1 1 + (2 ^ 249 % 17) * (17 - 1)) <
      2 ^ 249 := by
  set Bd := partnerCtBFVNoise 2 17 (2 ^ 249) 1 249 1 1 + 1 + 2
  have hBd : Bd ≤ 2 ^ 16 := by simp [Bd, partnerCtBFVNoise]
  have hpow (n : ℕ) (hn16 : n ≤ 16) : bfvPowNoise (2 ^ 2) 17 (2 ^ 249) 1 249 1 1 Bd n ≤ 2 ^ 96 :=
    (bfvPowNoise17_le hBd n hn16).trans (Nat.pow_le_pow_right two_pos (by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · linarith [Nat.lt_succ_iff.mp ((Nat.log2_lt hpos.ne').mpr (by omega : n < 2 ^ 5))]))
  have hlt : bfvLtNoise (2 ^ 2) 17 (2 ^ 249) 1 249 1 1 1
      (partnerCtBFVNoise 2 17 (2 ^ 249) 1 249 1 1) ≤ 2 ^ 109 := by
    dsimp only [bfvLtNoise, bfvSignNoise, bfvScalarMulNoise]
    rw [bfvWit_mod, show (17 - 1) / 2 = 8 from rfl, show 17 - 1 = 16 from rfl]
    have hv := Nat.le_of_lt_succ (ZMod.val_lt (2 : ZMod 17)⁻¹)
    nlinarith [show ((2 : ZMod 17)⁻¹.val - 1) * 2 ≤ 30 by omega, bfvOddSum17_le hpow 8 le_rfl,
      hpow 16 le_rfl, le_trans (by norm_num : 274 ≤ 2 ^ 9)
        (Nat.pow_le_pow_right two_pos (by omega : 9 ≤ 96)),
      show (2 ^ 109 : ℕ) = 2 ^ 13 * 2 ^ 96 by rw [← Nat.pow_add]]
  have hsel : 2 ^ 2 * (17 / 2) * (bfvLtNoise (2 ^ 2) 17 (2 ^ 249) 1 249 1 1 1
      (partnerCtBFVNoise 2 17 (2 ^ 249) 1 249 1 1) + 2) + 2 ≤ 2 ^ 115 := by
    nlinarith [show (2 ^ 115 : ℕ) = 64 * 2 ^ 109 by ring,
      Nat.pow_le_pow_right two_pos (by omega : 7 ≤ 109)]
  rw [slotBitonicSortBFVNoise, show numBitonicLayers (2 - 1) = 1 by decide]
  dsimp only [slotBitonicRunBFVNoise, slotBitonicStageBFVNoise, bfvSelectNoise]
  rw [bfvWit_mod]
  have hout := bfvMulNoise17_le hsel hBd (Nat.pow_le_pow_right two_pos (by omega))
    (Nat.pow_le_pow_right two_pos (by omega))
  exact lt_of_le_of_lt (by nlinarith [Nat.pow_le_pow_right two_pos (by omega : 16 ≤ 115),
    show (2 ^ 129 : ℕ) = 2 ^ 14 * 2 ^ 115 by rw [← Nat.pow_add]] : _ ≤ 2 ^ 129)
    (Nat.pow_lt_pow_right one_lt_two (by norm_num))

-- W1b: Closed packed BFV bitonic sort at `m = 2, t = 17, ζ = 9, q = 2 ^ 249, b = 1, ℓ = 249`
-- (`q % 17 = 2 ≠ 0`), sorting reversed pairs `![5, 2]` and `![7, 1]` simultaneously.
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let q := 2 ^ 249
    let hprim : IsPrimitiveRoot (9 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by decide)
    let s : Negacyclic ℤ (2 ^ 2) := Negacyclic.negacyclicX
    let a : Negacyclic (ZMod q) (2 ^ 2) := Negacyclic.ofCoeffs ![3, 5, 7, 11]
    let e : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let rlk : KeySwitchKey (2 ^ 2) q 249 := kskEncrypt 1 (castPoly s) (castPoly s ^ 2)
      (fun _ => a) (fun _ => e)
    let rotF (r : Fin (2 - 1)) : KeySwitchKey (2 ^ 2) q 249 :=
      kskEncrypt 1 (castPoly s)
        (galoisAutomorph (5 ^ (2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
        (fun _ => a) (fun _ => e)
    let rotB (r : Fin (2 - 1)) : KeySwitchKey (2 ^ 2) q 249 :=
      kskEncrypt 1 (castPoly s)
        (galoisAutomorph (5 ^ (2 ^ 1 - 2 ^ r.val)) (Odd.pow odd_five) (castPoly s))
        (fun _ => a) (fun _ => e)
    let u : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := fun row col =>
      if row.val = 0 then (![5, 2] : Fin 2 → ZMod 17) col
      else (![7, 1] : Fin 2 → ZMod 17) col
    let ct := BFV.encrypt 17 (castPoly s) a e ((batchEquiv (m := 2) (by decide) 9 hprim).symm u)
    let dec := batchEquiv (m := 2) (by decide) 9 hprim
      (BFV.decrypt 17 (castPoly s)
        (slotBitonicSortBFV (by decide) 9 hprim 1 249 rlk rotF rotB true ct))
    q % 17 ≠ 0 ∧ ∀ col : Fin 2, dec 0 col = (![2, 5] : Fin 2 → ZMod 17) col ∧
      dec 1 col = (![1, 7] : Fin 2 → ZMod 17) col := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro q hprim s a e rlk rotF rotB u ct dec
  have he : ∀ i : Fin (2 ^ 2), |e.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hs : ∀ i : Fin (2 ^ 2), |s.coeffs i| ≤ (1 : ℕ) := fun i => by
    fin_cases i <;> simp [s, Negacyclic.negacyclicX]
  have hsort (row : Fin 2) (col : Fin (2 ^ 2 / 2)) :=
    bfv_batchEquiv_decrypt_slotBitonicSort (m := 2) (t := 17) (q := q) (by decide) 9 hprim
      1 249 1 1 1 true s rlk (fun _ => e) rotF rotB (fun _ _ => e) (fun _ _ => e)
      (fun _ => le_rfl) (fun _ => hs) (fun _ => isKSK_kskEncrypt _ _ _ _ _) (fun _ _ => he)
      (fun _ _ => isKSK_kskEncrypt _ _ _ _ _) (fun _ _ => isKSK_kskEncrypt _ _ _ _ _)
      (fun _ _ _ => he) (fun _ _ _ => he) ct u e (phase_encrypt 17 _ a e _) he
      bfvStage17_lt row (fun _ c => by fin_cases row <;> fin_cases c <;> decide) col
  exact ⟨(bfvWit_mod : q % 17 = 2).symm ▸ (by decide : 2 ≠ 0), fun col =>
    ⟨(hsort 0 col).trans (by fin_cases col <;> decide),
     (hsort 1 col).trans (by fin_cases col <;> decide)⟩⟩

end SlotBatchingBitonicSortWitnesses

section BFVCompareNoiseWitnesses

open Cslib.ForMathlib.Polynomial.FiniteFieldCompare

private theorem bfvPowNoise_one_eq (d t q b ℓ B_ksk B_s B : ℕ) :
    bfvPowNoise d t q b ℓ B_ksk B_s B 1 = B := by
  rw [bfvPowNoise.eq_1, WellFounded.Nat.fix_eq]

private theorem bfvPowNoise_step_eq (d t q b ℓ B_ksk B_s B n : ℕ) :
    bfvPowNoise d t q b ℓ B_ksk B_s B (n + 2) =
      let hB := bfvPowNoise d t q b ℓ B_ksk B_s B ((n + 2) / 2)
      let sB := mulNoise d t q b ℓ B_ksk B_s hB hB
      if (n + 2) % 2 = 0 then sB else mulNoise d t q b ℓ B_ksk B_s sB B := by
  conv_lhs => rw [bfvPowNoise.eq_1, WellFounded.Nat.fix_eq]
  dsimp only
  simp only [← bfvPowNoise.eq_1]
  split_ifs <;> rfl

private theorem pureZero_ksk_bind_false_zero {d q b ℓ : ℕ} [NeZero q]
    (cont : KeySwitchKey d q ℓ → PMF Bool)
    (hcont : ∀ rlk, (∃ e_rlk : Fin ℓ → Negacyclic ℤ d,
      IsKSK b (0 : Negacyclic (ZMod q) d) 0 rlk e_rlk ∧ ∀ j i, |(e_rlk j).coeffs i| ≤ (0 : ℤ)) →
      (cont rlk).toOuterMeasure {false} ≤ 0) :
    ((kskLaw ℓ b ((PMF.pure (0 : Negacyclic ℤ d)).map (castPoly (q := q)))
      (0 : Negacyclic (ZMod q) d) 0).bind cont).toOuterMeasure {false} ≤ 0 := by
  have htail : (PMF.pure (0 : Negacyclic ℤ d)).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (0 : ℤ)} ≤ ((0 : ℝ≥0) : ENNReal) := by
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  simpa only [mul_zero, add_zero, ENNReal.coe_zero] using
    toOuterMeasure_kskLaw_bind_le (q := q) (ℓ := ℓ) (b := b) (B := 0) (PMF.pure 0)
      (0 : Negacyclic (ZMod q) d) 0 htail {false} cont (errRest := 0) hcont

private theorem bfvCmp_mulNoise9_le {B₁ B₂ C₁ C₂ : ℕ} (h1 : B₁ ≤ C₁) (h2 : B₂ ≤ C₂)
    (hC₁ : C₁ ≤ 1000) (hC₂ : C₂ ≤ 1000) :
    mulNoise 1 9 150994944 28 1 0 0 B₁ B₂ ≤ 17 * (C₁ + C₂) + 1 := by
  have hfl : ⌊tensorNoiseBound 1 9 150994944 0 B₁ B₂⌋₊ ≤ 17 * (C₁ + C₂) + 1 := by
    refine Nat.floor_le_of_le ?_
    have hb1 : (B₁ : ℚ) ≤ C₁ := by exact_mod_cast h1
    have hb2 : (B₂ : ℚ) ≤ C₂ := by exact_mod_cast h2
    have hprod : (B₁ : ℚ) * (B₂ : ℚ) ≤ 1000 * 1000 :=
      mul_le_mul (hb1.trans (by exact_mod_cast hC₁)) (hb2.trans (by exact_mod_cast hC₂))
        (Nat.cast_nonneg B₂) (by norm_num)
    simp only [tensorNoiseBound, scaledProdNoiseBound]
    norm_num
    linarith
  dsimp only [mulNoise]
  omega

private theorem bfvCmp_hdec_t9 :
    2 * (9 * bfvEqNoise 1 9 150994944 28 1 0 0 0 0 + (150994944 % 9) * (9 - 1)) < 150994944 ∧
      2 * (9 * bfvSignNoise 1 9 150994944 28 1 0 0 0 + (150994944 % 9) * (9 - 1)) < 150994944 ∧
      2 * (9 * bfvLtNoise 1 9 150994944 28 1 0 0 0 0 + (150994944 % 9) * (9 - 1)) < 150994944 := by
  have hp2 : bfvPowNoise 1 9 150994944 28 1 0 0 0 2 ≤ 1 := by
    rw [bfvPowNoise_step_eq (n := 0)]
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, ↓reduceIte, bfvPowNoise_one_eq]
    exact (bfvCmp_mulNoise9_le le_rfl le_rfl (by omega) (by omega)).trans (by omega)
  have hp3 : bfvPowNoise 1 9 150994944 28 1 0 0 0 3 ≤ 20 := by
    rw [bfvPowNoise_step_eq (n := 1)]
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte,
      bfvPowNoise_one_eq]
    exact (bfvCmp_mulNoise9_le
      ((bfvCmp_mulNoise9_le le_rfl le_rfl (by omega) (by omega)).trans (by omega : _ ≤ 1))
      le_rfl (by omega) (by omega)).trans (by omega)
  have hp4 : bfvPowNoise 1 9 150994944 28 1 0 0 0 4 ≤ 35 := by
    rw [bfvPowNoise_step_eq (n := 2)]
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, ↓reduceIte]
    exact (bfvCmp_mulNoise9_le hp2 hp2 (by omega) (by omega)).trans (by omega)
  have hp5 : bfvPowNoise 1 9 150994944 28 1 0 0 0 5 ≤ 650 := by
    rw [bfvPowNoise_step_eq (n := 3)]
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte]
    exact (bfvCmp_mulNoise9_le
      ((bfvCmp_mulNoise9_le hp2 hp2 (by omega) (by omega)).trans (by omega : _ ≤ 35))
      le_rfl (by omega) (by omega)).trans (by omega)
  have hp7 : bfvPowNoise 1 9 150994944 28 1 0 0 0 7 ≤ 13000 := by
    rw [bfvPowNoise_step_eq (n := 5)]
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte]
    exact (bfvCmp_mulNoise9_le
      ((bfvCmp_mulNoise9_le hp3 hp3 (by omega) (by omega)).trans (by omega : _ ≤ 681))
      le_rfl (by omega) (by omega)).trans (by omega)
  have hp8 : bfvPowNoise 1 9 150994944 28 1 0 0 0 8 ≤ 1300 := by
    rw [bfvPowNoise_step_eq (n := 6)]
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, ↓reduceIte]
    exact (bfvCmp_mulNoise9_le hp4 hp4 (by omega) (by omega)).trans (by omega)
  have hmod : 150994944 % 9 = 0 := by decide
  have hsign : bfvSignNoise 1 9 150994944 28 1 0 0 0 ≤ 200000 := by
    dsimp only [bfvSignNoise]
    rw [show (9 - 1) / 2 = 4 from rfl]
    dsimp only [bfvOddSumNoise, bfvScalarMulNoise]
    simp only [Nat.reduceMul, Nat.reduceAdd, bfvPowNoise_one_eq, Nat.mul_zero, hmod]
    have hv1 : (signPolyCoeff 9 1).val ≤ 8 := Nat.le_sub_one_of_lt (ZMod.val_lt _)
    have hv2 : (signPolyCoeff 9 2).val ≤ 8 := Nat.le_sub_one_of_lt (ZMod.val_lt _)
    have hv3 : (signPolyCoeff 9 3).val ≤ 8 := Nat.le_sub_one_of_lt (ZMod.val_lt _)
    have hm1 := (Nat.mul_le_mul hv1 hp3).trans (by decide : 8 * 20 ≤ 160)
    have hm2 := (Nat.mul_le_mul hv2 hp5).trans (by decide : 8 * 650 ≤ 5200)
    have hm3 := (Nat.mul_le_mul hv3 hp7).trans (by decide : 8 * 13000 ≤ 104000)
    split_ifs <;> omega
  have heq : bfvEqNoise 1 9 150994944 28 1 0 0 0 0 ≤ 1300 := by
    dsimp only [bfvEqNoise]
    rw [hmod, show 0 + 0 + 0 = 0 from rfl, show 9 - 1 = 8 from rfl]
    omega
  have hlt : bfvLtNoise 1 9 150994944 28 1 0 0 0 0 ≤ 2000000 := by
    dsimp only [bfvLtNoise, bfvScalarMulNoise]
    have hinv : (2 : ZMod 9)⁻¹.val ≤ 8 := Nat.le_sub_one_of_lt (ZMod.val_lt _)
    rw [hmod, show 0 + 0 + 0 = 0 from rfl, show 9 - 1 = 8 from rfl]
    nlinarith
  omega

private theorem bfvCmp_aeval_sign9 :
    Polynomial.aeval (algebraMap (ZMod 9) (Negacyclic (ZMod 9) 1) 3) (signPoly 9) =
      algebraMap (ZMod 9) (Negacyclic (ZMod 9) 1) 3 := by
  rw [Polynomial.aeval_algebraMap_apply]
  congr 1
  simp only [signPoly, map_sum, map_sub, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]
  decide

/-- Positive scalar sign and less-than witnesses over unsplit prime `t = 3, d = 2` (`X ^ 2 + 1`
irreducible over `ZMod 3`) at `q = 196608, b = 18, ℓ = 1`, covering negative-range `bfvSign` (no
RLK), both half-range `bfvLt` outcomes, and shift sharpness on `bfvLt`. -/
example :
    let z2 : PMF (Negacyclic ℤ 2) := PMF.pure 0
    let e_shift : Negacyclic ℤ 2 :=
      (delta 196608 3 : ℤ) • plainLift (algebraMap (ZMod 3) (Negacyclic (ZMod 3) 2) 1)
    Nat.Prime 3 ∧ (¬ ∃ ζ : ZMod 3, IsPrimitiveRoot ζ (2 * 2 ^ 1)) ∧
      (bfvSignDecodeErrorGame (d := 2) (t := 3) 196608 0 0 z2 z2 z2 2).succProbability = 0 ∧
      (bfvLtDecodeErrorGame (d := 2) (t := 3) 196608 18 1 z2 z2 z2 z2 0 1).succProbability = 0 ∧
      (bfvLtDecodeErrorGame (d := 2) (t := 3) 196608 18 1 z2 z2 z2 z2 1 0).succProbability = 0 ∧
      (bfvLtDecodeErrorGame (d := 2) (t := 3) 196608 18 1 z2 z2 (z2.map (· + e_shift)) z2
        0 0).succProbability = 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro z2 e_shift
  have hzt : z2.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (0 : ℤ)} ≤ ((0 : ℝ≥0) : ENNReal) := by
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  have hsupp : ∀ e ∈ z2.support, ∀ i, |e.coeffs i| ≤ (0 : ℤ) := fun e he _ => by
    rw [(PMF.mem_support_pure_iff _ _).mp he]
    simp
  have hmod3 : 196608 % 3 = 0 := by decide
  have hsign3 (b ℓ : ℕ) : bfvSignNoise 2 3 196608 b ℓ 0 0 0 = 0 := by
    dsimp only [bfvSignNoise]
    rw [show (3 - 1) / 2 = 1 from rfl]
    dsimp only [bfvOddSumNoise, bfvScalarMulNoise]
    simp only [Nat.reduceAdd, hmod3, bfvPowNoise_one_eq, Nat.mul_zero]
    split_ifs <;> omega
  have hdec_lt3 :
      2 * (3 * bfvLtNoise 2 3 196608 18 1 0 0 0 0 + (196608 % 3) * (3 - 1)) < 196608 := by
    have hp2 : bfvPowNoise 2 3 196608 18 1 0 0 0 2 ≤ 2 := by
      rw [bfvPowNoise_step_eq (n := 0)]
      simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, ↓reduceIte, bfvPowNoise_one_eq]
      have hfl : ⌊tensorNoiseBound 2 3 196608 0 0 0⌋₊ ≤ 2 := by
        refine Nat.floor_le_of_le ?_
        simp only [tensorNoiseBound, scaledProdNoiseBound]
        norm_num
      dsimp only [mulNoise]
      omega
    dsimp only [bfvLtNoise, bfvScalarMulNoise]
    have hinv : (2 : ZMod 3)⁻¹.val ≤ 2 := Nat.le_sub_one_of_lt (ZMod.val_lt _)
    rw [hmod3, show 0 + 0 + 0 = 0 from rfl, show 3 - 1 = 2 from rfl, hsign3]
    nlinarith
  refine ⟨by decide, fun ⟨ζ, hζ⟩ => by
      have h4 := hζ.pow_eq_one
      have h2 := hζ.pow_ne_one_of_pos_of_lt (by decide : (2 : ℕ) ≠ 0) (by decide : 2 < 2 * 2 ^ 1)
      fin_cases ζ <;> revert h4 h2 <;> decide,
    le_antisymm (by simpa using (succProbability_bfvSignDecodeErrorGame_le (d := 2) (t := 3)
      (q := 196608) (by decide) 0 0 0 0 0 z2 z2 z2 2 (fun _ h => by omega)
      (fun _ => by rw [hsign3]; decide) 0 0 0 (fun _ h => by omega) (fun _ => hzt)
      (fun _ h => by omega))) zero_le,
    le_antisymm (by simpa using (succProbability_bfvLtDecodeErrorGame_le (d := 2) (t := 3)
      (q := 196608) (by decide) 18 1 0 0 0 0 z2 z2 z2 z2 0 1 (fun _ => by decide)
      (fun _ => by decide) (fun _ => by decide) (fun _ => hdec_lt3)
      0 0 0 0 (fun _ => hzt) (fun _ => hzt) (fun _ => hzt) (fun _ => hzt))) zero_le,
    le_antisymm (by simpa using (succProbability_bfvLtDecodeErrorGame_le (d := 2) (t := 3)
      (q := 196608) (by decide) 18 1 0 0 0 0 z2 z2 z2 z2 1 0 (fun _ => by decide)
      (fun _ => by decide) (fun _ => by decide) (fun _ => hdec_lt3)
      0 0 0 0 (fun _ => hzt) (fun _ => hzt) (fun _ => hzt) (fun _ => hzt))) zero_le,
    succProbability_bfvLtDecodeErrorGame_shift_eq_one (d := 2) (t := 3) (q := 196608) (by decide)
      (by decide) 18 1 0 0 0 0 z2 z2 z2 z2 0 0 1 (by decide) (by decide) (by decide) (by decide)
      (by simpa [hmod3] using hdec_lt3) hsupp hsupp hsupp hsupp⟩

/-- Positive scalar `bfvEq` witness over unsplit prime `t = 3, d = 2` (`q = 196608`), composite
`t = 9` affine `bfvSelect` witness (`q = 150994944`), and non-existence of `NeZero 0`. -/
example :
    let z2 : PMF (Negacyclic ℤ 2) := PMF.pure 0
    let z1 : PMF (Negacyclic ℤ 1) := PMF.pure 0
    ¬ Nonempty (NeZero 0) ∧
      (bfvEqDecodeErrorGame (d := 2) (t := 3) 196608 18 1 z2 z2 z2 z2 1 2).succProbability = 0 ∧
      (bfvSelectDecodeErrorGame (d := 1) (t := 9) 150994944 28 1 z1 z1 z1 z1 z1
        1 (Negacyclic.ofCoeffs ![3]) 0).succProbability = 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro z2 z1
  have hzt {k : ℕ} : (PMF.pure (0 : Negacyclic ℤ k)).toOuterMeasure
      {e | ¬ ∀ i, |e.coeffs i| ≤ (0 : ℤ)} ≤ ((0 : ℝ≥0) : ENNReal) := by
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  have hdec_eq3 :
      2 * (3 * bfvEqNoise 2 3 196608 18 1 0 0 0 0 + (196608 % 3) * (3 - 1)) < 196608 := by
    have hp2 : bfvPowNoise 2 3 196608 18 1 0 0 0 2 ≤ 2 := by
      rw [bfvPowNoise_step_eq (n := 0)]
      simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, ↓reduceIte, bfvPowNoise_one_eq]
      have hfl : ⌊tensorNoiseBound 2 3 196608 0 0 0⌋₊ ≤ 2 := by
        refine Nat.floor_le_of_le ?_
        simp only [tensorNoiseBound, scaledProdNoiseBound]
        norm_num
      dsimp only [mulNoise]
      omega
    dsimp only [bfvEqNoise]
    rw [show 196608 % 3 = 0 by decide, show 0 + 0 + 0 = 0 from rfl, show 3 - 1 = 2 from rfl]
    omega
  have hdec_sel9 :
      2 * (9 * bfvSelectNoise 1 9 150994944 28 1 0 0 0 0 0 + (150994944 % 9) * (9 - 1)) <
        150994944 := by
    have hm9 := bfvCmp_mulNoise9_le (C₁ := 0) (C₂ := 0) le_rfl le_rfl (by omega) (by omega)
    dsimp only [bfvSelectNoise]
    rw [show 150994944 % 9 = 0 by decide, show 0 + 0 + 0 = 0 from rfl]
    omega
  refine ⟨fun ⟨h0⟩ => h0.out rfl,
    le_antisymm (by simpa using (succProbability_bfvEqDecodeErrorGame_le (d := 2) (t := 3)
      (q := 196608) 18 1 0 0 0 0 z2 z2 z2 z2 1 2 (fun _ _ => by decide) (fun _ => hdec_eq3)
      0 0 0 0 (fun _ _ => hzt) (fun _ => hzt) (fun _ => hzt) (fun _ _ => hzt))) zero_le,
    le_antisymm (by simpa using (succProbability_bfvSelectDecodeErrorGame_le (d := 1) (t := 9)
      (q := 150994944) 28 1 0 0 0 0 0 z1 z1 z1 z1 z1 1 (Negacyclic.ofCoeffs ![3]) 0
      (fun _ => by decide) (fun _ => hdec_sel9) 0 0 0 0 0
      (fun _ => hzt) (fun _ => hzt) (fun _ => hzt) (fun _ => hzt) (fun _ => hzt))) zero_le⟩

/-- Fail-closed composite-modulus boundary witness for `bfvEq` and `bfvSign`: at odd composite
`t = 9, d = 1` (`q = 150994944`, zero secret and zero noise) on half-range scalars `3 ≠ 0`, both
semantic decoding-error games fail with exact `succProbability = 1`, certifying necessity of
`[Fact t.Prime]`. -/
example :
    let z1 : PMF (Negacyclic ℤ 1) := PMF.pure 0
    Odd 9 ∧ ¬ Nat.Prime 9 ∧
      (bfvEqDecodeErrorGame (d := 1) (t := 9) 150994944 28 1 z1 z1 z1 z1 3 0).succProbability = 1 ∧
      (bfvSignDecodeErrorGame (d := 1) (t := 9) 150994944 28 1 z1 z1 z1 3).succProbability = 1 := by
  intro z1
  have hodd9 : Odd 9 := ⟨4, by decide⟩
  obtain ⟨hdec_eq, hdec_sgn, -⟩ := bfvCmp_hdec_t9
  let m3 : Negacyclic (ZMod 9) 1 := algebraMap (ZMod 9) (Negacyclic (ZMod 9) 1) 3
  have haev_eq : Polynomial.aeval (m3 - 0) (eqPoly 9) = 1 := by
    rw [sub_zero, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
    have h1 : Polynomial.eval (3 : ZMod 9) (eqPoly 9) = 1 := by
      simp only [eqPoly, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X]
      decide
    rw [h1, map_one]
  refine ⟨hodd9, by decide, ?_, ?_⟩
  · refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
    simp only [bfvEqDecodeErrorGame, ZMod.card, show ¬ (1 = 0 ∨ 9 = 1) by decide,
      show 3 ≤ 9 by decide, ↓reduceIte, z1, PMF.pure_bind, map_zero, zero_pow two_ne_zero]
    refine pureZero_ksk_bind_false_zero _ fun rlk ⟨e_rlk, hk, hbd⟩ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a_a => PMF.toOuterMeasure_bind_le _ _ _ fun a_b => ?_
    have hdec := bfvEq_decrypt_eq_aeval (d := 1) (t := 9) (q := 150994944) (b := 28) (ℓ := 1)
      (B_ksk := 0) (B_s := 0) (B_a := 0) (B_b := 0) 0 rlk
      (encrypt 9 (castPoly 0) a_a 0 m3) (encrypt 9 (castPoly 0) a_b 0 0) m3 0 0 0
      (phase_encrypt ..) (phase_encrypt ..) (fun _ => by simp) (fun _ => by simp)
      (fun _ => ⟨by decide, fun _ => by simp, e_rlk, by simpa using hk, hbd⟩) hdec_eq
    rw [map_zero, haev_eq] at hdec
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_pure_apply]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, m3] at hdec ⊢
    rw [hdec, ite_eq_right (by decide)]
  · refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
    simp only [bfvSignDecodeErrorGame, ZMod.card, show ¬ (1 = 0 ∨ 9 = 1) by decide,
      show 5 ≤ 9 by decide, ↓reduceIte, z1, PMF.pure_bind, map_zero, zero_pow two_ne_zero]
    refine pureZero_ksk_bind_false_zero _ fun rlk ⟨e_rlk, hk, hbd⟩ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
    have hdec := bfvSign_decrypt_eq_aeval (d := 1) (t := 9) (q := 150994944) (b := 28) (ℓ := 1)
      (B_ksk := 0) (B_s := 0) (B := 0) hodd9 0 rlk (encrypt 9 (castPoly 0) a 0 m3) m3 0
      (phase_encrypt ..) (fun _ => by simp)
      (fun _ => ⟨by decide, fun _ => by simp, e_rlk, by simpa using hk, hbd⟩) hdec_sgn
    rw [map_zero, bfvCmp_aeval_sign9] at hdec
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_pure_apply]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, m3] at hdec ⊢
    rw [hdec, ite_eq_right (by decide)]

/-- Fail-closed composite-modulus boundary witness for `bfvLt`: at odd composite `t = 9, d = 1`
(`q = 150994944`, zero secret and zero noise) on half-range `0 < 3`, `bfvLt` decrypts to
`algebraMap 6 ≠ 1` and fails with exact `succProbability = 1`. -/
example :
    let z1 : PMF (Negacyclic ℤ 1) := PMF.pure 0
    (bfvLtDecodeErrorGame (d := 1) (t := 9) 150994944 28 1 z1 z1 z1 z1 0 3).succProbability =
      1 := by
  intro z1
  obtain ⟨-, -, hdec_lt⟩ := bfvCmp_hdec_t9
  let m3 : Negacyclic (ZMod 9) 1 := algebraMap (ZMod 9) (Negacyclic (ZMod 9) 1) 3
  have haev_lt : Polynomial.aeval (m3 - 0) (ltPoly 9) =
      algebraMap (ZMod 9) (Negacyclic (ZMod 9) 1) 6 := by
    rw [sub_zero, ltPoly, map_mul, map_add, bfvCmp_aeval_sign9, Polynomial.aeval_C,
      map_pow, Polynomial.aeval_X]
    simp only [m3, ← map_pow, ← map_add, ← map_mul]
    congr 1
    decide +kernel
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simp only [bfvLtDecodeErrorGame, ZMod.card, show ¬ (1 = 0 ∨ 9 = 1) by decide,
    ↓reduceIte, z1, PMF.pure_bind, map_zero, zero_pow two_ne_zero]
  refine pureZero_ksk_bind_false_zero _ fun rlk ⟨e_rlk, hk, hbd⟩ =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_a => PMF.toOuterMeasure_bind_le _ _ _ fun a_b => ?_
  have hdec := bfvLt_decrypt_eq_aeval (d := 1) (t := 9) (q := 150994944) (b := 28) (ℓ := 1)
    (B_ksk := 0) (B_s := 0) (B_a := 0) (B_b := 0) ⟨4, by decide⟩ 0 rlk
    (encrypt 9 (castPoly 0) a_a 0 0) (encrypt 9 (castPoly 0) a_b 0 m3) 0 m3 0 0
    (phase_encrypt ..) (phase_encrypt ..) (fun _ => by simp) (fun _ => by simp)
    (fun _ => ⟨by decide, fun _ => by simp, e_rlk, by simpa using hk, hbd⟩) hdec_lt
  rw [map_zero, haev_lt] at hdec
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_pure_apply]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, m3] at hdec ⊢
  rw [hdec, ite_eq_right (by decide)]

/-- Fail-closed out-of-half-range boundary witness for `bfvLtDecodeErrorGame`: even at odd prime
`t = 5, d = 1` (`q = 5242880`, zero secret and zero noise), on out-of-half-range `x_a = 0, x_b = 4`
(`4 > (5 - 1) / 2`), `bfvLt` decrypts to `0 ≠ 1` and fails with exact `succProbability = 1`,
certifying necessity of the half-range bounds. -/
example :
    let z1 : PMF (Negacyclic ℤ 1) := PMF.pure 0
    Nat.Prime 5 ∧ ¬ ((4 : ZMod 5).val ≤ (5 - 1) / 2) ∧
      (bfvLtDecodeErrorGame (d := 1) (t := 5) 5242880 23 1 z1 z1 z1 z1 0 4).succProbability =
        1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro z1
  have hm5 {B₁ B₂ C₁ C₂ : ℕ} (h1 : B₁ ≤ C₁) (h2 : B₂ ≤ C₂) (hC₁ : C₁ ≤ 20) (hC₂ : C₂ ≤ 20) :
      mulNoise 1 5 5242880 23 1 0 0 B₁ B₂ ≤ 10 * (C₁ + C₂) + 1 := by
    have hfl : ⌊tensorNoiseBound 1 5 5242880 0 B₁ B₂⌋₊ ≤ 10 * (C₁ + C₂) + 1 := by
      refine Nat.floor_le_of_le ?_
      have hprod : (B₁ : ℚ) * (B₂ : ℚ) ≤ 20 * 20 :=
        mul_le_mul (by exact_mod_cast h1.trans hC₁) (by exact_mod_cast h2.trans hC₂)
          (Nat.cast_nonneg B₂) (by norm_num)
      simp only [tensorNoiseBound, scaledProdNoiseBound]
      norm_num
      linarith [(show (B₁ : ℚ) ≤ C₁ by exact_mod_cast h1),
        (show (B₂ : ℚ) ≤ C₂ by exact_mod_cast h2)]
    dsimp only [mulNoise]
    omega
  have hp2 : bfvPowNoise 1 5 5242880 23 1 0 0 0 2 ≤ 1 := by
    rw [bfvPowNoise_step_eq (n := 0)]
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, ↓reduceIte, bfvPowNoise_one_eq]
    exact (hm5 le_rfl le_rfl (by omega) (by omega)).trans (by omega)
  have hp3 : bfvPowNoise 1 5 5242880 23 1 0 0 0 3 ≤ 11 := by
    rw [bfvPowNoise_step_eq (n := 1)]
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte,
      bfvPowNoise_one_eq]
    exact (hm5 ((hm5 le_rfl le_rfl (by omega) (by omega)).trans (by omega : _ ≤ 1))
      le_rfl (by omega) (by omega)).trans (by omega)
  have hp4 : bfvPowNoise 1 5 5242880 23 1 0 0 0 4 ≤ 21 := by
    rw [bfvPowNoise_step_eq (n := 2)]
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, ↓reduceIte]
    exact (hm5 hp2 hp2 (by omega) (by omega)).trans (by omega)
  have hdec5 :
      2 * (5 * bfvLtNoise 1 5 5242880 23 1 0 0 0 0 + (5242880 % 5) * (5 - 1)) < 5242880 := by
    have hmod5 : 5242880 % 5 = 0 := by decide
    have hinv : (2 : ZMod 5)⁻¹.val ≤ 4 := Nat.le_sub_one_of_lt (ZMod.val_lt _)
    have hsign : bfvSignNoise 1 5 5242880 23 1 0 0 0 ≤ 100 := by
      simp only [bfvSignNoise, bfvOddSumNoise, bfvScalarMulNoise, Nat.reduceSub, Nat.reduceDiv,
        Nat.reduceMul, Nat.reduceAdd, hmod5, bfvPowNoise_one_eq, Nat.mul_zero]
      have hm1 := (Nat.mul_le_mul (Nat.le_sub_one_of_lt (ZMod.val_lt (signPolyCoeff 5 1)))
        hp3).trans (by decide : 4 * 11 ≤ 44)
      split_ifs <;> omega
    dsimp only [bfvLtNoise, bfvScalarMulNoise]
    rw [hmod5, show 0 + 0 + 0 = 0 from rfl, show 5 - 1 = 4 from rfl]
    nlinarith
  refine ⟨by decide, by decide, Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_⟩
  simp only [bfvLtDecodeErrorGame, ZMod.card, show ¬ (1 = 0 ∨ 5 = 1) by decide,
    ↓reduceIte, z1, PMF.pure_bind, map_zero, zero_pow two_ne_zero]
  refine pureZero_ksk_bind_false_zero _ fun rlk ⟨e_rlk, hk, hbd⟩ =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a_a => PMF.toOuterMeasure_bind_le _ _ _ fun a_b => ?_
  let m4 : Negacyclic (ZMod 5) 1 := algebraMap (ZMod 5) (Negacyclic (ZMod 5) 1) 4
  have hdec := bfvLt_decrypt_eq_aeval (d := 1) (t := 5) (q := 5242880) (b := 23) (ℓ := 1)
    (B_ksk := 0) (B_s := 0) (B_a := 0) (B_b := 0) ⟨2, by decide⟩ 0 rlk
    (encrypt 5 (castPoly 0) a_a 0 0) (encrypt 5 (castPoly 0) a_b 0 m4) 0 m4 0 0
    (phase_encrypt ..) (phase_encrypt ..) (fun _ => by simp) (fun _ => by simp)
    (fun _ => ⟨by decide, fun _ => by simp, e_rlk, by simpa using hk, hbd⟩) hdec5
  rw [map_zero, sub_zero, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
    eval_ltPoly_eq_ite (x := (4 : ZMod 5)), ite_eq_right (by decide), map_zero] at hdec
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_pure_apply]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, m4] at hdec ⊢
  rw [hdec, ite_eq_right (by decide)]

end BFVCompareNoiseWitnesses

/-! ### Public-Key Canonical Word Decryption Tests -/

section PublicKeyCanonicalDecryptTests

open Cslib.Crypto.RLWE.PublicKey

private def altDelimit : List Bool → List Bool
  | [] => [true]
  | b :: w => true :: b :: altDelimit w

private theorem altDelimit_ne_delimit : ∀ w : List Bool, altDelimit w ≠ delimit w
  | [] => by decide
  | _ :: w => fun h => by
    simp only [altDelimit, delimit_cons, List.cons.injEq, true_and] at h
    exact altDelimit_ne_delimit w h

private theorem undelimit_altDelimit : ∀ w : List Bool, undelimit (altDelimit w) = w
  | [] => rfl
  | _ :: w => by
    simp only [altDelimit, undelimit_true_cons_cons, undelimit_altDelimit w]

private theorem dropDelimited_altDelimit : ∀ w : List Bool, dropDelimited (altDelimit w) = []
  | [] => rfl
  | _ :: w => by
    simp only [altDelimit, dropDelimited_true_cons_cons, dropDelimited_altDelimit w]

private theorem frames_encList_altDelimit (pre : List ℕ) (last : ℕ) :
    frames (encList encNat pre ++ altDelimit (encNat last)) = pre.map encNat ++ [encNat last] := by
  induction pre with
  | nil =>
    have hne : altDelimit (encNat last) ≠ [] := by
      cases encNat last <;> simp [altDelimit]
    rw [encList_nil, List.nil_append, frames_of_ne_nil hne, undelimit_altDelimit,
      dropDelimited_altDelimit, frames_nil, List.map_nil, List.nil_append]
  | cons x xs ih =>
    rw [encList_cons, List.append_assoc, frames_delimit_append, ih, List.map_cons,
      List.cons_append]

/-- Universal fail-closed rejection of ciphertexts carrying trailing body residues, unreduced body
residues, non-canonical framing, or the empty word across `phaseWordResidues`, `bfvDecryptWord`,
`bgvDecryptWord`, `bfvSlotDecryptWord`, and `bgvSlotDecryptWord`. -/
example (d t q ζ : ℕ) (sk matW : List Bool) (b0 : ℕ) (bs : List ℕ)
    (g k : ℕ) (hlen : (b0 :: bs).length = d) (hk : 1 ≤ k) :
    let bList := b0 :: bs
    let ctTrail := encProd encBits (encList encNat) (matW, bList ++ [g])
    let ctUnred := encProd encBits (encList encNat) (matW, (b0 + k * q) :: bs)
    let hb : bList ≠ [] := List.cons_ne_nil b0 bs
    let ctFrame := delimit matW ++
      (encList encNat bList.dropLast ++ altDelimit (encNat (bList.getLast hb)))
    phaseWordResidues d q sk ctTrail = none ∧
    bfvDecryptWord d t q sk ctTrail = none ∧
    bgvDecryptWord d t q sk ctTrail = none ∧
    bfvSlotDecryptWord d t q ζ sk ctTrail = none ∧
    bgvSlotDecryptWord d t q ζ sk ctTrail = none ∧
    phaseWordResidues d q sk ctUnred = none ∧
    bfvDecryptWord d t q sk ctUnred = none ∧
    bgvDecryptWord d t q sk ctUnred = none ∧
    bfvSlotDecryptWord d t q ζ sk ctUnred = none ∧
    bgvSlotDecryptWord d t q ζ sk ctUnred = none ∧
    phaseWordResidues d q sk ctFrame = none ∧
    bfvDecryptWord d t q sk ctFrame = none ∧
    bgvDecryptWord d t q sk ctFrame = none ∧
    bfvSlotDecryptWord d t q ζ sk ctFrame = none ∧
    bgvSlotDecryptWord d t q ζ sk ctFrame = none ∧
    phaseWordResidues d q sk [] = none ∧
    bfvDecryptWord d t q sk [] = none ∧
    bgvDecryptWord d t q sk [] = none ∧
    bfvSlotDecryptWord d t q ζ sk [] = none ∧
    bgvSlotDecryptWord d t q ζ sk [] = none := by
  intro bList ctTrail ctUnred hb ctFrame
  have htrail : validPKWord d q ctTrail = false := by
    simp only [validPKWord, ctTrail, Decoder.decode_enc, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne]
    left
    right
    simp only [bList, List.length_append, List.length_singleton]
    omega
  have hunred : validPKWord d q ctUnred = false := by
    have hle : q ≤ k * q := by simpa using Nat.mul_le_mul_right q hk
    simp only [validPKWord, ctUnred, Decoder.decode_enc, List.all_cons, Bool.and_eq_false_iff]
    right
    left
    exact decide_eq_false (by omega)
  have hframe : validPKWord d q ctFrame = false := by
    have hsplit : bList = bList.dropLast ++ [bList.getLast hb] :=
      (List.dropLast_append_getLast hb).symm
    have hof : ∀ n : ℕ, ofBits n.bits = n := fun n => by
      simpa [Decoder.nat] using Decoder.nat.decode_enc n
    have hdecB : ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode ctFrame).2 =
        bList := by
      simp only [Decoder.pair, Decoder.list, Decoder.nat, ctFrame, dropDelimited_delimit_append,
        frames_encList_altDelimit]
      rw [List.map_append, List.map_map]
      conv_rhs => rw [hsplit]
      simp [Function.comp_def, hof]
    simp only [validPKWord, hdecB, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left
    left
    intro h
    have hdrop := congrArg dropDelimited h
    simp only [ctWord, encodeRLWEBatchResidues, encProd_apply, List.flatten_singleton, ctFrame,
      dropDelimited_delimit_append] at hdrop
    have henc : encList encNat bList =
        encList encNat bList.dropLast ++ delimit (encNat (bList.getLast hb)) := by
      conv_lhs => rw [hsplit]
      simp [encList_append]
    rw [henc] at hdrop
    exact altDelimit_ne_delimit _ (List.append_cancel_left hdrop).symm
  simp only [phaseWordResidues_eq_none_iff, bfvDecryptWord_eq_none_iff, bgvDecryptWord_eq_none_iff,
    bfvSlotDecryptWord_eq_none_iff, bgvSlotDecryptWord_eq_none_iff, validPKWord_nil, htrail,
    hunred, hframe, or_true, and_self]

/-- Universal fail-closed rejection of malformed secret keys (`[]`, `[true]`, `[false]` for
`2 ≤ d`, wrong-length, unreduced), short bodies, and `q = 0`, alongside positive round-trip and
non-negacyclic matrix rejection at `d = 2, t = 3, q = 97`. -/
example (d t q : ℕ) (hd : 2 ≤ d) (ct : List Bool) (s0 : ℕ) (ss : List ℕ)
    (k : ℕ) (hk : 1 ≤ k) :
    phaseWordResidues d q [] ct = none ∧
    phaseWordResidues d q [true] ct = none ∧
    phaseWordResidues d q [false] ct = none ∧
    bfvDecryptWord d t q [] ct = none ∧
    bgvDecryptWord d t q [true] ct = none ∧
    phaseWordResidues d q (encList encNat ((s0 + k * q) :: ss)) ct = none ∧
    phaseWordResidues d 0 (encList encNat (List.replicate d 0)) ct = none := by
  have hnil : validMsgWord d q [] = false := by
    have hdec : (Decoder.list Decoder.nat).decode [] = [] := by simp [Decoder.list, frames_nil]
    simp only [validMsgWord, hdec, List.length_nil, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left
    right
    omega
  have htrue : validMsgWord d q [true] = false := by
    have hdec : (Decoder.list Decoder.nat).decode [true] = [0] := by
      simp [Decoder.list, Decoder.nat, frames_of_ne_nil (by decide : ([true] : List Bool) ≠ []),
        ofBits]
    simp only [validMsgWord, hdec, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left
    left
    rw [encList_cons, encList_nil, List.append_nil]
    cases encNat 0 with
    | nil => decide
    | cons _ _ => simp [delimit_cons]
  have hfalse : validMsgWord d q [false] = false := by
    have hdec : (Decoder.list Decoder.nat).decode [false] = [0] := by
      simp [Decoder.list, Decoder.nat, frames_of_ne_nil (by decide : ([false] : List Bool) ≠ []),
        ofBits]
    simp only [validMsgWord, hdec, List.length_singleton, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne]
    left
    right
    omega
  have hunred : validMsgWord d q (encList encNat ((s0 + k * q) :: ss)) = false := by
    have hle : q ≤ k * q := by simpa using Nat.mul_le_mul_right q hk
    simp only [validMsgWord, Decoder.decode_enc, List.all_cons, Bool.and_eq_false_iff]
    right
    left
    exact decide_eq_false (by omega)
  have hq0 : validMsgWord d 0 (encList encNat (List.replicate d 0)) = false := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', rfl⟩
    simp only [validMsgWord, Decoder.decode_enc, List.replicate_succ, List.all_cons,
      Bool.and_eq_false_iff]
    right
    left
    decide
  simp only [phaseWordResidues_eq_none_iff, bfvDecryptWord_eq_none_iff, bgvDecryptWord_eq_none_iff,
    hnil, htrue, hfalse, hunred, hq0, true_or, and_self]

/-- Concrete discriminating check at `d = 2, t = 3, q = 97`: honest ciphertext returns `some`
(differing from `none`), while a non-negacyclic matrix word and a short body list return `none`. -/
example :
    let ct : Ciphertext 2 97 := ⟨Negacyclic.ofCoeffs ![5, 7], Negacyclic.ofCoeffs ![10, 20]⟩
    let sk := encList encNat [1, 2]
    let ctBadMat := encProd encBits (encList encNat)
      (encList (encList encNat) [[5, 7], [0, 0]], [10, 20])
    let ctShort := encProd encBits (encList encNat)
      (encList (encList encNat) (rotMatrixResidues 2 97 [5, 7]), [10])
    (phaseWordResidues 2 97 sk (encodeCiphertext ct)).isSome = true ∧
    (bfvDecryptWord 2 3 97 sk (encodeCiphertext ct)).isSome = true ∧
    (bgvDecryptWord 2 3 97 sk (encodeCiphertext ct)).isSome = true ∧
    phaseWordResidues 2 97 sk ctBadMat = none ∧
    phaseWordResidues 2 97 sk ctShort = none := by
  intro ct sk ctBadMat ctShort
  have hsk : validMsgWord 2 97 sk = true := validMsgWord_encList (d := 2) (q := 97) rfl (by decide)
  have hbadMat : validPKWord 2 97 ctBadMat = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_
    obtain ⟨c, hc⟩ := (validPKWord_eq_true_iff ctBadMat).mp h
    rw [← ctWord_eq] at hc
    have hp := (encProd encBits (encList encNat)).injective hc
    have hmat : rotMatrixResidues 2 97 (polyResidues c.mask.coeffs) = [[5, 7], [0, 0]] := by
      have hm := (encList (encList encNat)).injective (Prod.mk.inj hp).1
      simpa [ctWord, encodeRLWEBatchResidues] using hm
    have h00 : ((rotMatrixResidues 2 97 (polyResidues c.mask.coeffs)).getD 0 []).getD 0 0 = 5 := by
      rw [hmat]
      rfl
    have h11 : ((rotMatrixResidues 2 97 (polyResidues c.mask.coeffs)).getD 1 []).getD 1 0 = 0 := by
      rw [hmat]
      rfl
    have heq :
        ((rotMatrixResidues 2 97 (polyResidues c.mask.coeffs)).getD 0 []).getD 0 0 =
          ((rotMatrixResidues 2 97 (polyResidues c.mask.coeffs)).getD 1 []).getD 1 0 := by
      simp [rotMatrixResidues]
    omega
  have hshort : validPKWord 2 97 ctShort = false := by
    simp only [validPKWord, ctShort, Decoder.decode_enc, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne]
    left
    right
    decide
  refine ⟨?_, ?_, ?_, by simp only [phaseWordResidues_eq_none_iff, hbadMat, or_true],
    by simp only [phaseWordResidues_eq_none_iff, hshort, or_true]⟩
  · rw [phaseWordResidues_eq [1, 2] hsk ct]
    rfl
  · rw [bfvDecryptWord_eq [1, 2] hsk ct]
    rfl
  · rw [bgvDecryptWord_eq [1, 2] hsk ct]
    rfl

end PublicKeyCanonicalDecryptTests

section BFVLeveledNativeTests

open Cslib.Circuits

/-- Shared 5-gate 3-output DAG over `d = 2`, `t = 3`, `m = 1`:
gate 0: `p = x₀ * x₁` (fan-out 3: read by gate 2, gate 4, and output 2);
gate 1: `c = 1`;
gate 2: `s = p + c`;
gate 3: `τ₃(s)` (output 0, separating `-X ≢ X` modulo `3`);
gate 4: `p + p` (output 1, live duplicate-operand fan-out). -/
private def leveledSharedDag : Circuit (circuitSignature 2 3 1) 2 3 :=
  let p0 := Program.empty.gate ⟨CircuitOp.arith .mul, ![Wire.input 0, Wire.input 1]⟩
  let p1 := p0.gate ⟨CircuitOp.arith (.const 1), Fin.elim0⟩
  let p2 := p1.gate ⟨CircuitOp.arith .add, ![Wire.gate 0, Wire.gate 1]⟩
  let p3 := p2.gate ⟨CircuitOp.automorph 0, ![Wire.gate 2]⟩
  let p4 := p3.gate ⟨CircuitOp.arith .add, ![Wire.gate 0, Wire.gate 0]⟩
  ⟨p4, ![Wire.gate 3, Wire.gate 4, Wire.gate 0]⟩

/-- Active shared-DAG multi-output witness exercising `add`, `mul`, `const`, and `automorph` with
distinct non-identity inputs `x₀ = 1 + X`, `x₁ = 2 + 2 X` and all 5 gates live at `d = 2`, `t = 3`,
`q = 4096` (`4096 % 3 = 1 ≠ 0`), `b = 4`, `ksLen = 3`, pinned to distinct nonzero residue outputs
`[[1, 2], [0, 2], [0, 1]]` via `bfvEvalCircuitResidues_eq`,
`bfvEvalCircuitDecryptResidues_eq_plain`, and `bfvEncryptEvalDecryptCircuitResidues_eq_plain`. -/
example :
    let P : LeveledParams 4096 := ⟨4, 3, 1, 1, by norm_num⟩
    let auts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime 2} := fun _ => ⟨3, by decide, by decide⟩
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let sq : Negacyclic (ZMod 4096) 2 := castPoly s
    let keyA : Fin 3 → Negacyclic (ZMod 4096) 2 := fun _ => Negacyclic.ofCoeffs ![5, 7]
    let keyE : Fin 3 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
    let rlk : KeySwitchKey 2 4096 3 := kskEncrypt 4 sq (sq ^ 2) keyA keyE
    let autk : Fin 1 → KeySwitchKey 2 4096 3 := fun _ =>
      kskEncrypt 4 sq (galoisAutomorph 3 (by decide) sq) keyA keyE
    let aIn : Fin 2 → Negacyclic (ZMod 4096) 2 := fun _ => Negacyclic.ofCoeffs ![11, 13]
    let vIn : Fin 2 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
    let inputs : Fin 2 → Negacyclic (ZMod 3) 2 :=
      ![Negacyclic.ofCoeffs ![1, 1], Negacyclic.ofCoeffs ![2, 2]]
    let cts : Fin 2 → Ciphertext 2 4096 := fun i => encrypt 3 sq (aIn i) (vIn i) (inputs i)
    let keys := bfvLeveledEvalKeysResidues P auts rlk autk
    let circ := bfvCircuitResidues leveledSharedDag
    bfvEvalCircuitResidues 2 3 4096 keys circ (List.ofFn fun i => ctResidues (cts i)) =
        List.ofFn (fun j => ctResidues (leveledSharedDag.eval
          (ctInterpretation P auts rlk autk) cts j)) ∧
      bfvEvalCircuitDecryptResidues 2 3 4096 keys circ (polyResidues sq.coeffs)
          (List.ofFn fun i => ctResidues (cts i)) = [[1, 2], [0, 2], [0, 1]] ∧
      bfvEncryptEvalDecryptCircuitResidues 2 3 4096 keys circ (polyResidues sq.coeffs)
          (List.ofFn fun i => polyResidues (aIn i).coeffs)
          (List.ofFn fun i => List.ofFn (vIn i).coeffs)
          (List.ofFn fun i => polyResidues (inputs i).coeffs) = [[1, 2], [0, 2], [0, 1]] := by
  intro P auts s sq keyA keyE rlk autk aIn vIn inputs cts keys circ
  have hkeys : (3 : ℕ) ≠ 0 → (2 : ℕ) ≠ 0 → (3 : ℕ) ≠ 1 →
      P.ValidKeys auts s rlk keyE autk (fun _ => keyE) := fun _ _ _ =>
    ⟨fun i => by fin_cases i <;> decide, isKSK_kskEncrypt _ _ _ _ _,
      fun _ i => by fin_cases i <;> decide,
      fun _ => isKSK_kskEncrypt _ _ _ _ _,
      fun _ _ i => by fin_cases i <;> decide⟩
  have hdec : (3 : ℕ) ≠ 0 → (2 : ℕ) ≠ 0 → (3 : ℕ) ≠ 1 →
      ∀ j : Fin 3,
        2 * (3 * leveledSharedDag.eval (noiseInterpretation P) (fun _ => 1) j +
          (4096 % 3) * (3 - 1)) < 4096 := fun _ _ _ j => by fin_cases j <;> decide +kernel
  have hplain : List.ofFn (fun j =>
      polyResidues (leveledSharedDag.eval (plainInterpretation auts) inputs j).coeffs) =
      [[1, 2], [0, 2], [0, 1]] := by decide +kernel
  have heq_ct := bfvEvalCircuitResidues_eq P auts rlk autk leveledSharedDag cts
    (fun _ _ _ => by decide)
  have heq_dec : bfvEvalCircuitDecryptResidues 2 3 4096 keys circ (polyResidues sq.coeffs)
      (List.ofFn fun i => ctResidues (cts i)) = [[1, 2], [0, 2], [0, 1]] := by
    rw [bfvEvalCircuitDecryptResidues_eq_plain P auts hkeys
      (fun _ _ _ idx => ⟨vIn idx, phase_encrypt 3 sq (aIn idx) (vIn idx) (inputs idx),
        fun i => by fin_cases i <;> decide⟩) leveledSharedDag (fun _ _ => by decide) hdec, hplain]
  have heq_e2e : bfvEncryptEvalDecryptCircuitResidues 2 3 4096 keys circ (polyResidues sq.coeffs)
      (List.ofFn fun i => polyResidues (aIn i).coeffs)
      (List.ofFn fun i => List.ofFn (vIn i).coeffs)
      (List.ofFn fun i => polyResidues (inputs i).coeffs) = [[1, 2], [0, 2], [0, 1]] := by
    rw [bfvEncryptEvalDecryptCircuitResidues_eq_plain P auts hkeys aIn vIn inputs
      (fun _ => 1) (fun _ _ _ _ i => by fin_cases i <;> decide) leveledSharedDag
      (fun _ _ => by decide) hdec, hplain]
  exact ⟨heq_ct, heq_dec, heq_e2e⟩

/-- Direct kernel evaluation of `bfvEvalCircuitDecryptResidues` on `leveledSharedDag` without
rewriting through the equivalence theorems. -/
example :
    let P : LeveledParams 4096 := ⟨4, 3, 1, 1, by norm_num⟩
    let auts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime 2} := fun _ => ⟨3, by decide, by decide⟩
    let sq : Negacyclic (ZMod 4096) 2 := castPoly (Negacyclic.ofCoeffs ![1, -1])
    let keyA : Fin 3 → Negacyclic (ZMod 4096) 2 := fun _ => Negacyclic.ofCoeffs ![5, 7]
    let keyE : Fin 3 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
    let rlk : KeySwitchKey 2 4096 3 := kskEncrypt 4 sq (sq ^ 2) keyA keyE
    let autk : Fin 1 → KeySwitchKey 2 4096 3 := fun _ =>
      kskEncrypt 4 sq (galoisAutomorph 3 (by decide) sq) keyA keyE
    let aIn : Fin 2 → Negacyclic (ZMod 4096) 2 := fun _ => Negacyclic.ofCoeffs ![11, 13]
    let vIn : Fin 2 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
    let inputs : Fin 2 → Negacyclic (ZMod 3) 2 :=
      ![Negacyclic.ofCoeffs ![1, 1], Negacyclic.ofCoeffs ![2, 2]]
    let cts : Fin 2 → Ciphertext 2 4096 := fun i => encrypt 3 sq (aIn i) (vIn i) (inputs i)
    bfvEvalCircuitDecryptResidues 2 3 4096 (bfvLeveledEvalKeysResidues P auts rlk autk)
      (bfvCircuitResidues leveledSharedDag) (polyResidues sq.coeffs)
      (List.ofFn fun i => ctResidues (cts i)) = [[1, 2], [0, 2], [0, 1]] := by
  decide +kernel

/-- Boundary checks covering `d = 0`, `q = 0`, `q = 1`, `t = 0`, `t = 1`, `m = 0`, `g = 0`,
`o = 0`, `n = 0`, and `tag ≥ 3` with missing `auts`/`autk` entries defaulting to `(1, [])`. -/
example :
    let zKeys : BFVLeveledEvalKeysResidues := ⟨1, 1, [([0], [0])], [], []⟩
    let emptyCirc : BFVCircuitResidues := ⟨[], []⟩
    let idCirc : BFVCircuitResidues := ⟨[], [0]⟩
    bfvEvalCircuitDecryptResidues 0 2 17 ⟨0, 0, [], [], []⟩ idCirc [] [([], [])] = [[]] ∧
      bfvEvalCircuitDecryptResidues 1 2 0 zKeys idCirc [0] [([0], [1])] = [[0]] ∧
      bfvEvalCircuitDecryptResidues 1 2 1 zKeys idCirc [0] [([0], [0])] = [[0]] ∧
      bfvEvalCircuitDecryptResidues 1 0 17 zKeys idCirc [0] [([0], [5])] = [[0]] ∧
      bfvEvalCircuitDecryptResidues 1 1 17 zKeys idCirc [0] [([0], [5])] = [[0]] ∧
      bfvEvalCircuitDecryptResidues 1 2 17 zKeys emptyCirc [0] [] = [] ∧
      bfvEvalCircuitDecryptResidues 1 2 17 zKeys idCirc [0] [] = [[0]] ∧
      bfvEvalGateResidues 1 3 17 zKeys [([2], [3])] ⟨9, 0, 0, 5, []⟩ = ([0], [3]) := by
  decide

/-- Guard separation witnesses (`≠`):
1. `q = 0` on an `add` gate separates `bfvEvalCircuitResidues` from `ctInterpretation`;
2. `q = 0` on an `automorph` gate separates `bfvEvalCircuitResidues` from `ctInterpretation`;
3. `t = 0` with `d = 1, o = 1, q = 2` satisfies `hdec` yet separates decrypt from plaintext;
4. violating `hdec` (`d = 1, o = 1, t = 2, q = 8, B = 3`) separates decrypt from plaintext. -/
example :
    let P0 : LeveledParams 0 := ⟨0, 0, 0, 0, by decide⟩
    let auts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime 1} := fun _ => ⟨1, by decide, by decide⟩
    let rlk0 : KeySwitchKey 1 0 0 := ⟨Fin.elim0⟩
    let autk0 : Fin 1 → KeySwitchKey 1 0 0 := fun _ => ⟨Fin.elim0⟩
    let addC : Circuit (circuitSignature 1 2 1) 2 1 :=
      ⟨Program.empty.gate ⟨CircuitOp.arith .add, ![Wire.input 0, Wire.input 1]⟩,
        fun _ => Wire.gate 0⟩
    let autC : Circuit (circuitSignature 1 2 1) 1 1 :=
      ⟨Program.empty.gate ⟨CircuitOp.automorph 0, ![Wire.input 0]⟩, fun _ => Wire.gate 0⟩
    let cts2 : Fin 2 → Ciphertext 1 0 := fun _ => ⟨0, 1⟩
    let cts1 : Fin 1 → Ciphertext 1 0 := fun _ => ⟨0, 1⟩
    let P2 : LeveledParams 2 := ⟨1, 1, 0, 0, by decide⟩
    let P8 : LeveledParams 8 := ⟨1, 3, 0, 0, by decide⟩
    let idT0 : Circuit (circuitSignature 1 0 0) 1 1 := Circuit.wiring _ id
    let idT2 : Circuit (circuitSignature 1 2 0) 1 1 := Circuit.wiring _ id
    let inT0 : Fin 1 → Negacyclic (ZMod 0) 1 := fun _ => 1
    let ctT0 : Fin 1 → Ciphertext 1 2 := fun _ => encrypt 0 0 0 0 1
    let ctT2 : Fin 1 → Ciphertext 1 8 := fun _ => encrypt 2 0 0 (Negacyclic.ofCoeffs fun _ => 3) 0
    bfvEvalCircuitResidues 1 2 0 (bfvLeveledEvalKeysResidues P0 auts rlk0 autk0)
        (bfvCircuitResidues addC) (List.ofFn fun i => ctResidues (cts2 i)) ≠
      List.ofFn (fun j => ctResidues (addC.eval (ctInterpretation P0 auts rlk0 autk0) cts2 j)) ∧
    bfvEvalCircuitResidues 1 2 0 (bfvLeveledEvalKeysResidues P0 auts rlk0 autk0)
        (bfvCircuitResidues autC) (List.ofFn fun i => ctResidues (cts1 i)) ≠
      List.ofFn (fun j => ctResidues (autC.eval (ctInterpretation P0 auts rlk0 autk0) cts1 j)) ∧
    (2 * (0 * idT0.eval (noiseInterpretation P2) (fun _ => 0) 0 + (2 % 0) * (0 - 1)) < 2 ∧
      bfvEvalCircuitDecryptResidues 1 0 2
          (bfvLeveledEvalKeysResidues (d := 1) P2 Fin.elim0 ⟨fun _ => ⟨0, 0⟩⟩ Fin.elim0)
          (bfvCircuitResidues idT0) (polyResidues (0 : Negacyclic (ZMod 2) 1).coeffs)
          (List.ofFn fun i => ctResidues (ctT0 i)) ≠
        List.ofFn (fun j =>
          polyResidues (idT0.eval (plainInterpretation Fin.elim0) inT0 j).coeffs)) ∧
    (¬ 2 * (2 * 3 + (8 % 2) * (2 - 1)) < 8 ∧
      bfvEvalCircuitDecryptResidues 1 2 8
          (bfvLeveledEvalKeysResidues (d := 1) P8 Fin.elim0 ⟨fun _ => ⟨0, 0⟩⟩ Fin.elim0)
          (bfvCircuitResidues idT2) (polyResidues (0 : Negacyclic (ZMod 8) 1).coeffs)
          (List.ofFn fun i => ctResidues (ctT2 i)) ≠
        List.ofFn (fun j =>
          polyResidues (idT2.eval (plainInterpretation Fin.elim0) (fun _ => 0) j).coeffs)) := by
  decide +kernel

end BFVLeveledNativeTests

section MultiKeyBootstrapIndCPADTests

open Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Crypto.RLWE.MultiKey Cslib.Crypto.RLWE.ThresholdFHE
open scoped NNReal

private def mkBGVWitP : MKBGVFloodParams 2 2 3 0 where
  moduli := fun _ => 2 ^ 30
  ht := by decide
  moduli_pos := fun _ => by norm_num
  moduli_mod := fun ℓ => ℓ.elim0
  moduli_coprime := fun _ => by decide
  b := 6
  ksLen := 5
  q_le_gadget := fun _ => by norm_num
  secretBd := 1
  auxBd := 1
  freshErrBd := 1
  kskBd := 1
  maxErrBd := 100
  smudgeBd := 100000

private def mkBGVWitM0 : MKBGVRefreshMsg mkBGVWitP 100000 :=
  ⟨⟨0, 5⟩, Negacyclic.ofCoeffs ![1, 2], by decide⟩

private def mkBGVWitM1 : MKBGVRefreshMsg mkBGVWitP 100000 :=
  ⟨⟨0, 5⟩, Negacyclic.ofCoeffs ![1, 1], by decide⟩

private def mkBFVWitP : MKBFVFloodParams 2 2 3 (2 ^ 32) where
  hq := by norm_num
  ht := by decide
  b := 8
  ksLen := 4
  q_le_gadget := by norm_num
  secretBd := 1
  auxBd := 1
  freshErrBd := 1
  kskBd := 1
  maxErrBd := 100
  smudgeBd := 100000

private def mkBFVWitM0 : MKBFVRefreshMsg mkBFVWitP :=
  ⟨9, Negacyclic.ofCoeffs ![1, 2], by decide⟩

private def mkBFVWitM1 : MKBFVRefreshMsg mkBFVWitP :=
  ⟨9, Negacyclic.ofCoeffs ![1, 1], by decide⟩

private def mkCKKSWitP : MKCKKSFloodParams 2 1 0 where
  moduli := fun _ => 2 ^ 24
  moduli_pos := fun _ => by norm_num
  b := 6
  ksLen := 4
  q_le_gadget := fun _ => by norm_num
  secretBd := 1
  auxBd := 1
  freshErrBd := 1
  kskBd := 1
  freshMsgBd := 10
  maxErrBd := 100
  smudgeBd := 100000

private def mkCKKSWitM0 : MKCKKSRefreshMsg mkCKKSWitP 100000 :=
  ⟨⟨0, 10, 2⟩, Negacyclic.ofCoeffs ![0, 1], fun i => by fin_cases i <;> decide, by decide⟩

private def mkCKKSWitM1 : MKCKKSRefreshMsg mkCKKSWitP 100000 :=
  ⟨⟨0, 10, 2⟩, Negacyclic.ofCoeffs ![10, 1], fun i => by fin_cases i <;> decide, by decide⟩

-- Multi-key BGV collective refresh (`n = 2`, composite `q = 2 ^ 30`, `t = 3`, `C = {0}`):
-- non-vacuous `1`-query `IND-CPA^D` bound (`slack < 1`), refresh correctness, and `C = univ` `= 1`.
private example :
    let law := polyUniformPMF 2 1
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![0, 1]]
    let a : Fin 2 → Negacyclic (ZMod (2 ^ 30)) 2 :=
      ![Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![1, 3]]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let lct : MKBGVLeveledCt 2 2 0 mkBGVWitP.moduli :=
      ⟨⟨0, 5⟩, ⟨a, ∑ i, a i * castPoly (s i) +
        castPoly (BFV.plainLift mkBGVWitM0.msg + (3 : ℤ) • e)⟩⟩
    let A₁ : INDCPADAdversary (Option (MKBGVRefreshMsg mkBGVWitP 100000))
        (Option (MKBGVLeveledCt 2 2 0 mkBGVWitP.moduli))
        (MKLeveledPublicKey 2 2 0 5 mkBGVWitP.moduli {0}) MKBGVOp
        (Option (Σ ℓ : Fin 1, MKRefreshModQDecOut 2 2 (mkBGVWitP.moduli ℓ) (Negacyclic ℤ 2) {0})) :=
      fun _ => do
        let _ ← ProbOracleComp.query (.enc (some mkBGVWitM0) (some mkBGVWitM0))
        let _ ← ProbOracleComp.query (.dec 0)
        return true
    ¬ Nat.Prime (2 ^ 30) ∧ (2 ^ 21 : ℕ) ≠ 2 ^ 30 ∧
    (let ct' := mkRefreshCombine lct.ct
        (![Negacyclic.ofCoeffs ![5, 7], Negacyclic.ofCoeffs ![3, 2]] :
          Fin 2 → Negacyclic (ZMod (2 ^ 21)) 2)
        (fun i => mkRefreshShare0 3 lct.ct i (castPoly (s i)) e e)
        (fun i => refreshShare1 3 (![Negacyclic.ofCoeffs ![5, 7], Negacyclic.ofCoeffs ![3, 2]] i)
          (castPoly (s i)) e e)
     bgvDecrypt 3 ct' (fun i => mkPartial 3 ct' i (castPoly (s i)) e) = mkBGVWitM0.msg) ∧
    2 * (1 : ℝ≥0) * (((2 : ℝ≥0) * (3 * mkBGVWitP.maxErrBd : ℕ)) / (2 * 100000 + 1 : ℝ≥0)) < 1 ∧
    indCPADAdvantage (mkBGVRefreshScheme mkBGVWitP 100000 {0} law law law) A₁ ≤
      indCPADSimAdvantage (mkBGVRefreshScheme mkBGVWitP 100000 {0} law law law)
        (mkBGVRefreshIdealDec mkBGVWitP 100000 {0}) A₁ +
      2 * (1 : ℝ≥0) * (((2 : ℝ≥0) * (3 * mkBGVWitP.maxErrBd : ℕ)) / (2 * 100000 + 1 : ℝ≥0)) ∧
    indCPADAdvantage (mkBGVRefreshScheme mkBGVWitP 100000 Finset.univ law law law)
      (mkBGVRefreshFullCoalitionDistinguisher mkBGVWitP Finset.univ rfl mkBGVWitM0 mkBGVWitM1) =
        1 := by
  intro law s a e lct A₁
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have he : ∀ l : Fin 2, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hq₁ : DecQueryBounded A₁ 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost
      (INDCPADQuery.enc (some mkBGVWitM0) (some mkBGVWitM0))).bind fun _ =>
      (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
        OracleComp.IsCostBounded.pure true 0
  have hnotp : ¬ Nat.Prime (2 ^ 30) := fun hp =>
    absurd (hp.eq_one_or_self_of_dvd 2 (dvd_pow_self 2 (by decide))) (by decide)
  have hdec := (mkBGVRefresh_phase_and_noise_le (Q := 2 ^ 21) (B₁ := 1) (B_sm := 1) mkBGVWitP s
    (fun i => castPoly (s i)) ![Negacyclic.ofCoeffs ![5, 7], Negacyclic.ofCoeffs ![3, 2]]
    mkBGVWitM0 lct (fun _ _ => rfl) e (fun _ => e) (fun _ => e) (fun _ => e) (fun _ => e)
    (fun _ => add_sub_cancel_left (∑ i, a i * castPoly (s i)) _)
    (fun l => (he l).trans (by decide)) (fun _ _ l => (he l).trans (by decide))
    (fun _ l => (he l).trans (by decide)) (fun _ => he) (fun _ _ => he)
    (fun _ _ => by decide)).2.2
  have hsec := (indCPADAdvantage_mkBGVRefreshScheme_le mkBGVWitP {0} (fun _ _ => by decide)
    law law law (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw) A₁ hq₁).1
  exact ⟨hnotp, by decide, hdec, by norm_num [mkBGVWitP],
    by simpa only [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using hsec,
    indCPADAdvantage_mkBGVRefresh_fullCoalition_eq_one mkBGVWitP Finset.univ rfl law law law
      hlaw mkBGVWitM0 mkBGVWitM1 (by decide)⟩

-- Multi-key BFV collective refresh (`n = 2`, composite `q = 2 ^ 32`, `Q = 2 ^ 16`, `t = 3`):
-- depth-independent noise reset `9 -> 4`, `1`-query `IND-CPA^D` bound `< 1`, and `C = univ` `= 1`.
private example :
    let law := polyUniformPMF 2 1
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![0, 1]]
    let s' : Fin 2 → Negacyclic (ZMod (2 ^ 16)) 2 := fun i => castPoly (s i)
    let a : Fin 2 → Negacyclic (ZMod (2 ^ 32)) 2 :=
      ![Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![1, 3]]
    let a' : Fin 2 → Negacyclic (ZMod (2 ^ 16)) 2 :=
      ![Negacyclic.ofCoeffs ![5, 7], Negacyclic.ofCoeffs ![3, 2]]
    let u : Fin 2 → Negacyclic (ZMod 3) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![2, 0]]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let lct : MKCiphertext 2 2 (2 ^ 32) :=
      ⟨a, ∑ i, a i * castPoly (s i) + castPoly ((BFV.delta (2 ^ 32) 3 : ℤ) •
        BFV.plainLift mkBFVWitM0.msg + e)⟩
    let A₁ : INDCPADAdversary (Option (MKBFVRefreshMsg mkBFVWitP))
        (Option (ℕ × MKCiphertext 2 2 (2 ^ 32))) (MKBFVPublicKey 2 2 (2 ^ 32) 4 {0}) MKBFVOp
        (Option (MKRefreshModQDecOut 2 2 (2 ^ 32) (Negacyclic (ZMod 3) 2) {0})) :=
      fun _ => do
        let _ ← ProbOracleComp.query (.enc (some mkBFVWitM0) (some mkBFVWitM0))
        let _ ← ProbOracleComp.query (.dec 0)
        return true
    ¬ Nat.Prime (2 ^ 32) ∧
    bfvRefreshNoiseBound 3 (2 ^ 16) 2 1 = 4 ∧ bfvRefreshNoiseBound 3 (2 ^ 16) 2 1 < 9 ∧
    (let ct' := mkBfvRefreshCombine 3 lct a'
        (fun i => mkBfvRefreshShare0 3 lct i (castPoly (s i)) (u i) e)
        (fun i => bfvRefreshShare1 3 (a' i) (s' i) (u i) e)
     bfvDecrypt 3 ct' (fun i => mkPartial 1 ct' i (s' i) e) = mkBFVWitM0.msg) ∧
    2 * (1 : ℝ≥0) * (((2 : ℝ≥0) * (mkBFVWitP.maxErrBd + 2 ^ 32 % 3 : ℕ)) /
      (2 * mkBFVWitP.smudgeBd + 1 : ℝ≥0)) < 1 ∧
    indCPADAdvantage (mkBFVRefreshScheme mkBFVWitP {0} law law law) A₁ ≤
      indCPADSimAdvantage (mkBFVRefreshScheme mkBFVWitP {0} law law law)
        (mkBFVRefreshIdealDec mkBFVWitP {0}) A₁ +
      2 * (1 : ℝ≥0) * (((2 : ℝ≥0) * (mkBFVWitP.maxErrBd + 2 ^ 32 % 3 : ℕ)) /
        (2 * mkBFVWitP.smudgeBd + 1 : ℝ≥0)) ∧
    indCPADAdvantage (mkBFVRefreshScheme mkBFVWitP Finset.univ law law law)
      (mkBFVRefreshFullCoalitionDistinguisher mkBFVWitP Finset.univ rfl mkBFVWitM0 mkBFVWitM1) =
        1 := by
  intro law s s' a a' u e lct A₁
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have he : ∀ l : Fin 2, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hq₁ : DecQueryBounded A₁ 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost
      (INDCPADQuery.enc (some mkBFVWitM0) (some mkBFVWitM0))).bind fun _ =>
      (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
        OracleComp.IsCostBounded.pure true 0
  have hnotp : ¬ Nat.Prime (2 ^ 32) := fun hp =>
    absurd (hp.eq_one_or_self_of_dvd 2 (dvd_pow_self 2 (by decide))) (by decide)
  have hdec := (mkBFVRefresh_noiseReset_decrypt_eq (Q := 2 ^ 16) (B₁ := 1) (B_sm := 1) mkBFVWitP s
    s' a' mkBFVWitM0 lct e u (fun _ => e) (fun _ => e) (fun _ => e)
    (fun _ => add_sub_cancel_left (∑ i, a i * castPoly (s i)) _)
    (fun _ l => (he l).trans (by decide)) (fun _ _ l => (he l).trans (by decide))
    (fun _ _ => he) (fun _ _ => he) (fun _ _ => by decide)).2
  have hsec := indCPADAdvantage_mkBFVRefreshScheme_le mkBFVWitP {0} (fun _ _ => by decide)
    law law law (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw) A₁ hq₁
  exact ⟨hnotp, by decide, by decide, hdec, by norm_num [mkBFVWitP],
    by simpa only [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using hsec,
    indCPADAdvantage_mkBFVRefresh_fullCoalition_eq_one mkBFVWitP Finset.univ rfl law law law
      hlaw mkBFVWitM0 mkBFVWitM1 (by decide)⟩

-- Multi-key CKKS collective refresh (`n = 2`, composite `q = 2 ^ 24`, `C = {0}`):
-- slot-error control, `1`-query `IND-CPA^D` bound `< 1`, and `C = univ` separation `= 1`.
private example :
    let law := polyUniformPMF 2 1
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![0, 1]]
    let a : Fin 2 → Negacyclic (ZMod (2 ^ 24)) 2 :=
      ![Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![1, 3]]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let lct : MKLeveledCt 2 2 0 mkCKKSWitP.moduli :=
      ⟨⟨0, 10, 2⟩, ⟨a, ∑ i, a i * castPoly (s i) + castPoly (mkCKKSWitM0.poly + e)⟩⟩
    let A₁ : INDCPADAdversary (Option (MKCKKSRefreshMsg mkCKKSWitP 100000))
        (Option (MKLeveledCt 2 2 0 mkCKKSWitP.moduli))
        (MKLeveledPublicKey 2 2 0 4 mkCKKSWitP.moduli {0}) MKCKKSOp
        (Option (Σ ℓ : Fin 1,
          MKRefreshModQDecOut 2 2 (mkCKKSWitP.moduli ℓ) (Negacyclic ℤ 2) {0})) := fun _ => do
      let _ ← ProbOracleComp.query (.enc (some mkCKKSWitM0) (some mkCKKSWitM0))
      let _ ← ProbOracleComp.query (.dec 0)
      return true
    ¬ Nat.Prime (2 ^ 24) ∧
    (∃ v' : Negacyclic ℤ 2,
      (mkRefreshCombine lct.ct
        (![Negacyclic.ofCoeffs ![5, 7], Negacyclic.ofCoeffs ![3, 2]] :
          Fin 2 → Negacyclic (ZMod (2 ^ 24)) 2)
        (fun i => mkRefreshShare0 1 lct.ct i (castPoly (s i)) e e)
        (fun i => refreshShare1 1 (![Negacyclic.ofCoeffs ![5, 7], Negacyclic.ofCoeffs ![3, 2]] i)
          (castPoly (s i)) e e)).phase (fun i => castPoly (s i)) = castPoly v' ∧
      (∀ p, |v'.coeffs p| ≤ refreshNoiseBound 1 2 12 100000 1) ∧
      ‖CKKS.embedInt (pow_ne_zero 1 two_ne_zero) v' ⟨0, by decide⟩ -
        CKKS.embedInt (pow_ne_zero 1 two_ne_zero) (mkCKKSWitM0.poly + e) ⟨0, by decide⟩‖ ≤
        400004) ∧
    2 * (1 : ℝ≥0) * (((2 ^ 1 : ℝ≥0) * mkCKKSWitP.maxErrBd) / (2 * 100000 + 1 : ℝ≥0)) < 1 ∧
    indCPADAdvantage (mkCKKSRefreshScheme mkCKKSWitP 100000 {0} law law law) A₁ ≤
      indCPADSimAdvantage (mkCKKSRefreshScheme mkCKKSWitP 100000 {0} law law law)
        (mkCKKSRefreshIdealDec mkCKKSWitP 100000 {0}) A₁ +
      2 * (1 : ℝ≥0) * (((2 ^ 1 : ℝ≥0) * mkCKKSWitP.maxErrBd) / (2 * 100000 + 1 : ℝ≥0)) ∧
    indCPADAdvantage (mkCKKSRefreshScheme mkCKKSWitP 100000 Finset.univ law law law)
      (mkCKKSRefreshFullCoalitionDistinguisher mkCKKSWitP Finset.univ rfl 0 5
        mkCKKSWitM0 mkCKKSWitM1) = 1 := by
  intro law s a e lct A₁
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have he : ∀ l : Fin 2, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hq₁ : DecQueryBounded A₁ 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost
      (INDCPADQuery.enc (some mkCKKSWitM0) (some mkCKKSWitM0))).bind fun _ =>
      (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
        OracleComp.IsCostBounded.pure true 0
  obtain ⟨v', hph', hbd', hsl'⟩ := mkCKKSRefresh_slot_error_le (Q := 2 ^ 24) (B₁ := 1) mkCKKSWitP s
    (fun i => castPoly (s i)) ![Negacyclic.ofCoeffs ![5, 7], Negacyclic.ofCoeffs ![3, 2]]
    mkCKKSWitM0 lct (fun _ => rfl) e (fun _ => e) (fun _ => e) (fun _ => e) ⟨0, by decide⟩
    (CKKS.embedInt (pow_ne_zero 1 two_ne_zero) (mkCKKSWitM0.poly + e) ⟨0, by decide⟩) 0
    (fun _ => add_sub_cancel_left (∑ i, a i * castPoly (s i)) _)
    (fun l => (he l).trans (by decide)) (fun _ _ l => (he l).trans (by decide))
    (fun _ _ l => (he l).trans (by decide)) (fun _ _ => he) (by simp)
  exact ⟨fun hp => absurd (hp.eq_one_or_self_of_dvd 2 (dvd_pow_self 2 (by decide))) (by decide),
    ⟨v', hph', hbd', hsl'.trans_eq (by norm_num [mkCKKSWitP])⟩, by norm_num [mkCKKSWitP],
    by simpa only [Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      indCPADAdvantage_mkCKKSRefreshScheme_le mkCKKSWitP {0} (fun _ => by decide) law law law
        (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw) A₁ hq₁,
    indCPADAdvantage_mkCKKSRefresh_fullCoalition_eq_one mkCKKSWitP Finset.univ rfl law law law
      hlaw 0 5 mkCKKSWitM0 mkCKKSWitM1 (by decide) (by decide)⟩

-- Boundary regimes (`d = 0`, `q = 1`, `n = 0`) and `t = 3` BFV admissibility rejection at `q = 1`.
private example :
    let P_q1 : MKBFVFloodParams 2 2 3 1 :=
      ⟨by norm_num, by decide, 1, 1, by norm_num, 0, 0, 0, 0, 0, 0⟩
    let P_d0 : MKBGVFloodParams 2 0 3 0 :=
      ⟨fun _ => 2 ^ 30, by decide, fun _ => by norm_num, fun ℓ => ℓ.elim0, fun _ => by decide,
        6, 5, fun _ => by norm_num, 0, 0, 0, 0, 0, 0⟩
    let P_n0 : MKBFVFloodParams 0 2 3 (2 ^ 30) :=
      ⟨by norm_num, by decide, 6, 5, by norm_num, 0, 0, 1, 0, 1, 0⟩
    let gm0 : MKBGVRefreshMsg P_d0 0 := ⟨⟨0, 0⟩, 0, by decide⟩
    let bm0 : MKBFVRefreshMsg P_n0 := ⟨1, Negacyclic.ofCoeffs ![0, 0], by decide⟩
    let bm1 : MKBFVRefreshMsg P_n0 := ⟨1, Negacyclic.ofCoeffs ![1, 0], by decide⟩
    let law0 := polyUniformPMF 0 1
    let law2 := polyUniformPMF 2 1
    mkBFVRefreshAdmissible P_q1 0 = false ∧
    (∀ (s : Fin 2 → Negacyclic ℤ 0) (s' a' : Fin 2 → Negacyclic (ZMod (2 ^ 30)) 0)
        (lct : MKBGVLeveledCt 2 0 0 P_d0.moduli) (u e₀ e₁ e_sm : Fin 2 → Negacyclic ℤ 0),
      let ct' := mkRefreshCombine lct.ct a'
        (fun i => mkRefreshShare0 3 lct.ct i (castPoly (s i)) (u i) (e₀ i))
        (fun i => refreshShare1 3 (a' i) (s' i) (u i) (e₁ i))
      bgvDecrypt 3 ct' (fun i => mkPartial 3 ct' i (s' i) (e_sm i)) = gm0.msg) ∧
    (∀ (A : INDCPADAdversary (Option (MKBFVRefreshMsg P_q1))
          (Option (ℕ × MKCiphertext 2 2 1)) (MKBFVPublicKey 2 2 1 1 {0}) MKBFVOp
          (Option (MKRefreshModQDecOut 2 2 1 (Negacyclic (ZMod 3) 2) {0}))),
      DecQueryBounded A 0 →
      indCPADAdvantage (mkBFVRefreshScheme P_q1 {0} law2 law2 law2) A ≤
        indCPADSimAdvantage (mkBFVRefreshScheme P_q1 {0} law2 law2 law2)
          (mkBFVRefreshIdealDec P_q1 {0}) A) ∧
    indCPADAdvantage (mkBFVRefreshScheme P_n0 Finset.univ law2 law2 law2)
      (mkBFVRefreshFullCoalitionDistinguisher P_n0 Finset.univ rfl bm0 bm1) = 1 ∧
    (∀ (A : INDCPADAdversary (Option (MKBGVRefreshMsg P_d0 0))
          (Option (MKBGVLeveledCt 2 0 0 P_d0.moduli))
          (MKLeveledPublicKey 2 0 0 5 P_d0.moduli {0}) MKBGVOp
          (Option (Σ ℓ : Fin 1, MKRefreshModQDecOut 2 0 (P_d0.moduli ℓ) (Negacyclic ℤ 0) {0}))),
      DecQueryBounded A 1 →
      indCPADAdvantage (mkBGVRefreshScheme P_d0 0 {0} law0 law0 law0) A ≤
        indCPADSimAdvantage (mkBGVRefreshScheme P_d0 0 {0} law0 law0 law0)
          (mkBGVRefreshIdealDec P_d0 0 {0}) A) := by
  intro P_q1 P_d0 P_n0 gm0 bm0 bm1 law0 law2
  have hlaw2 : ∀ p ∈ law2.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  refine ⟨by decide, fun s s' a' lct u e₀ e₁ e_sm =>
    (mkBGVRefresh_phase_and_noise_le (Q := 2 ^ 30) (B₁ := 0) (B_sm := 0) P_d0 s s' a' gm0 lct
      (fun h _ => absurd rfl h) 0 u e₀ e₁ e_sm (fun _ => Negacyclic.ext (funext fun l => l.elim0))
      (fun l => l.elim0) (fun _ _ l => l.elim0) (fun _ l => l.elim0) (fun _ l => l.elim0)
      (fun _ _ l => l.elim0) (fun h _ => absurd rfl h)).2.2,
    fun A hA => (by
      simpa only [Nat.cast_zero, zero_mul, mul_zero, add_zero] using
        indCPADAdvantage_mkBFVRefreshScheme_le P_q1 {0} (fun _ h => absurd rfl h) law2 law2 law2
          (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
          (fun h => absurd rfl h) A hA),
    indCPADAdvantage_mkBFVRefresh_fullCoalition_eq_one P_n0 Finset.univ rfl law2 law2 law2
      hlaw2 bm0 bm1 (by decide),
    fun A hA => (by
      simpa only [Nat.cast_zero, zero_mul, zero_div, mul_zero, add_zero] using
        (indCPADAdvantage_mkBGVRefreshScheme_le P_d0 {0} (fun h _ => absurd rfl h) law0 law0 law0
          (fun _ _ _ l => l.elim0) (fun _ _ _ l => l.elim0) (fun _ _ _ l => l.elim0)
          (fun _ _ _ l => l.elim0) A hA).1)⟩

-- Trivial-modulus (`moduli = 1`, `C = Finset.univ`, `0`-bounds) and `t = 1` / `Q = 1` guards.
private example :
    let P_bgv1 : MKBGVFloodParams 1 2 1 0 :=
      ⟨fun _ => 1, by decide, fun _ => by norm_num, fun ℓ => ℓ.elim0, fun _ => by decide,
        1, 1, by norm_num, 0, 0, 0, 0, 0, 0⟩
    let P_ckks1 : MKCKKSFloodParams 1 1 0 :=
      ⟨fun _ => 1, fun _ => by norm_num, 1, 1, by norm_num, 0, 0, 0, 0, 0, 0, 0⟩
    let P_bfv1 : MKBFVFloodParams 1 2 1 1 :=
      ⟨by norm_num, by decide, 1, 1, by norm_num, 0, 0, 0, 0, 0, 0⟩
    let P_bfv_t1 : MKBFVFloodParams 1 2 1 (2 ^ 30) :=
      ⟨by norm_num, by decide, 2, 30, by norm_num, 0, 0, 0, 0, 0, 0⟩
    let law := polyUniformPMF 2 1
    let mt1 : MKBFVRefreshMsg P_bfv_t1 := ⟨0, 0, by decide⟩
    (∀ A, DecQueryBounded A 1 →
      indCPADAdvantage (mkBGVRefreshScheme P_bgv1 0 Finset.univ law law law) A ≤
        indCPADSimAdvantage (mkBGVRefreshScheme P_bgv1 0 Finset.univ law law law)
          (mkBGVRefreshIdealDec P_bgv1 0 Finset.univ) A) ∧
    (∀ A, DecQueryBounded A 1 →
      indCPADAdvantage (mkCKKSRefreshScheme P_ckks1 0 Finset.univ law law law) A ≤
        indCPADSimAdvantage (mkCKKSRefreshScheme P_ckks1 0 Finset.univ law law law)
          (mkCKKSRefreshIdealDec P_ckks1 0 Finset.univ) A) ∧
    (∀ A, DecQueryBounded A 1 →
      indCPADAdvantage (mkBFVRefreshScheme P_bfv1 Finset.univ law law law) A ≤
        indCPADSimAdvantage (mkBFVRefreshScheme P_bfv1 Finset.univ law law law)
          (mkBFVRefreshIdealDec P_bfv1 Finset.univ) A) ∧
    (∀ (s : Fin 1 → Negacyclic ℤ 2) (s' a' : Fin 1 → Negacyclic (ZMod (2 ^ 30)) 2)
        (lct : MKCiphertext 1 2 (2 ^ 30)) (u : Fin 1 → Negacyclic (ZMod 1) 2)
        (e₀ e₁ e_sm : Fin 1 → Negacyclic ℤ 2),
      (∀ i p, |(e₁ i).coeffs p| ≤ (0 : ℤ)) →
      let ct' := mkBfvRefreshCombine 1 lct a'
        (fun i => mkBfvRefreshShare0 1 lct i (castPoly (s i)) (u i) (e₀ i))
        (fun i => bfvRefreshShare1 1 (a' i) (s' i) (u i) (e₁ i))
      (∃ e' : Negacyclic ℤ 2,
        ct'.phase s' = castPoly ((BFV.delta (2 ^ 30) 1 : ℤ) • BFV.plainLift mt1.msg + e') ∧
        ∀ p, |e'.coeffs p| ≤ bfvRefreshNoiseBound 1 (2 ^ 30) 1 0) ∧
      bfvDecrypt 1 ct' (fun i => mkPartial 1 ct' i (s' i) (e_sm i)) = mt1.msg) := by
  intro P_bgv1 P_ckks1 P_bfv1 P_bfv_t1 law mt1
  refine ⟨fun A hA => by
      simpa only [P_bgv1, Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero] using
        (indCPADAdvantage_mkBGVRefreshScheme_le P_bgv1 Finset.univ
          (fun _ ⟨_, hℓ⟩ => absurd rfl hℓ) law law law
          (fun ⟨_, hℓ⟩ => absurd rfl hℓ) (fun ⟨_, hℓ⟩ => absurd rfl hℓ)
          (fun ⟨_, hℓ⟩ => absurd rfl hℓ) (fun ⟨_, hℓ⟩ => absurd rfl hℓ) A hA).1,
    fun A hA => by
      simpa only [P_ckks1, Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero] using
        indCPADAdvantage_mkCKKSRefreshScheme_le P_ckks1 Finset.univ
          (fun ⟨_, hℓ⟩ => absurd rfl hℓ) law law law
          (fun ⟨_, hℓ⟩ => absurd rfl hℓ) (fun ⟨_, hℓ⟩ => absurd rfl hℓ)
          (fun ⟨_, hℓ⟩ => absurd rfl hℓ) (fun ⟨_, hℓ⟩ => absurd rfl hℓ) A hA,
    fun A hA => by
      simpa only [P_bfv1, Nat.mod_self, Nat.cast_zero, zero_mul, mul_zero, zero_div,
        add_zero] using
        indCPADAdvantage_mkBFVRefreshScheme_le P_bfv1 Finset.univ (fun _ h => absurd rfl h)
          law law law (fun h => absurd rfl h) (fun h => absurd rfl h)
          (fun h => absurd rfl h) (fun h => absurd rfl h) A hA,
    fun s s' a' lct u e₀ e₁ e_sm he₁ =>
      mkBFVRefresh_noiseReset_decrypt_eq (Q := 2 ^ 30) (B₁ := 0) (B_sm := 0) P_bfv_t1 s s' a' mt1
        lct 0 u e₀ e₁ e_sm (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun _ => he₁) (fun h => absurd rfl h) (fun _ h => absurd rfl h)⟩

end MultiKeyBootstrapIndCPADTests

end CslibFrontierTests.Crypto.BFV
