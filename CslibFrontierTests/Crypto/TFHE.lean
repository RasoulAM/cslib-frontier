/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

meta import CslibFrontier.Crypto.Computational.RLWE.TFHE.Automorphic
meta import CslibFrontier.Crypto.Computational.RLWE.TFHE.WindowedAutomorphic
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.TFHEAutomorphic
import CslibFrontier.Crypto.Computational.RLWE.TFHE.Concrete
import CslibFrontier.Crypto.Computational.RLWE.TFHE.PBSmanyLUTNoise
import CslibFrontier.Crypto.Computational.RLWE.TFHE.PublicFuncKSNoise
import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixDivNoise
import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixMulNoise
meta import CslibFrontier.Crypto.Computational.RLWE.TFHE.SignedPBS
import CslibFrontier.Crypto.Computational.RLWE.TFHE.TreePBSNoise
import CslibFrontier.Crypto.Computational.RLWE.TFHE.VerticalPackingNative
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Witnesses for TFHE Blind Rotation and Programmable Bootstrapping

External-module tests and multi-premise non-vacuity witnesses for
`CslibFrontier.Crypto.Computational.RLWE.TFHE` (without `import all`):

1. **Concrete PBS phase witness at `d = 4`, `n = 2`, `q = 257`, `b_g = b_ks = 3`,
   `ℓ = ℓ_ks = 3`** (`257 ≤ 2 ^ 9`): exercises `coeffs_zero_negacyclicMonomial_mul_testPoly`,
   `phase_blindRotate` (`‖e_br‖_∞ ≤ 336`), `phase_sampleExtract`, `phase_lweKeySwitch`,
   `abs_lweKSNoise_le` (`|e_ks| ≤ 84`), and `pbs_correct_of_scaled` (`|e_out| ≤ 420`) with a
   non-constant negacyclic sign LUT, mixed binary secret `s_in = ![true, false]`, and nonzero
   input, RGSW, and LWE-KSK noise.
2. **Concrete end-to-end `pbs_decode_correct` witness at `d = 4`, `n = 2`, `p = 4`, `q = 2048`,
   `b_g = b_ks = 1`, `ℓ = ℓ_ks = 11`** (`2048 ≤ 2 ^ 11`, `2 * 4 * 220 < 2048`): exercises
   `ZMod.modulusSwitch 4` decoding after `pbs` on a noisy scaled input of `m = 6` (`e_in = 10`)
   with nonzero RGSW and LWE-KSK noise, recovering `outMsg = 3 : ZMod 4` (`-512 ≡ 3 * 512`).
3. **External defining-equation check**: exercises `blindRotate_eq`, `sampleExtract_mask`,
   `sampleExtract_body`, `lweKeySwitch_mask`, `lweKeySwitch_body`, `lweModSwitch_mask`,
   `lweModSwitch_body`, and `pbs_eq` without `import all`.
4. **Concrete noise-margin, boundary, and circular-security nonvacuity (`section Concrete`)**:
   exercises iterated `pbs_iter_correct`, `< 1` and `= 1` `pbsDecodeErrorGame` bounds,
   `ZMod.modulusSwitch_halfStep_ne_zero`, concrete odd-modulus `n = 0` (`adv = 1`) and
   zero-noise refutations `not_lweCircularSecure_zeroNoise` / `not_rlweCircularSecure_zeroNoise`,
   and hoisted-overhead finite-control transfers (`lweCt_controlWithin_of_moduleLWE`,
   `rlweTestPoly_controlWithin_of_moduleLWE`) sharing one overhead tuple across distinct secret
   laws alongside zero-dimension and zero-noise refutations without `import all`.
5. **Blind-rotation additive variance and Chebyshev PBS decoding bounds (`section
   BlindRotateVariance`)**: exercises `variance_rgswExtNoise_le`, `variance_blindRotateNoise_le`,
   `blindRotateNoise_chebyshev_coeff_le`,
   `succProbability_pbsDecodeErrorGame_le_of_blindRotateVariance` (`< 1 / 50` at `q = 2048`), and
   `succProbability_pbsDecodeErrorGame_le_of_variance` (`< 1` at `q = 65536`) under Rademacher
   (`±1`, variance `1`) RGSW errors.
6. **Materialized automorphic blind-rotation regression and boundary witnesses (`section
   Automorphic`)**: verifies compiled polynomial-time execution of `autBlindRotate` at
   `m = 2, 3, 4` (`d = 4, 8, 16`) and `autPBS` at `m = 3` (`d = 8`), plus a negative witness
   showing an even nonzero mask entry breaks the phase identity.
7. **Encrypted-accumulator `blindRotateAcc` / `blindRotateAccImpl` witnesses and compiled `#eval`
   regression checks (`n = 4, 8, 16`)**: verifies `blindRotateAcc_eq_blindRotateAccImpl`,
   encrypted-accumulator `phase_blindRotateAcc` with nonzero initial mask and noise, wrong-key and
   half-step initial-noise boundary refutations at `n = 16`, and linear-time compiled evaluation of
   `blindRotateAcc`, `blindRotate`, and `pbs` across `n = 4, 8, 16`.
8. **Materialized approximate-signed blind-rotation and PBS compiled `#eval` regression checks
   (`section SignedPBS`)**: verifies polynomial-time compiled evaluation of
   `approxSignedBlindRotate` (`n = 4, 8, 16`) and `approxSignedPBS` (`n = 8, 16`) under both
   approximate (`shift = 2, ℓ = 3`) and exact (`shift = 0, ℓ = 4`) signed gadgets at `q = 16384`,
   plus a wrong-key negative check at `n = 16`.
9. **Non-degenerate radix-`2 ^ w` division witnesses (`section RadixWitnesses`)**: exercises
   `tfheRadixDivMod_decode_correct` at `d = 12, q = 2 ^ 28 - 1, w = 2, k = 2` with distinct
   nonzero masks and non-cancelling errors (`13 / 3 = 4 rem 1`, `5 / 7 = 0 rem 5`,
   `12 / 4 = 3 rem 0`, and totalized `13 / 0 = 15 rem 13`).
10. **Shared Rademacher radix-noise decoding-error witnesses (`section RadixNoiseWitnesses`)**:
    shared `n = 2, d = 8, B = 2, k = 2, q = 2 ^ 31 - 1` Rademacher (`±1`, `B_err = 5, σ = 1`)
    witnesses giving `< 1` sub-Gaussian bounds (via `Real.exp_le_half_pow 18` from `ExpBounds`)
    and exact `= 1` shift failure — shifting `witRadixCinErrLaw` (carry-in error by `⌊q / 4⌋`)
    for `tfheRadixAdd` and unit-limb `a 0` for `tfheRadixSub`, `tfheRadixLt`, `tfheRadixMul`,
    `tfheRadixMax`, `tfheSignedAdd`, `tfheSignedLt`, and `tfheRadixDivMod` (covering both
    `b_val ≠ 0` and totalized `b_val = 0`).
11. **Parameter-guard regression witnesses (`section SoundnessGuardWitnesses`)**: exercises
    `TreePFKSKey` divisibility (`B ∣ d`) with dead-zone-free `treeBlockPoly` / `treeLeafLUT`,
    `treePBS_decode_correct`, and `treePBSFailureGame`; `lwePackPubFuncKS` (`p ≤ d`) and
    `slotBasisPoly` / `lwePackSlotsPubFuncKS` (`IsPrimitiveRoot ζ (2 * 2 ^ m)` excluding
    `t ∣ 2 ^ m`); and `pbsManyLUTLinCombDecodeErrorGame` (`[NeZero p]`) with `= 0` / `= 1`
    active separation and `p = 1` / `w = 0` boundaries.
12. **Native WoP-PBS and vertical-packing residue witnesses (`section NativeWoPPBSWitnesses`)**:
    shared `q = 17` active fixtures for `wopPBSResidues` and `wopPBSVerticalResidues` (plus
    `extractBitsResidues` and `circuitBootstrapResidues`) and shared even-`q = 6` separation
    counterexamples backing `Odd q` across `extractBitStepResidues_eq`, `extractBitsResidues_eq`,
    `wopPBSResidues_eq`, and `wopPBSVerticalResidues_eq`.
13. **Public-key automorphic and windowed-automorphic TFHE witnesses (`section
    PublicKeyTFHEAutomorphicTests`)**: non-vacuous PPT parameter family (`m κ ≥ 2, n = w = 2`),
    active deterministic `tfhePK_autPBS_decode_correct` and `tfhePK_windowedAutPBS_decode_correct`
    witnesses (`m = 3, d = 8, n = w = 2, p = 4, q = 2 ^ 20`), Rademacher sub-Gaussian `< 1` and
    half-modulus `= 1` witnesses for both PBS decryption-error games, and `p = 1, n = 0, m = 0,
    w = 0, ℓ_ak = 0` boundaries.
-/

set_option linter.privateModule false

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE Cslib.Crypto.RLWE.TFHE
open Turing.MultiTapeTM
open scoped _root_.Matrix

private def signLUT257 : ZMod (2 * 4) → ZMod 257 :=
  fun k => if k.val < 4 then (64 : ZMod 257) else (-64 : ZMod 257)

private theorem signLUT257_negacyclic : IsNegacyclicLUT 4 257 signLUT257 := by
  intro k
  fin_cases k <;> decide

private def signLUT2048 : ZMod (2 * 4) → ZMod 2048 :=
  fun k => if k.val < 4 then (512 : ZMod 2048) else (-512 : ZMod 2048)

private theorem signLUT2048_negacyclic : IsNegacyclicLUT 4 2048 signLUT2048 := by
  intro k
  fin_cases k <;> decide

/-- Concrete multi-premise non-vacuity witness at `d = 4`, `n = 2`, `q = 257`, `b_g = b_ks = 3`,
`ℓ = ℓ_ks = 3`, `B_rgsw = B_lweks = 1`, exercising test-polynomial lookup, blind rotation
(`‖e_br‖_∞ ≤ 336`), sample extraction, LWE key-switching (`|e_ks| ≤ 84`), and
`pbs_correct_of_scaled` (`|e_out| ≤ 420`) with mixed secret `s_in = ![true, false]` and nonzero
input, RGSW, and LWE-KSK noise. -/
example
    (bkA₀ bkA₁ : Fin 2 → Fin 3 → Negacyclic (ZMod 257) 4)
    (kskA : Fin 4 → Fin 3 → Fin 2 → ZMod 257)
    (a_in : Fin 2 → ZMod 257) (a_br : Fin 2 → ZMod 8) (b_br : ZMod 8) :
    let S : Negacyclic (ZMod 257) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s_in : Fin 2 → Bool := ![true, false]
    let e₀ : Fin 2 → Fin 3 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let e₁ : Fin 2 → Fin 3 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let bk : Fin 2 → RGSWCiphertext 4 257 3 := fun i =>
      rgswEncrypt 3 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
    let e_ksk : Fin 4 → Fin 3 → ℤ := fun _ _ => 1
    let ksk : LWEKeySwitchKey 4 2 257 3 := ⟨fun j r =>
      ⟨kskA j r, kskA j r ⬝ᵥ binarySecret 257 s_in +
        (2 ^ (r.val * 3) : ZMod 257) * S.coeffs j + (e_ksk j r : ZMod 257)⟩⟩
    let m : ZMod 8 := 6
    let ct_in : LWECiphertext 2 257 :=
      ⟨a_in, a_in ⬝ᵥ binarySecret 257 s_in + (((m.val : ℤ) * (257 / 8 : ℕ) + 3 : ℤ) : ZMod 257)⟩
    let br_ct := blindRotate 3 bk a_br b_br (testPoly signLUT257)
    let ext_ct := sampleExtract br_ct
    (∀ x : ZMod 8, (negacyclicMonomial (2 * 4 - x.val) * testPoly signLUT257).coeffs 0 =
      signLUT257 x) ∧
    (∃ e_br : Negacyclic ℤ 4,
      br_ct.phase S =
        negacyclicMonomial (2 * 4 - (b_br - a_br ⬝ᵥ binarySecret 8 s_in).val) *
          testPoly signLUT257 + castPoly e_br ∧
      ∀ i : Fin 4, |e_br.coeffs i| ≤ 336) ∧
    (ext_ct.phase S.coeffs = (br_ct.phase S).coeffs 0) ∧
    ((lweKeySwitch 3 ksk ext_ct).phase (binarySecret 257 s_in) =
        ext_ct.phase S.coeffs - (lweKSNoise 3 ext_ct.mask e_ksk : ZMod 257) ∧
      |lweKSNoise 3 ext_ct.mask e_ksk| ≤ 84) ∧
    (∃ e_out : ℤ,
      (pbs 3 3 bk ksk signLUT257 ct_in).phase (binarySecret 257 s_in) =
        (-64 : ZMod 257) + (e_out : ZMod 257) ∧
      |e_out| ≤ 420) := by
  intro S s_in e₀ e₁ bk e_ksk ksk m ct_in br_ct ext_ct
  have hbk : IsBootstrappingKey 3 S s_in bk e₀ e₁ := fun i =>
    isRGSW_rgswEncrypt 3 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
  have he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have hksk : IsLWEKeySwitchKey 3 (binarySecret 257 s_in) S.coeffs ksk e_ksk := fun j r => by
    simp only [ksk, LWECiphertext.phase]; ring
  have he_ksk : ∀ j r, |e_ksk j r| ≤ (1 : ℕ) := fun _ _ => by decide
  have hct : ct_in.phase (binarySecret 257 s_in) =
      (((m.val : ℤ) * (257 / 8 : ℕ) + 3 : ℤ) : ZMod 257) := by
    simp only [ct_in, LWECiphertext.phase]; ring
  have hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ ((2 * 4 : ℚ) / 257 * |(3 : ℚ)| +
          (m.val : ℚ) * ((257 % (2 * 4) : ℕ) : ℚ) / 257) +
        (1 + (BitString.weight s_in : ℚ)) / 2 →
      signLUT257 (m + (δ : ZMod (2 * 4))) = signLUT257 m := by
    intro δ hδ
    have hm_val : (m.val : ℚ) = 6 := by decide
    have hwt : (BitString.weight s_in : ℚ) = 1 := by decide
    rw [hm_val, hwt] at hδ
    have hδ_lt : |(δ : ℚ)| < (2 : ℤ) := by norm_num at hδ ⊢; linarith
    rcases abs_lt.mp hδ_lt with ⟨h1, h2⟩
    have h1z : (-2 : ℤ) < δ := by exact_mod_cast h1
    have h2z : δ < (2 : ℤ) := by exact_mod_cast h2
    have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  refine ⟨fun x => coeffs_zero_negacyclicMonomial_mul_testPoly signLUT257 signLUT257_negacyclic x,
    ?_, phase_sampleExtract S br_ct, ?_, ?_⟩
  · obtain ⟨e_br, hbr_ph, hbr_bd⟩ :=
      phase_blindRotate 3 1 (by decide) S s_in bk e₀ e₁ hbk he₀ he₁ a_br b_br
        (testPoly signLUT257)
    exact ⟨e_br, hbr_ph, fun i => (hbr_bd i).trans (by decide)⟩
  · exact ⟨phase_lweKeySwitch 3 (by decide) (binarySecret 257 s_in) S.coeffs ksk e_ksk hksk ext_ct,
      (abs_lweKSNoise_le 3 1 ext_ct.mask e_ksk he_ksk).trans (by decide)⟩
  · have hfm : signLUT257 m = (-64 : ZMod 257) := by decide
    have hpbs := pbs_correct_of_scaled 3 3 1 1 (by decide) (by decide) S s_in bk e₀ e₁ hbk he₀ he₁
      ksk e_ksk hksk he_ksk signLUT257 signLUT257_negacyclic ct_in m 3 hct hflat
    simpa only [hfm, show ((pbsNoiseBound 2 4 3 3 1 3 3 1 : ℕ) : ℤ) = 420 by decide] using hpbs

/-- Concrete non-vacuity witness for `pbs_decode_correct` at `d = 4`, `n = 2`, `p = 4`, `q = 2048`,
`b_g = b_ks = 1`, `ℓ = ℓ_ks = 11`, `B_rgsw = B_lweks = 1` (`pbsNoiseBound = 220`,
`2 * 4 * 220 = 1760 < 2048`): decodes `pbs` on a noisy input of `m = 6` (`e_in = 10`) to
`outMsg = 3 : ZMod 4` via `ZMod.modulusSwitch 4`. -/
example
    (bkA₀ bkA₁ : Fin 2 → Fin 11 → Negacyclic (ZMod 2048) 4)
    (kskA : Fin 4 → Fin 11 → Fin 2 → ZMod 2048) (a_in : Fin 2 → ZMod 2048) :
    let S : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s_in : Fin 2 → Bool := ![true, false]
    let e₀ : Fin 2 → Fin 11 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let e₁ : Fin 2 → Fin 11 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let bk : Fin 2 → RGSWCiphertext 4 2048 11 := fun i =>
      rgswEncrypt 1 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
    let e_ksk : Fin 4 → Fin 11 → ℤ := fun _ _ => 1
    let ksk : LWEKeySwitchKey 4 2 2048 11 := ⟨fun j r =>
      ⟨kskA j r, kskA j r ⬝ᵥ binarySecret 2048 s_in +
        (2 ^ (r.val * 1) : ZMod 2048) * S.coeffs j + (e_ksk j r : ZMod 2048)⟩⟩
    let m : ZMod 8 := 6
    let ct_in : LWECiphertext 2 2048 :=
      ⟨a_in, a_in ⬝ᵥ binarySecret 2048 s_in + (((m.val : ℤ) * (2048 / 8 : ℕ) + 10 : ℤ) : ZMod 2048)⟩
    ZMod.modulusSwitch 4 ((pbs 1 1 bk ksk signLUT2048 ct_in).phase (binarySecret 2048 s_in)) =
      (3 : ZMod 4) := by
  intro S s_in e₀ e₁ bk e_ksk ksk m ct_in
  have hbk : IsBootstrappingKey 1 S s_in bk e₀ e₁ := fun i =>
    isRGSW_rgswEncrypt 1 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
  have he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have hksk : IsLWEKeySwitchKey 1 (binarySecret 2048 s_in) S.coeffs ksk e_ksk := fun j r => by
    simp only [ksk, LWECiphertext.phase]; ring
  have he_ksk : ∀ j r, |e_ksk j r| ≤ (1 : ℕ) := fun _ _ => by decide
  have hct : ct_in.phase (binarySecret 2048 s_in) =
      (((m.val : ℤ) * (2048 / 8 : ℕ) + 10 : ℤ) : ZMod 2048) := by
    simp only [ct_in, LWECiphertext.phase]; ring
  have htol : |(2 * 4 : ℚ) / 2048 * (((m.val : ℤ) * (2048 / 8 : ℕ) + 10 : ℤ) : ℚ) -
      (m.val : ℚ)| ≤ 1 / 8 := by
    have hm_val : (m.val : ℚ) = 6 := by decide
    push_cast
    rw [hm_val]
    norm_num
  have hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ 1 / 8 + (1 + (BitString.weight s_in : ℚ)) / 2 →
      signLUT2048 (m + (δ : ZMod (2 * 4))) = signLUT2048 m := by
    intro δ hδ
    have hwt : (BitString.weight s_in : ℚ) = 1 := by decide
    rw [hwt] at hδ
    have hδ_lt : |(δ : ℚ)| < (2 : ℤ) := by norm_num at hδ ⊢; linarith
    rcases abs_lt.mp hδ_lt with ⟨h1, h2⟩
    have h1z : (-2 : ℤ) < δ := by exact_mod_cast h1
    have h2z : δ < (2 : ℤ) := by exact_mod_cast h2
    have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  exact pbs_decode_correct 1 1 1 1 (by decide) (by decide) S s_in bk e₀ e₁ hbk he₀ he₁
    ksk e_ksk hksk he_ksk signLUT2048 signLUT2048_negacyclic ct_in m
    ((m.val : ℤ) * (2048 / 8 : ℕ) + 10) (1 / 8) (3 : ZMod 4) hct htol hflat
    (by decide) (by decide)

/-- Exercise defining equation lemmas (`blindRotate_eq`, `sampleExtract_mask`,
`sampleExtract_body`, `lweKeySwitch_mask`, `lweKeySwitch_body`, `lweModSwitch_mask`,
`lweModSwitch_body`, `pbs_eq`) from an external module without `import all`. -/
example {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (lwe_d : LWECiphertext d q)
    (lwe_n : LWECiphertext n q) (j : Fin d) (i : Fin n) :
    (blindRotate b_g bk a b tv =
      Fin.foldl n
        (fun acc r => rgswCMux b_g ℓ (bk r) acc (acc.mulConst (negacyclicMonomial (a r).val)))
        ⟨0, negacyclicMonomial (2 * d - b.val) * tv⟩) ∧
    (sampleExtract ct).body = ct.body.coeffs 0 ∧
    (sampleExtract ct).mask j =
      (if hj : j.val = 0 then ct.mask.coeffs 0
        else -ct.mask.coeffs ⟨d - j.val, by have := j.isLt; omega⟩) ∧
    (lweKeySwitch b_ks ksk lwe_d).body =
      lwe_d.body - ∑ r : Fin d, ∑ s : Fin ℓ_ks,
        (Radix.digit (2 ^ b_ks) (lwe_d.mask r).val s.val : ZMod q) * (ksk.entries r s).body ∧
    (lweKeySwitch b_ks ksk lwe_d).mask =
      -∑ r : Fin d, ∑ s : Fin ℓ_ks,
        (Radix.digit (2 ^ b_ks) (lwe_d.mask r).val s.val : ZMod q) • (ksk.entries r s).mask ∧
    (lweModSwitch (2 * d) lwe_n).mask i = ZMod.modulusSwitch (2 * d) (lwe_n.mask i) ∧
    (lweModSwitch (2 * d) lwe_n).body = ZMod.modulusSwitch (2 * d) lwe_n.body ∧
    pbs b_g b_ks bk ksk f lwe_n =
      lweKeySwitch b_ks ksk (sampleExtract (blindRotate b_g bk (lweModSwitch (2 * d) lwe_n).mask
        (lweModSwitch (2 * d) lwe_n).body (testPoly f))) := by
  exact ⟨blindRotate_eq .., sampleExtract_body ct, sampleExtract_mask ct j,
    lweKeySwitch_body .., lweKeySwitch_mask .., lweModSwitch_mask .., lweModSwitch_body ..,
    pbs_eq ..⟩

private def signLUT16 : ZMod (2 * 4) → ZMod 16 :=
  fun k => if k.val < 4 then (4 : ZMod 16) else (12 : ZMod 16)

private theorem signLUT16_negacyclic : IsNegacyclicLUT 4 16 signLUT16 := by
  intro k
  fin_cases k <;> decide

/-- Encrypted-accumulator positive witness for `blindRotateAcc`, `blindRotateAccImpl`,
`blindRotateAcc_eq`, `blindRotateAcc_eq_blindRotateAccImpl`, and `phase_blindRotateAcc` at
`d = 4`, `n = 2`, `q = 257`, `b_g = 3`, `ℓ = 3`, `B_init = 2`, `B_rgsw = 1` (`‖e_br‖_∞ ≤ 338`). -/
example
    (bkA₀ bkA₁ : Fin 2 → Fin 3 → Negacyclic (ZMod 257) 4)
    (a_init : Negacyclic (ZMod 257) 4) (a_br : Fin 2 → ZMod 8) (b_br : ZMod 8) :
    let S : Negacyclic (ZMod 257) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s_in : Fin 2 → Bool := ![true, false]
    let e₀ : Fin 2 → Fin 3 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let e₁ : Fin 2 → Fin 3 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let bk : Fin 2 → RGSWCiphertext 4 257 3 := fun i =>
      rgswEncrypt 3 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
    let e_init : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![2, -1, 0, 2]
    let acc₀ : Ciphertext 4 257 := ⟨a_init, a_init * S + testPoly signLUT257 + castPoly e_init⟩
    blindRotateAccImpl 3 bk a_br b_br acc₀ =
      Fin.foldl 2
        (fun acc r => rgswCMux 3 3 (bk r) acc (acc.mulConst (negacyclicMonomial (a_br r).val)))
        (acc₀.mulConst (negacyclicMonomial (2 * 4 - b_br.val))) ∧
    ∃ e_br : Negacyclic ℤ 4,
      (blindRotateAccImpl 3 bk a_br b_br acc₀).phase S =
        negacyclicMonomial (2 * 4 - (b_br - a_br ⬝ᵥ binarySecret 8 s_in).val) *
          testPoly signLUT257 + castPoly e_br ∧
      ∀ i : Fin 4, |e_br.coeffs i| ≤ 338 := by
  intro S s_in e₀ e₁ bk e_init acc₀
  have himpl : blindRotateAccImpl 3 bk a_br b_br acc₀ = blindRotateAcc 3 bk a_br b_br acc₀ := by
    rw [← blindRotateAcc_eq_blindRotateAccImpl]
  have hbk : IsBootstrappingKey 3 S s_in bk e₀ e₁ := fun i =>
    isRGSW_rgswEncrypt 3 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
  have he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have hacc₀ : acc₀.phase S = testPoly signLUT257 + castPoly e_init := by
    simp only [acc₀, Ciphertext.phase]; ring
  have he_init : ∀ i : Fin 4, |e_init.coeffs i| ≤ (2 : ℕ) := fun i => by fin_cases i <;> decide
  obtain ⟨e_br, hph, hbd⟩ := phase_blindRotateAcc 3 1 2 (by decide) S s_in bk e₀ e₁ hbk he₀ he₁
    a_br b_br acc₀ (testPoly signLUT257) e_init hacc₀ he_init
  exact ⟨himpl.trans (blindRotateAcc_eq 3 bk a_br b_br acc₀), e_br, himpl ▸ hph,
    fun i => (hbd i).trans (by decide)⟩

/-- Positive vs boundary/negative witnesses for 16-step `blindRotateAccImpl` at `d = 4`, `q = 16`,
`p = 4`, `b_g = 2`, `ℓ = 2` (`n = 16`): within-margin initial noise (`e = -1`, `2 * 4 * 1 < 16`)
decodes to `3 : ZMod 4`, whereas wrong bootstrapping-key secret bits (`s_wrong = false`) and
half-step initial noise (`e = -2`, `2 * 4 * 2 = 16`) both fail to decode to `3 : ZMod 4`. -/
example
    (S : Negacyclic (ZMod 16) 4)
    (bkA₀ bkA₁ : Fin 16 → Fin 2 → Negacyclic (ZMod 16) 4)
    (a_init : Negacyclic (ZMod 16) 4) :
    let s_true : Fin 16 → Bool := fun i => decide (i.val = 0)
    let s_wrong : Fin 16 → Bool := fun _ => false
    let a_br : Fin 16 → ZMod 8 := fun i => if i.val = 0 then 4 else 0
    let bk_true : Fin 16 → RGSWCiphertext 4 16 2 := fun i =>
      rgswEncrypt 2 S (if s_true i then 1 else 0) (bkA₀ i) (bkA₁ i) 0 0
    let bk_wrong : Fin 16 → RGSWCiphertext 4 16 2 := fun i =>
      rgswEncrypt 2 S (if s_wrong i then 1 else 0) (bkA₀ i) (bkA₁ i) 0 0
    let mkAcc (c : ZMod 16) : Ciphertext 4 16 :=
      ⟨a_init, a_init * S + (testPoly signLUT16 + c • (1 : Negacyclic (ZMod 16) 4))⟩
    ZMod.modulusSwitch 4 (((blindRotateAccImpl 2 bk_true a_br 0 (mkAcc (-1))).phase S).coeffs 0) =
      (3 : ZMod 4) ∧
    ZMod.modulusSwitch 4 (((blindRotateAccImpl 2 bk_wrong a_br 0 (mkAcc 0)).phase S).coeffs 0) ≠
      (3 : ZMod 4) ∧
    ZMod.modulusSwitch 4 (((blindRotateAccImpl 2 bk_true a_br 0 (mkAcc (-2))).phase S).coeffs 0) ≠
      (3 : ZMod 4) := by
  intro s_true s_wrong a_br bk_true bk_wrong mkAcc
  have heval (s : Fin 16 → Bool) (bk : Fin 16 → RGSWCiphertext 4 16 2)
      (hbk : IsBootstrappingKey 2 S s bk 0 0) (c : ZMod 16) :
      ((blindRotateAccImpl 2 bk a_br 0 (mkAcc c)).phase S).coeffs 0 =
        (negacyclicMonomial (2 * 4 - (0 - a_br ⬝ᵥ binarySecret 8 s).val) *
          (testPoly signLUT16 + c • (1 : Negacyclic (ZMod 16) 4))).coeffs 0 := by
    rw [← blindRotateAcc_eq_blindRotateAccImpl]
    obtain ⟨e_br, hph, hbd⟩ := phase_blindRotateAcc 2 0 0 (by decide) S s bk 0 0 hbk
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) a_br 0 (mkAcc c)
      (testPoly signLUT16 + c • (1 : Negacyclic (ZMod 16) 4)) 0
      (by simp only [mkAcc, Ciphertext.phase, map_zero, add_zero]; ring) (fun _ => by simp)
    have he0 : e_br = 0 := Negacyclic.ext (funext fun i => abs_nonpos_iff.mp (by simpa using hbd i))
    simp only [hph, he0, map_zero, add_zero]
  have hbt : IsBootstrappingKey 2 S s_true bk_true 0 0 := fun i =>
    isRGSW_rgswEncrypt 2 S (if s_true i then 1 else 0) (bkA₀ i) (bkA₁ i) 0 0
  have hbw : IsBootstrappingKey 2 S s_wrong bk_wrong 0 0 := fun i =>
    isRGSW_rgswEncrypt 2 S (if s_wrong i then 1 else 0) (bkA₀ i) (bkA₁ i) 0 0
  have hdt : (0 - a_br ⬝ᵥ binarySecret 8 s_true : ZMod 8).val = 4 := by decide
  have hdw : (0 - a_br ⬝ᵥ binarySecret 8 s_wrong : ZMod 8).val = 0 := by decide
  rw [heval s_true bk_true hbt (-1), heval s_wrong bk_wrong hbw 0, heval s_true bk_true hbt (-2),
    hdt, hdw]
  simp only [mul_add, mul_smul_comm, mul_one, Negacyclic.coeffs_add, Pi.add_apply,
    Negacyclic.coeffs_smul, Pi.smul_apply, coeffs_negacyclicMonomial, Fin.val_zero, smul_eq_mul,
    ↓reduceIte]
  have hlut4 := coeffs_zero_negacyclicMonomial_mul_testPoly signLUT16 signLUT16_negacyclic 4
  have hlut0 := coeffs_zero_negacyclicMonomial_mul_testPoly signLUT16 signLUT16_negacyclic 0
  simp only [show (4 : ZMod 8).val = 4 from rfl, show (0 : ZMod 8).val = 0 from rfl] at hlut4 hlut0
  rw [hlut4, hlut0,
    show signLUT16 4 + -1 * (-1 : ZMod 16) ^ ((2 * 4 - 4) / 4) = ((13 : ℤ) : ZMod 16) by decide,
    show signLUT16 0 + 0 * (-1 : ZMod 16) ^ ((2 * 4 - 0) / 4) = ((4 : ℤ) : ZMod 16) by decide,
    show signLUT16 4 + -2 * (-1 : ZMod 16) ^ ((2 * 4 - 4) / 4) = ((14 : ℤ) : ZMod 16) by decide]
  have h13 := ZMod.modulusSwitchResidue_eq_val (q := 16) (p := 4) (by decide) (by decide) 13
  have h4 := ZMod.modulusSwitchResidue_eq_val (q := 16) (p := 4) (by decide) (by decide) 4
  have h14 := ZMod.modulusSwitchResidue_eq_val (q := 16) (p := 4) (by decide) (by decide) 14
  refine ⟨ZMod.val_injective 4 (h13.symm.trans (by decide)),
    fun h => absurd (h4.trans (congrArg ZMod.val h)) (by decide),
    fun h => absurd (h14.trans (congrArg ZMod.val h)) (by decide)⟩

section Concrete

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

private theorem signLUT2048_flat_of_lt {m : ZMod 8} (hm : m = 2 ∨ m = 6) {δ : ℤ}
    (hδ : |(δ : ℚ)| < (2 : ℤ)) : signLUT2048 (m + ↑δ) = signLUT2048 m := by
  rcases abs_lt.mp hδ with ⟨h1, h2⟩
  have h1z : (-2 : ℤ) < δ := by exact_mod_cast h1
  have h2z : δ < (2 : ℤ) := by exact_mod_cast h2
  have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
  rcases hm with rfl | rfl <;> rcases hcases with rfl | rfl | rfl <;> decide

/-- Concrete witness for 2-step `pbs_iter_correct` alternating `6 → 2 → 6` modulo `8` via
`-signLUT2048` with nonzero noise and depth-independent noise bound `|e₂| ≤ 220`. -/
example
    (bkA₀ bkA₁ : Fin 2 → Fin 11 → Negacyclic (ZMod 2048) 4)
    (kskA : Fin 4 → Fin 11 → Fin 2 → ZMod 2048) (a_in : Fin 2 → ZMod 2048) :
    let S : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s_in : Fin 2 → Bool := ![true, false]
    let e₀ : Fin 2 → Fin 11 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let e₁ : Fin 2 → Fin 11 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let bk : Fin 2 → RGSWCiphertext 4 2048 11 := fun i =>
      rgswEncrypt 1 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
    let e_ksk : Fin 4 → Fin 11 → ℤ := fun _ _ => 1
    let ksk : LWEKeySwitchKey 4 2 2048 11 := ⟨fun j r =>
      ⟨kskA j r, kskA j r ⬝ᵥ binarySecret 2048 s_in +
        (2 ^ (r.val * 1) : ZMod 2048) * S.coeffs j + (e_ksk j r : ZMod 2048)⟩⟩
    let ct_in : LWECiphertext 2 2048 :=
      ⟨a_in, a_in ⬝ᵥ binarySecret 2048 s_in +
        (((6 : ZMod 8).val : ℤ) * (2048 / 8 : ℕ) + 10 : ℤ)⟩
    let funs : ℕ → ZMod 8 → ZMod 2048 := fun _ k => -signLUT2048 k
    let msgs : ℕ → ZMod 8 := fun r => if r % 2 = 0 then 6 else 2
    ∃ e₂ : ℤ,
      (pbsIter 1 1 bk ksk funs 2 ct_in).phase (binarySecret 2048 s_in) =
        ↑(↑(msgs 2).val * ↑(2048 / 8) + e₂) ∧
      |e₂| ≤ ↑(pbsNoiseBound 2 4 1 11 1 1 11 1) := by
  intro S s_in e₀ e₁ bk e_ksk ksk ct_in funs msgs
  have hbk : IsBootstrappingKey 1 S s_in bk e₀ e₁ := fun i =>
    isRGSW_rgswEncrypt 1 S (if s_in i then 1 else 0) (bkA₀ i) (bkA₁ i) (e₀ i) (e₁ i)
  have he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (1 : ℕ) := fun _ _ i => by fin_cases i <;> decide
  have hksk : IsLWEKeySwitchKey 1 (binarySecret 2048 s_in) S.coeffs ksk e_ksk := fun j r => by
    simp only [ksk, LWECiphertext.phase]
    ring
  have heksk : ∀ j r, |e_ksk j r| ≤ (1 : ℕ) := fun _ _ => by decide
  have hph : ct_in.phase (binarySecret 2048 s_in) =
      ↑(↑(msgs 0).val * ↑(2048 / 8) + (10 : ℤ)) := by
    simp only [ct_in, msgs, LWECiphertext.phase]
    push_cast
    ring
  have hflut : ∀ r, IsNegacyclicLUT 4 2048 (funs r) := fun _ k => by
    have hneg := signLUT2048_negacyclic k
    simp only [funs, hneg]
  have hfnext : ∀ r, funs r (msgs r) = (↑(↑(msgs (r + 1)).val * ↑(2048 / 8) : ℤ) : ZMod 2048) := by
    intro r
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · have h1 : (r + 1) % 2 = 1 := by omega
      simp only [funs, msgs, h, h1, Nat.one_ne_zero, ↓reduceIte]
      decide
    · have h0 : (r + 1) % 2 = 0 := by omega
      simp only [funs, msgs, h, h0, Nat.one_ne_zero, ↓reduceIte]
      decide
  have htolIter : ∀ r (e_cur : ℤ),
      |e_cur| ≤ max (10 : ℤ) ↑(pbsNoiseBound 2 4 1 11 1 1 11 1) →
      ∀ δ : ℤ, |(δ : ℚ)| ≤ 2 * ↑(4 : ℕ) / ↑(2048 : ℕ) * |(e_cur : ℚ)| +
          ↑(msgs r).val * ↑(2048 % (2 * 4) : ℕ) / ↑(2048 : ℕ) +
          (1 + ↑(BitString.weight s_in)) / 2 →
        funs r (msgs r + ↑δ) = funs r (msgs r) := by
    intro r e_cur he_cur δ hδ
    have hbd : pbsNoiseBound 2 4 1 11 1 1 11 1 = 220 := by decide
    have hwt : (BitString.weight s_in : ℚ) = 1 := by decide
    have hq_e : |(e_cur : ℚ)| ≤ 220 := by
      exact_mod_cast (by simpa [hbd] using he_cur : |e_cur| ≤ 220)
    have hmod : (↑(2048 % (2 * 4) : ℕ) : ℚ) = 0 := by norm_num
    rw [hwt, hmod] at hδ
    have hlt2 : |(δ : ℚ)| < (2 : ℤ) := by
      norm_num at hδ ⊢
      linarith
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr
    · simp only [funs, msgs, hr, ↓reduceIte]
      exact congrArg (-·) (signLUT2048_flat_of_lt (Or.inr rfl) hlt2)
    · simp only [funs, msgs, hr, Nat.one_ne_zero, ↓reduceIte]
      exact congrArg (-·) (signLUT2048_flat_of_lt (Or.inl rfl) hlt2)
  obtain ⟨e₂, hph₂, _, hbd₂⟩ := pbs_iter_correct 1 1 1 1 10 (by decide) (by decide) S s_in bk
    e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk heksk funs msgs hflut hfnext htolIter ct_in 10 hph
    (by decide) 2
  exact ⟨e₂, hph₂, hbd₂ (by decide)⟩

/-- Concrete `< 1` regime witness on a randomized uniform-mod-4 input error law
(`P(e = 200) = 1 / 4`, `P(e = 0) = 3 / 4`). -/
example
    (sInLaw : PMF (Fin 2 → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod 2048) 4)) :
    let inErrLaw : PMF ℤ :=
      (PMF.uniformOfFintype (Fin 4)).map (fun i : Fin 4 => if i = 0 then (200 : ℤ) else 0)
    let bkErrLaw : PMF ((Fin 2 → Fin 11 → Negacyclic ℤ 4) ×
        (Fin 2 → Fin 11 → Negacyclic ℤ 4)) :=
      PMF.pure (fun _ _ => 0, fun _ _ => 0)
    let kskErrLaw : PMF (Fin 4 → Fin 11 → ℤ) := PMF.pure (fun _ _ => 0)
    Game.succProbability (pbsDecodeErrorGame 1 1 sInLaw sRLWELaw inErrLaw bkErrLaw
      kskErrLaw signLUT2048 6 (3 : ZMod 4)) < 1 := by
  intro inErrLaw bkErrLaw kskErrLaw
  have hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (10 : ℤ)} ≤ (1 / 4 : ℝ≥0) := by
    rw [PMF.toOuterMeasure_apply]
    have hsingle : (∑' e : ℤ, ({e : ℤ | ¬ |e| ≤ 10}.indicator inErrLaw) e) = inErrLaw 200 := by
      rw [tsum_eq_single (200 : ℤ)]
      · simp [Set.indicator]
      · intro e he
        by_cases h0 : e = 0
        · subst h0
          simp [Set.indicator]
        · have hz : inErrLaw e = 0 := by
            simp only [inErrLaw, PMF.map_apply, tsum_fintype, Fin.sum_univ_four]
            simp [h0, he]
          simp [Set.indicator, hz]
    rw [hsingle]
    have hval : inErrLaw 200 = (1 / 4 : ENNReal) := by
      simp only [inErrLaw, PMF.map_apply, tsum_fintype, Fin.sum_univ_four]
      norm_num
    rw [hval]
    norm_num
  have hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i, |(err.1 k j).coeffs i| ≤ (1 : ℕ) ∧
        |(err.2 k j).coeffs i| ≤ (1 : ℕ)} ≤ (0 : ℝ≥0) := by
    simp [bkErrLaw, PMF.toOuterMeasure_pure_apply]
  have hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (1 : ℤ)} ≤ (0 : ℝ≥0) := by
    simp [kskErrLaw, PMF.toOuterMeasure_pure_apply]
  have htolLt : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑(4 : ℕ) / ↑(2048 : ℕ) * ↑(10 : ℕ) +
        ↑(6 : ZMod 8).val * ↑(2048 % (2 * 4) : ℕ) / ↑(2048 : ℕ) +
        (1 + ↑(2 : ℕ)) / 2 → signLUT2048 (6 + ↑δ) = signLUT2048 6 := by
    intro δ hδ
    have hmod : (↑(2048 % (2 * 4) : ℕ) : ℚ) = 0 := by norm_num
    rw [hmod] at hδ
    exact signLUT2048_flat_of_lt (Or.inr rfl) (by
      norm_num at hδ ⊢
      linarith)
  have hmargin : pbsNoiseMarginOK 2 4 1 11 1 1 11 1 4 2048 := by
    unfold pbsNoiseMarginOK
    decide
  exact (succProbability_pbsDecodeErrorGame_le (p := 4) 1 1 10 1 1 sInLaw sRLWELaw inErrLaw
    bkErrLaw kskErrLaw (by decide) (by decide) signLUT2048 signLUT2048_negacyclic 6 (3 : ZMod 4)
    (by decide) hmargin htolLt (1 / 4) 0 0 hin hbk hksk).trans_lt (by norm_num)

/-- Concrete `= 1` boundary sharpness witnesses (`ZMod.modulusSwitch_halfStep_ne_zero`,
`succProbability_pbsDecodeErrorGame_halfModulus_eq_one`). -/
example
    (sInLaw : PMF (Fin 2 → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod 2048) 4)) :
    let bkErrLaw : PMF ((Fin 2 → Fin 11 → Negacyclic ℤ 4) ×
        (Fin 2 → Fin 11 → Negacyclic ℤ 4)) :=
      PMF.pure (fun _ _ => 0, fun _ _ => 0)
    let kskErrLaw : PMF (Fin 4 → Fin 11 → ℤ) := PMF.pure (fun _ _ => 0)
    ZMod.modulusSwitch 4 ((256 : ℤ) : ZMod 2048) ≠ 0 ∧
      Game.succProbability (pbsDecodeErrorGame 1 1 sInLaw sRLWELaw
        (PMF.pure ((2048 / 2 : ℕ) : ℤ)) bkErrLaw kskErrLaw signLUT2048 6 (3 : ZMod 4)) = 1 ∧
      ¬ Game.SuccWithin
        (fun (_ : Unit) (_ : ℕ) => pbsDecodeErrorGame 1 1 sInLaw sRLWELaw
          (PMF.pure ((2048 / 2 : ℕ) : ℤ)) bkErrLaw kskErrLaw signLUT2048 6 (3 : ZMod 4))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro bkErrLaw kskErrLaw
  have hmargin : pbsNoiseMarginOK 2 4 1 11 1 1 11 1 4 2048 := by
    unfold pbsNoiseMarginOK
    decide
  have hhalf : ZMod.modulusSwitch 4 ((256 : ℤ) : ZMod 2048) ≠ 0 := by
    simpa using ZMod.modulusSwitch_halfStep_ne_zero (p := 4) (B := 256) (by decide) (by decide)
  have hbkS : ∀ err ∈ bkErrLaw.support,
      ∀ k j i, |(err.1 k j).coeffs i| ≤ (1 : ℕ) ∧ |(err.2 k j).coeffs i| ≤ (1 : ℕ) := by
    intro err herr
    simp only [bkErrLaw, PMF.support_pure, Set.mem_singleton_iff] at herr
    subst herr
    intro _ _ _
    simp
  have hkskS : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (1 : ℤ) := by
    intro err herr
    simp only [kskErrLaw, PMF.support_pure, Set.mem_singleton_iff] at herr
    subst herr
    intro _ _
    simp
  have htolHalf : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 + ↑(2 : ℕ)) / 2 →
      signLUT2048 (6 + ↑δ) = signLUT2048 6 := by
    intro δ hδ
    exact signLUT2048_flat_of_lt (Or.inr rfl) (by
      norm_num at hδ ⊢
      linarith)
  have heq := succProbability_pbsDecodeErrorGame_halfModulus_eq_one (p := 4) 1 1 1 1 sInLaw
    sRLWELaw bkErrLaw kskErrLaw (by decide) (by decide) (by decide) (by decide) hbkS hkskS
    signLUT2048 signLUT2048_negacyclic 6 (3 : ZMod 4) (by decide) (by decide) hmargin htolHalf
  refine ⟨hhalf, heq, fun hsucc => ?_⟩
  have h1 := hsucc 0 () () trivial
  rw [heq] at h1
  exact absurd h1 (by norm_num)

/-! ### Nonvacuity for `LweCircularSecure` and `RlweCircularSecure` -/

private def kskBodyZeroWord : Distinguisher :=
  fun _ word =>
    let outer := (Decoder.bits.pair Decoder.bits).decode word
    let ekPair := (Decoder.nat.list.pair Decoder.nat.list).decode outer.1
    pure (decide (ekPair.2.getD 1 1 = 0))

private theorem kskBodyZeroWord_ppt : IsPPT encBool kskBodyZeroWord := by
  have hdec1 := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hdec2 := (Decoder.nat.list.pair Decoder.nat.list).computableInPolyTime
  refine ComputableInPolyTime.isPPTOn ?_
  polytime

private theorem kskBodyZeroWord_encode (κ : ℕ) (ek : TFHEEvalKey 1 1 2 1 1)
    (ctWord : List Bool) :
    kskBodyZeroWord κ (encodeEvalAndWord ek ctWord) =
      pure (decide ((ek.ksk.entries 0 0).body.val = 0)) := by
  unfold kskBodyZeroWord encodeEvalAndWord encodeTFHEEvalKey encTFHEEvalKeyResidues
  rw [Decoder.decode_enc]
  dsimp only
  rw [Decoder.decode_enc]
  have hget : (encKskResidues ek.ksk).getD 1 1 = (ek.ksk.entries 0 0).body.val := by
    have hidx : (kskIdxEquiv 1 1 1).symm ⟨1, by decide⟩ = (0, 0, Fin.last 1) := by decide
    have hlt : 1 < kskResidueCount 1 1 1 := by decide
    simp only [encKskResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, dite_true,
      Option.getD_some, kskVectorEquiv, Equiv.coe_fn_mk]
    rw [hidx]
    simp only [Fin.lastCases_last]
  rw [hget]

private theorem uniformTFHEEvalKey_kskBodyZero_prob :
    ((uniformTFHEEvalKeyLaw 1 1 2 1 1).bind fun ek =>
      PMF.pure (decide ((ek.ksk.entries 0 0).body.val = 0))) true = (1 / 2 : ENNReal) := by
  let idx1 : Fin (kskResidueCount 1 1 1) := kskIdxEquiv 1 1 1 (0, 0, Fin.last 1)
  unfold uniformTFHEEvalKeyLaw
  rw [PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [Function.comp_def, evalKeyEquiv, Equiv.coe_fn_symm_mk, kskVectorEquiv, PMF.bind_map]
  have hdrop :
      ((PMF.uniformOfFintype (Fin (bkResidueCount 1 1 1) → ZMod 2)).bind fun _ =>
        (PMF.uniformOfFintype (Fin (kskResidueCount 1 1 1) → ZMod 2)).bind fun f =>
          PMF.pure (decide ((f idx1).val = 0))) =
        (PMF.uniformOfFintype (Fin (kskResidueCount 1 1 1) → ZMod 2)).bind fun f =>
          PMF.pure (decide ((f idx1).val = 0)) :=
    PMF.bind_const _ _
  rw [show ((PMF.uniformOfFintype (Fin (bkResidueCount 1 1 1) → ZMod 2)).bind fun _ => _) = _
    from hdrop]
  simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply,
    PMF.pure_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hcard : (2 : ℕ) ^ kskResidueCount 1 1 1 = 4 := by decide
  rw [hcard, ← Finset.mul_sum, Nat.cast_ofNat]
  have hsum :
      (∑ f : Fin (kskResidueCount 1 1 1) → ZMod 2,
        (if true = decide ((f idx1).val = 0) then (1 : ENNReal) else 0)) = 2 := by
    have hfilt :
        (∑ f : Fin (kskResidueCount 1 1 1) → ZMod 2,
          if decide ((f idx1).val = 0) then (1 : ENNReal) else 0) =
          ((Finset.univ.filter fun f : Fin (kskResidueCount 1 1 1) → ZMod 2 =>
            decide ((f idx1).val = 0) = true).card : ENNReal) := by
      rw [← Finset.sum_filter]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hcnt :
        (Finset.univ.filter fun f : Fin (kskResidueCount 1 1 1) → ZMod 2 =>
          decide ((f idx1).val = 0) = true).card = 2 := by
      decide
    simpa only [eq_comm (a := true), Nat.cast_ofNat] using hfilt.trans (congrArg Nat.cast hcnt)
  trans (4 : ENNReal)⁻¹ * 2
  · congr 1
    convert hsum
  · rw [show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one, one_div]

private theorem hyb_kskBodyZero_prob (mBase : PMF (List Bool)) (κ : ℕ) :
    distinguishingGame
      ((uniformTFHEEvalKeyLaw 1 1 2 1 1).bind fun ek =>
        mBase.map fun ctWord => encodeEvalAndWord ek ctWord)
      (kskBodyZeroWord κ) true = (1 / 2 : ENNReal) := by
  unfold distinguishingGame Game.withSetup
  simp only [pmf_norm, kskBodyZeroWord_encode, ProbComp.eval_pure]
  rw [PMF.bind_comm]
  calc
    (mBase.bind fun _ => (uniformTFHEEvalKeyLaw 1 1 2 1 1).bind fun ek =>
        PMF.pure (decide ((ek.ksk.entries 0 0).body.val = 0))) true
        = ((uniformTFHEEvalKeyLaw 1 1 2 1 1).bind fun ek =>
            PMF.pure (decide ((ek.ksk.entries 0 0).body.val = 0))) true := by simp
    _ = 1 / 2 := uniformTFHEEvalKey_kskBodyZero_prob

private theorem not_indist_kskBodyZero {realE hybE : ℕ → PMF (List Bool)}
    (hreal : ∀ κ, distinguishingGame (realE κ) (kskBodyZeroWord κ) = PMF.pure true)
    (hhyb : ∀ κ, distinguishingGame (hybE κ) (kskBodyZeroWord κ) true = (1 / 2 : ENNReal)) :
    ¬ ComputationallyIndistinguishable realE hybE := by
  intro h
  have hneg := h kskBodyZeroWord kskBodyZeroWord_ppt
  have hadv (κ : ℕ) :
      Game.advantage (distinguishingGame (realE κ) (kskBodyZeroWord κ))
        (distinguishingGame (hybE κ) (kskBodyZeroWord κ)) = 1 / 2 := by
    rw [Game.advantage, hreal κ, Game.succProbability, Game.succProbability, hhyb κ]
    simp only [PMF.pure_apply, ite_true, ENNReal.toNNReal_one]
    rw [show (1 / 2 : ENNReal) = ((1 / 2 : ℝ≥0) : ENNReal) by norm_num, ENNReal.toNNReal_coe,
      NNReal.nnDist_eq, tsub_eq_zero_of_le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1),
      max_eq_left zero_le, tsub_eq_iff_eq_add_of_le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)]
    ring
  simp_rw [hadv] at hneg
  exact not_negligible_const (by norm_num) hneg

/-- Failing-instance nonvacuity for `LweCircularSecure`: at `d = 1, q = 2, n = 1, ℓ = 1, ℓ_ks = 1`
with zero secret and zero errors, `kskBodyZeroWord` achieves constant distinguishing advantage
`1 / 2`. -/
private theorem not_lweCircularSecure_zeroNoise :
    ¬ LweCircularSecure (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun _ => 1) (fun _ => 1)
        (fun _ => PMF.pure (fun _ => false)) (fun _ => PMF.pure 0)
        (fun _ => PMF.pure (0, 0)) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) := by
  refine not_indist_kskBodyZero (fun κ => ?_) (fun κ => hyb_kskBodyZero_prob _ κ)
  unfold distinguishingGame Game.withSetup tfheLweKeyRealBaseEnsemble tfheEvalKeyLaw bkLaw lweKskLaw
  simp only [pmf_norm, kskBodyZeroWord_encode, ProbComp.eval_pure]
  repeat refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
  simp [lweEncrypt, dotProduct, binarySecret]

/-- Failing-instance nonvacuity for `RlweCircularSecure`: at `d = 1, q = 2, n = 1, ℓ = 1, ℓ_ks = 1`
with zero secret and zero errors, `kskBodyZeroWord` achieves constant distinguishing advantage
`1 / 2`. -/
private theorem not_rlweCircularSecure_zeroNoise :
    ¬ RlweCircularSecure (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun _ => 1) (fun _ => 1)
        (fun _ => PMF.pure (fun _ => false)) (fun _ => PMF.pure 0)
        (fun _ => PMF.pure (0, 0)) (fun _ => PMF.pure 0) (fun _ => PMF.pure 0) := by
  refine not_indist_kskBodyZero (fun κ => ?_) (fun κ => hyb_kskBodyZero_prob _ κ)
  unfold distinguishingGame Game.withSetup tfheRlweKeyRealBaseEnsemble tfheEvalKeyLaw bkLaw
    lweKskLaw
  simp only [pmf_norm, kskBodyZeroWord_encode, ProbComp.eval_pure]
  repeat refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
  simp [lweEncrypt, dotProduct, binarySecret]

/-- Concrete odd-modulus `n = 0` (`q κ = 2 * κ + 3`) security break with zero noise. -/
example :
    ¬ ComputationallyIndistinguishable
      (lweCtEnsemble (fun _ => 0) (fun κ => 2 * κ + 3) (fun _ => PMF.pure Fin.elim0)
        (fun _ => PMF.pure 0) (fun _ => 0))
      (lweCtEnsemble (fun _ => 0) (fun κ => 2 * κ + 3) (fun _ => PMF.pure Fin.elim0)
        (fun _ => PMF.pure 0) (fun κ => (((2 * κ + 3) / 2 : ℕ) : ZMod (2 * κ + 3)))) :=
  not_lweCt_indistinguishable_zeroDim (fun _ => PMF.pure Fin.elim0) (fun κ => by omega)

private theorem moduleLWE_uniformError_controlWithin {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (sLaw : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
    (ε : ℕ → ControlTime.ControlProfile → ℝ≥0) :
    Game.IndistinguishableWithin
      (fun D κ => ModuleLWE.realGame (sLaw κ)
        (PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl m d n q) ε := by
  intro κ _ D _
  have hreal :
      ModuleLWE.realGame (sLaw κ)
          (PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))) (D κ) =
        ModuleLWE.randomGame (D κ) := by
    rw [ModuleLWE.realGame_eq_uniform_bind, ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment]
    refine congrArg (PMF.uniformOfFintype _).bind (funext fun A => ?_)
    have hshift (s : Fin (d κ) → Fin (n κ) → ZMod (q κ)) :
        ((PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))).bind fun e =>
          ProbComp.eval (D κ A (ModuleLWE.sample A s e))) =
        (PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))).bind fun b =>
          ProbComp.eval (D κ A b) := by
      have hmap := Probability.PMF.uniformOfFintype_map_equiv (Equiv.addLeft (moduleSISMap A s))
      conv_rhs => rw [← hmap, PMF.bind_map]
      rfl
    simp_rw [hshift, PMF.bind_const]
  dsimp only
  rw [hreal, Game.advantage_self]
  exact zero_le

private theorem lweErrorLaw_uniform {q : ℕ} [NeZero q] :
    lweErrorLaw (PMF.uniformOfFintype (ZMod q)) =
      PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod q) := by
  let eEquiv : ZMod q ≃ (Fin 1 → Fin 1 → ZMod q) :=
    { toFun := fun e _ _ => e
      invFun := fun f => f 0 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => funext fun j => by
        simp only [Fin.eq_zero i, Fin.eq_zero j] }
  exact Probability.PMF.uniformOfFintype_map_equiv eEquiv

/-- Positive + negative hoisted-overhead witness for `lweCt_controlWithin_of_moduleLWE`:
one existentially obtained overhead tuple instantiates across two distinct secret laws and two
dimensions (`n = 1` vs `n = 2`) under uniform noise with a nontrivial profile-dependent `< 1`
bound, while zero-dimension and zero-noise binary instances refute `< 1` and `< 1 / 2` bounds. -/
example :
    let ε : ℕ → ControlTime.ControlProfile → ℝ≥0 :=
      fun _ B => ((B.tapes + B.states + B.profile 0 + 3 : ℕ) : ℝ≥0)⁻¹
    (∃ k₀ s₀ c₀ d₀ k₁ s₁ c₁ d₁ : ℕ,
      1 ≤ c₀ ∧ 1 ≤ d₀ ∧ 1 ≤ c₁ ∧ 1 ≤ d₁ ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure (fun _ => 0))
            (fun _ => PMF.uniformOfFintype (ZMod 2)) (fun _ => 0) κ) (W κ))
        (fun W κ => distinguishingGame
          (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure (fun _ => 0))
            (fun _ => PMF.uniformOfFintype (ZMod 2)) (fun _ => 1) κ) (W κ))
        WithinDistinguisherControl
        (fun κ B =>
          ε κ (ControlTime.prepareControlProfile k₀ s₀ c₀ d₀ B) +
          ε κ (ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B)) ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (lweCtEnsemble (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure (fun _ => 1))
            (fun _ => PMF.uniformOfFintype (ZMod 2)) (fun _ => 0) κ) (W κ))
        (fun W κ => distinguishingGame
          (lweCtEnsemble (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure (fun _ => 1))
            (fun _ => PMF.uniformOfFintype (ZMod 2)) (fun _ => 1) κ) (W κ))
        WithinDistinguisherControl
        (fun κ B =>
          ε κ (ControlTime.prepareControlProfile k₀ s₀ c₀ d₀ B) +
          ε κ (ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B))) ∧
    (¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 0) (fun _ => 2) (fun _ => PMF.pure Fin.elim0)
          (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 0) (fun _ => 2) (fun _ => PMF.pure Fin.elim0)
          (fun _ => PMF.pure 0) (fun _ => ((2 / 2 : ℕ) : ZMod 2)) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
      (fun W κ => distinguishingGame
        (lweCtEnsemble (fun _ => 1) (fun _ => 2) (fun _ => uniformBinarySecretLaw 1 2)
          (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
      WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0))) := by
  intro ε
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, hc₀, hd₀, hc₁, hd₁, htr⟩ :=
      lweCt_controlWithin_of_moduleLWE (q := fun _ => 2) (m₀ := fun _ => 0) (m₁ := fun _ => 1)
        (ComputableInPolyTime.const 2) (ComputableInPolyTime.const [0])
        (ComputableInPolyTime.const [1])
    have hLWE₁ := moduleLWE_uniformError_controlWithin (m := fun _ => 1) (d := fun _ => 1)
      (n := fun _ => 1) (q := fun _ => 2) (fun _ => lweSecretLaw (PMF.pure (fun _ => 0))) ε
    have hLWE₂ := moduleLWE_uniformError_controlWithin (m := fun _ => 1) (d := fun _ => 2)
      (n := fun _ => 1) (q := fun _ => 2) (fun _ => lweSecretLaw (PMF.pure (fun _ => 1))) ε
    simp only [← lweErrorLaw_uniform] at hLWE₁ hLWE₂
    exact ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, hc₀, hd₀, hc₁, hd₁, htr hLWE₁, htr hLWE₂⟩
  · exact not_lweCt_controlWithin_zeroDim (q := fun _ => 2) (fun _ => PMF.pure Fin.elim0)
      (κ := 0) le_rfl (fun _ _ => by norm_num)
  · exact not_lweCt_controlWithin_zeroNoiseBinary (κ := 0) (fun _ _ => by norm_num)

/-- Positive hoisted-overhead witness for `rlweTestPoly_controlWithin_of_moduleLWE`: one
existentially obtained overhead tuple instantiates across two distinct RLWE secret laws under
uniform noise with a nontrivial profile-dependent `< 1` bound. -/
example :
    let ε : ℕ → ControlTime.ControlProfile → ℝ≥0 :=
      fun _ B => ((B.tapes + B.states + B.profile 0 + 3 : ℕ) : ℝ≥0)⁻¹
    ∃ k₀ s₀ c₀ d₀ k₁ s₁ c₁ d₁ : ℕ,
      1 ≤ c₀ ∧ 1 ≤ d₀ ∧ 1 ≤ c₁ ∧ 1 ≤ d₁ ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (rlweTestPolyEnsemble (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0)
            (fun _ => PMF.uniformOfFintype _) (fun _ _ => 0) κ) (W κ))
        (fun W κ => distinguishingGame
          (rlweTestPolyEnsemble (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0)
            (fun _ => PMF.uniformOfFintype _) (fun _ _ => 1) κ) (W κ))
        WithinDistinguisherControl
        (fun κ B =>
          ε κ (ControlTime.prepareControlProfile k₀ s₀ c₀ d₀ B) +
          ε κ (ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B)) ∧
      Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (rlweTestPolyEnsemble (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure (fun _ _ => 1))
            (fun _ => PMF.uniformOfFintype _) (fun _ _ => 0) κ) (W κ))
        (fun W κ => distinguishingGame
          (rlweTestPolyEnsemble (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure (fun _ _ => 1))
            (fun _ => PMF.uniformOfFintype _) (fun _ _ => 1) κ) (W κ))
        WithinDistinguisherControl
        (fun κ B =>
          ε κ (ControlTime.prepareControlProfile k₀ s₀ c₀ d₀ B) +
          ε κ (ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B)) := by
  intro ε
  obtain ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, hc₀, hd₀, hc₁, hd₁, htr⟩ :=
    rlweTestPoly_controlWithin_of_moduleLWE (d := fun _ => 2) (q := fun _ => 2)
      (f₀ := fun _ _ => 0) (f₁ := fun _ _ => 1) (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.const [0, 0]) (ComputableInPolyTime.const [1, 1])
  have hLWE₁ := moduleLWE_uniformError_controlWithin (m := fun _ => 1) (d := fun _ => 1)
    (n := fun _ => 2) (q := fun _ => 2) (fun _ => PMF.pure 0) ε
  have hLWE₂ := moduleLWE_uniformError_controlWithin (m := fun _ => 1) (d := fun _ => 1)
    (n := fun _ => 2) (q := fun _ => 2) (fun _ => PMF.pure (fun _ _ => 1)) ε
  exact ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, hc₀, hd₀, hc₁, hd₁, htr hLWE₁, htr hLWE₂⟩

section BlindRotateVariance

open Cslib.Crypto.RLWE.CKKSAndTFHE

private def rademacherVal (b : Bool) : ℤ := if b then 1 else -1

private theorem expect_rademacher :
    Probability.PMF.expect (PMF.uniformOfFintype Bool) (fun x => (rademacherVal x : ℝ)) = 0 := by
  simp only [Probability.PMF.expect, Fintype.sum_bool, PMF.uniformOfFintype_apply,
    Fintype.card_bool, rademacherVal]
  norm_num

private theorem variance_rademacher_le_one :
    Probability.PMF.variance (PMF.uniformOfFintype Bool) (fun x => (rademacherVal x : ℝ)) ≤
      (1 : ℝ) ^ 2 := by
  rw [Probability.PMF.variance_eq_expect_sq_sub_sq, expect_rademacher, zero_pow two_ne_zero,
    sub_zero]
  simp only [Probability.PMF.expect, Fintype.sum_bool, PMF.uniformOfFintype_apply,
    Fintype.card_bool, rademacherVal]
  norm_num

private def signLUT65536 : ZMod (2 * 4) → ZMod 65536 :=
  fun k => if k.val < 4 then (16384 : ZMod 65536) else (-16384 : ZMod 65536)

private theorem signLUT65536_negacyclic : IsNegacyclicLUT 4 65536 signLUT65536 := by
  intro k
  fin_cases k <;> decide

private theorem signLUT65536_flat_at6 {δ : ℤ} (hδ : |(δ : ℚ)| < (2 : ℤ)) :
    signLUT65536 (6 + ↑δ) = signLUT65536 6 := by
  have hbd : |δ| < 2 := by exact_mod_cast hδ
  have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by
    have ⟨h1, h2⟩ := abs_lt.mp hbd
    omega
  rcases hcases with rfl | rfl | rfl <;> decide

/-- Concrete TFHE external-product (`≤ 88`), 2-step adaptive blind-rotation additive variance
(`≤ 176`), and per-coefficient Chebyshev tail (`≤ 11 / 25 < 1` at `B = 20`) witness at `d = 4`,
`n = 2`, `q = 2048`, `b_g = 1`, `ℓ = 11` under Rademacher (`±1`, variance `1`) RGSW errors. -/
example
    (S : Negacyclic (ZMod 2048) 4) (s_in : Fin 2 → Bool)
    (a₀ a₁ : Fin 2 → Fin 11 → Negacyclic (ZMod 2048) 4)
    (ct : Ciphertext 4 2048) (a : Fin 2 → ZMod 8) (b : ZMod 8) (i : Fin 4) :
    let μ_step : RGSWCoeffIdx 4 11 → PMF Bool := fun _ => PMF.uniformOfFintype Bool
    let μ : Fin 2 → RGSWCoeffIdx 4 11 → PMF Bool := fun _ _ => PMF.uniformOfFintype Bool
    Probability.PMF.variance (Probability.PMF.pi μ_step)
      (fun ω => ((rgswExtNoise 1 11 ct (rgswErrPoly₀ rademacherVal ω)
        (rgswErrPoly₁ rademacherVal ω)).coeffs i : ℝ)) ≤ 88 ∧
    Probability.PMF.variance (bkCoeffProductLaw μ)
      (fun ω => ((blindRotateNoiseOfSample 1 S s_in a₀ a₁ rademacherVal a b
        (testPoly signLUT2048) ω).coeffs i : ℝ)) ≤ 176 ∧
    ((bkCoeffProductLaw μ).toOuterMeasure
      {ω | (20 : ℝ) ≤ |((blindRotateNoiseOfSample 1 S s_in a₀ a₁ rademacherVal a b
        (testPoly signLUT2048) ω).coeffs i : ℝ)|}).toReal ≤ 11 / 25 := by
  intro μ_step μ
  have hext := variance_rgswExtNoise_le 1 11 ct rademacherVal μ_step 1
    (fun _ => variance_rademacher_le_one) i
  have hbr := variance_blindRotateNoise_le 1 S s_in a₀ a₁ rademacherVal μ 1
    (fun _ _ => expect_rademacher) (fun _ _ => variance_rademacher_le_one) a b
    (testPoly signLUT2048) i
  have hcheb := blindRotateNoise_chebyshev_coeff_le 1 S s_in a₀ a₁ rademacherVal μ 1 20
    (by norm_num) (fun _ _ => expect_rademacher) (fun _ _ => variance_rademacher_le_one) a b
    (testPoly signLUT2048) i
  have h88 : rgswExtVarianceBound 4 1 11 1 = 88 := by
    unfold rgswExtVarianceBound
    norm_num
  have h176 : blindRotateVarianceBound 2 4 1 11 1 = 176 := by
    unfold blindRotateVarianceBound rgswExtVarianceBound
    norm_num
  refine ⟨hext.trans_eq h88, hbr.trans_eq h176, hcheb.trans ?_⟩
  rw [h176]
  norm_num

/-- Concrete `< 1 / 50` PBS decoding-error witness via
`succProbability_pbsDecodeErrorGame_le_of_blindRotateVariance` at `q = 2048, B_br = 100` under
Rademacher (`±1`, variance `1`) bootstrapping-key noise. -/
example
    (sInLaw : PMF (Fin 2 → Bool)) (sRLWE2048 : PMF (Negacyclic (ZMod 2048) 4)) :
    let μ11 : Fin 2 → RGSWCoeffIdx 4 11 → PMF Bool := fun _ _ => PMF.uniformOfFintype Bool
    let ksk11 : PMF (Fin 4 → Fin 11 → ℤ) := PMF.pure 0
    (pbsDecodeErrorGame 1 1 sInLaw sRLWE2048 (PMF.pure 0) (bkErrLawOfCoeff rademacherVal μ11)
      ksk11 signLUT2048 6 (3 : ZMod 4)).succProbability < 1 / 50 := by
  intro μ11 ksk11
  have htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑(4 : ℕ) / ↑(2048 : ℕ) * ↑(0 : ℕ) +
        ↑(6 : ZMod 8).val * ↑(2048 % (2 * 4) : ℕ) / ↑(2048 : ℕ) + (1 + ↑(2 : ℕ)) / 2 →
      signLUT2048 (6 + ↑δ) = signLUT2048 6 := fun _ hδ =>
    signLUT2048_flat_of_lt (Or.inr rfl) (by
      have hmod : (↑(2048 % (2 * 4) : ℕ) : ℚ) = 0 := by norm_num
      rw [hmod] at hδ
      norm_num at hδ ⊢
      linarith)
  have h1 := succProbability_pbsDecodeErrorGame_le_of_blindRotateVariance (p := 4)
    1 1 0 100 0 sInLaw sRLWE2048 (PMF.pure 0) rademacherVal μ11 1 ksk11
    (fun _ _ => expect_rademacher) (fun _ _ => variance_rademacher_le_one)
    (by decide) (by decide) signLUT2048 signLUT2048_negacyclic 6 (3 : ZMod 4)
    (by decide) (by decide) htol 0 0 (by simp [PMF.toOuterMeasure_pure_apply])
    (by simp [ksk11, PMF.toOuterMeasure_pure_apply])
  refine h1.trans_lt ?_
  simp only [zero_add, add_zero, blindRotateVarianceBound, rgswExtVarianceBound]
  rw [Real.toNNReal_lt_iff_lt_coe (by positivity)]
  norm_num

/-- Concrete `< 1` PBS decoding-error witness via
`succProbability_pbsDecodeErrorGame_le_of_variance` (`pbsNoiseMarginOK`) at `q = 65536, ℓ = 16,
B_rgsw = 20` under Rademacher (`±1`, variance `1`) bootstrapping-key noise. -/
example
    (sInLaw : PMF (Fin 2 → Bool)) (sRLWE65536 : PMF (Negacyclic (ZMod 65536) 4)) :
    let μ16 : Fin 2 → RGSWCoeffIdx 4 16 → PMF Bool := fun _ _ => PMF.uniformOfFintype Bool
    let ksk16 : PMF (Fin 4 → Fin 16 → ℤ) := PMF.pure 0
    (pbsDecodeErrorGame 1 1 sInLaw sRLWE65536 (PMF.pure 0) (bkErrLawOfCoeff rademacherVal μ16)
      ksk16 signLUT65536 6 (3 : ZMod 4)).succProbability < 1 := by
  intro μ16 ksk16
  have htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑(4 : ℕ) / ↑(65536 : ℕ) * ↑(0 : ℕ) +
        ↑(6 : ZMod 8).val * ↑(65536 % (2 * 4) : ℕ) / ↑(65536 : ℕ) + (1 + ↑(2 : ℕ)) / 2 →
      signLUT65536 (6 + ↑δ) = signLUT65536 6 := fun _ hδ =>
    signLUT65536_flat_at6 (by
      have hmod : (↑(65536 % (2 * 4) : ℕ) : ℚ) = 0 := by norm_num
      rw [hmod] at hδ
      norm_num at hδ ⊢
      linarith)
  have hmargin : pbsNoiseMarginOK 2 4 1 16 20 1 16 0 4 65536 := by
    unfold pbsNoiseMarginOK
    decide
  have h2 := succProbability_pbsDecodeErrorGame_le_of_variance (p := 4)
    1 1 0 20 0 sInLaw sRLWE65536 (PMF.pure 0) rademacherVal μ16 1 ksk16
    (fun _ _ => expect_rademacher) (fun _ _ => variance_rademacher_le_one)
    (by decide) (by decide) signLUT65536 signLUT65536_negacyclic 6 (3 : ZMod 4)
    (by decide) hmargin htol 0 0 (by simp [PMF.toOuterMeasure_pure_apply])
    (by simp [ksk16, PMF.toOuterMeasure_pure_apply])
  refine h2.trans_lt ?_
  simp only [zero_add, add_zero]
  rw [Real.toNNReal_lt_iff_lt_coe (by positivity)]
  norm_num

end BlindRotateVariance

section Automorphic

private meta def mkTestKSK (d q ℓ b : ℕ) (S S_in : Negacyclic (ZMod q) d) : KeySwitchKey d q ℓ where
  entries j :=
    ⟨1 + negacyclicX, (1 + negacyclicX) * S + (2 ^ (j.val * b) : ZMod q) • S_in⟩

private meta def mkTestABK (m q ℓ_g ℓ_ak n b_g b_ak : ℕ)
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ) : AutBootKey m q ℓ_g ℓ_ak n where
  bk i := rgswEncrypt b_g S (negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val)
    (fun _ => 1 + negacyclicX) (fun _ => 1) (fun _ => 0) (fun _ => 0)
  ak5 := mkTestKSK (2 ^ m) q ℓ_ak b_ak S (galoisAutomorph 5 odd_five S)
  akNeg := mkTestKSK (2 ^ m) q ℓ_ak b_ak S
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) S)

private meta def checkAutBlindRotate (m q ℓ n b : ℕ) : Bool :=
  let S : Negacyclic (ZMod q) (2 ^ m) := 1 + negacyclicX
  let s_in : Fin n → ℤ := fun i => if i.val % 2 = 0 then 1 else -1
  let a : Fin n → ZMod (2 * 2 ^ m) := fun i => ((2 * i.val + 1 : ℕ) : ZMod (2 * 2 ^ m))
  let body : ZMod (2 * 2 ^ m) := 3
  let tv : Negacyclic (ZMod q) (2 ^ m) := Negacyclic.ofCoeffs fun i => ((i.val + 1 : ℕ) : ZMod q)
  let abk := mkTestABK m q ℓ ℓ n b b S s_in
  let ct := autBlindRotate b b abk a body tv
  let rot := body - ∑ i : Fin n, a i * (s_in i : ZMod (2 * 2 ^ m))
  let expected := negacyclicMonomial (2 * 2 ^ m - rot.val) * tv
  decide (ct.phase S = expected)

private meta def checkAutPBS_m3 : ZMod 3 :=
  let q := 16383
  let S : Negacyclic (ZMod q) (2 ^ 3) := 1 + negacyclicX
  let s_in : Fin 3 → ℤ := ![1, -1, 0]
  let abk := mkTestABK 3 q 14 14 3 1 1 S s_in
  let ksk : LWEKeySwitchKey (2 ^ 3) 3 q 14 :=
    ⟨fun j r => ⟨![1, 1, 1], (![1, 1, 1] : Fin 3 → ZMod q) ⬝ᵥ (fun i => (s_in i : ZMod q)) +
      (2 ^ (r.val * 1) : ZMod q) * S.coeffs j⟩⟩
  let f : ZMod (2 * 2 ^ 3) → ZMod q := fun k => if k.val < 8 then 5461 else -5461
  let ct_in : LWECiphertext 3 q :=
    ⟨![1, 1, 1], (![1, 1, 1] : Fin 3 → ZMod q) ⬝ᵥ (fun i => (s_in i : ZMod q)) +
      ((4093 : ℤ) : ZMod q)⟩
  ZMod.modulusSwitch 3 ((autPBS 1 1 1 abk ksk f ct_in).phase (fun i => (s_in i : ZMod q)))

private meta def checkAutBlindRotateEvenSkip : Bool :=
  let S : Negacyclic (ZMod 17) (2 ^ 2) := 1 + negacyclicX
  let s_in : Fin 1 → ℤ := ![1]
  let a : Fin 1 → ZMod (2 * 2 ^ 2) := ![2]
  let tv : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs fun i => ((i.val + 1 : ℕ) : ZMod 17)
  let abk := mkTestABK 2 17 2 2 1 3 3 S s_in
  let ct := autBlindRotate 3 3 abk a 0 tv
  let expected := negacyclicMonomial (2 * 2 ^ 2 - (0 - a 0 * (s_in 0 : ZMod _)).val) * tv
  decide (ct.phase S ≠ expected)

/-- info: (true, true, true, 1, true) -/
#guard_msgs in
#eval (checkAutBlindRotate 2 17 2 2 3,
  checkAutBlindRotate 3 17 3 3 2,
  checkAutBlindRotate 4 17 4 4 2,
  checkAutPBS_m3,
  checkAutBlindRotateEvenSkip)

private meta def mkTestWBK (w m q ℓ_g ℓ_ak n b_g b_ak : ℕ)
    (S : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → ℤ) :
    WindowedAutBootKey w m q ℓ_g ℓ_ak n where
  bk i := rgswEncrypt b_g S (negacyclicMonomial (s_in i : ZMod (2 * 2 ^ m)).val)
    (fun _ => 1 + negacyclicX) (fun _ => 1) (fun _ => 0) (fun _ => 0)
  ak r := mkTestKSK (2 ^ m) q ℓ_ak b_ak S (galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow S)
  akNeg := mkTestKSK (2 ^ m) q ℓ_ak b_ak S
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) S)

private meta def checkWindowedAutMask {n : ℕ} (w m q ℓ b : ℕ) (a : Fin n → ZMod (2 * 2 ^ m)) :
    Bool :=
  let S : Negacyclic (ZMod q) (2 ^ m) := 1 + negacyclicX
  let s_in : Fin n → ℤ := fun i => if i.val % 2 = 0 then 1 else -1
  let body : ZMod (2 * 2 ^ m) := 4
  let tv : Negacyclic (ZMod q) (2 ^ m) := Negacyclic.ofCoeffs fun i => ((i.val + 1 : ℕ) : ZMod q)
  let wbk := mkTestWBK w m q ℓ ℓ n b b S s_in
  let ct := windowedAutBlindRotate b b wbk a body tv
  let rot := body - ∑ i : Fin n, a i * (s_in i : ZMod (2 * 2 ^ m))
  let expected := negacyclicMonomial (2 * 2 ^ m - rot.val) * tv
  decide (ct.phase S = expected)

private meta def checkWindowedAutPBS_m3 : ZMod 3 :=
  let q := 16383
  let S : Negacyclic (ZMod q) (2 ^ 3) := 1 + negacyclicX
  let s_in : Fin 2 → ℤ := ![1, -1]
  let wbk := mkTestWBK 2 3 q 14 14 2 1 1 S s_in
  let ksk : LWEKeySwitchKey (2 ^ 3) 2 q 14 :=
    ⟨fun j r => ⟨![1, 1], (![1, 1] : Fin 2 → ZMod q) ⬝ᵥ (fun i => (s_in i : ZMod q)) +
      (2 ^ (r.val * 1) : ZMod q) * S.coeffs j + (1 : ℤ)⟩⟩
  let f : ZMod (2 * 2 ^ 3) → ZMod q := fun k => if k.val < 8 then 5461 else -5461
  let ct_in : LWECiphertext 2 q :=
    ⟨![1, 1], (![1, 1] : Fin 2 → ZMod q) ⬝ᵥ (fun i => (s_in i : ZMod q)) +
      ((4093 : ℤ) : ZMod q)⟩
  ZMod.modulusSwitch 3
    ((windowedAutPBS 1 1 1 wbk ksk f ct_in).phase (fun i => (s_in i : ZMod q)))

private meta def checkWindowedAutBoundary : Bool :=
  let S : Negacyclic (ZMod 17) (2 ^ 2) := 1 + negacyclicX
  let s_in : Fin 1 → ℤ := ![1]
  let tv : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs fun i => ((i.val + 1 : ℕ) : ZMod 17)
  let wbk2 := mkTestWBK 2 2 17 2 2 1 3 3 S s_in
  let ctEven := windowedAutBlindRotate 3 3 wbk2 ![2] 0 tv
  let expEven := negacyclicMonomial (2 * 2 ^ 2 - (0 - (2 : ZMod (2 * 2 ^ 2)) * (1 : ℤ)).val) * tv
  let wbk0 := mkTestWBK 0 2 17 2 2 1 3 3 S s_in
  let ct0 := windowedAutBlindRotate 3 3 wbk0 ![5] 0 tv
  let exp0 := negacyclicMonomial (2 * 2 ^ 2 - (0 - (5 : ZMod (2 * 2 ^ 2)) * (1 : ℤ)).val) * tv
  decide (ctEven.phase S ≠ expEven ∧ ct0.phase S ≠ exp0)

/-- info: (true, true, true, true, true, true, true, 1, true) -/
#guard_msgs in
#eval (checkWindowedAutMask 2 3 17 3 2 (![5, 3] : Fin 2 → ZMod (2 * 2 ^ 3)),
  checkWindowedAutMask 2 3 17 3 2 (![15, 1] : Fin 2 → ZMod (2 * 2 ^ 3)),
  checkWindowedAutMask 2 3 17 3 2 (![13] : Fin 1 → ZMod (2 * 2 ^ 3)),
  checkWindowedAutMask 2 3 17 3 2 (![15] : Fin 1 → ZMod (2 * 2 ^ 3)),
  checkWindowedAutMask 2 3 17 3 2 (![0] : Fin 1 → ZMod (2 * 2 ^ 3)),
  checkWindowedAutMask 2 4 17 4 2 (fun i : Fin 4 => ((2 * i.val + 1 : ℕ) : ZMod (2 * 2 ^ 4))),
  checkWindowedAutMask 3 4 17 4 2 (![1, 31] : Fin 2 → ZMod (2 * 2 ^ 4)),
  checkWindowedAutPBS_m3,
  checkWindowedAutBoundary)

end Automorphic

end Concrete

/-! ### Executable materialized `blindRotateAcc`, `blindRotate`, and `pbs` regression checks -/

private meta def runMaterializedBlindRotate16 (n : ℕ) (useWrongKey : Bool) (initNoise : ZMod 16) :
    ℕ × ℕ :=
  let S : Negacyclic (ZMod 16) 4 := Negacyclic.ofCoeffs ![1, 3, 15, 2]
  let s_in : Fin n → Bool := fun i => if useWrongKey then false else decide (i.val = 0)
  let a₀ : Fin n → Fin 2 → Negacyclic (ZMod 16) 4 :=
    fun i j => Negacyclic.ofCoeffs fun r => ((i.val + 2 * j.val + 3 * r.val + 1 : ℕ) : ZMod 16)
  let a₁ : Fin n → Fin 2 → Negacyclic (ZMod 16) 4 :=
    fun i j => Negacyclic.ofCoeffs fun r => ((3 * i.val + j.val + 5 * r.val + 2 : ℕ) : ZMod 16)
  let bk : Fin n → RGSWCiphertext 4 16 2 := fun i =>
    rgswEncrypt 2 S (if s_in i then 1 else 0) (a₀ i) (a₁ i) 0 0
  let a_br : Fin n → ZMod 8 := fun i => if i.val = 0 then 4 else 0
  let tv : Negacyclic (ZMod 16) 4 :=
    Negacyclic.ofCoeffs fun j => if j.val < 4 then (4 : ZMod 16) else (12 : ZMod 16)
  let a_init : Negacyclic (ZMod 16) 4 := Negacyclic.ofCoeffs ![5, 2, 11, 7]
  let acc₀ : Ciphertext 4 16 :=
    ⟨a_init, a_init * S + (tv + initNoise • (1 : Negacyclic (ZMod 16) 4))⟩
  let ctAcc := blindRotateAcc 2 bk a_br 0 acc₀
  let ctTriv := blindRotate 2 bk a_br 0 tv
  ((ZMod.modulusSwitch 4 ((ctAcc.phase S).coeffs 0)).val,
    (ZMod.modulusSwitch 4 ((ctTriv.phase S).coeffs 0)).val)

private meta def runMaterializedPBS2048 (n : ℕ) (eIn : ℤ) : ℕ :=
  let S : Negacyclic (ZMod 2048) 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
  let s_in : Fin n → Bool := fun i => decide (i.val % 3 = 0)
  let e₀ : Fin n → Fin 11 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
  let e₁ : Fin n → Fin 11 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
  let a₀ : Fin n → Fin 11 → Negacyclic (ZMod 2048) 4 := fun i j =>
    Negacyclic.ofCoeffs fun r => ((17 * i.val + 5 * j.val + r.val + 3 : ℕ) : ZMod 2048)
  let a₁ : Fin n → Fin 11 → Negacyclic (ZMod 2048) 4 := fun i j =>
    Negacyclic.ofCoeffs fun r => ((9 * i.val + 13 * j.val + 7 * r.val + 1 : ℕ) : ZMod 2048)
  let bk : Fin n → RGSWCiphertext 4 2048 11 := fun i =>
    rgswEncrypt 1 S (if s_in i then 1 else 0) (a₀ i) (a₁ i) (e₀ i) (e₁ i)
  let ksk : LWEKeySwitchKey 4 n 2048 11 := ⟨fun j r =>
    let mask : Fin n → ZMod 2048 :=
      fun i => ((11 * j.val + 3 * r.val + 5 * i.val + 7 : ℕ) : ZMod 2048)
    ⟨mask, mask ⬝ᵥ binarySecret 2048 s_in +
      (2 ^ (r.val * 1) : ZMod 2048) * S.coeffs j + (1 : ZMod 2048)⟩⟩
  let a_in : Fin n → ZMod 2048 := fun i => ((257 * i.val + 19 : ℕ) : ZMod 2048)
  let ct_in : LWECiphertext n 2048 :=
    ⟨a_in, a_in ⬝ᵥ binarySecret 2048 s_in + (((6 : ℤ) * (2048 / 8 : ℕ) + eIn : ℤ) : ZMod 2048)⟩
  let lut : ZMod (2 * 4) → ZMod 2048 :=
    fun k => if k.val < 4 then (512 : ZMod 2048) else (-512 : ZMod 2048)
  let ct_out := pbs 1 1 bk ksk lut ct_in
  (ZMod.modulusSwitch 4 (ct_out.phase (binarySecret 2048 s_in))).val

/-- info: ((3, 3), (3, 3), (3, 3), (1, 1), (0, 3), 3, 1) -/
#guard_msgs in
#eval (runMaterializedBlindRotate16 4 false (-1),
  runMaterializedBlindRotate16 8 false (-1),
  runMaterializedBlindRotate16 16 false (-1),
  runMaterializedBlindRotate16 16 true 0,
  runMaterializedBlindRotate16 16 false (-2),
  runMaterializedPBS2048 8 10,
  runMaterializedPBS2048 8 1024)

section SignedPBS

private meta def runMaterializedSignedBR (n ℓ shift : ℕ) (useWrongKey : Bool) : ℕ :=
  let q := 16384
  let S : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
  let s_in : Fin n → Bool := fun i => if useWrongKey then false else decide (i.val = 0)
  let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 1, 0]
  let a₀ : Fin n → Fin ℓ → Negacyclic (ZMod q) 4 := fun i j =>
    Negacyclic.ofCoeffs fun r => ((3 * i.val + 5 * j.val + 7 * r.val + 3 : ℕ) : ZMod q)
  let a₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) 4 := fun i j =>
    Negacyclic.ofCoeffs fun r => ((5 * i.val + 3 * j.val + 11 * r.val + 2 : ℕ) : ZMod q)
  let bk : Fin n → RGSWCiphertext 4 q ℓ := fun i =>
    rgswEncrypt 4 (castPoly S) ((2 ^ shift : ZMod q) • (if s_in i then 1 else 0))
      (a₀ i) (a₁ i) (fun _ => e) (fun _ => e)
  let f : ZMod 8 → ZMod q := fun x =>
    if x.val < 4 then -((2 * (q / 3) : ℕ) : ZMod q) else ((2 * (q / 3) : ℕ) : ZMod q)
  let a_br : Fin n → ZMod 8 := fun i => if i.val = 0 then 4 else 0
  let ct := approxSignedBlindRotate 4 shift bk a_br 3 (testPoly f)
  (ZMod.modulusSwitch 3 ((ct.phase (castPoly S)).coeffs 0)).val

private meta def runMaterializedSignedPBS (n ℓ shift : ℕ) : ℕ :=
  let q := 16384
  let S : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
  let s_in : Fin n → Bool := fun i => decide (i.val = 0)
  let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 1, 0]
  let a₀ : Fin n → Fin ℓ → Negacyclic (ZMod q) 4 := fun i j =>
    Negacyclic.ofCoeffs fun r => ((3 * i.val + 5 * j.val + 7 * r.val + 3 : ℕ) : ZMod q)
  let a₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) 4 := fun i j =>
    Negacyclic.ofCoeffs fun r => ((5 * i.val + 3 * j.val + 11 * r.val + 2 : ℕ) : ZMod q)
  let bk : Fin n → RGSWCiphertext 4 q ℓ := fun i =>
    rgswEncrypt 4 (castPoly S) ((2 ^ shift : ZMod q) • (if s_in i then 1 else 0))
      (a₀ i) (a₁ i) (fun _ => e) (fun _ => e)
  let ksk : LWEKeySwitchKey 4 n q 4 := ⟨fun j r =>
    let mask : Fin n → ZMod q :=
      fun i => ((7 * j.val + 3 * r.val + 5 * i.val + 7 : ℕ) : ZMod q)
    ⟨mask, mask ⬝ᵥ binarySecret q s_in +
      ((2 ^ (r.val * 4) : ZMod q) * (castPoly (q := q) S).coeffs j + 1)⟩⟩
  let f : ZMod 8 → ZMod q := fun x =>
    if x.val < 4 then -((2 * (q / 3) : ℕ) : ZMod q) else ((2 * (q / 3) : ℕ) : ZMod q)
  let a_in : Fin n → ZMod q := fun i => if i.val = 0 then (2048 : ZMod q) else 0
  let ct_in : LWECiphertext n q := ⟨a_in, ((-2047 : ℤ) : ZMod q)⟩
  let ct_out := approxSignedPBS 4 shift 4 bk ksk f ct_in
  (ZMod.modulusSwitch 3 (ct_out.phase (binarySecret q s_in))).val

/-- info: (2, 2, 2, 1, 2, 2, 2) -/
#guard_msgs in
#eval (runMaterializedSignedBR 4 3 2 false,
  runMaterializedSignedBR 8 3 2 false,
  runMaterializedSignedBR 16 3 2 false,
  runMaterializedSignedBR 16 3 2 true,
  runMaterializedSignedPBS 8 3 2,
  runMaterializedSignedPBS 16 3 2,
  runMaterializedSignedPBS 8 4 0)

end SignedPBS

section RadixWitnesses

private abbrev witDivQ : ℕ := 268435455

private abbrev witDivBfd : ℕ := fullDomainPBSNoiseBound 1 12 1 28 1 1 1 28 1 1 28 1 1 28

private def witDivS : Negacyclic ℤ 12 :=
  Negacyclic.ofCoeffs fun i => if i.val ≤ 2 then 1 else 0

private def witDivCBK : CircuitBootKey 1 12 witDivQ 28 28 :=
  let S : Negacyclic (ZMod witDivQ) 12 := castPoly witDivS
  let mk (out : Negacyclic (ZMod witDivQ) 12) : PrivFuncKSKey 12 12 witDivQ 28 :=
    ⟨fun i => kskEncrypt 1 S (S.coeffs i • out) (fun _ => 2) (fun _ => 1),
      kskEncrypt 1 S out (fun _ => 3) (fun _ => 1)⟩
  ⟨fun i => rgswEncrypt 1 S (if (![true] : Fin 1 → Bool) i then 1 else 0) 1 3
      (fun _ => 1) (fun _ => 1), mk (-S), mk 1⟩

private def witDivKSK : LWEKeySwitchKey 12 1 witDivQ 28 :=
  ⟨fun j r => ⟨![2], ![2] ⬝ᵥ binarySecret witDivQ ![true] +
    (2 ^ (r.val * 1) : ZMod witDivQ) * (castPoly witDivS).coeffs j + 1⟩⟩

private theorem witDiv_keys :
    ValidFDPBSKeys (n := 1) (d := 12) (q := witDivQ) (ℓ_br := 28) (ℓ_ks := 28) (ℓ_pf := 28)
      1 1 1 1 28 1 1 1 1 ![true] witDivCBK witDivKSK where
  hq_odd := ⟨134217727, by decide⟩
  hq_br := by decide
  hq_ks := by decide
  hq_pf := by decide
  hq_out := by decide
  hmargin := by decide
  valid :=
    ⟨witDivS, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ => 1, fun _ => 1,
      fun _ _ => 1, fun r => by
        simp only [witDivS, Negacyclic.coeffs_ofCoeffs]
        split_ifs <;> decide,
      ⟨fun _ => isRGSW_rgswEncrypt _ _ _ _ _ _ _,
        ⟨fun _ => isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩,
        ⟨fun _ => isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩⟩,
      fun _ _ r => by simpa using Negacyclic.abs_one_coeffs_le (d := 12) r,
      fun _ _ r => by simpa using Negacyclic.abs_one_coeffs_le (d := 12) r,
      fun _ _ r => by simpa using Negacyclic.abs_one_coeffs_le (d := 12) r,
      fun _ r => by simpa using Negacyclic.abs_one_coeffs_le (d := 12) r,
      fun _ _ r => by simpa using Negacyclic.abs_one_coeffs_le (d := 12) r,
      fun _ r => by simpa using Negacyclic.abs_one_coeffs_le (d := 12) r,
      fun _ _ => by
        simp only [witDivKSK, LWECiphertext.phase]
        ring,
      fun _ _ => by simp⟩

private def witDivCt (a : Fin 1 → ZMod witDivQ) (e : ℤ) (v : ℕ) : LWECiphertext 1 witDivQ :=
  ⟨a, a ⬝ᵥ binarySecret witDivQ ![true] + (((v * (witDivQ / 8) : ℕ) : ℤ) + e : ZMod witDivQ)⟩

private theorem witDiv_enc (a : Fin 1 → ZMod witDivQ) (e : ℤ) (he : |e| ≤ 2)
    (v : ℕ) (hv : v < 4) : EncryptsLimb 8 ![true] witDivBfd (witDivCt a e v) v :=
  ⟨by omega, e, by
    simp only [witDivCt, LWECiphertext.phase]
    ring,
    he.trans (by decide : (2 : ℤ) ≤ witDivBfd)⟩

private theorem witDiv_ofDigits_two (x y : ℕ) :
    Nat.ofDigits (2 ^ 2) (List.ofFn ![x, y]) = x + y * 4 := by
  simp [Nat.ofDigits, mul_comm]

-- W1a: `k = 2, w = 2` (`B = 4, 4 ∣ 12, Odd q = 2 ^ 28 - 1`), distinct nonzero masks `![1], ![2]`
-- and non-cancelling errors `1, 2`: exact `13 / 3 = 4 rem 1` and `5 / 7 = 0 rem 5`.
example :
    let mkA (v : Fin 2 → ℕ) : Fin 2 → LWECiphertext 1 witDivQ := fun i => witDivCt ![1] 1 (v i)
    let mkB (v : Fin 2 → ℕ) : Fin 2 → LWECiphertext 1 witDivQ := fun i => witDivCt ![2] 2 (v i)
    let d1 := tfheRadixDivMod 2 1 1 1 1 28 witDivCBK witDivKSK (mkA ![1, 3]) (mkB ![3, 0])
    let d2 := tfheRadixDivMod 2 1 1 1 1 28 witDivCBK witDivKSK (mkA ![1, 1]) (mkB ![3, 1])
    (∃ q₁ r₁ : Fin 2 → ℕ, (∀ i, q₁ i < 4) ∧ (∀ i, r₁ i < 4) ∧
      (∀ i, ZMod.modulusSwitch 8 ((d1.1.get i).phase (binarySecret witDivQ ![true])) =
        (q₁ i : ZMod 8)) ∧
      (∀ i, ZMod.modulusSwitch 8 ((d1.2.get i).phase (binarySecret witDivQ ![true])) =
        (r₁ i : ZMod 8)) ∧
      Nat.ofDigits 4 (List.ofFn q₁) = 4 ∧ Nat.ofDigits 4 (List.ofFn r₁) = 1 ∧
      q₁ = ![0, 1] ∧ r₁ = ![1, 0]) ∧
    (∃ q₂ r₂ : Fin 2 → ℕ, (∀ i, q₂ i < 4) ∧ (∀ i, r₂ i < 4) ∧
      (∀ i, ZMod.modulusSwitch 8 ((d2.1.get i).phase (binarySecret witDivQ ![true])) =
        (q₂ i : ZMod 8)) ∧
      (∀ i, ZMod.modulusSwitch 8 ((d2.2.get i).phase (binarySecret witDivQ ![true])) =
        (r₂ i : ZMod 8)) ∧
      Nat.ofDigits 4 (List.ofFn q₂) = 0 ∧ Nat.ofDigits 4 (List.ofFn r₂) = 5) := by
  obtain ⟨q₁, r₁, hq₁, hr₁, hqd₁, hrd₁, hd₁, -⟩ :=
    tfheRadixDivMod_decode_correct (k := 2) 2 witDivBfd 1 1 1 1 28 1 1 1 1
      (fun _ _ => by decide) ![true] witDivCBK witDivKSK (fun _ _ => witDiv_keys)
      (fun _ _ => by decide) _ _ ![1, 3] ![3, 0] (by decide) (by decide)
      (fun _ _ i => witDiv_enc ![1] 1 (by decide) _ (by fin_cases i <;> decide))
      (fun _ _ i => witDiv_enc ![2] 2 (by decide) _ (by fin_cases i <;> decide))
  obtain ⟨q₂, r₂, hq₂, hr₂, hqd₂, hrd₂, hd₂, -⟩ :=
    tfheRadixDivMod_decode_correct (k := 2) 2 witDivBfd 1 1 1 1 28 1 1 1 1
      (fun _ _ => by decide) ![true] witDivCBK witDivKSK (fun _ _ => witDiv_keys)
      (fun _ _ => by decide) _ _ ![1, 1] ![3, 1] (by decide) (by decide)
      (fun _ _ i => witDiv_enc ![1] 1 (by decide) _ (by fin_cases i <;> decide))
      (fun _ _ i => witDiv_enc ![2] 2 (by decide) _ (by fin_cases i <;> decide))
  rw [witDiv_ofDigits_two, witDiv_ofDigits_two] at hd₁ hd₂
  obtain ⟨hq1_eq, hr1_eq⟩ := hd₁ (by decide)
  obtain ⟨hq2_eq, hr2_eq⟩ := hd₂ (by decide)
  exact ⟨⟨q₁, r₁, hq₁, hr₁, hqd₁, hrd₁, hq1_eq, hr1_eq,
      Nat.ofDigits_ofFn_inj hq₁ (by decide) (hq1_eq.trans (by decide)),
      Nat.ofDigits_ofFn_inj hr₁ (by decide) (hr1_eq.trans (by decide))⟩,
    ⟨q₂, r₂, hq₂, hr₂, hqd₂, hrd₂, hq2_eq, hr2_eq⟩⟩

-- W1b: Exact divisibility `12 / 4 = 3 rem 0` and totalized division by zero `13 / 0 = 15 rem 13`.
example :
    let mkA (v : Fin 2 → ℕ) : Fin 2 → LWECiphertext 1 witDivQ := fun i => witDivCt ![1] 1 (v i)
    let mkB (v : Fin 2 → ℕ) : Fin 2 → LWECiphertext 1 witDivQ := fun i => witDivCt ![2] 2 (v i)
    let d1 := tfheRadixDivMod 2 1 1 1 1 28 witDivCBK witDivKSK (mkA ![0, 3]) (mkB ![0, 1])
    let d2 := tfheRadixDivMod 2 1 1 1 1 28 witDivCBK witDivKSK (mkA ![1, 3]) (mkB ![0, 0])
    (∃ q₁ r₁ : Fin 2 → ℕ, (∀ i, q₁ i < 4) ∧ (∀ i, r₁ i < 4) ∧
      (∀ i, ZMod.modulusSwitch 8 ((d1.1.get i).phase (binarySecret witDivQ ![true])) =
        (q₁ i : ZMod 8)) ∧
      (∀ i, ZMod.modulusSwitch 8 ((d1.2.get i).phase (binarySecret witDivQ ![true])) =
        (r₁ i : ZMod 8)) ∧
      Nat.ofDigits 4 (List.ofFn q₁) = 3 ∧ Nat.ofDigits 4 (List.ofFn r₁) = 0) ∧
    (∃ q₂ r₂ : Fin 2 → ℕ, (∀ i, q₂ i < 4) ∧ (∀ i, r₂ i < 4) ∧
      (∀ i, ZMod.modulusSwitch 8 ((d2.1.get i).phase (binarySecret witDivQ ![true])) =
        (q₂ i : ZMod 8)) ∧
      (∀ i, ZMod.modulusSwitch 8 ((d2.2.get i).phase (binarySecret witDivQ ![true])) =
        (r₂ i : ZMod 8)) ∧
      Nat.ofDigits 4 (List.ofFn q₂) = 15 ∧ Nat.ofDigits 4 (List.ofFn r₂) = 13) := by
  obtain ⟨q₁, r₁, hq₁, hr₁, hqd₁, hrd₁, hd₁, -⟩ :=
    tfheRadixDivMod_decode_correct (k := 2) 2 witDivBfd 1 1 1 1 28 1 1 1 1
      (fun _ _ => by decide) ![true] witDivCBK witDivKSK (fun _ _ => witDiv_keys)
      (fun _ _ => by decide) _ _ ![0, 3] ![0, 1] (by decide) (by decide)
      (fun _ _ i => witDiv_enc ![1] 1 (by decide) _ (by fin_cases i <;> decide))
      (fun _ _ i => witDiv_enc ![2] 2 (by decide) _ (by fin_cases i <;> decide))
  obtain ⟨q₂, r₂, hq₂, hr₂, hqd₂, hrd₂, -, hz₂⟩ :=
    tfheRadixDivMod_decode_correct (k := 2) 2 witDivBfd 1 1 1 1 28 1 1 1 1
      (fun _ _ => by decide) ![true] witDivCBK witDivKSK (fun _ _ => witDiv_keys)
      (fun _ _ => by decide) _ _ ![1, 3] ![0, 0] (by decide) (by decide)
      (fun _ _ i => witDiv_enc ![1] 1 (by decide) _ (by fin_cases i <;> decide))
      (fun _ _ i => witDiv_enc ![2] 2 (by decide) _ (by fin_cases i <;> decide))
  rw [witDiv_ofDigits_two, witDiv_ofDigits_two] at hd₁ hz₂
  obtain ⟨hq1_eq, hr1_eq⟩ := hd₁ (by decide)
  obtain ⟨hq2_eq, hr2_eq⟩ := hz₂ (by decide)
  exact ⟨⟨q₁, r₁, hq₁, hr₁, hqd₁, hrd₁, hq1_eq, hr1_eq⟩,
    ⟨q₂, r₂, hq₂, hr₂, hqd₂, hrd₂, hq2_eq, hr2_eq⟩⟩

end RadixWitnesses

section RadixNoiseWitnesses

open ProbabilityTheory Cslib.Crypto Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal

private theorem abs_rademacherVal_le (b : Bool) : |rademacherVal b| ≤ (5 : ℤ) := by
  cases b <;> decide

private noncomputable def witRadixSInLaw : PMF (Fin 2 → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => if b then ![true, false] else ![false, true]

private noncomputable def witRadixSRLWELaw : PMF (Negacyclic ℤ 8) :=
  (PMF.pi fun _ : Fin 8 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun r => rademacherVal (ω r)

private noncomputable def witRadixVecErrLaw : PMF (Fin 2 → ℤ) :=
  (PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map fun ω i => rademacherVal (ω i)

private noncomputable def witRadixCinErrLaw : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map rademacherVal

private noncomputable def witRadixBKLaw :=
  bkErrLawOfCoeff (n := 2) (d := 8) (ℓ := 31) rademacherVal (fun _ _ => PMF.uniformOfFintype Bool)

private noncomputable def witRadixPFKSLaw :=
  pfksErrLawOfCoeff (n := 8) (d := 8) (ℓ := 31) rademacherVal (fun _ => PMF.uniformOfFintype Bool)

private noncomputable def witRadixKSKLaw : PMF (Fin 8 → Fin 31 → ℤ) :=
  (PMF.pi fun _ : Fin 8 × Fin 31 => PMF.uniformOfFintype Bool).map fun ω j r =>
    rademacherVal (ω (j, r))

private theorem witRadix_supps :
    (∀ s ∈ witRadixSInLaw.support, BitString.weight s ≤ 1) ∧
    (∀ S ∈ witRadixSRLWELaw.support, ∀ r, |S.coeffs r| ≤ (1 : ℤ)) ∧
    (∀ e ∈ witRadixVecErrLaw.support, ∀ i, |e i| ≤ (5 : ℤ)) ∧
    (∀ e ∈ witRadixCinErrLaw.support, |e| ≤ (5 : ℤ)) ∧
    (∀ err ∈ witRadixBKLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ (5 : ℤ) ∧ |(err.2 i j).coeffs r| ≤ (5 : ℤ)) ∧
    (∀ err ∈ witRadixPFKSLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ (5 : ℤ)) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ (5 : ℤ)) ∧
    (∀ err ∈ witRadixKSKLaw.support, ∀ j r, |err j r| ≤ (5 : ℤ)) :=
  ⟨fun _ h => by
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      cases b <;> decide,
   fun _ h r => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      change |rademacherVal (ω r)| ≤ (1 : ℤ)
      cases ω r <;> decide,
   fun _ h i => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact abs_rademacherVal_le (ω i),
   fun _ h => by
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact abs_rademacherVal_le b,
   fun _ h _ _ _ => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact ⟨abs_rademacherVal_le _, abs_rademacherVal_le _⟩,
   fun _ h => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact ⟨fun _ _ _ => abs_rademacherVal_le _, fun _ _ => abs_rademacherVal_le _⟩,
   fun _ h _ _ => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact abs_rademacherVal_le _⟩

private theorem witRadix_subgaussian_lt_one :
    let t := Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
    2 * Real.toNNReal ((2 : ℝ) * (2 * t)) +
      Real.toNNReal ((2 * 2 * 31 * 8 : ℝ) * (2 * t)) +
      Real.toNNReal (((8 + 1) * 31 * 8 : ℝ) * (2 * t)) +
      Real.toNNReal (((8 + 1) * 31 * 8 : ℝ) * (2 * t)) +
      Real.toNNReal ((8 * 31 : ℝ) * (2 * t)) < 1 := by
  intro t
  have hexp : t ≤ (1 / 2 : ℝ) ^ 18 := Real.exp_le_half_pow 18 (by norm_num)
  rw [← NNReal.coe_lt_coe]
  have ht : (0 : ℝ) ≤ t := (Real.exp_pos _).le
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (2 : ℝ) * (2 * t)),
    Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (2 * 2 * 31 * 8 : ℝ) * (2 * t)),
    Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ ((8 + 1) * 31 * 8 : ℝ) * (2 * t)),
    Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (8 * 31 : ℝ) * (2 * t))]
  linarith [show (5708 : ℝ) * (2 * (1 / 2 : ℝ) ^ 18) < 1 by norm_num]

private theorem witRadix_hsub :
    HasSubgaussianMGF (fun x => (rademacherVal x : ℝ)) ((1 : ℝ≥0) ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure :=
  Probability.PMF.hasSubgaussianMGF_fairBoolCoin

private theorem witRadix_odd : Odd 2147483647 := ⟨1073741823, by decide⟩

-- W1 (Add): `k = 2, B = 2, d = 8, n = 2, q = 2 ^ 31 - 1`, `a = 3, b = 3`, `< 1` & `= 1`.
example :
    let q := 2147483647
    (tfheRadixAddDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        witRadixVecErrLaw witRadixVecErrLaw witRadixCinErrLaw witRadixBKLaw witRadixPFKSLaw
        witRadixPFKSLaw witRadixKSKLaw ![1, 1] ![1, 1] 0).succProbability < 1 ∧
    (tfheRadixAddDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        witRadixVecErrLaw witRadixVecErrLaw (witRadixCinErrLaw.map (· + ((q / 4 : ℕ) : ℤ)))
        witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
        ![1, 1] ![1, 1] 0).succProbability = 1 := by
  obtain ⟨hs, hS, hV, hC, hBK, hPF, hKS⟩ := witRadix_supps
  have hlt := succProbability_tfheRadixAddDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    2 5 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw rademacherVal
    (fun _ => PMF.uniformOfFintype Bool) (fun _ => PMF.uniformOfFintype Bool) 1 witRadixCinErrLaw
    rademacherVal (fun _ _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ _ => witRadix_hsub)
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub)
    ![1, 1] ![1, 1] 0 (by decide) (by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => witRadix_odd) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun h => absurd h (by decide)) 0 0 0
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hC)
  have heq := succProbability_tfheRadixAddDecodeErrorGame_shift_eq_one
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    2 5 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw
    witRadixVecErrLaw witRadixVecErrLaw witRadixCinErrLaw witRadixBKLaw witRadixPFKSLaw
    witRadixPFKSLaw witRadixKSKLaw ![1, 1] ![1, 1] (by decide) (by decide)
    (fun _ => by decide) (fun _ => witRadix_odd) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun h => absurd h (by decide)) (fun _ => hs) (fun _ => hS) (fun _ => hV) (fun _ => hV)
    hC (fun _ => hBK) (fun _ => hPF) (fun _ => hPF) (fun _ => hKS)
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witRadix_subgaussian_lt_one, heq⟩

-- W1 (Sub): `k = 2, B = 2, d = 8, n = 2, q = 2 ^ 31 - 1`, `a = 2, b = 1`, `< 1` & `= 1`.
example :
    let q := 2147483647
    (tfheRadixSubDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw
        witRadixKSKLaw ![0, 1] ![1, 0]).succProbability < 1 ∧
    (tfheRadixSubDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        (witRadixVecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 4 : ℕ) : ℤ)))
        witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
        ![0, 1] ![1, 0]).succProbability = 1 := by
  obtain ⟨hs, hS, hV, -, hBK, hPF, hKS⟩ := witRadix_supps
  have hlt := succProbability_tfheRadixSubDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw rademacherVal
    (fun _ => PMF.uniformOfFintype Bool) (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ _ => witRadix_hsub)
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub)
    ![0, 1] ![1, 0] (fun h => absurd h (by decide)) (by decide) (by decide)
    (fun _ => by decide) (fun _ => witRadix_odd) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun h => absurd h (by decide)) 0 0
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
  have heq := succProbability_tfheRadixSubDecodeErrorGame_shift_eq_one
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    (by decide) 2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw
    witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw
    witRadixKSKLaw ![0, 1] ![1, 0] (by decide) (by decide) (by decide) (by decide)
    witRadix_odd (by decide) (by decide) (by decide) (by decide) (by decide)
    hs hS hV hV hBK hPF hPF hKS
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witRadix_subgaussian_lt_one, heq⟩

-- W1 (Lt): `k = 2, B = 2, d = 8, n = 2, q = 2 ^ 31 - 1`, `a = 2, b = 3`, `< 1` & `= 1`.
example :
    let q := 2147483647
    (tfheRadixLtDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw
        witRadixKSKLaw ![0, 1] ![1, 1]).succProbability < 1 ∧
    (tfheRadixLtDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        (witRadixVecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 4 : ℕ) : ℤ)))
        witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
        ![0, 1] ![1, 1]).succProbability = 1 := by
  obtain ⟨hs, hS, hV, -, hBK, hPF, hKS⟩ := witRadix_supps
  have hlt := succProbability_tfheRadixLtDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw rademacherVal
    (fun _ => PMF.uniformOfFintype Bool) (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ _ => witRadix_hsub)
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub)
    ![0, 1] ![1, 1] (by decide) (by decide)
    (fun _ => by decide) (fun _ => witRadix_odd) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    0 0 (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
  have heq := succProbability_tfheRadixLtDecodeErrorGame_shift_eq_one
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    (by decide) 2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw
    witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw
    witRadixKSKLaw ![0, 1] ![1, 1] (by decide) (by decide) (by decide)
    (by simp [Nat.ofDigits]) (by decide) witRadix_odd (by decide) (by decide)
    (by decide) (by decide) (by decide) hs hS hV hV hBK hPF hPF hKS
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witRadix_subgaussian_lt_one, heq⟩

-- W1a (Mul): `k = 2, B = 2, d = 8, n = 2, q = 2 ^ 31 - 1`, `a = 2, b = 3`, `< 1` & `= 1`.
example :
    let q := 2147483647
    (tfheRadixMulDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw
        witRadixKSKLaw ![0, 1] ![1, 1]).succProbability < 1 ∧
    (tfheRadixMulDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        (witRadixVecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 4 : ℕ) : ℤ)))
        witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
        ![0, 1] ![1, 1]).succProbability = 1 := by
  obtain ⟨hs, hS, hV, -, hBK, hPF, hKS⟩ := witRadix_supps
  have hlt := succProbability_tfheRadixMulDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw rademacherVal
    (fun _ => PMF.uniformOfFintype Bool) (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ _ => witRadix_hsub)
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub)
    ![0, 1] ![1, 1] (by decide) (by decide) (fun _ => by decide) (fun _ => witRadix_odd)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun _ h => absurd h (by decide)) (fun _ => by decide) 0 0
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
  have heq := succProbability_tfheRadixMulDecodeErrorGame_shift_eq_one
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    (by decide) 2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw
    witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
    ![0, 1] ![1, 1] (by decide) (by decide) (by decide) ⟨0, by decide⟩ (by decide) witRadix_odd
    (by decide) (by decide) (by decide) (by decide) (by decide) hs hS hV hV hBK hPF hPF hKS
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witRadix_subgaussian_lt_one, heq⟩

-- W1b (Max): `k = 2, B = 2, d = 8, n = 2, q = 2 ^ 31 - 1`, `a = 2, b = 1`, `< 1` & `= 1`.
example :
    let q := 2147483647
    (tfheRadixMaxDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw
        witRadixKSKLaw ![0, 1] ![1, 0]).succProbability < 1 ∧
    (tfheRadixMaxDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        (witRadixVecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 4 : ℕ) : ℤ)))
        witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
        ![0, 1] ![1, 0]).succProbability = 1 := by
  obtain ⟨hs, hS, hV, -, hBK, hPF, hKS⟩ := witRadix_supps
  have hlt := succProbability_tfheRadixMaxDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw rademacherVal
    (fun _ => PMF.uniformOfFintype Bool) (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ _ => witRadix_hsub)
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub)
    ![0, 1] ![1, 0] (by decide) (by decide) (fun _ => by decide) (fun _ => witRadix_odd)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun _ h => absurd h (by decide)) (fun _ => by decide) 0 0
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
  have heq := succProbability_tfheRadixMaxDecodeErrorGame_shift_eq_one
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    (by decide) 2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw
    witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
    ![0, 1] ![1, 0] (by decide) (by decide) (by decide) (by simp [Nat.ofDigits])
    (by decide) witRadix_odd (by decide) (by decide) (by decide) (by decide) (by decide)
    hs hS hV hV hBK hPF hPF hKS
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witRadix_subgaussian_lt_one, heq⟩

-- W1c (SignedAdd): `k = 2, B = 2, d = 8, n = 2, q = 2 ^ 31 - 1`, `a = 0, b = 1`, `< 1` & `= 1`.
example :
    let q := 2147483647
    (tfheSignedAddDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw
        witRadixKSKLaw ![0, 0] ![1, 0]).succProbability < 1 ∧
    (tfheSignedAddDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        (witRadixVecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 4 : ℕ) : ℤ)))
        witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
        ![0, 0] ![1, 0]).succProbability = 1 := by
  obtain ⟨hs, hS, hV, -, hBK, hPF, hKS⟩ := witRadix_supps
  have hlt := succProbability_tfheSignedAddDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw rademacherVal
    (fun _ => PMF.uniformOfFintype Bool) (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ _ => witRadix_hsub)
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub)
    ![0, 0] ![1, 0] (by decide) (by decide) (fun _ => by decide) (fun _ => by decide)
    (fun _ => witRadix_odd) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) 0 0
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
  have heq := succProbability_tfheSignedAddDecodeErrorGame_shift_eq_one
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    (by decide) 2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw
    witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
    ![0, 0] ![1, 0] (by decide) (by decide) (by decide) (by decide) (by decide) witRadix_odd
    (by decide) (by decide) (by decide) (by decide) (by decide) hs hS hV hV hBK hPF hPF hKS
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witRadix_subgaussian_lt_one, heq⟩

-- W1d (SignedLt): `k = 2, B = 2, d = 8, n = 2, q = 2 ^ 31 - 1`, `a = 0, b = 1`, `< 1` & `= 1`.
example :
    let q := 2147483647
    (tfheSignedLtDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw
        witRadixKSKLaw ![0, 0] ![1, 0]).succProbability < 1 ∧
    (tfheSignedLtDecodeErrorGame q 2 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        (witRadixVecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 4 : ℕ) : ℤ)))
        witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
        ![0, 0] ![1, 0]).succProbability = 1 := by
  obtain ⟨hs, hS, hV, -, hBK, hPF, hKS⟩ := witRadix_supps
  have hlt := succProbability_tfheSignedLtDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw rademacherVal
    (fun _ => PMF.uniformOfFintype Bool) (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ _ => witRadix_hsub)
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub)
    ![0, 0] ![1, 0] (by decide) (by decide) (fun _ => by decide) (fun _ => by decide)
    (fun _ => witRadix_odd) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (fun _ => by decide) (fun _ => by decide) 0 0
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
  let a0 : Fin 2 → ℕ := ![0, 0]
  let b0 : Fin 2 → ℕ := ![1, 0]
  have hup : Function.update a0 ⟨0, Nat.pos_of_ne_zero (by decide : (2 : ℕ) ≠ 0)⟩
      (a0 ⟨0, Nat.pos_of_ne_zero (by decide : (2 : ℕ) ≠ 0)⟩ + 1) = b0 := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have hflip : decide (signedOfDigits 2 a0 < signedOfDigits 2 b0) ≠
      decide (signedOfDigits 2 (Function.update a0 ⟨0, Nat.pos_of_ne_zero (by decide : (2 : ℕ) ≠ 0)⟩
          (a0 ⟨0, Nat.pos_of_ne_zero (by decide : (2 : ℕ) ≠ 0)⟩ + 1)) < signedOfDigits 2 b0) := by
    rw [hup]
    simp [a0, b0, signedOfDigits, Nat.ofDigits]
  have heq := succProbability_tfheSignedLtDecodeErrorGame_shift_eq_one
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    (by decide) 2 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw
    witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
    a0 b0 (by decide) (by decide) (by decide) hflip (by decide) (by decide) witRadix_odd
    (by decide) (by decide) (by decide) (by decide) (by decide) hs hS hV hV hBK hPF hPF hKS
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witRadix_subgaussian_lt_one, heq⟩

-- W1e (DivMod, `b_val ≠ 0` and totalized `b_val = 0`): `w = 1, k = 2, d = 8, n = 2`,
-- `q = 2 ^ 31 - 1`, `a = 2`, `b ∈ {1, 0}`, `< 1` sub-Gaussian tail & exact `= 1` shift failure.
private theorem witRadix_divMod (b : Fin 2 → ℕ) (hb : ∀ i, b i < 2) :
    let q := 2147483647
    (tfheRadixDivModDecodeErrorGame q 1 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw
        witRadixKSKLaw ![0, 1] b).succProbability < 1 ∧
    (tfheRadixDivModDecodeErrorGame q 1 1 1 1 1 31 witRadixSInLaw witRadixSRLWELaw
        (witRadixVecErrLaw.map fun e => Function.update e 0 (e 0 + ((q / 4 : ℕ) : ℤ)))
        witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
        ![0, 1] b).succProbability = 1 := by
  obtain ⟨hs, hS, hV, -, hBK, hPF, hKS⟩ := witRadix_supps
  have hlt := succProbability_tfheRadixDivModDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    1 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw rademacherVal
    (fun _ => PMF.uniformOfFintype Bool) (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    rademacherVal (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ _ => witRadix_hsub) (fun _ _ _ => witRadix_hsub) (fun _ _ _ _ => witRadix_hsub)
    (fun _ _ _ => witRadix_hsub) (fun _ _ _ => witRadix_hsub) (fun _ _ _ => witRadix_hsub)
    ![0, 1] b (fun _ => by decide) (fun _ => hb) (fun _ _ => by decide)
    (fun _ _ => witRadix_odd) (fun _ _ => by decide) (fun _ _ => by decide)
    (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide) 0 0
    (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hs)
    (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS)
  have heq := succProbability_tfheRadixDivModDecodeErrorGame_shift_eq_one
    (n := 2) (d := 8) (q := 2147483647) (ℓ_br := 31) (ℓ_ks := 31) (ℓ_pf := 31) (k := 2)
    (by decide) 1 5 1 1 1 1 31 1 1 5 5 5 witRadixSInLaw witRadixSRLWELaw
    witRadixVecErrLaw witRadixVecErrLaw witRadixBKLaw witRadixPFKSLaw witRadixPFKSLaw witRadixKSKLaw
    ![0, 1] b (by decide) hb (by decide) (by decide) witRadix_odd
    (by decide) (by decide) (by decide) (by decide) (by decide) hs hS hV hV hBK hPF hPF hKS
  simp only [OfNat.ofNat_ne_zero, one_ne_zero, or_self, ↓reduceIte, zero_add] at hlt
  exact ⟨hlt.trans_lt witRadix_subgaussian_lt_one, heq⟩

example := witRadix_divMod ![1, 0] (by decide)
example := witRadix_divMod ![0, 0] (by decide)

end RadixNoiseWitnesses

/-! ### 11. Parameter-Guard Regression Witnesses (`TreePBS`, `PublicFuncKS`, `PBSmanyLUTNoise`) -/

section SoundnessGuardWitnesses

open scoped NNReal

-- TreePBS: dead-zone-free partition of unity at `B = 4 ∣ d = 8`, nonzero `treeLeafLUT` across
-- `[0, 2 * d)`, and type-level exclusion of `B > d` (`4 ∤ 2`) and non-divisible `B < d` (`5 ∤ 8`).
example :
    (∀ r : Fin 8, (∑ j : Fin 4, (treeBlockPoly 4 8 64 (by decide) j).coeffs r) = 1) ∧
    (∀ x : ZMod (2 * 8),
      treeLeafLUT 4 8 (by decide) (fun j : Fin 4 => ((j.val + 1 : ℕ) : ZMod 64)) x ≠ 0) ∧
    IsEmpty (TreePFKSKey 1 2 64 3 4) ∧
    IsEmpty (TreePFKSKey 1 8 64 3 5) := by
  refine ⟨fun r => ?_, fun x => ?_, ⟨fun k => absurd k.dvd (by decide)⟩,
    ⟨fun k => absurd k.dvd (by decide)⟩⟩
  · fin_cases r <;> decide
  · fin_cases x <;> decide

-- TreePBS / TreePBSNoise: external `k = 1, B = 2 ∣ d = 8` decoding and PBS count via `TreePFKSKey`,
-- plus `k = 0, B = 1 ∣ d = 8` boundary witness for `treePBSFailureGame`.
example (sRLWE₀ : PMF (Negacyclic (ZMod 16) 8)) :
    let bk1 : Fin 0 → RGSWCiphertext 8 (2 ^ 16) 0 := Fin.elim0
    let ksk1 : LWEKeySwitchKey 8 0 (2 ^ 16) 0 := ⟨fun _ => Fin.elim0⟩
    let pfks1 : TreePFKSKey 0 8 (2 ^ 16) 0 2 := ⟨by decide, fun _ => ⟨Fin.elim0, ⟨Fin.elim0⟩⟩⟩
    let tbl1 : (Fin 1 → Fin 2) → ZMod (2 ^ 16) := fun x =>
      if x 0 = 0 then ((1 * (2 ^ 16 / 4) : ℕ) : ZMod (2 ^ 16))
      else ((3 * (2 ^ 16 / 4) : ℕ) : ZMod (2 ^ 16))
    let dig1 : Fin 1 → LWECiphertext 0 (2 ^ 16) := fun _ =>
      ⟨Fin.elim0, ((6 * (2 ^ 16 / 16) : ℕ) : ZMod (2 ^ 16))⟩
    (treePBSWithCount 0 0 0 bk1 ksk1 pfks1 dig1 tbl1).2 = 1 ∧
    ZMod.modulusSwitch 4
      ((treePBS 0 0 0 bk1 ksk1 pfks1 dig1 tbl1).phase (binarySecret (2 ^ 16) Fin.elim0)) =
        (3 : ZMod 4) ∧
    (treePBSFailureGame (n := 0) (d := 8) (ℓ_br := 0) (ℓ_ks := 0) (ℓ_pf := 0) (B := 1) (k := 0)
      (p := 4) (by decide) 16 0 0 0 (PMF.pure Fin.elim0) sRLWE₀ Fin.elim0
      (PMF.pure (Fin.elim0, Fin.elim0)) (PMF.pure fun _ => Fin.elim0)
      (fun _ => PMF.pure (Fin.elim0, Fin.elim0)) Fin.elim0
      (fun _ => ((3 * (16 / 4) : ℕ) : ZMod 16)) (3 : ZMod 4)).succProbability = 0 := by
  intro bk1 ksk1 pfks1 tbl1 dig1
  have hval6 : (6 : ZMod (2 * 8)).val = 6 := by decide
  have hval3 : (3 : ZMod 4).val = 3 := by decide
  have hflat1 : ∀ i : Fin 1, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 0 + (1 + (BitString.weight (Fin.elim0 : Fin 0 → Bool) : ℚ)) / 2 →
      ((![1] : Fin 1 → Fin 2) i).val * (8 / 2) ≤ ((6 : ZMod (2 * 8)) + (δ : ZMod (2 * 8))).val ∧
        ((6 : ZMod (2 * 8)) + (δ : ZMod (2 * 8))).val <
          (((![1] : Fin 1 → Fin 2) i).val + 1) * (8 / 2) := by
    intro i δ hδ
    have hi : (![1] : Fin 1 → Fin 2) i = 1 := by
      fin_cases i
      rfl
    rw [hi]
    have hδ0 : δ = 0 := by
      have habs : |(δ : ℚ)| ≤ 1 / 2 := by
        simpa [show BitString.weight (Fin.elim0 : Fin 0 → Bool) = 0 by decide] using hδ
      have ⟨hl, hr⟩ := abs_le.mp habs
      have h1 : (-1 : ℤ) < δ := by exact_mod_cast (by linarith : (-1 : ℚ) < δ)
      have h2 : δ < 1 := by exact_mod_cast (by linarith : (δ : ℚ) < 1)
      omega
    subst hδ0
    decide
  have hdec1 := treePBS_decode_correct (p := 4) 0 0 0 0 0 0
    (fun _ hn => (hn rfl).elim) (fun _ h => h.elim (fun hn => (hn rfl).elim) (by omega))
    (fun h2 => by omega) (1 : Negacyclic (ZMod (2 ^ 16)) 8) Fin.elim0 bk1 Fin.elim0 Fin.elim0
    (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
    ksk1 (fun _ r => Fin.elim0 r) (fun _ h => h.elim (fun hn => (hn rfl).elim) (by omega))
    (fun _ h => h.elim (fun hn => (hn rfl).elim) (by omega))
    pfks1 (fun _ i => Fin.elim0 i) (fun _ r => Fin.elim0 r)
    (fun h2 => by omega) (fun h2 => by omega) (fun h2 => by omega)
    dig1 tbl1 ![1] (fun _ => (6 : ZMod (2 * 8))) (fun _ => (6 * (2 ^ 16 / 16) : ℕ)) (fun _ => 0)
    (3 : ZMod 4) (fun _ => by simp [dig1, LWECiphertext.phase])
    (fun _ => by
      simp only [hval6]
      norm_num) hflat1 (by simp [tbl1, hval3])
    (by
      simp only [treePBSNoiseBound, pbsNoiseBound]
      norm_num)
  have hgame0 := succProbability_treePBSFailureGame_le
    (n := 0) (d := 8) (q := 16) (ℓ_br := 0) (ℓ_ks := 0) (ℓ_pf := 0) (B := 1) (k := 0) (p := 4)
    (by decide) 0 0 0 0 0 0 0 Fin.elim0 (PMF.pure Fin.elim0) sRLWE₀ Fin.elim0
    (PMF.pure (Fin.elim0, Fin.elim0)) (PMF.pure fun _ => Fin.elim0)
    (fun _ => PMF.pure (Fin.elim0, Fin.elim0))
    (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => by omega)
    Fin.elim0 (fun _ => ((3 * (16 / 4) : ℕ) : ZMod 16)) Fin.elim0 Fin.elim0 Fin.elim0 (3 : ZMod 4)
    (fun i => i.elim0) (fun i => i.elim0) (by simp [hval3]) (by simp [treePBSNoiseBound])
    0 Fin.elim0 0 0 (fun _ => 0)
    (fun h => (h rfl).elim) (fun i => i.elim0) (fun h => (h rfl).elim)
    (fun h => (h rfl).elim) (fun _ h => by omega)
  have hcnt : (treePBSWithCount 0 0 0 bk1 ksk1 pfks1 dig1 tbl1).2 = 1 := by
    rw [treePBSWithCount_snd]
    decide
  exact ⟨hcnt, hdec1, le_antisymm (by simpa using hgame0) zero_le⟩

-- PublicFuncKS / PublicFuncKSNoise: full-capacity `p = d = 4` non-wrapping horizontal packing,
-- `p = 0` game boundary, non-vanishing `slotBasisPoly` at `m = 2, t = 17, ζ = 2`, active
-- `lwePackSlotsPubFuncKSFailureGame` at `m = 1, t = 5`, and universal exclusion of `t ∣ 2 ^ m`.
example :
    (∀ (m t : ℕ) [Fact t.Prime] (ζ : ZMod t), IsPrimitiveRoot ζ (2 * 2 ^ m) → ¬ (t ∣ 2 ^ m)) ∧
    (letI : Fact (Nat.Prime 17) := ⟨by decide⟩
      let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
        negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
      ∀ (row : Fin 2) (col : Fin (2 ^ 2 / 2)),
        slotBasisPoly (m := 2) (t := 17) (by decide) 2 hprim row col ≠ 0) ∧
    (let s_in : Fin 1 → ZMod 65 := ![3]
      let S : Negacyclic (ZMod 65) 4 := Negacyclic.ofCoeffs ![1, 2, -1, 0]
      let pksk : PubFuncKSKey 1 4 65 2 := pubFuncKSKeyEncrypt 4 S s_in (fun _ _ => 0) (fun _ _ => 0)
      let μ : Fin 4 → ZMod 5 := ![1, 2, 3, 4]
      let cts : Fin 4 → LWECiphertext 1 65 := fun k =>
        lweEncrypt s_in ![((k.val + 1 : ℕ) : ZMod 65)]
          ((((65 / 5 : ℕ) : ℤ) * ((μ k).val : ℤ) : ℤ) : ZMod 65)
      (∀ r : Fin 4,
        ZMod.modulusSwitch 5 (((lwePackPubFuncKS le_rfl 4 pksk cts).phase S).coeffs r) = μ r) ∧
      (lwePackPubFuncKSFailureGame (n := 1) (d := 4) (q := 65) (ℓ := 2) (p := 0) (p_msg := 5)
        (Nat.zero_le 4) 4 (PMF.pure s_in) (PMF.pure S) (PMF.pure 0) (PMF.pure 0)
        Fin.elim0).succProbability = 0) ∧
    (letI : Fact (Nat.Prime 5) := ⟨by decide⟩
      let hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
        negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
      (lwePackSlotsPubFuncKSFailureGame (m := 1) (n := 0) (t := 5) (q := 80) (ℓ := 0)
        (by decide) (2 : ZMod 5) hprim 0 (PMF.pure Fin.elim0) (PMF.pure 1) (PMF.pure 0)
        (PMF.pure 0) (fun r c => ((r.val + c.val + 1 : ℕ) : ZMod 5))).succProbability = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m t _ ζ hprim hdvd
    have h2 : t = 2 := (Nat.prime_dvd_prime_iff_eq (Fact.out (p := t.Prime)) Nat.prime_two).mp
      (Nat.Prime.dvd_of_dvd_pow (Fact.out (p := t.Prime)) hdvd)
    subst h2
    have hpos : 0 < 2 * 2 ^ m := Nat.mul_pos two_pos (pow_pos two_pos m)
    have hlt : ζ.val < 2 := ZMod.val_lt ζ
    have hζ : ζ = 0 ∨ ζ = 1 := by
      rcases (by omega : ζ.val = 0 ∨ ζ.val = 1) with h | h
      · exact Or.inl (ZMod.val_injective 2 h)
      · exact Or.inr (ZMod.val_injective 2 h)
    rcases hζ with rfl | rfl
    · have h1 := hprim.pow_eq_one
      rw [zero_pow hpos.ne'] at h1
      exact zero_ne_one h1
    · have hd := hprim.dvd_of_pow_eq_one 1 (pow_one 1)
      have hge : 2 ≤ 2 * 2 ^ m := Nat.le_mul_of_pos_right 2 (pow_pos two_pos m)
      exact absurd (Nat.le_of_dvd one_pos hd) (by omega)
  · intro hprim row col h0
    let : Fact (Nat.Prime 17) := ⟨by decide⟩
    have h1 := congrArg (SlotBatching.batchEquiv (m := 2) (by decide) (2 : ZMod 17) hprim ∘
        castPoly (q := 17)) h0
    simp only [Function.comp_apply, map_zero, slotBasisPoly, materializePoly_eq,
      castPoly_centerLiftPoly, RingEquiv.apply_symm_apply] at h1
    have hval := congrFun (congrFun h1 row) col
    simp at hval
  · refine ⟨fun r => ?_, ?_⟩
    · refine (lwePackPubFuncKS_decode_correct (ℓ := 2) (B_ks := 0) (B_in := 0) (t := 5) 4 le_rfl
        (fun _ _ => by decide) (Negacyclic.ofCoeffs ![1, 2, -1, 0]) ![3]
        (pubFuncKSKeyEncrypt (ℓ := 2) 4 (Negacyclic.ofCoeffs ![1, 2, -1, 0]) ![3]
          (fun _ _ => 0) (fun _ _ => 0))
        (fun _ _ => 0)
        (fun _ _ => isPubFuncKSK_pubFuncKSKeyEncrypt 4 _ _ _ _)
        (fun _ _ _ _ _ => by simp)
        _ ![1, 2, 3, 4] (fun _ => 0)
        (fun k => by simp [LWECiphertext.phase, lweEncrypt])
        (fun _ => by simp) (by decide) r).trans ?_
      simp
    · have h0 := succProbability_lwePackPubFuncKSFailureGame_le
        (n := 1) (d := 4) (q := 65) (ℓ := 2) (p := 0) (p_msg := 5) (B_ks := 0) (B_in := 0)
        4 (Nat.zero_le 4) (fun h => (h rfl).elim) (PMF.pure ![3])
        (PMF.pure (Negacyclic.ofCoeffs ![1, 2, -1, 0])) (PMF.pure 0) (PMF.pure 0) Fin.elim0
        (fun h => (h rfl).elim) 0 0 (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      exact le_antisymm (by simpa using h0) zero_le
  · let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hprim : IsPrimitiveRoot (2 : ZMod 5) (2 * 2 ^ 1) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) rfl
    have h0 := succProbability_lwePackSlotsPubFuncKSFailureGame_le
      (m := 1) (n := 0) (t := 5) (q := 80) (ℓ := 0) (B_ks := 0) (B_in := 0)
      (by decide) (2 : ZMod 5) hprim (by decide) 0 (fun h => (h rfl).elim)
      (PMF.pure Fin.elim0) (PMF.pure 1) (PMF.pure 0) (PMF.pure 0)
      (fun r c => ((r.val + c.val + 1 : ℕ) : ZMod 5)) (by decide) 0 0
      (fun h => (h rfl).elim) (by simp)
    exact le_antisymm (by simpa using h0) zero_le

-- PBSmanyLUTNoise: active `p = 4` `= 0` / `= 1` linear-combination separation at
-- `d = 4, κ = 2, n = 0, q = 2 ^ 16` exercising the `[NeZero p]` guard externally.
example (sRLWE₀ : PMF (Negacyclic (ZMod (2 ^ 16)) 4)) :
    let fs : Fin 2 → ZMod (2 * (4 / 2)) → ZMod (2 ^ 16) :=
      fun _ x => ((if x.val < 2 then (1 : ℤ) else -1) : ZMod (2 ^ 16)) *
        ((2 ^ 16 / 4 : ℕ) : ZMod (2 ^ 16))
    let w : Fin 2 → ℤ := ![1, 2]
    let bk₀ : PMF ((Fin 0 → Fin 0 → Negacyclic ℤ 4) × (Fin 0 → Fin 0 → Negacyclic ℤ 4)) :=
      PMF.pure (Fin.elim0, Fin.elim0)
    let ksk₀ : PMF (Fin 4 → Fin 0 → ℤ) := PMF.pure fun _ => Fin.elim0
    (pbsManyLUTLinCombDecodeErrorGame 0 0 (PMF.pure Fin.elim0) sRLWE₀ (PMF.pure 0) bk₀ ksk₀
      fs w 3 (1 : ZMod 4)).succProbability = 0 ∧
    (pbsManyLUTLinCombDecodeErrorGame 0 0 (PMF.pure Fin.elim0) sRLWE₀
      ((PMF.pure 0).map (· + ((2 ^ 16 / 2 : ℕ) : ℤ))) bk₀ ksk₀
      fs w 3 (1 : ZMod 4)).succProbability = 1 := by
  intro fs w bk₀ ksk₀
  have hneg : ∀ r : Fin 2, IsNegacyclicLUT (4 / 2) (2 ^ 16) (fs r) := fun _ x => by
    fin_cases x <;> decide
  have hflat : ∀ r : Fin 2, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ((4 / 2 : ℕ) : ℚ) / (2 ^ 16 : ℕ) * (0 : ℕ) +
          ((3 : ZMod (2 * (4 / 2))).val : ℚ) * (((2 ^ 16 : ℕ) % (2 * (4 / 2)) : ℕ) : ℚ) /
            (2 ^ 16 : ℕ) + (1 + (0 : ℕ)) / 2 →
      fs r ((3 : ZMod (2 * (4 / 2))) + (δ : ZMod (2 * (4 / 2)))) = fs r 3 := by
    intro _ δ hδ
    have ⟨hlo, hhi⟩ := abs_le.mp hδ
    norm_num at hlo hhi
    have h1 : (-1 : ℤ) < δ := by exact_mod_cast (by linarith : (-1 : ℚ) < δ)
    have h2 : δ < 1 := by exact_mod_cast (by linarith : (δ : ℚ) < 1)
    have h0 : δ = 0 := by omega
    rw [h0]
    simp
  have h0 := succProbability_pbsManyLUTLinCombDecodeErrorGame_le
    (d := 4) (q := 2 ^ 16) (ℓ := 0) (ℓ_ks := 0) (n := 0) (κ := 2) (p := 4)
    0 0 0 0 0 0 (PMF.pure Fin.elim0) sRLWE₀ (PMF.pure 0) bk₀ ksk₀ fs w ![-1, -1] 3 (1 : ZMod 4)
    0 0 0 0 (fun _ _ => by decide) (fun _ _ h => (h rfl).elim) (fun _ _ h => (h rfl).elim)
    (fun _ r _ => hneg r) (fun _ r _ => hflat r)
    (fun _ => ⟨fun r _ => by fin_cases r <;> decide, by decide, by decide⟩)
    (fun _ _ => by decide)
    (fun _ _ => by
      rw [PMF.toOuterMeasure_pure_apply]
      simp [show BitString.weight (Fin.elim0 : Fin 0 → Bool) = 0 by decide])
    (fun _ _ => by simp)
    (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun _ _ i => i.elim0)
    (fun _ _ h => (h rfl).elim)
  have h1 := succProbability_pbsManyLUTLinCombDecodeErrorGame_shift_eq_one
    (d := 4) (q := 2 ^ 16) (ℓ := 0) (ℓ_ks := 0) (n := 0) (κ := 2) (p := 4)
    0 0 0 0 0 0 (PMF.pure Fin.elim0) sRLWE₀ (PMF.pure 0) bk₀ ksk₀
    (by decide) (by decide) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
    (fun _ h => by
      simp only [PMF.mem_support_pure_iff] at h
      subst h
      decide)
    (fun _ h => by
      simp only [PMF.mem_support_pure_iff] at h
      subst h
      simp)
    (fun _ _ i => i.elim0) (fun h => (h rfl).elim)
    fs w ![-1, -1] (fun r _ => hneg r) 3 (1 : ZMod 4)
    (fun r _ => by fin_cases r <;> decide) (by decide) (by decide)
    (fun r _ δ hδ => hflat r δ (by
      have hqmod : ((2 ^ 16 : ℕ) % 2 : ℕ) = 0 := by decide
      simpa [hqmod] using hδ))
    (by decide)
  exact ⟨le_antisymm (by simpa using h0) zero_le, h1⟩

-- PBSmanyLUTNoise: `[NeZero p]` excludes `p = 0`, plus `p = 1` and `w = 0` boundary games.
example (sRLWE₀ : PMF (Negacyclic (ZMod (2 ^ 16)) 4)) :
    let fs : Fin 2 → ZMod (2 * (4 / 2)) → ZMod (2 ^ 16) := fun _ _ => 7
    let bk₀ : PMF ((Fin 0 → Fin 0 → Negacyclic ℤ 4) × (Fin 0 → Fin 0 → Negacyclic ℤ 4)) :=
      PMF.pure (Fin.elim0, Fin.elim0)
    let ksk₀ : PMF (Fin 4 → Fin 0 → ℤ) := PMF.pure fun _ => Fin.elim0
    IsEmpty (NeZero 0) ∧
    (pbsManyLUTLinCombDecodeErrorGame 0 0 (PMF.pure Fin.elim0) sRLWE₀ (PMF.pure 0) bk₀ ksk₀
      fs ![1, 2] 3 (0 : ZMod 1)).succProbability = 0 ∧
    (pbsManyLUTLinCombDecodeErrorGame 0 0 (PMF.pure Fin.elim0) sRLWE₀ (PMF.pure 0) bk₀ ksk₀
      fs 0 3 (0 : ZMod 4)).succProbability = 0 := by
  intro fs bk₀ ksk₀
  have hp1 := succProbability_pbsManyLUTLinCombDecodeErrorGame_le
    (d := 4) (q := 2 ^ 16) (ℓ := 0) (ℓ_ks := 0) (n := 0) (κ := 2) (p := 1)
    0 0 0 0 0 0 (PMF.pure Fin.elim0) sRLWE₀ (PMF.pure 0) bk₀ ksk₀ fs ![1, 2] 0 3 (0 : ZMod 1)
    0 0 0 0 (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
    (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
    (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
    (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  have hw0 := succProbability_pbsManyLUTLinCombDecodeErrorGame_le
    (d := 4) (q := 2 ^ 16) (ℓ := 0) (ℓ_ks := 0) (n := 0) (κ := 2) (p := 4)
    0 0 0 0 0 0 (PMF.pure Fin.elim0) sRLWE₀ (PMF.pure 0) bk₀ ksk₀ fs 0 0 3 (0 : ZMod 4)
    0 0 0 0 (fun _ ⟨_, h⟩ => (h rfl).elim) (fun _ ⟨_, h⟩ => (h rfl).elim)
    (fun _ ⟨_, h⟩ => (h rfl).elim) (fun _ _ h => (h rfl).elim) (fun _ _ h => (h rfl).elim)
    (fun _ => ⟨fun _ h => (h rfl).elim, by simp, by simp⟩)
    (fun _ ⟨_, h⟩ => (h rfl).elim) (fun _ ⟨_, h⟩ => (h rfl).elim)
    (fun _ ⟨_, h⟩ => (h rfl).elim) (fun _ ⟨_, h⟩ => (h rfl).elim)
    (fun _ ⟨_, h⟩ => (h rfl).elim)
  exact ⟨⟨fun h => h.out rfl⟩, le_antisymm (by simpa using hp1) zero_le,
    le_antisymm (by simpa using hw0) zero_le⟩

end SoundnessGuardWitnesses

section NativeWoPPBSWitnesses

open Cslib.Crypto

private def wit17S : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 2]
private def wit17E : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]

private def wit17BK_R : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) :=
  [([([1, 2], [14, 2]), ([2, 2], [12, 15]), ([3, 2], [1, 10])],
    [([1, 2], [16, 4]), ([1, 3], [0, 5]), ([1, 4], [10, 6])])]

private def wit17CBK_R := (wit17BK_R,
  ([[([1, 2], [0, 15]), ([2, 2], [14, 9]), ([3, 2], [2, 2])],
    [([1, 2], [16, 13]), ([2, 2], [10, 1]), ([3, 2], [3, 4])]],
   [([1, 2], [0, 15]), ([1, 3], [14, 9]), ([1, 4], [2, 2])]),
  ([[([1, 2], [2, 0]), ([2, 2], [5, 0]), ([3, 2], [0, 0])],
    [([1, 2], [3, 0]), ([2, 2], [9, 0]), ([3, 2], [16, 0])]],
   [([1, 2], [2, 0]), ([1, 3], [5, 0]), ([1, 4], [0, 0])]))

private def wit17KSK_R : List (List (List ℕ × ℕ)) :=
  [[([1], 2), ([2], 5), ([3], 0)], [([2], 3), ([3], 9), ([4], 16)]]

private def wit17MkPFKS (out : Negacyclic (ZMod 17) 2) : PrivFuncKSKey 2 2 17 3 :=
  { maskKeys := fun i => ⟨fun j =>
      ⟨Negacyclic.ofCoeffs ![j.val + 1, 2],
       (2 ^ (j.val * 2) : ZMod 17) • ((castPoly (q := 17) wit17S).coeffs i • out) +
         castPoly wit17E⟩⟩
    bodyKey := ⟨fun j =>
      ⟨Negacyclic.ofCoeffs ![1, j.val + 2],
       (2 ^ (j.val * 2) : ZMod 17) • out + castPoly wit17E⟩⟩ }

private def wit17CBK : CircuitBootKey 1 2 17 3 3 :=
  { bk := fun _ => rgswEncrypt 2 (castPoly (q := 17) wit17S) 1
      (fun j => Negacyclic.ofCoeffs ![j.val + 1, 2])
      (fun j => Negacyclic.ofCoeffs ![1, j.val + 2]) (fun _ => wit17E) (fun _ => wit17E)
    pfksMask := wit17MkPFKS (-castPoly wit17S)
    pfksBody := wit17MkPFKS 1 }

private def wit17KSK : LWEKeySwitchKey 2 1 17 3 :=
  ⟨fun j r => ⟨![(r.val + j.val + 1 : ZMod 17)],
    (2 ^ (r.val * 2) : ZMod 17) * (castPoly (q := 17) wit17S).coeffs j + 1⟩⟩

private theorem wit17_mul (a b : Fin 2 → ZMod 17) :
    negacyclicMul a b = ![a 0 * b 0 - a 1 * b 1, a 0 * b 1 + a 1 * b 0] :=
  funext fun i => by
    fin_cases i <;> (
      simp [negacyclicMul, -rotMatrix_mulVec, rotMatrix, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
      ring)

private theorem wit17_mapS : (castPoly (q := 17) wit17S).coeffs = ![1, 2] :=
  funext fun i => by fin_cases i <;> simp [castPoly, wit17S, coeffs_mapPoly]

private theorem wit17_mapE : (castPoly (q := 17) wit17E).coeffs = ![1, 0] :=
  funext fun i => by fin_cases i <;> simp [castPoly, wit17E, coeffs_mapPoly]

private theorem wit17_one : (1 : Negacyclic (ZMod 17) 2).coeffs = ![1, 0] :=
  funext fun i => by fin_cases i <;> simp [Negacyclic.coeffs_one]

private theorem wit17_cbk_eq : circuitBootKeyResidues wit17CBK = wit17CBK_R := by
  have hbk : bkResidues wit17CBK.bk = wit17BK_R := by
    simp only [bkResidues, rgswResidues, ctResidues, polyResidues, rgswEncrypt_maskPart,
      rgswEncrypt_bodyPart, neg_mul, one_mul, smul_neg, Negacyclic.coeffs_ofCoeffs,
      List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero,
      Negacyclic.coeffs_add, Negacyclic.coeffs_mul, wit17_mapS, Nat.succ_eq_add_one, Nat.reduceAdd,
      wit17_mul, mul_one, Matrix.cons_val_one, Negacyclic.coeffs_neg, Negacyclic.coeffs_smul,
      Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.neg_cons, Matrix.neg_empty,
      Matrix.add_cons, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_add_empty, wit17_mapE,
      Pi.add_apply, add_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add,
      zero_mul, pow_zero, neg_add_cancel_right, add_neg_cancel_right, Fin.val_succ, Nat.cast_add,
      Nat.cast_one, Fin.val_eq_zero, Nat.reduceMul, wit17_one, mul_zero, wit17BK_R, wit17CBK]
    decide
  have hpm : privFuncKSKResidues wit17CBK.pfksMask = wit17CBK_R.2.1 := by
    simp only [privFuncKSKResidues, kskFamilyResidues, kskResidues, ctResidues, polyResidues,
      List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_fin_one, List.ofFn_zero, coeffs_mapPoly, eq_intCast, smul_neg,
      Negacyclic.coeffs_add,
      Nat.succ_eq_add_one, Nat.reduceAdd,
      wit17_mapE, Pi.add_apply, add_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Nat.cast_zero, zero_add, zero_mul, pow_zero, one_mul, Fin.val_succ, Nat.cast_add,
      Nat.cast_one, Fin.val_eq_zero,
      Prod.mk.injEq, List.cons.injEq, and_true, wit17S, wit17MkPFKS,
      wit17CBK_R, wit17CBK]
    repeat' (first | refine ⟨?_, ?_⟩ | decide)
  have hpb : privFuncKSKResidues wit17CBK.pfksBody = wit17CBK_R.2.2 := by
    simp only [privFuncKSKResidues, kskFamilyResidues, kskResidues, ctResidues, polyResidues,
      List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_fin_one, List.ofFn_zero, coeffs_mapPoly, eq_intCast, Negacyclic.coeffs_add,
      Negacyclic.coeffs_smul,
      wit17_one, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.smul_cons, smul_eq_mul, mul_one,
      mul_zero, Matrix.smul_empty, wit17_mapE, Pi.add_apply, add_zero, ZMod.val_zero,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add, zero_mul, pow_zero, one_mul,
      Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.val_eq_zero, Nat.reduceMul, Int.cast_one,
      Int.cast_ofNat, Prod.mk.injEq, List.cons.injEq, and_true, ZMod.val_eq_zero, wit17S,
      wit17MkPFKS, wit17CBK_R, wit17CBK]
    repeat' (first | refine ⟨?_, ?_⟩ | decide)
  exact Prod.ext hbk (Prod.ext hpm hpb)

-- Active `q = 17` equivalence and concrete output pins for `wopPBSResidues` and
-- `wopPBSVerticalResidues` over non-negacyclic `![3, 11, 5, 14]`.
example :
    let table : Fin 4 → ZMod 17 := ![3, 11, 5, 14]
    let ct : LWECiphertext 1 17 := ⟨![3], 9⟩
    let tbl := [3, 11, 5, 14]
    let ctR := ([3], 9)
    table 0 ≠ -table 2 ∧
      circuitBootKeyResidues wit17CBK = wit17CBK_R ∧ lweKSKResidues wit17KSK = wit17KSK_R ∧
      (List.ofFn fun i => (table i).val) = tbl ∧ lweCtResidues ct = ctR ∧
      wopPBSResidues 2 17 2 2 2 2 3 3 3 2 3 (circuitBootKeyResidues wit17CBK)
          (lweKSKResidues wit17KSK) (List.ofFn fun i => (table i).val) (lweCtResidues ct) =
        lweCtResidues (wopPBS 2 2 2 2 3 2 wit17CBK wit17KSK table ct) ∧
      wopPBSVerticalResidues 2 17 1 1 2 2 2 3 3 3 2 3 (circuitBootKeyResidues wit17CBK)
          (lweKSKResidues wit17KSK) (List.ofFn fun i => (table i).val) (lweCtResidues ct) =
        lweCtResidues (wopPBSVertical 1 1 2 2 2 3 2 wit17CBK wit17KSK table ct) ∧
      extractBitsResidues 2 17 2 2 2 3 3 wit17BK_R wit17KSK_R ctR = [([16], 5), ([0], 13)] ∧
      wopPBSResidues 2 17 2 2 2 2 3 3 3 2 3 wit17CBK_R wit17KSK_R tbl ctR = ([3], 16) ∧
      wopPBSVerticalResidues 2 17 1 1 2 2 2 3 3 3 2 3 wit17CBK_R wit17KSK_R tbl ctR =
        ([4], 12) := by
  intro table ct tbl ctR
  have hcb0 : circuitBootstrapResidues 2 17 2 2 2 3 3 3 wit17CBK_R ([16], 5) =
      ([([1, 2], [0, 15]), ([1, 3], [14, 9]), ([1, 4], [2, 2])],
       [([1, 2], [2, 0]), ([1, 3], [5, 0]), ([1, 4], [0, 0])]) := by decide
  have hcb1 : circuitBootstrapResidues 2 17 2 2 2 3 3 3 wit17CBK_R ([0], 13) =
      ([([0, 0], [0, 0]), ([0, 0], [0, 0]), ([0, 0], [0, 0])],
       [([0, 0], [0, 0]), ([0, 0], [0, 0]), ([0, 0], [0, 0])]) := by decide
  have hbits : extractBitsResidues 2 17 2 2 2 3 3 wit17BK_R wit17KSK_R ctR =
      [([16], 5), ([0], 13)] := by decide
  have hwop : wopPBSResidues 2 17 2 2 2 2 3 3 3 2 3 wit17CBK_R wit17KSK_R tbl ctR =
      ([3], 16) := by
    rw [wopPBSResidues]
    dsimp only [tbl]
    rw [show min 2 [3, 11, 5, 14].length = 2 by decide]
    simp only [OfNat.ofNat_ne_zero, decide_false, ↓reduceIte, Bool.or_self]
    rw [show wit17CBK_R.1 = wit17BK_R from rfl, hbits,
      List.map_cons, List.map_cons, List.map_nil, hcb0, hcb1]
    unfold wit17KSK_R
    decide
  have hvp : wopPBSVerticalResidues 2 17 1 1 2 2 2 3 3 3 2 3 wit17CBK_R wit17KSK_R tbl ctR =
      ([4], 12) := by
    rw [wopPBSVerticalResidues]
    dsimp only [tbl]
    rw [show min 1 [3, 11, 5, 14].length = 1 by decide]
    simp only [Nat.reduceAdd, OfNat.ofNat_ne_zero, decide_false, ↓reduceIte, Bool.or_self]
    rw [show wit17CBK_R.1 = wit17BK_R from rfl, hbits,
      List.map_cons, List.map_cons, List.map_nil, hcb0, hcb1]
    unfold wit17KSK_R
    decide
  exact ⟨by decide, wit17_cbk_eq, by decide, by decide, by decide,
    wopPBSResidues_eq 2 2 2 2 3 2 (fun _ _ _ => by decide)
      (fun _ _ _ _ _ => ⟨8, by decide⟩) wit17CBK wit17KSK table ct,
    wopPBSVerticalResidues_eq 1 1 2 2 2 3 2 (fun _ _ _ _ _ => ⟨8, by decide⟩)
      wit17CBK wit17KSK table ct,
    hbits, hwop, hvp⟩

private theorem zmod6_ms_facts :
    (2 : ZMod 6) * (2 : ZMod 6)⁻¹ = 2 ∧
    (∀ x : ℤ, ZMod.modulusSwitch 2 (x : ZMod 6) = (((4 * x + 6) / 12 : ℤ) : ZMod 2)) ∧
    (∀ a : Negacyclic (ZMod 6) 1, Negacyclic.negacyclicMonomial 2 * a = a) := by
  refine ⟨by simpa [show Nat.gcd (2 : ZMod 6).val 6 = 2 by decide] using
      ZMod.mul_inv_eq_gcd (2 : ZMod 6), fun x => ?_, fun a => ?_⟩
  · rw [ZMod.modulusSwitch_intCast (by decide), ZMod.round_scale_eq_div (by decide)]
    norm_num
  · rw [show (Negacyclic.negacyclicMonomial 2 : Negacyclic (ZMod 6) 1) = 1 from
      Negacyclic.ext (funext fun i => by
        fin_cases i
        simp [Negacyclic.coeffs_negacyclicMonomial]), one_mul]

private def wit6KSK : LWEKeySwitchKey 1 0 6 0 := ⟨fun _ _ => ⟨0, 0⟩⟩

private def wit6CBK : CircuitBootKey 0 1 6 0 1 :=
  ⟨Fin.elim0,
    ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩,
    ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 1⟩⟩⟩⟩

private theorem wit6_sel_eq (b_ks : ℕ) :
    (circuitBootstrap 1 2 1 1 wit6CBK
      (extractBits 1 1 b_ks wit6CBK.bk wit6KSK ⟨Fin.elim0, 1⟩ 0)).bodyPart 0 =
      ⟨0, (2 : ZMod 6) • 1⟩ := by
  obtain ⟨h2inv, hms, hmul1⟩ := zmod6_ms_facts
  have hms0 : ZMod.modulusSwitch 2 ((2 ^ (1 - 1 - 0) : ZMod 6) • (1 : ZMod 6) -
      ((6 / 4 : ℕ) : ZMod 6)) = 0 := by
    rw [show (2 ^ (1 - 1 - 0) : ZMod 6) • (1 : ZMod 6) - ((6 / 4 : ℕ) : ZMod 6) =
      ((0 : ℤ) : ZMod 6) by decide]
    simpa using hms 0
  have hbit : (extractBits 1 1 b_ks wit6CBK.bk wit6KSK ⟨Fin.elim0, 1⟩ 0).body = 1 := by
    change (extractBitStep 1 0 1 b_ks Fin.elim0 wit6KSK ⟨Fin.elim0, 1⟩).1.body = 1
    rw [extractBitStep]
    simp only [lweKeySwitch_body, sampleExtract_body, blindRotate_eq, Fin.foldl_zero,
      Fin.sum_univ_zero, lweModSwitch_body, hms0, ZMod.val_zero, tsub_zero, hmul1]
    decide
  ext i
  · simp [circuitBootstrap, privFuncKeySwitch, wit6CBK]
  · fin_cases i
    have harg : ((2 : ZMod 6)⁻¹ + (2 : ZMod 6)⁻¹ : ZMod 6) = 2 := by rw [← two_mul, h2inv]
    have hms1 : ZMod.modulusSwitch 2 (1 : ZMod 6) = 0 := by simpa using hms 1
    simp only [circuitBootstrap, privFuncKeySwitch, sampleExtract_body, sampleExtract_mask,
      lweModSwitch_body, hbit, hms1, blindRotate_eq, Fin.foldl_zero, Fin.sum_univ_one]
    simp only [wit6CBK, ZMod.val_zero, tsub_zero, hmul1, coeffs_testPoly, constSignLUT,
      Fin.val_zero, Nat.cast_zero, pow_zero, mul_one, show (0 : ℕ) < 1 by decide,
      ↓reduceIte, harg]
    decide

-- Even-`q = 6` separation counterexamples backing `Odd q` in `extractBitStepResidues_eq` and
-- `extractBitsResidues_eq`.
example :
    extractBitStepResidues 1 6 2 0 1 1 0 0 [] [[]] ([], 0) ≠
      (let st := extractBitStep 2 0 1 1 wit6CBK.bk wit6KSK ⟨Fin.elim0, 0⟩
       (lweCtResidues st.1, lweCtResidues st.2)) ∧
    extractBitsResidues 1 6 2 1 1 0 0 [] [[]] ([], 0) ≠
      List.ofFn (fun lvl : Fin 2 => lweCtResidues
        (extractBits 2 1 1 wit6CBK.bk wit6KSK ⟨Fin.elim0, 0⟩ lvl)) := by
  obtain ⟨h2inv, hms, hmul1⟩ := zmod6_ms_facts
  have hms_n1 : ZMod.modulusSwitch 2 ((2 ^ (2 - 1 - 0) : ZMod 6) • (0 : ZMod 6) -
      ((6 / 4 : ℕ) : ZMod 6)) = 0 := by
    rw [show (2 ^ (2 - 1 - 0) : ZMod 6) • (0 : ZMod 6) - ((6 / 4 : ℕ) : ZMod 6) =
      ((-1 : ℤ) : ZMod 6) by decide]
    simpa using hms (-1)
  have hms_3 : ZMod.modulusSwitch 2 ((2 ^ (2 - 1 - 1) : ZMod 6) • (4 : ZMod 6) -
      ((6 / 4 : ℕ) : ZMod 6)) = 1 := by
    rw [show (2 ^ (2 - 1 - 1) : ZMod 6) • (4 : ZMod 6) - ((6 / 4 : ℕ) : ZMod 6) =
      ((3 : ℤ) : ZMod 6) by decide]
    simpa using hms 3
  have h0 : (extractBitStep 2 0 1 1 wit6CBK.bk wit6KSK ⟨Fin.elim0, 0⟩).2.body = 4 := by
    rw [extractBitStep]
    simp only [lweKeySwitch_body, sampleExtract_body, blindRotate_eq, Fin.foldl_zero,
      Fin.sum_univ_zero, lweModSwitch_body, hms_n1, ZMod.val_zero, tsub_zero, hmul1,
      coeffs_testPoly, constSignLUT, Fin.isValue, Fin.val_zero, Nat.cast_zero,
      show (0 : ℕ) < 1 by decide, ↓reduceIte, Finset.sum_const_zero, sub_zero,
      show (6 / 2 ^ 2 : ℕ) = 1 by decide, pow_zero, mul_one, Nat.cast_one]
    rw [show (0 : ZMod 6) - ((2 : ZMod 6)⁻¹ + (2 : ZMod 6)⁻¹) =
      -((2 : ZMod 6) * (2 : ZMod 6)⁻¹) by ring, h2inv]
    decide
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun x => x.2.2) h
    rw [show (lweCtResidues (extractBitStep 2 0 1 1 wit6CBK.bk wit6KSK ⟨Fin.elim0, 0⟩).2).2 = 4 from
      by change (extractBitStep 2 0 1 1 wit6CBK.bk wit6KSK ⟨Fin.elim0, 0⟩).2.body.val = 4
         rw [h0]
         decide] at this
    exact absurd this (by decide)
  · have hspec : (extractBits 2 1 1 wit6CBK.bk wit6KSK ⟨Fin.elim0, 0⟩ ⟨1, by decide⟩).body = 5 := by
      change (extractBitStep 2 1 1 1 wit6CBK.bk wit6KSK
        (extractBitStep 2 0 1 1 wit6CBK.bk wit6KSK ⟨Fin.elim0, 0⟩).2).1.body = 5
      rw [extractBitStep]
      simp only [lweKeySwitch_body, sampleExtract_body, blindRotate_eq, Fin.foldl_zero,
        Fin.sum_univ_zero, lweModSwitch_body, h0, hms_3]
      decide
    have := congrArg (fun l => (l.getD 1 ([], 0)).2) h
    rw [show ((List.ofFn fun lvl : Fin 2 => lweCtResidues
        (extractBits 2 1 1 wit6CBK.bk wit6KSK ⟨Fin.elim0, 0⟩ lvl)).getD 1 ([], 0)).2 = 5 from by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (by decide)]
      change (extractBits 2 1 1 wit6CBK.bk wit6KSK ⟨Fin.elim0, 0⟩ ⟨1, by decide⟩).body.val = 5
      rw [hspec]
      decide] at this
    exact absurd this (by decide)

-- Even-`q = 6` separation counterexamples backing `Odd q` in `wopPBSResidues_eq` and
-- `wopPBSVerticalResidues_eq` even at `k_hi + k_lo = 1`.
example :
    wopPBSResidues 1 6 1 1 2 1 0 1 1 1 0 (circuitBootKeyResidues wit6CBK)
        (lweKSKResidues wit6KSK) [0, 1] ([], 1) ≠
      lweCtResidues (wopPBS 1 1 2 1 1 1 wit6CBK wit6KSK ![0, 1] ⟨Fin.elim0, 1⟩) ∧
    wopPBSVerticalResidues 1 6 1 0 1 2 1 0 1 1 0 0 (circuitBootKeyResidues wit6CBK)
        (lweKSKResidues wit6KSK) [0, 1] ([], 1) ≠
      lweCtResidues (wopPBSVertical 1 0 1 2 1 1 0 wit6CBK wit6KSK ![0, 1] ⟨Fin.elim0, 1⟩) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hspec : (wopPBS 1 1 2 1 1 1 wit6CBK wit6KSK ![0, 1] ⟨Fin.elim0, 1⟩).body = 2 := by
      rw [wopPBS]
      simp only [cmuxTree, rgswCMux_eq, rgswExternalProduct_eq, lweKeySwitch_body,
        sampleExtract_body, Fin.sum_univ_one, Fin.sum_univ_zero]
      rw [wit6_sel_eq 1]
      simp only [wit6KSK]
      decide
    have hr : (lweCtResidues (wopPBS 1 1 2 1 1 1 wit6CBK wit6KSK ![0, 1]
        ⟨Fin.elim0, 1⟩)).2 = 2 := by
      dsimp only [lweCtResidues]
      rw [hspec]
      decide
    have := congrArg Prod.snd h
    rw [hr] at this
    exact absurd this (by decide)
  · have hspec : (wopPBSVertical 1 0 1 2 1 1 0 wit6CBK wit6KSK ![0, 1] ⟨Fin.elim0, 1⟩).body =
        2 := by
      dsimp only [wopPBSVertical, verticalPack]
      simp only [cmuxTree, rgswCMux_eq, rgswExternalProduct_eq, blindRotateAcc_eq, Fin.foldl_zero,
        lweKeySwitch_body, sampleExtract_body, Fin.sum_univ_one, Fin.sum_univ_zero]
      rw [show (⟨0 + (0 : Fin 1).val, by decide⟩ : Fin (1 + 0)) = 0 from rfl, wit6_sel_eq 0]
      simp only [wit6KSK, packLUTPoly, Ciphertext.mulConst]
      decide
    have hr : (lweCtResidues (wopPBSVertical 1 0 1 2 1 1 0 wit6CBK wit6KSK ![0, 1]
        ⟨Fin.elim0, 1⟩)).2 = 2 := by
      dsimp only [lweCtResidues]
      rw [hspec]
      decide
    have := congrArg Prod.snd h
    rw [hr] at this
    exact absurd this (by decide)

end NativeWoPPBSWitnesses

section PublicKeyTFHEAutomorphicTests

open ProbabilityTheory Cslib.Crypto Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Crypto.RLWE.PublicKey
  Cslib.Probability

private noncomputable def witAutFamily : Family where
  d κ := 2 ^ (Nat.size (κ + 1) + 1)
  q κ := 288 * (2 ^ (Nat.size (κ + 1) + 1)) ^ 3 + 1
  η _ := 1
  sampleS κ := OracleComp.replicate (2 ^ (Nat.size (κ + 1) + 1)) (ProbComp.sampleModNat 1 2)
  sampleEPk κ := OracleComp.replicate (2 ^ (Nat.size (κ + 1) + 1)) (ProbComp.sampleModNat 1 2)
  sampleU κ := OracleComp.replicate (2 ^ (Nat.size (κ + 1) + 1)) (ProbComp.sampleModNat 1 2)
  sampleE0 κ := OracleComp.replicate (2 ^ (Nat.size (κ + 1) + 1)) (ProbComp.sampleModNat 1 2)
  sampleE1 κ := OracleComp.replicate (2 ^ (Nat.size (κ + 1) + 1)) (ProbComp.sampleModNat 1 2)

private theorem witAut_deg_bounds (κ : ℕ) :
    2 ≤ Nat.size (κ + 1) + 1 ∧ 2 ^ (Nat.size (κ + 1) + 1) ≤ 4 * (κ + 1) := by
  have hpos : 1 ≤ Nat.size (κ + 1) := Nat.size_pos.mpr (Nat.succ_pos κ)
  have hhalf : 2 ^ (Nat.size (κ + 1) - 1) ≤ κ + 1 :=
    Nat.lt_size.mp (Nat.sub_lt hpos Nat.zero_lt_one)
  refine ⟨by omega, ?_⟩
  calc 2 ^ (Nat.size (κ + 1) + 1) = 4 * 2 ^ (Nat.size (κ + 1) - 1) := by
        rw [show Nat.size (κ + 1) + 1 = (Nat.size (κ + 1) - 1) + 2 by omega, pow_add]
        ring
    _ ≤ 4 * (κ + 1) := Nat.mul_le_mul_left 4 hhalf

private def witAutLUT : ZMod 16 → ZMod (2 ^ 20) :=
  fun x => if x.val < 8 then ((2 ^ 18 : ℕ) : ZMod (2 ^ 20)) else -((2 ^ 18 : ℕ) : ZMod (2 ^ 20))

private theorem witAutLUT_negacyclic : IsNegacyclicLUT 8 (2 ^ 20) witAutLUT := by
  intro x
  fin_cases x <;> decide

private theorem witAutLUT_flat (B_s B_pk B_u B_e' B_ks w_s : ℕ) (hw : w_s ≤ 2)
    (hpk : 2 * (8 : ℚ) / (2 ^ 20 : ℚ) *
      (tfhePKNoiseBound 8 B_s B_pk B_u B_e' 1 20 B_ks : ℚ) ≤ 1 / 2)
    (δ : ℤ) (hδ : |(δ : ℚ)| ≤
      (2 * (8 : ℚ) / (2 ^ 20 : ℚ) * (tfhePKNoiseBound 8 B_s B_pk B_u B_e' 1 20 B_ks : ℚ) +
        ((4 : ZMod 16).val : ℚ) * (((2 ^ 20) % (2 * 8) : ℕ) : ℚ) / (2 ^ 20 : ℚ)) +
      (1 / 2 + (w_s : ℚ))) : witAutLUT ((4 : ZMod 16) + (δ : ZMod 16)) = witAutLUT 4 := by
  have hmod : (2 ^ 20) % (2 * 8) = 0 := by norm_num
  rw [hmod, Nat.cast_zero, mul_zero, zero_div, add_zero] at hδ
  have hwq : (w_s : ℚ) ≤ 2 := by exact_mod_cast hw
  have hδ3 : |δ| ≤ 3 := by
    have : (|δ| : ℚ) ≤ 3 := by simpa only [Int.cast_abs] using hδ.trans (by linarith)
    exact_mod_cast this
  obtain ⟨hlo, hhi⟩ := abs_le.mp hδ3
  have : (4 + δ : ℤ) = 1 ∨ 4 + δ = 2 ∨ 4 + δ = 3 ∨ 4 + δ = 4 ∨
      4 + δ = 5 ∨ 4 + δ = 6 ∨ 4 + δ = 7 := by omega
  rcases this with h | h | h | h | h | h | h <;> (
    rw [show ((4 : ZMod 16) + (δ : ZMod 16)) = ((4 + δ : ℤ) : ZMod 16) by
        push_cast
        rfl, h]
    decide)

private def witAutUnit : Negacyclic ℤ 8 :=
  Negacyclic.ofCoeffs (Function.update 0 0 1)

private theorem witAutUnit_ne_zero : witAutUnit ≠ 0 := by
  intro h
  have := congrArg (fun p : Negacyclic ℤ 8 => p.coeffs 0) h
  simp [witAutUnit] at this

private theorem witAutUnit_abs_le (B : ℕ) (hB : 1 ≤ B) (i : Fin 8) :
    |witAutUnit.coeffs i| ≤ (B : ℤ) := by
  fin_cases i
  · simp [witAutUnit]
    omega
  all_goals simp [witAutUnit]

private theorem witAut_subg_lt_one (coeff : ℝ) (hc0 : 0 ≤ coeff) (hc : coeff ≤ 1320) :
    let t := Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2))
    coeff * (2 * t) < 1 := by
  intro t
  have hexp : t ≤ (1 / 2 : ℝ) ^ 18 := Real.exp_le_half_pow 18 (by norm_num)
  have ht0 : 0 ≤ t := (Real.exp_pos _).le
  calc coeff * (2 * t) ≤ 1320 * (2 * (1 / 2 : ℝ) ^ 18) := by nlinarith
    _ < 1 := by norm_num

private def witAutSIn : Fin 2 → ℤ := ![1, -1]

private theorem witAutSIn_sum_abs : ∑ i : Fin 2, |(witAutSIn i : ℚ)| = 2 := by
  norm_num [Fin.sum_univ_two, witAutSIn]

private abbrev witAutA : Negacyclic (ZMod (2 ^ 20)) 8 := castPoly witAutUnit

private noncomputable def witAutKSK : LWEKeySwitchKey 8 2 (2 ^ 20) 20 := ⟨fun j r =>
  lweEncrypt (fun i => (witAutSIn i : ZMod (2 ^ 20))) (fun _ => (1 : ZMod (2 ^ 20)))
    (2 ^ (r.val * 1) * (castPoly witAutUnit).coeffs j + 1)⟩

private def witAutAKN : KeySwitchKey 8 (2 ^ 20) 20 :=
  kskEncrypt 1 witAutA (galoisAutomorph 15 (odd_two_mul_two_pow_sub_one 3) witAutA)
    (fun _ => witAutA) (fun _ => witAutUnit)

private noncomputable def witAutABK : AutBootKey 3 (2 ^ 20) 20 20 2 :=
  ⟨fun i => rgswEncrypt 1 witAutA (negacyclicMonomial (witAutSIn i : ZMod 16).val)
    (fun _ => witAutA) (fun _ => witAutA) (fun _ => witAutUnit) (fun _ => witAutUnit),
   kskEncrypt 1 witAutA (galoisAutomorph 5 odd_five witAutA) (fun _ => witAutA)
    (fun _ => witAutUnit), witAutAKN⟩

private noncomputable def witAutWBK : WindowedAutBootKey 2 3 (2 ^ 20) 20 20 2 :=
  ⟨witAutABK.bk, fun r => kskEncrypt 1 witAutA
    (galoisAutomorph (5 ^ (r.val + 1)) odd_five.pow witAutA) (fun _ => witAutA)
    (fun _ => witAutUnit), witAutAKN⟩

private theorem witAut_hd_hq :
    ComputableInPolyTime witAutFamily.d encUnary encUnary ∧
    ComputableInPolyTime witAutFamily.q encUnary encNat := by
  have hsize : ComputableInPolyTime (fun κ : ℕ => Nat.size (κ + 1)) encUnary encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt))
  have hm_u : ComputableInPolyTime (fun κ : ℕ => Nat.size (κ + 1) + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' hsize (by realize_ppt)
  have hd_bin : ComputableInPolyTime witAutFamily.d encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp hm_u
  have hd : ComputableInPolyTime witAutFamily.d encUnary encUnary :=
    (ComputableInPolyTime.binary_min_unary'
      (by realize_ppt : ComputableInPolyTime (fun κ : ℕ => 4 * (κ + 1)) encUnary encUnary)
      hd_bin).of_enc_eq fun κ => congrArg encUnary (Nat.min_eq_right (witAut_deg_bounds κ).2).symm
  have hd3 : ComputableInPolyTime (fun κ => witAutFamily.d κ ^ 3) encUnary encNat :=
    (ComputableInPolyTime.binary_mul' hd_bin
      (ComputableInPolyTime.binary_mul' hd_bin hd_bin)).of_enc_eq
      fun κ => congrArg encNat (by ring)
  exact ⟨hd, ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 288) hd3)
    (ComputableInPolyTime.const 1)⟩

-- Non-vacuous PPT parameter family (`m κ ≥ 2, d κ ≥ 4, n = w = 2, q κ = 288 * d κ ^ 3 + 1`).
example :
    let F := witAutFamily
    let ℓ : ℕ → ℕ := fun κ => (F.q κ).size
    let b : ℕ → ℕ := fun _ => 1
    let sSIn : ℕ → ProbComp (List ℤ) :=
      fun _ => OracleComp.replicate 2 ((ProbComp.sampleModNat 1 2).map fun b => (b : ℤ) + (-1))
    let sBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ)) := fun κ =>
      (OracleComp.replicate (2 * ℓ κ)
        (OracleComp.replicate (F.d κ) (ProbComp.sampleModNat 1 2))).map fun a => (a, a)
    let sAkPair : ℕ → ProbComp (List (List ℕ) × List (List ℕ)) := fun κ =>
      (OracleComp.replicate (ℓ κ)
        (OracleComp.replicate (F.d κ) (ProbComp.sampleModNat 1 2))).map fun a => (a, a)
    let sKsk : ℕ → ProbComp (List ℕ) :=
      fun κ => OracleComp.replicate (F.d κ * ℓ κ) (ProbComp.sampleModNat 1 2)
    (∀ κ, 2 ≤ Nat.size (κ + 1) + 1 ∧ F.d κ = 2 ^ (Nat.size (κ + 1) + 1)) ∧
    IsPPTOn encUnary (encProd encBits encBits)
      (automorphicTFHEKeyGenWithEvalKeys F (fun _ => 2) ℓ ℓ ℓ b b b sSIn sBkErr sAkPair sKsk) ∧
    IsPPTOn encUnary (encProd encBits encBits)
      (windowedAutomorphicTFHEKeyGenWithEvalKeys F (fun _ => 2) (fun _ => 2) ℓ ℓ ℓ b b b
        sSIn sBkErr F.sampleS F.sampleS sKsk) := by
  intro F ℓ b sSIn sBkErr sAkPair sKsk
  obtain ⟨hd, hq⟩ := witAut_hd_hq
  have hℓ : ComputableInPolyTime ℓ encUnary encUnary := ComputableInPolyTime.binary_size.comp hq
  have h2 : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := by realize_ppt
  have hb : ComputableInPolyTime b encUnary encNat := ComputableInPolyTime.const 1
  have hbit : IsPPTOn encUnary encNat (fun _ : ℕ => ProbComp.sampleModNat 1 2) :=
    isPPTOn_sampleModNat (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  have hs : IsPPTOn encUnary (encList encNat) F.sampleS := hbit.replicate hd
  have hsIn : IsPPTOn encUnary (encList encIntBin) sSIn :=
    (hbit.map (ComputableInPolyTime.intBin_add' ComputableInPolyTime.intBin_natCast
      (ComputableInPolyTime.const (-1 : ℤ)))).replicate h2
  have hdup {α : Type} (e : α ↪ List Bool) :
      ComputableInPolyTime (fun x => (x, x)) e (encProd e e) :=
    (ComputableInPolyTime.of_eq fun _ => rfl).prod (.of_eq fun _ => rfl)
  have hBkErr : IsPPTOn encUnary encBkErrResidues sBkErr :=
    ((hbit.replicate hd).replicate (ComputableInPolyTime.unary_mul' h2 hℓ)).map (hdup _)
  have hAkPair : IsPPTOn encUnary encBkErrResidues sAkPair :=
    ((hbit.replicate hd).replicate hℓ).map (hdup _)
  have hKsk : IsPPTOn encUnary (encList encNat) sKsk :=
    hbit.replicate (ComputableInPolyTime.unary_mul' hd hℓ)
  have h1 := isPPTOn_automorphicTFHEKeyGenWithEvalKeys hd hq h2 hℓ hℓ hℓ hb hb hb hs hs hsIn
    hBkErr hAkPair hKsk
  have h2p := isPPTOn_windowedAutomorphicTFHEKeyGenWithEvalKeys hd hq h2 h2 hℓ hℓ hℓ hb hb hb hs hs
    hsIn hBkErr hs hs hKsk
  exact ⟨fun κ => ⟨(witAut_deg_bounds κ).1, rfl⟩, h1, h2p⟩

-- Active deterministic witnesses for `tfhePK_autPBS_decode_correct` and
-- `tfhePK_windowedAutPBS_decode_correct` (`m = 3, d = 8, n = w = 2, p = 4, q = 2 ^ 20, B = 1`).
private theorem witAut_det_hksk :
    IsLWEKeySwitchKey 1 (fun i => (witAutSIn i : ZMod (2 ^ 20))) witAutA.coeffs witAutKSK
      (fun _ _ => 1) :=
  fun _ _ => by simp [witAutKSK, witAutA, phase_lweEncrypt]

private theorem witAut_det_habk :
    IsAutBootKey 1 1 (castPoly witAutUnit) witAutSIn witAutABK
      (fun _ _ => witAutUnit) (fun _ _ => witAutUnit) (fun _ => witAutUnit)
      (fun _ => witAutUnit) :=
  ⟨fun _ => by
      dsimp only [witAutABK]
      exact isRGSW_rgswEncrypt 1 _ _ _ _ _ _,
    isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩

private theorem witAut_det_hwbk :
    IsWindowedAutBootKey 1 1 (castPoly witAutUnit) witAutSIn
      witAutWBK (fun _ _ => witAutUnit) (fun _ _ => witAutUnit) (fun _ _ => witAutUnit)
      (fun _ => witAutUnit) :=
  ⟨witAut_det_habk.1, fun _ => isKSK_kskEncrypt _ _ _ _ _, isKSK_kskEncrypt _ _ _ _ _⟩

private theorem witAutLUT_at_four :
    witAutLUT 4 = ((((1 : ZMod 4).val : ℤ) * ((2 ^ 20 / 4 : ℕ) : ℤ) : ℤ) : ZMod (2 ^ 20)) := by
  have hv : (4 : ZMod 16).val = 4 := by decide
  have h1 : (1 : ZMod 4).val = 1 := by decide
  simp [witAutLUT, hv, h1]

private theorem witAutLUT_ne : witAutLUT 4 ≠ witAutLUT 12 := by
  have h4 : (4 : ZMod 16).val = 4 := by decide
  have h12 : (12 : ZMod 16).val = 12 := by decide
  intro h
  simp only [witAutLUT, h4, h12, show (4 : ℕ) < 8 by norm_num, show ¬ (12 : ℕ) < 8 by norm_num,
    ↓reduceIte] at h
  have h0 : ((2 ^ 18 + 2 ^ 18 : ℕ) : ZMod (2 ^ 20)) = 0 := by
    simpa only [Nat.cast_add] using eq_neg_iff_add_eq_zero.mp h
  have hdv : 2 ^ 20 ∣ 2 ^ 18 + 2 ^ 18 := (ZMod.natCast_eq_zero_iff _ _).mp h0
  norm_num at hdv

example :
    witAutUnit ≠ 0 ∧ witAutLUT 4 ≠ witAutLUT 12 ∧
    ZMod.modulusSwitch 4 ((autPBS 1 1 1 witAutABK witAutKSK witAutLUT
      (tfhePKEncrypt 1 16 (keyGenDet 1 witAutA witAutA witAutA) witAutKSK
        witAutA witAutA witAutA 4)).phase (fun i => (witAutSIn i : ZMod (2 ^ 20)))) = 1 := by
  have hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ (2 * (2 ^ 3 : ℚ) / (2 ^ 20 : ℚ) * (tfhePKNoiseBound (2 ^ 3) 1 1 1 1 1 20 1 : ℚ) +
        ((4 : ZMod (2 * 2 ^ 3)).val : ℚ) * (((2 ^ 20) % (2 * 2 ^ 3) : ℕ) : ℚ) / (2 ^ 20 : ℚ)) +
        (1 / 2 + ∑ i : Fin 2, |(witAutSIn i : ℚ)|) →
      witAutLUT (4 + (δ : ZMod (2 * 2 ^ 3))) = witAutLUT 4 := fun δ hδ =>
    witAutLUT_flat 1 1 1 1 1 2 le_rfl (by norm_num [tfhePKNoiseBound, pkNoiseBound]) δ
      (by rwa [witAutSIn_sum_abs] at hδ)
  have hAut := tfhePK_autPBS_decode_correct
    (m := 3) (n := 2) (q := 2 ^ 20) (ℓ_g := 20) (ℓ_ak := 20) (ℓ_ks := 20) (p := 4)
    (fun _ _ => by norm_num) 1 1 1 1 1 1 1 1 1 1
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ => by norm_num)
    witAutUnit witAutUnit witAutUnit witAutUnit witAutUnit witAutA witAutSIn witAutABK
    (fun _ _ => witAutUnit) (fun _ _ => witAutUnit) (fun _ => witAutUnit) (fun _ => witAutUnit)
    (fun _ _ => witAut_det_habk) (fun _ _ _ => witAutUnit_abs_le 1 le_rfl)
    (fun _ _ _ => witAutUnit_abs_le 1 le_rfl) (fun _ _ _ => witAutUnit_abs_le 1 le_rfl)
    (fun _ _ _ => witAutUnit_abs_le 1 le_rfl) witAutKSK (fun _ _ => 1) (fun _ => witAut_det_hksk)
    (fun _ => witAutUnit_abs_le 1 le_rfl) (fun _ => witAutUnit_abs_le 1 le_rfl)
    (fun _ => witAutUnit_abs_le 1 le_rfl) (fun _ => witAutUnit_abs_le 1 le_rfl)
    (fun _ => witAutUnit_abs_le 1 le_rfl) (fun _ _ _ => by norm_num)
    witAutLUT (fun _ => witAutLUT_negacyclic) 4 1 (fun _ => witAutLUT_at_four)
    (fun _ => hflat) (fun _ => by norm_num [autPBSNoiseBound, autBRNoiseBound])
  exact ⟨witAutUnit_ne_zero, witAutLUT_ne, hAut⟩

example :
    ZMod.modulusSwitch 4 ((windowedAutPBS 1 1 1 witAutWBK witAutKSK witAutLUT
      (tfhePKEncrypt 1 16 (keyGenDet 1 witAutA witAutA witAutA) witAutKSK
        witAutA witAutA witAutA 4)).phase (fun i => (witAutSIn i : ZMod (2 ^ 20)))) = 1 := by
  have hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ (2 * (2 ^ 3 : ℚ) / (2 ^ 20 : ℚ) * (tfhePKNoiseBound (2 ^ 3) 1 1 1 1 1 20 1 : ℚ) +
        ((4 : ZMod (2 * 2 ^ 3)).val : ℚ) * (((2 ^ 20) % (2 * 2 ^ 3) : ℕ) : ℚ) / (2 ^ 20 : ℚ)) +
        (1 / 2 + ∑ i : Fin 2, |(witAutSIn i : ℚ)|) →
      witAutLUT (4 + (δ : ZMod (2 * 2 ^ 3))) = witAutLUT 4 := fun δ hδ =>
    witAutLUT_flat 1 1 1 1 1 2 le_rfl (by norm_num [tfhePKNoiseBound, pkNoiseBound]) δ
      (by rwa [witAutSIn_sum_abs] at hδ)
  exact tfhePK_windowedAutPBS_decode_correct
    (w := 2) (m := 3) (n := 2) (q := 2 ^ 20) (ℓ_g := 20) (ℓ_ak := 20) (ℓ_ks := 20) (p := 4)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    1 1 1 1 1 1 1 1 1 1 (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ => by norm_num)
    witAutUnit witAutUnit witAutUnit witAutUnit witAutUnit witAutA witAutSIn witAutWBK
    (fun _ _ => witAutUnit) (fun _ _ => witAutUnit) (fun _ _ => witAutUnit)
    (fun _ => witAutUnit) (fun _ _ => witAut_det_hwbk) (fun _ _ _ => witAutUnit_abs_le 1 le_rfl)
    (fun _ _ _ => witAutUnit_abs_le 1 le_rfl) (fun _ _ _ _ => witAutUnit_abs_le 1 le_rfl)
    (fun _ _ _ => witAutUnit_abs_le 1 le_rfl) witAutKSK (fun _ _ => 1) (fun _ => witAut_det_hksk)
    (fun _ => witAutUnit_abs_le 1 le_rfl) (fun _ => witAutUnit_abs_le 1 le_rfl)
    (fun _ => witAutUnit_abs_le 1 le_rfl) (fun _ => witAutUnit_abs_le 1 le_rfl)
    (fun _ => witAutUnit_abs_le 1 le_rfl) (fun _ _ _ => by norm_num)
    witAutLUT (fun _ => witAutLUT_negacyclic) 4 1 (fun _ => witAutLUT_at_four) (fun _ => hflat)
    (fun _ => by
      norm_num [windowedAutPBSNoiseBound, windowedAutBRNoiseBound, windowedAutMaxSteps])

-- Passing (`< 1`) Rademacher sub-Gaussian game witnesses for both PK PBS games.
example :
    let coin : PMF Bool := PMF.uniformOfFintype Bool
    let polyLaw : PMF (Negacyclic ℤ 8) :=
      (Probability.PMF.pi fun _ : Fin 8 => coin).map fun ω =>
        Negacyclic.ofCoeffs fun i => rademacherVal (ω i)
    let bkLaw := bkErrLawOfCoeff (d := 8) (n := 2) (ℓ := 20) rademacherVal (fun _ _ => coin)
    let akLaw : PMF ((Fin 20 → Negacyclic ℤ 8) × (Fin 20 → Negacyclic ℤ 8)) :=
      (Probability.PMF.pi fun _ : RGSWCoeffIdx 8 20 => coin).map fun ω =>
        (rgswErrPoly₀ rademacherVal ω, rgswErrPoly₁ rademacherVal ω)
    let ksLaw : PMF (Fin 8 → Fin 20 → ℤ) :=
      (Probability.PMF.pi fun _ : Fin 8 × Fin 20 => coin).map fun ω j r => rademacherVal (ω (j, r))
    (automorphicTFHEPKPBSGame (m := 3) (n := 2) (q := 2 ^ 20) (ℓ_g := 20) (ℓ_ak := 20)
      (ℓ_ks := 20) (p := 4) 1 1 1 (PMF.pure witAutSIn) polyLaw polyLaw polyLaw polyLaw polyLaw
      bkLaw akLaw ksLaw witAutLUT 4 1).succProbability < 1 ∧
    (windowedAutomorphicTFHEPKPBSGame (w := 2) (m := 3) (n := 2) (q := 2 ^ 20) (ℓ_g := 20)
      (ℓ_ks := 20) (p := 4) 20 1 1 1 (PMF.pure witAutSIn) polyLaw polyLaw polyLaw polyLaw polyLaw
      bkLaw (fun _ => polyLaw) polyLaw ksLaw witAutLUT 4 1).succProbability < 1 := by
  intro coin polyLaw bkLaw akLaw ksLaw
  have hflat : ∀ _ : (4 : ℕ) ≠ 1, ∀ s_in ∈ (PMF.pure witAutSIn).support, ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        (2 * (2 ^ 3 : ℚ) / (2 ^ 20 : ℚ) * (tfhePKNoiseBound (2 ^ 3) 5 5 5 5 1 20 5 : ℚ) +
          ((4 : ZMod (2 * 2 ^ 3)).val : ℚ) * (((2 ^ 20) % (2 * 2 ^ 3) : ℕ) : ℚ) / (2 ^ 20 : ℚ)) +
        (1 / 2 + ∑ i : Fin 2, |(s_in i : ℚ)|) →
      witAutLUT (4 + (δ : ZMod (2 * 2 ^ 3))) = witAutLUT 4 :=
    fun _ s_in hs_in δ hδ =>
      witAutLUT_flat 5 5 5 5 5 2 le_rfl (by norm_num [tfhePKNoiseBound, pkNoiseBound]) δ (by
        rw [(PMF.mem_support_pure_iff _ _).mp hs_in, witAutSIn_sum_abs] at hδ
        exact hδ)
  have hAut := succProbability_automorphicTFHEPKPBSGame_le_of_subgaussian
    (m := 3) (n := 2) (q := 2 ^ 20) (ℓ_g := 20) (ℓ_ak := 20) (ℓ_ks := 20) (p := 4)
    (fun _ _ => by norm_num) 1 1 1 5 5 5 5 5 5 5 (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ => by norm_num) (PMF.pure witAutSIn) rademacherVal (fun _ => coin) (fun _ => coin)
    (fun _ => coin) (fun _ => coin) (fun _ => coin) (fun _ _ => coin) (fun _ => coin)
    (fun _ => coin) 1 1 1 1 1 1 1 1 (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub)
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub)
    (fun _ _ _ => witRadix_hsub) (fun _ _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub)
    witAutLUT (fun _ => witAutLUT_negacyclic) 4 1 (fun _ => by decide) hflat
    (fun _ => by norm_num [autPBSNoiseBound, autBRNoiseBound, windowedAutPBSNoiseBound,
      windowedAutBRNoiseBound, windowedAutMaxSteps])
  have hWin := succProbability_windowedAutomorphicTFHEPKPBSGame_le_of_subgaussian
    (w := 2) (m := 3) (n := 2) (q := 2 ^ 20) (ℓ_g := 20) (ℓ_ak := 20) (ℓ_ks := 20) (p := 4)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) 1 1 1 5 5 5 5 5 5 5 (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun _ => by norm_num) (PMF.pure witAutSIn) rademacherVal
    (fun _ => coin) (fun _ => coin) (fun _ => coin) (fun _ => coin) (fun _ => coin)
    (fun _ _ => coin) (fun _ _ => coin) (fun _ => coin) (fun _ => coin) 1 1 1 1 1 1 1 1 1
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub)
    (fun _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub) (fun _ _ _ => witRadix_hsub)
    (fun _ _ _ _ => witRadix_hsub) (fun _ _ _ => witRadix_hsub) (fun _ _ => witRadix_hsub)
    witAutLUT (fun _ => witAutLUT_negacyclic) 4 1 (fun _ => by decide) hflat
    (fun _ => by norm_num [autPBSNoiseBound, autBRNoiseBound, windowedAutPBSNoiseBound,
      windowedAutBRNoiseBound, windowedAutMaxSteps])
  refine ⟨hAut.trans_lt ?_, hWin.trans_lt ?_⟩ <;> (
    rw [← NNReal.coe_lt_coe]
    have ht : (0 : ℝ) ≤ Real.exp (-((5 + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) :=
      (Real.exp_pos _).le
    push_cast
    repeat rw [Real.coe_toNNReal _ (by positivity)]
    first
    | linarith [witAut_subg_lt_one 1160 (by norm_num) (by norm_num)]
    | linarith [witAut_subg_lt_one 1320 (by norm_num) (by norm_num)])

-- Exact `= 1` half-modulus failure witnesses for both PK PBS games.
private def witAutEHalf : Negacyclic ℤ 8 :=
  Negacyclic.ofCoeffs (Function.update 0 0 ((2 ^ 20) / 2 : ℕ))

example :
    (automorphicTFHEPKPBSGame (m := 3) (n := 2) (q := 2 ^ 20) (ℓ_g := 20) (ℓ_ak := 20)
      (ℓ_ks := 20) (p := 4) 1 1 1 (PMF.pure witAutSIn) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
      (PMF.pure 0) (PMF.pure witAutEHalf) (PMF.pure (fun _ _ => witAutUnit, fun _ _ => witAutUnit))
      (PMF.pure (fun _ => witAutUnit, fun _ => witAutUnit)) (PMF.pure 0)
      witAutLUT 4 1).succProbability = 1 ∧
    (windowedAutomorphicTFHEPKPBSGame (w := 2) (m := 3) (n := 2) (q := 2 ^ 20) (ℓ_g := 20)
      (ℓ_ks := 20) (p := 4) 20 1 1 1 (PMF.pure witAutSIn) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
      (PMF.pure 0) (PMF.pure witAutEHalf) (PMF.pure (fun _ _ => witAutUnit, fun _ _ => witAutUnit))
      (fun _ => PMF.pure witAutUnit) (PMF.pure witAutUnit) (PMF.pure 0)
      witAutLUT 4 1).succProbability = 1 := by
  have htol : ∀ s_in ∈ (PMF.pure witAutSIn).support, ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 1 / 2 + ∑ i : Fin 2, |(s_in i : ℚ)| →
      witAutLUT (4 + (δ : ZMod 16)) = witAutLUT 4 := fun s_in hs_in δ hδ =>
    witAutLUT_flat 0 0 0 0 0 2 le_rfl (by norm_num [tfhePKNoiseBound, pkNoiseBound]) δ (by
      rw [(PMF.mem_support_pure_iff _ _).mp hs_in, witAutSIn_sum_abs] at hδ
      simpa [tfhePKNoiseBound, pkNoiseBound] using hδ)
  have he1 : ∀ S ∈ (PMF.pure (0 : Negacyclic ℤ 8)).support,
      ∀ e_pk ∈ (PMF.pure (0 : Negacyclic ℤ 8)).support,
      ∀ u ∈ (PMF.pure (0 : Negacyclic ℤ 8)).support,
      ∀ e₀ ∈ (PMF.pure (0 : Negacyclic ℤ 8)).support,
      ∀ e₁ ∈ (PMF.pure witAutEHalf).support,
      (e_pk * u + e₁ - e₀ * S).coeffs 0 = (((2 ^ 20) / 2 : ℕ) : ℤ) := by
    intro S hS e_pk hpk u hu e₀ h0 e₁ h1
    rw [(PMF.mem_support_pure_iff _ _).mp hS, (PMF.mem_support_pure_iff _ _).mp hpk,
      (PMF.mem_support_pure_iff _ _).mp hu, (PMF.mem_support_pure_iff _ _).mp h0,
      (PMF.mem_support_pure_iff _ _).mp h1]
    simp [witAutEHalf]
  have hAut := succProbability_automorphicTFHEPKPBSGame_eq_one
    (m := 3) (n := 2) (q := 2 ^ 20) (ℓ_g := 20) (ℓ_ak := 20) (ℓ_ks := 20) (p := 4)
    (fun _ => by norm_num) 1 1 1 1 1 (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (by norm_num)
    (PMF.pure witAutSIn) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure witAutEHalf)
    (PMF.pure (fun _ _ => witAutUnit, fun _ _ => witAutUnit))
    (PMF.pure (fun _ => witAutUnit, fun _ => witAutUnit)) (PMF.pure 0) he1
    (fun _ h _ _ i => by
      rw [(PMF.mem_support_pure_iff _ _).mp h]
      exact ⟨witAutUnit_abs_le 1 le_rfl i, witAutUnit_abs_le 1 le_rfl i⟩)
    (fun _ _ h _ i => by
      rw [(PMF.mem_support_pure_iff _ _).mp h]
      exact ⟨witAutUnit_abs_le 1 le_rfl i, witAutUnit_abs_le 1 le_rfl i⟩)
    (fun _ h _ _ => by
      rw [(PMF.mem_support_pure_iff _ _).mp h]
      rfl)
    witAutLUT witAutLUT_negacyclic 4 1 (by decide) (by decide)
    (by norm_num [autPBSNoiseBound, autBRNoiseBound]) htol
  have hWin := succProbability_windowedAutomorphicTFHEPKPBSGame_eq_one
    (w := 2) (m := 3) (n := 2) (q := 2 ^ 20) (ℓ_g := 20) (ℓ_ak := 20) (ℓ_ks := 20) (p := 4)
    (fun _ => by norm_num) (fun _ => by norm_num) 1 1 1 1 1 (by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (by norm_num)
    (PMF.pure witAutSIn) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure witAutEHalf)
    (PMF.pure (fun _ _ => witAutUnit, fun _ _ => witAutUnit))
    (fun _ => PMF.pure witAutUnit) (PMF.pure witAutUnit) (PMF.pure 0) he1
    (fun _ h _ _ i => by
      rw [(PMF.mem_support_pure_iff _ _).mp h]
      exact ⟨witAutUnit_abs_le 1 le_rfl i, witAutUnit_abs_le 1 le_rfl i⟩)
    (fun _ _ _ h i => by
      rw [(PMF.mem_support_pure_iff _ _).mp h]
      exact witAutUnit_abs_le 1 le_rfl i)
    (fun _ _ h i => by
      rw [(PMF.mem_support_pure_iff _ _).mp h]
      exact witAutUnit_abs_le 1 le_rfl i)
    (fun _ h _ _ => by
      rw [(PMF.mem_support_pure_iff _ _).mp h]
      rfl)
    witAutLUT witAutLUT_negacyclic 4 1 (by decide) (by decide)
    (by norm_num [windowedAutPBSNoiseBound, windowedAutBRNoiseBound, windowedAutMaxSteps]) htol
  exact ⟨hAut, hWin⟩

-- Boundary witnesses: `p = 1` (with `n = 0, m = 0, w = 0`) and `ℓ_ak = 0`.
example :
    let abk0 : AutBootKey 0 1 0 0 0 := ⟨Fin.elim0, ⟨Fin.elim0⟩, ⟨Fin.elim0⟩⟩
    let wbk0 : WindowedAutBootKey 0 0 1 0 0 0 := ⟨Fin.elim0, Fin.elim0, ⟨Fin.elim0⟩⟩
    let ksk0 : LWEKeySwitchKey 1 0 1 0 := ⟨fun _ r => r.elim0⟩
    ZMod.modulusSwitch 1 ((autPBS 0 0 0 abk0 ksk0 (fun _ => 0)
      (tfhePKEncrypt 0 2 (keyGenDet 1 0 0 0) ksk0 0 0 0 0)).phase
      (fun i => (Fin.elim0 i : ZMod 1))) = 0 ∧
    ZMod.modulusSwitch 1 ((windowedAutPBS 0 0 0 wbk0 ksk0 (fun _ => 0)
      (tfhePKEncrypt 0 2 (keyGenDet 1 0 0 0) ksk0 0 0 0 0)).phase
      (fun i => (Fin.elim0 i : ZMod 1))) = 0 ∧
    (windowedAutomorphicTFHEPKPBSGame (w := 1) (m := 1) (n := 0) (q := 16) (ℓ_g := 0) (ℓ_ks := 4)
      (p := 4) 0 0 0 1 (PMF.pure Fin.elim0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
      (PMF.pure 0) (PMF.pure (Fin.elim0, Fin.elim0)) (fun _ => PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
      (fun x => if x.val < 2 then 4 else -4) 1 1).succProbability ≤ 0 := by
  intro abk0 wbk0 ksk0
  have hℓ0 :
      (windowedAutomorphicTFHEPKPBSGame (w := 1) (m := 1) (n := 0) (q := 16) (ℓ_g := 0) (ℓ_ks := 4)
        (p := 4) 0 0 0 1 (PMF.pure Fin.elim0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
        (PMF.pure 0) (PMF.pure (Fin.elim0, Fin.elim0)) (fun _ => PMF.pure 0) (PMF.pure 0)
        (PMF.pure 0) (fun x => if x.val < 2 then 4 else -4) 1 1).succProbability ≤ 0 := by
    simpa using succProbability_windowedAutomorphicTFHEPKPBSGame_le
      (w := 1) (m := 1) (n := 0) (q := 16) (ℓ_g := 0) (ℓ_ak := 0) (ℓ_ks := 4) (p := 4)
      (fun _ _ => by norm_num) (fun _ _ => by norm_num) 0 0 1 0 0 0 0 0 0 0
      (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ => by norm_num)
      (PMF.pure Fin.elim0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
      (PMF.pure (Fin.elim0, Fin.elim0)) (fun _ => PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
      (fun x => if x.val < 2 then 4 else -4) (fun _ x => by fin_cases x <;> decide) 1 1
      (fun _ => by decide)
      (fun _ _ _ δ hδ => by
        have hδ0 : δ = 0 := by
          have : (|δ| : ℚ) ≤ 1 / 2 := by
            simpa [tfhePKNoiseBound, pkNoiseBound, Int.cast_abs] using hδ
          have hlt1 : |δ| < 1 := by exact_mod_cast (by linarith : (|δ| : ℚ) < 1)
          have h0 : 0 ≤ |δ| := abs_nonneg δ
          have : |δ| = 0 := by omega
          exact abs_eq_zero.mp this
        simp [hδ0])
      (fun _ => by norm_num [windowedAutPBSNoiseBound, windowedAutBRNoiseBound,
        windowedAutMaxSteps]) 0 0 0 0 0 0 (fun _ => 0) 0 0
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
      (fun _ => by simp) (fun _ => by simp) (fun _ h => absurd rfl h)
      (fun _ h => absurd rfl h) (fun _ => by simp)
  exact ⟨tfhePK_autPBS_decode_correct (fun h _ => absurd rfl h) 0 0 0 0 0 0 0 0 0 0
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) 0 0 0 0 0 0
      Fin.elim0 abk0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun h _ => absurd rfl h)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h _ => absurd rfl h)
      (fun h _ => absurd rfl h) ksk0 (fun _ r => r.elim0) (fun h => absurd rfl h)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun _ => 0)
      (fun h => absurd rfl h) 0 0 (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h),
    tfhePK_windowedAutPBS_decode_correct (fun h _ => absurd rfl h) (fun h _ => absurd rfl h)
      0 0 0 0 0 0 0 0 0 0 (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      0 0 0 0 0 0 Fin.elim0 wbk0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
      (fun h _ => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h _ => absurd rfl h) (fun h _ => absurd rfl h) ksk0 (fun _ r => r.elim0)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun h => absurd rfl h) (fun _ => 0) (fun h => absurd rfl h) 0 0
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h), hℓ0⟩

-- Active `m = 0, n = 0, w = 0, p = 4` boundary witness verifying `n ≠ 0 →` guards.
example :
    let abk0 : AutBootKey 0 16 0 0 0 := ⟨Fin.elim0, ⟨Fin.elim0⟩, ⟨Fin.elim0⟩⟩
    let wbk0 : WindowedAutBootKey 0 0 16 0 0 0 := ⟨Fin.elim0, Fin.elim0, ⟨Fin.elim0⟩⟩
    let ksk0 : LWEKeySwitchKey 1 0 16 4 := ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩
    let f : ZMod 2 → ZMod 16 := fun x => if x.val = 0 then 4 else -4
    ZMod.modulusSwitch 4 ((autPBS 0 0 1 abk0 ksk0 f
      (tfhePKEncrypt 1 2 (keyGenDet 1 0 0 0) ksk0 0 0 0 0)).phase
      (fun i => (Fin.elim0 i : ZMod 16))) = 1 ∧
    ZMod.modulusSwitch 4 ((windowedAutPBS 0 0 1 wbk0 ksk0 f
      (tfhePKEncrypt 1 2 (keyGenDet 1 0 0 0) ksk0 0 0 0 0)).phase
      (fun i => (Fin.elim0 i : ZMod 16))) = 1 := by
  have hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ (2 * (2 ^ 0 : ℚ) / (16 : ℚ) * (tfhePKNoiseBound (2 ^ 0) 0 0 0 0 1 4 0 : ℚ) +
        ((0 : ZMod 2).val : ℚ) * ((16 % 2 : ℕ) : ℚ) / (16 : ℚ)) +
        (1 / 2 + ∑ i : Fin 0, |((Fin.elim0 i : ℤ) : ℚ)|) →
      (if ((0 : ZMod 2) + (δ : ZMod 2)).val = 0 then (4 : ZMod 16) else -4) =
        (if (0 : ZMod 2).val = 0 then 4 else -4) := fun δ hδ => by
    have h1 : (|δ| : ℚ) ≤ 1 / 2 := by
      simpa [tfhePKNoiseBound, pkNoiseBound, Int.cast_abs] using hδ
    have h2 : |δ| < 1 := by exact_mod_cast (by linarith : (|δ| : ℚ) < 1)
    have := abs_nonneg δ
    simp [abs_eq_zero.mp (by omega : |δ| = 0)]
  exact ⟨tfhePK_autPBS_decode_correct (m := 0) (n := 0) (q := 16) (ℓ_g := 0) (ℓ_ak := 0)
      (ℓ_ks := 4) (p := 4) (fun _ h => absurd rfl h) 0 0 1 0 0 0 0 0 0 0
      (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ => by norm_num)
      0 0 0 0 0 0 Fin.elim0 _ Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun _ h => absurd rfl h)
      (fun _ k => k.elim0) (fun _ k => k.elim0) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
      ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩ (fun _ _ => 0) (fun _ _ _ => by simp [LWECiphertext.phase])
      (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun _ _ => by simp) (fun _ _ _ => by simp) _ (fun _ x => by fin_cases x <;> decide) 0 1
      (fun _ => by decide) (fun _ => hflat) (fun _ => by norm_num [autPBSNoiseBound,
        autBRNoiseBound]),
    tfhePK_windowedAutPBS_decode_correct (w := 0) (m := 0) (n := 0) (q := 16) (ℓ_g := 0)
      (ℓ_ak := 0) (ℓ_ks := 4) (p := 4) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
      0 0 1 0 0 0 0 0 0 0 (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ => by norm_num)
      0 0 0 0 0 0 Fin.elim0 _ Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun _ h => absurd rfl h)
      (fun _ k => k.elim0) (fun _ k => k.elim0) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
      ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩ (fun _ _ => 0) (fun _ _ _ => by simp [LWECiphertext.phase])
      (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun _ _ => by simp) (fun _ _ _ => by simp) _ (fun _ x => by fin_cases x <;> decide) 0 1
      (fun _ => by decide) (fun _ => hflat) (fun _ => by norm_num [windowedAutPBSNoiseBound,
        windowedAutBRNoiseBound, windowedAutMaxSteps])⟩

end PublicKeyTFHEAutomorphicTests
