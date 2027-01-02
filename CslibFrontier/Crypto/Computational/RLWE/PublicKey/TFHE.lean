/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.PublicKey
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Encoding
public import CslibFrontier.Crypto.Game.StatisticalIndistinguishability
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Computability.PolyTime.ZMod.ModulusSwitch
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.OfFnPositions
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Public-Key TFHE Encryption, Evaluation-Key Generation, and Error Bounds

Extends `CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` with RLWE-based public-key
TFHE encryption, word-level PPT key generation with `(bk, ksk)` evaluation keys, conditional
`Encryption.INDCPAOn F.validMessages` under `TFHE.RlweCircularSecure`, rank-`1` one-sample
`DecisionModuleLWEWith` on the public key, and rank-`1` two-sample `DecisionModuleLWEWith` on
encryption, and probabilistic public-key decoding-failure bounds (background:
[ChillottiGamaGeorgievaIzabachene2016], [LyubashevskyPeikertRegev2010]):

1. **Deterministic public-key TFHE encryption, decryption, and PBS bridge** (`tfhePKNoiseBound`,
   `tfhePKEncrypt`, `tfhePKEncrypt_phase_and_noise_le`, `tfhePK_decrypt_eq`,
   `tfhePK_pbs_decode_correct`, `tfheDecryptWord`): encrypts scalar `m : ZMod p` by
   `PublicKey.encryptDet 1`, extracts coefficient `0` with `TFHE.sampleExtract`, and switches from
   the RLWE secret `S` to `binarySecret q s_in` with `TFHE.lweKeySwitch`, composing directly into
   `TFHE.pbs_decode_correct`. Also provides the uniform polynomial-time word-level decryptor
   `tfheDecryptWord`.
2. **Word-level PPT key generation with `(bk, ksk)` and conditional `IND-CPA`**
   (`sInLawOfSample`, `bkErrLawOfSample`, `kskErrLawOfSample`, `tfhePKKeyGenWithEvalKeys`,
   `eval_tfhePKKeyGenWithEvalKeys`, `tfhePKKeyGenWithEvalKeys_map_pk_sk`,
   `isPPTOn_tfhePKKeyGenWithEvalKeys`, `tfhePK_indCPAOn_withEvalKeys_of_rlweCircularSecure`):
   samples `(pk, bk, ksk)` matching `TFHE.tfheEvalKeyLaw` and `TFHE.RlweCircularSecure` with
   `κ + |masks| + q.size`-bit `ProbComp.sampleModNat` masks, applies rank-`1` one-sample
   `DecisionModuleLWEWith` on the public key, and delegates to
   `PublicKey.indCPAOn_withAuxKey_of_keyIndistinguishable`.
3. **Probabilistic public-key TFHE decoding-failure game** (`tfhePKDecryptErrorGame`,
   `succProbability_tfhePKDecryptErrorGame_le`,
   `succProbability_tfhePKDecryptErrorGame_le_of_subgaussian`,
   `succProbability_tfhePKDecryptErrorGame_halfStep_eq_one`): six-tail union bound reusing
   `TFHE.lweKskLaw`, sub-Gaussian specialization reusing `RLWE.toOuterMeasure_polyOfCoeffLaw_le`
   and `TFHE.kskErrLaw_tail_subgaussian_le`, and exact `= 1` half-step overflow failure.

## Scope

This module complements `CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` (single-key
RLWE PKE without TFHE sample extraction or key switching),
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/EvalKeys.lean` (BFV/BGV evaluation keys),
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/Decrypt.lean` (word-level BFV/BGV decryption),
and `CslibFrontier/Crypto/Computational/RLWE/TFHE/Encoding.lean` (base views and
`RlweCircularSecure`) and `CslibFrontier/Crypto/Computational/RLWE/TFHE/Concrete.lean`
(secret-key/accumulator views). No new hardness assumption is introduced:
`tfhePK_indCPAOn_withEvalKeys_of_rlweCircularSecure` keeps `TFHE.RlweCircularSecure` strictly
separate from rank-`1` one-sample `DecisionModuleLWEWith` on the public key (`hpkLWE`) and
rank-`1` two-sample `DecisionModuleLWEWith` on encryption (`henc`), and reuses
`PublicKey.encryptWithAuxKey` and `PublicKey.indCPAOn_withAuxKey_of_keyIndistinguishable`.
In `tfhePKKeyGenWithEvalKeys`, the public key uses `η = 1` and the returned secret-key word
bundles `(s_in, s)` as `encProd encBits encBits (encList encBool sIn, encList encNat s)`. The
word-level decryptor `tfheDecryptWord` decodes scalar `encodeLWECt` ciphertexts under binary
secrets; word-level encryption and `IND-CPA^D` security are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.tfhePKNoiseBound`, `Cslib.Crypto.RLWE.PublicKey.tfhePKEncrypt`:
  additive noise budget and deterministic RLWE-to-LWE public-key TFHE encryption.
* `Cslib.Crypto.RLWE.PublicKey.tfheDecryptWord` (interface lemma `tfheDecryptWord_eq`):
  word-level scalar TFHE decryption for binary secrets and `TFHE.encodeLWECt` ciphertexts.
* `Cslib.Crypto.RLWE.PublicKey.sInLawOfSample`, `Cslib.Crypto.RLWE.PublicKey.bkErrLawOfSample`,
  `Cslib.Crypto.RLWE.PublicKey.kskErrLawOfSample`: law decoders mapping word-level samplers into
  the error and secret distributions of `TFHE.tfheEvalKeyLaw`.
* `Cslib.Crypto.RLWE.PublicKey.encBkErrResidues`: binary encoding of paired RGSW
  bootstrapping-key error residue lists.
* `Cslib.Crypto.RLWE.PublicKey.formatRGSWRowRes`,
  `Cslib.Crypto.RLWE.PublicKey.formatLWEKskRes`: reusable residue-list formatters for RGSW
  bootstrapping rows and LWE key-switching keys.
* `Cslib.Crypto.RLWE.PublicKey.flatToKskMasksEquiv`,
  `Cslib.Crypto.RLWE.PublicKey.flatToBkMasksEquiv`: row-major equivalences reshaping flat
  `ZMod q` vectors into LWE KSK and RGSW mask arrays.
* `Cslib.Crypto.RLWE.PublicKey.tfhePKKeyGenWithEvalKeys` (interface lemmas
  `eval_tfhePKKeyGenWithEvalKeys`, `tfhePKKeyGenWithEvalKeys_map_pk_sk`): word-level TFHE key
  generation returning `((bk, ksk), pk)` and `(s_in, s)`.
* `Cslib.Crypto.RLWE.PublicKey.tfhePKDecryptErrorGame`: fresh public-key TFHE decryption-failure
  experiment using `TFHE.lweKskLaw`.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.tfhePKEncrypt_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.PublicKey.tfhePK_decrypt_eq`,
  `Cslib.Crypto.RLWE.PublicKey.tfhePK_pbs_decode_correct`: phase bound, exact modulus-switched
  decryption, and direct composition into `TFHE.pbs_decode_correct`.
* `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_tfheDecryptWord`: uniform polynomial-time
  realizability of `tfheDecryptWord`.
* `Cslib.Crypto.RLWE.PublicKey.formatRGSWRowRes_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rgswRowPairList_eq`,
  `Cslib.Crypto.RLWE.PublicKey.bkPairFlatten_eq_encBkResidues`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_formatBkLoop`,
  `Cslib.Crypto.RLWE.PublicKey.formatLWEKskRes_eq`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_formatLWEKskRes`,
  `Cslib.Crypto.RLWE.PublicKey.decode_bkMask_eq`,
  `Cslib.Crypto.RLWE.PublicKey.decode_kskMask_eq`,
  `Cslib.Crypto.RLWE.PublicKey.idealPKWord_eq_moduleLWE`,
  `Cslib.Crypto.RLWE.PublicKey.bind_uniformOfFintype_decode_eq`,
  `Cslib.Crypto.RLWE.PublicKey.indCPAOn_of_evkKeyInd`: shared residue-formatting, slice-decoding,
  rank-`1` `ModuleLWE`, and evaluation-key `IND-CPA` bridge lemmas.
* `Cslib.Crypto.RLWE.PublicKey.isPPTOn_tfhePKKeyGenWithEvalKeys`,
  `Cslib.Crypto.RLWE.PublicKey.tfhePK_indCPAOn_withEvalKeys_of_rlweCircularSecure`: PPT
  realizability and conditional `IND-CPA` step with public `(bk, ksk)`.
* `Cslib.Crypto.RLWE.PublicKey.succProbability_tfhePKDecryptErrorGame_le`,
  `Cslib.Crypto.RLWE.PublicKey.succProbability_tfhePKDecryptErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.PublicKey.succProbability_tfhePKDecryptErrorGame_halfStep_eq_one`: six-tail
  union bound, sub-Gaussian tail bound, and exact `= 1` half-step failure.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE.TFHE Cslib.Negacyclic Probability ProbabilityTheory
open Turing.MultiTapeTM
open scoped BigOperators NNReal ENNReal

/-! ### 1. Deterministic Public-Key TFHE Encryption, Decryption, and PBS Bridge -/

/-- Additive noise bound `pkNoiseBound d B_s B_pk B_u B_e' + d * ℓ_ks * (2 ^ b_ks - 1) * B_ks`
for public-key TFHE encryption (`encryptDet 1` followed by `sampleExtract` and
`lweKeySwitch`). -/
@[expose] def tfhePKNoiseBound (d B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℕ) : ℕ :=
  pkNoiseBound d B_s B_pk B_u B_e' + d * ℓ_ks * (2 ^ b_ks - 1) * B_ks

/-- Deterministic RLWE-based public-key TFHE encryption of `m : ZMod p`: encrypts the constant
scaled plaintext `m.val * ⌊q / p⌋` under `pk` with `encryptDet 1`, extracts coefficient `0` via
`TFHE.sampleExtract`, and switches to the output LWE key via `TFHE.lweKeySwitch b_ks ksk`. -/
@[expose] def tfhePKEncrypt {d n q ℓ_ks : ℕ} [NeZero d] (b_ks p : ℕ)
    (pk : Ciphertext d q) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (u e₀ e₁ : Negacyclic (ZMod q) d) (m : ZMod p) : LWECiphertext n q :=
  lweKeySwitch b_ks ksk
    (sampleExtract (encryptDet 1 pk u e₀ e₁
      (algebraMap (ZMod q) (Negacyclic (ZMod q) d) ((m.val * (q / p) : ℕ) : ZMod q))))

/-- Phase identity and additive integer noise bound for `tfhePKEncrypt` under an honestly generated
public key `keyGenDet 1 (castPoly S) a (castPoly e_pk)` and valid LWE key-switching key `ksk` for
an arbitrary output secret `s : Fin n → ZMod q`. -/
theorem tfhePKEncrypt_phase_and_noise_le {d n q ℓ_ks p : ℕ} [NeZero d] [NeZero q]
    (b_ks B_s B_pk B_u B_e' B_ks : ℕ) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S e_pk u e₀ e₁ : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d)
    (s : Fin n → ZMod q) (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : q ≠ 1 → IsLWEKeySwitchKey b_ks s (castPoly S).coeffs ksk e_ksk)
    (hS : q ≠ 1 → ∀ i, |S.coeffs i| ≤ B_s) (he_pk : q ≠ 1 → ∀ i, |e_pk.coeffs i| ≤ B_pk)
    (hu : q ≠ 1 → ∀ i, |u.coeffs i| ≤ B_u) (he₀ : q ≠ 1 → ∀ i, |e₀.coeffs i| ≤ B_e')
    (he₁ : q ≠ 1 → ∀ i, |e₁.coeffs i| ≤ B_e') (he_ksk : q ≠ 1 → ∀ j r, |e_ksk j r| ≤ B_ks)
    (m : ZMod p) :
    ∃ e : ℤ,
      (tfhePKEncrypt b_ks p (keyGenDet 1 (castPoly S) a (castPoly e_pk)) ksk
          (castPoly u) (castPoly e₀) (castPoly e₁) m).phase s =
        ((((q / p : ℕ) : ℤ) * (m.val : ℤ) + e : ℤ) : ZMod q) ∧
      |e| ≤ (tfhePKNoiseBound d B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℤ) := by
  by_cases hq1 : q = 1
  · subst hq1
    exact ⟨0, Subsingleton.elim _ _, Int.natCast_nonneg _⟩
  let ct_rlwe := encryptDet 1 (keyGenDet 1 (castPoly S) a (castPoly e_pk))
    (castPoly u) (castPoly e₀) (castPoly e₁)
    (algebraMap (ZMod q) (Negacyclic (ZMod q) d) ((m.val * (q / p) : ℕ) : ZMod q))
  let e_pk_tot := (e_pk * u + e₁ - e₀ * S).coeffs 0
  let e_ks := lweKSNoise b_ks (sampleExtract ct_rlwe).mask e_ksk
  refine ⟨e_pk_tot - e_ks, ?_, ?_⟩
  · change (lweKeySwitch b_ks ksk (sampleExtract ct_rlwe)).phase s = _
    rw [phase_lweKeySwitch b_ks hq_ks s (castPoly S).coeffs ksk e_ksk (hksk hq1),
      phase_sampleExtract (castPoly S) ct_rlwe]
    dsimp only [ct_rlwe]
    rw [phase_encryptDet_keyGenDet, Nat.cast_one, one_smul, Negacyclic.coeffs_add, Pi.add_apply,
      Negacyclic.coeffs_algebraMap, Fin.val_zero, ite_eq_left rfl]
    have hcast : ((castPoly e_pk * castPoly u + castPoly e₁ - castPoly e₀ * castPoly S :
        Negacyclic (ZMod q) d)).coeffs 0 = (e_pk_tot : ZMod q) := by
      have hpoly : (castPoly (e_pk * u + e₁ - e₀ * S) : Negacyclic (ZMod q) d) =
          castPoly e_pk * castPoly u + castPoly e₁ - castPoly e₀ * castPoly S := by
        simp [map_sub, map_add, map_mul]
      rw [← hpoly]
      rfl
    rw [hcast]
    dsimp only [e_ks, ct_rlwe]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    ring
  · have h1 := abs_pkNoise_le (hS hq1) (he_pk hq1) (hu hq1) (he₀ hq1) (he₁ hq1) 0
    have h2 := abs_lweKSNoise_le b_ks B_ks (sampleExtract ct_rlwe).mask e_ksk (he_ksk hq1)
    have hsub := abs_sub e_pk_tot e_ks
    have hbd : (tfhePKNoiseBound d B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℤ) =
        (pkNoiseBound d B_s B_pk B_u B_e' : ℤ) +
          ((d * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_ks : ℕ) : ℤ) := by
      exact_mod_cast (rfl : tfhePKNoiseBound d B_s B_pk B_u B_e' b_ks ℓ_ks B_ks =
        pkNoiseBound d B_s B_pk B_u B_e' + d * ℓ_ks * (2 ^ b_ks - 1) * B_ks)
    linarith

/-- Exact modulus-switched decryption for `tfhePKEncrypt`: recovers `m : ZMod p` whenever the
output noise budget satisfies `2 * p * tfhePKNoiseBound ... + 2 * (p - 1) * (q % p) < q`. -/
theorem tfhePK_decrypt_eq {d n q ℓ_ks p : ℕ} [NeZero d] [NeZero p]
    (b_ks B_s B_pk B_u B_e' B_ks : ℕ) (hq_ks : p ≠ 1 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S e_pk u e₀ e₁ : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d)
    (s_in : Fin n → Bool) (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : p ≠ 1 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (hS : p ≠ 1 → ∀ i, |S.coeffs i| ≤ B_s) (he_pk : p ≠ 1 → ∀ i, |e_pk.coeffs i| ≤ B_pk)
    (hu : p ≠ 1 → ∀ i, |u.coeffs i| ≤ B_u) (he₀ : p ≠ 1 → ∀ i, |e₀.coeffs i| ≤ B_e')
    (he₁ : p ≠ 1 → ∀ i, |e₁.coeffs i| ≤ B_e') (he_ksk : p ≠ 1 → ∀ j r, |e_ksk j r| ≤ B_ks)
    (hbudget : p ≠ 1 → 2 * p * tfhePKNoiseBound d B_s B_pk B_u B_e' b_ks ℓ_ks B_ks +
      2 * (p - 1) * (q % p) < q)
    (m : ZMod p) :
    ZMod.modulusSwitch p
      ((tfhePKEncrypt b_ks p (keyGenDet 1 (castPoly S) a (castPoly e_pk)) ksk
          (castPoly u) (castPoly e₀) (castPoly e₁) m).phase (binarySecret q s_in)) = m := by
  by_cases hp1 : p = 1
  · subst hp1
    exact Subsingleton.elim _ _
  have hbud := hbudget hp1
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨e, hph, hbd⟩ := tfhePKEncrypt_phase_and_noise_le b_ks B_s B_pk B_u B_e' B_ks (hq_ks hp1)
    S e_pk u e₀ e₁ a (binarySecret q s_in) ksk e_ksk (fun _ => hksk hp1) (fun _ => hS hp1)
    (fun _ => he_pk hp1)
    (fun _ => hu hp1) (fun _ => he₀ hp1) (fun _ => he₁ hp1) (fun _ => he_ksk hp1) m
  rw [hph]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hbd hbud

/-- End-to-end public-key TFHE programmable bootstrapping bridge: encrypts `m : ZMod (2 * d)` via
`tfhePKEncrypt`, refreshes it through `TFHE.pbs b_g b_ks bk ksk f`, and recovers `outMsg : ZMod p`
via `ZMod.modulusSwitch p`. -/
theorem tfhePK_pbs_decode_correct {d n q ℓ ℓ_ks p : ℕ} [NeZero d] [NeZero p]
    (b_g b_ks B_s B_pk B_u B_e' B_rgsw B_ks : ℕ)
    (hq_g : p ≠ 1 → n ≠ 0 → q ≤ 2 ^ (ℓ * b_g)) (hq_ks : p ≠ 1 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (S e_pk u e₀ e₁ : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e_bk₀ e_bk₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : p ≠ 1 → IsBootstrappingKey b_g (castPoly S) s_in bk e_bk₀ e_bk₁)
    (he_bk₀ : p ≠ 1 → ∀ k j i, |(e_bk₀ k j).coeffs i| ≤ B_rgsw)
    (he_bk₁ : p ≠ 1 → ∀ k j i, |(e_bk₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : p ≠ 1 → IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (hS : p ≠ 1 → ∀ i, |S.coeffs i| ≤ B_s) (he_pk : p ≠ 1 → ∀ i, |e_pk.coeffs i| ≤ B_pk)
    (hu : p ≠ 1 → ∀ i, |u.coeffs i| ≤ B_u) (he₀ : p ≠ 1 → ∀ i, |e₀.coeffs i| ≤ B_e')
    (he₁ : p ≠ 1 → ∀ i, |e₁.coeffs i| ≤ B_e') (he_ksk : p ≠ 1 → ∀ j r, |e_ksk j r| ≤ B_ks)
    (f : ZMod (2 * d) → ZMod q) (hf : p ≠ 1 → IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfm : p ≠ 1 → f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hflat : p ≠ 1 → ∀ δ : ℤ,
      |(δ : ℚ)| ≤
        ((2 * d : ℚ) / q * (tfhePKNoiseBound d B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℚ) +
          (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q) +
        (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hbudget : p ≠ 1 →
      2 * p * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_ks + 2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p
      ((pbs b_g b_ks bk ksk f
          (tfhePKEncrypt b_ks (2 * d) (keyGenDet 1 (castPoly S) a (castPoly e_pk)) ksk
            (castPoly u) (castPoly e₀) (castPoly e₁) m)).phase (binarySecret q s_in)) = outMsg := by
  by_cases hp1 : p = 1
  · subst hp1
    exact Subsingleton.elim _ _
  have hbud := hbudget hp1
  let _ : NeZero q := ⟨by omega⟩
  let _ : NeZero (2 * d) := ⟨(Nat.mul_pos two_pos (NeZero.pos d)).ne'⟩
  obtain ⟨e, hph, hbd⟩ := tfhePKEncrypt_phase_and_noise_le b_ks B_s B_pk B_u B_e' B_ks (hq_ks hp1)
    S e_pk u e₀ e₁ a (binarySecret q s_in) ksk e_ksk (fun _ => hksk hp1) (fun _ => hS hp1)
    (fun _ => he_pk hp1)
    (fun _ => hu hp1) (fun _ => he₀ hp1) (fun _ => he₁ hp1) (fun _ => he_ksk hp1) m
  have h0' : |(2 * d : ℚ) / q * ((((q / (2 * d) : ℕ) : ℤ) * (m.val : ℤ) + e : ℤ) : ℚ) -
      (m.val : ℚ)| ≤
      (2 * d : ℚ) / q * (tfhePKNoiseBound d B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℚ) +
        (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q := by
    have h0 := abs_scaled_div_sub_le (q := q) (p := 2 * d) m.val e
    have h1 : (2 * d : ℚ) / q * |(e : ℚ)| ≤
        (2 * d : ℚ) / q * (tfhePKNoiseBound d B_s B_pk B_u B_e' b_ks ℓ_ks B_ks : ℚ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hbd) (by positivity)
    have heq : ((((q / (2 * d) : ℕ) : ℤ) * (m.val : ℤ) + e : ℤ) : ℚ) =
        (((m.val : ℤ) * (q / (2 * d) : ℕ) + e : ℤ) : ℚ) := by
      push_cast
      ring
    rw [heq]
    have h0a : |(2 * d : ℚ) / q * (((m.val : ℤ) * (q / (2 * d) : ℕ) + e : ℤ) : ℚ) -
        (m.val : ℚ)| ≤
        (2 * d : ℚ) / q * |(e : ℚ)| + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        using h0
    linarith
  by_cases hn0 : n = 0
  · subst hn0
    have hpbs : ∀ ct, pbs b_g b_ks bk ksk f ct = pbs (ℓ := 1) q b_ks Fin.elim0 ksk f ct :=
      fun _ => by
        simp only [pbs_eq, blindRotate_eq, Fin.foldl_zero]
    rw [hpbs]
    exact pbs_decode_correct (ℓ := 1) q b_ks B_rgsw B_ks (by simpa using Nat.lt_two_pow_self.le)
      (hq_ks hp1) (castPoly S) s_in Fin.elim0 Fin.elim0 Fin.elim0 (fun k => k.elim0)
      (fun k => k.elim0) (fun k => k.elim0) ksk e_ksk (hksk hp1) (he_ksk hp1) f (hf hp1) _ m
      (((q / (2 * d) : ℕ) : ℤ) * (m.val : ℤ) + e) _ outMsg hph h0' (hflat hp1) (hfm hp1)
      (by simpa [pbsNoiseBound] using hbud)
  · exact pbs_decode_correct b_g b_ks B_rgsw B_ks (hq_g hp1 hn0) (hq_ks hp1) (castPoly S) s_in
      bk e_bk₀ e_bk₁ (hbk hp1) (he_bk₀ hp1) (he_bk₁ hp1) ksk e_ksk (hksk hp1) (he_ksk hp1) f
      (hf hp1) _ m (((q / (2 * d) : ℕ) : ℤ) * (m.val : ℤ) + e) _ outMsg hph h0' (hflat hp1)
      (hfm hp1) hbud

private theorem nat_eq_zmod_val {q a : ℕ} {b : ZMod q} (ha : a < q)
    (h : (a : ZMod q) = b) : a = b.val := by
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast, Nat.mod_eq_of_lt ha] at hv

/-- Word-level scalar TFHE decryption for binary secrets (`encList encBool`) and `TFHE.encodeLWECt`
ciphertexts: computes `(body - dot(mask, s_in)) mod q` and applies integer-only
`ZMod.modulusSwitchResidue q p`. -/
def tfheDecryptWord (p q : ℕ) (sk ct : List Bool) : List Bool :=
  let s := (Decoder.bool.list).decode sk
  let pair := (Decoder.bits.pair Decoder.nat.list).decode ct
  let rows := (Decoder.nat.list.list).decode pair.1
  let a := rows.getD 0 []
  let b := pair.2.getD 0 0
  let dot := ((List.range a.length).map fun i => if s.getD i false then a.getD i 0 else 0).sum % q
  let ph := (b % q + (q - dot)) % q
  encNat (ZMod.modulusSwitchResidue q p (ph : ℤ))

/-- `tfheDecryptWord` agrees with `ZMod.modulusSwitch p (ct.phase (binarySecret q s_in))` on
encoded binary secrets and `encodeLWECt` ciphertexts. -/
theorem tfheDecryptWord_eq {n q p : ℕ}
    (s_in : Fin n → Bool) (ct : LWECiphertext n q) :
    tfheDecryptWord p q (encList encBool (List.ofFn s_in)) (encodeLWECt ct) =
      encNat (ZMod.modulusSwitch p (ct.phase (binarySecret q s_in))).val := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [tfheDecryptWord, ZMod.modulusSwitch, ZMod.modulusSwitchResidue]
  by_cases hp0 : p = 0
  · subst hp0
    have hdiv : ((q : ℤ) / (2 * (q : ℤ))) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    simp [tfheDecryptWord, ZMod.modulusSwitch, ZMod.modulusSwitchResidue, hdiv]
  let _ : NeZero q := ⟨hq0⟩
  let _ : NeZero p := ⟨hp0⟩
  unfold tfheDecryptWord encodeLWECt ModuleLWE.encodeSample ModuleSIS.encodeMatrix SIS.encodeMatrix
  simp only [Decoder.decode_enc, expandModuleMatrix, List.ofFn_succ, List.ofFn_zero,
    List.getD_cons_zero, List.length_ofFn, lwePairToCtEquiv, flattenPolyVec,
    Equiv.coe_fn_symm_mk]
  have hbody0 : ((Function.uncurry fun (_ : Fin 1) (_ : Fin 1) => ct.body) ∘
      ⇑(finProdFinEquiv (m := 1) (n := 1)).symm) 0 = ct.body := rfl
  have hmask0 : (List.ofFn fun j : Fin (n * 1) =>
      (Matrix.of (fun (p : Fin (1 * 1)) (c : Fin (n * 1)) =>
        rotMatrix (fun _ : Fin 1 => ct.mask ((finProdFinEquiv (m := n) (n := 1)).symm c).1)
          ((finProdFinEquiv (m := 1) (n := 1)).symm p).2
          ((finProdFinEquiv (m := n) (n := 1)).symm c).2) 0 j).val) =
      List.ofFn fun j : Fin n => (ct.mask j).val :=
    List.ext_getElem (by simp) fun j hj _ => by
      simp [rotMatrix, Fin.divNat]
  rw [hbody0, hmask0]
  simp only [mul_one]
  set rawDot := ((List.range n).map fun i =>
    if (List.ofFn s_in).getD i false = true
    then (List.ofFn fun j => (ct.mask j).val).getD i 0
    else 0).sum
  have hsum : rawDot = ∑ i : Fin n, if s_in i then (ct.mask i).val else 0 := by
    have hmap : ((List.range n).map fun i =>
        if (List.ofFn s_in).getD i false = true
        then (List.ofFn fun j => (ct.mask j).val).getD i 0
        else 0) = List.ofFn fun i : Fin n => if s_in i then (ct.mask i).val else 0 :=
      List.ext_getElem (by simp) fun i hi _ => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show i < n by simpa using hi]
    exact (congrArg List.sum hmap).trans List.sum_ofFn
  have hdot : ((rawDot % q : ℕ) : ZMod q) = ct.mask ⬝ᵥ binarySecret q s_in := by
    rw [ZMod.natCast_mod, hsum, Nat.cast_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : s_in i <;> simp [binarySecret, h]
  have hph : (ct.body.val % q + (q - rawDot % q)) % q = (ct.phase (binarySecret q s_in)).val :=
    nat_eq_zmod_val (Nat.mod_lt _ (NeZero.pos q)) (by
      rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_zmod_val,
        Nat.cast_sub (Nat.mod_lt _ (NeZero.pos q)).le, ZMod.natCast_self, zero_sub, hdot,
        LWECiphertext.phase, sub_eq_add_neg])
  exact congrArg encNat (by
    rw [ZMod.modulusSwitchResidue_eq_val (NeZero.pos q) (NeZero.pos p), Int.cast_natCast, hph,
      ZMod.natCast_zmod_val])

/-- `tfheDecryptWord` is computable in uniform polynomial time in `(1^κ, sk, ct)` for binary `p`
and `q`. -/
theorem computableInPolyTime_tfheDecryptWord {p q : ℕ → ℕ}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hq : ComputableInPolyTime q encUnary encNat) :
    ComputableInPolyTime (fun x : ℕ × List Bool × List Bool =>
      tfheDecryptWord (p x.1) (q x.1) x.2.1 x.2.2) (encKeyedInput encBits) encBits := by
  have _ := ComputableInPolyTime.modulusSwitchResidue
  realize_ppt [tfheDecryptWord]

/-! ### 2. Word-Level PPT Key Generation and Conditional `IND-CPA` -/

/-- Format one side (`ℓ` gadget rows) of an RGSW ciphertext in flat `encBkResidues` order. -/
@[expose] def formatRGSWRowRes (d q b_g ℓ : ℕ) (sRes payloadRes rawA : List ℕ)
    (eList : List (List ℕ)) (off : ℕ) : List ℕ :=
  ((List.range ℓ).map fun j =>
    let a := padResidues d q ((rawA.drop ((off + j) * d)).take d)
    let e := eList.getD (off + j) []
    let scaled := scaleResidues q (powMod q 2 (j * b_g)) (padResidues d q payloadRes)
    let body := addResidues q (mulAddRes d q 1 a sRes e) scaled
    a ++ body).flatten

/-- `formatRGSWRowRes` emits the canonical `(a, a * S + 2^(j * b_g) • payload + e)` residue
pairs in gadget-row order. -/
theorem formatRGSWRowRes_eq {d q : ℕ} [NeZero q] (b_g ℓ : ℕ)
    (sRes payloadRes rawA : List ℕ) (eList : List (List ℕ)) (off : ℕ) :
    formatRGSWRowRes d q b_g ℓ sRes payloadRes rawA eList off =
      ((List.range ℓ).map fun j =>
        let a := decodePolyResidues d q ((rawA.drop ((off + j) * d)).take d)
        let e := decodePolyResidues d q (eList.getD (off + j) [])
        let body := a * decodePolyResidues d q sRes +
          (2 ^ (j * b_g) : ZMod q) • decodePolyResidues d q payloadRes + e
        polyResidues a.coeffs ++ polyResidues body.coeffs).flatten := by
  unfold formatRGSWRowRes
  refine congrArg List.flatten (List.map_congr_left fun j _ => ?_)
  simp only [padResidues_eq_polyResidues, mulAddRes_eq, Nat.cast_one, one_smul,
    scaleResidues_polyResidues, powMod_of_ne_zero (NeZero.ne q), ZMod.natCast_mod,
    addResidues_polyResidues, Nat.cast_pow, Nat.cast_ofNat]
  exact congrArg (polyResidues _ ++ polyResidues ·) (congrArg Negacyclic.coeffs (add_right_comm ..))

private def formatBkRes (d n q b_g ℓ : ℕ) (sInList : List Bool) (sRes rawA0 rawA1 : List ℕ)
    (e0List e1List : List (List ℕ)) : List ℕ :=
  let sP := padResidues d q sRes
  let negS := subResidues q (List.replicate d 0) sP
  ((List.range n).map fun i =>
    let flag := sInList.getD i false
    let m0 := if flag then negS else []
    let m1 := if flag then [1] else []
    formatRGSWRowRes d q b_g ℓ sRes m0 rawA0 e0List (i * ℓ) ++
      formatRGSWRowRes d q b_g ℓ sRes m1 rawA1 e1List (i * ℓ)).flatten

private theorem formatBkRes_row_eq {d q : ℕ} [NeZero q] (b_g ℓ : ℕ)
    (sInList : List Bool) (sRes rawA0 rawA1 : List ℕ) (e0List e1List : List (List ℕ)) (i : ℕ) :
    let S := decodePolyResidues d q sRes
    let m : Negacyclic (ZMod q) d := if sInList.getD i false then 1 else 0
    formatRGSWRowRes d q b_g ℓ sRes
        (if sInList.getD i false then subResidues q (List.replicate d 0) (padResidues d q sRes)
          else []) rawA0 e0List (i * ℓ) ++
      formatRGSWRowRes d q b_g ℓ sRes (if sInList.getD i false then [1] else [])
        rawA1 e1List (i * ℓ) =
      ((List.range ℓ).map fun j =>
        let ai := decodePolyResidues d q ((rawA0.drop ((i * ℓ + j) * d)).take d)
        let ei := decodePolyResidues d q (e0List.getD (i * ℓ + j) [])
        let bi := ai * S + (2 ^ (j * b_g) : ZMod q) • (-m * S) + ei
        polyResidues ai.coeffs ++ polyResidues bi.coeffs).flatten ++
      ((List.range ℓ).map fun j =>
        let ai := decodePolyResidues d q ((rawA1.drop ((i * ℓ + j) * d)).take d)
        let ei := decodePolyResidues d q (e1List.getD (i * ℓ + j) [])
        let bi := ai * S + (2 ^ (j * b_g) : ZMod q) • m + ei
        polyResidues ai.coeffs ++ polyResidues bi.coeffs).flatten := by
  intro S m
  have h1 : decodePolyResidues d q [1] = (1 : Negacyclic (ZMod q) d) := by
    ext c
    simp only [decodePolyResidues, Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_one]
    cases c.val <;> simp
  rw [formatRGSWRowRes_eq, formatRGSWRowRes_eq]
  cases h : sInList.getD i false
  · simp only [m, h, Bool.false_eq_true, ↓reduceIte, neg_zero, zero_mul, smul_zero, add_zero,
      decodePolyResidues_nil, S]
  · simp only [m, h, ↓reduceIte, h1, padResidues_eq_polyResidues,
      Cslib.Crypto.RLWE.negResidues_polyResidues,
      decodePolyResidues_polyResidues, neg_mul, one_mul, S]
    rfl

/-- Flatten a length-`ℓ` vector of paired `ZMod q` polynomial residue lists in `bkVectorEquiv`
index order. -/
theorem rgswRowPairList_eq {d q ℓ : ℕ} (f g : Fin ℓ → Negacyclic (ZMod q) d) :
    (List.ofFn fun j => polyResidues (f j).coeffs ++ polyResidues (g j).coeffs).flatten =
      List.ofFn fun idx : Fin (ℓ * (2 * d)) =>
        let p := (finProdFinEquiv (m := ℓ) (n := 2 * d)).symm idx
        let q' := (finProdFinEquiv (m := 2) (n := d)).symm p.2
        (if q'.1 = 0 then (f p.1).coeffs q'.2 else (g p.1).coeffs q'.2).val := by
  simp_rw [show ∀ u v : Fin d → ZMod q, polyResidues u ++ polyResidues v = (List.ofFn fun
    mb : Fin 2 => List.ofFn fun c => (if mb = 0 then u c else v c).val).flatten from
    fun _ _ => by simp [polyResidues], Cslib.ForMathlib.List.flatten_ofFn_ofFn]

/-- Flattening `n × 2 × (ℓ × 2 × d)` `ZMod q` coefficients in `bkVectorEquiv` order equals
`encBkResidues`. -/
theorem bkPairFlatten_eq_encBkResidues {d n q ℓ : ℕ}
    (bk : Fin n → RGSWCiphertext d q ℓ)
    (g : Fin n → Fin 2 → Fin ℓ → Fin 2 → Fin d → ℕ)
    (hg : ∀ i s j m c,
      g i s j m c = (bkVectorEquiv d n q ℓ bk (bkIdxEquiv d n ℓ (i, s, j, m, c))).val) :
    (List.ofFn fun i : Fin n => (List.ofFn fun s : Fin 2 =>
      List.ofFn fun idx : Fin (ℓ * (2 * d)) =>
        let p := (finProdFinEquiv (m := ℓ) (n := 2 * d)).symm idx
        let q' := (finProdFinEquiv (m := 2) (n := d)).symm p.2
        g i s p.1 q'.1 q'.2).flatten).flatten = encBkResidues bk := by
  simp_rw [Cslib.ForMathlib.List.flatten_ofFn_ofFn]
  refine List.ext_getElem (by simp [encBkResidues, bkResidueCount]) fun t ht _ => ?_
  simp only [encBkResidues, List.getElem_ofFn]
  refine (hg _ _ _ _ _).trans (congrArg (fun x => (bkVectorEquiv d n q ℓ bk x).val) ?_)
  exact Fin.ext (congrArg Fin.val
    ((bkIdxEquiv d n ℓ).apply_symm_apply ⟨t, by simpa [bkResidueCount] using ht⟩))

private theorem formatBkRes_eq {d n q : ℕ} [NeZero q] (b_g ℓ : ℕ)
    (sInList : List Bool) (sRes rawA0 rawA1 : List ℕ) (e0List e1List : List (List ℕ)) :
    let S := decodePolyResidues d q sRes
    let s_in : Fin n → Bool := fun i => sInList.getD i.val false
    let a₀ : Fin n → Fin ℓ → Negacyclic (ZMod q) d := fun i j =>
      decodePolyResidues d q ((rawA0.drop ((i.val * ℓ + j.val) * d)).take d)
    let a₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d := fun i j =>
      decodePolyResidues d q ((rawA1.drop ((i.val * ℓ + j.val) * d)).take d)
    let e₀ : Fin n → Fin ℓ → Negacyclic ℤ d := fun i j =>
      centerLiftPoly (decodePolyResidues d q (e0List.getD (i.val * ℓ + j.val) []))
    let e₁ : Fin n → Fin ℓ → Negacyclic ℤ d := fun i j =>
      centerLiftPoly (decodePolyResidues d q (e1List.getD (i.val * ℓ + j.val) []))
    formatBkRes d n q b_g ℓ sInList sRes rawA0 rawA1 e0List e1List =
      encBkResidues (fun i => rgswEncrypt b_g S (if s_in i then 1 else 0)
        (a₀ i) (a₁ i) (e₀ i) (e₁ i)) := by
  intro S s_in a₀ a₁ e₀ e₁
  have hrow := @rgswRowPairList_eq d q ℓ
  dsimp only [formatBkRes]
  simp_rw [List.map_range_eq_ofFn, fun i : Fin n => (formatBkRes_row_eq b_g ℓ sInList sRes rawA0
    rawA1 e0List e1List i.val).trans (by rw [List.map_range_eq_ofFn, hrow,
      List.map_range_eq_ofFn, hrow]),
    show ∀ u v : Fin (ℓ * (2 * d)) → ℕ, List.ofFn u ++ List.ofFn v = (List.ofFn fun
      s : Fin 2 => List.ofFn fun x => if s = 0 then u x else v x).flatten from fun _ _ => by simp]
  refine Eq.trans ?_ (bkPairFlatten_eq_encBkResidues
    (fun i => rgswEncrypt b_g S (if s_in i then 1 else 0) (a₀ i) (a₁ i) (e₀ i) (e₁ i))
    (fun i s j m c =>
      if s = 0 then
        (if m = 0 then (a₀ i j).coeffs c
         else (a₀ i j * S + (2 ^ (j.val * b_g) : ZMod q) • (-(if s_in i then 1 else 0) * S) +
           decodePolyResidues d q (e0List.getD (i.val * ℓ + j.val) [])).coeffs c).val
      else
        (if m = 0 then (a₁ i j).coeffs c
         else (a₁ i j * S + (2 ^ (j.val * b_g) : ZMod q) • (if s_in i then 1 else 0) +
           decodePolyResidues d q (e1List.getD (i.val * ℓ + j.val) [])).coeffs c).val)
    fun i s j m c => ?_)
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun i =>
      congrArg List.flatten (congrArg List.ofFn (funext fun s =>
        congrArg List.ofFn (funext fun idx => ?_)))))
    fin_cases s <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte,
      a₀, a₁, s_in, S]
  · simp only [bkVectorEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    fin_cases s <;> fin_cases m <;>
      simp [rgswEncrypt_maskPart, rgswEncrypt_bodyPart, a₀, a₁, e₀, e₁, castPoly_centerLiftPoly,
        s_in, S]

/-- Format an LWE key-switching key in flat `encKskResidues` order for any residue-list secret
`sInRes`. -/
@[expose] def formatLWEKskRes (d n q b_ks ℓ_ks : ℕ) (sInRes sRes rawA eList : List ℕ) : List ℕ :=
  let sP := padResidues d q sRes
  ((List.range d).map fun j =>
    let sj := sP.getD j 0
    ((List.range ℓ_ks).map fun r =>
      let a := (List.range n).map fun k => rawA.getD ((j * ℓ_ks + r) * n + k) 0 % q
      let dot := ((List.range n).map fun k => sInRes.getD k 0 * a.getD k 0 % q).sum % q
      let body := (dot + powMod q 2 (r * b_ks) * sj + eList.getD (j * ℓ_ks + r) 0) % q
      a ++ [body]).flatten).flatten

/-- `formatLWEKskRes` emits the canonical `encKskResidues` of the LWE key-switching key under the
decoded residue-list secret `fun i => (sInRes.getD i.val 0 : ZMod q)`. -/
theorem formatLWEKskRes_eq {d n q : ℕ} [NeZero q] (b_ks ℓ_ks : ℕ)
    (sInRes sRes rawA eList : List ℕ) :
    let S := decodePolyResidues d q sRes
    let s : Fin n → ZMod q := fun i => (sInRes.getD i.val 0 : ZMod q)
    let a : Fin d → Fin ℓ_ks → Fin n → ZMod q := fun j r k =>
      ((rawA.getD ((j.val * ℓ_ks + r.val) * n + k.val) 0 : ℕ) : ZMod q)
    let e : Fin d → Fin ℓ_ks → ℤ := fun j r =>
      valMinAbsResidue q (eList.getD (j.val * ℓ_ks + r.val) 0)
    formatLWEKskRes d n q b_ks ℓ_ks sInRes sRes rawA eList =
      encKskResidues (LWEKeySwitchKey.mk fun j r =>
        lweEncrypt s (a j r) (2 ^ (r.val * b_ks) * S.coeffs j + (e j r : ZMod q))) := by
  intro S s a e
  have hcell (j : Fin d) (r : Fin ℓ_ks) :
      let ar := List.ofFn fun k : Fin n => rawA.getD ((j.val * ℓ_ks + r.val) * n + k.val) 0 % q
      ar ++ [((List.ofFn fun k : Fin n => sInRes.getD k.val 0 * ar.getD k.val 0 % q).sum % q +
          powMod q 2 (r.val * b_ks) * (padResidues d q sRes).getD j.val 0 +
          eList.getD (j.val * ℓ_ks + r.val) 0) % q] =
        List.ofFn fun k : Fin (n + 1) =>
          (Fin.lastCases (motive := fun _ => ZMod q)
            (lweEncrypt s (a j r) (2 ^ (r.val * b_ks) * S.coeffs j + (e j r : ZMod q))).body
            (lweEncrypt s (a j r) (2 ^ (r.val * b_ks) * S.coeffs j + (e j r : ZMod q))).mask
            k).val := by
    intro ar
    rw [List.ofFn_succ', List.concat_eq_append]
    refine congrArg₂ (· ++ ·) (by simp [ar, lweEncrypt_mask, a]) (congrArg (· :: [])
      (nat_eq_zmod_val (Nat.mod_lt _ (NeZero.pos q)) ?_))
    have hdot : (((List.ofFn fun k : Fin n =>
        sInRes.getD k.val 0 * ar.getD k.val 0 % q).sum : ℕ) : ZMod q) = a j r ⬝ᵥ s := by
      rw [List.sum_ofFn, Nat.cast_sum, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ar, s, a, List.getD_eq_getElem?_getD, i.isLt, mul_comm]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul,
      powMod_of_ne_zero (NeZero.ne q), ZMod.natCast_mod, Fin.lastCases_last, lweEncrypt_body, hdot,
      show (((padResidues d q sRes).getD j.val 0 : ℕ) : ZMod q) = S.coeffs j by
        simp [padResidues_eq_polyResidues, polyResidues, List.getD_eq_getElem?_getD, j.isLt, S],
      show ((eList.getD (j.val * ℓ_ks + r.val) 0 : ℕ) : ZMod q) = (e j r : ZMod q) by
        simp [e, valMinAbsResidue_eq]]
    push_cast
    ring
  dsimp only [formatLWEKskRes]
  simp only [List.map_range_eq_ofFn, hcell, Cslib.ForMathlib.List.flatten_ofFn_ofFn]
  exact List.ext_getElem (by simp [encKskResidues, kskResidueCount]) fun _ _ _ => by
    simp only [encKskResidues, List.getElem_ofFn, kskVectorEquiv, Equiv.coe_fn_mk, kskIdxEquiv]
    rfl

/-- Binary LWE secret law decoded from a `List Bool` sampler via `List.getD`. -/
@[expose] noncomputable def sInLawOfSample (n : ℕ → ℕ)
    (sampleSIn : ℕ → ProbComp (List Bool)) (κ : ℕ) : PMF (Fin (n κ) → Bool) :=
  (ProbComp.eval (sampleSIn κ)).map fun l i => l.getD i.val false

/-- Joint RGSW bootstrapping-key error law decoded from a `(List (List ℕ) × List (List ℕ))`
sampler in row-major `(i * ℓ + j)` order via `centerLiftPoly ∘ decodePolyResidues`. -/
@[expose] noncomputable def bkErrLawOfSample (d q n ℓ : ℕ → ℕ)
    (sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ))) (κ : ℕ) :
    PMF ((Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ)) ×
      (Fin (n κ) → Fin (ℓ κ) → Negacyclic ℤ (d κ))) :=
  (ProbComp.eval (sampleBkErr κ)).map fun p =>
    (fun i j => centerLiftPoly (decodePolyResidues (d κ) (q κ)
        (p.1.getD (i.val * ℓ κ + j.val) [])),
      fun i j => centerLiftPoly (decodePolyResidues (d κ) (q κ)
        (p.2.getD (i.val * ℓ κ + j.val) [])))

/-- LWE key-switching error law decoded from a flat `List ℕ` sampler in row-major
`(j * ℓ_ks + r)` order via `valMinAbsResidue`. -/
@[expose] noncomputable def kskErrLawOfSample (d q ℓ_ks : ℕ → ℕ)
    (sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ) : PMF (Fin (d κ) → Fin (ℓ_ks κ) → ℤ) :=
  (ProbComp.eval (sampleKskErr κ)).map fun l j r =>
    valMinAbsResidue (q κ) (l.getD (j.val * ℓ_ks κ + r.val) 0)

/-- Word-level TFHE public-key generation with evaluation keys: samples `(s_in, s)`, draws
`bk` and `ksk` with `κ + |masks| + q.size`-bit `ProbComp.sampleModNat` masks, draws an `η = 1`
public key via `Family.samplePKWord`, and returns `(encProd encBits encBits (evk, pk), sk)` where
`evk = encodeTFHEEvalKey ek` and
`sk = encProd encBits encBits (encList encBool sIn, encList encNat s)`. -/
noncomputable def tfhePKKeyGenWithEvalKeys (F : Family) (n ℓ ℓ_ks b_g b_ks : ℕ → ℕ)
    (sampleSIn : ℕ → ProbComp (List Bool))
    (sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ)))
    (sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ) : ProbComp (List Bool × List Bool) := do
  let sIn ← sampleSIn κ
  let s ← F.sampleS κ
  let rawA0 ← OracleComp.replicate (n κ * ℓ κ * F.d κ)
    (ProbComp.sampleModNat (κ + n κ * ℓ κ * F.d κ + (F.q κ).size) (F.q κ))
  let rawA1 ← OracleComp.replicate (n κ * ℓ κ * F.d κ)
    (ProbComp.sampleModNat (κ + n κ * ℓ κ * F.d κ + (F.q κ).size) (F.q κ))
  let bkErr ← sampleBkErr κ
  let rawAKsk ← OracleComp.replicate (F.d κ * ℓ_ks κ * n κ)
    (ProbComp.sampleModNat (κ + F.d κ * ℓ_ks κ * n κ + (F.q κ).size) (F.q κ))
  let kskErr ← sampleKskErr κ
  let bkRes := formatBkRes (F.d κ) (n κ) (F.q κ) (b_g κ) (ℓ κ) sIn s rawA0 rawA1 bkErr.1 bkErr.2
  let kskRes := formatLWEKskRes (F.d κ) (n κ) (F.q κ) (b_ks κ) (ℓ_ks κ) (sIn.map Bool.toNat) s
    rawAKsk kskErr
  let evk := encProd (encList encNat) (encList encNat) (bkRes, kskRes)
  let pk ← Family.samplePKWord { F with η := fun _ => 1 } κ s
  return (encProd encBits encBits (evk, pk),
    encProd encBits encBits (encList encBool sIn, encList encNat s))

/-- Joint `(epk, sk)` semantics of `tfhePKKeyGenWithEvalKeys`: expresses the output directly in
terms of `TFHE.encodeEvalAndWord`, `rgswEncrypt`, `lweEncrypt`, and `keyGenDet 1`. -/
theorem eval_tfhePKKeyGenWithEvalKeys (F : Family) (n ℓ ℓ_ks b_g b_ks : ℕ → ℕ)
    (sampleSIn : ℕ → ProbComp (List Bool))
    (sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ)))
    (sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ) :
    let d := F.d κ
    let q := F.q κ
    ProbComp.eval (tfhePKKeyGenWithEvalKeys F n ℓ ℓ_ks b_g b_ks sampleSIn sampleBkErr
        sampleKskErr κ) = do
      let sIn ← ProbComp.eval (sampleSIn κ)
      let s_in : Fin (n κ) → Bool := fun i => sIn.getD i.val false
      let s ← ProbComp.eval (F.sampleS κ)
      let S := decodePolyResidues d q s
      let rawA0 ← ProbComp.eval (OracleComp.replicate (n κ * ℓ κ * d)
        (ProbComp.sampleModNat (κ + n κ * ℓ κ * d + q.size) q))
      let rawA1 ← ProbComp.eval (OracleComp.replicate (n κ * ℓ κ * d)
        (ProbComp.sampleModNat (κ + n κ * ℓ κ * d + q.size) q))
      let bkErr ← ProbComp.eval (sampleBkErr κ)
      let rawAKsk ← ProbComp.eval (OracleComp.replicate (d * ℓ_ks κ * n κ)
        (ProbComp.sampleModNat (κ + d * ℓ_ks κ * n κ + q.size) q))
      let kskErr ← ProbComp.eval (sampleKskErr κ)
      let bk : Fin (n κ) → RGSWCiphertext d q (ℓ κ) := fun i =>
        rgswEncrypt (b_g κ) S (if s_in i then 1 else 0)
          (fun j => decodePolyResidues d q ((rawA0.drop ((i.val * ℓ κ + j.val) * d)).take d))
          (fun j => decodePolyResidues d q ((rawA1.drop ((i.val * ℓ κ + j.val) * d)).take d))
          (fun j => centerLiftPoly (decodePolyResidues d q (bkErr.1.getD (i.val * ℓ κ + j.val) [])))
          (fun j => centerLiftPoly (decodePolyResidues d q (bkErr.2.getD (i.val * ℓ κ + j.val) [])))
      let ksk : LWEKeySwitchKey d (n κ) q (ℓ_ks κ) :=
        { entries := fun j r =>
            lweEncrypt (binarySecret q s_in)
              (fun k => ((rawAKsk.getD ((j.val * ℓ_ks κ + r.val) * n κ + k.val) 0 : ℕ) : ZMod q))
              (2 ^ (r.val * b_ks κ) * S.coeffs j +
                (valMinAbsResidue q (kskErr.getD (j.val * ℓ_ks κ + r.val) 0) : ZMod q)) }
      let aL ← ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (κ + d + q.size) q))
      let e ← ProbComp.eval (F.sampleEPk κ)
      let pk := encodeCiphertext (keyGenDet 1 S (decodePolyResidues d q aL)
        (decodePolyResidues d q e))
      return (encodeEvalAndWord ⟨bk, ksk⟩ pk,
        encProd encBits encBits (encList encBool sIn, encList encNat s)) := by
  unfold tfhePKKeyGenWithEvalKeys
  simp only [pmf_norm, Family.eval_samplePKWord, formatBkRes_eq, formatLWEKskRes_eq,
    encodeEvalAndWord, encodeTFHEEvalKey]
  refine congrArg _ (funext fun sIn => ?_)
  have hs : (fun i : Fin (n κ) => (((sIn.map Bool.toNat).getD i.val 0 : ℕ) : ZMod (F.q κ))) =
      binarySecret (F.q κ) (fun i => sIn.getD i.val false) :=
    funext fun i => by cases h : sIn[i.val]? <;> simp [binarySecret, List.getD_eq_getElem?_getD, h]
  simp only [hs]

/-- Extracting `(pk, s)` from `tfhePKKeyGenWithEvalKeys` yields the exact joint law of
`F.keyGen κ` whenever `F.d κ ≠ 0 → (F.η κ : ZMod (F.q κ)) = 1`. -/
theorem tfhePKKeyGenWithEvalKeys_map_pk_sk (F : Family) (n ℓ ℓ_ks b_g b_ks : ℕ → ℕ)
    (sampleSIn : ℕ → ProbComp (List Bool))
    (sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ)))
    (sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ)
    (hη : F.d κ ≠ 0 → (F.η κ : ZMod (F.q κ)) = 1) :
    (ProbComp.eval (tfhePKKeyGenWithEvalKeys F n ℓ ℓ_ks b_g b_ks sampleSIn sampleBkErr
        sampleKskErr κ)).map
      (fun p => (((Decoder.pair Decoder.bits Decoder.bits).decode p.1).2,
        ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).2)) =
      ProbComp.eval (F.keyGen κ) := by
  unfold tfhePKKeyGenWithEvalKeys
  rw [F.eval_keyGen κ]
  simp only [pmf_norm, Decoder.decode_enc, PMF.bind_const, Family.eval_samplePKWord]
  by_cases hd0 : F.d κ = 0
  · simp only [show ∀ (S a e : Negacyclic (ZMod (F.q κ)) (F.d κ)),
      keyGenDet 1 S a e = keyGenDet (F.η κ) S a e from fun _ _ _ =>
        Ciphertext.ext rfl (Negacyclic.ext (funext fun i => (hd0 ▸ i).elim0))]
    pmf_swap
  · simp only [keyGenDet, Nat.cast_one, hη hd0]
    pmf_swap

/-- Uniform polynomial-time modular exponentiation with base `2`. -/
private theorem computableInPolyTime_powMod_two {β : Type} {eβ : β ↪ List Bool} {M e : β → ℕ}
    (hM : ComputableInPolyTime M eβ encNat) (he : ComputableInPolyTime e eβ encNat) :
    ComputableInPolyTime (fun x => powMod (M x) 2 (e x)) eβ encNat :=
  computableInPolyTime_powMod hM (ComputableInPolyTime.const 2) he

/-- Binary encoding of paired RGSW bootstrapping-key error residue lists. -/
abbrev encBkErrResidues : (List (List ℕ) × List (List ℕ)) ↪ List Bool :=
  encProd (encList (encList encNat)) (encList (encList encNat))

/-- `formatRGSWRowRes` is computable in uniform polynomial time with unary `d, ℓ, off` and binary
`q, b_g`. -/
private theorem computableInPolyTime_formatRGSWRowRes {α : Type} {enc : α ↪ List Bool}
    {d q b_g ℓ off : α → ℕ} {sRes payloadRes rawA : α → List ℕ} {eList : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b_g enc encNat) (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hoff : ComputableInPolyTime off enc encUnary)
    (hs : ComputableInPolyTime sRes enc (encList encNat))
    (hp : ComputableInPolyTime payloadRes enc (encList encNat))
    (hr : ComputableInPolyTime rawA enc (encList encNat))
    (he : ComputableInPolyTime eList enc (encList (encList encNat))) :
    ComputableInPolyTime
      (fun x => formatRGSWRowRes (d x) (q x) (b_g x) (ℓ x) (sRes x) (payloadRes x) (rawA x)
        (eList x) (off x)) enc (encList encNat) := by
  have _ := @computableInPolyTime_powMod_two
  realize_ppt [formatRGSWRowRes, mulAddRes]

/-- Polynomial-time tabulation of `n` paired RGSW residue rows. -/
theorem computableInPolyTime_formatBkLoop {α : Type} {enc : α ↪ List Bool}
    {d n q b_g ℓ : α → ℕ} {sRes rawA0 rawA1 : α → List ℕ} {e0List e1List : α → List (List ℕ)}
    {m0 m1 : α × ℕ → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b_g enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hs : ComputableInPolyTime sRes enc (encList encNat))
    (hr0 : ComputableInPolyTime rawA0 enc (encList encNat))
    (hr1 : ComputableInPolyTime rawA1 enc (encList encNat))
    (he0 : ComputableInPolyTime e0List enc (encList (encList encNat)))
    (he1 : ComputableInPolyTime e1List enc (encList (encList encNat)))
    (hm0 : ComputableInPolyTime m0 (encProd enc encUnary) (encList encNat))
    (hm1 : ComputableInPolyTime m1 (encProd enc encUnary) (encList encNat)) :
    ComputableInPolyTime (fun x => ((List.range (n x)).map fun i =>
      formatRGSWRowRes (d x) (q x) (b_g x) (ℓ x) (sRes x) (m0 (x, i)) (rawA0 x) (e0List x)
          (i * ℓ x) ++
        formatRGSWRowRes (d x) (q x) (b_g x) (ℓ x) (sRes x) (m1 (x, i)) (rawA1 x) (e1List x)
          (i * ℓ x)).flatten) enc (encList encNat) := by
  let fst := ComputableInPolyTime.fst enc encUnary
  have hoff : ComputableInPolyTime (fun p : α × ℕ => p.2 * ℓ p.1)
      (encProd enc encUnary) encUnary := by
    have _ := hℓ.comp fst
    have _ := ComputableInPolyTime.snd enc encUnary
    realize_ppt
  have hrow0 := computableInPolyTime_formatRGSWRowRes (hd.comp fst) (hq.comp fst) (hb.comp fst)
    (hℓ.comp fst) hoff (hs.comp fst) hm0 (hr0.comp fst) (he0.comp fst)
  have hrow1 := computableInPolyTime_formatRGSWRowRes (hd.comp fst) (hq.comp fst) (hb.comp fst)
    (hℓ.comp fst) hoff (hs.comp fst) hm1 (hr1.comp fst) (he1.comp fst)
  exact (ComputableInPolyTime.flatten encNat).comp
    (ComputableInPolyTime.listTabulate hn
      ((ComputableInPolyTime.listAppend encNat).comp (hrow0.prod hrow1)))

private theorem computableInPolyTime_formatBkRes {α : Type} {enc : α ↪ List Bool}
    {d n q b_g ℓ : α → ℕ} {sInList : α → List Bool} {sRes rawA0 rawA1 : α → List ℕ}
    {e0List e1List : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b_g enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hsIn : ComputableInPolyTime sInList enc (encList encBool))
    (hs : ComputableInPolyTime sRes enc (encList encNat))
    (hr0 : ComputableInPolyTime rawA0 enc (encList encNat))
    (hr1 : ComputableInPolyTime rawA1 enc (encList encNat))
    (he0 : ComputableInPolyTime e0List enc (encList (encList encNat)))
    (he1 : ComputableInPolyTime e1List enc (encList (encList encNat))) :
    ComputableInPolyTime
      (fun x => formatBkRes (d x) (n x) (q x) (b_g x) (ℓ x) (sInList x) (sRes x) (rawA0 x)
        (rawA1 x) (e0List x) (e1List x)) enc (encList encNat) := by
  let ep := encProd enc encUnary
  let fst := ComputableInPolyTime.fst enc encUnary
  have hf : ComputableInPolyTime (fun p : α × ℕ => (sInList p.1).getD p.2 false) ep encBool :=
    ComputableInPolyTime.listGetDWithInput (hsIn.comp fst)
      (ComputableInPolyTime.snd enc encUnary) false
  have hneg : ComputableInPolyTime
      (fun p : α × ℕ => subResidues (q p.1) (List.replicate (d p.1) 0)
        (padResidues (d p.1) (q p.1) (sRes p.1)))
      ep (encList encNat) := by
    have _ := hd.comp fst
    have _ := hq.comp fst
    have _ := hs.comp fst
    have _ : ComputableInPolyTime (fun p : α × ℕ => List.replicate (d p.1) 0) ep
        (encList encNat) := by realize_ppt
    realize_ppt [subResidues]
  have hm0 : ComputableInPolyTime (fun p : α × ℕ => if (sInList p.1).getD p.2 false then
      subResidues (q p.1) (List.replicate (d p.1) 0) (padResidues (d p.1) (q p.1) (sRes p.1))
      else []) ep (encList encNat) :=
    ComputableInPolyTime.ite_decide hf hneg (ComputableInPolyTime.const [])
  have hm1 : ComputableInPolyTime
      (fun p : α × ℕ => if (sInList p.1).getD p.2 false then [1] else [])
      ep (encList encNat) :=
    ComputableInPolyTime.ite_decide hf (ComputableInPolyTime.const [1])
      (ComputableInPolyTime.const [])
  exact computableInPolyTime_formatBkLoop
    (m0 := fun p => if (sInList p.1).getD p.2 false then
      subResidues (q p.1) (List.replicate (d p.1) 0) (padResidues (d p.1) (q p.1) (sRes p.1))
      else [])
    (m1 := fun p => if (sInList p.1).getD p.2 false then [1] else [])
    hd hn hq hb hℓ hs hr0 hr1 he0 he1 hm0 hm1

/-- `formatLWEKskRes` is computable in uniform polynomial time with unary `d, n, ℓ_ks`, binary
`q, b_ks`, and residue-list secret `sInRes`. -/
theorem computableInPolyTime_formatLWEKskRes {α : Type} {enc : α ↪ List Bool}
    {d n q b_ks ℓ_ks : α → ℕ} {sInRes sRes rawA eList : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ_ks enc encUnary)
    (hsIn : ComputableInPolyTime sInRes enc (encList encNat))
    (hs : ComputableInPolyTime sRes enc (encList encNat))
    (hr : ComputableInPolyTime rawA enc (encList encNat))
    (he : ComputableInPolyTime eList enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => formatLWEKskRes (d x) (n x) (q x) (b_ks x) (ℓ_ks x) (sInRes x) (sRes x) (rawA x)
        (eList x)) enc (encList encNat) := by
  have _ := @computableInPolyTime_powMod_two
  realize_ppt [formatLWEKskRes]

/-- `tfhePKKeyGenWithEvalKeys` is uniform strict PPT for unary `d, n, ℓ, ℓ_ks`, binary
`q, b_g, b_ks`, and uniform strict PPT samplers (`sampleSIn` encoded with `encList encBool`). -/
theorem isPPTOn_tfhePKKeyGenWithEvalKeys {F : Family} {n ℓ ℓ_ks b_g b_ks : ℕ → ℕ}
    {sampleSIn : ℕ → ProbComp (List Bool)}
    {sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ))}
    {sampleKskErr : ℕ → ProbComp (List ℕ)}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hbg : ComputableInPolyTime b_g encUnary encNat)
    (hbks : ComputableInPolyTime b_ks encUnary encNat)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk)
    (hSIn : IsPPTOn encUnary (encList encBool) sampleSIn)
    (hBkErr : IsPPTOn encUnary encBkErrResidues sampleBkErr)
    (hKskErr : IsPPTOn encUnary (encList encNat) sampleKskErr) :
    IsPPTOn encUnary (encProd encBits encBits)
      (tfhePKKeyGenWithEvalKeys F n ℓ ℓ_ks b_g b_ks sampleSIn sampleBkErr sampleKskErr) := by
  have hsBk : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + n κ * ℓ κ * F.d κ + (F.q κ).size) (F.q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  have hsKsk : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + F.d κ * ℓ_ks κ * n κ + (F.q κ).size) (F.q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  have hpk := Family.isPPTOn_samplePKWord (F := { F with η := fun _ => 1 }) hd hq
    (ComputableInPolyTime.const 1) hEPk
  let e8 := encProd (encProd (encProd (encProd (encProd (encProd (encProd
      (encProd encUnary (encList encBool)) (encList encNat)) (encList encNat)) (encList encNat))
      encBkErrResidues) (encList encNat)) (encList encNat)) encBits
  have hκ : ComputableInPolyTime (fun a : ((((((((ℕ × List Bool) × List ℕ) × List ℕ) × List ℕ) ×
      (List (List ℕ) × List (List ℕ))) × List ℕ) × List ℕ) × List Bool) =>
      a.1.1.1.1.1.1.1.1) e8 encUnary := by fun_prop
  have hsIn8 : ComputableInPolyTime (fun a => a.1.1.1.1.1.1.1.2) e8 (encList encBool) := by
    fun_prop
  have hs8 : ComputableInPolyTime (fun a => a.1.1.1.1.1.1.2) e8 (encList encNat) := by fun_prop
  have hr08 : ComputableInPolyTime (fun a => a.1.1.1.1.1.2) e8 (encList encNat) := by fun_prop
  have hr18 : ComputableInPolyTime (fun a => a.1.1.1.1.2) e8 (encList encNat) := by fun_prop
  have hbk8 : ComputableInPolyTime (fun a => a.1.1.1.2) e8 encBkErrResidues := by fun_prop
  have hsIn8Nat : ComputableInPolyTime (fun a => a.1.1.1.1.1.1.1.2.map Bool.toNat)
      e8 (encList encNat) := by realize_ppt
  have hrk8 : ComputableInPolyTime (fun a => a.1.1.2) e8 (encList encNat) := by fun_prop
  have hke8 : ComputableInPolyTime (fun a => a.1.2) e8 (encList encNat) := by fun_prop
  have _ := computableInPolyTime_formatBkRes (hd.comp hκ) (hn.comp hκ) (hq.comp hκ) (hbg.comp hκ)
    (hℓ.comp hκ) hsIn8 hs8 hr08 hr18 hbk8.fst' hbk8.snd'
  have _ := computableInPolyTime_formatLWEKskRes (hd.comp hκ) (hn.comp hκ) (hq.comp hκ)
    (hbks.comp hκ)
    (hℓks.comp hκ) hsIn8Nat hs8 hrk8 hke8
  realize_ppt [tfhePKKeyGenWithEvalKeys]

/-- Reshape a flat `d * ℓ_ks * n` vector of `ZMod q` entries into row-major LWE KSK masks. -/
def flatToKskMasksEquiv (d ℓ_ks n q : ℕ) :
    (Fin (d * ℓ_ks * n) → ZMod q) ≃ (Fin d → Fin ℓ_ks → Fin n → ZMod q) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.arrowCongr (finProdFinEquiv.symm.prodCongr (Equiv.refl _)) (Equiv.refl _)).trans
      ((Equiv.curry (Fin d × Fin ℓ_ks) (Fin n) (ZMod q)).trans
        (Equiv.curry (Fin d) (Fin ℓ_ks) (Fin n → ZMod q))))

private theorem flatToKskMasksEquiv_apply {d ℓ_ks n q : ℕ} (v : Fin (d * ℓ_ks * n) → ZMod q)
    (j : Fin d) (r : Fin ℓ_ks) (k : Fin n) :
    flatToKskMasksEquiv d ℓ_ks n q v j r k =
      v ⟨(j.val * ℓ_ks + r.val) * n + k.val, by
        have : j.val * ℓ_ks + r.val < d * ℓ_ks := by nlinarith [j.isLt, r.isLt]
        nlinarith [k.isLt]⟩ := by
  simp only [flatToKskMasksEquiv, Equiv.trans_apply, Equiv.curry_apply]
  exact congrArg v (Fin.ext (by
    change (finProdFinEquiv (m := d * ℓ_ks) (n := n)
      (finProdFinEquiv (m := d) (n := ℓ_ks) (j, r), k)).val = _
    simp only [finProdFinEquiv_apply_val]
    ring))

/-- Reshape a flat `n * ℓ * d` vector of `ZMod q` entries into row-major RGSW mask polynomials. -/
def flatToBkMasksEquiv (n ℓ d q : ℕ) :
    (Fin (n * ℓ * d) → ZMod q) ≃ (Fin n → Fin ℓ → Negacyclic (ZMod q) d) :=
  (flatToKskMasksEquiv n ℓ d q).trans
    (Equiv.arrowCongr (Equiv.refl _)
      (Equiv.arrowCongr (Equiv.refl _) Negacyclic.coeffsEquiv.symm))

/-- Decoding a `(i * ℓ + j)`-indexed slice of a flattened `ZMod q` vector matches
`flatToBkMasksEquiv`. -/
theorem decode_bkMask_eq {n ℓ d q : ℕ} [NeZero q] (v : Fin (n * ℓ * d) → ZMod q)
    (i : Fin n) (j : Fin ℓ) :
    decodePolyResidues d q (((List.ofFn fun idx => (v idx).val).drop
      ((i.val * ℓ + j.val) * d)).take d) = flatToBkMasksEquiv n ℓ d q v i j := by
  have hb : (i.val * ℓ + j.val) * d + d ≤ n * ℓ * d := by
    nlinarith [show i.val * ℓ + j.val < n * ℓ by nlinarith [i.isLt, j.isLt]]
  rw [Cslib.ForMathlib.List.drop_take_ofFn _ hb]
  ext c
  simp only [decodePolyResidues, Negacyclic.coeffs_ofCoeffs, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, c.isLt, dite_true, Option.getD_some, ZMod.natCast_zmod_val]
  exact (flatToKskMasksEquiv_apply v i j c).symm

/-- Decoding a `((j * ℓ_ks + r) * n + k)`-indexed entry of a flattened `ZMod q` vector matches
`flatToKskMasksEquiv`. -/
theorem decode_kskMask_eq {d ℓ_ks n q : ℕ} [NeZero q] (v : Fin (d * ℓ_ks * n) → ZMod q)
    (j : Fin d) (r : Fin ℓ_ks) (k : Fin n) :
    (((List.ofFn fun idx => (v idx).val).getD ((j.val * ℓ_ks + r.val) * n + k.val) 0 : ℕ) :
      ZMod q) = flatToKskMasksEquiv d ℓ_ks n q v j r k := by
  have hlt : (j.val * ℓ_ks + r.val) * n + k.val < d * ℓ_ks * n := by
    nlinarith [k.isLt, show j.val * ℓ_ks + r.val < d * ℓ_ks by nlinarith [j.isLt, r.isLt]]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, dite_true, Option.getD_some,
    ZMod.natCast_zmod_val, flatToKskMasksEquiv_apply]

/-- `Family.idealPKWord` at `η = 1` expressed as a rank-`1` `ModuleLWE` sample. -/
theorem idealPKWord_eq_moduleLWE (F : Family) (κ : ℕ) (s : List ℕ) :
    Family.idealPKWord { F with η := fun _ => 1 } κ s =
      (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (F.d κ) → ZMod (F.q κ)))).bind fun A =>
        (ProbComp.eval (F.sampleEPk κ)).bind fun e => PMF.pure (ModuleLWE.encodeSample (A,
          ModuleLWE.sample A (fun _ => (decodePolyResidues (F.d κ) (F.q κ) s).coeffs)
            (fun _ => (decodePolyResidues (F.d κ) (F.q κ) e).coeffs))) := by
  unfold Family.idealPKWord
  relabel_uniform (matPolyEquiv (F.d κ) (F.q κ)).symm
  refine congrArg _ (funext fun e => congrArg PMF.pure ?_)
  rw [encodeCiphertext]
  exact congrArg ModuleLWE.encodeSample ((pairToCtEquiv (F.d κ) (F.q κ)).symm_apply_eq.mpr
    (Ciphertext.ext rfl (by simp [pairToCtEquiv_apply, matPolyEquiv, Negacyclic.coeffsEquiv,
      keyGenDet, ofCoeffs_sample_one])))

/-- Relabel a uniform draw along an equivalence decoded from flat `ZMod q` residue lists. -/
theorem bind_uniformOfFintype_decode_eq {k q : ℕ} {β : Type} [Fintype β] [Nonempty β] [NeZero q]
    (e : (Fin k → ZMod q) ≃ β) (dec : List ℕ → β)
    (hd : ∀ v, dec (List.ofFn fun j => (v j).val) = e v) (g : β → PMF (List Bool)) :
    (PMF.uniformOfFintype β).bind g =
      ((PMF.uniformOfFintype (Fin k → ZMod q)).map fun v => List.ofFn fun j => (v j).val).bind
        fun r => g (dec r) := by
  relabel_uniform e.symm
  simp only [hd, Equiv.apply_symm_apply]

private theorem closeTo_tfhePKReal_step (F : Family) (n ℓ ℓ_ks b_g b_ks : ℕ → ℕ)
    (sampleSIn : ℕ → ProbComp (List Bool))
    (sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ)))
    (sampleKskErr : ℕ → ProbComp (List ℕ)) (κ : ℕ) :
    CloseTo
      ((ProbComp.eval (tfhePKKeyGenWithEvalKeys F n ℓ ℓ_ks b_g b_ks sampleSIn sampleBkErr
        sampleKskErr κ)).map Prod.fst)
      (tfheRlweKeyRealBaseEnsemble F.d F.q ℓ ℓ_ks n b_g b_ks
        (sInLawOfSample n sampleSIn) F.secretLaw
        (bkErrLawOfSample F.d F.q n ℓ sampleBkErr)
        (kskErrLawOfSample F.d F.q ℓ_ks sampleKskErr) F.pkErrorLaw κ)
      ((1 / 2 ^ κ : ℝ≥0∞) + (1 / 2 ^ κ + (1 / 2 ^ κ + 1 / 2 ^ κ))) := by
  have h1 :=
    (ProbComp.closeTo_replicate_sampleModNat_add_size (n κ * ℓ κ * F.d κ) κ (F.q κ)).symm
  have h2 :=
    (ProbComp.closeTo_replicate_sampleModNat_add_size (F.d κ * ℓ_ks κ * n κ) κ (F.q κ)).symm
  rw [eval_tfhePKKeyGenWithEvalKeys]
  unfold tfheRlweKeyRealBaseEnsemble tfheEvalKeyLaw bkLaw rgswVecLaw lweKskLaw sInLawOfSample
    Family.secretLaw bkErrLawOfSample kskErrLawOfSample Family.pkErrorLaw Family.rankOneLaw
  simp only [pmf_norm, Function.comp_def]
  refine CloseTo.bind_right _ fun sIn _ => CloseTo.bind_right _ fun s _ => ?_
  have hbk := bind_uniformOfFintype_decode_eq (flatToBkMasksEquiv (n κ) (ℓ κ) (F.d κ) (F.q κ))
    (fun r i j => decodePolyResidues (F.d κ) (F.q κ) ((r.drop ((i.val * ℓ κ + j.val) * F.d κ)).take
      (F.d κ))) (fun v => funext fun i => funext fun j => decode_bkMask_eq v i j)
  rw [hbk]
  refine h1.bind fun r0 _ => ?_
  rw [hbk]
  refine h1.bind fun r1 _ => CloseTo.bind_right _ fun be _ => ?_
  rw [bind_uniformOfFintype_decode_eq (flatToKskMasksEquiv (F.d κ) (ℓ_ks κ) (n κ) (F.q κ))
    (fun r j r' k => ((r.getD ((j.val * ℓ_ks κ + r'.val) * n κ + k.val) 0 : ℕ) : ZMod (F.q κ)))
    (fun v => funext fun j => funext fun r' => funext fun k => decode_kskMask_eq v j r' k)]
  refine h2.bind fun rk _ => CloseTo.bind_right _ fun ke _ => ?_
  simpa only [Family.eval_samplePKWord, idealPKWord_eq_moduleLWE F κ s, pmf_norm] using
    (Family.closeTo_samplePKWord { F with η := fun _ => 1 } κ s).map (encodeEvalAndWord _)

private theorem statInd_sampleApproxEvalKeyWord (d n q ℓ ℓ_ks : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary) :
    StatisticallyIndistinguishable
      (fun κ => (uniformTFHEEvalKeyLaw (d κ) (n κ) (q κ) (ℓ κ) (ℓ_ks κ)).map encodeTFHEEvalKey)
      (fun κ => ProbComp.eval (sampleApproxEvalKeyWord (q κ) κ (d κ) (n κ) (ℓ κ) (ℓ_ks κ))) := by
  refine ⟨fun κ => (evalKeyResidueCount (d κ) (n κ) (ℓ κ) (ℓ_ks κ) : ℝ≥0) * (2 ^ κ : ℝ≥0)⁻¹,
    PolynomiallyBounded.negligible_mul_inv_two_pow ((by
      unfold evalKeyResidueCount bkResidueCount kskResidueCount
      fun_prop : ComputableInPolyTime _ encUnary encUnary).polynomiallyBounded),
    fun κ => (closeTo_uniformTFHEEvalKey_sampleApproxEvalKeyWord (d κ) (n κ) (q κ) (ℓ κ) (ℓ_ks κ)
      κ).mono (le_of_eq (by simp [ENNReal.coe_inv (pow_ne_zero κ two_ne_zero), one_div]))⟩

/-- Conditional `Encryption.INDCPAOn` bridge for any public-key TFHE key generator whose real
`(evk, pk)` word is computationally indistinguishable from an ideal `evk` paired with a real
rank-`1` RLWE sample, keeping `hcirc` strictly separate from `hpkLWE` and `henc`. -/
theorem indCPAOn_of_evkKeyInd {F : Family}
    (extKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (idealEvk : ℕ → PMF (List Bool)) (sampleIdealEvk : ℕ → ProbComp (List Bool))
    (hsample_ppt : IsPPTOn encUnary encBits sampleIdealEvk)
    (hsample_stat : StatisticallyIndistinguishable (fun κ => ProbComp.eval (sampleIdealEvk κ))
      idealEvk)
    (hcirc : ComputationallyIndistinguishable
      (fun κ => (ProbComp.eval (extKeyGen κ)).map Prod.fst)
      (fun κ => (idealEvk κ).bind fun evk =>
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw κ).map
          fun pk => encProd encBits encBits (evk, pk)))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη1 : ∀ κ, F.η κ = 1)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hpkLWE : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn F.validMessages encBits extKeyGen (encryptWithAuxKey F) := by
  have hstat_real : StatisticallyIndistinguishable
      (fun κ => (idealEvk κ).bind fun evk =>
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw κ).map
          fun pk => encProd encBits encBits (evk, pk))
      (fun κ => (ProbComp.eval (sampleIdealEvk κ)).bind fun evk =>
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw κ).map
          fun pk => encProd encBits encBits (evk, pk)) := by
    obtain ⟨ε, hε, hclose⟩ := hsample_stat.symm
    exact ⟨ε, hε, fun κ => (hclose κ).bind_left _⟩
  have hstep_pk : ComputationallyIndistinguishable
      (fun κ => (ProbComp.eval (sampleIdealEvk κ)).bind fun evk =>
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw κ).map
          fun pk => encProd encBits encBits (evk, pk))
      (fun κ => (ProbComp.eval (sampleIdealEvk κ)).bind fun evk =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map
          fun pk => encProd encBits encBits (evk, pk)) := by
    intro W hW
    rw [decisionModuleLWEWith_iff_encoded] at hpkLWE
    let W' : Distinguisher := fun κ pk => do
      let evk ← sampleIdealEvk κ
      W κ (encProd encBits encBits (evk, pk))
    refine negligible_of_le (hpkLWE W' (by
      have _ := hW.on
      realize_ppt [W'])) fun κ => le_of_eq ?_
    have heq (μ : PMF (List Bool)) : Game.withSetup ((ProbComp.eval (sampleIdealEvk κ)).bind
        fun evk => μ.map fun pk => encProd encBits encBits (evk, pk)) (W κ) =
        Game.withSetup μ (W' κ) := by
      simp only [Game.withSetup, W', ProbComp.eval_bind, pmf_norm, Function.comp_def]
      pmf_swap
    simp only [distinguishingGame, heq]
  exact indCPAOn_withAuxKey_of_keyIndistinguishable extKeyGen sampleIdealEvk hsample_ppt
    (hcirc.trans (hstat_real.computationallyIndistinguishable.trans hstep_pk))
    hd hq ((ComputableInPolyTime.const 1).of_enc_eq fun κ => congrArg encNat (hη1 κ))
    hU hE0 hE1 (fun κ => (hη1 κ).symm ▸ Nat.coprime_one_left _) henc

/-- Conditional step deriving public-key TFHE `IND-CPA` security with public evaluation keys
`(bk, ksk)` (where encryption is the pre-extraction RLWE ciphertext `encryptWithAuxKey F` paired
with public `(bk, ksk)`): follows from `TFHE.RlweCircularSecure`, `F.η κ = 1`, rank-`1` one-sample
`DecisionModuleLWEWith` on the public key, and rank-`1` two-sample `DecisionModuleLWEWith` on
encryption. -/
theorem tfhePK_indCPAOn_withEvalKeys_of_rlweCircularSecure
    {F : Family} {n ℓ ℓ_ks b_g b_ks : ℕ → ℕ}
    {sampleSIn : ℕ → ProbComp (List Bool)}
    {sampleBkErr : ℕ → ProbComp (List (List ℕ) × List (List ℕ))}
    {sampleKskErr : ℕ → ProbComp (List ℕ)}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hη1 : ∀ κ, F.η κ = 1)
    (hcirc : RlweCircularSecure F.d F.q ℓ ℓ_ks n b_g b_ks
      (sInLawOfSample n sampleSIn) F.secretLaw
      (bkErrLawOfSample F.d F.q n ℓ sampleBkErr)
      (kskErrLawOfSample F.d F.q ℓ_ks sampleKskErr) F.pkErrorLaw)
    (hpkLWE : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn F.validMessages encBits
      (tfhePKKeyGenWithEvalKeys F n ℓ ℓ_ks b_g b_ks sampleSIn sampleBkErr sampleKskErr)
      (encryptWithAuxKey F) := by
  have hstat_real : StatisticallyIndistinguishable
      (fun κ => (ProbComp.eval (tfhePKKeyGenWithEvalKeys F n ℓ ℓ_ks b_g b_ks sampleSIn sampleBkErr
        sampleKskErr κ)).map Prod.fst)
      (tfheRlweKeyRealBaseEnsemble F.d F.q ℓ ℓ_ks n b_g b_ks
        (sInLawOfSample n sampleSIn) F.secretLaw
        (bkErrLawOfSample F.d F.q n ℓ sampleBkErr)
        (kskErrLawOfSample F.d F.q ℓ_ks sampleKskErr) F.pkErrorLaw) :=
    ⟨fun κ => 1 / 2 ^ κ + (1 / 2 ^ κ + (1 / 2 ^ κ + 1 / 2 ^ κ)), by negligible,
      fun κ => (closeTo_tfhePKReal_step F n ℓ ℓ_ks b_g b_ks sampleSIn sampleBkErr
        sampleKskErr κ).mono (by simp [ENNReal.coe_add, ENNReal.coe_pow])⟩
  refine indCPAOn_of_evkKeyInd _ _ _
    (isPPTOn_sampleApproxEvalKeyWord hq
      (ComputableInPolyTime.id' (encIn := encUnary)) hd hn hℓ hℓks)
    (statInd_sampleApproxEvalKeyWord F.d n F.q ℓ ℓ_ks hd hn hℓ hℓks).symm
    (hstat_real.computationallyIndistinguishable.trans (by
      have hhyb : tfheRlweKeyHybridBaseEnsemble F.d F.q ℓ ℓ_ks n F.secretLaw F.pkErrorLaw =
          fun κ => ((uniformTFHEEvalKeyLaw (F.d κ) (n κ) (F.q κ) (ℓ κ) (ℓ_ks κ)).map
            encodeTFHEEvalKey).bind fun evk =>
            (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw
              κ).map fun pk => encProd encBits encBits (evk, pk) :=
        funext fun κ => by
          simp only [tfheRlweKeyHybridBaseEnsemble, PMF.bind_map, Function.comp_def,
            encodeEvalAndWord]
      exact hhyb ▸ hcirc))
    hd hq hη1 hU hE0 hE1 hpkLWE henc

/-! ### 3. Probabilistic Public-Key TFHE Decoding-Failure Game -/

/-- Fresh public-key TFHE decoding-failure game: samples `(s_in, S, e_pk, u, e₀, e₁)`, a uniform
public-key mask `a`, and an LWE key-switching key `ksk ← TFHE.lweKskLaw`, encrypts `m : ZMod p`
with `tfhePKEncrypt`, and returns `true` when `ZMod.modulusSwitch p` fails to recover `m`. -/
@[expose] noncomputable def tfhePKDecryptErrorGame {d n ℓ_ks p : ℕ} [NeZero d] (q : ℕ) [NeZero q]
    (b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool))
    (sLaw ePkLaw uLaw e0Law e1Law : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (m : ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sLaw
  let e_pk ← ePkLaw
  let u ← uLaw
  let e₀ ← e0Law
  let e₁ ← e1Law
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly S).coeffs kskErrLaw
  let pk := keyGenDet 1 (castPoly S) a (castPoly e_pk)
  let ct := tfhePKEncrypt b_ks p pk ksk (castPoly u) (castPoly e₀) (castPoly e₁) m
  pure (decide (ZMod.modulusSwitch p (ct.phase (binarySecret q s_in)) ≠ m))

/-- Six-tail union bound on `tfhePKDecryptErrorGame`: under the decoding margin
`2 * p * tfhePKNoiseBound ... + 2 * (p - 1) * (q % p) < q`, failure probability is at most
`δ_s + δ_pk + δ_u + δ_e0 + δ_e1 + δ_ks`. -/
theorem succProbability_tfhePKDecryptErrorGame_le {d n q ℓ_ks p : ℕ} [NeZero d] [NeZero q]
    [NeZero p] (b_ks B_s B_pk B_u B_e' B_ks : ℕ) (hq_ks : p ≠ 1 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (sInLaw : PMF (Fin n → Bool))
    (sLaw ePkLaw uLaw e0Law e1Law : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (m : ZMod p)
    (hbudget : p ≠ 1 → 2 * p * tfhePKNoiseBound d B_s B_pk B_u B_e' b_ks ℓ_ks B_ks +
      2 * (p - 1) * (q % p) < q)
    (δ_s δ_pk δ_u δ_e0 δ_e1 δ_ks : ℝ≥0)
    (hs : p ≠ 1 → sLaw.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hpk : p ≠ 1 → ePkLaw.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_pk : ℤ)} ≤ δ_pk)
    (hu : p ≠ 1 → uLaw.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_u : ℤ)} ≤ δ_u)
    (he0 : p ≠ 1 → e0Law.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_e' : ℤ)} ≤ δ_e0)
    (he1 : p ≠ 1 → e1Law.toOuterMeasure {P | ¬ ∀ i, |P.coeffs i| ≤ (B_e' : ℤ)} ≤ δ_e1)
    (hks : p ≠ 1 → kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ks) :
    (tfhePKDecryptErrorGame q b_ks sInLaw sLaw ePkLaw uLaw e0Law e1Law kskErrLaw m).succProbability
      ≤ δ_s + δ_pk + δ_u + δ_e0 + δ_e1 + δ_ks := by
  by_cases hp1 : p = 1
  · subst hp1
    change ((tfhePKDecryptErrorGame q b_ks sInLaw sLaw ePkLaw uLaw e0Law e1Law kskErrLaw m)
      true).toNNReal ≤ _
    simp [tfhePKDecryptErrorGame, Subsingleton.elim _ m]
  change ((tfhePKDecryptErrorGame q b_ks sInLaw sLaw ePkLaw uLaw e0Law e1Law kskErrLaw m)
    true).toNNReal ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq (ENNReal.toNNReal_coe _)
  simp only [tfhePKDecryptErrorGame, pmf_norm, ENNReal.coe_add]
  refine PMF.toOuterMeasure_bind_le sInLaw _ _ fun s_in => ?_
  refine (PMF.toOuterMeasure_bind_le_add sLaw _ _ {true}
      ((δ_pk : ℝ≥0∞) + δ_u + δ_e0 + δ_e1 + δ_ks) fun S _ hS =>
    (PMF.toOuterMeasure_bind_le_add ePkLaw _ _ {true}
      ((δ_u : ℝ≥0∞) + δ_e0 + δ_e1 + δ_ks) fun e_pk _ he_pk =>
    (PMF.toOuterMeasure_bind_le_add uLaw _ _ {true}
      ((δ_e0 : ℝ≥0∞) + δ_e1 + δ_ks) fun u _ hu' =>
    (PMF.toOuterMeasure_bind_le_add e0Law _ _ {true}
      ((δ_e1 : ℝ≥0∞) + δ_ks) fun e₀ _ he₀ =>
    (PMF.toOuterMeasure_bind_le_add e1Law _ _ {true} (δ_ks : ℝ≥0∞) fun e₁ _ he₁ =>
    PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      toOuterMeasure_lweKskLaw_bind_le b_ks B_ks (binarySecret q s_in) (castPoly S).coeffs
        kskErrLaw δ_ks {true} _ (hks hp1) fun ksk ⟨e_ksk, hksk, he_ksk⟩ => by
        rw [tfhePK_decrypt_eq b_ks B_s B_pk B_u B_e' B_ks (fun _ => hq_ks hp1) S e_pk u e₀ e₁ a
          s_in ksk e_ksk (fun _ => hksk) (fun _ => not_not.mp hS) (fun _ => not_not.mp he_pk)
          (fun _ => not_not.mp hu') (fun _ => not_not.mp he₀) (fun _ => not_not.mp he₁)
          (fun _ => he_ksk) (fun _ => hbudget hp1) m]
        simp
    ).trans (add_le_add (he1 hp1) le_rfl)).trans ((add_le_add (he0 hp1) le_rfl).trans_eq (by ring))
    ).trans ((add_le_add (hu hp1) le_rfl).trans_eq (by ring))
    ).trans ((add_le_add (hpk hp1) le_rfl).trans_eq (by ring))
    ).trans ((add_le_add (hs hp1) le_rfl).trans_eq (by ring))

/-- Sub-Gaussian tail bound on `tfhePKDecryptErrorGame`: under independent finite-support
sub-Gaussian coordinate laws for `S, e_pk, u, e₀, e₁` and `kskErrLaw` (no `0 < σ` guard, total
division gives `exp (-x / 0) = 1`), the decoding failure probability is at most the sum of six
explicit exponential union bounds. -/
theorem succProbability_tfhePKDecryptErrorGame_le_of_subgaussian
    {d n q ℓ_ks p : ℕ} [NeZero d] [NeZero q] [NeZero p]
    {Ωs Ωpk Ωu Ωe0 Ωe1 Ωks : Type*}
    [Finite Ωs] [Finite Ωpk] [Finite Ωu] [Finite Ωe0] [Finite Ωe1] [Finite Ωks]
    [MeasurableSpace Ωs] [MeasurableSpace Ωpk] [MeasurableSpace Ωu]
    [MeasurableSpace Ωe0] [MeasurableSpace Ωe1] [MeasurableSpace Ωks]
    [MeasurableSingletonClass Ωs] [MeasurableSingletonClass Ωpk] [MeasurableSingletonClass Ωu]
    [MeasurableSingletonClass Ωe0] [MeasurableSingletonClass Ωe1] [MeasurableSingletonClass Ωks]
    (b_ks B_s B_pk B_u B_e' B_ks : ℕ) (hq_ks : p ≠ 1 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (sInLaw : PMF (Fin n → Bool))
    (valS : Ωs → ℤ) (μS : Fin d → PMF Ωs) (σS : ℝ≥0)
    (valPk : Ωpk → ℤ) (μPk : Fin d → PMF Ωpk) (σPk : ℝ≥0)
    (valU : Ωu → ℤ) (μU : Fin d → PMF Ωu) (σU : ℝ≥0)
    (valE0 : Ωe0 → ℤ) (μE0 : Fin d → PMF Ωe0) (σE0 : ℝ≥0)
    (valE1 : Ωe1 → ℤ) (μE1 : Fin d → PMF Ωe1) (σE1 : ℝ≥0)
    (valKs : Ωks → ℤ) (μKs : Fin d × Fin ℓ_ks → PMF Ωks) (σKs : ℝ≥0)
    (hsubS : p ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (valS x : ℝ)) (σS ^ 2) (μS i).toMeasure)
    (hsubPk : p ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (valPk x : ℝ)) (σPk ^ 2) (μPk i).toMeasure)
    (hsubU : p ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (valU x : ℝ)) (σU ^ 2) (μU i).toMeasure)
    (hsubE0 : p ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (valE0 x : ℝ)) (σE0 ^ 2) (μE0 i).toMeasure)
    (hsubE1 : p ≠ 1 → ∀ i, HasSubgaussianMGF (fun x => (valE1 x : ℝ)) (σE1 ^ 2) (μE1 i).toMeasure)
    (hsubKs : p ≠ 1 → ∀ jr, HasSubgaussianMGF (fun x => (valKs x : ℝ)) (σKs ^ 2) (μKs jr).toMeasure)
    (m : ZMod p)
    (hbudget : p ≠ 1 → 2 * p * tfhePKNoiseBound d B_s B_pk B_u B_e' b_ks ℓ_ks B_ks +
      2 * (p - 1) * (q % p) < q) :
    (tfhePKDecryptErrorGame q b_ks sInLaw
      ((Probability.PMF.pi μS).map fun ω => Negacyclic.ofCoeffs fun i => valS (ω i))
      ((Probability.PMF.pi μPk).map fun ω => Negacyclic.ofCoeffs fun i => valPk (ω i))
      ((Probability.PMF.pi μU).map fun ω => Negacyclic.ofCoeffs fun i => valU (ω i))
      ((Probability.PMF.pi μE0).map fun ω => Negacyclic.ofCoeffs fun i => valE0 (ω i))
      ((Probability.PMF.pi μE1).map fun ω => Negacyclic.ofCoeffs fun i => valE1 (ω i))
      ((Probability.PMF.pi μKs).map fun ω j r => valKs (ω (j, r))) m).succProbability ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σS : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_pk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σPk : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_u + 1 : ℕ) : ℝ) ^ 2 / (2 * (σU : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e' + 1 : ℕ) : ℝ) ^ 2 / (2 * (σE0 : ℝ) ^ 2)))) +
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B_e' + 1 : ℕ) : ℝ) ^ 2 / (2 * (σE1 : ℝ) ^ 2)))) +
      Real.toNNReal ((d * ℓ_ks : ℝ) *
        (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σKs : ℝ) ^ 2)))) :=
  succProbability_tfhePKDecryptErrorGame_le b_ks B_s B_pk B_u B_e' B_ks hq_ks sInLaw
    _ _ _ _ _ _ m hbudget _ _ _ _ _ _
    (fun h => RLWE.toOuterMeasure_polyOfCoeffLaw_le μS valS σS B_s (hsubS h))
    (fun h => RLWE.toOuterMeasure_polyOfCoeffLaw_le μPk valPk σPk B_pk (hsubPk h))
    (fun h => RLWE.toOuterMeasure_polyOfCoeffLaw_le μU valU σU B_u (hsubU h))
    (fun h => RLWE.toOuterMeasure_polyOfCoeffLaw_le μE0 valE0 σE0 B_e' (hsubE0 h))
    (fun h => RLWE.toOuterMeasure_polyOfCoeffLaw_le μE1 valE1 σE1 B_e' (hsubE1 h))
    (fun h => kskErrLaw_tail_subgaussian_le valKs μKs σKs B_ks (hsubKs h))

/-- Exact `= 1` half-step overflow failure for `tfhePKDecryptErrorGame`: at `q = 2 * p * B`
(`1 < p`), whenever every tuple in the law supports satisfies
`(e_pk * u + e₁ - e₀ * S).coeffs 0 = B` and zero key-switching error, `ZMod.modulusSwitch p` maps
the phase of `m` to `m + 1 ≠ m` with probability `1`. -/
theorem succProbability_tfhePKDecryptErrorGame_halfStep_eq_one
    {d n q ℓ_ks p B : ℕ} [NeZero d] [NeZero q]
    (b_ks : ℕ) (hp : 1 < p) (hq : q = 2 * p * B) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (sInLaw : PMF (Fin n → Bool))
    (sLaw ePkLaw uLaw e0Law e1Law : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) (m : ZMod p)
    (hnoise : ∀ S ∈ sLaw.support, ∀ e_pk ∈ ePkLaw.support, ∀ u ∈ uLaw.support,
      ∀ e₀ ∈ e0Law.support, ∀ e₁ ∈ e1Law.support,
      (e_pk * u + e₁ - e₀ * S).coeffs 0 = (B : ℤ))
    (hks0 : ∀ err ∈ kskErrLaw.support, ∀ j r, err j r = 0) :
    (tfhePKDecryptErrorGame q b_ks sInLaw sLaw ePkLaw uLaw e0Law e1Law kskErrLaw m).succProbability
      = 1 := by
  have hgame : tfhePKDecryptErrorGame q b_ks sInLaw sLaw ePkLaw uLaw e0Law e1Law kskErrLaw m =
      PMF.pure true := by
    unfold tfhePKDecryptErrorGame lweKskLaw
    simp only [pmf_norm]
    refine PMF.bind_eq_pure_of_forall_mem_support fun s_in _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun S hS =>
      PMF.bind_eq_pure_of_forall_mem_support fun e_pk he_pk =>
      PMF.bind_eq_pure_of_forall_mem_support fun u hu =>
      PMF.bind_eq_pure_of_forall_mem_support fun e₀ he₀ =>
      PMF.bind_eq_pure_of_forall_mem_support fun e₁ he₁ =>
      PMF.bind_eq_pure_of_forall_mem_support fun a _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun a_ks _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun err herr => ?_
    have hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs
        { entries := fun j r => lweEncrypt (binarySecret q s_in) (a_ks j r)
            (2 ^ (r.val * b_ks) * (castPoly S).coeffs j + (err j r : ZMod q)) } err :=
      fun _ _ => phase_lweEncrypt _ _ _
    have hph : (tfhePKEncrypt b_ks p (keyGenDet 1 (castPoly S) a (castPoly e_pk))
        { entries := fun j r => lweEncrypt (binarySecret q s_in) (a_ks j r)
            (2 ^ (r.val * b_ks) * (castPoly S).coeffs j + (err j r : ZMod q)) }
        (castPoly u) (castPoly e₀) (castPoly e₁) m).phase (binarySecret q s_in) =
        (((m.val : ℤ) * (2 * B : ℤ) + (B : ℤ) : ℤ) : ZMod q) := by
      rw [tfhePKEncrypt, phase_lweKeySwitch b_ks hq_ks _ _ _ err hksk,
        phase_sampleExtract (castPoly S), phase_encryptDet_keyGenDet, Nat.cast_one, one_smul,
        Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_algebraMap, Fin.val_zero,
        ite_eq_left rfl,
        show lweKSNoise b_ks _ err = 0 by simp [lweKSNoise, hks0 err herr], Int.cast_zero, sub_zero]
      have hcast : ((castPoly e_pk * castPoly u + castPoly e₁ - castPoly e₀ * castPoly S :
          Negacyclic (ZMod q) d)).coeffs 0 = ((B : ℤ) : ZMod q) := by
        have hpoly : (castPoly (e_pk * u + e₁ - e₀ * S) : Negacyclic (ZMod q) d) =
            castPoly e_pk * castPoly u + castPoly e₁ - castPoly e₀ * castPoly S := by
          simp [map_sub, map_add, map_mul]
        rw [← hpoly]
        exact congrArg (Int.cast : ℤ → ZMod q) (hnoise S hS e_pk he_pk u hu e₀ he₀ e₁ he₁)
      have hqp : q / p = 2 * B := by
        rw [hq, show 2 * p * B = p * (2 * B) by ring, Nat.mul_div_cancel_left _ (by omega)]
      rw [hcast, hqp]
      push_cast
      ring
    refine congrArg (PMF.pure : Bool → PMF Bool) (decide_eq_true ?_)
    let _ : NeZero p := ⟨by omega⟩
    have hne : m + 1 ≠ m := fun h => hp.ne' ((ZMod.one_eq_zero_iff).mp (by
      simpa using congrArg (· - m) h))
    have hnum : 2 * (p : ℤ) * ((m.val : ℤ) * (2 * B : ℤ) + B) + q =
        ((m.val : ℤ) + 1) * (2 * q) := by
      rw [show (q : ℤ) = 2 * (p : ℤ) * B by exact_mod_cast hq]
      ring
    have h2q : (2 * (q : ℤ)) ≠ 0 := by
      have := NeZero.pos q
      omega
    rw [hph, ZMod.modulusSwitch_intCast (NeZero.ne q), ZMod.round_scale_eq_div (NeZero.pos q),
      hnum, Int.mul_ediv_cancel _ h2q, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val,
      Int.cast_one]
    exact hne
  simp [hgame, Game.succProbability]

/-! ### 4. Closed Witnesses -/

-- W1a: closed `< 1` sub-Gaussian public-key TFHE decoding-failure witness with fair `±1` coins
-- (`σ = 1`, `B = 4`, `d = 4`, `n = 1`, `b_ks = 1`, `ℓ_ks = 12`, `q = 4096`, `p = 2`), plus a
-- deterministic `tfhePK_pbs_decode_correct` witness with nonzero `S, s_in, e_pk, u, e₀, e₁, e_ksk`
-- and a non-constant negacyclic LUT.
private example :
    let fair : PMF Bool := PMF.uniformOfFintype Bool
    let coin : Bool → ℤ := fun b => if b then 1 else -1
    let polyLaw := (Probability.PMF.pi (fun _ : Fin 4 => fair)).map
      fun ω => Negacyclic.ofCoeffs fun i => coin (ω i)
    let kskLaw := (Probability.PMF.pi (fun _ : Fin 4 × Fin 12 => fair)).map
      fun ω j r => coin (ω (j, r))
    let s_in : Fin 1 → Bool := ![true]
    let S : Negacyclic ℤ 4 := 1
    let ksk : LWEKeySwitchKey 4 1 4096 12 :=
      ⟨fun j r => lweEncrypt (binarySecret 4096 s_in) (fun _ => 0)
        (2 ^ r.val * (castPoly S).coeffs j + 1)⟩
    let f : ZMod 8 → ZMod 4096 := fun x => if x = 0 ∨ x = 4 then 0 else 2048
    (tfhePKDecryptErrorGame (d := 4) (n := 1) (ℓ_ks := 12) (p := 2) 4096 1
      (PMF.pure s_in) polyLaw polyLaw polyLaw polyLaw polyLaw kskLaw (1 : ZMod 2)).succProbability
      < 1 ∧
    (ZMod.modulusSwitch 2
      ((pbs 1 1 (fun i => rgswEncrypt (ℓ := 12) 1 (castPoly S) (if s_in i then 1 else 0)
            (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1)) ksk f
          (tfhePKEncrypt 1 8 (keyGenDet 1 (castPoly S) 0 (castPoly (1 : Negacyclic ℤ 4))) ksk
            (castPoly (1 : Negacyclic ℤ 4)) (castPoly (1 : Negacyclic ℤ 4))
            (castPoly (1 : Negacyclic ℤ 4)) (2 : ZMod 8))).phase
        (binarySecret 4096 s_in)) = (1 : ZMod 2)) := by
  intro fair coin polyLaw kskLaw s_in S ksk f
  have hsub : HasSubgaussianMGF (fun x : Bool => (coin x : ℝ)) ((1 : ℝ≥0) ^ 2) fair.toMeasure :=
    Probability.PMF.hasSubgaussianMGF_fairBoolCoin
  have hexp := Real.exp_le_half_pow (x := -((4 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) 12
    (by norm_num)
  have h1_bd : ∀ i : Fin 4, |(1 : Negacyclic ℤ 4).coeffs i| ≤ (1 : ℕ) := fun i => by
    fin_cases i <;> decide
  refine ⟨(succProbability_tfhePKDecryptErrorGame_le_of_subgaussian
      (d := 4) (n := 1) (q := 4096) (ℓ_ks := 12) (p := 2) 1 4 4 4 4 4 (fun _ => by norm_num)
      (PMF.pure s_in) coin (fun _ => fair) 1 coin (fun _ => fair) 1 coin (fun _ => fair) 1
      coin (fun _ => fair) 1 coin (fun _ => fair) 1 coin (fun _ => fair) 1
      (fun _ _ => hsub) (fun _ _ => hsub) (fun _ _ => hsub) (fun _ _ => hsub) (fun _ _ => hsub)
      (fun _ _ => hsub) (1 : ZMod 2)
      (fun _ => by norm_num [tfhePKNoiseBound, pkNoiseBound])).trans_lt ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num at hexp
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    linarith [hexp]
  · refine tfhePK_pbs_decode_correct (ℓ := 12) (ℓ_ks := 12) 1 1 1 1 1 1 1 1
      (fun _ _ => by norm_num) (fun _ => by norm_num) S 1 1 1 1 0 s_in _
      (fun _ _ => 1) (fun _ _ => 1) (fun _ i => isRGSW_rgswEncrypt _ _ _ _ _ _ _)
      (fun _ _ _ i => h1_bd i) (fun _ _ _ i => h1_bd i)
      ksk (fun _ _ => 1)
      (fun _ _ _ => by simpa only [mul_one, Int.cast_one] using phase_lweEncrypt _ _ _)
      (fun _ => h1_bd) (fun _ => h1_bd) (fun _ => h1_bd) (fun _ => h1_bd) (fun _ => h1_bd)
      (fun _ _ _ => by decide) f
      (fun _ k => by fin_cases k <;> decide) (2 : ZMod 8) (1 : ZMod 2) (fun _ => by decide)
      (fun _ δ hδ => ?_) (fun _ => by norm_num [pbsNoiseBound])
    have hw : BitString.weight s_in = 1 := by decide
    rw [hw] at hδ
    have hlt : |(δ : ℚ)| < 2 := by
      norm_num [tfhePKNoiseBound, pkNoiseBound] at hδ
      linarith
    have hd_mem : δ = -1 ∨ δ = 0 ∨ δ = 1 := by
      have : -2 < δ ∧ δ < 2 :=
        ⟨by exact_mod_cast (abs_lt.mp hlt).1, by exact_mod_cast (abs_lt.mp hlt).2⟩
      omega
    rcases hd_mem with rfl | rfl | rfl <;> decide

-- W1b: closed `= 1` true-target failure witness for `tfhePKDecryptErrorGame` with nonzero
-- `S, s_in, e_pk, u, e₀, e₁` at `d = 4, n = 1, b_ks = 1, ℓ_ks = 12, p = 2, B = 1024, q = 4096`.
private example :
    let s_in : Fin 1 → Bool := ![true]
    let e₁ : Negacyclic ℤ 4 := ofCoeffs ![1024, 0, 0, 0]
    (tfhePKDecryptErrorGame (d := 4) (n := 1) (ℓ_ks := 12) (p := 2) 4096 1
      (PMF.pure s_in) (PMF.pure 1) (PMF.pure 1) (PMF.pure 1) (PMF.pure 1) (PMF.pure e₁)
      (PMF.pure 0) (1 : ZMod 2)).succProbability = 1 := by
  refine succProbability_tfhePKDecryptErrorGame_halfStep_eq_one (B := 1024) 1 (by norm_num)
    (by norm_num) (by norm_num) _ _ _ _ _ _ _ (1 : ZMod 2) ?_ (fun _ h => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at h
      subst h
      intro _ _
      rfl)
  intro S hS e_pk he_pk u hu e₀ he₀ e₁ he₁
  simp only [PMF.support_pure, Set.mem_singleton_iff] at hS he_pk hu he₀ he₁
  subst hS he_pk hu he₀ he₁
  decide

-- W2: boundary witnesses (`d = 0`, `n = 0`, `ℓ_ks = 0`) including live sub-Gaussian games where
-- the key-switching tail vanishes at `ℓ_ks = 0` (`q = 1, p = 1, B = 0` and `q = 2, p = 1,
-- b_ks = 0`) plus a nonzero `tfheDecryptWord 4 16` evaluation check.
private example :
    tfhePKNoiseBound 0 3 3 3 3 1 8 3 = 3 ∧
    (ZMod.modulusSwitch 2
      ((tfhePKEncrypt (d := 1) (n := 0) (q := 256) (ℓ_ks := 8) 1 2
        (keyGenDet 1 (castPoly (0 : Negacyclic ℤ 1)) 0 (castPoly (1 : Negacyclic ℤ 1)))
        { entries := fun _ _ => lweEncrypt (binarySecret 256 Fin.elim0) Fin.elim0 1 }
        (castPoly (1 : Negacyclic ℤ 1)) (castPoly (1 : Negacyclic ℤ 1))
        (castPoly (1 : Negacyclic ℤ 1)) (1 : ZMod 2)).phase (binarySecret 256 Fin.elim0)) =
      (1 : ZMod 2)) ∧
    (tfhePKDecryptErrorGame (d := 1) (n := 1) (ℓ_ks := 0) (p := 1) 1 1
      (PMF.pure ![true]) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
      ((Probability.PMF.pi (fun _ : Fin 1 × Fin 0 => PMF.uniformOfFintype Bool)).map
        fun ω j r => if ω (j, r) then (1 : ℤ) else -1) (0 : ZMod 1)).succProbability ≤ 0 ∧
    (tfhePKDecryptErrorGame (d := 1) (n := 1) (ℓ_ks := 0) (p := 1) 2 0
      (PMF.pure ![true]) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0)
      (PMF.pure 0) (0 : ZMod 1)).succProbability ≤ 0 ∧
    tfheDecryptWord 4 16 (encList encBool [true, false])
      (encodeLWECt (n := 2) (q := 16) ⟨![3, 7], 11⟩) = encNat 2 := by
  refine ⟨by norm_num [tfhePKNoiseBound, pkNoiseBound], ?_, ?_, ?_, ?_⟩
  · have h0 : ∀ i : Fin 1, |(0 : Negacyclic ℤ 1).coeffs i| ≤ (0 : ℕ) := fun _ => by simp
    have h1 : ∀ i : Fin 1, |(1 : Negacyclic ℤ 1).coeffs i| ≤ (1 : ℕ) := fun i => by
      fin_cases i
      decide
    exact tfhePK_decrypt_eq 1 0 1 1 1 1 (fun _ => by norm_num) 0 1 1 1 1 0 Fin.elim0 _
      (fun _ _ => 1)
      (fun _ _ _ => by simpa only [map_zero, Negacyclic.coeffs_zero, Pi.zero_apply, mul_zero,
        zero_add, Int.cast_one] using phase_lweEncrypt _ _ _)
      (fun _ => h0) (fun _ => h1) (fun _ => h1) (fun _ => h1) (fun _ => h1)
      (fun _ _ _ => by decide) (fun _ => by norm_num [tfhePKNoiseBound, pkNoiseBound]) 1
  · have h0 : (PMF.pure (0 : Negacyclic ℤ 1)).toOuterMeasure
        {P | ¬ ∀ i, |P.coeffs i| ≤ ((0 : ℕ) : ℤ)} ≤ (0 : ℝ≥0) := by
      simp [PMF.toOuterMeasure_pure_apply]
    have hks0 := kskErrLaw_tail_subgaussian_le
      (d := 1) (ℓ_ks := 0) (fun b : Bool => if b then (1 : ℤ) else -1)
      (fun _ : Fin 1 × Fin 0 => PMF.uniformOfFintype Bool) (1 : ℝ≥0) 0
      (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    simpa only [Nat.cast_zero, mul_zero, zero_mul, Real.toNNReal_zero, add_zero] using
      succProbability_tfhePKDecryptErrorGame_le (d := 1) (n := 1) (q := 1) (ℓ_ks := 0) (p := 1)
        1 0 0 0 0 0 (fun _ => by norm_num) (PMF.pure ![true])
        (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) _ (0 : ZMod 1)
        (fun _ => by norm_num [tfhePKNoiseBound, pkNoiseBound]) 0 0 0 0 0 0
        (fun _ => h0) (fun _ => h0) (fun _ => h0) (fun _ => h0) (fun _ => h0)
        (fun _ => by simpa only [Nat.cast_zero, mul_zero, zero_mul, Real.toNNReal_zero] using hks0)
  · simpa using succProbability_tfhePKDecryptErrorGame_le (d := 1) (n := 1) (q := 2) (ℓ_ks := 0)
      (p := 1) 0 0 0 0 0 0 (fun h => (h rfl).elim) (PMF.pure ![true]) (PMF.pure 0) (PMF.pure 0)
      (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (PMF.pure 0) (0 : ZMod 1) (fun h => (h rfl).elim)
      0 0 0 0 0 0 (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  · rw [show ([true, false] : List Bool) = List.ofFn ![true, false] from rfl,
      tfheDecryptWord_eq,
      show (⟨![3, 7], 11⟩ : LWECiphertext 2 16).phase (binarySecret 16 ![true, false]) =
        ((8 : ℤ) : ZMod 16) by decide,
      ZMod.modulusSwitch_intCast (by decide)]
    norm_num
    decide

end Cslib.Crypto.RLWE.PublicKey
