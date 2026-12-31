/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.RNS
public import CslibFrontier.Crypto.Computational.RLWE.BGV.RNS
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.RNS
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.Decrypt
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic.Native

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Linarith

/-!
# Full-RNS Public-Key Encryption, `IND-CPA` Security, and Decryption Correctness

Extends `CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` and
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/Decrypt.lean` to pairwise-coprime Residue
Number System (RNS) moduli `B : RNSBasis k` with composite modulus `B.Q = ∏ i, B.q i`
(background: [BajardEynardHasanZucca2017], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [HaleviPolyakovShoup2019],
[LyubashevskyPeikertRegev2010]):

1. **Algebraic RNS public-key generation and encryption** (`rnsKeyGenDet`, `rnsEncryptDet`,
   `rnsKeyGenDet_rnsPolyEquiv`, `rnsEncryptDet_rnsPolyEquiv`, `rnsEncryptDet_phase`,
   `rnsEncryptDet_phase_rnsKeyGenDet`, `rnsEncryptDet_phase_int_and_noise_le`): limbwise
   public-key generation and encryption commuting with `rnsPolyEquiv B d` and satisfying the
   integer `pkNoiseBound` noise bound.
2. **Word-level RNS encoding, phase extraction, decryption, and `IND-CPA` security**
   (`encRNSCiphertext`, `rnsEncodeCtWord`, `rnsDecodeCtWord`, `rnsEncodeSkWord`,
   `rnsDecodeSkWord`, `rnsPhaseWordResidues`, `rnsBFVDecryptWord`, `rnsBGVDecryptWord`,
   `rnsKeyGenWord`, `rnsEncryptWord`, `rnsPK_indCPAOn_of_decisionModuleLWEWith`): builds on
   `rnsEncodePoly` and `rnsDecodePoly` from
   `CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/Native.lean` to give polynomial-time
   word conversions (unary degree `d`, binary moduli `qs`), limbwise phase extraction without CRT
   reconstruction, BFV/BGV word decryption, and `Encryption.INDCPAOn F.validMessages` reduced
   directly to `DecisionModuleLWEWith` at composite modulus `B.Q` via
   `Family.indCPAOn_of_decisionModuleLWEWith`.
3. **Fresh RNS public-key decryption correctness and failure bounds** (`rnsPK_bgv_decrypt_eq`,
   `rnsPK_bfv_decrypt_eq`, `rnsPK_ckks_decrypt_error_le`, `rnsPKDecryptErrorGame`,
   `rnsBFVDecryptErrorGame_eq`, `rnsBGVDecryptErrorGame_eq`,
   `succProbability_rnsBFVDecryptErrorGame_le`, `succProbability_rnsBGVDecryptErrorGame_le`):
   composes `rnsEncryptDet` with `BGV.rnsDecrypt`, `BFV.rnsDecrypt`, and `CKKS.rnsDecrypt`, and
   transports fresh five-tail BFV/BGV decryption-failure bounds from `pkDecryptErrorGame`.

## Scope

This module adds no new hardness assumption: `rnsPK_indCPAOn_of_decisionModuleLWEWith` reduces
directly to the two standard rank-1 `DecisionModuleLWEWith` instances at the composite modulus
`B.Q = ∏ i, B.q i` (with coprimality guarded on `F.d κ ≠ 0`). The word-level sampler pair
`(rnsKeyGenWord, rnsEncryptWord)` samples modulo `B.Q` via `F.keyGen`/`F.encrypt` and converts
public keys, secret keys, and ciphertexts via the polynomial-time CRT bijection
`(rnsEncodePoly, rnsDecodePoly)`; `rnsPhaseWordResidues` computes limbwise phases directly
without CRT reconstruction, while `rnsBFVDecryptWord` and `rnsBGVDecryptWord` reconstruct via
`rnsDecodeSkWord`/`rnsDecodeCtWord` and delegate to `bfvDecryptWord`/`bgvDecryptWord`. Dyadic
word-level BFV decryption, approximate word-level CKKS decoding, evaluation keys, and
post-evaluation decryption are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.rnsKeyGenDet`, `Cslib.Crypto.RLWE.PublicKey.rnsEncryptDet`:
  limbwise RNS public-key generation and encryption.
* `Cslib.Crypto.RLWE.PublicKey.encRNSCiphertext`: framed word encoding of an RNS ciphertext as a
  pair of `encPolyVecResidues` limb lists.
* `Cslib.Crypto.RLWE.PublicKey.rnsEncodeCtWord`, `Cslib.Crypto.RLWE.PublicKey.rnsDecodeCtWord`,
  `Cslib.Crypto.RLWE.PublicKey.rnsEncodeSkWord`, `Cslib.Crypto.RLWE.PublicKey.rnsDecodeSkWord`:
  native CRT conversion wrappers between single-modulus and RNS ciphertext/secret-key words.
* `Cslib.Crypto.RLWE.PublicKey.rnsPhaseWordResidues`: limbwise modular phase extraction on RNS
  secret-key and ciphertext words without CRT reconstruction.
* `Cslib.Crypto.RLWE.PublicKey.rnsBFVDecryptWord`,
  `Cslib.Crypto.RLWE.PublicKey.rnsBGVDecryptWord`: word-level RNS BFV and BGV decryption.
* `Cslib.Crypto.RLWE.PublicKey.rnsKeyGenWord`, `Cslib.Crypto.RLWE.PublicKey.rnsEncryptWord`:
  word-level RNS public-key generation and encryption over a `PublicKey.Family`.
* `Cslib.Crypto.RLWE.PublicKey.rnsPKDecryptErrorGame`: fresh-encryption decryption-failure game
  for `(rnsKeyGenWord, rnsEncryptWord)`.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.rnsKeyGenDet_rnsPolyEquiv`,
  `Cslib.Crypto.RLWE.PublicKey.rnsEncryptDet_rnsPolyEquiv`,
  `Cslib.Crypto.RLWE.PublicKey.rnsEncryptDet_phase`,
  `Cslib.Crypto.RLWE.PublicKey.rnsEncryptDet_phase_rnsKeyGenDet`,
  `Cslib.Crypto.RLWE.PublicKey.rnsEncryptDet_phase_int_and_noise_le`: CRT commutation, phase
  identities, and integer noise bound for RNS public-key encryption.
* `Cslib.Crypto.RLWE.PublicKey.rnsEncodeCtWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rnsDecodeCtWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rnsDecodeCtWord_rnsEncodeCtWord`,
  `Cslib.Crypto.RLWE.PublicKey.rnsEncodeSkWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rnsDecodeSkWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rnsDecodeSkWord_rnsEncodeSkWord`,
  `Cslib.Crypto.RLWE.PublicKey.rnsPhaseWordResidues_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rnsBFVDecryptWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rnsBGVDecryptWord_eq`: semantic bridges and round-trips.
* `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_rnsEncodeCtWord`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_rnsDecodeCtWord`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_rnsEncodeSkWord`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_rnsDecodeSkWord`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_rnsPhaseWordResidues`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_rnsBFVDecryptWord`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_rnsBGVDecryptWord`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_rnsKeyGenWord`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_rnsEncryptWord`,
  `Cslib.Crypto.RLWE.PublicKey.eval_rnsKeyGenWord`,
  `Cslib.Crypto.RLWE.PublicKey.eval_rnsEncryptWord`: uniform polynomial-time certificates and
  evaluation characterizations.
* `Cslib.Crypto.RLWE.PublicKey.rnsPK_indCPAOn_of_decisionModuleLWEWith`:
  `Encryption.INDCPAOn F.validMessages` security of `(rnsKeyGenWord, rnsEncryptWord)` from
  `DecisionModuleLWEWith` at modulus `B.Q`.
* `Cslib.Crypto.RLWE.PublicKey.rnsPK_bgv_decrypt_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rnsPK_bfv_decrypt_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rnsPK_ckks_decrypt_error_le`: fresh RNS public-key decryption
  correctness for BGV, BFV, and CKKS.
* `Cslib.Crypto.RLWE.PublicKey.rnsBFVDecryptErrorGame_eq`,
  `Cslib.Crypto.RLWE.PublicKey.rnsBGVDecryptErrorGame_eq`,
  `Cslib.Crypto.RLWE.PublicKey.succProbability_rnsBFVDecryptErrorGame_le`,
  `Cslib.Crypto.RLWE.PublicKey.succProbability_rnsBGVDecryptErrorGame_le`: game equalities and
  five-tail decryption-failure bounds for RNS BFV and BGV.

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography –
  SAC 2016, Lecture Notes in Computer Science, pp. 423–442, Springer, 2017.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Trans. Comput. Theory 6(3), 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], CT-RSA 2019.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Negacyclic Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Algebraic RNS Public-Key Generation and Encryption -/

/-- Limbwise RNS public-key generation: applies `keyGenDet η` in every modulus `B.q i`. -/
@[expose] def rnsKeyGenDet {k d : ℕ} (η : ℕ) (B : RNSBasis k)
    (s a e_pk : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    ∀ i : Fin k, Ciphertext d (B.q i) :=
  fun i => keyGenDet η (s i) (a i) (e_pk i)

/-- Limbwise RNS public-key encryption: applies `encryptDet η` in every modulus `B.q i`. -/
@[expose] def rnsEncryptDet {k d : ℕ} (η : ℕ) (B : RNSBasis k)
    (pk : ∀ i : Fin k, Ciphertext d (B.q i))
    (u e₀ e₁ m_q : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    ∀ i : Fin k, Ciphertext d (B.q i) :=
  fun i => encryptDet η (pk i) (u i) (e₀ i) (e₁ i) (m_q i)

/-- `rnsKeyGenDet` commutes componentwise with `rnsPolyEquiv B d`. -/
theorem rnsKeyGenDet_rnsPolyEquiv {k d : ℕ} (η : ℕ) (B : RNSBasis k)
    (s a e_pk : Negacyclic (ZMod B.Q) d) (i : Fin k) :
    rnsKeyGenDet η B (rnsPolyEquiv B d s) (rnsPolyEquiv B d a) (rnsPolyEquiv B d e_pk) i =
      ⟨rnsPolyEquiv B d (keyGenDet η s a e_pk).mask i,
        rnsPolyEquiv B d (keyGenDet η s a e_pk).body i⟩ := by
  refine Ciphertext.ext rfl ?_
  simp only [rnsKeyGenDet, keyGenDet, Nat.cast_smul_eq_nsmul, map_add, map_mul, map_nsmul,
    Pi.add_apply, Pi.mul_apply, Pi.smul_apply]

/-- `rnsEncryptDet` commutes componentwise with `rnsPolyEquiv B d`. -/
theorem rnsEncryptDet_rnsPolyEquiv {k d : ℕ} (η : ℕ) (B : RNSBasis k)
    (pk : Ciphertext d B.Q) (u e₀ e₁ m_q : Negacyclic (ZMod B.Q) d) (i : Fin k) :
    rnsEncryptDet η B (fun j => ⟨rnsPolyEquiv B d pk.mask j, rnsPolyEquiv B d pk.body j⟩)
        (rnsPolyEquiv B d u) (rnsPolyEquiv B d e₀) (rnsPolyEquiv B d e₁) (rnsPolyEquiv B d m_q) i =
      ⟨rnsPolyEquiv B d (encryptDet η pk u e₀ e₁ m_q).mask i,
        rnsPolyEquiv B d (encryptDet η pk u e₀ e₁ m_q).body i⟩ := by
  refine Ciphertext.ext ?_ ?_ <;>
    simp only [rnsEncryptDet, encryptDet, Nat.cast_smul_eq_nsmul, map_add, map_mul, map_nsmul,
      Pi.add_apply, Pi.mul_apply, Pi.smul_apply]

/-- Limbwise decryption phase of `rnsEncryptDet` under an arbitrary RNS public key. -/
theorem rnsEncryptDet_phase {k d : ℕ} (η : ℕ) (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (pk : ∀ i : Fin k, Ciphertext d (B.q i))
    (u e₀ e₁ m_q : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (i : Fin k) :
    (rnsEncryptDet η B pk u e₀ e₁ m_q i).phase (s i) =
      (pk i).phase (s i) * u i + (η : ZMod (B.q i)) • (e₁ i - e₀ i * s i) + m_q i :=
  phase_encryptDet η (s i) (pk i) (u i) (e₀ i) (e₁ i) (m_q i)

/-- Limbwise decryption phase of `rnsEncryptDet` under an honestly generated RNS public key. -/
theorem rnsEncryptDet_phase_rnsKeyGenDet {k d : ℕ} (η : ℕ) (B : RNSBasis k)
    (s a e_pk u e₀ e₁ m_q : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (i : Fin k) :
    (rnsEncryptDet η B (rnsKeyGenDet η B s a e_pk) u e₀ e₁ m_q i).phase (s i) =
      (η : ZMod (B.q i)) • (e_pk i * u i + e₁ i - e₀ i * s i) + m_q i :=
  phase_encryptDet_keyGenDet η (s i) (a i) (e_pk i) (u i) (e₀ i) (e₁ i) (m_q i)

/-- Limbwise phase identity and integer `pkNoiseBound` bound for integer secret/errors/plaintext
encrypted under `rnsKeyGenDet` and `rnsEncryptDet`. -/
theorem rnsEncryptDet_phase_int_and_noise_le {k d η B_s B_e B_u B_e' : ℕ} (B : RNSBasis k)
    (s e_pk u e₀ e₁ m_int : Negacyclic ℤ d) (a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (hs : ∀ r, |s.coeffs r| ≤ (B_s : ℤ)) (he : ∀ r, |e_pk.coeffs r| ≤ (B_e : ℤ))
    (hu : ∀ r, |u.coeffs r| ≤ (B_u : ℤ)) (he₀ : ∀ r, |e₀.coeffs r| ≤ (B_e' : ℤ))
    (he₁ : ∀ r, |e₁.coeffs r| ≤ (B_e' : ℤ)) :
    let v : Negacyclic ℤ d := e_pk * u + e₁ - e₀ * s
    (∀ i : Fin k,
      (rnsEncryptDet η B (rnsKeyGenDet η B (fun _ => castPoly s) a (fun _ => castPoly e_pk))
        (fun _ => castPoly u) (fun _ => castPoly e₀) (fun _ => castPoly e₁)
        (fun _ => castPoly m_int) i).phase (castPoly s) =
      castPoly (m_int + (η : ℤ) • v)) ∧
    ∀ r : Fin d, |v.coeffs r| ≤ (pkNoiseBound d B_s B_e B_u B_e' : ℤ) := by
  refine ⟨fun i => ?_, abs_pkNoise_le hs he hu he₀ he₁⟩
  dsimp only [rnsEncryptDet, rnsKeyGenDet]
  rw [phase_encryptDet_keyGenDet, map_add, add_comm, BGV.castPoly_smul_nat]
  simp only [map_sub, map_add, map_mul]

/-! ### 2. Word-Level RNS Encoding, Phase Extraction, Decryption, and `IND-CPA` Security -/

/-- Framed word encoding of an RNS ciphertext `(maskLimbs, bodyLimbs)`: each component is an
`encPolyVecResidues` (`List (List ℕ)`) storing one length-`d` canonical residue list per modulus
in `qs`, ordered to match `rnsEncodePoly` and `rnsDecodePoly`. -/
abbrev encRNSCiphertext : (List (List ℕ) × List (List ℕ)) ↪ List Bool :=
  encProd encPolyVecResidues encPolyVecResidues

/-- Convert a single-modulus `encodeCiphertext` word of degree `d` modulo `qs.prod` into an
`encRNSCiphertext` word over the RNS basis `qs`. -/
@[expose] def rnsEncodeCtWord (d : ℕ) (qs : List ℕ) (ct : List Bool) : List Bool :=
  let key := decodeRLWEBatchResidues 1 d ct
  let Q := qs.prod
  encRNSCiphertext
    (rnsEncodePoly qs (padResidues d Q (key.1.headD [])),
      rnsEncodePoly qs (padResidues d Q (key.2.headD [])))

/-- Convert an `encRNSCiphertext` word over the RNS basis `qs` back to a single-modulus
`encodeCiphertext` word of degree `d` modulo `qs.prod`. -/
@[expose] def rnsDecodeCtWord (d : ℕ) (qs : List ℕ) (rct : List Bool) : List Bool :=
  let limbs := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.list (Decoder.list Decoder.nat))).decode rct
  ctWord d qs.prod (rnsDecodePoly d qs limbs.1) (rnsDecodePoly d qs limbs.2)

/-- Convert a single-modulus secret-key residue word (`encList encNat`) of degree `d` modulo
`qs.prod` into an RNS limb word (`encPolyVecResidues`) over `qs`. -/
@[expose] def rnsEncodeSkWord (d : ℕ) (qs : List ℕ) (sk : List Bool) : List Bool :=
  encPolyVecResidues
    (rnsEncodePoly qs (padResidues d qs.prod ((Decoder.list Decoder.nat).decode sk)))

/-- Convert an RNS secret-key limb word (`encPolyVecResidues`) over `qs` back to a single-modulus
secret-key residue word (`encList encNat`) of degree `d` modulo `qs.prod`. -/
@[expose] def rnsDecodeSkWord (d : ℕ) (qs : List ℕ) (rsk : List Bool) : List Bool :=
  encList encNat (rnsDecodePoly d qs ((Decoder.list (Decoder.list Decoder.nat)).decode rsk))

private theorem list_prod_ofFn_eq_Q {k : ℕ} (B : RNSBasis k) : (List.ofFn B.q).prod = B.Q := by
  rw [List.prod_ofFn]
  rfl

/-- `rnsEncodeCtWord` maps `encodeCiphertext ct` to the limbwise `polyResidues` of
`rnsPolyEquiv B d`. -/
theorem rnsEncodeCtWord_eq {k d : ℕ} (B : RNSBasis k) (ct : Ciphertext d B.Q) :
    rnsEncodeCtWord d (List.ofFn B.q) (encodeCiphertext ct) =
      encRNSCiphertext
        (List.ofFn fun i => polyResidues (rnsPolyEquiv B d ct.mask i).coeffs,
          List.ofFn fun i => polyResidues (rnsPolyEquiv B d ct.body i).coeffs) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  unfold rnsEncodeCtWord
  simp only [decode_encodeCiphertext, List.headD_cons, list_prod_ofFn_eq_Q,
    padResidues_eq_polyResidues, decodePolyResidues_polyResidues, rnsEncodePoly_eq]

/-- `rnsDecodeCtWord` maps limbwise `polyResidues` of an RNS ciphertext back to the
`encodeCiphertext` word of its CRT reconstruction modulo `B.Q`. -/
theorem rnsDecodeCtWord_eq {k d : ℕ} (B : RNSBasis k) (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsDecodeCtWord d (List.ofFn B.q)
      (encRNSCiphertext
        (List.ofFn fun i => polyResidues (rct i).mask.coeffs,
          List.ofFn fun i => polyResidues (rct i).body.coeffs)) =
      encodeCiphertext
        ⟨(rnsPolyEquiv B d).symm fun i => (rct i).mask,
          (rnsPolyEquiv B d).symm fun i => (rct i).body⟩ := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  unfold rnsDecodeCtWord encRNSCiphertext
  simp only [Decoder.decode_enc, list_prod_ofFn_eq_Q, rnsDecodePoly_eq]
  exact ctWord_eq
    ⟨(rnsPolyEquiv B d).symm fun i => (rct i).mask,
      (rnsPolyEquiv B d).symm fun i => (rct i).body⟩

/-- Round-trip: `rnsDecodeCtWord` inverts `rnsEncodeCtWord` on every `encodeCiphertext ct`. -/
theorem rnsDecodeCtWord_rnsEncodeCtWord {k d : ℕ} (B : RNSBasis k) (ct : Ciphertext d B.Q) :
    rnsDecodeCtWord d (List.ofFn B.q) (rnsEncodeCtWord d (List.ofFn B.q) (encodeCiphertext ct)) =
      encodeCiphertext ct := by
  rw [rnsEncodeCtWord_eq,
    rnsDecodeCtWord_eq B (fun i => ⟨rnsPolyEquiv B d ct.mask i, rnsPolyEquiv B d ct.body i⟩)]
  simp only [RingEquiv.symm_apply_apply]

/-- `rnsEncodeSkWord` maps encoded secret residues to the limbwise `polyResidues` of
`rnsPolyEquiv B d (decodePolyResidues d B.Q sk)`. -/
theorem rnsEncodeSkWord_eq {k d : ℕ} (B : RNSBasis k) (sk : List ℕ) :
    rnsEncodeSkWord d (List.ofFn B.q) (encList encNat sk) =
      encPolyVecResidues
        (List.ofFn fun i =>
          polyResidues (rnsPolyEquiv B d (decodePolyResidues d B.Q sk) i).coeffs) := by
  unfold rnsEncodeSkWord
  simp only [Decoder.decode_enc, list_prod_ofFn_eq_Q, padResidues_eq_polyResidues, rnsEncodePoly_eq]

/-- `rnsDecodeSkWord` reconstructs encoded `coeffResidues` of the CRT-lifted secret polynomial. -/
theorem rnsDecodeSkWord_eq {k d : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    rnsDecodeSkWord d (List.ofFn B.q)
      (encPolyVecResidues (List.ofFn fun i => polyResidues (s i).coeffs)) =
      encList encNat (coeffResidues ((rnsPolyEquiv B d).symm s)) := by
  unfold rnsDecodeSkWord
  simp only [Decoder.decode_enc, rnsDecodePoly_eq, coeffResidues_eq_polyResidues]

/-- Round-trip: `rnsDecodeSkWord` inverts `rnsEncodeSkWord` on canonical secret residue words. -/
theorem rnsDecodeSkWord_rnsEncodeSkWord {k d : ℕ} (B : RNSBasis k) (s : Negacyclic (ZMod B.Q) d) :
    rnsDecodeSkWord d (List.ofFn B.q)
      (rnsEncodeSkWord d (List.ofFn B.q) (encList encNat (coeffResidues s))) =
      encList encNat (coeffResidues s) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  rw [rnsEncodeSkWord_eq, decodePolyResidues_coeffResidues, rnsDecodeSkWord_eq,
    RingEquiv.symm_apply_apply]

/-- Native limbwise RNS phase extraction: computes `b_i - a_i * s_i mod q_i` on each limb of `rsk`
and `rct` directly without reconstructing modulo `qs.prod`. -/
@[expose] def rnsPhaseWordResidues (d : ℕ) (qs : List ℕ) (rsk rct : List Bool) : List (List ℕ) :=
  let sLimbs := (Decoder.list (Decoder.list Decoder.nat)).decode rsk
  let cLimbs := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.list (Decoder.list Decoder.nat))).decode rct
  (qs.zip (sLimbs.zip (cLimbs.1.zip cLimbs.2))).map fun (q, s_i, a_i, b_i) =>
    subResidues q (padResidues d q b_i)
      (negacyclicMulResidues d q (padResidues d q a_i) (padResidues d q s_i))

/-- `rnsPhaseWordResidues` computes the limbwise `polyResidues` of `((rct i).phase (s i))`. -/
theorem rnsPhaseWordResidues_eq {k d : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsPhaseWordResidues d (List.ofFn B.q)
      (encPolyVecResidues (List.ofFn fun i => polyResidues (s i).coeffs))
      (encRNSCiphertext
        (List.ofFn fun i => polyResidues (rct i).mask.coeffs,
          List.ofFn fun i => polyResidues (rct i).body.coeffs)) =
      List.ofFn fun i => polyResidues ((rct i).phase (s i)).coeffs := by
  unfold rnsPhaseWordResidues encRNSCiphertext
  simp only [Decoder.decode_enc, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  dsimp only [Function.comp_apply]
  simp only [padResidues_eq_polyResidues, decodePolyResidues_polyResidues]
  change subResidues (B.q i) (polyResidues (rct i).body.coeffs)
    (negacyclicMulResidues d (B.q i) (List.ofFn fun j => ((rct i).mask.coeffs j).val)
      (List.ofFn fun j => ((s i).coeffs j).val)) = _
  rw [negacyclicMulResidues_ofFn (B.q_pos i)]
  change subResidues (B.q i) (polyResidues (rct i).body.coeffs) (polyResidues _) = _
  rw [subResidues_polyResidues]
  rfl

/-- Word-level RNS BFV decryption: reconstructs the secret key and ciphertext modulo `qs.prod` via
`rnsDecodeSkWord`/`rnsDecodeCtWord` and delegates to `bfvDecryptWord`. -/
def rnsBFVDecryptWord (d t : ℕ) (qs : List ℕ) (rsk rct : List Bool) : Option (List Bool) :=
  bfvDecryptWord d t qs.prod (rnsDecodeSkWord d qs rsk) (rnsDecodeCtWord d qs rct)

/-- Word-level RNS BGV decryption: reconstructs the secret key and ciphertext modulo `qs.prod` via
`rnsDecodeSkWord`/`rnsDecodeCtWord` and delegates to `bgvDecryptWord`. -/
def rnsBGVDecryptWord (d t : ℕ) (qs : List ℕ) (rsk rct : List Bool) : Option (List Bool) :=
  bgvDecryptWord d t qs.prod (rnsDecodeSkWord d qs rsk) (rnsDecodeCtWord d qs rct)

/-- `rnsBFVDecryptWord` agrees with `some` of `BFV.decrypt` on the CRT-reconstructed key and
ciphertext. -/
theorem rnsBFVDecryptWord_eq {k d t : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsBFVDecryptWord d t (List.ofFn B.q)
      (encPolyVecResidues (List.ofFn fun i => polyResidues (s i).coeffs))
      (encRNSCiphertext
        (List.ofFn fun i => polyResidues (rct i).mask.coeffs,
          List.ofFn fun i => polyResidues (rct i).body.coeffs)) =
      some (encList encNat (coeffResidues (BFV.decrypt t ((rnsPolyEquiv B d).symm s)
        ⟨(rnsPolyEquiv B d).symm fun i => (rct i).mask,
          (rnsPolyEquiv B d).symm fun i => (rct i).body⟩))) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  unfold rnsBFVDecryptWord
  rw [list_prod_ofFn_eq_Q, rnsDecodeSkWord_eq, rnsDecodeCtWord_eq]
  by_cases ht0 : t = 0
  · subst ht0
    rw [bfvDecryptWord_def, phaseWordResidues_eq _ (validMsgWord_coeffResidues _), Option.map_some,
      coeffResidues_eq_polyResidues, polyResidues, polyResidues]
    congr 2
    simp only [List.map_ofFn, Function.comp_def, ZMod.modulusSwitchResidue, Nat.cast_zero,
      mul_zero, zero_mul, zero_add, Int.emod_zero, BFV.decrypt, ZMod.modulusSwitch,
      coeffResidues_eq_polyResidues, polyResidues, zero_div, round_zero, Int.cast_zero,
      ZMod.val_zero]
    refine congrArg List.ofFn (funext fun _ => ?_)
    have hdiv : (B.Q : ℤ) / (2 * (B.Q : ℤ)) = 0 :=
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg B.Q) (by linarith [B.Q_pos])
    simp [hdiv]
  · have : NeZero t := ⟨ht0⟩
    rw [bfvDecryptWord_eq _ (validMsgWord_coeffResidues _), decodePolyResidues_coeffResidues]

/-- `rnsBGVDecryptWord` agrees with `some` of `BGV.decrypt` on the CRT-reconstructed key and
ciphertext. -/
theorem rnsBGVDecryptWord_eq {k d t : ℕ} [NeZero t] (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsBGVDecryptWord d t (List.ofFn B.q)
      (encPolyVecResidues (List.ofFn fun i => polyResidues (s i).coeffs))
      (encRNSCiphertext
        (List.ofFn fun i => polyResidues (rct i).mask.coeffs,
          List.ofFn fun i => polyResidues (rct i).body.coeffs)) =
      some (encList encNat (coeffResidues (BGV.decrypt t ((rnsPolyEquiv B d).symm s)
        ⟨(rnsPolyEquiv B d).symm fun i => (rct i).mask,
          (rnsPolyEquiv B d).symm fun i => (rct i).body⟩))) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  unfold rnsBGVDecryptWord
  rw [list_prod_ofFn_eq_Q, rnsDecodeSkWord_eq, rnsDecodeCtWord_eq,
    bgvDecryptWord_eq _ (validMsgWord_coeffResidues _), decodePolyResidues_coeffResidues]

/-- `rnsEncodeCtWord` is computable in uniform polynomial time for unary `d` and binary `qs`. -/
theorem computableInPolyTime_rnsEncodeCtWord {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ} {ct : α → List Bool}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encBits) :
    ComputableInPolyTime (fun x => rnsEncodeCtWord (d x) (qs x) (ct x)) enc encBits := by
  have _ := ComputableInPolyTime.binary_prod
  realize_ppt [rnsEncodeCtWord, encRNSCiphertext]

/-- `rnsDecodeCtWord` is computable in uniform polynomial time for unary `d` and binary `qs`. -/
theorem computableInPolyTime_rnsDecodeCtWord {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ} {rct : α → List Bool}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hrct : ComputableInPolyTime rct enc encBits) :
    ComputableInPolyTime (fun x => rnsDecodeCtWord (d x) (qs x) (rct x)) enc encBits := by
  have _ := ComputableInPolyTime.binary_prod
  realize_ppt [rnsDecodeCtWord, ctWord]

/-- `rnsEncodeSkWord` is computable in uniform polynomial time for unary `d` and binary `qs`. -/
theorem computableInPolyTime_rnsEncodeSkWord {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ} {sk : α → List Bool}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hsk : ComputableInPolyTime sk enc encBits) :
    ComputableInPolyTime (fun x => rnsEncodeSkWord (d x) (qs x) (sk x)) enc encBits := by
  have _ := ComputableInPolyTime.binary_prod
  realize_ppt [rnsEncodeSkWord]

/-- `rnsDecodeSkWord` is computable in uniform polynomial time for unary `d` and binary `qs`. -/
theorem computableInPolyTime_rnsDecodeSkWord {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ} {rsk : α → List Bool}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hrsk : ComputableInPolyTime rsk enc encBits) :
    ComputableInPolyTime (fun x => rnsDecodeSkWord (d x) (qs x) (rsk x)) enc encBits := by
  realize_ppt [rnsDecodeSkWord]

/-- `rnsPhaseWordResidues` is computable in uniform polynomial time for unary `d` and binary
`qs`. -/
theorem computableInPolyTime_rnsPhaseWordResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ} {rsk rct : α → List Bool}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hrsk : ComputableInPolyTime rsk enc encBits)
    (hrct : ComputableInPolyTime rct enc encBits) :
    ComputableInPolyTime (fun x => rnsPhaseWordResidues (d x) (qs x) (rsk x) (rct x))
      enc encPolyVecResidues := by
  realize_ppt [rnsPhaseWordResidues]

private theorem computableInPolyTime_rnsDecryptPrep {d : ℕ → ℕ} {qs : ℕ → List ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hqs : ComputableInPolyTime qs encUnary (encList encNat)) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      (p.1, rnsDecodeSkWord (d p.1) (qs p.1) p.2.1, rnsDecodeCtWord (d p.1) (qs p.1) p.2.2))
      (encKeyedInput encBits) (encKeyedInput encBits) := by
  have _ := fun {α : Type} {enc : α ↪ List Bool} =>
    @computableInPolyTime_rnsDecodeSkWord α enc
  have _ := fun {α : Type} {enc : α ↪ List Bool} =>
    @computableInPolyTime_rnsDecodeCtWord α enc
  realize_ppt

/-- `rnsBFVDecryptWord` is computable in uniform polynomial time for unary `d` and binary `t`,
`qs`, returning `encOption encBits`. -/
theorem computableInPolyTime_rnsBFVDecryptWord {d t : ℕ → ℕ} {qs : ℕ → List ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hqs : ComputableInPolyTime qs encUnary (encList encNat)) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      rnsBFVDecryptWord (d p.1) (t p.1) (qs p.1) p.2.1 p.2.2)
      (encKeyedInput encBits) (encOption encBits) :=
  ((computableInPolyTime_bfvDecryptWord hd ht (ComputableInPolyTime.binary_prod.comp hqs)).comp
    (computableInPolyTime_rnsDecryptPrep hd hqs)).of_enc_eq fun _ => rfl

/-- `rnsBGVDecryptWord` is computable in uniform polynomial time for unary `d` and binary `t`,
`qs`, returning `encOption encBits`. -/
theorem computableInPolyTime_rnsBGVDecryptWord {d t : ℕ → ℕ} {qs : ℕ → List ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hqs : ComputableInPolyTime qs encUnary (encList encNat)) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      rnsBGVDecryptWord (d p.1) (t p.1) (qs p.1) p.2.1 p.2.2)
      (encKeyedInput encBits) (encOption encBits) :=
  ((computableInPolyTime_bgvDecryptWord hd ht (ComputableInPolyTime.binary_prod.comp hqs)).comp
    (computableInPolyTime_rnsDecryptPrep hd hqs)).of_enc_eq fun _ => rfl

/-- Word-level RNS public-key generation over a `PublicKey.Family`: runs `F.keyGen κ` and
converts the public key and secret key into RNS limb words via `rnsEncodeCtWord` and
`rnsEncodeSkWord`. -/
noncomputable def rnsKeyGenWord (F : Family) (qs : ℕ → List ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let (pk, sk) ← F.keyGen κ
  return (rnsEncodeCtWord (F.d κ) (qs κ) pk, rnsEncodeSkWord (F.d κ) (qs κ) sk)

/-- Word-level RNS public-key encryption over a `PublicKey.Family`: decodes the RNS public key
via `rnsDecodeCtWord`, runs `F.encrypt κ`, and encodes the resulting ciphertext via
`rnsEncodeCtWord`. -/
noncomputable def rnsEncryptWord (F : Family) (qs : ℕ → List ℕ) (κ : ℕ) (rpk msg : List Bool) :
    ProbComp (List Bool) := do
  let ct ← F.encrypt κ (rnsDecodeCtWord (F.d κ) (qs κ) rpk) msg
  return rnsEncodeCtWord (F.d κ) (qs κ) ct

/-- Exact `ProbComp.eval` characterization of `rnsKeyGenWord`. -/
theorem eval_rnsKeyGenWord (F : Family) (qs : ℕ → List ℕ) (κ : ℕ) :
    ProbComp.eval (rnsKeyGenWord F qs κ) =
      (ProbComp.eval (F.keyGen κ)).map fun p =>
        (rnsEncodeCtWord (F.d κ) (qs κ) p.1, rnsEncodeSkWord (F.d κ) (qs κ) p.2) := by
  simp [rnsKeyGenWord, pmf_norm, PMF.map]

/-- Exact `ProbComp.eval` characterization of `rnsEncryptWord`. -/
theorem eval_rnsEncryptWord (F : Family) (qs : ℕ → List ℕ) (κ : ℕ) (rpk msg : List Bool) :
    ProbComp.eval (rnsEncryptWord F qs κ rpk msg) =
      (ProbComp.eval (F.encrypt κ (rnsDecodeCtWord (F.d κ) (qs κ) rpk) msg)).map
        (rnsEncodeCtWord (F.d κ) (qs κ)) := by
  simp [rnsEncryptWord, pmf_norm, PMF.map]

/-- `rnsKeyGenWord` is uniform strict PPT when `F.keyGen` is uniform strict PPT and `F.d` (unary)
and `qs` (binary) are polynomial-time. -/
theorem isPPTOn_rnsKeyGenWord {F : Family} {qs : ℕ → List ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hqs : ComputableInPolyTime qs encUnary (encList encNat))
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (rnsKeyGenWord F qs) := by
  have hkg := Family.isPPTOn_keyGen hd hq hη hS hEPk
  have _ := fun {α : Type} {enc : α ↪ List Bool} =>
    @computableInPolyTime_rnsEncodeCtWord α enc
  have _ := fun {α : Type} {enc : α ↪ List Bool} =>
    @computableInPolyTime_rnsEncodeSkWord α enc
  realize_ppt [rnsKeyGenWord]

/-- `rnsEncryptWord` is uniform strict PPT when `F.encrypt` is uniform strict PPT and `F.d` (unary)
and `qs` (binary) are polynomial-time. -/
theorem isPPTOn_rnsEncryptWord {F : Family} {qs : ℕ → List ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hqs : ComputableInPolyTime qs encUnary (encList encNat))
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, rpk, msg⟩ => rnsEncryptWord F qs κ rpk msg) := by
  have henc := Family.isPPTOn_encrypt hd hq hη hU hE0 hE1
  have _ := fun {α : Type} {enc : α ↪ List Bool} =>
    @computableInPolyTime_rnsDecodeCtWord α enc
  have _ := fun {α : Type} {enc : α ↪ List Bool} =>
    @computableInPolyTime_rnsEncodeCtWord α enc
  realize_ppt [rnsEncryptWord]

private theorem rnsDecodeCtWord_rnsEncodeCtWord_of_eq {k d q : ℕ} (B : RNSBasis k)
    (qs : List ℕ) (hqs_eq : qs = List.ofFn B.q) (hQ_eq : q = B.Q) (ct : Ciphertext d q) :
    rnsDecodeCtWord d qs (rnsEncodeCtWord d qs (encodeCiphertext ct)) = encodeCiphertext ct := by
  subst hQ_eq
  rw [hqs_eq]
  exact rnsDecodeCtWord_rnsEncodeCtWord B ct

private theorem rns_game_eq_base (F : Family) {k : ℕ → ℕ} (B : ∀ κ, RNSBasis (k κ))
    (qs : ℕ → List ℕ) (hqs_eq : ∀ κ, qs κ = List.ofFn (B κ).q) (hQ_eq : ∀ κ, F.q κ = (B κ).Q)
    (adversary : Encryption.AdversaryOf (List Bool)) (bit : Bool) (κ : ℕ) :
    let liftAdv : Encryption.AdversaryOf (List Bool) :=
      { choose := fun κ pk => adversary.choose κ (rnsEncodeCtWord (F.d κ) (qs κ) pk)
        guess := fun κ st ct => adversary.guess κ st (rnsEncodeCtWord (F.d κ) (qs κ) ct) }
    ProbComp.eval (Encryption.gameOn F.validMessages (rnsKeyGenWord F qs) (rnsEncryptWord F qs)
        adversary bit κ) =
      ProbComp.eval (Encryption.gameOn F.validMessages F.keyGen F.encrypt liftAdv bit κ) := by
  intro liftAdv
  rw [Encryption.eval_gameOn_eq_publicKeyGameOn, Encryption.eval_gameOn_eq_publicKeyGameOn]
  unfold Encryption.publicKeyGameOn
  simp only [eval_rnsKeyGenWord, eval_rnsEncryptWord, Family.eval_keyGen, Family.validMessages,
    liftAdv, pmf_norm, Function.comp_def]
  refine congrArg _ (funext fun aL => congrArg _ (funext fun s => congrArg _ (funext fun e => ?_)))
  refine congrArg _ (funext fun ch => ?_)
  by_cases hv : (validMsgWord (F.d κ) (F.q κ) ch.msg₀ &&
      validMsgWord (F.d κ) (F.q κ) ch.msg₁) = true
  · simp only [hv, ↓reduceIte,
      rnsDecodeCtWord_rnsEncodeCtWord_of_eq (B κ) (qs κ) (hqs_eq κ) (hQ_eq κ)]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

private theorem eval_game_replaceEta_zero_deg (F : Family)
    (adv : Encryption.AdversaryOf (List Bool)) (bit : Bool) (κ : ℕ) :
    let F' : Family := { F with η := fun κ => if F.d κ = 0 then 1 else F.η κ }
    ProbComp.eval (Encryption.gameOn F'.validMessages F'.keyGen F'.encrypt adv bit κ) =
      ProbComp.eval (Encryption.gameOn F.validMessages F.keyGen F.encrypt adv bit κ) := by
  intro F'
  have hkg : ∀ s a e : Negacyclic (ZMod (F.q κ)) (F.d κ),
      keyGenDet (F'.η κ) s a e = keyGenDet (F.η κ) s a e := fun s a e => by
    by_cases h0 : F.d κ = 0
    · exact Ciphertext.ext rfl (Negacyclic.ext (funext fun i => (h0 ▸ i).elim0))
    · simp [F', h0]
  have henc : ∀ (pk : Ciphertext (F.d κ) (F.q κ)) (u e₀ e₁ m : Negacyclic (ZMod (F.q κ)) (F.d κ)),
      encryptDet (F'.η κ) pk u e₀ e₁ m = encryptDet (F.η κ) pk u e₀ e₁ m := fun pk u e₀ e₁ m => by
    by_cases h0 : F.d κ = 0
    · exact Ciphertext.ext (Negacyclic.ext (funext fun i => (h0 ▸ i).elim0))
        (Negacyclic.ext (funext fun i => (h0 ▸ i).elim0))
    · simp [F', h0]
  rw [Encryption.eval_gameOn_eq_publicKeyGameOn, Encryption.eval_gameOn_eq_publicKeyGameOn]
  unfold Encryption.publicKeyGameOn
  rw [show (ProbComp.eval (F'.keyGen κ)).map Prod.fst =
      (ProbComp.eval (F.keyGen κ)).map Prod.fst by
    simp only [Family.eval_keyGen, pmf_norm, F', hkg]]
  simp only [Family.eval_keyGen, pmf_norm]
  refine congrArg _ (funext fun aL => congrArg _ (funext fun s => congrArg _ (funext fun e =>
    congrArg _ (funext fun ch => ?_))))
  by_cases hv : (validMsgWord (F.d κ) (F.q κ) ch.msg₀ &&
      validMsgWord (F.d κ) (F.q κ) ch.msg₁) = true
  · have hmsg : validMsgWord (F.d κ) (F.q κ) (if bit then ch.msg₁ else ch.msg₀) = true := by
      cases bit <;> simp [(Bool.and_eq_true _ _).mp hv]
    simp only [Family.validMessages, F', hv, ↓reduceIte, F'.eval_encrypt κ _ _ hmsg,
      F.eval_encrypt κ _ _ hmsg, pmf_norm, henc]
  · simp only [Family.validMessages, F', hv, Bool.false_eq_true, ↓reduceIte]

/-- **Chosen-message security of word-level RNS public-key encryption**: `(rnsKeyGenWord F qs,
rnsEncryptWord F qs)` satisfies `Encryption.INDCPAOn F.validMessages` against uniform strict PPT
adversaries under the two standard rank-1 `DecisionModuleLWEWith` premises at the composite modulus
`B.Q = ∏ i, B.q i`, with coprimality guarded on `F.d κ ≠ 0`. -/
theorem rnsPK_indCPAOn_of_decisionModuleLWEWith {F : Family} {k : ℕ → ℕ}
    (B : ∀ κ, RNSBasis (k κ)) (qs : ℕ → List ℕ)
    (hqs_eq : ∀ κ, qs κ = List.ofFn (B κ).q)
    (hQ_eq : ∀ κ, F.q κ = (B κ).Q)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hqs : ComputableInPolyTime qs encUnary (encList encNat))
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, F.d κ ≠ 0 → Nat.Coprime (F.η κ) (B κ).Q)
    (hpk : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn F.validMessages encBits (rnsKeyGenWord F qs) (rnsEncryptWord F qs) := by
  let F' : Family := { F with η := fun κ => if F.d κ = 0 then 1 else F.η κ }
  have hq : ComputableInPolyTime F.q encUnary encNat :=
    (ComputableInPolyTime.binary_prod.comp hqs).of_enc_eq fun κ => by
      simp [hQ_eq κ, hqs_eq κ, list_prod_ofFn_eq_Q]
  have hη' : ComputableInPolyTime F'.η encUnary encNat := by realize_ppt [F']
  have hcop' : ∀ κ, Nat.Coprime (F'.η κ) (F'.q κ) := fun κ => by
    by_cases h0 : F.d κ = 0
    · simp [F', h0]
    · simpa [F', h0, hQ_eq κ] using hcop κ h0
  have hbase : Encryption.INDCPAOn F.validMessages encBits F.keyGen F.encrypt := fun adv hadv => by
    have h := Family.indCPAOn_of_decisionModuleLWEWith (F := F') hd hq hη' hU hE0 hE1 hcop' hpk
      henc adv hadv
    have heq (b : Bool) (n : ℕ) :
        ProbComp.eval (Encryption.gameOn F'.validMessages F'.keyGen F'.encrypt adv b n) =
        ProbComp.eval (Encryption.gameOn F.validMessages F.keyGen F.encrypt adv b n) :=
      eval_game_replaceEta_zero_deg F adv b n
    simpa only [heq] using h
  intro adversary hadversary
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_rnsEncodeCtWord α enc
  let liftAdv : Encryption.AdversaryOf (List Bool) :=
    { choose := fun κ pk => adversary.choose κ (rnsEncodeCtWord (F.d κ) (qs κ) pk)
      guess := fun κ st ct => adversary.guess κ st (rnsEncodeCtWord (F.d κ) (qs κ) ct) }
  have hprepC : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.1, rnsEncodeCtWord (F.d p.1) (qs p.1) p.2))
      (encProd encUnary encBits) (encProd encUnary encBits) := by realize_ppt
  have hprepG : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (p.1, p.2.1, rnsEncodeCtWord (F.d p.1) (qs p.1) p.2.2))
      (encKeyedInput encBits) (encKeyedInput encBits) := by realize_ppt
  have hlift : liftAdv.IsPPT encBits :=
    { choose := hadversary.choose.on.preprocess hprepC
      guess := hadversary.guess.preprocess hprepG }
  simpa only [fun κ => rns_game_eq_base F B qs hqs_eq hQ_eq adversary false κ,
    fun κ => rns_game_eq_base F B qs hqs_eq hQ_eq adversary true κ] using hbase liftAdv hlift

/-! ### 3. Fresh RNS Public-Key Decryption Correctness and Failure Bounds -/

/-- **BGV RNS public-key decryption correctness** (`η = t`): encrypting `centerLiftPoly m` under
`rnsKeyGenDet t` and `rnsEncryptDet t` decrypts via `BGV.rnsDecrypt` to `m` whenever
`2 * (t / 2 + t * pkNoiseBound) < B.Q` (or directly when `t = B.Q`). Noise bounds are guarded on
`t ≠ 1 → d ≠ 0 → (t : ZMod B.Q) ≠ 0 →`, and `hQ` is guarded on `t ≠ 1 → d ≠ 0 → t ≠ B.Q →`. -/
theorem rnsPK_bgv_decrypt_eq {k d t B_s B_e B_u B_e' : ℕ} [NeZero t] (B : RNSBasis k)
    (s e_pk u e₀ e₁ : Negacyclic ℤ d) (a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (m : Negacyclic (ZMod t) d)
    (hs : t ≠ 1 → d ≠ 0 → (t : ZMod B.Q) ≠ 0 → ∀ r, |s.coeffs r| ≤ (B_s : ℤ))
    (he : t ≠ 1 → d ≠ 0 → (t : ZMod B.Q) ≠ 0 → ∀ r, |e_pk.coeffs r| ≤ (B_e : ℤ))
    (hu : t ≠ 1 → d ≠ 0 → (t : ZMod B.Q) ≠ 0 → ∀ r, |u.coeffs r| ≤ (B_u : ℤ))
    (he₀ : t ≠ 1 → d ≠ 0 → (t : ZMod B.Q) ≠ 0 → ∀ r, |e₀.coeffs r| ≤ (B_e' : ℤ))
    (he₁ : t ≠ 1 → d ≠ 0 → (t : ZMod B.Q) ≠ 0 → ∀ r, |e₁.coeffs r| ≤ (B_e' : ℤ))
    (hQ : t ≠ 1 → d ≠ 0 → t ≠ B.Q → 2 * (t / 2 + t * pkNoiseBound d B_s B_e B_u B_e') < B.Q) :
    BGV.rnsDecrypt t B (fun _ => castPoly s)
      (rnsEncryptDet t B (rnsKeyGenDet t B (fun _ => castPoly s) a (fun _ => castPoly e_pk))
        (fun _ => castPoly u) (fun _ => castPoly e₀) (fun _ => castPoly e₁)
        (fun _ => castPoly (centerLiftPoly m))) = m := by
  by_cases ht1 : t = 1
  · subst ht1
    exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
  by_cases hd0 : d = 0
  · subst hd0
    exact Negacyclic.ext (funext fun i => i.elim0)
  by_cases htq : (t : ZMod B.Q) = 0
  · by_cases hteq : t = B.Q
    · subst hteq
      rw [BGV.rnsDecrypt_eq, rnsPolyEquiv_symm_eq_castPoly B _ (centerLiftPoly m) (fun i => by
        dsimp only [rnsEncryptDet, rnsKeyGenDet]
        have hti : (B.Q : ZMod (B.q i)) = 0 :=
          (ZMod.natCast_eq_zero_iff B.Q (B.q i)).mpr (B.q_dvd_Q i)
        rw [phase_encryptDet_keyGenDet, hti, zero_smul, zero_add])]
      ext r
      have : NeZero B.Q := ⟨B.Q_ne_zero⟩
      simp only [BGV.decrypt, Ciphertext.phase, mul_zero, sub_zero, coeffs_mapPoly,
        Int.coe_castRingHom, coeffs_centerLiftPoly, ZMod.coe_valMinAbs]
    · have hdvd : B.Q ∣ t := (ZMod.natCast_eq_zero_iff t B.Q).mp htq
      obtain ⟨c, hc⟩ := hdvd
      have hc2 : 2 ≤ c := by
        have hpos : 0 < c := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hc
          exact NeZero.ne t hc
        have hne1 : c ≠ 1 := fun h1 => hteq (by rw [hc, h1, mul_one])
        omega
      have hle : 2 * B.Q ≤ t := by nlinarith [hc, hc2]
      have hbad := hQ ht1 hd0 hteq
      omega
  obtain ⟨hph, hv⟩ := rnsEncryptDet_phase_int_and_noise_le (η := t) B s e_pk u e₀ e₁
    (centerLiftPoly m) a (hs ht1 hd0 htq) (he ht1 hd0 htq) (hu ht1 hd0 htq)
    (he₀ ht1 hd0 htq) (he₁ ht1 hd0 htq)
  let v := e_pk * u + e₁ - e₀ * s
  have htQ : t ≠ B.Q := fun h => htq (by rw [h, ZMod.natCast_self])
  refine BGV.rnsDecrypt_correct B (fun _ => castPoly s) _ (centerLiftPoly m + (t : ℤ) • v) m
    hph (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]) (fun r => ?_)
    (hQ ht1 hd0 htQ)
  have h1 := abs_centerLiftPoly_le m r
  have h2 := BGV.abs_natSmul_coeffs_le (t := t) (hv) r
  have htri := abs_add_le ((centerLiftPoly m).coeffs r) (((t : ℤ) • v).coeffs r)
  simp only [coeffs_add, Pi.add_apply, Nat.cast_add]
  linarith

/-- **BFV RNS public-key decryption correctness** (`η = 1`): encrypting `Δ • plainLift m` under
`rnsKeyGenDet 1` and `rnsEncryptDet 1` decrypts via dyadic `BFV.rnsDecrypt` to `m`. All precision,
noise, and budget hypotheses are guarded on `t ≠ 1 → d ≠ 0 →`. -/
theorem rnsPK_bfv_decrypt_eq {k d t prec B_s B_e B_u B_e' : ℕ} [NeZero t] {ε : ℚ}
    (B : RNSBasis k) (s e_pk u e₀ e₁ : Negacyclic ℤ d)
    (a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (m : Negacyclic (ZMod t) d)
    (hprec : t ≠ 1 → d ≠ 0 → (k : ℚ) * t / 2 ^ prec < ε)
    (hs : t ≠ 1 → d ≠ 0 → ∀ r, |s.coeffs r| ≤ (B_s : ℤ))
    (he : t ≠ 1 → d ≠ 0 → ∀ r, |e_pk.coeffs r| ≤ (B_e : ℤ))
    (hu : t ≠ 1 → d ≠ 0 → ∀ r, |u.coeffs r| ≤ (B_u : ℤ))
    (he₀ : t ≠ 1 → d ≠ 0 → ∀ r, |e₀.coeffs r| ≤ (B_e' : ℤ))
    (he₁ : t ≠ 1 → d ≠ 0 → ∀ r, |e₁.coeffs r| ≤ (B_e' : ℤ))
    (hQ : t ≠ 1 → d ≠ 0 →
      2 * ((t : ℚ) * pkNoiseBound d B_s B_e B_u B_e' + ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) <
        (1 - 2 * ε) * B.Q) :
    BFV.rnsDecrypt B t prec (fun _ => castPoly s)
      (rnsEncryptDet 1 B (rnsKeyGenDet 1 B (fun _ => castPoly s) a (fun _ => castPoly e_pk))
        (fun _ => castPoly u) (fun _ => castPoly e₀) (fun _ => castPoly e₁)
        (fun _ => castPoly ((BFV.delta B.Q t : ℤ) • BFV.plainLift m))) = m := by
  by_cases ht1 : t = 1
  · subst ht1
    exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
  by_cases hd0 : d = 0
  · subst hd0
    exact Negacyclic.ext (funext fun i => i.elim0)
  obtain ⟨hph, hv⟩ := rnsEncryptDet_phase_int_and_noise_le (η := 1) B s e_pk u e₀ e₁
    ((BFV.delta B.Q t : ℤ) • BFV.plainLift m) a
    (hs ht1 hd0) (he ht1 hd0) (hu ht1 hd0) (he₀ ht1 hd0) (he₁ ht1 hd0)
  refine BFV.rnsDecrypt_eq (hprec ht1 hd0) (fun _ => castPoly s) _ m (e_pk * u + e₁ - e₀ * s)
    (fun i => by simpa only [Nat.cast_one, one_smul] using hph i) fun r => ?_
  have hvr : |((e_pk * u + e₁ - e₀ * s).coeffs r : ℚ)| ≤
      (pkNoiseBound d B_s B_e B_u B_e' : ℚ) := by
    rw [← Int.cast_abs]
    exact_mod_cast hv r
  have ht_nn : (0 : ℚ) ≤ t := Nat.cast_nonneg t
  linarith [mul_le_mul_of_nonneg_left hvr ht_nn, hQ ht1 hd0]

/-- **CKKS RNS public-key approximate decryption error bound** (`η = 1`): encrypting `castPoly m`
under `rnsKeyGenDet 1` and `rnsEncryptDet 1` decrypts via `CKKS.rnsDecrypt` within
`(E_m + d * pkNoiseBound) / Δ` of `z j`. -/
theorem rnsPK_ckks_decrypt_error_le {k d B_m B_s B_e B_u B_e' : ℕ} (hd : d ≠ 0) {Δ E_m : ℝ}
    (hΔ : 0 < Δ) (B : RNSBasis k) (s e_pk u e₀ e₁ m_poly : Negacyclic ℤ d)
    (a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (z : Fin (d / 2) → ℂ)
    (hm_bd : ∀ r : Fin d, |m_poly.coeffs r| ≤ (B_m : ℤ))
    (j : Fin (d / 2))
    (hm_err : ‖CKKS.embedInt hd m_poly j - (Δ : ℂ) * z j‖ ≤ E_m)
    (hs : ∀ r, |s.coeffs r| ≤ (B_s : ℤ)) (he : ∀ r, |e_pk.coeffs r| ≤ (B_e : ℤ))
    (hu : ∀ r, |u.coeffs r| ≤ (B_u : ℤ)) (he₀ : ∀ r, |e₀.coeffs r| ≤ (B_e' : ℤ))
    (he₁ : ∀ r, |e₁.coeffs r| ≤ (B_e' : ℤ))
    (hQ : 2 * (B_m + pkNoiseBound d B_s B_e B_u B_e') < B.Q) :
    ‖CKKS.rnsDecrypt hd B Δ (fun _ => castPoly s)
        (rnsEncryptDet 1 B (rnsKeyGenDet 1 B (fun _ => castPoly s) a (fun _ => castPoly e_pk))
          (fun _ => castPoly u) (fun _ => castPoly e₀) (fun _ => castPoly e₁)
          (fun _ => castPoly m_poly)) j - z j‖ ≤
      (E_m + (d : ℝ) * (pkNoiseBound d B_s B_e B_u B_e' : ℝ)) / Δ := by
  let v := e_pk * u + e₁ - e₀ * s
  let z' : Fin (d / 2) → ℂ := fun j' =>
    if j' = j then z j else CKKS.embedInt hd (m_poly + v) j' / (Δ : ℂ)
  obtain ⟨hph, hv⟩ := rnsEncryptDet_phase_int_and_noise_le (η := 1) B s e_pk u e₀ e₁ m_poly a
    hs he hu he₀ he₁
  have hE_nn : 0 ≤ E_m := (norm_nonneg _).trans hm_err
  have hnowrap : ∀ r : Fin d, |((m_poly + v).coeffs r : ℝ)| < (B.Q : ℝ) / 2 := fun r => by
    have hqR : (2 : ℝ) * ((B_m : ℝ) + (pkNoiseBound d B_s B_e B_u B_e' : ℝ)) < (B.Q : ℝ) := by
      exact_mod_cast hQ
    have h1 : |(m_poly.coeffs r : ℝ)| ≤ (B_m : ℝ) := by
      rw [← Int.cast_abs]
      exact_mod_cast hm_bd r
    have h2 : |(v.coeffs r : ℝ)| ≤ (pkNoiseBound d B_s B_e B_u B_e' : ℝ) := by
      rw [← Int.cast_abs]
      exact_mod_cast hv r
    have htriR : |((m_poly + v).coeffs r : ℝ)| ≤ |(m_poly.coeffs r : ℝ)| + |(v.coeffs r : ℝ)| := by
      simp only [coeffs_add, Pi.add_apply, Int.cast_add]
      exact abs_add_le _ _
    linarith
  have herr : ∀ j' : Fin (d / 2),
      ‖CKKS.embedInt hd (m_poly + v) j' - (Δ : ℂ) * z' j'‖ ≤
        E_m + (d : ℝ) * (pkNoiseBound d B_s B_e B_u B_e' : ℝ) := fun j' => by
    by_cases hj : j' = j
    · subst hj
      simp only [z', ↓reduceIte, map_add, Pi.add_apply, add_sub_right_comm]
      exact (norm_add_le _ _).trans (add_le_add hm_err
        (CKKS.norm_embedInt_le hd v (B := (pkNoiseBound d B_s B_e B_u B_e' : ℝ))
          (fun r => by exact_mod_cast hv r) j'))
    · have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
      simp only [z', ite_eq_right hj, mul_div_cancel₀ _ hΔC, sub_self, norm_zero]
      positivity
  simpa only [z', ↓reduceIte] using
    CKKS.rnsDecrypt_approx_error_le hd B hΔ (fun _ => castPoly s) _ (m_poly + v) z'
      (fun i => by simpa only [Nat.cast_one, one_smul] using hph i) hnowrap herr j

/-- Fresh-encryption decryption-failure game for `(rnsKeyGenWord F qs, rnsEncryptWord F qs)` at
security parameter `κ`: returns `true` whenever `rdec rsk rct ≠ some expected` (so decryption
rejection `none` fails closed as an error). -/
@[expose] noncomputable def rnsPKDecryptErrorGame (F : Family) (qs : ℕ → List ℕ)
    (rdec : List Bool → List Bool → Option (List Bool)) (msg expected : List Bool) (κ : ℕ) : Game :=
  ProbComp.eval do
    let (rpk, rsk) ← rnsKeyGenWord F qs κ
    let rct ← rnsEncryptWord F qs κ rpk msg
    return decide (rdec rsk rct ≠ some expected)

private theorem rnsPKDecryptErrorGame_eq_of_dec (F : Family) {k : ℕ} (B : RNSBasis k)
    (qs : ℕ → List ℕ) (κ : ℕ) (hqs_eq : qs κ = List.ofFn B.q) (hQ_eq : F.q κ = B.Q)
    (rdec dec : List Bool → List Bool → Option (List Bool)) (msg expected : List Bool)
    (hmsg : validMsgWord (F.d κ) (F.q κ) msg = true)
    (hdec : ∀ s ∈ (ProbComp.eval (F.sampleS κ)).support, ∀ (ct : Ciphertext (F.d κ) (F.q κ)),
      rdec (rnsEncodeSkWord (F.d κ) (qs κ) (encList encNat s))
        (rnsEncodeCtWord (F.d κ) (qs κ) (encodeCiphertext ct)) =
      dec (encList encNat s) (encodeCiphertext ct)) :
    rnsPKDecryptErrorGame F qs rdec msg expected κ =
      pkDecryptErrorGame F dec msg expected κ := by
  simp only [rnsPKDecryptErrorGame, pkDecryptErrorGame, rnsKeyGenWord, rnsEncryptWord, pmf_norm,
    PMF.bind_bind, PMF.pure_bind, Family.eval_keyGen]
  refine congrArg _ (funext fun aL => PMF.ext fun b => ?_)
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun s => ?_
  by_cases hs : (ProbComp.eval (F.sampleS κ)) s = 0
  · simp [hs]
  · congr 1
    refine congrArg (fun p : PMF Bool => p b) (congrArg _ (funext fun e => ?_))
    rw [rnsDecodeCtWord_rnsEncodeCtWord_of_eq B (qs κ) hqs_eq hQ_eq]
    simp only [Family.eval_encrypt _ _ _ _ hmsg, pmf_norm,
      hdec s ((PMF.mem_support_iff _ _).mpr hs)]

private theorem rnsDecryptWord_roundTrip_t {k d q t : ℕ} (B : RNSBasis k)
    (qs : List ℕ) (hqs_eq : qs = List.ofFn B.q) (hQ_eq : q = B.Q) (s : List ℕ)
    (hs : validMsgWord d q (encList encNat s) = true) (ct : Ciphertext d q) :
    rnsBFVDecryptWord d t qs (rnsEncodeSkWord d qs (encList encNat s))
      (rnsEncodeCtWord d qs (encodeCiphertext ct)) =
      bfvDecryptWord d t q (encList encNat s) (encodeCiphertext ct) ∧
    rnsBGVDecryptWord d t qs (rnsEncodeSkWord d qs (encList encNat s))
      (rnsEncodeCtWord d qs (encodeCiphertext ct)) =
      bgvDecryptWord d t q (encList encNat s) (encodeCiphertext ct) := by
  subst hQ_eq
  rw [hqs_eq]
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  unfold rnsBFVDecryptWord rnsBGVDecryptWord
  rw [list_prod_ofFn_eq_Q, rnsEncodeSkWord_eq, rnsDecodeSkWord_eq,
    rnsDecodeCtWord_rnsEncodeCtWord, RingEquiv.symm_apply_apply]
  have hph : phaseWordResidues d B.Q
      (encList encNat (coeffResidues (decodePolyResidues d B.Q s))) (encodeCiphertext ct) =
      phaseWordResidues d B.Q (encList encNat s) (encodeCiphertext ct) := by
    rw [phaseWordResidues_eq _ (validMsgWord_coeffResidues _), phaseWordResidues_eq _ hs,
      decodePolyResidues_coeffResidues]
  refine ⟨?_, ?_⟩
  · simp only [bfvDecryptWord_def, hph]
  · simp only [bgvDecryptWord_def, hph]

/-- `rnsPKDecryptErrorGame` with `rnsBFVDecryptWord` equals `pkDecryptErrorGame` with
`bfvDecryptWord` identically on valid plaintext words and canonical secret-key samplers (`hs_valid`)
when `qs κ = List.ofFn B.q` and `F.q κ = B.Q`. -/
theorem rnsBFVDecryptErrorGame_eq (F : Family) {k : ℕ} (B : RNSBasis k) (qs : ℕ → List ℕ)
    (κ t : ℕ) (hqs_eq : qs κ = List.ofFn B.q) (hQ_eq : F.q κ = B.Q)
    (hs_valid : ∀ s ∈ (ProbComp.eval (F.sampleS κ)).support,
      validMsgWord (F.d κ) (F.q κ) (encList encNat s) = true)
    (msg expected : List Bool) (hmsg : validMsgWord (F.d κ) (F.q κ) msg = true) :
    rnsPKDecryptErrorGame F qs (rnsBFVDecryptWord (F.d κ) t (qs κ)) msg expected κ =
      pkDecryptErrorGame F (bfvDecryptWord (F.d κ) t (F.q κ)) msg expected κ :=
  rnsPKDecryptErrorGame_eq_of_dec F B qs κ hqs_eq hQ_eq _ _ msg expected hmsg fun s hs ct =>
    (rnsDecryptWord_roundTrip_t B (qs κ) hqs_eq hQ_eq s (hs_valid s hs) ct).1

/-- `rnsPKDecryptErrorGame` with `rnsBGVDecryptWord` equals `pkDecryptErrorGame` with
`bgvDecryptWord` identically on valid plaintext words and canonical secret-key samplers (`hs_valid`)
when `qs κ = List.ofFn B.q` and `F.q κ = B.Q`. -/
theorem rnsBGVDecryptErrorGame_eq (F : Family) {k : ℕ} (B : RNSBasis k) (qs : ℕ → List ℕ)
    (κ t : ℕ) (hqs_eq : qs κ = List.ofFn B.q) (hQ_eq : F.q κ = B.Q)
    (hs_valid : ∀ s ∈ (ProbComp.eval (F.sampleS κ)).support,
      validMsgWord (F.d κ) (F.q κ) (encList encNat s) = true)
    (msg expected : List Bool) (hmsg : validMsgWord (F.d κ) (F.q κ) msg = true) :
    rnsPKDecryptErrorGame F qs (rnsBGVDecryptWord (F.d κ) t (qs κ)) msg expected κ =
      pkDecryptErrorGame F (bgvDecryptWord (F.d κ) t (F.q κ)) msg expected κ :=
  rnsPKDecryptErrorGame_eq_of_dec F B qs κ hqs_eq hQ_eq _ _ msg expected hmsg fun s hs ct =>
    (rnsDecryptWord_roundTrip_t B (qs κ) hqs_eq hQ_eq s (hs_valid s hs) ct).2

private noncomputable abbrev padSampleSFamily (F : Family) : Family :=
  { F with sampleS := fun κ => do
      let s ← F.sampleS κ
      return padResidues (F.d κ) (F.q κ) s }

private theorem rnsPKDecryptErrorGame_padSampleS (F : Family) {k : ℕ} (B : RNSBasis k)
    (qs : ℕ → List ℕ) (rdec : List Bool → List Bool → Option (List Bool))
    (msg expected : List Bool) (κ : ℕ) (hqs_eq : qs κ = List.ofFn B.q) (hQ_eq : F.q κ = B.Q)
    (hmsg : validMsgWord (F.d κ) (F.q κ) msg = true) :
    rnsPKDecryptErrorGame F qs rdec msg expected κ =
      rnsPKDecryptErrorGame (padSampleSFamily F) qs rdec msg expected κ := by
  have : NeZero (F.q κ) := ⟨hQ_eq ▸ B.Q_ne_zero⟩
  have hqprod : (qs κ).prod = F.q κ := by rw [hqs_eq, list_prod_ofFn_eq_Q, hQ_eq]
  have hdec (s : List ℕ) :
      decodePolyResidues (F.d κ) (F.q κ) (padResidues (F.d κ) (F.q κ) s) =
        decodePolyResidues (F.d κ) (F.q κ) s := by
    rw [padResidues_eq_polyResidues, decodePolyResidues_polyResidues]
  have hrsk (s : List ℕ) :
      rnsEncodeSkWord (F.d κ) (qs κ) (encList encNat (padResidues (F.d κ) (F.q κ) s)) =
        rnsEncodeSkWord (F.d κ) (qs κ) (encList encNat s) := by
    simp only [rnsEncodeSkWord, Decoder.decode_enc, hqprod]
    rw [padResidues_eq_polyResidues, hdec, ← padResidues_eq_polyResidues]
  have hmsg' : validMsgWord ((padSampleSFamily F).d κ) ((padSampleSFamily F).q κ) msg = true :=
    hmsg
  simp only [rnsPKDecryptErrorGame, rnsKeyGenWord, rnsEncryptWord, Family.eval_keyGen, pmf_norm,
    PMF.bind_bind, PMF.pure_bind, hdec, hrsk,
    rnsDecodeCtWord_rnsEncodeCtWord_of_eq B (qs κ) hqs_eq hQ_eq,
    Family.eval_encrypt _ _ _ _ hmsg, Family.eval_encrypt _ _ _ _ hmsg']

private theorem padSampleS_valid (F : Family) {k : ℕ} (B : RNSBasis k) (κ : ℕ)
    (hQ_eq : F.q κ = B.Q) :
    ∀ s ∈ (ProbComp.eval ((padSampleSFamily F).sampleS κ)).support,
      validMsgWord (F.d κ) (F.q κ) (encList encNat s) = true := by
  have : NeZero (F.q κ) := ⟨hQ_eq ▸ B.Q_ne_zero⟩
  intro s hs
  obtain ⟨_, -, rfl⟩ : ∃ x, (ProbComp.eval (F.sampleS κ)) x ≠ 0 ∧
      padResidues (F.d κ) (F.q κ) x = s := by
    simpa [pmf_norm] using hs
  rw [padResidues_eq_polyResidues]
  exact validMsgWord_polyResidues _

private theorem exceedsBoundRes_padSampleS_eq (F : Family) {k : ℕ} (B : RNSBasis k) (κ B_s : ℕ)
    (hQ_eq : F.q κ = B.Q) :
    (ProbComp.eval ((padSampleSFamily F).sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s) =
      (ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s) := by
  have : NeZero (F.q κ) := ⟨hQ_eq ▸ B.Q_ne_zero⟩
  simp only [pmf_norm, PMF.map, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun s => congrArg PMF.pure ?_)
  rw [Bool.eq_iff_iff]
  simp only [exceedsBoundRes, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  have hget : (padResidues (F.d κ) (F.q κ) s).getD i 0 = s.getD i 0 % F.q κ := by
    simp [padResidues, List.getD_eq_getElem?_getD, hi]
  rw [hget, valMinAbsResidue_eq, valMinAbsResidue_eq, Int.cast_natCast, Int.cast_natCast,
    ZMod.natCast_mod]

private theorem pkDecryptErrorGame_eq_of_eta_cast (F : Family) (ηVal : ℕ) (κ : ℕ)
    (hη : (F.η κ : ZMod (F.q κ)) = (ηVal : ZMod (F.q κ)))
    (dec : List Bool → List Bool → Option (List Bool)) (msg expected : List Bool)
    (hmsg : validMsgWord (F.d κ) (F.q κ) msg = true) :
    let F' : Family := { F with η := fun _ => ηVal }
    pkDecryptErrorGame F dec msg expected κ = pkDecryptErrorGame F' dec msg expected κ := by
  intro F'
  have hmsg' : validMsgWord (F'.d κ) (F'.q κ) msg = true := hmsg
  simp only [pkDecryptErrorGame, pmf_norm, Family.eval_keyGen,
    Family.eval_encrypt _ _ _ _ hmsg, Family.eval_encrypt _ _ _ _ hmsg', F',
    keyGenDet, encryptDet, hη]

private theorem bgv_decrypt_zero_eta_eq_self {d q t : ℕ} (hq : q = t)
    (s a e_pk u e₀ e₁ : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d) :
    BGV.decrypt t s (encryptDet t (keyGenDet t s a e_pk) u e₀ e₁
      (castPoly (q := q) (centerLiftPoly m))) = m := by
  subst hq
  rw [BGV.decrypt, phase_encryptDet_keyGenDet, ZMod.natCast_self, zero_smul, zero_add]
  ext r
  simp only [coeffs_mapPoly, Int.coe_castRingHom, coeffs_centerLiftPoly, ZMod.coe_valMinAbs]

private theorem pkDecryptErrorGame_succ_zero_of_dec_eq (F : Family) (κ : ℕ)
    (dec : List Bool → List Bool → Option (List Bool)) (msg expected : List Bool)
    (hmsg : validMsgWord (F.d κ) (F.q κ) msg = true)
    (h : ∀ s ∈ (ProbComp.eval (F.sampleS κ)).support, ∀ (aL e u e₀ e₁ : List ℕ),
      dec (encList encNat s) (encodeCiphertext (encryptDet (F.η κ)
        (keyGenDet (F.η κ) (decodePolyResidues (F.d κ) (F.q κ) s)
          (decodePolyResidues (F.d κ) (F.q κ) aL) (decodePolyResidues (F.d κ) (F.q κ) e))
        (decodePolyResidues (F.d κ) (F.q κ) u) (decodePolyResidues (F.d κ) (F.q κ) e₀)
        (decodePolyResidues (F.d κ) (F.q κ) e₁)
        (decodePolyResidues (F.d κ) (F.q κ) ((Decoder.list Decoder.nat).decode msg)))) =
      some expected) :
    Game.succProbability (pkDecryptErrorGame F dec msg expected κ) = 0 := by
  have hgame : pkDecryptErrorGame F dec msg expected κ = PMF.pure false := by
    simp only [pkDecryptErrorGame, pmf_norm, Family.eval_keyGen, Family.eval_encrypt _ _ _ _ hmsg]
    rw [← PMF.bind_const (ProbComp.eval (OracleComp.replicate (F.d κ)
      (ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ)))) (PMF.pure false)]
    refine congrArg (PMF.bind _) (funext fun aL => ?_)
    rw [← PMF.bind_const (ProbComp.eval (F.sampleS κ)) (PMF.pure false)]
    refine PMF.ext fun b => ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun s => ?_
    by_cases hs : (ProbComp.eval (F.sampleS κ)) s = 0
    · simp [hs]
    · congr 1
      simp only [h s ((PMF.mem_support_iff _ _).mpr hs), ne_eq, not_true_eq_false, decide_false,
        PMF.bind_const]
  rw [Game.succProbability, hgame]
  simp

private theorem pkDecryptErrorGame_succ_le_of_nontrivial (F : Family) (κ t : ℕ) [NeZero t]
    (decWord : List Bool → List Bool → Option (List Bool))
    (decPoly : Negacyclic (ZMod (F.q κ)) (F.d κ) → Ciphertext (F.d κ) (F.q κ) →
      Negacyclic (ZMod t) (F.d κ))
    (hs_valid : ∀ s ∈ (ProbComp.eval (F.sampleS κ)).support,
      validMsgWord (F.d κ) (F.q κ) (encList encNat s) = true)
    (hdec : ∀ sk, validMsgWord (F.d κ) (F.q κ) (encList encNat sk) = true → ∀ ct,
      decWord (encList encNat sk) (encodeCiphertext ct) =
        some (encList encNat (coeffResidues (decPoly (decodePolyResidues (F.d κ) (F.q κ) sk) ct))))
    (msg : List Bool) (hmsg : validMsgWord (F.d κ) (F.q κ) msg = true)
    (m : Negacyclic (ZMod t) (F.d κ)) (δ : ℝ≥0)
    (hmain : t ≠ 1 → F.d κ ≠ 0 →
      Game.succProbability (pkDecryptErrorGame F decWord msg
        (encList encNat (coeffResidues m)) κ) ≤ δ) :
    Game.succProbability (pkDecryptErrorGame F decWord msg
      (encList encNat (coeffResidues m)) κ) ≤ δ := by
  by_cases htriv : t = 1 ∨ F.d κ = 0
  · rw [pkDecryptErrorGame_succ_zero_of_dec_eq F κ decWord msg _ hmsg fun s hs _ _ _ _ _ => by
      rw [hdec s (hs_valid s hs)]
      congr 3
      rcases htriv with ht1 | hd0
      · subst ht1
        exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
      · exact Negacyclic.ext (funext fun i => (hd0 ▸ i).elim0)]
    exact bot_le
  · exact hmain (fun h => htriv (.inl h)) (fun h => htriv (.inr h))

/-- **RNS BFV public-key decryption-failure bound**: transports the five-tail union bound of
`succProbability_bfvDecryptErrorGame_le` across `rnsBFVDecryptErrorGame_eq`, requiring `F.η κ ≡ 1
[MOD F.q κ]` and guarding `hη`, `hq`, and all tail bounds on `t ≠ 1 → F.d κ ≠ 0 →`. -/
theorem succProbability_rnsBFVDecryptErrorGame_le (F : Family) {k : ℕ} (B : RNSBasis k)
    (qs : ℕ → List ℕ) (κ t : ℕ) [NeZero t] (hqs_eq : qs κ = List.ofFn B.q) (hQ_eq : F.q κ = B.Q)
    (m : Negacyclic (ZMod t) (F.d κ)) (B_s B_epk B_u B_e' : ℕ)
    (hη : t ≠ 1 → F.d κ ≠ 0 → (F.η κ : ZMod (F.q κ)) = 1)
    (hq : t ≠ 1 → F.d κ ≠ 0 →
      2 * (t * pkNoiseBound (F.d κ) B_s B_epk B_u B_e' + (F.q κ % t) * (t - 1)) < F.q κ)
    (δ_s δ_epk δ_u δ_e0 δ_e1 : ℝ≥0)
    (hδs : t ≠ 1 → F.d κ ≠ 0 → Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ δ_s)
    (hδepk : t ≠ 1 → F.d κ ≠ 0 → Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_epk)) ≤ δ_epk)
    (hδu : t ≠ 1 → F.d κ ≠ 0 → Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ δ_u)
    (hδe0 : t ≠ 1 → F.d κ ≠ 0 → Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e0)
    (hδe1 : t ≠ 1 → F.d κ ≠ 0 → Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e1) :
    Game.succProbability (rnsPKDecryptErrorGame F qs (rnsBFVDecryptWord (F.d κ) t (qs κ))
      (encList encNat (coeffResidues (castPoly (q := F.q κ)
        ((BFV.delta (F.q κ) t : ℤ) • BFV.plainLift m))))
      (encList encNat (coeffResidues m)) κ) ≤ δ_s + δ_epk + δ_u + δ_e0 + δ_e1 := by
  have hsv := padSampleS_valid F B κ hQ_eq
  rw [rnsPKDecryptErrorGame_padSampleS F B qs _ _ _ κ hqs_eq hQ_eq (validMsgWord_coeffResidues _),
    rnsBFVDecryptErrorGame_eq (padSampleSFamily F) B qs κ t hqs_eq hQ_eq hsv _ _
      (validMsgWord_coeffResidues _)]
  refine pkDecryptErrorGame_succ_le_of_nontrivial (padSampleSFamily F) κ t _ (BFV.decrypt t) hsv
    (bfvDecryptWord_eq (d := F.d κ) (t := t) (q := F.q κ)) _ (validMsgWord_coeffResidues _) m _
    fun ht1 hd0 => ?_
  rw [pkDecryptErrorGame_eq_of_eta_cast (padSampleSFamily F) 1 κ (by simpa using hη ht1 hd0) _ _ _
    (validMsgWord_coeffResidues _)]
  exact succProbability_bfvDecryptErrorGame_le { padSampleSFamily F with η := fun _ => 1 } κ t m
    B_s B_epk B_u B_e' rfl hsv (hq ht1 hd0) δ_s δ_epk δ_u δ_e0 δ_e1
    (by simpa only [exceedsBoundRes_padSampleS_eq F B κ B_s hQ_eq] using hδs ht1 hd0)
    (hδepk ht1 hd0) (hδu ht1 hd0) (hδe0 ht1 hd0) (hδe1 ht1 hd0)

/-- **RNS BGV public-key decryption-failure bound**: transports the five-tail union bound of
`succProbability_bgvDecryptErrorGame_le` across `rnsBGVDecryptErrorGame_eq`, requiring `F.η κ ≡ t
[MOD F.q κ]`, guarding `hη` on `t ≠ 1 → F.d κ ≠ 0 →`, `hq` on `t ≠ 1 → F.d κ ≠ 0 → t ≠ B.Q →`,
and all tail bounds on `t ≠ 1 → F.d κ ≠ 0 → (t : ZMod B.Q) ≠ 0 →`. -/
theorem succProbability_rnsBGVDecryptErrorGame_le (F : Family) {k : ℕ} (B : RNSBasis k)
    (qs : ℕ → List ℕ) (κ t : ℕ) [NeZero t] (hqs_eq : qs κ = List.ofFn B.q) (hQ_eq : F.q κ = B.Q)
    (m : Negacyclic (ZMod t) (F.d κ)) (B_s B_epk B_u B_e' : ℕ)
    (hη : t ≠ 1 → F.d κ ≠ 0 → (F.η κ : ZMod (F.q κ)) = (t : ZMod (F.q κ)))
    (hq : t ≠ 1 → F.d κ ≠ 0 → t ≠ B.Q →
      2 * (t / 2 + t * pkNoiseBound (F.d κ) B_s B_epk B_u B_e') < F.q κ)
    (δ_s δ_epk δ_u δ_e0 δ_e1 : ℝ≥0)
    (hδs : t ≠ 1 → F.d κ ≠ 0 → (t : ZMod B.Q) ≠ 0 → Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ δ_s)
    (hδepk : t ≠ 1 → F.d κ ≠ 0 → (t : ZMod B.Q) ≠ 0 → Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_epk)) ≤ δ_epk)
    (hδu : t ≠ 1 → F.d κ ≠ 0 → (t : ZMod B.Q) ≠ 0 → Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ δ_u)
    (hδe0 : t ≠ 1 → F.d κ ≠ 0 → (t : ZMod B.Q) ≠ 0 → Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e0)
    (hδe1 : t ≠ 1 → F.d κ ≠ 0 → (t : ZMod B.Q) ≠ 0 → Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e1) :
    Game.succProbability (rnsPKDecryptErrorGame F qs (rnsBGVDecryptWord (F.d κ) t (qs κ))
      (encList encNat (coeffResidues (castPoly (q := F.q κ) (centerLiftPoly m))))
      (encList encNat (coeffResidues m)) κ) ≤ δ_s + δ_epk + δ_u + δ_e0 + δ_e1 := by
  have hsv := padSampleS_valid F B κ hQ_eq
  rw [rnsPKDecryptErrorGame_padSampleS F B qs _ _ _ κ hqs_eq hQ_eq (validMsgWord_coeffResidues _),
    rnsBGVDecryptErrorGame_eq (padSampleSFamily F) B qs κ t hqs_eq hQ_eq hsv _ _
      (validMsgWord_coeffResidues _)]
  refine pkDecryptErrorGame_succ_le_of_nontrivial (padSampleSFamily F) κ t _ (BGV.decrypt t) hsv
    (bgvDecryptWord_eq (d := F.d κ) (t := t) (q := F.q κ)) _ (validMsgWord_coeffResidues _) m _
    fun ht1 hd0 => ?_
  by_cases htq : (t : ZMod B.Q) = 0
  · by_cases hteq : t = B.Q
    · rw [pkDecryptErrorGame_eq_of_eta_cast (padSampleSFamily F) t κ (hη ht1 hd0) _ _ _
        (validMsgWord_coeffResidues _)]
      rw [pkDecryptErrorGame_succ_zero_of_dec_eq { padSampleSFamily F with η := fun _ => t } κ _ _ _
        (validMsgWord_coeffResidues _)
        fun s hs aL e u e₀ e₁ => by
          rw [bgvDecryptWord_eq _ (hsv s hs), Decoder.decode_enc, decodePolyResidues_coeffResidues]
          congr 3
          exact bgv_decrypt_zero_eta_eq_self (by rw [hQ_eq, hteq]) _ _ _ _ _ _ m]
      exact bot_le
    · obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff t B.Q).mp htq
      have hc2 : 2 ≤ c := by
        have hpos : 0 < c := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hc
          exact NeZero.ne t hc
        have hne1 : c ≠ 1 := fun h1 => hteq (by rw [hc, h1, mul_one])
        omega
      have hbad := hq ht1 hd0 hteq
      rw [hQ_eq] at hbad
      have hle : 2 * B.Q ≤ t := by nlinarith [hc, hc2]
      omega
  have htQ : t ≠ B.Q := fun h => htq (by rw [h, ZMod.natCast_self])
  rw [pkDecryptErrorGame_eq_of_eta_cast (padSampleSFamily F) t κ (hη ht1 hd0) _ _ _
    (validMsgWord_coeffResidues _)]
  exact succProbability_bgvDecryptErrorGame_le { padSampleSFamily F with η := fun _ => t } κ t m
    B_s B_epk B_u B_e' rfl hsv (hq ht1 hd0 htQ) δ_s δ_epk δ_u δ_e0 δ_e1
    (by simpa only [exceedsBoundRes_padSampleS_eq F B κ B_s hQ_eq] using hδs ht1 hd0 htq)
    (hδepk ht1 hd0 htq) (hδu ht1 hd0 htq) (hδe0 ht1 hd0 htq) (hδe1 ht1 hd0 htq)

/-! ### 4. Closed Non-Vacuity and Boundary Witnesses -/

private def witBasis1719 : RNSBasis 2 where
  q := ![17, 19]
  hq i := by fin_cases i <;> decide
  hcop i j h := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

private theorem wit_one_abs_le (r : Fin 2) : |(1 : Negacyclic ℤ 2).coeffs r| ≤ (1 : ℕ) := by
  rw [coeffs_one]
  split_ifs <;> simp

private noncomputable def witRnsFamily (ηVal : ℕ) (e1Val : List ℕ) : Family where
  d _ := 2
  q _ := 323
  η _ := ηVal
  sampleS _ := pure [1, 0]
  sampleEPk _ := pure [1, 0]
  sampleU _ := pure [1, 0]
  sampleE0 _ := pure [1, 0]
  sampleE1 _ := pure e1Val

-- W1a: Multi-limb `RNSBasis 2` (`[17, 19]`, `B.Q = 323`, `d = 2, t = 3`) round-trip for
-- ciphertext-word conversion, limbwise phase extraction, and fresh RNS BGV/BFV public-key
-- decryption on nonzero secret `s = ![1, -1]` and message `m = ![2, 1]`.
private example :
    let s : Negacyclic ℤ 2 := ofCoeffs ![1, -1]
    let m : Negacyclic (ZMod 3) 2 := ofCoeffs ![2, 1]
    let a : ∀ i : Fin 2, Negacyclic (ZMod (witBasis1719.q i)) 2 := fun _ => ofCoeffs ![5, 7]
    let rctBgv := rnsEncryptDet 3 witBasis1719
      (rnsKeyGenDet 3 witBasis1719 (fun _ => castPoly s) a (fun _ => 1))
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => castPoly (centerLiftPoly m))
    let rctBfv := rnsEncryptDet 1 witBasis1719
      (rnsKeyGenDet 1 witBasis1719 (fun _ => castPoly s) a (fun _ => 1))
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => castPoly ((BFV.delta witBasis1719.Q 3 : ℤ) • BFV.plainLift m))
    let ct : Ciphertext 2 323 := ⟨ofCoeffs ![5, 7], ofCoeffs ![11, 200]⟩
    witBasis1719.Q = 323 ∧
      BGV.rnsDecrypt 3 witBasis1719 (fun _ => castPoly s) rctBgv = m ∧
      BFV.rnsDecrypt witBasis1719 3 10 (fun _ => castPoly s) rctBfv = m ∧
      rnsDecodeCtWord 2 [17, 19] (rnsEncodeCtWord 2 [17, 19] (encodeCiphertext ct)) =
        encodeCiphertext ct ∧
      rnsPhaseWordResidues 2 (List.ofFn witBasis1719.q)
        (encPolyVecResidues
          (List.ofFn fun i => polyResidues (castPoly (q := witBasis1719.q i) s).coeffs))
        (encRNSCiphertext
          (List.ofFn fun i => polyResidues (rctBgv i).mask.coeffs,
            List.ofFn fun i => polyResidues (rctBgv i).body.coeffs)) =
        List.ofFn fun i => polyResidues ((rctBgv i).phase (castPoly s)).coeffs := by
  intro s m a rctBgv rctBfv ct
  have hs : ∀ r : Fin 2, |s.coeffs r| ≤ (1 : ℕ) := fun r => by fin_cases r <;> decide
  have hone (q : ℕ) : (1 : Negacyclic (ZMod q) 2) = castPoly 1 := by simp
  refine ⟨by decide, ?_, ?_, rnsDecodeCtWord_rnsEncodeCtWord witBasis1719 ct,
    rnsPhaseWordResidues_eq witBasis1719 _ rctBgv⟩
  · simpa only [rctBgv, hone] using rnsPK_bgv_decrypt_eq (B_s := 1) (B_e := 1) (B_u := 1)
      (B_e' := 1) witBasis1719 s 1 1 1 1 a m (fun _ _ _ => hs) (fun _ _ _ => wit_one_abs_le)
      (fun _ _ _ => wit_one_abs_le) (fun _ _ _ => wit_one_abs_le) (fun _ _ _ => wit_one_abs_le)
      (by decide)
  · simpa only [rctBfv, hone] using rnsPK_bfv_decrypt_eq (B_s := 1) (B_e := 1) (B_u := 1)
      (B_e' := 1) (ε := 1 / 16) witBasis1719 s 1 1 1 1 a m (fun _ _ => by norm_num)
      (fun _ _ => hs) (fun _ _ => wit_one_abs_le) (fun _ _ => wit_one_abs_le)
      (fun _ _ => wit_one_abs_le) (fun _ _ => wit_one_abs_le)
      (fun _ _ => by norm_num [pkNoiseBound, witBasis1719, RNSBasis.Q])

-- W1b: Multi-limb CKKS RNS public-key approximate decryption at `B = ![1009, 1021]`
-- (`Q = 1030189`), `d = 2, Δ = 1000, z = ![1]`, nonzero secret `s = ![1, -1]` and errors `1`.
private example :
    let B : RNSBasis 2 :=
      { q := ![1009, 1021]
        hq := fun i => by
          fin_cases i <;> decide
        hcop := by
          intro i j h
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let s : Negacyclic ℤ 2 := ofCoeffs ![1, -1]
    let m_poly : Negacyclic ℤ 2 := ofCoeffs ![1000, 0]
    let a : ∀ i : Fin 2, Negacyclic (ZMod (B.q i)) 2 := fun _ => ofCoeffs ![3, 5]
    let rct := rnsEncryptDet 1 B (rnsKeyGenDet 1 B (fun _ => castPoly s) a (fun _ => 1))
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => castPoly m_poly)
    ‖CKKS.rnsDecrypt (by decide : (2 : ℕ) ≠ 0) B 1000 (fun _ => castPoly s) rct 0 - 1‖ ≤
      (10 : ℝ) / 1000 := by
  intro B s m_poly a rct
  have hs : ∀ r : Fin 2, |s.coeffs r| ≤ (1 : ℕ) := fun r => by fin_cases r <;> decide
  have hm_bd : ∀ r : Fin 2, |m_poly.coeffs r| ≤ (1000 : ℕ) := fun r => by fin_cases r <;> decide
  have hm_err : ‖CKKS.embedInt (by decide : (2 : ℕ) ≠ 0) m_poly 0 - (1000 : ℂ) * (1 : ℂ)‖ ≤ 0 := by
    have : m_poly = (1000 : ℤ) • (1 : Negacyclic ℤ 2) := by
      ext r
      fin_cases r <;> decide
    rw [this, map_zsmul, map_one, Pi.smul_apply, Pi.one_apply, zsmul_eq_mul, mul_one]
    norm_num
  have hone (q : ℕ) : (1 : Negacyclic (ZMod q) 2) = castPoly 1 := by simp
  have h := rnsPK_ckks_decrypt_error_le (B_m := 1000) (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1)
    (by decide : (2 : ℕ) ≠ 0) (Δ := 1000) (E_m := 0) (by norm_num) B s 1 1 1 1 m_poly a
    (fun _ => 1) hm_bd 0 hm_err hs wit_one_abs_le wit_one_abs_le wit_one_abs_le wit_one_abs_le
    (by decide)
  simpa only [rct, hone] using h.trans_eq (by norm_num [pkNoiseBound])

-- W2a: Strict `< 1` non-vacuity of `rnsPKDecryptErrorGame` for both BFV and BGV on `witBasis1719`
-- (`q = [17, 19]`, `Q = 323`).
private example :
    let m : Negacyclic (ZMod 3) 2 := ofCoeffs ![2, 1]
    let msgBfv := encList encNat (coeffResidues (castPoly (q := 323)
      ((BFV.delta 323 3 : ℤ) • BFV.plainLift m)))
    let msgBgv := encList encNat (coeffResidues (castPoly (q := 323) (centerLiftPoly m)))
    let exp := encList encNat (coeffResidues m)
    Game.succProbability (rnsPKDecryptErrorGame (witRnsFamily 1 [1, 0]) (fun _ => [17, 19])
      (rnsBFVDecryptWord 2 3 [17, 19]) msgBfv exp 0) < 1 ∧
    Game.succProbability (rnsPKDecryptErrorGame (witRnsFamily 3 [1, 0]) (fun _ => [17, 19])
      (rnsBGVDecryptWord 2 3 [17, 19]) msgBgv exp 0) < 1 := by
  intro m msgBfv msgBgv exp
  have h0_eq : exceedsBoundRes 2 323 1 [1, 0] = false := by decide
  have h0 :
      Game.succProbability ((ProbComp.eval (pure [1, 0])).map (exceedsBoundRes 2 323 1)) ≤ 0 :=
    by simp [h0_eq, pmf_norm, Game.succProbability]
  refine ⟨?_, ?_⟩
  · exact (succProbability_rnsBFVDecryptErrorGame_le (witRnsFamily 1 [1, 0]) witBasis1719
      (fun _ => [17, 19]) 0 3 (by decide) rfl m 1 1 1 1
      (fun _ _ => by dsimp only [witRnsFamily]; exact Nat.cast_one)
      (by decide) 0 0 0 0 0 (fun _ _ => h0) (fun _ _ => h0) (fun _ _ => h0) (fun _ _ => h0)
      (fun _ _ => h0)).trans_lt (by norm_num)
  · exact (succProbability_rnsBGVDecryptErrorGame_le (witRnsFamily 3 [1, 0]) witBasis1719
      (fun _ => [17, 19]) 0 3 (by decide) rfl m 1 1 1 1 (fun _ _ => by simp [witRnsFamily])
      (by decide) 0 0 0 0 0 (fun _ _ _ => h0) (fun _ _ _ => h0) (fun _ _ _ => h0)
      (fun _ _ _ => h0) (fun _ _ _ => h0)).trans_lt (by norm_num)

-- W2b: Exact `= 1` true-target noise-overflow failure witness for `rnsPKDecryptErrorGame`:
-- large constant error `e₁ = [80, 0]` corrupts fresh RNS BFV decryption at `d = 2, t = 3,
-- q = [17, 19]` (`Q = 323`).
private example :
    let m : Negacyclic (ZMod 3) 2 := ofCoeffs ![0, 0]
    let msgBfv := encList encNat (coeffResidues (castPoly (q := 323)
      ((BFV.delta 323 3 : ℤ) • BFV.plainLift m)))
    let exp := encList encNat (coeffResidues m)
    Game.succProbability (rnsPKDecryptErrorGame (witRnsFamily 1 [80, 0]) (fun _ => [17, 19])
      (rnsBFVDecryptWord 2 3 [17, 19]) msgBfv exp 0) = 1 := by
  intro m msgBfv exp
  change Game.succProbability (rnsPKDecryptErrorGame (witRnsFamily 1 [80, 0]) (fun _ => [17, 19])
    (rnsBFVDecryptWord ((witRnsFamily 1 [80, 0]).d 0) 3 [17, 19]) msgBfv exp 0) = 1
  have hsv : ∀ s ∈ (ProbComp.eval ((witRnsFamily 1 [80, 0]).sampleS 0)).support,
      validMsgWord 2 323 (encList encNat s) = true := fun s hs => by
    simp only [witRnsFamily, pmf_norm, PMF.mem_support_pure_iff] at hs
    subst hs
    exact validMsgWord_encList rfl (by decide)
  rw [rnsBFVDecryptErrorGame_eq (witRnsFamily 1 [80, 0]) witBasis1719 (fun _ => [17, 19]) 0 3
    (by decide) rfl hsv msgBfv exp (validMsgWord_coeffResidues _)]
  have hneq (aL : List ℕ) :
      bfvDecryptWord 2 3 323 (encList encNat [1, 0])
        (encodeCiphertext (encryptDet 1
          (keyGenDet 1 (decodePolyResidues 2 323 [1, 0]) (decodePolyResidues 2 323 aL)
            (decodePolyResidues 2 323 [1, 0]))
          (decodePolyResidues 2 323 [1, 0]) (decodePolyResidues 2 323 [1, 0])
          (decodePolyResidues 2 323 [80, 0])
          (decodePolyResidues 2 323 (coeffResidues (castPoly (q := 323)
            ((BFV.delta 323 3 : ℤ) • BFV.plainLift m)))))) ≠ some exp := by
    rw [bfvDecryptWord_eq [1, 0] (validMsgWord_encList (d := 2) (q := 323) rfl (by decide)),
      decodePolyResidues_coeffResidues]
    intro heq
    have h0 := congrArg (fun l => l.getD 0 0) ((encList encNat).injective (Option.some.inj heq))
    simp only [coeffResidues_eq_polyResidues, polyResidues, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, Nat.zero_lt_two, ↓reduceDIte, Option.getD_some, BFV.decrypt,
      phase_encryptDet_keyGenDet, Nat.cast_one, one_smul] at h0
    have hpl : BFV.plainLift m = 0 := by
      ext i
      fin_cases i <;> rfl
    have hph : (decodePolyResidues 2 323 [1, 0] * decodePolyResidues 2 323 [1, 0] +
        decodePolyResidues 2 323 [80, 0] -
        decodePolyResidues 2 323 [1, 0] * decodePolyResidues 2 323 [1, 0] +
        castPoly (q := 323) ((BFV.delta 323 3 : ℤ) • BFV.plainLift m)).coeffs ⟨0, by omega⟩ =
        ((80 : ℤ) : ZMod 323) := by simp [hpl, decodePolyResidues]
    rw [hph, ← ZMod.modulusSwitchResidue_eq_val (by decide) (by decide)] at h0
    revert h0
    decide
  have hdec : (Decoder.list Decoder.nat).decode msgBfv =
      coeffResidues (castPoly (q := 323) ((BFV.delta 323 3 : ℤ) • BFV.plainLift m)) :=
    Decoder.decode_enc _ _
  have hgame : pkDecryptErrorGame (witRnsFamily 1 [80, 0]) (bfvDecryptWord 2 3 323) msgBfv exp 0 =
      PMF.pure true := by
    have hmsg : validMsgWord 2 323 msgBfv = true := validMsgWord_coeffResidues _
    simp only [pkDecryptErrorGame, pmf_norm, Family.eval_keyGen, Family.eval_encrypt,
      witRnsFamily, hmsg, hdec]
    simp only [show ∀ aL, decide _ = true from fun aL => decide_eq_true (hneq aL), PMF.bind_const]
  rw [Game.succProbability, show pkDecryptErrorGame (witRnsFamily 1 [80, 0])
      (bfvDecryptWord ((witRnsFamily 1 [80, 0]).d 0) 3 ((witRnsFamily 1 [80, 0]).q 0))
      msgBfv exp 0 = PMF.pure true from hgame]
  simp

-- W3: Degenerate boundary witnesses (`k = 0` with `B.Q = 1`, `d = 0` with `t = 3`, and `t = 1`
-- with `d = 2`), discharging all guarded noise/precision/budget hypotheses vacuously.
private example :
    let B0 : RNSBasis 0 :=
      { q := Fin.elim0
        hq := fun i => Fin.elim0 i
        hcop := fun i => Fin.elim0 i }
    let m0 : Negacyclic (ZMod 3) 0 := 0
    let m1 : Negacyclic (ZMod 1) 2 := 0
    BGV.rnsDecrypt 3 B0 0 (fun i => Fin.elim0 i) = m0 ∧
      BFV.rnsDecrypt B0 3 0 0 (fun i => Fin.elim0 i) = m0 ∧
      rnsDecodeCtWord 2 [] (rnsEncodeCtWord 2 []
        (encodeCiphertext (⟨0, 0⟩ : Ciphertext 2 B0.Q))) =
        encodeCiphertext (⟨0, 0⟩ : Ciphertext 2 B0.Q) ∧
      BGV.rnsDecrypt 1 witBasis1719 0
        (rnsEncryptDet 1 witBasis1719 (rnsKeyGenDet 1 witBasis1719 0 0 0) 0 0 0 0) = m1 ∧
      BFV.rnsDecrypt witBasis1719 1 0 0
        (rnsEncryptDet 1 witBasis1719 (rnsKeyGenDet 1 witBasis1719 0 0 0) 0 0 0 0) = m1 := by
  intro B0 m0 m1
  have hcl0 : centerLiftPoly m0 = 0 := Negacyclic.ext (funext fun i => i.elim0)
  have hcl1 : centerLiftPoly m1 = 0 := by
    ext i
    simp [m1, coeffs_centerLiftPoly]
  have hpl0 : BFV.plainLift m0 = 0 := Negacyclic.ext (funext fun i => i.elim0)
  have hpl1 : BFV.plainLift m1 = 0 := by
    ext i
    simp [m1, BFV.plainLift]
  refine ⟨?_, ?_, rnsDecodeCtWord_rnsEncodeCtWord B0 (⟨0, 0⟩ : Ciphertext 2 B0.Q), ?_, ?_⟩
  · simpa only [hcl0, map_zero, ← Pi.zero_def,
      show (fun i : Fin 0 => Fin.elim0 i) =
        rnsEncryptDet 3 B0 (rnsKeyGenDet 3 B0 0 (fun i => Fin.elim0 i) 0) 0 0 0 0 from
        funext fun i => i.elim0] using
      rnsPK_bgv_decrypt_eq (B_s := 0) (B_e := 0) (B_u := 0) (B_e' := 0) B0 0 0 0 0 0
        (fun i => Fin.elim0 i) m0 (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
        (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
        (fun _ h => absurd rfl h)
  · simpa only [hpl0, smul_zero, map_zero, ← Pi.zero_def,
      show (fun i : Fin 0 => Fin.elim0 i) =
        rnsEncryptDet 1 B0 (rnsKeyGenDet 1 B0 0 (fun i => Fin.elim0 i) 0) 0 0 0 0 from
        funext fun i => i.elim0] using
      rnsPK_bfv_decrypt_eq (B_s := 0) (B_e := 0) (B_u := 0) (B_e' := 0) (ε := 0) B0 0 0 0 0 0
        (fun i => Fin.elim0 i) m0 (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
        (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
        (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
  · simpa only [hcl1, map_zero, ← Pi.zero_def] using
      rnsPK_bgv_decrypt_eq (B_s := 0) (B_e := 0) (B_u := 0) (B_e' := 0) witBasis1719 0 0 0 0 0
        0 m1 (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
  · simpa only [hpl1, smul_zero, map_zero, ← Pi.zero_def] using
      rnsPK_bfv_decrypt_eq (B_s := 0) (B_e := 0) (B_u := 0) (B_e' := 0) (ε := 0) witBasis1719
        0 0 0 0 0 0 m1 (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h)

end Cslib.Crypto.RLWE.PublicKey
