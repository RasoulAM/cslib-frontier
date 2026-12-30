/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.CKKS
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Native
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey
public import CslibFrontier.Init

import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Static-Passive Non-Interactive Multi-Key RLWE Public-Key Encryption `IND-CPA` from Module-LWE

Combines the single-key word-level Ring-LWE public-key encryption scheme in
`CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` with the multi-key ciphertext algebra and
1-round smudged decryption in `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Basic.lean` and
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKS.lean` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [LyubashevskyPeikertRegev2010]):

1. **Algebraic non-interactive multi-key fresh encryption** (`mkFreshEncrypt`,
   `mkFreshEncrypt_phase_and_noise_le`): given `n` independent single-key public keys
   `pk : Fin n → Ciphertext d q` (no common reference string or interactive key-aggregation
   round), places `PublicKey.encryptDet η (pk i) (u i) (e0 i) (e1 i) 0` in each party slot and
   adds the plaintext `msg` to the shared body, recovering exact phase and `n * pkNoiseBound`
   noise across all `n : ℕ` (including `n = 0`). Composes directly with 1-round smudged
   multi-key decryption for BGV (`mkFresh_bgv_decrypt_eq`, requiring `η = t` and `centerLiftPoly`),
   BFV (`mkFresh_bfv_decrypt_eq`, requiring `η = 1` and `BFV.delta q t` scaling, via
   `MultiKey.bfvDecrypt_correct_int`), and CKKS (`mkFresh_ckks_decrypt_error_le`, `η = 1`).
2. **Word-level non-interactive multi-key PKE and static-passive `IND-CPA` security**
   (`encMKPublicKeys`, `encMKSecretKeys`, `encMKCtResidues`, `mkKeyGen`, `eval_mkKeyGen`,
   `isPPTOn_mkKeyGen`, `mkEncrypt`, `mkEncrypt_of_length_ne`,
   `mkEncrypt_eq`, `isPPTOn_mkEncrypt`, `passiveMKCorruptINDCPAGame`,
   `passiveMK_indCPA_of_decisionModuleLWEWith`, `mk_indCPAOn_of_decisionModuleLWEWith`): each of
   the `m κ + 1` parties runs `PublicKey.Family.keyGen` independently with no CRS or interaction.
   `mkKeyGen` outputs `(encMKPublicKeys pks, encMKSecretKeys sks)` so the public key contains
   strictly public keys (zero secret-key material) and `sks` retains all `m κ + 1` secret keys.
   `mkEncrypt F m` validates exact party arity (`pks.length = m κ + 1`, returning `none` on
   mismatch), encrypts `msg` under party `0`'s public key, encrypts `0` independently under each
   remaining public key, sums bodies modulo `q`, and returns `some` framed `MKCtResidues` word
   matching `mkFreshEncrypt` (`mkEncrypt_eq`). `passiveMKCorruptINDCPAGame` models static passive
   `(n - 1)`-corruption by giving the adversary `(pkWord, sks.tail)` while encrypting admissible
   `F.validMessages` challenges under `pkWord` alone; security
   (`passiveMK_indCPA_of_decisionModuleLWEWith`, and the all-honest
   `Encryption.INDCPAOn F.validMessages` corollary `mk_indCPAOn_of_decisionModuleLWEWith`) reduces
   to `PublicKey.indCPAOn_withAuxKey_of_keyIndistinguishable` and
   `PublicKey.Family.pk_indistinguishable`, introducing no new hardness assumption.
3. **End-to-end native multi-key BGV evaluation** (`mkBGVEvalPipelineResidues`,
   `mkBGVEvalPipelineResidues_eq`, `computableInPolyTime_mkBGVEvalPipelineResidues`): consumes
   `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Native.lean` by multiplying two multi-key
   ciphertexts via `mkBGVMulResidues` (`mkTensorMulResidues` followed by `mkRelinResidues`),
   scaling by a plaintext polynomial via `mkMulConstResidues`, lifting a single-key ciphertext via
   `mkOfSingleResidues`, and adding via `mkAddResidues`, with exact agreement on arbitrary
   `MKCiphertext n d q` inputs (including `mkFreshEncrypt` ciphertexts) for `d ≠ 0 → 0 < q` and a
   uniform `@[fun_prop]` polynomial-time witness.

## Scope

Non-interactive multi-key RLWE public-key encryption (`n = m κ + 1` independent key pairs, one
honest party, `m κ` static passive corruptions, covering `m κ = 0` as well), not shared-key
threshold FHE (`CslibFrontier/Crypto/Computational/RLWE/PublicKey/ThresholdFHE.lean`,
which aggregates shares under a common mask `a`).
There are no malicious-key zero-knowledge proofs, no adaptive corruption, no evaluation keys or
homomorphic multiplication/circular-security assumptions, and no partial-decryption oracle or
`IND-CPA^D` security notion. `mkKeyGen` reuses `PublicKey.Family.keyGen` directly for every party;
`passiveMKCorruptINDCPAGame` exposes the `m κ` corrupt parties' secret keys `sks.tail` rather than
internal random coins of `F.sampleS` / `F.sampleEPk`. `mkEncrypt` delegates single-party encryption
to `F.encrypt` (so plaintexts must satisfy `validMsgWord (F.d κ) (F.q κ)`; BFV callers scale
plaintexts by `BFV.delta q t` at `η = 1`, while BGV callers set `η = t` and encode via
`centerLiftPoly`), and enforces exact arity `m κ + 1` on the public-key list. `mkKeyGen` and
`mkEncrypt` are non-exposed; ordinary `module` importers
connect them to `PublicKey.Family.eval_keyGen` and `mkFreshEncrypt` through `eval_mkKeyGen`,
`isPPTOn_mkKeyGen`, `mkEncrypt_of_length_ne`, `mkEncrypt_eq`, and `isPPTOn_mkEncrypt`. Decryption
theorems are stated at the polynomial level for `mkFreshEncrypt`.

Headline results are registered in `CslibFrontierResults.Entries.MultiKeyRLWE`.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.mkFreshEncrypt`: algebraic non-interactive `n`-party multi-key
  fresh RLWE encryption under independent single-key public keys.
* `Cslib.Crypto.RLWE.PublicKey.encMKPublicKeys`,
  `Cslib.Crypto.RLWE.PublicKey.encMKSecretKeys`: bit-string encodings of public-key lists and
  secret-key lists (ciphertext words reuse `Cslib.Crypto.RLWE.MultiKey.encMKCtResidues`, with the
  exact `encProd encPolyVecResidues (encList encNat)` bit-string wire layout).
* `Cslib.Crypto.RLWE.PublicKey.mkKeyGen`, `Cslib.Crypto.RLWE.PublicKey.mkEncrypt`: word-level
  non-interactive `(m κ + 1)`-party multi-key key generation (public keys only in `pkWord`, all
  secret keys in `skWord`) and fail-closed arity-validated encryption.
* `Cslib.Crypto.RLWE.PublicKey.passiveMKCorruptINDCPAGame`: static-passive `(n - 1)`-corruption
  `IND-CPA` experiment exposing `(pkWord, sks.tail)` to the adversary.
* `Cslib.Crypto.RLWE.PublicKey.mkBGVEvalPipelineResidues`: end-to-end native multi-key BGV
  evaluation pipeline consuming `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Native.lean`.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.mkFreshEncrypt_phase_and_noise_le`: exact phase identity and
  `n * pkNoiseBound` `ℓ_∞` noise bound for `mkFreshEncrypt`.
* `Cslib.Crypto.RLWE.PublicKey.mkFresh_bgv_decrypt_eq`,
  `Cslib.Crypto.RLWE.PublicKey.mkFresh_bfv_decrypt_eq`,
  `Cslib.Crypto.RLWE.PublicKey.mkFresh_ckks_decrypt_error_le`: 1-round smudged multi-key BGV, BFV,
  and CKKS decryption correctness/error bounds for `mkFreshEncrypt`.
* `Cslib.Crypto.RLWE.PublicKey.eval_mkKeyGen`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_mkKeyGen`,
  `Cslib.Crypto.RLWE.PublicKey.mkEncrypt_of_length_ne`,
  `Cslib.Crypto.RLWE.PublicKey.mkEncrypt_eq`,
  `Cslib.Crypto.RLWE.PublicKey.isPPTOn_mkEncrypt`: semantic, arity-rejection, and uniform strict
  PPT interfaces for `mkKeyGen` and `mkEncrypt`.
* `Cslib.Crypto.RLWE.PublicKey.mkBGVEvalPipelineResidues_eq`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_mkBGVEvalPipelineResidues`: exact agreement on
  arbitrary `MKCiphertext` inputs (including `mkFreshEncrypt` ciphertexts) and uniform
  `@[fun_prop]` polynomial-time witness for `mkBGVEvalPipelineResidues`.
* `Cslib.Crypto.RLWE.PublicKey.passiveMK_indCPA_of_decisionModuleLWEWith`,
  `Cslib.Crypto.RLWE.PublicKey.mk_indCPAOn_of_decisionModuleLWEWith`: static-passive
  `(n - 1)`-corruption `IND-CPA` and all-honest `Encryption.INDCPAOn F.validMessages` of
  `(mkKeyGen F m, mkEncrypt F m)` from `DecisionModuleLWEWith`.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE.MultiKey Cslib.Negacyclic Cslib.Probability
open Turing.MultiTapeTM

/-! ### 1. Algebraic Non-Interactive Multi-Key Fresh Encryption -/

/-- Non-interactive `n`-party multi-key fresh RLWE encryption under independent single-key public
keys `pk : Fin n → Ciphertext d q`: places `(encryptDet η (pk i) (u i) (e0 i) (e1 i) 0)` in party
slot `i` (mask `(pk i).mask * u i + η • e0 i`) and sets the shared body to
`msg + ∑ i, ((pk i).body * u i + η • e1 i)`. -/
@[expose] def mkFreshEncrypt (η : ℕ) {n d q : ℕ} (pk : Fin n → Ciphertext d q)
    (msg : Negacyclic (ZMod q) d) (u e0 e1 : Fin n → Negacyclic (ZMod q) d) :
    MKCiphertext n d q where
  masks := fun i => (pk i).mask * u i + (η : ZMod q) • e0 i
  body := msg + ∑ i, ((pk i).body * u i + (η : ZMod q) • e1 i)

/-- Phase identity and `ℓ_∞` noise bound for `mkFreshEncrypt` under `n` independent honest
`keyGenDet` public keys: the total noise `∑ i, (e_pk i * u i + e1 i - e0 i * s i)` has every
coefficient bounded by `n * pkNoiseBound d B_s B_e B_u B_e'` (including `n = 0`). -/
theorem mkFreshEncrypt_phase_and_noise_le (η : ℕ) {n d q B_s B_e B_u B_e' : ℕ}
    (a : Fin n → Negacyclic (ZMod q) d) (s e_pk u e0 e1 : Fin n → Negacyclic ℤ d)
    (msg : Negacyclic (ZMod q) d) (pk : Fin n → Ciphertext d q)
    (hpk : ∀ i : Fin n, pk i = keyGenDet η (castPoly (s i)) (a i) (castPoly (e_pk i)))
    (hs : ∀ i r, |(s i).coeffs r| ≤ (B_s : ℤ))
    (he : ∀ i r, |(e_pk i).coeffs r| ≤ (B_e : ℤ))
    (hu : ∀ i r, |(u i).coeffs r| ≤ (B_u : ℤ))
    (he0 : ∀ i r, |(e0 i).coeffs r| ≤ (B_e' : ℤ))
    (he1 : ∀ i r, |(e1 i).coeffs r| ≤ (B_e' : ℤ)) :
    let v := ∑ i : Fin n, (e_pk i * u i + e1 i - e0 i * s i)
    (mkFreshEncrypt η pk msg (fun i => castPoly (u i)) (fun i => castPoly (e0 i))
      (fun i => castPoly (e1 i))).phase (fun i => castPoly (s i)) =
        msg + castPoly ((η : ℤ) • v) ∧
      ∀ r : Fin d, |v.coeffs r| ≤ (n * pkNoiseBound d B_s B_e B_u B_e' : ℕ) := by
  intro v
  refine ⟨?_, fun r => ?_⟩
  · have hsum : ∑ i : Fin n, ((pk i).body * castPoly (u i) + (η : ZMod q) • castPoly (e1 i)) -
        ∑ i : Fin n, ((pk i).mask * castPoly (u i) + (η : ZMod q) • castPoly (e0 i)) *
          castPoly (s i) = castPoly ((η : ℤ) • v) := by
      rw [← Finset.sum_sub_distrib]
      have hterm (i : Fin n) :
          (pk i).body * castPoly (u i) + (η : ZMod q) • castPoly (e1 i) -
            ((pk i).mask * castPoly (u i) + (η : ZMod q) • castPoly (e0 i)) * castPoly (s i) =
            castPoly ((η : ℤ) • (e_pk i * u i + e1 i - e0 i * s i)) := by
        have hph := phase_encryptDet_keyGenDet η (castPoly (s i)) (a i) (castPoly (e_pk i))
          (castPoly (u i)) (castPoly (e0 i)) (castPoly (e1 i)) 0
        rw [← hpk i] at hph
        simpa only [Ciphertext.phase, encryptDet, add_zero, BGV.castPoly_smul_nat, map_sub,
          map_add, map_mul] using hph
      simp_rw [hterm, ← map_sum, ← Finset.smul_sum]
      rfl
    simp only [MKCiphertext.phase, mkFreshEncrypt, add_sub_assoc, hsum]
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul] using
      Negacyclic.abs_sum_coeffs_le Finset.univ
        (fun i => e_pk i * u i + e1 i - e0 i * s i) r
        fun i _ => abs_pkNoise_le (hs i) (he i) (hu i) (he0 i) (he1 i) r

/-- **Multi-key BGV fresh decryption correctness** (`η = t`): encrypting `centerLiftPoly m` via
`mkFreshEncrypt` under `n` independent `keyGenDet` keys and running 1-round smudged
`MultiKey.bgvDecrypt` recovers `m` whenever
`2 * ((t / 2 + t * (n * pkNoiseBound d B_s B_e B_u B_e')) + t * n * B_sm) < q`. -/
theorem mkFresh_bgv_decrypt_eq {n d t q B_s B_e B_u B_e' B_sm : ℕ} [NeZero t]
    (a : Fin n → Negacyclic (ZMod q) d) (s e_pk u e0 e1 e_sm : Fin n → Negacyclic ℤ d)
    (m : Negacyclic (ZMod t) d) (pk : Fin n → Ciphertext d q)
    (hpk : ∀ i : Fin n, pk i = keyGenDet t (castPoly (s i)) (a i) (castPoly (e_pk i)))
    (hs : ∀ i r, |(s i).coeffs r| ≤ (B_s : ℤ))
    (he : ∀ i r, |(e_pk i).coeffs r| ≤ (B_e : ℤ))
    (hu : ∀ i r, |(u i).coeffs r| ≤ (B_u : ℤ))
    (he0 : ∀ i r, |(e0 i).coeffs r| ≤ (B_e' : ℤ))
    (he1 : ∀ i r, |(e1 i).coeffs r| ≤ (B_e' : ℤ))
    (hsm : ∀ i r, |(e_sm i).coeffs r| ≤ (B_sm : ℤ))
    (hq : 2 * ((t / 2 + t * (n * pkNoiseBound d B_s B_e B_u B_e')) + t * n * B_sm) < q) :
    let ct := mkFreshEncrypt t pk (castPoly (centerLiftPoly m))
      (fun i => castPoly (u i)) (fun i => castPoly (e0 i)) (fun i => castPoly (e1 i))
    MultiKey.bgvDecrypt t ct (fun i => mkPartial t ct i (castPoly (s i)) (e_sm i)) = m := by
  obtain ⟨hph, hbd⟩ := mkFreshEncrypt_phase_and_noise_le t a s e_pk u e0 e1
    (castPoly (centerLiftPoly m)) pk hpk hs he hu he0 he1
  let v := ∑ i : Fin n, (e_pk i * u i + e1 i - e0 i * s i)
  refine MultiKey.bgvDecrypt_correct (fun i => castPoly (s i)) _
    (centerLiftPoly m + (t : ℤ) • v) m e_sm
    (by rw [hph, map_add])
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
    (fun r => ?_) hsm hq
  have hm := abs_centerLiftPoly_le m r
  have hv : (t : ℤ) * |v.coeffs r| ≤ (t : ℤ) * (n * pkNoiseBound d B_s B_e B_u B_e' : ℕ) :=
    mul_le_mul_of_nonneg_left (hbd r) (Int.natCast_nonneg t)
  push_cast at hv
  have htri := abs_add_le ((centerLiftPoly m).coeffs r) ((t : ℤ) * v.coeffs r)
  rw [abs_mul, Int.abs_natCast] at htri
  simp only [coeffs_add, coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_mul]
  linarith

/-- **Multi-key BFV fresh decryption correctness** (`η = 1`): encrypting `BFV.delta q t • m_int`
via `mkFreshEncrypt` under `n` independent `keyGenDet` keys and running 1-round smudged
`MultiKey.bfvDecrypt` recovers `castPoly (q := t) m_int` via `MultiKey.bfvDecrypt_correct_int`
whenever `2 * (t * (n * pkNoiseBound d B_s B_e B_u B_e' + n * B_sm) + (q % t) * B_m) < q` (no
`[NeZero t]` required, and no spurious `t - 1` factor when `B_m < t - 1`). -/
theorem mkFresh_bfv_decrypt_eq {n d t q B_m B_s B_e B_u B_e' B_sm : ℕ}
    (a : Fin n → Negacyclic (ZMod q) d) (s e_pk u e0 e1 e_sm : Fin n → Negacyclic ℤ d)
    (m_int : Negacyclic ℤ d) (pk : Fin n → Ciphertext d q)
    (hpk : ∀ i : Fin n, pk i = keyGenDet 1 (castPoly (s i)) (a i) (castPoly (e_pk i)))
    (hm : ∀ r, |m_int.coeffs r| ≤ (B_m : ℤ))
    (hs : ∀ i r, |(s i).coeffs r| ≤ (B_s : ℤ))
    (he : ∀ i r, |(e_pk i).coeffs r| ≤ (B_e : ℤ))
    (hu : ∀ i r, |(u i).coeffs r| ≤ (B_u : ℤ))
    (he0 : ∀ i r, |(e0 i).coeffs r| ≤ (B_e' : ℤ))
    (he1 : ∀ i r, |(e1 i).coeffs r| ≤ (B_e' : ℤ))
    (hsm : ∀ i r, |(e_sm i).coeffs r| ≤ (B_sm : ℤ))
    (hq : 2 * (t * (n * pkNoiseBound d B_s B_e B_u B_e' + n * B_sm) + (q % t) * B_m) < q) :
    let ct := mkFreshEncrypt 1 pk (castPoly ((BFV.delta q t : ℤ) • m_int))
      (fun i => castPoly (u i)) (fun i => castPoly (e0 i)) (fun i => castPoly (e1 i))
    MultiKey.bfvDecrypt t ct (fun i => mkPartial 1 ct i (castPoly (s i)) (e_sm i)) =
      castPoly (q := t) m_int := by
  obtain ⟨hph, hbd⟩ := mkFreshEncrypt_phase_and_noise_le 1 a s e_pk u e0 e1
    (castPoly ((BFV.delta q t : ℤ) • m_int)) pk hpk hs he hu he0 he1
  exact MultiKey.bfvDecrypt_correct_int (fun i => castPoly (s i)) _ m_int _ e_sm
    (by simpa only [Nat.cast_one, one_smul, map_add] using hph) hm hbd hsm hq

/-- **Multi-key CKKS fresh approximate decryption error bound** (`η = 1`): encrypting an integer
encoding `v_msg` of `target` within `ε_m` via `mkFreshEncrypt` under `n` independent `keyGenDet`
keys and running 1-round smudged `MultiKey.mkCKKSDecrypt` recovers `target j` within
`(ε_m + d * n * (pkNoiseBound d B_s B_e B_u B_e' + B_sm)) / Δ`, provided the phase plus smudging
noise does not wrap around modulo `q` (`hnowrap`). -/
theorem mkFresh_ckks_decrypt_error_le {n d q B_s B_e B_u B_e' B_sm : ℕ}
    (hd : d ≠ 0) (j : Fin (d / 2)) {Δ ε_m : ℝ} (hΔ : 0 < Δ)
    (a : Fin n → Negacyclic (ZMod q) d) (s e_pk u e0 e1 e_sm : Fin n → Negacyclic ℤ d)
    (v_msg : Negacyclic ℤ d) (target : Fin (d / 2) → ℂ) (pk : Fin n → Ciphertext d q)
    (hpk : ∀ i : Fin n, pk i = keyGenDet 1 (castPoly (s i)) (a i) (castPoly (e_pk i)))
    (hs : ∀ i r, |(s i).coeffs r| ≤ (B_s : ℤ))
    (he : ∀ i r, |(e_pk i).coeffs r| ≤ (B_e : ℤ))
    (hu : ∀ i r, |(u i).coeffs r| ≤ (B_u : ℤ))
    (he0 : ∀ i r, |(e0 i).coeffs r| ≤ (B_e' : ℤ))
    (he1 : ∀ i r, |(e1 i).coeffs r| ≤ (B_e' : ℤ))
    (hsm : ∀ i r, |(e_sm i).coeffs r| ≤ (B_sm : ℤ))
    (hm : ‖CKKS.embedInt hd v_msg j - (Δ : ℂ) * target j‖ ≤ ε_m)
    (hnowrap : ∀ k : Fin d,
      |((v_msg + ∑ i : Fin n, (e_pk i * u i + e1 i - e0 i * s i)).coeffs k : ℝ)| +
        (n : ℝ) * (B_sm : ℝ) < (q : ℝ) / 2) :
    let ct := mkFreshEncrypt 1 pk (castPoly v_msg)
      (fun i => castPoly (u i)) (fun i => castPoly (e0 i)) (fun i => castPoly (e1 i))
    ‖mkCKKSDecrypt hd Δ ct (fun i => mkPartial 1 ct i (castPoly (s i)) (e_sm i)) j - target j‖ ≤
      (ε_m + (d : ℝ) * (n : ℝ) * ((pkNoiseBound d B_s B_e B_u B_e' : ℝ) + (B_sm : ℝ))) / Δ := by
  obtain ⟨hph, hbd⟩ := mkFreshEncrypt_phase_and_noise_le 1 a s e_pk u e0 e1
    (castPoly v_msg) pk hpk hs he hu he0 he1
  have hnoise_r (k : Fin d) :
      |((∑ i : Fin n, (e_pk i * u i + e1 i - e0 i * s i)).coeffs k : ℝ)| ≤
        (n : ℝ) * (pkNoiseBound d B_s B_e B_u B_e' : ℝ) := by
    exact_mod_cast hbd k
  have herr : ‖CKKS.embedInt hd (v_msg + ∑ i, (e_pk i * u i + e1 i - e0 i * s i)) j -
      (Δ : ℂ) * target j‖ ≤
      ε_m + (d : ℝ) * ((n : ℝ) * (pkNoiseBound d B_s B_e B_u B_e' : ℝ)) := by
    rw [show CKKS.embedInt hd (v_msg + ∑ i, (e_pk i * u i + e1 i - e0 i * s i)) j -
        (Δ : ℂ) * target j =
        (CKKS.embedInt hd v_msg j - (Δ : ℂ) * target j) +
          CKKS.embedInt hd (∑ i, (e_pk i * u i + e1 i - e0 i * s i)) j by
      simp only [map_add, Pi.add_apply]
      ring]
    exact (norm_add_le _ _).trans
      (add_le_add hm (CKKS.norm_embedInt_le hd _ hnoise_r j))
  refine (mkCKKSDecrypt_approx_error_le hd hΔ (fun i => castPoly (s i)) _ _ e_sm target
    (by simpa only [Nat.cast_one, one_smul, map_add] using hph) hsm hnowrap j herr).trans_eq ?_
  ring

/-! ### 2. Word-Level Non-Interactive Multi-Key PKE and Static-Passive `IND-CPA` Security -/

/-- Bit-string encoding of `n` independent parties' public-key words (`encList encBits`, each
encoded via `encodeCiphertext`; contains strictly public keys and zero secret-key material). -/
abbrev encMKPublicKeys : List (List Bool) ↪ List Bool :=
  encList encBits

/-- Bit-string encoding of `n` independent parties' secret-key words (`encList encBits`, each
encoded via `encList encNat`). -/
abbrev encMKSecretKeys : List (List Bool) ↪ List Bool :=
  encList encBits

/-- Internal bit-string encoding of corrupt `(pk_j, sk_j)` pairs used only inside the security
reduction. -/
private abbrev encMKCorruptViews : List (List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits encBits)

/-- `encMKCtResidues` preserves the exact bit-string wire layout of
`encProd encPolyVecResidues (encList encNat)`. -/
private theorem encMKCtResidues_eq_encProd (masks : List (List ℕ)) (body : List ℕ) :
    encMKCtResidues ⟨masks, body⟩ = encProd encPolyVecResidues (encList encNat) (masks, body) :=
  rfl

private def combineMKCtWord (d q : ℕ) (ct_h : List Bool) (cts_c : List (List Bool)) : List Bool :=
  let decs := (ct_h :: cts_c).map (decodeRLWEBatchResidues 1 d)
  let masks := decs.map fun k => padResidues d q (k.1.headD [])
  let bodies := decs.map fun k => k.2.headD []
  encMKCtResidues ⟨masks, sumResidues d q bodies⟩

private theorem combineMKCtWord_encodeCiphertext {d q : ℕ} [NeZero q]
    (ct_h : Ciphertext d q) (cts_c : List (Ciphertext d q)) :
    combineMKCtWord d q (encodeCiphertext ct_h) (cts_c.map encodeCiphertext) =
      encMKCtResidues
        ⟨polyResidues ct_h.mask.coeffs :: cts_c.map fun c => polyResidues c.mask.coeffs,
         polyResidues (ct_h.body + (cts_c.map Ciphertext.body).sum).coeffs⟩ := by
  have hdec : (encodeCiphertext ct_h :: cts_c.map encodeCiphertext).map
      (decodeRLWEBatchResidues 1 d) =
      (ct_h :: cts_c).map fun c =>
        ([polyResidues c.mask.coeffs], [polyResidues c.body.coeffs]) := by
    simp only [List.map_cons, List.map_map, Function.comp_def, decode_encodeCiphertext]
  simp only [combineMKCtWord, hdec, List.map_cons, List.map_map, Function.comp_def,
    List.headD_cons, padResidues_eq_polyResidues, decodePolyResidues_polyResidues]
  refine congrArg encMKCtResidues (MKCtResidues.ext rfl ?_)
  have hsb := sumResidues_eq (d := d) (q := q)
    ((ct_h :: cts_c).map fun c => polyResidues c.body.coeffs)
  simpa only [List.map_cons, List.map_map, Function.comp_def, List.sum_cons,
    decodePolyResidues_polyResidues] using hsb

/-- Non-interactive `(m κ + 1)`-party multi-key key generation: independently runs `F.keyGen κ`
for party `0` and `m κ` additional parties, returning
`(encMKPublicKeys (pk_0 :: rest.map Prod.fst), encMKSecretKeys (sk_0 :: rest.map Prod.snd))` so
the public key exposes strictly public keys (zero secret keys) and the secret key retains all
`m κ + 1` parties' secret keys. -/
noncomputable def mkKeyGen (F : Family) (m : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let (pk_h, sk_h) ← F.keyGen κ
  let rest ← OracleComp.replicate (m κ) (F.keyGen κ)
  return (encMKPublicKeys (pk_h :: rest.map Prod.fst),
          encMKSecretKeys (sk_h :: rest.map Prod.snd))

/-- Joint `(pkWord, skWord)` semantics of `mkKeyGen`: independently samples party `0`'s key pair
`(a_0, s_0, e_0)` and `m κ` additional key pairs via `PublicKey.Family.eval_keyGen`, returning
`(encMKPublicKeys (encodeCiphertext pk_0 :: rest.map Prod.fst),
encMKSecretKeys (encList encNat s_0 :: rest.map Prod.snd))`. -/
theorem eval_mkKeyGen (F : Family) (m : ℕ → ℕ) (κ : ℕ) :
    let d := F.d κ
    let q := F.q κ
    let η := F.η κ
    ProbComp.eval (mkKeyGen F m κ) = do
      let a_h ← ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (κ + d + q.size) q))
      let s_h ← ProbComp.eval (F.sampleS κ)
      let e_h ← ProbComp.eval (F.sampleEPk κ)
      let rest ← ProbComp.eval (OracleComp.replicate (m κ) (F.keyGen κ))
      let pk_h := encodeCiphertext (keyGenDet η (decodePolyResidues d q s_h)
        (decodePolyResidues d q a_h) (decodePolyResidues d q e_h))
      return (encMKPublicKeys (pk_h :: rest.map Prod.fst),
              encMKSecretKeys (encList encNat s_h :: rest.map Prod.snd)) := by
  unfold mkKeyGen
  simp only [pmf_norm, Family.eval_keyGen]

/-- `mkKeyGen` is uniform strict PPT when parameters (`d, m` unary; `q, η` binary) are
polynomial-time and the key samplers `sampleS, sampleEPk` are uniform strict PPT. -/
theorem isPPTOn_mkKeyGen {F : Family} {m : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (mkKeyGen F m) := by
  have hkg := Family.isPPTOn_keyGen hd hq hη hS hEPk
  have _ := hkg.replicate hm
  realize_ppt [mkKeyGen]

/-- Fail-closed non-interactive `(m κ + 1)`-party multi-key encryption under a public-key list
word `pkWord` (containing ONLY public keys): validates `pks.length = m κ + 1` (returning `none` on
any arity mismatch), encrypts `msg` under party `0`'s public key via `F.encrypt`, encrypts the
canonical zero plaintext `encList encNat (List.replicate (F.d κ) 0)` independently under each
remaining public key, sums bodies modulo `q`, and returns
`some (encMKCtResidues ⟨mask_0 :: masks_rest, body_sum⟩)`. -/
noncomputable def mkEncrypt (F : Family) (m : ℕ → ℕ) (κ : ℕ) (pkWord msg : List Bool) :
    ProbComp (Option (List Bool)) := do
  let pks := (Decoder.list Decoder.bits).decode pkWord
  if pks.length = m κ + 1 then
    let ct_h ← F.encrypt κ (pks.headD []) msg
    let cts_c ← pks.tail.mapM fun pk =>
      F.encrypt κ pk (encList encNat (List.replicate (F.d κ) 0))
    return some (combineMKCtWord (F.d κ) (F.q κ) ct_h cts_c)
  else
    return none

/-- `mkEncrypt` rejects any encoded public-key list whose length differs from `m κ + 1` with
`pure none`. -/
theorem mkEncrypt_of_length_ne (F : Family) (m : ℕ → ℕ) (κ : ℕ) (pks : List (List Bool))
    (msg : List Bool) (hne : pks.length ≠ m κ + 1) :
    mkEncrypt F m κ (encMKPublicKeys pks) msg = pure none := by
  simp [mkEncrypt, encMKPublicKeys, Decoder.decode_enc, hne]

private theorem eval_mapM_encrypt_zero (F : Family) (κ : ℕ)
    (pks_c : List (Ciphertext (F.d κ) (F.q κ))) :
    ProbComp.eval ((pks_c.map encodeCiphertext).mapM
        fun pk => F.encrypt κ pk (encList encNat (List.replicate (F.d κ) 0))) =
      (ProbComp.eval (OracleComp.replicate pks_c.length do
        let u ← F.sampleU κ
        let e0 ← F.sampleE0 κ
        let e1 ← F.sampleE1 κ
        return (u, e0, e1))).map fun rs =>
        List.ofFn fun j : Fin pks_c.length =>
          let dec := decodePolyResidues (F.d κ) (F.q κ)
          let r := rs.getD j.val ([], [], [])
          encodeCiphertext (encryptDet (F.η κ) (pks_c.getD j.val 0)
            (dec r.1) (dec r.2.1) (dec r.2.2) 0) := by
  induction pks_c with
  | nil => simp [pmf_norm]
  | cons p ps ih =>
    simp only [List.map_cons, List.mapM_cons, List.length_cons, OracleComp.replicate_succ,
      pmf_norm, Family.eval_encrypt _ _ _ _ validMsgWord_replicate_zero, Decoder.decode_enc,
      decodePolyResidues_replicate_zero, ih, Function.comp_def, PMF.map]
    refine congrArg _ (funext fun u => congrArg _ (funext fun e0 => congrArg _ (funext fun e1 =>
      congrArg _ (funext fun rs => congrArg PMF.pure ?_))))
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    cases i with
    | zero => simp
    | succ i' => simp

/-- Exact semantics of `mkEncrypt` on `m κ + 1` encoded public keys (`pks_c.length = m κ`) and a
canonical plaintext word `msg`: matches `some` of `mkFreshEncrypt` on the `pks_c.length + 1`
independent public keys (party `0` receives `msg`, remaining parties receive `0`). -/
theorem mkEncrypt_eq (F : Family) (m : ℕ → ℕ) (κ : ℕ) (pk_h : Ciphertext (F.d κ) (F.q κ))
    (pks_c : List (Ciphertext (F.d κ) (F.q κ))) (hlen : pks_c.length = m κ) (msg : List Bool)
    (hmsg : validMsgWord (F.d κ) (F.q κ) msg = true) :
    let pkWord := encMKPublicKeys (encodeCiphertext pk_h :: pks_c.map encodeCiphertext)
    ProbComp.eval (mkEncrypt F m κ pkWord msg) =
      do
        let u_h ← ProbComp.eval (F.sampleU κ)
        let e0_h ← ProbComp.eval (F.sampleE0 κ)
        let e1_h ← ProbComp.eval (F.sampleE1 κ)
        let rs_c ← ProbComp.eval (OracleComp.replicate pks_c.length do
          let u ← F.sampleU κ
          let e0 ← F.sampleE0 κ
          let e1 ← F.sampleE1 κ
          return (u, e0, e1))
        let dec := decodePolyResidues (F.d κ) (F.q κ)
        let mP := dec ((Decoder.list Decoder.nat).decode msg)
        let pks : Fin (pks_c.length + 1) → Ciphertext (F.d κ) (F.q κ) :=
          Fin.cons pk_h fun j => pks_c.getD j.val 0
        let us := Fin.cons (dec u_h) fun j => dec (rs_c.getD j.val ([], [], [])).1
        let e0s := Fin.cons (dec e0_h) fun j =>
          let (_, e0, _) := rs_c.getD j.val ([], [], [])
          dec e0
        let e1s := Fin.cons (dec e1_h) fun j =>
          let (_, _, e1) := rs_c.getD j.val ([], [], [])
          dec e1
        let mkCt := mkFreshEncrypt (F.η κ) pks mP us e0s e1s
        return some (encMKCtResidues (mkCtResidues mkCt)) := by
  intro pkWord
  unfold mkEncrypt
  have hcond : (encodeCiphertext pk_h :: pks_c.map encodeCiphertext).length = m κ + 1 := by
    simp [hlen]
  simp only [pkWord, encMKPublicKeys, Decoder.decode_enc]
  rw [ite_eq_left hcond]
  simp only [List.headD_cons, List.tail_cons, pmf_norm, Family.eval_encrypt _ _ _ _ hmsg,
    eval_mapM_encrypt_zero, Function.comp_def, PMF.map]
  refine congrArg _ (funext fun u_h => congrArg _ (funext fun e0_h =>
    congrArg _ (funext fun e1_h => congrArg _ (funext fun rs_c => congrArg PMF.pure ?_))))
  let cts : List (Ciphertext (F.d κ) (F.q κ)) := List.ofFn fun j : Fin pks_c.length =>
    encryptDet (F.η κ) (pks_c.getD j.val 0)
      (decodePolyResidues (F.d κ) (F.q κ) (rs_c.getD j.val ([], [], [])).1)
      (decodePolyResidues (F.d κ) (F.q κ) (rs_c.getD j.val ([], [], [])).2.1)
      (decodePolyResidues (F.d κ) (F.q κ) (rs_c.getD j.val ([], [], [])).2.2) 0
  rw [show (List.ofFn fun j : Fin pks_c.length => encodeCiphertext
      (encryptDet (F.η κ) (pks_c.getD j.val 0)
        (decodePolyResidues (F.d κ) (F.q κ) (rs_c.getD j.val ([], [], [])).1)
        (decodePolyResidues (F.d κ) (F.q κ) (rs_c.getD j.val ([], [], [])).2.1)
        (decodePolyResidues (F.d κ) (F.q κ) (rs_c.getD j.val ([], [], [])).2.2) 0)) =
      cts.map encodeCiphertext by simp [cts, List.map_ofFn, Function.comp_def]]
  rw [combineMKCtWord_encodeCiphertext]
  refine congrArg some (congrArg encMKCtResidues (MKCtResidues.ext ?_ ?_))
  · refine List.ext_getElem (by simp [cts, mkCtResidues, polyVecResidues]) fun i hi _ => ?_
    cases i with
    | zero => simp [mkCtResidues, polyVecResidues, mkFreshEncrypt, encryptDet]
    | succ i' => simp [cts, mkCtResidues, polyVecResidues, mkFreshEncrypt, encryptDet]
  · refine congrArg (fun p : Negacyclic (ZMod (F.q κ)) (F.d κ) => polyResidues p.coeffs) ?_
    simp only [cts, mkFreshEncrypt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, encryptDet,
      add_zero, List.map_ofFn, Function.comp_def, List.sum_ofFn]
    abel

private theorem isPPTOn_encryptTailZeros {F : Family}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1) :
    IsPPTOn (encProd encUnary (encList encBits)) (encList encBits) (fun p =>
      p.2.mapM fun pk => F.encrypt p.1 pk (encList encNat (List.replicate (F.d p.1) 0))) := by
  have henc := Family.isPPTOn_encrypt hd hq hη hU hE0 hE1
  refine IsPPTOn.mapMWith (element := encBits) ?_ ?_
  · have hm0 : ComputableInPolyTime
        (fun x : (ℕ × List (List Bool)) × List Bool =>
          encList encNat (List.replicate (F.d x.1.1) 0))
        (encProd (encProd encUnary (encList encBits)) encBits) encBits :=
      (by realize_ppt : ComputableInPolyTime
        (fun x : (ℕ × List (List Bool)) × List Bool => List.replicate (F.d x.1.1) 0)
        (encProd (encProd encUnary (encList encBits)) encBits) (encList encNat)).encoding_comp
    have hprep : ComputableInPolyTime
        (fun x : (ℕ × List (List Bool)) × List Bool =>
          (x.1.1, x.2, encList encNat (List.replicate (F.d x.1.1) 0)))
        (encProd (encProd encUnary (encList encBits)) encBits) (encKeyedInput encBits) := by
      realize_ppt
    exact henc.preprocess hprep
  · realize_ppt

private theorem computableInPolyTime_combineMKCtWord {F : Family}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) :
    ComputableInPolyTime
      (fun y : (ℕ × List Bool) × List (List Bool) =>
        combineMKCtWord (F.d y.1.1) (F.q y.1.1) y.1.2 y.2)
      (encProd (encProd encUnary encBits) (encList encBits)) encBits := by
  realize_ppt [combineMKCtWord, sumResidues]

/-- `mkEncrypt` is uniform strict PPT when parameters (`d, m` unary; `q, η` binary) are
polynomial-time and the encryption samplers `sampleU, sampleE0, sampleE1` are uniform strict PPT.
-/
theorem isPPTOn_mkEncrypt {F : Family} {m : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1) :
    IsPPTOn (encKeyedInput encBits) (encOption encBits)
      (fun ⟨κ, pkWord, msg⟩ => mkEncrypt F m κ pkWord msg) := by
  have henc := Family.isPPTOn_encrypt hd hq hη hU hE0 hE1
  have hct_h : IsPPTOn (encKeyedInput encBits) encBits
      (fun p => F.encrypt p.1 (((Decoder.list Decoder.bits).decode p.2.1).headD []) p.2.2) :=
    henc.preprocess (by realize_ppt : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (p.1, ((Decoder.list Decoder.bits).decode p.2.1).headD [], p.2.2))
      (encKeyedInput encBits) (encKeyedInput encBits))
  have hzeros : IsPPTOn (encProd (encKeyedInput encBits) encBits) (encList encBits) (fun x =>
      ((Decoder.list Decoder.bits).decode x.1.2.1).tail.mapM
        fun pk => F.encrypt x.1.1 pk (encList encNat (List.replicate (F.d x.1.1) 0))) :=
    (isPPTOn_encryptTailZeros hd hq hη hU hE0 hE1).preprocess (by realize_ppt : ComputableInPolyTime
      (fun x : (ℕ × List Bool × List Bool) × List Bool =>
        (x.1.1, ((Decoder.list Decoder.bits).decode x.1.2.1).tail))
      (encProd (encKeyedInput encBits) encBits) (encProd encUnary (encList encBits)))
  have hcomb : ComputableInPolyTime
      (fun y : ((ℕ × List Bool × List Bool) × List Bool) × List (List Bool) =>
        some (combineMKCtWord (F.d y.1.1.1) (F.q y.1.1.1) y.1.2 y.2))
      (encProd (encProd (encKeyedInput encBits) encBits) (encList encBits))
      (encOption encBits) := by
    have _ := computableInPolyTime_combineMKCtWord hd hq
    realize_ppt
  have hrest : IsPPTOn (encProd (encKeyedInput encBits) encBits) (encOption encBits) (fun x => do
      let cts_c ← ((Decoder.list Decoder.bits).decode x.1.2.1).tail.mapM
        fun pk => F.encrypt x.1.1 pk (encList encNat (List.replicate (F.d x.1.1) 0))
      return some (combineMKCtWord (F.d x.1.1) (F.q x.1.1) x.2 cts_c)) :=
    (IsPPTOn.map_with
      (input := encProd (encKeyedInput encBits) encBits)
      (left := encList encBits) (right := encOption encBits)
      (f := fun x cts_c => some (combineMKCtWord (F.d x.1.1) (F.q x.1.1) x.2 cts_c))
      hzeros hcomb).congr fun _ => by simp only [pmf_norm, PMF.map]
  have hsome : IsPPTOn (encKeyedInput encBits) (encOption encBits) (fun p => do
      let ct_h ← F.encrypt p.1 (((Decoder.list Decoder.bits).decode p.2.1).headD []) p.2.2
      let cts_c ← ((Decoder.list Decoder.bits).decode p.2.1).tail.mapM
        fun pk => F.encrypt p.1 pk (encList encNat (List.replicate (F.d p.1) 0))
      return some (combineMKCtWord (F.d p.1) (F.q p.1) ct_h cts_c)) :=
    (hct_h.bind_with (second := fun p ct_h => do
      let cts_c ← ((Decoder.list Decoder.bits).decode p.2.1).tail.mapM
        fun pk => F.encrypt p.1 pk (encList encNat (List.replicate (F.d p.1) 0))
      return some (combineMKCtWord (F.d p.1) (F.q p.1) ct_h cts_c))
      hrest).congr fun _ => by simp only [pmf_norm]
  have hcond : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        decide (((Decoder.list Decoder.bits).decode p.2.1).length = m p.1 + 1))
      (encKeyedInput encBits) encBool := by realize_ppt
  exact (IsPPTOn.ite hcond hsome
      ((ComputableInPolyTime.const (encIn := encKeyedInput encBits) (encOut := encOption encBits)
        (none : Option (List Bool))).isPPTOn)).congr
    fun ⟨κ, pkWord, msg⟩ => by simp only [mkEncrypt]

/-- Static-passive `(n - 1)`-corruption `IND-CPA` game for non-interactive multi-key encryption
`(mkKeyGen F m, mkEncrypt F m)`: runs `mkKeyGen F m κ` to obtain `(pkWord, skWord)` (where
`pkWord` contains ONLY public keys), hands the adversary `(pkWord, encMKSecretKeys sks.tail)`
(exposing all `m κ` statically corrupted parties' secret keys, keeping party `0`'s secret key
hidden), enforces `F.validMessages` on the challenge pair (returning `false` if inadmissible),
encrypts the chosen challenge message under `pkWord` alone via `mkEncrypt F m`, and returns the
adversary's guess on `encOption encBits ct?`. -/
noncomputable def passiveMKCorruptINDCPAGame (F : Family) (m : ℕ → ℕ)
    (adversary : Encryption.AdversaryOf (List Bool)) (bit : Bool) (κ : ℕ) : ProbComp Bool := do
  let (pkWord, skWord) ← mkKeyGen F m κ
  let sks := (Decoder.list Decoder.bits).decode skWord
  let advView := encProd encBits encBits (pkWord, encMKSecretKeys sks.tail)
  let choice ← adversary.choose κ advView
  if F.validMessages κ pkWord choice.msg₀ choice.msg₁ then
    let ct? ← mkEncrypt F m κ pkWord (if bit then choice.msg₁ else choice.msg₀)
    adversary.guess κ choice.state (encOption encBits ct?)
  else
    return false

private noncomputable def passiveViewKeyGen (F : Family) (m : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let (pk_h, sk_h) ← F.keyGen κ
  let corr ← OracleComp.replicate (m κ) (F.keyGen κ)
  return (encProd encBits encBits (encMKCorruptViews corr, pk_h), sk_h)

private def viewFromAux (auxPk : List Bool) : List Bool :=
  let (aux, pk_h) := (Decoder.pair Decoder.bits Decoder.bits).decode auxPk
  let corr := (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)).decode aux
  encProd encBits encBits
    (encMKPublicKeys (pk_h :: corr.map Prod.fst), encMKSecretKeys (corr.map Prod.snd))

private noncomputable def mkRedAdv (F : Family) (adversary : Encryption.AdversaryOf (List Bool)) :
    Encryption.AdversaryOf (List Bool) where
  choose κ auxPk := do
    let c ← adversary.choose κ (viewFromAux auxPk)
    return ⟨c.toMessagePair, encProd encBits encBits (auxPk, c.state)⟩
  guess κ st' ct_h := do
    let (auxPk, st) := (Decoder.pair Decoder.bits Decoder.bits).decode st'
    let aux := ((Decoder.pair Decoder.bits Decoder.bits).decode auxPk).1
    let corr := (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)).decode aux
    let cts_c ← (corr.map Prod.fst).mapM fun pk =>
      F.encrypt κ pk (encList encNat (List.replicate (F.d κ) 0))
    adversary.guess κ st (encOption encBits (some (combineMKCtWord (F.d κ) (F.q κ) ct_h cts_c)))

private theorem isPPT_mkRedAdv {F : Family} (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    {adversary : Encryption.AdversaryOf (List Bool)} (hadversary : adversary.IsPPT encBits) :
    (mkRedAdv F adversary).IsPPT encBits :=
  { choose := by
      have hch := hadversary.choose.on.preprocess (by realize_ppt [viewFromAux] :
        ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, viewFromAux p.2))
          (encProd encUnary encBits) (encProd encUnary encBits))
      have hdecC : ComputableInPolyTime (fun c : Encryption.ChoiceOut (List Bool) =>
          (c.toMessagePair, c.state)) (Encryption.encChoiceOut encBits)
          (encProd (encMessagePair encBits) encBits) := .of_eq fun _ => rfl
      have htoM := (ComputableInPolyTime.fst' hdecC).comp
        (ComputableInPolyTime.snd' (enc₁ := encProd encUnary encBits) .id')
      have _ := (ComputableInPolyTime.snd' hdecC).comp
        (ComputableInPolyTime.snd' (enc₁ := encProd encUnary encBits) .id')
      exact (hch.map_with
        (f := fun p c => ⟨c.toMessagePair, encProd encBits encBits (p.2, c.state)⟩)
        (Encryption.encChoiceOut_mk_polyTime encBits htoM (by realize_ppt))).congr
        fun _ => by simp only [mkRedAdv, bind_pure_comp]
    guess := by
      have hzeros_g := (isPPTOn_encryptTailZeros hd hq hη hU hE0 hE1).preprocess (by realize_ppt :
        ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => (p.1,
          ((Decoder.list (Decoder.pair Decoder.bits Decoder.bits)).decode
            ((Decoder.pair Decoder.bits Decoder.bits).decode
              ((Decoder.pair Decoder.bits Decoder.bits).decode p.2.1).1).1).map Prod.fst))
          Encryption.encGuessInput (encProd encUnary (encList encBits)))
      have _ := computableInPolyTime_combineMKCtWord hd hq
      exact (hzeros_g.bind_with ((hadversary.guess.preprocess (by realize_ppt :
        ComputableInPolyTime (fun x : (ℕ × List Bool × List Bool) × List (List Bool) => (x.1.1,
          ((Decoder.pair Decoder.bits Decoder.bits).decode x.1.2.1).2,
          encOption encBits (some (combineMKCtWord (F.d x.1.1) (F.q x.1.1) x.1.2.2 x.2))))
          (encProd Encryption.encGuessInput (encList encBits)) Encryption.encGuessInput)).congr
        fun _ => rfl)).congr fun _ => rfl }

/-- **Static-passive `(n - 1)`-corruption chosen-message security of non-interactive multi-key RLWE
public-key encryption** (`n = m κ + 1` independent key pairs, one honest party, `m κ` static
passive corruptions): under the same rank-one one-sample and two-sample `DecisionModuleLWEWith`
assumptions as `PublicKey.Family`, with `η` coprime to `q` and uniform strict PPT samplers,
`passiveMKCorruptINDCPAGame F m` is computationally indistinguishable between `bit = false` and
`bit = true` even when the adversary receives all `m κ` corrupt parties' secret keys alongside
`pkWord`. -/
theorem passiveMK_indCPA_of_decisionModuleLWEWith {F : Family} {m : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hpk : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Game.Indistinguishable
      (fun adv κ => ProbComp.eval (passiveMKCorruptINDCPAGame F m adv false κ))
      (fun adv κ => ProbComp.eval (passiveMKCorruptINDCPAGame F m adv true κ))
      (Encryption.AdversaryOf.IsPPT encBits) := by
  let sampleAux (κ : ℕ) := encMKCorruptViews <$> OracleComp.replicate (m κ) (F.keyGen κ)
  let post (κ : ℕ) (pk_h : List Bool) := (fun aux => encProd encBits encBits (aux, pk_h)) <$>
    sampleAux κ
  have _ := (Family.isPPTOn_keyGen hd hq hη hS hEPk).replicate hm
  have haux_ppt : IsPPTOn encUnary encBits sampleAux := by realize_ppt [sampleAux]
  have hpost_ppt : IsPPT encBits post := by realize_ppt [post]
  have hkey_ind : ComputationallyIndistinguishable
      (fun κ => (ProbComp.eval (passiveViewKeyGen F m κ)).map Prod.fst)
      (fun κ => (ProbComp.eval (sampleAux κ)).bind fun aux =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
          encProd encBits encBits (aux, pk)) := by
    convert (Family.pk_indistinguishable hq hη hcop hpk).bind hpost_ppt using 1
    · exact funext fun κ => by
        unfold passiveViewKeyGen; simp only [post, sampleAux, pmf_norm, PMF.map]
    · exact funext fun κ => by simp only [post, pmf_norm, PMF.map]; rw [PMF.bind_comm]
  have hbase := indCPAOn_withAuxKey_of_keyIndistinguishable (passiveViewKeyGen F m) sampleAux
    haux_ppt hkey_ind hd hq hη hU hE0 hE1 hcop henc
  intro adversary hadversary
  have hgame (bit : Bool) (κ : ℕ) :
      ProbComp.eval (passiveMKCorruptINDCPAGame F m adversary bit κ) =
        ProbComp.eval (Encryption.gameOn F.validMessages (passiveViewKeyGen F m)
          (encryptWithAuxKey F) (mkRedAdv F adversary) bit κ) := by
    unfold passiveMKCorruptINDCPAGame Encryption.gameOn mkKeyGen passiveViewKeyGen
      mkEncrypt encryptWithAuxKey Family.validMessages
    simp only [mkRedAdv, viewFromAux, pmf_norm, encMKPublicKeys, encMKSecretKeys, encMKCorruptViews,
      Decoder.decode_enc, List.tail_cons, List.headD_cons]
    refine congrArg _ (funext fun kp => PMF.ext fun b => ?_)
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun corr => ?_
    by_cases hcorr : corr ∈ (ProbComp.eval (OracleComp.replicate (m κ) (F.keyGen κ))).support
    · have hlen : corr.length = m κ := ((ProbComp.mem_support_replicate_iff _ _ _).mp hcorr).1
      refine congrArg _ (congrFun (congrArg DFunLike.coe ?_) b)
      refine congrArg _ (funext fun choice => ?_)
      simp only [List.length_cons, List.length_map, hlen, ↓reduceIte]
      split_ifs <;> simp only [pmf_norm]
    · simp [not_not.mp ((PMF.mem_support_iff _ _).not.mp hcorr)]
  simpa only [hgame] using
    hbase (mkRedAdv F adversary) (isPPT_mkRedAdv hd hq hη hU hE0 hE1 hadversary)

/-- **All-honest chosen-message security of non-interactive multi-key RLWE public-key
encryption**: immediate corollary of `passiveMK_indCPA_of_decisionModuleLWEWith` for
`(mkKeyGen F m, mkEncrypt F m)` (wrapping the `Option (List Bool)` ciphertext via
`encOption encBits`) when no secret keys are exposed. -/
theorem mk_indCPAOn_of_decisionModuleLWEWith {F : Family} {m : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hpk : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn F.validMessages encBits (mkKeyGen F m)
      (fun κ pk msg => encOption encBits <$> mkEncrypt F m κ pk msg) := by
  intro adversary hadversary
  let lifted : Encryption.AdversaryOf (List Bool) :=
    { choose := fun κ advView =>
        adversary.choose κ ((Decoder.pair Decoder.bits Decoder.bits).decode advView).1
      guess := adversary.guess }
  have hlifted : lifted.IsPPT encBits :=
    ⟨(hadversary.choose.on.preprocess (by
      realize_ppt : ComputableInPolyTime
        (fun p : ℕ × List Bool => (p.1, ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).1))
        (encProd encUnary encBits) (encProd encUnary encBits))).isPPT, hadversary.guess⟩
  have hgame (bit : Bool) (κ : ℕ) :
      ProbComp.eval (Encryption.gameOn F.validMessages (mkKeyGen F m)
          (fun κ pk msg => encOption encBits <$> mkEncrypt F m κ pk msg) adversary bit κ) =
        ProbComp.eval (passiveMKCorruptINDCPAGame F m lifted bit κ) := by
    unfold Encryption.gameOn passiveMKCorruptINDCPAGame Family.validMessages
    simp only [lifted, pmf_norm, Decoder.decode_enc]
    refine congrArg _ (funext fun kp => congrArg _ (funext fun choice => ?_))
    split_ifs <;> simp [pmf_norm]
  simpa only [hgame] using
    passiveMK_indCPA_of_decisionModuleLWEWith hd hq hη hm hS hEPk hU hE0 hE1 hcop hpk henc
      lifted hlifted

/-! ### 3. End-to-End Native Multi-Key BGV Evaluation Pipeline -/

/-- End-to-end native multi-key BGV evaluation pipeline over `MKCtResidues`: multiplies `ct₁` and
`ct₂` via `mkBGVMulResidues` (`mkTensorMulResidues` followed by `mkRelinResidues`), scales the
product by plaintext polynomial `c` via `mkMulConstResidues`, lifts a single-key ciphertext `ctS`
into party slot `i` via `mkOfSingleResidues`, and adds the two via `mkAddResidues`. -/
@[expose] def mkBGVEvalPipelineResidues (n d q b ℓ i : ℕ) (a' : List (List ℕ))
    (rks : List MKRelinKeyResidues) (c : List ℕ) (ct₁ ct₂ : MKCtResidues)
    (ctS : List ℕ × List ℕ) : MKCtResidues :=
  let prod := mkBGVMulResidues d q b ℓ a' rks ct₁ ct₂
  let scaled := mkMulConstResidues d q c prod
  let lifted := mkOfSingleResidues n d i ctS
  mkAddResidues q scaled lifted

/-- Exact agreement of `mkBGVEvalPipelineResidues` with the algebraic multi-key BGV pipeline on
arbitrary `MKCiphertext n d q` inputs (including `mkFreshEncrypt` ciphertexts) and a single-key
ciphertext `ctS` (whenever `d ≠ 0 → 0 < q`). -/
theorem mkBGVEvalPipelineResidues_eq {n d q ℓ : ℕ}
    (hq : d ≠ 0 → 0 < q) (b : ℕ) (i : Fin n)
    (a' : Fin ℓ → Negacyclic (ZMod q) d) (rks : Fin n → MKRelinKey d q ℓ)
    (c : Negacyclic (ZMod q) d) (ct₁ ct₂ : MKCiphertext n d q) (ctS : Ciphertext d q) :
    mkBGVEvalPipelineResidues n d q b ℓ i.val
        (polyVecResidues fun m => (a' m).coeffs)
        (List.ofFn fun j => mkRelinKeyResidues (rks j))
        (polyResidues c.coeffs) (mkCtResidues ct₁) (mkCtResidues ct₂) (ctResidues ctS) =
      mkCtResidues
        (((bgvMul b a' rks ct₁ ct₂).mulConst c).add (MKCiphertext.ofSingle i ctS)) := by
  dsimp only [mkBGVEvalPipelineResidues]
  rw [mkBGVMulResidues_eq (fun hd _ => hq hd), mkMulConstResidues_eq (fun h1 => hq (by omega)),
    mkOfSingleResidues_eq, mkAddResidues_eq hq]

/-- `mkBGVEvalPipelineResidues` is computable in uniform polynomial time with unary `n`, `d` and
binary `q`, `b`, `ℓ`, `i`, `a'`, `rks`, `c`, `ct₁`, `ct₂`, and `ctS`. -/
@[fun_prop]
theorem computableInPolyTime_mkBGVEvalPipelineResidues {α : Type} {enc : α ↪ List Bool}
    {n d q b ℓ i : α → ℕ} {a' : α → List (List ℕ)} {rks : α → List MKRelinKeyResidues}
    {c : α → List ℕ} {ct₁ ct₂ : α → MKCtResidues} {ctS : α → List ℕ × List ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hi : ComputableInPolyTime i enc encNat)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hrks : ComputableInPolyTime rks enc (encList encMKRelinKeyResidues))
    (hc : ComputableInPolyTime c enc (encList encNat))
    (h₁ : ComputableInPolyTime ct₁ enc encMKCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encMKCtResidues)
    (hctS : ComputableInPolyTime ctS enc encCtResidues) :
    ComputableInPolyTime (fun x => mkBGVEvalPipelineResidues (n x) (d x) (q x) (b x) (ℓ x)
      (i x) (a' x) (rks x) (c x) (ct₁ x) (ct₂ x) (ctS x)) enc encMKCtResidues :=
  computableInPolyTime_mkAddResidues hq
    (computableInPolyTime_mkMulConstResidues hd hq hc
      (computableInPolyTime_mkBGVMulResidues hd hq hb hℓ ha' hrks h₁ h₂))
    (computableInPolyTime_mkOfSingleResidues hn hd hi hctS)

/-! ### 4. Concrete Closed Witnesses -/

-- W1a: Power-of-two cyclotomic `PublicKey.Family` instances (`d κ = 2 ^ Nat.size (κ + 1)`,
-- `q κ = 288 * (d κ) ^ 3 + 1`, binary samplers) separating BFV (`η = 1`) and BGV (`η = 3`,
-- coprime to `q κ` since `q κ % 3 = 1`): each clears its matching multi-key noise budget for
-- `n = m κ + 1 = κ + 1` parties at `t = 3, B_sm = 1, B_m = 2`, and instantiates
-- `isPPTOn_mkKeyGen`, `isPPTOn_mkEncrypt`, `passiveMK_indCPA_of_decisionModuleLWEWith`, and
-- `mk_indCPAOn_of_decisionModuleLWEWith` (`hpk` and `henc` remain assumed hardness hypotheses).
private example :
    let FBfv : Family :=
      { d := fun κ => 2 ^ Nat.size (κ + 1)
        q := fun κ => 288 * (2 ^ Nat.size (κ + 1)) ^ 3 + 1
        η := fun _ => 1
        sampleS := fun κ => OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleEPk := fun κ =>
          OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleU := fun κ => OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleE0 := fun κ =>
          OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleE1 := fun κ =>
          OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2) }
    let FBgv : Family := { FBfv with η := fun _ => 3 }
    IsPPTOn encUnary (encProd encBits encBits) (mkKeyGen FBfv (fun κ => κ)) ∧
      IsPPTOn encUnary (encProd encBits encBits) (mkKeyGen FBgv (fun _ => 0)) ∧
      IsPPTOn (encKeyedInput encBits) (encOption encBits)
        (fun ⟨κ, pkW, msg⟩ => mkEncrypt FBfv (fun κ => κ) κ pkW msg) ∧
      (∀ κ, Irreducible ((Polynomial.X : Polynomial ℚ) ^ (FBfv.d κ) + 1)) ∧
      (∀ κ,
        let n := κ + 1
        let B := n * pkNoiseBound (FBfv.d κ) 1 1 1 1
        2 * ((3 / 2 + 3 * B) + 3 * n * 1) < FBgv.q κ ∧
          2 * (3 * (B + n * 1) + (FBfv.q κ % 3) * 2) < FBfv.q κ) ∧
      (DecisionModuleLWEWith (fun _ => 1) (fun _ => 1)
          FBfv.d FBfv.q FBfv.secretLaw FBfv.pkErrorLaw →
        DecisionModuleLWEWith (fun _ => 2) (fun _ => 1)
          FBfv.d FBfv.q FBfv.ephemLaw FBfv.encErrorLaw →
        Game.Indistinguishable
          (fun adv κ => ProbComp.eval (passiveMKCorruptINDCPAGame FBfv (fun κ => κ) adv false κ))
          (fun adv κ => ProbComp.eval (passiveMKCorruptINDCPAGame FBfv (fun κ => κ) adv true κ))
          (Encryption.AdversaryOf.IsPPT encBits) ∧
        Encryption.INDCPAOn FBgv.validMessages encBits (mkKeyGen FBgv (fun κ => κ))
          (fun κ pk msg => encOption encBits <$> mkEncrypt FBgv (fun κ => κ) κ pk msg)) := by
  intro FBfv FBgv
  have hdeg (κ : ℕ) : κ + 1 < FBfv.d κ ∧ FBfv.d κ ≤ 2 * (κ + 1) := by
    have hpos : 1 ≤ Nat.size (κ + 1) := Nat.size_pos.mpr (Nat.succ_pos κ)
    have hhalf := Nat.lt_size.mp (Nat.sub_lt hpos Nat.zero_lt_one)
    exact ⟨Nat.lt_size_self (κ + 1), by
      dsimp only [FBfv]
      rw [show 2 ^ Nat.size (κ + 1) = 2 * 2 ^ (Nat.size (κ + 1) - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hpos]]
      exact Nat.mul_le_mul_left 2 hhalf⟩
  have hd_bin : ComputableInPolyTime FBfv.d encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp
        (by realize_ppt)))
  have hd : ComputableInPolyTime FBfv.d encUnary encUnary :=
    (ComputableInPolyTime.binary_min_unary'
      (by realize_ppt : ComputableInPolyTime (fun κ : ℕ => 2 * (κ + 1)) encUnary encUnary)
      hd_bin).of_enc_eq fun κ => congrArg encUnary (Nat.min_eq_right (hdeg κ).2).symm
  have hq : ComputableInPolyTime FBfv.q encUnary encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 288)
        ((ComputableInPolyTime.binary_mul' hd_bin
          (ComputableInPolyTime.binary_mul' hd_bin hd_bin)).of_enc_eq
          fun κ => congrArg encNat (by ring)))
      (ComputableInPolyTime.const 1)
  have hm : ComputableInPolyTime (fun κ => κ) encUnary encUnary := ComputableInPolyTime.id'
  have _ : IsPPTOn encUnary encNat (fun _ : ℕ => ProbComp.sampleModNat 1 2) :=
    isPPTOn_sampleModNat (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  have _ : ComputableInPolyTime (fun κ : ℕ => 2 ^ Nat.size (κ + 1)) encUnary encUnary := hd
  have hS : IsPPTOn encUnary (encList encNat) FBfv.sampleS := by realize_ppt [FBfv]
  have hcop3 : ∀ κ, Nat.Coprime (FBgv.η κ) (FBgv.q κ) := fun κ =>
    Nat.prime_three.coprime_iff_not_dvd.mpr (by dsimp only [FBgv, FBfv]; omega)
  refine ⟨isPPTOn_mkKeyGen hd hq (ComputableInPolyTime.const 1) hm hS hS,
    isPPTOn_mkKeyGen hd hq (ComputableInPolyTime.const 3) (ComputableInPolyTime.const 0) hS hS,
    isPPTOn_mkEncrypt hd hq (ComputableInPolyTime.const 1) hm hS hS hS, fun κ => ?_, fun κ => ?_,
    fun hpk henc => ⟨passiveMK_indCPA_of_decisionModuleLWEWith
        hd hq (ComputableInPolyTime.const 1) hm hS hS hS hS hS (fun _ => Nat.coprime_one_left _)
        hpk henc,
      mk_indCPAOn_of_decisionModuleLWEWith
        hd hq (ComputableInPolyTime.const 3) hm hS hS hS hS hS hcop3 hpk henc⟩⟩
  · have hcyc : Polynomial.cyclotomic (2 ^ (Nat.size (κ + 1) + 1)) ℚ =
        (Polynomial.X : Polynomial ℚ) ^ (FBfv.d κ) + 1 := by
      rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, Finset.sum_range_succ,
        Finset.sum_range_one, pow_one, add_comm]
      rfl
    exact hcyc ▸ Polynomial.cyclotomic.irreducible_rat (by positivity)
  · have hnd : κ + 1 ≤ FBfv.d κ := (hdeg κ).1.le
    have hd2 : 2 ≤ FBfv.d κ := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_pos κ) (hdeg κ).1)
    have hmod : FBfv.q κ % 3 = 1 := by dsimp only [FBfv]; omega
    have hB : (κ + 1) * pkNoiseBound (FBfv.d κ) 1 1 1 1 = (κ + 1) * (2 * FBfv.d κ + 1) := by
      dsimp only [pkNoiseBound]; ring
    have hd3 : 2 * (FBfv.d κ * FBfv.d κ) ≤ FBfv.d κ ^ 3 := by
      have : FBfv.d κ ^ 3 = FBfv.d κ * (FBfv.d κ * FBfv.d κ) := by ring
      nlinarith
    dsimp only
    rw [hB, hmod]
    dsimp only [FBfv, FBgv] at hd3 hnd hd2 ⊢
    constructor <;> nlinarith

-- W1b: Non-degenerate 2-party (`s 0 ≠ s 1`, distinct masks, nonzero errors/smudging) BGV, BFV
-- (via `mkFresh_bfv_decrypt_eq` with `B_m = 1`), and CKKS (`q = 2 ^ 14, Δ = 2 ^ 12, ε_m = 1`,
-- error `25 / 4096 < 1 / 100`) decryption under `mkFreshEncrypt`.
private example (j : Fin (2 / 2)) :
    let s : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![0, 1]]
    let e : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![0, 1]]
    let e_sm : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![1, 0]]
    let u : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![0, 1]]
    let e0 : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![0, 1], ofCoeffs ![1, 0]]
    let e1 : Fin 2 → Negacyclic ℤ 2 := ![ofCoeffs ![1, 0], ofCoeffs ![1, 0]]
    let a97 : Fin 2 → Negacyclic (ZMod 97) 2 := ![ofCoeffs ![5, 7], ofCoeffs ![11, 13]]
    let aC : Fin 2 → Negacyclic (ZMod (2 ^ 14)) 2 := ![ofCoeffs ![3, 5], ofCoeffs ![7, 11]]
    let m : Negacyclic (ZMod 3) 2 := ofCoeffs ![1, 2]
    let m_int : Negacyclic ℤ 2 := ofCoeffs ![1, 0]
    let v_msg : Negacyclic ℤ 2 := (4097 : ℤ) • (1 : Negacyclic ℤ 2)
    let ctBgv := mkFreshEncrypt 3 (fun i => keyGenDet 3 (castPoly (s i)) (a97 i) (castPoly (e i)))
      (castPoly (centerLiftPoly m)) (fun i => castPoly (u i)) (fun i => castPoly (e0 i))
      (fun i => castPoly (e1 i))
    let ctBfv := mkFreshEncrypt 1 (fun i => keyGenDet 1 (castPoly (s i)) (a97 i) (castPoly (e i)))
      (castPoly ((BFV.delta 97 3 : ℤ) • m_int)) (fun i => castPoly (u i))
      (fun i => castPoly (e0 i)) (fun i => castPoly (e1 i))
    let ctCkks := mkFreshEncrypt 1 (fun i => keyGenDet 1 (castPoly (s i)) (aC i) (castPoly (e i)))
      (castPoly v_msg) (fun i => castPoly (u i)) (fun i => castPoly (e0 i))
      (fun i => castPoly (e1 i))
    s 0 ≠ s 1 ∧
      MultiKey.bgvDecrypt 3 ctBgv (fun i => mkPartial 3 ctBgv i (castPoly (s i)) (e_sm i)) = m ∧
      MultiKey.bfvDecrypt 3 ctBfv (fun i => mkPartial 1 ctBfv i (castPoly (s i)) (e_sm i)) =
        castPoly (q := 3) m_int ∧
      ‖mkCKKSDecrypt (by decide : 2 ≠ 0) (4096 : ℝ) ctCkks
          (fun i => mkPartial 1 ctCkks i (castPoly (s i)) (e_sm i)) j - 1‖ < 1 / 100 := by
  intro s e e_sm u e0 e1 a97 aC m m_int v_msg ctBgv ctBfv ctCkks
  have hs : ∀ i r, |(s i).coeffs r| ≤ (1 : ℤ) := fun i r => by
    fin_cases i <;> fin_cases r <;> simp [s]
  have he : ∀ i r, |(e i).coeffs r| ≤ (1 : ℤ) := fun i r => by
    fin_cases i <;> fin_cases r <;> simp [e]
  have hu : ∀ i r, |(u i).coeffs r| ≤ (1 : ℤ) := fun i r => by
    fin_cases i <;> fin_cases r <;> simp [u]
  have he0 : ∀ i r, |(e0 i).coeffs r| ≤ (1 : ℤ) := fun i r => by
    fin_cases i <;> fin_cases r <;> simp [e0]
  have he1 : ∀ i r, |(e1 i).coeffs r| ≤ (1 : ℤ) := fun i r => by
    fin_cases i <;> fin_cases r <;> simp [e1]
  have hsm : ∀ i r, |(e_sm i).coeffs r| ≤ (1 : ℤ) := fun i r => by
    fin_cases i <;> fin_cases r <;> simp [e_sm]
  have hckks := mkFresh_ckks_decrypt_error_le (d := 2) (q := 2 ^ 14) (n := 2)
    (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1) (B_sm := 1) (Δ := 4096) (ε_m := 1)
    (by decide) j (by norm_num) aC s e u e0 e1 e_sm v_msg (fun _ => (1 : ℂ)) _
    (fun _ => rfl) hs he hu he0 he1 hsm
    (by
      simp only [v_msg, zsmul_eq_mul, mul_one]
      norm_num)
    (fun k => by
      have hv_bd : |v_msg.coeffs k| ≤ (4097 : ℤ) := by
        fin_cases k <;> norm_num [v_msg, coeffs_smul, coeffs_one]
      have hn_bd := (mkFreshEncrypt_phase_and_noise_le 1 aC s e u e0 e1 0 _ (fun _ => rfl)
        hs he hu he0 he1).2 k
      have hn10 : |(∑ i : Fin 2, (e i * u i + e1 i - e0 i * s i)).coeffs k| ≤ (10 : ℤ) :=
        hn_bd.trans (by norm_num [pkNoiseBound])
      have htri : |((v_msg + ∑ i : Fin 2, (e i * u i + e1 i - e0 i * s i)).coeffs k : ℝ)| ≤
          4107 := by
        have hZ : |((v_msg + ∑ i : Fin 2, (e i * u i + e1 i - e0 i * s i)).coeffs k)| ≤ 4107 := by
          simp only [coeffs_add, Pi.add_apply]
          exact (abs_add_le _ _).trans (by omega)
        exact_mod_cast hZ
      linarith)
  have hne : s 0 ≠ s 1 := fun h => by
    have := congrArg (fun p => p.coeffs 0) h
    simp [s] at this
  exact ⟨hne,
    mkFresh_bgv_decrypt_eq a97 s e u e0 e1 e_sm m _ (fun _ => rfl) hs he hu he0 he1 hsm
      (by norm_num [pkNoiseBound]),
    mkFresh_bfv_decrypt_eq (B_m := 1) a97 s e u e0 e1 e_sm m_int _ (fun _ => rfl)
      (fun r => by fin_cases r <;> decide) hs he hu he0 he1 hsm (by norm_num [pkNoiseBound]),
    hckks.trans_lt (by norm_num [pkNoiseBound])⟩

-- W2: Boundary & negative witnesses:
-- (a) `m κ = 0` (`n = 1` single party) and `n = 0` (`mkFreshEncrypt` on `Fin 0`);
-- (b) arity rejection: `mkEncrypt F (fun _ => 1)` rejects `0`, `1`, and `3` public keys (`≠ 2`);
-- (c) public-key secrecy boundary: distinct secret/error pairs `(0, 1)` and `(1, 0)` produce the
--     exact same `keyGenDet 1` public key word, so `mkKeyGen`'s `pkWord` cannot leak `sk_j`;
-- (d) `η = t` necessity for BGV: at `d = 2, q = 2305, t = 3`, `η = 1` fails `bgvDecrypt 3` on
--     `m = 0` with unit error `e₁ = ![1, 0]`, whereas `η = 3` decrypts correctly.
private example (F : Family) (κ : ℕ) (msg : Negacyclic (ZMod (F.q κ)) (F.d κ))
    (pk0 pk1 pk2 mW : List Bool) :
    (mkFreshEncrypt (F.η κ) (Fin.elim0 : Fin 0 → Ciphertext (F.d κ) (F.q κ)) msg
      Fin.elim0 Fin.elim0 Fin.elim0).phase Fin.elim0 = msg ∧
    ProbComp.eval (mkKeyGen F (fun _ => 0) κ) =
      ((ProbComp.eval (F.keyGen κ)).map fun p =>
        (encMKPublicKeys [p.1], encMKSecretKeys [p.2])) ∧
    mkEncrypt F (fun _ => 1) 0 (encMKPublicKeys []) mW = pure none ∧
    mkEncrypt F (fun _ => 1) 0 (encMKPublicKeys [pk0]) mW = pure none ∧
    mkEncrypt F (fun _ => 1) 0 (encMKPublicKeys [pk0, pk1, pk2]) mW = pure none ∧
    keyGenDet 1 (0 : Negacyclic (ZMod 97) 2) 1 1 = keyGenDet 1 1 1 0 ∧
    (let ctBad := mkFreshEncrypt 1 (fun _ : Fin 2 => (0 : Ciphertext 2 2305)) 0
        (fun _ => 0) (fun _ => 0) ![1, 0];
      MultiKey.bgvDecrypt 3 ctBad (fun i => mkPartial 3 ctBad i 0 0) ≠ 0) := by
  refine ⟨by simp [MKCiphertext.phase, mkFreshEncrypt], ?_,
    mkEncrypt_of_length_ne F (fun _ => 1) 0 [] mW (by decide),
    mkEncrypt_of_length_ne F (fun _ => 1) 0 [pk0] mW (by simp),
    mkEncrypt_of_length_ne F (fun _ => 1) 0 [pk0, pk1, pk2] mW (by simp),
    by simp [keyGenDet], ?_⟩
  · unfold mkKeyGen
    simp [pmf_norm, PMF.map]
  · intro ctBad h
    have h1 : MultiKey.bgvDecrypt 3 ctBad (fun i => mkPartial 3 ctBad i 0 0) = 1 :=
      MultiKey.bgvDecrypt_correct (n := 2) (d := 2) (t := 3) (q := 2305) (B_v := 1) (B_sm := 0)
        (fun _ => 0) ctBad 1 1 (fun _ => 0)
        (by simp [ctBad, mkFreshEncrypt, MKCiphertext.phase, Fin.sum_univ_two])
        (by simp) (fun r => by fin_cases r <;> simp) (fun _ _ => by simp) (by decide)
    have h01 : (1 : Negacyclic (ZMod 3) 2) = 0 := h1.symm.trans h
    exact absurd (congrFun (congrArg Negacyclic.coeffs h01) 0) (by decide)

private lemma witW3_abs_le (l : List ℕ)
    (hl : l ∈ (ProbComp.eval (OracleComp.replicate 2 (ProbComp.sampleModNat 1 2))).support)
    (r : Fin 2) : |(l.getD r.val 0 : ℤ)| ≤ (1 : ℤ) := by
  cases hr : l[r.val]? with
  | none => simp [List.getD_eq_getElem?_getD, hr]
  | some x =>
    have hx := ProbComp.lt_of_mem_support_sampleModNat (by decide)
      (((ProbComp.mem_support_replicate_iff _ _ _).mp hl).2 x (List.mem_of_getElem? hr))
    simpa [List.getD_eq_getElem?_getD, hr] using (Nat.le_of_lt_succ hx : x ≤ 1)

private lemma witW3_cons_cast {α β : Type} (f : α → β) (x y : α) :
    Fin.cons (f x) (fun _ : Fin 1 => f y) = fun i => f (![x, y] i) :=
  funext fun i => by fin_cases i <;> rfl

private lemma witW3_check {x : ℤ} (hx : -10 ≤ x ∧ x ≤ 10) (bit : Bool) :
    decide (24 < ((if bit then (48 : ZMod 97) else 0) + (x : ZMod 97)).val ∧
      ((if bit then (48 : ZMod 97) else 0) + (x : ZMod 97)).val < 73) = bit := by
  cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add, decide_eq_false_iff_not,
    decide_eq_true_eq]
  · have := ZMod.val_intCast (n := 97) x
    omega
  · have := ZMod.val_intCast (n := 97) (x + 48)
    rw [show (48 : ZMod 97) + (x : ZMod 97) = ((x + 48 : ℤ) : ZMod 97) by
      rw [add_comm, Int.cast_add, Int.cast_ofNat]]
    omega

-- W3: Closed negative witness directly on `passiveMKCorruptINDCPAGame` (`d = 2, q = 97, η = 1`,
-- `m κ = 1`, weak known secret `s = [1, 0]` where `DecisionModuleLWEWith` fails, random binary
-- errors): the adversary extracts party `1`'s corrupt secret `sk_1` from `advView` and combines
-- it with the known weak honest secret `[1, 0]` to distinguish `msg₀ = 0` from `msg₁ = 48` with
-- exact `Game.advantage = 1`.
private example :
    let F : Family :=
      { d := fun _ => 2
        q := fun _ => 97
        η := fun _ => 1
        sampleS := fun _ => pure [1, 0]
        sampleEPk := fun _ => OracleComp.replicate 2 (ProbComp.sampleModNat 1 2)
        sampleU := fun _ => OracleComp.replicate 2 (ProbComp.sampleModNat 1 2)
        sampleE0 := fun _ => OracleComp.replicate 2 (ProbComp.sampleModNat 1 2)
        sampleE1 := fun _ => OracleComp.replicate 2 (ProbComp.sampleModNat 1 2) }
    let adv : Encryption.AdversaryOf (List Bool) :=
      { choose := fun _ advView =>
          let sksC := (Decoder.list Decoder.bits).decode
            ((Decoder.pair Decoder.bits Decoder.bits).decode advView).2
          return ⟨⟨encList encNat [0, 0], encList encNat [48, 0]⟩, sksC.headD []⟩
        guess := fun _ sk1 ctOpt =>
          let ct := ((Decoder.option Decoder.bits).decode ctOpt).getD []
          let (masks, body) :=
            (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
              (Decoder.list Decoder.nat)).decode ct
          let s0 := decodePolyResidues 2 97 [1, 0]
          let s1 := decodePolyResidues 2 97 ((Decoder.list Decoder.nat).decode sk1)
          let a0 := decodePolyResidues 2 97 (masks.headD [])
          let a1 := decodePolyResidues 2 97 (masks.getD 1 [])
          let b := decodePolyResidues 2 97 body
          let v := ((b - (a0 * s0 + a1 * s1)).coeffs ⟨0, by decide⟩).val
          return decide (24 < v ∧ v < 73) }
    Game.advantage
      (ProbComp.eval (passiveMKCorruptINDCPAGame F (fun _ => 1) adv false 0))
      (ProbComp.eval (passiveMKCorruptINDCPAGame F (fun _ => 1) adv true 0)) = 1 := by
  intro F adv
  let liftZ (l : List ℕ) : Negacyclic ℤ 2 := ofCoeffs fun r : Fin 2 => (l.getD r.val 0 : ℤ)
  have hcast (l : List ℕ) : castPoly (q := 97) (liftZ l) = decodePolyResidues 2 97 l :=
    Negacyclic.ext (funext fun r => by simp [liftZ, decodePolyResidues])
  have h10 (r : Fin 2) : |(liftZ [1, 0]).coeffs r| ≤ (1 : ℤ) := by fin_cases r <;> decide
  let hbd (x y : List ℕ) hx hy : ∀ i : Fin 2, ∀ r, |(![liftZ x, liftZ y] i).coeffs r| ≤ 1 :=
    fun | 0 => witW3_abs_le x hx | 1 => witW3_abs_le y hy
  have hrun (bit : Bool) :
      ProbComp.eval (passiveMKCorruptINDCPAGame F (fun _ => 1) adv bit 0) = PMF.pure bit := by
    let hb {α : Type} {p : PMF α} {f : α → PMF Bool} {b : Bool} :=
      @PMF.bind_eq_pure_of_forall_mem_support α Bool p f b
    have hv0 : validMsgWord 2 97 (encList encNat [0, 0]) = true :=
      validMsgWord_encList rfl (by decide)
    have hv1 : validMsgWord 2 97 (encList encNat [48, 0]) = true :=
      validMsgWord_encList rfl (by decide)
    have hvbit : validMsgWord 2 97 (if bit then encList encNat [48, 0] else encList encNat [0, 0]) =
        true := by cases bit <;> [exact hv0; exact hv1]
    unfold passiveMKCorruptINDCPAGame mkKeyGen
    rw [OracleComp.replicate_succ, OracleComp.replicate_zero]
    simp only [adv, Family.validMessages, hv0, hv1, Bool.and_self, ↓reduceIte, pmf_norm,
      Family.eval_keyGen, F, encMKPublicKeys, encMKSecretKeys, Decoder.decode_enc,
      List.map_cons, List.map_nil, List.tail_cons, List.headD_cons]
    refine hb fun a0 _ => hb fun e0 he0 => hb fun a1 _ => hb fun e1 he1 => ?_
    let mkPk (a e : List ℕ) :=
      keyGenDet 1 (castPoly (q := 97) (liftZ [1, 0])) (decodePolyResidues 2 97 a)
        (castPoly (q := 97) (liftZ e))
    rw [← hcast [1, 0], ← hcast e0, ← hcast e1,
      show [encodeCiphertext (mkPk a1 e1)] = [mkPk a1 e1].map encodeCiphertext from rfl,
      mkEncrypt_eq F (fun _ => 1) 0 (mkPk a0 e0) [mkPk a1 e1] rfl _ hvbit]
    simp only [pmf_norm, List.length_singleton]
    rw [OracleComp.replicate_succ, OracleComp.replicate_zero]
    simp only [pmf_norm, F]
    refine hb fun uh huh => hb fun e0h he0h => hb fun e1h he1h =>
      hb fun uc huc => hb fun e0c he0c => hb fun e1c he1c => congrArg PMF.pure ?_
    let msg := castPoly (q := 97) (liftZ (if bit then [48, 0] else [0, 0]))
    have ⟨hph, hnb⟩ := mkFreshEncrypt_phase_and_noise_le (n := 2) (d := 2) (q := 97) 1
      ![decodePolyResidues 2 97 a0, decodePolyResidues 2 97 a1] (fun _ => liftZ [1, 0])
      ![liftZ e0, liftZ e1] ![liftZ uh, liftZ uc] ![liftZ e0h, liftZ e0c] ![liftZ e1h, liftZ e1c]
      msg ![mkPk a0 e0, mkPk a1 e1] (fun | 0 => rfl | 1 => rfl) (fun _ => h10)
      (hbd e0 e1 he0 he1) (hbd uh uc huh huc) (hbd e0h e0c he0h he0c) (hbd e1h e1c he1h he1c)
    have hx := abs_le.mp ((hnb ⟨0, by decide⟩).trans (by norm_num [pkNoiseBound] : _ ≤ (10 : ℤ)))
    rw [show Decoder.nat.list.decode (if bit = true then encList encNat [48, 0] else
      encList encNat [0, 0]) = if bit then [48, 0] else [0, 0] by
      cases bit <;> exact Decoder.decode_enc _ _]
    simp only [encMKCtResidues_eq_encProd, mkCtResidues, polyVecResidues, encPolyVecResidues,
      Decoder.decode_enc, Option.getD_some,
      List.ofFn_succ, List.ofFn_zero, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero,
      decodePolyResidues_polyResidues, show ∀ j : Fin 1, j.val = 0 from fun j => by omega,
      show (Fin.succ (0 : Fin 1) : Fin 2) = 1 from rfl,
      show Fin.cons (mkPk a0 e0) (fun _ : Fin 1 => mkPk a1 e1) = ![mkPk a0 e0, mkPk a1 e1] from
        witW3_cons_cast id _ _]
    simp only [← hcast, witW3_cons_cast (castPoly (q := 97))]
    rw [MKCiphertext.phase, Fin.sum_univ_two, Nat.cast_one, one_smul] at hph
    dsimp only [msg] at hph
    have h0 : (castPoly (q := 97) (liftZ (if bit then [48, 0] else [0, 0]))).coeffs ⟨0, by decide⟩ =
        if bit then 48 else 0 := by cases bit <;> simp [castPoly, liftZ]
    rw [hph, coeffs_add, Pi.add_apply, h0, castPoly, coeffs_mapPoly, Int.coe_castRingHom]
    convert witW3_check hx bit
  rw [hrun false, hrun true, Game.advantage_pure_of_ne Bool.false_ne_true]

-- W4: Concrete pinned active `n = 2, d = 4, q = 17, b = 2, ℓ = 2` witness on `mkFreshEncrypt`
-- inputs (plus algebraic agreement via `mkBGVEvalPipelineResidues_eq` and `d = 0, q = 0` corner).
private example (rks0 : Fin 1 → MKRelinKey 0 0 0) (a'0 : Fin 0 → Negacyclic (ZMod 0) 0)
    (pk0 : Fin 1 → Ciphertext 0 0) (c0 m0 : Negacyclic (ZMod 0) 0) (ctS0 : Ciphertext 0 0) :
    let a' : Fin 2 → Negacyclic (ZMod 17) 4 := ![ofCoeffs ![2, 3, 5, 7], ofCoeffs ![1, 4, 9, 2]]
    let rks : Fin 2 → MKRelinKey 4 17 2 :=
      ![⟨![ofCoeffs ![1, 2, 0, 3], ofCoeffs ![0, 1, 2, 1]],
         ![ofCoeffs ![2, 0, 1, 4], ofCoeffs ![1, 3, 0, 2]],
         ![ofCoeffs ![0, 2, 3, 1], ofCoeffs ![3, 1, 1, 0]]⟩,
        ⟨![ofCoeffs ![3, 1, 2, 0], ofCoeffs ![2, 2, 0, 1]],
         ![ofCoeffs ![1, 0, 3, 2], ofCoeffs ![0, 2, 1, 3]],
         ![ofCoeffs ![2, 1, 0, 4], ofCoeffs ![1, 0, 2, 2]]⟩]
    let c : Negacyclic (ZMod 17) 4 := ofCoeffs ![3, 1, 4, 2]
    let pk : Fin 2 → Ciphertext 4 17 :=
      ![⟨ofCoeffs ![1, 2, 3, 4], ofCoeffs ![5, 6, 7, 8]⟩,
        ⟨ofCoeffs ![2, 0, 1, 3], ofCoeffs ![4, 1, 0, 2]⟩]
    let ct₁ := mkFreshEncrypt 3 pk (ofCoeffs ![1, 3, 0, 2])
      ![ofCoeffs ![1, 0, 1, 0], ofCoeffs ![0, 1, 0, 1]]
      ![ofCoeffs ![0, 1, 0, 0], ofCoeffs ![1, 0, 0, 0]]
      ![ofCoeffs ![1, 0, 0, 1], ofCoeffs ![0, 1, 1, 0]]
    let ct₂ := mkFreshEncrypt 3 pk (ofCoeffs ![2, 0, 1, 4])
      ![ofCoeffs ![0, 1, 1, 0], ofCoeffs ![1, 0, 0, 1]]
      ![ofCoeffs ![1, 0, 0, 0], ofCoeffs ![0, 0, 1, 0]]
      ![ofCoeffs ![0, 1, 0, 1], ofCoeffs ![1, 1, 0, 0]]
    let ctS : Ciphertext 4 17 := ⟨ofCoeffs ![3, 5, 7, 9], ofCoeffs ![11, 13, 15, 1]⟩
    let ct0 := mkFreshEncrypt 1 pk0 m0 0 0 0
    mkBGVEvalPipelineResidues 2 4 17 2 2 1 (polyVecResidues fun m => (a' m).coeffs)
        (List.ofFn fun j => mkRelinKeyResidues (rks j)) (polyResidues c.coeffs)
        (mkCtResidues ct₁) (mkCtResidues ct₂) (ctResidues ctS) =
      ⟨[[13, 3, 10, 13], [11, 3, 16, 7]], [10, 6, 2, 10]⟩ ∧
    mkBGVEvalPipelineResidues 2 4 17 2 2 1 (polyVecResidues fun m => (a' m).coeffs)
        (List.ofFn fun j => mkRelinKeyResidues (rks j)) (polyResidues c.coeffs)
        (mkCtResidues ct₁) (mkCtResidues ct₂) (ctResidues ctS) =
      mkCtResidues (((bgvMul 2 a' rks ct₁ ct₂).mulConst c).add
        (MKCiphertext.ofSingle ⟨1, by decide⟩ ctS)) ∧
    mkBGVEvalPipelineResidues 1 0 0 0 0 0 (polyVecResidues fun m => (a'0 m).coeffs)
        (List.ofFn fun j => mkRelinKeyResidues (rks0 j)) (polyResidues c0.coeffs)
        (mkCtResidues ct0) (mkCtResidues ct0) (ctResidues ctS0) =
      mkCtResidues (((bgvMul 0 a'0 rks0 ct0 ct0).mulConst c0).add
        (MKCiphertext.ofSingle ⟨0, by decide⟩ ctS0)) :=
  ⟨MKCtResidues.ext (by decide) (by decide),
    mkBGVEvalPipelineResidues_eq (by decide) 2 ⟨1, by decide⟩ _ _ _ _ _ _,
    mkBGVEvalPipelineResidues_eq (by decide) 0 ⟨0, by decide⟩ _ _ _ _ _ _⟩

end Cslib.Crypto.RLWE.PublicKey
