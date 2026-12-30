/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.ShamirThresholdFHE
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirNative
public import CslibFrontier.Init

import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum.Prime

/-!
# End-to-End Native Shamir Threshold RLWE Combine and BFV / BGV Decrypt Pipelines

Composes `PublicKey.mulAddRes`, `PublicKey.encryptDetResidues`, `PublicKey.shamirShareWord`, and the
native threshold decryption operations from
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirNative.lean`
(`shamirPartialResidues`, `shamirPartialsZip`, `shamirCombineResidues`, `shamirBfvDecryptResidues`,
`shamirBgvDecryptResidues`) into full-input uniform polynomial-time pipelines chaining directly
into `shamir_bfv_decrypt_encryptDet` and `shamir_bgv_decrypt_encryptDet` (background:
[Shamir1979], [Shoup2000Threshold], [LyubashevskyPeikertRegev2010],
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [FanVercauteren2012],
[BrakerskiGentryVaikuntanathan2014]):

1. **Combine pipeline (`shamirCombinePipelineResidues`)**: generates `n` Shamir shares via
   `shamirShareWord`, maps `shamirPartialResidues` linearly over shares and `e_sm` via
   `shamirPartialsZip`, and combines over `coalition` via `shamirCombineResidues`.
2. **Threshold BFV and BGV pipelines (`shamirBfvDecryptPipelineResidues`,
   `shamirBgvDecryptPipelineResidues`)**: runs deterministic `PublicKey.keyGenDet` and
   `PublicKey.encryptDet` via `PublicKey.mulAddRes` and `PublicKey.encryptDetResidues`, creates
   `n` partial shares via `shamirPartialsZip`, decrypts via `shamirBfvDecryptResidues` /
   `shamirBgvDecryptResidues`, and recovers `m` via `shamir_bfv_decrypt_encryptDet` /
   `shamir_bgv_decrypt_encryptDet`.

## Scope

Reuses `encCtResidues`, `encIntPolyList` (from
`CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean`), `encList encNat`,
`encList encIntBin`, and `encUnary` directly, adding only `encShamirEncryptInput` for the
seven-field `ShamirEncryptInput` bundle. Only ring degree `d`, threshold `k`, and party count `n`
use unary `encUnary`; moduli `t, q`, `scale`, coalition indices (via `min i n`), keys, randomness,
smudging errors, and ciphertexts remain binary. `shamirBgvDecryptPipelineResidues_eq` carries
`[NeZero t]` because `ZMod.val` loses signs on `ZMod 0 = ℤ`; both `_correct` theorems carry
`[NeZero t]` because `t = 0` collapses `BFV.delta q 0 = q / 0 = 0` in BFV and makes `t / 2 = 0`
while `ZMod 0 = ℤ` is unbounded in BGV. All definitions are computable. Registered under
`shamir-threshold-pipeline-native` in the results registry.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.ShamirEncryptInput`,
  `Cslib.Crypto.RLWE.PublicKey.encShamirEncryptInput`: binary-encoded encryption input bundle.
* `Cslib.Crypto.RLWE.PublicKey.shamirCombinePipelineResidues`: end-to-end native Shamir combine
  pipeline.
* `Cslib.Crypto.RLWE.PublicKey.shamirBfvDecryptPipelineResidues`,
  `Cslib.Crypto.RLWE.PublicKey.shamirBgvDecryptPipelineResidues`: end-to-end native Shamir BFV
  and BGV encrypt-share-partial-decrypt pipelines.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.shamirCombinePipelineResidues_eq`,
  `Cslib.Crypto.RLWE.PublicKey.shamirBfvDecryptPipelineResidues_eq`,
  `Cslib.Crypto.RLWE.PublicKey.shamirBgvDecryptPipelineResidues_eq`: exact semantic agreement
  against the algebraic Shamir combine and BFV/BGV threshold decryption specs.
* `Cslib.Crypto.RLWE.PublicKey.shamirBfvDecryptPipelineResidues_correct`,
  `Cslib.Crypto.RLWE.PublicKey.shamirBgvDecryptPipelineResidues_correct`: end-to-end correctness
  chaining directly into `shamir_bfv_decrypt_encryptDet` and `shamir_bgv_decrypt_encryptDet`.
* `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_shamirCombinePipelineResidues`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_shamirBfvDecryptPipelineResidues`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_shamirBgvDecryptPipelineResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine witnesses.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], Advances in Cryptology – EUROCRYPT 2012,
  LNCS 7237, pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], Advances in Cryptology –
  CRYPTO 2018, LNCS 10991, pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], Advances in Cryptology – EUROCRYPT 2010, LNCS 6110,
  pp. 1–23, Springer, 2010.
* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11), 1979,
  pp. 612–613.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], Advances in Cryptology –
  EUROCRYPT 2000, LNCS 1807, pp. 207–220, Springer, 2000.
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.ThresholdFHE
  Cslib.Negacyclic Turing.MultiTapeTM

/-! ### 1. Input Bundle and Pipeline Definitions -/

/-- Binary-encoded signed secret/error and public-key/message input bundle for native
`PublicKey.keyGenDet` + `PublicKey.encryptDet` Shamir threshold decryption pipelines. -/
@[ext] structure ShamirEncryptInput where
  /-- Signed secret-key polynomial `s`. -/
  s : List ℤ
  /-- Signed public-key error polynomial `e_pk`. -/
  ePk : List ℤ
  /-- Signed ephemeral randomness polynomial `u`. -/
  u : List ℤ
  /-- Signed mask encryption error `e₀`. -/
  e0 : List ℤ
  /-- Signed body encryption error `e₁`. -/
  e1 : List ℤ
  /-- Public-key mask residues `a` modulo `q`. -/
  a : List ℕ
  /-- Plaintext residues `m` modulo `t`. -/
  m : List ℕ
  deriving DecidableEq

/-- Binary encoding of `ShamirEncryptInput` via `enc_structure`. -/
enc_structure encShamirEncryptInput : ShamirEncryptInput where
  s : (encList encIntBin), ePk : (encList encIntBin), u : (encList encIntBin),
  e0 : (encList encIntBin), e1 : (encList encIntBin),
  a : (encList encNat), m : (encList encNat)

/-- End-to-end native Shamir partial-share generation and integer-Lagrange combination pipeline
reusing `shamirShareWord`, `shamirPartialsZip`, and `shamirCombineResidues`. -/
@[expose] def shamirCombinePipelineResidues (d q k n : ℕ) (scale : ℤ) (coalition : List ℕ)
    (ct : List ℕ × List ℕ) (s rsFlat : List ℕ) (e_sm : List (List ℤ)) : List ℕ :=
  let sR := padResidues d q s
  let shares := (List.range n).map (shamirShareWord d q k sR rsFlat)
  let partials := ThresholdFHE.shamirPartialsZip d q n scale ct shares e_sm
  ThresholdFHE.shamirCombineResidues d q n coalition ct partials

/-- End-to-end native Shamir threshold BFV pipeline: runs `keyGenDet`/`encryptDet` at `η = 1`
via `PublicKey.mulAddRes` and `PublicKey.encryptDetResidues`, computes partial shares via
`shamirPartialsZip`, and decrypts via `shamirBfvDecryptResidues`. -/
@[expose] def shamirBfvDecryptPipelineResidues (d t q k n : ℕ) (coalition : List ℕ)
    (inp : ShamirEncryptInput) (rsFlat : List ℕ) (e_sm : List (List ℤ)) : List ℕ :=
  let toRes (l : List ℤ) :=
    l.map (fun c => (c % (q : ℤ)).toNat) ++ List.replicate (d - l.length) 0
  let sR := toRes inp.s
  let aR := padResidues d q inp.a
  let mQ := inp.m.map fun r => (q / t * (r % t)) % q
  let pk := (aR, mulAddRes d q 1 aR sR (toRes inp.ePk))
  let ct := encryptDetResidues d q 1 pk (toRes inp.u) (toRes inp.e0) (toRes inp.e1) mQ
  let shares := (List.range n).map (shamirShareWord d q k sR rsFlat)
  let partials := ThresholdFHE.shamirPartialsZip d q n 1 ct shares e_sm
  ThresholdFHE.shamirBfvDecryptResidues d t q n coalition ct partials

/-- End-to-end native Shamir threshold BGV pipeline: runs `keyGenDet`/`encryptDet` at `η = t`
via `PublicKey.mulAddRes` and `PublicKey.encryptDetResidues`, computes partial shares via
`shamirPartialsZip`, and decrypts via `shamirBgvDecryptResidues`. -/
@[expose] def shamirBgvDecryptPipelineResidues (d t q k n : ℕ) (coalition : List ℕ)
    (inp : ShamirEncryptInput) (rsFlat : List ℕ) (e_sm : List (List ℤ)) : List ℕ :=
  let toRes (l : List ℤ) :=
    l.map (fun c => (c % (q : ℤ)).toNat) ++ List.replicate (d - l.length) 0
  let sR := toRes inp.s
  let aR := padResidues d q inp.a
  let mQ := inp.m.map fun r => (valMinAbsResidue t r % (q : ℤ)).toNat
  let pk := (aR, mulAddRes d q t aR sR (toRes inp.ePk))
  let ct := encryptDetResidues d q t pk (toRes inp.u) (toRes inp.e0) (toRes inp.e1) mQ
  let shares := (List.range n).map (shamirShareWord d q k sR rsFlat)
  let partials := ThresholdFHE.shamirPartialsZip d q n (t : ℤ) ct shares e_sm
  ThresholdFHE.shamirBgvDecryptResidues d t q n coalition ct partials

/-! ### 2. Exact Semantic Equivalences and End-to-End Correctness -/

private theorem intResidues_castPoly_eq {d q : ℕ} [NeZero q] (p : Negacyclic ℤ d) :
    (List.ofFn p.coeffs).map (fun c => (c % (q : ℤ)).toNat) ++
        List.replicate (d - (List.ofFn p.coeffs).length) 0 =
      polyResidues (castPoly (q := q) p).coeffs := by
  simpa only [List.length_ofFn, Nat.sub_self, List.replicate_zero, List.append_nil] using
    intResidues_castPoly (fun _ => NeZero.pos q) p

private theorem shamirShares_eq {d q k n : ℕ} [Fact q.Prime] (hkn : k < n) (hnq : n < q)
    (s : Negacyclic (ZMod q) d) (rsFlat : List ℕ) :
    (List.range n).map (shamirShareWord d q k (polyResidues s.coeffs) rsFlat) =
      List.ofFn fun i : Fin n =>
        polyResidues (ThresholdFHE.shamirShare hkn hnq
          (decodeShamirRand d q k rsFlat hkn hnq) s i).coeffs :=
  List.ext_getElem (by simp) fun i hi _ => by
    have hin : i < n := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [shamirShareWord_eq hkn hnq (polyResidues s.coeffs) rsFlat ⟨i, hin⟩]
    simp only [decodePolyResidues_polyResidues, Negacyclic.ofCoeffs_coeffs]

private theorem shamirKeyGenEncrypt_eq {d q : ℕ} [NeZero q] (η : ℕ)
    (s ePk u e0 e1 : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d) (m_q : Negacyclic ℤ d)
    (mQList : List ℕ) (hmQ : padResidues d q mQList = polyResidues (castPoly (q := q) m_q).coeffs) :
    let toRes (l : List ℤ) :=
      l.map (fun c => (c % (q : ℤ)).toNat) ++ List.replicate (d - l.length) 0
    let aR := padResidues d q (polyResidues a.coeffs)
    let pk := (aR, mulAddRes d q η aR (toRes (List.ofFn s.coeffs)) (toRes (List.ofFn ePk.coeffs)))
    encryptDetResidues d q η pk (toRes (List.ofFn u.coeffs)) (toRes (List.ofFn e0.coeffs))
        (toRes (List.ofFn e1.coeffs)) mQList =
      ctResidues (encryptDet η (keyGenDet η (castPoly s) a (castPoly ePk))
        (castPoly u) (castPoly e0) (castPoly e1) (castPoly m_q)) := by
  simp only [intResidues_castPoly_eq, padResidues_polyResidues]
  have hpk1 : mulAddRes d q η (polyResidues a.coeffs) (polyResidues (castPoly (q := q) s).coeffs)
      (polyResidues (castPoly (q := q) ePk).coeffs) =
      polyResidues (a * castPoly (q := q) s + (η : ZMod q) • castPoly (q := q) ePk).coeffs := by
    simpa only [decodePolyResidues_polyResidues, Negacyclic.ofCoeffs_coeffs] using
      mulAddRes_eq η a (polyResidues (castPoly (q := q) s).coeffs)
        (polyResidues (castPoly (q := q) ePk).coeffs)
  have hmQ' : decodePolyResidues d q mQList = castPoly (q := q) m_q := by
    have := congrArg (decodePolyResidues d q) hmQ
    rwa [padResidues_eq_polyResidues, decodePolyResidues_polyResidues,
      decodePolyResidues_polyResidues, Negacyclic.ofCoeffs_coeffs,
      Negacyclic.ofCoeffs_coeffs] at this
  rw [hpk1]
  simpa only [keyGenDet, ctResidues, decodePolyResidues_polyResidues,
    Negacyclic.ofCoeffs_coeffs, hmQ'] using
    encryptDetResidues_eq η (keyGenDet η (castPoly (q := q) s) a (castPoly (q := q) ePk))
      (polyResidues (castPoly (q := q) u).coeffs) (polyResidues (castPoly (q := q) e0).coeffs)
      (polyResidues (castPoly (q := q) e1).coeffs) mQList

/-- Exact semantic agreement for `shamirCombinePipelineResidues` against
`ThresholdFHE.shamirCombine` composed with `shamirPartial` and `shamirShare`. -/
theorem shamirCombinePipelineResidues_eq {d q k n : ℕ} [Fact q.Prime] (hkn : k < n) (hnq : n < q)
    (scale : ℤ) {coalition : List ℕ} {S : Finset (Fin n)}
    (hnodup : d ≠ 0 → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (ct : Ciphertext d q) (s : Negacyclic (ZMod q) d) (rsFlat : List ℕ)
    (e_sm : Fin n → Negacyclic ℤ d) :
    let r := decodeShamirRand d q k rsFlat hkn hnq
    shamirCombinePipelineResidues d q k n scale coalition (ctResidues ct)
        (polyResidues s.coeffs) rsFlat (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (ThresholdFHE.shamirCombine S ct
        (fun i => ThresholdFHE.shamirPartial n scale ct
          (ThresholdFHE.shamirShare hkn hnq r s i) (e_sm i))).coeffs := by
  have hq : Nat.Prime q := Fact.out
  dsimp only [shamirCombinePipelineResidues]
  rw [padResidues_polyResidues, shamirShares_eq hkn hnq s rsFlat,
    ThresholdFHE.shamirPartialsZip_eq scale (fun _ _ => hq.pos) ct _ e_sm]
  exact ThresholdFHE.shamirCombineResidues_eq (fun _ _ => hq.pos) (fun hd _ hne => hnodup hd hne)
    (fun hd _ hne => hbound hd hne) (fun hd _ => hS hd) ct _

/-- Exact semantic agreement for `shamirBfvDecryptPipelineResidues` against
`ThresholdFHE.shamirBfvDecrypt` on `PublicKey.encryptDet` and `PublicKey.keyGenDet`. -/
theorem shamirBfvDecryptPipelineResidues_eq {d t q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    {coalition : List ℕ} {S : Finset (Fin n)}
    (hnodup : d ≠ 0 → t ≠ 1 → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → t ≠ 1 → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → t ≠ 1 → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (s ePk u e0 e1 : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (rsFlat : List ℕ) (e_sm : Fin n → Negacyclic ℤ d) :
    let r := decodeShamirRand d q k rsFlat hkn hnq
    let ct := encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly ePk))
      (castPoly u) (castPoly e0) (castPoly e1) (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m))
    shamirBfvDecryptPipelineResidues d t q k n coalition
        ⟨List.ofFn s.coeffs, List.ofFn ePk.coeffs, List.ofFn u.coeffs,
         List.ofFn e0.coeffs, List.ofFn e1.coeffs, polyResidues a.coeffs, polyResidues m.coeffs⟩
        rsFlat (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (ThresholdFHE.shamirBfvDecrypt t hcop S ct
        (fun i => ThresholdFHE.shamirPartial n 1 ct
          (ThresholdFHE.shamirShare hkn hnq r (castPoly s) i) (e_sm i))).coeffs := by
  intro r ct
  have hpos : 0 < q := (Fact.out : q.Prime).pos
  have : NeZero q := ⟨hpos.ne'⟩
  have hmQ : padResidues d q ((polyResidues m.coeffs).map fun r => (q / t * (r % t)) % q) =
      polyResidues (castPoly (q := q) ((BFV.delta q t : ℤ) • BFV.plainLift m)).coeffs := by
    refine List.ext_getElem (by simp [padResidues, polyResidues]) fun j hj _ => ?_
    have hjd : j < d := by simpa [padResidues, polyResidues] using hj
    have hrm : (m.coeffs ⟨j, hjd⟩).val % t = (m.coeffs ⟨j, hjd⟩).val := by
      cases t with
      | zero => exact Nat.mod_zero _
      | succ t' =>
        have : NeZero (t' + 1) := ⟨Nat.succ_ne_zero t'⟩
        exact Nat.mod_eq_of_lt (ZMod.val_lt _)
    simp only [padResidues, polyResidues, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn, hjd, ↓reduceDIte,
      Option.map_some, Option.getD_some, Nat.mod_mod, hrm, BFV.delta, coeffs_mapPoly,
      Int.coe_castRingHom, coeffs_smul, Pi.smul_apply, smul_eq_mul, BFV.coeffs_plainLift,
      ← Int.natCast_mul, Int.cast_natCast, ZMod.val_natCast]
  have hct := shamirKeyGenEncrypt_eq 1 s ePk u e0 e1 a ((BFV.delta q t : ℤ) • BFV.plainLift m)
    _ hmQ
  dsimp only [shamirBfvDecryptPipelineResidues]
  rw [hct, intResidues_castPoly_eq, shamirShares_eq hkn hnq (castPoly s) rsFlat,
    ThresholdFHE.shamirPartialsZip_eq 1 (fun _ _ => hpos) ct _ e_sm]
  exact ThresholdFHE.shamirBfvDecryptResidues_eq hcop (fun hd ht _ hne => hnodup hd ht hne)
    (fun hd ht _ hne => hbound hd ht hne) (fun hd ht _ => hS hd ht) ct _

/-- Exact semantic agreement for `shamirBgvDecryptPipelineResidues` against
`ThresholdFHE.shamirBgvDecrypt` on `PublicKey.encryptDet` and `PublicKey.keyGenDet`
(carrying `[NeZero t]` since `ZMod.val` loses signs on `ZMod 0 = ℤ`). -/
theorem shamirBgvDecryptPipelineResidues_eq {d t q k n : ℕ} [Fact q.Prime] [NeZero t]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    {coalition : List ℕ} {S : Finset (Fin n)}
    (hnodup : d ≠ 0 → t ≠ 1 → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → t ≠ 1 → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → t ≠ 1 → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (s ePk u e0 e1 : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (rsFlat : List ℕ) (e_sm : Fin n → Negacyclic ℤ d) :
    let r := decodeShamirRand d q k rsFlat hkn hnq
    let ct := encryptDet t (keyGenDet t (castPoly s) a (castPoly ePk))
      (castPoly u) (castPoly e0) (castPoly e1) (castPoly (centerLiftPoly m))
    shamirBgvDecryptPipelineResidues d t q k n coalition
        ⟨List.ofFn s.coeffs, List.ofFn ePk.coeffs, List.ofFn u.coeffs,
         List.ofFn e0.coeffs, List.ofFn e1.coeffs, polyResidues a.coeffs, polyResidues m.coeffs⟩
        rsFlat (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (ThresholdFHE.shamirBgvDecrypt t hcop S ct
        (fun i => ThresholdFHE.shamirPartial n (t : ℤ) ct
          (ThresholdFHE.shamirShare hkn hnq r (castPoly s) i) (e_sm i))).coeffs := by
  intro r ct
  have hpos : 0 < q := (Fact.out : q.Prime).pos
  have : NeZero q := ⟨hpos.ne'⟩
  have hmQ : padResidues d q ((polyResidues m.coeffs).map fun r =>
      (valMinAbsResidue t r % (q : ℤ)).toNat) =
      polyResidues (castPoly (q := q) (centerLiftPoly m)).coeffs := by
    have hcl : ((polyResidues m.coeffs).map fun r => (valMinAbsResidue t r % (q : ℤ)).toNat) =
        polyResidues (castPoly (q := q) (centerLiftPoly m)).coeffs := by
      have hi := intResidues_castPoly (fun _ => hpos) (centerLiftPoly m)
      have hmap : ((polyResidues m.coeffs).map fun r => (valMinAbsResidue t r % (q : ℤ)).toNat) =
          (List.ofFn (centerLiftPoly m).coeffs).map fun c => (c % (q : ℤ)).toNat :=
        List.ext_getElem (by simp [polyResidues]) fun j hj _ => by
          have hjd : j < d := by simpa [polyResidues] using hj
          simp only [List.getElem_map, polyResidues, List.getElem_ofFn, coeffs_centerLiftPoly,
            valMinAbsResidue_val]
      exact hmap.trans hi
    rw [hcl, padResidues_polyResidues]
  have hct := shamirKeyGenEncrypt_eq t s ePk u e0 e1 a (centerLiftPoly m) _ hmQ
  dsimp only [shamirBgvDecryptPipelineResidues]
  rw [hct, intResidues_castPoly_eq, shamirShares_eq hkn hnq (castPoly s) rsFlat,
    ThresholdFHE.shamirPartialsZip_eq (t : ℤ) (fun _ _ => hpos) ct _ e_sm]
  exact ThresholdFHE.shamirBgvDecryptResidues_eq hcop (fun _ _ _ => hpos)
    (fun hd ht _ hne => hnodup hd ht hne) (fun hd ht _ hne => hbound hd ht hne)
    (fun hd ht _ => hS hd ht) ct _

/-- End-to-end correctness of `shamirBfvDecryptPipelineResidues`, deriving `k < n` and `n < q`
from `hS`, `hcop`, and `hq` when `d ≠ 0, t ≠ 1`, and chaining `shamirBfvDecryptPipelineResidues_eq`
into `shamir_bfv_decrypt_encryptDet`. -/
theorem shamirBfvDecryptPipelineResidues_correct {d t q k n B_s B_e B_u B_e' B_sm : ℕ}
    [Fact q.Prime] [NeZero t] (hcop : Nat.Coprime (Nat.factorial n) t)
    {coalition : List ℕ} {S : Finset (Fin n)}
    (hnodup : d ≠ 0 → t ≠ 1 → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → t ≠ 1 → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS_mem : d ≠ 0 → t ≠ 1 → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (s ePk u e0 e1 : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (rsFlat : List ℕ) (e_sm : Fin n → Negacyclic ℤ d)
    (hS : d ≠ 0 → t ≠ 1 → k + 1 ≤ S.card)
    (hs : d ≠ 0 → t ≠ 1 → ∀ j, |s.coeffs j| ≤ (B_s : ℤ))
    (he : d ≠ 0 → t ≠ 1 → ∀ j, |ePk.coeffs j| ≤ (B_e : ℤ))
    (hu : d ≠ 0 → t ≠ 1 → ∀ j, |u.coeffs j| ≤ (B_u : ℤ))
    (he₀ : d ≠ 0 → t ≠ 1 → ∀ j, |e0.coeffs j| ≤ (B_e' : ℤ))
    (he₁ : d ≠ 0 → t ≠ 1 → ∀ j, |e1.coeffs j| ≤ (B_e' : ℤ))
    (hsm : d ≠ 0 → t ≠ 1 → ∀ i ∈ S, ∀ j, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : d ≠ 0 → t ≠ 1 → 2 * (t * (Nat.factorial n ^ 2 * pkNoiseBound d B_s B_e B_u B_e' +
        S.card * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q) :
    shamirBfvDecryptPipelineResidues d t q k n coalition
        ⟨List.ofFn s.coeffs, List.ofFn ePk.coeffs, List.ofFn u.coeffs,
         List.ofFn e0.coeffs, List.ofFn e1.coeffs, polyResidues a.coeffs, polyResidues m.coeffs⟩
        rsFlat (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues m.coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [shamirBfvDecryptPipelineResidues, ThresholdFHE.shamirBfvDecryptResidues,
      BFV.bfvDecryptResidues, ThresholdFHE.shamirCombineResidues,
      ThresholdFHE.combineResidues, subResidues, padResidues, scaleResidues, polyResidues]
  · by_cases ht : t = 1
    · subst ht
      exact List.ext_getElem
        (by simp [shamirBfvDecryptPipelineResidues, ThresholdFHE.shamirBfvDecryptResidues,
          BFV.bfvDecryptResidues, ThresholdFHE.shamirCombineResidues,
          ThresholdFHE.combineResidues, subResidues, padResidues, scaleResidues, polyResidues])
        fun _ _ _ => by
          simp [shamirBfvDecryptPipelineResidues, ThresholdFHE.shamirBfvDecryptResidues,
            BFV.bfvDecryptResidues, scaleResidues, polyResidues, Nat.mod_one,
            Subsingleton.elim _ (0 : ZMod 1)]
    · have hkn : k < n := by
        have := hS hd ht
        have := Finset.card_le_univ S
        simp only [Fintype.card_fin] at this
        omega
      have ht2 : 2 ≤ t := by
        have := NeZero.ne t
        omega
      have hnq : n < q := by
        by_cases hmod : q % t = 0
        · have hdvd := Nat.dvd_of_mod_eq_zero hmod
          have htq : t = q :=
            ((Fact.out : q.Prime).eq_one_or_self_of_dvd t hdvd).resolve_left (by omega)
          exact Nat.lt_of_not_ge fun hge => by
            have hdvd : q ∣ Nat.factorial n := Nat.dvd_factorial (Fact.out : q.Prime).pos hge
            have h1 := Nat.dvd_gcd hdvd (show q ∣ t from htq ▸ dvd_rfl)
            rw [hcop.gcd_eq_one] at h1
            exact (Fact.out : q.Prime).ne_one (Nat.eq_one_of_dvd_one h1)
        · have hnf : n ≤ Nat.factorial n := Nat.self_le_factorial n
          have hsq : Nat.factorial n ≤ Nat.factorial n ^ 2 :=
            Nat.le_self_pow (by decide) _
          have hterm : Nat.factorial n ^ 2 ≤
              (q % t) * (Nat.factorial n ^ 2 * (t - 1)) := by
            have h1 : 1 ≤ q % t := Nat.pos_of_ne_zero hmod
            have h2 : 1 ≤ t - 1 := by omega
            calc Nat.factorial n ^ 2
                = 1 * (Nat.factorial n ^ 2 * 1) := by ring
              _ ≤ (q % t) * (Nat.factorial n ^ 2 * (t - 1)) :=
                Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
          have hlt := hq hd ht
          omega
      rw [shamirBfvDecryptPipelineResidues_eq hkn hnq hcop hnodup hbound hS_mem,
        shamir_bfv_decrypt_encryptDet hkn hnq hcop (decodeShamirRand d q k rsFlat hkn hnq)
          s ePk u e0 e1 a m S hS e_sm hs he hu he₀ he₁ hsm hq]

/-- End-to-end correctness of `shamirBgvDecryptPipelineResidues`, deriving `k < n` and `n < q`
from `hS`, `hcop`, and `hq` when `d ≠ 0, t ≠ 1`, and chaining `shamirBgvDecryptPipelineResidues_eq`
into `shamir_bgv_decrypt_encryptDet`. -/
theorem shamirBgvDecryptPipelineResidues_correct {d t q k n B_s B_e B_u B_e' B_sm : ℕ}
    [Fact q.Prime] [NeZero t] (hcop : Nat.Coprime (Nat.factorial n) t)
    {coalition : List ℕ} {S : Finset (Fin n)}
    (hnodup : d ≠ 0 → t ≠ 1 → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → t ≠ 1 → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS_mem : d ≠ 0 → t ≠ 1 → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
    (s ePk u e0 e1 : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (rsFlat : List ℕ) (e_sm : Fin n → Negacyclic ℤ d)
    (hS : d ≠ 0 → t ≠ 1 → k + 1 ≤ S.card)
    (hs : d ≠ 0 → t ≠ 1 → (t : ZMod q) ≠ 0 → ∀ j, |s.coeffs j| ≤ (B_s : ℤ))
    (he : d ≠ 0 → t ≠ 1 → (t : ZMod q) ≠ 0 → ∀ j, |ePk.coeffs j| ≤ (B_e : ℤ))
    (hu : d ≠ 0 → t ≠ 1 → (t : ZMod q) ≠ 0 → ∀ j, |u.coeffs j| ≤ (B_u : ℤ))
    (he₀ : d ≠ 0 → t ≠ 1 → (t : ZMod q) ≠ 0 → ∀ j, |e0.coeffs j| ≤ (B_e' : ℤ))
    (he₁ : d ≠ 0 → t ≠ 1 → (t : ZMod q) ≠ 0 → ∀ j, |e1.coeffs j| ≤ (B_e' : ℤ))
    (hsm : d ≠ 0 → t ≠ 1 → (t : ZMod q) ≠ 0 → ∀ i ∈ S, ∀ j, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : d ≠ 0 → t ≠ 1 → t ≠ q →
      2 * (Nat.factorial n ^ 2 * (t / 2 + t * pkNoiseBound d B_s B_e B_u B_e') +
        S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    shamirBgvDecryptPipelineResidues d t q k n coalition
        ⟨List.ofFn s.coeffs, List.ofFn ePk.coeffs, List.ofFn u.coeffs,
         List.ofFn e0.coeffs, List.ofFn e1.coeffs, polyResidues a.coeffs, polyResidues m.coeffs⟩
        rsFlat (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues m.coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [shamirBgvDecryptPipelineResidues, ThresholdFHE.shamirBgvDecryptResidues,
      BGV.bgvDecryptResidues, ThresholdFHE.shamirCombineResidues,
      ThresholdFHE.combineResidues, subResidues, padResidues, scaleResidues, polyResidues]
  · by_cases ht : t = 1
    · subst ht
      exact List.ext_getElem
        (by simp [shamirBgvDecryptPipelineResidues, ThresholdFHE.shamirBgvDecryptResidues,
          BGV.bgvDecryptResidues, ThresholdFHE.shamirCombineResidues,
          ThresholdFHE.combineResidues, subResidues, padResidues, scaleResidues, polyResidues])
        fun _ _ _ => by
          simp [shamirBgvDecryptPipelineResidues, ThresholdFHE.shamirBgvDecryptResidues,
            BGV.bgvDecryptResidues, scaleResidues, polyResidues, Nat.mod_one,
            Subsingleton.elim _ (0 : ZMod 1)]
    · have hkn : k < n := by
        have := hS hd ht
        have := Finset.card_le_univ S
        simp only [Fintype.card_fin] at this
        omega
      have ht2 : 2 ≤ t := by
        have := NeZero.ne t
        omega
      have hnq : n < q := by
        by_cases htq : t = q
        · exact Nat.lt_of_not_ge fun hge => by
            have hdvd : q ∣ Nat.factorial n := Nat.dvd_factorial (Fact.out : q.Prime).pos hge
            have h1 := Nat.dvd_gcd hdvd (show q ∣ t from htq ▸ dvd_rfl)
            rw [hcop.gcd_eq_one] at h1
            exact (Fact.out : q.Prime).ne_one (Nat.eq_one_of_dvd_one h1)
        · have hnf : n ≤ Nat.factorial n := Nat.self_le_factorial n
          have hsq : Nat.factorial n ≤ Nat.factorial n ^ 2 :=
            Nat.le_self_pow (by decide) _
          have hhalf : 1 ≤ t / 2 := by omega
          have hterm : Nat.factorial n ^ 2 ≤
              Nat.factorial n ^ 2 * (t / 2 + t * pkNoiseBound d B_s B_e B_u B_e') :=
            Nat.le_mul_of_pos_right _ (by omega)
          have hlt := hq hd ht htq
          omega
      rw [shamirBgvDecryptPipelineResidues_eq hkn hnq hcop hnodup hbound hS_mem,
        shamir_bgv_decrypt_encryptDet hkn hnq hcop (decodeShamirRand d q k rsFlat hkn hnq)
          s ePk u e0 e1 a m S hS e_sm hs he hu he₀ he₁ hsm hq]

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Turing Machine Witnesses -/

private theorem computableInPolyTime_intToRes {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {l : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hl : ComputableInPolyTime l enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => (l x).map (fun c => (c % (q x : ℤ)).toNat) ++
        List.replicate (d x - (l x).length) 0)
      enc (encList encNat) := by
  have hmod : ComputableInPolyTime (fun p : α × ℤ => (p.2 % (q p.1 : ℤ)).toNat)
      (encProd enc encIntBin) encNat :=
    ComputableInPolyTime.intBin_toNat.comp
      (ComputableInPolyTime.intBin_emod' (ComputableInPolyTime.snd enc encIntBin) (by realize_ppt))
  have hmap : ComputableInPolyTime (fun x => (l x).map fun c => (c % (q x : ℤ)).toNat)
      enc (encList encNat) :=
    ComputableInPolyTime.mapWith hmod (by fun_prop) hl
  have hpad : ComputableInPolyTime (fun x => List.replicate (d x - (l x).length) 0)
      enc (encList encNat) := by realize_ppt
  realize_ppt

private theorem computableInPolyTime_shamirShares {α : Type} {enc : α ↪ List Bool}
    {d q k n : α → ℕ} {sR rsFlat : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hsR : ComputableInPolyTime sR enc (encList encNat))
    (hrs : ComputableInPolyTime rsFlat enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => (List.range (n x)).map (shamirShareWord (d x) (q x) (k x) (sR x) (rsFlat x)))
      enc encPolyVecResidues := by
  have hsh : ComputableInPolyTime
      (fun p : α × ℕ => shamirShareWord (d p.1) (q p.1) (k p.1) (sR p.1) (rsFlat p.1) p.2)
      (encProd enc encUnary) (encList encNat) := by
    unfold shamirShareWord
    realize_ppt
  exact ComputableInPolyTime.mapWith hsh (by fun_prop) (by realize_ppt)

private theorem computableInPolyTime_pkEnc {α : Type} {enc : α ↪ List Bool}
    {d q η : α → ℕ} {inp : α → ShamirEncryptInput} {mQ : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat)
    (hinp : ComputableInPolyTime inp enc encShamirEncryptInput)
    (hmQ : ComputableInPolyTime mQ enc (encList encNat)) :
    ComputableInPolyTime
      (fun x =>
        let toRes (l : List ℤ) :=
          l.map (fun c => (c % (q x : ℤ)).toNat) ++ List.replicate (d x - l.length) 0
        let aR := padResidues (d x) (q x) (inp x).a
        encryptDetResidues (d x) (q x) (η x)
          (aR, mulAddRes (d x) (q x) (η x) aR (toRes (inp x).s) (toRes (inp x).ePk))
          (toRes (inp x).u) (toRes (inp x).e0) (toRes (inp x).e1) (mQ x))
      enc encCtResidues := by
  have hsR := computableInPolyTime_intToRes hd hq (by realize_ppt :
    ComputableInPolyTime (fun x => (inp x).s) enc (encList encIntBin))
  have hePkR := computableInPolyTime_intToRes hd hq (by realize_ppt :
    ComputableInPolyTime (fun x => (inp x).ePk) enc (encList encIntBin))
  have huR := computableInPolyTime_intToRes hd hq (by realize_ppt :
    ComputableInPolyTime (fun x => (inp x).u) enc (encList encIntBin))
  have he0R := computableInPolyTime_intToRes hd hq (by realize_ppt :
    ComputableInPolyTime (fun x => (inp x).e0) enc (encList encIntBin))
  have he1R := computableInPolyTime_intToRes hd hq (by realize_ppt :
    ComputableInPolyTime (fun x => (inp x).e1) enc (encList encIntBin))
  have haR : ComputableInPolyTime (fun x => padResidues (d x) (q x) (inp x).a)
      enc (encList encNat) := by realize_ppt
  have hpk1 : ComputableInPolyTime (fun x => mulAddRes (d x) (q x) (η x)
      (padResidues (d x) (q x) (inp x).a)
      ((inp x).s.map (fun c => (c % (q x : ℤ)).toNat) ++ List.replicate (d x - (inp x).s.length) 0)
      ((inp x).ePk.map (fun c => (c % (q x : ℤ)).toNat) ++
        List.replicate (d x - (inp x).ePk.length) 0)) enc (encList encNat) := by
    unfold mulAddRes
    realize_ppt
  exact computableInPolyTime_encryptDetResidues hd hq hη (haR.prod hpk1) huR he0R he1R hmQ

/-- `shamirCombinePipelineResidues` is computable in uniform polynomial time with unary `d, k, n`
and binary `q, scale, coalition, ct, s, rsFlat, e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirCombinePipelineResidues {α : Type} {enc : α ↪ List Bool}
    {d q k n : α → ℕ} {scale : α → ℤ} {coalition : α → List ℕ}
    {ct : α → List ℕ × List ℕ} {s rsFlat : α → List ℕ} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hscale : ComputableInPolyTime scale enc encIntBin)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hrs : ComputableInPolyTime rsFlat enc (encList encNat))
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => shamirCombinePipelineResidues (d x) (q x) (k x) (n x) (scale x) (coalition x)
        (ct x) (s x) (rsFlat x) (e_sm x))
      enc (encList encNat) := by
  have hsR : ComputableInPolyTime (fun x => padResidues (d x) (q x) (s x))
      enc (encList encNat) := by realize_ppt
  have hsh := computableInPolyTime_shamirShares hd hq hk hn hsR hrs
  have hp := ThresholdFHE.computableInPolyTime_shamirPartialsZip hd hq hn hscale hct hsh he
  exact ThresholdFHE.computableInPolyTime_shamirCombineResidues hd hq hn hc hct hp

/-- `shamirBfvDecryptPipelineResidues` is computable in uniform polynomial time with unary `d, k, n`
and binary `t, q, coalition, inp, rsFlat, e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirBfvDecryptPipelineResidues {α : Type} {enc : α ↪ List Bool}
    {d t q k n : α → ℕ} {coalition : α → List ℕ} {inp : α → ShamirEncryptInput}
    {rsFlat : α → List ℕ} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hinp : ComputableInPolyTime inp enc encShamirEncryptInput)
    (hrs : ComputableInPolyTime rsFlat enc (encList encNat))
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => shamirBfvDecryptPipelineResidues (d x) (t x) (q x) (k x) (n x) (coalition x)
        (inp x) (rsFlat x) (e_sm x))
      enc (encList encNat) := by
  have hsR := computableInPolyTime_intToRes hd hq (by realize_ppt :
    ComputableInPolyTime (fun x => (inp x).s) enc (encList encIntBin))
  have hmQ : ComputableInPolyTime
      (fun x => (inp x).m.map fun r => (q x / t x * (r % t x)) % q x) enc (encList encNat) := by
    realize_ppt
  have hct := computableInPolyTime_pkEnc hd hq (ComputableInPolyTime.const 1) hinp hmQ
  have hsh := computableInPolyTime_shamirShares hd hq hk hn hsR hrs
  have hp := ThresholdFHE.computableInPolyTime_shamirPartialsZip hd hq hn
    (ComputableInPolyTime.const 1) hct hsh he
  exact ThresholdFHE.computableInPolyTime_shamirBfvDecryptResidues hd ht hq hn hc hct hp

/-- `shamirBgvDecryptPipelineResidues` is computable in uniform polynomial time with unary `d, k, n`
and binary `t, q, coalition, inp, rsFlat, e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_shamirBgvDecryptPipelineResidues {α : Type} {enc : α ↪ List Bool}
    {d t q k n : α → ℕ} {coalition : α → List ℕ} {inp : α → ShamirEncryptInput}
    {rsFlat : α → List ℕ} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hc : ComputableInPolyTime coalition enc (encList encNat))
    (hinp : ComputableInPolyTime inp enc encShamirEncryptInput)
    (hrs : ComputableInPolyTime rsFlat enc (encList encNat))
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => shamirBgvDecryptPipelineResidues (d x) (t x) (q x) (k x) (n x) (coalition x)
        (inp x) (rsFlat x) (e_sm x))
      enc (encList encNat) := by
  have hsR := computableInPolyTime_intToRes hd hq (by realize_ppt :
    ComputableInPolyTime (fun x => (inp x).s) enc (encList encIntBin))
  have hmQ : ComputableInPolyTime
      (fun x => (inp x).m.map fun r => (valMinAbsResidue (t x) r % (q x : ℤ)).toNat)
      enc (encList encNat) := by
    have hv : ComputableInPolyTime (fun p : α × ℕ => valMinAbsResidue (t p.1) p.2)
        (encProd enc encNat) encIntBin := by realize_ppt
    have hstep : ComputableInPolyTime
        (fun p : α × ℕ => (valMinAbsResidue (t p.1) p.2 % (q p.1 : ℤ)).toNat)
        (encProd enc encNat) encNat :=
      ComputableInPolyTime.intBin_toNat.comp
        (ComputableInPolyTime.intBin_emod' hv (by realize_ppt))
    exact ComputableInPolyTime.mapWith hstep (by fun_prop) (by realize_ppt)
  have hct := computableInPolyTime_pkEnc hd hq ht hinp hmQ
  have hscale : ComputableInPolyTime (fun x => (t x : ℤ)) enc encIntBin := by realize_ppt
  have hsh := computableInPolyTime_shamirShares hd hq hk hn hsR hrs
  have hp := ThresholdFHE.computableInPolyTime_shamirPartialsZip hd hq hn hscale hct hsh he
  exact ThresholdFHE.computableInPolyTime_shamirBgvDecryptResidues hd ht hq hn hc hct hp

/-! ### 4. Closed Active and Boundary Pipeline Witnesses -/

-- W1: Active end-to-end native Shamir BFV, BGV, and combine pipeline witness at
-- `d = 2, t = 11, q = 131071, k = 1, n = 3, S = {1, 2}` (`n!^2 % 11 = 3`, `modInv 3 11 = 4 ≠ 1`)
-- recovering `m = [2, 3]` and pinning `shamirCombinePipelineResidues = [930, 432]`.
private example :
    let inp : ShamirEncryptInput :=
      ⟨[1, -1], [1, 0], [0, 1], [1, 0], [0, 1], [13, 29], [2, 3]⟩
    let eSm : List (List ℤ) := [[1, 0], [1, 0], [1, 0]]
    shamirBfvDecryptPipelineResidues 2 11 131071 1 3 [1, 2] inp [4, 4] eSm = [2, 3] ∧
    shamirBgvDecryptPipelineResidues 2 11 131071 1 3 [1, 2] inp [4, 4] eSm = [2, 3] ∧
    shamirCombinePipelineResidues 2 131071 1 3 1 [1, 2] ([3, 5], [19, 23]) [1, 2] [4, 4] eSm =
      [930, 432] ∧
    ∃ hq : Fact (Nat.Prime 131071),
      let _ := hq
      let ct0 : Ciphertext 2 131071 := ⟨ofCoeffs ![3, 5], ofCoeffs ![19, 23]⟩
      let s0 : Negacyclic (ZMod 131071) 2 := ofCoeffs ![1, 2]
      shamirCombinePipelineResidues 2 131071 1 3 1 [1, 2] (ctResidues ct0)
          (polyResidues s0.coeffs) [4, 4] eSm =
        polyResidues (ThresholdFHE.shamirCombine ({1, 2} : Finset (Fin 3)) ct0
          fun i => ThresholdFHE.shamirPartial 3 1 ct0
            (ThresholdFHE.shamirShare (by decide : 1 < 3) (by decide : 3 < 131071)
              (decodeShamirRand 2 131071 1 [4, 4] (by decide) (by decide)) s0 i)
            (ofCoeffs ![1, 0])).coeffs := by
  intro inp eSm
  have hq : Fact (Nat.Prime 131071) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 131071) := hq
  have hbfv : shamirBfvDecryptPipelineResidues 2 11 131071 1 3 [1, 2] inp [4, 4] eSm = [2, 3] := by
    have h := shamirBfvDecryptPipelineResidues_correct (d := 2) (t := 11) (q := 131071)
      (k := 1) (n := 3) (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1) (B_sm := 1)
      (coalition := [1, 2]) (S := {1, 2}) (by decide)
      (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ => by decide)
      (ofCoeffs ![1, -1]) (ofCoeffs ![1, 0]) (ofCoeffs ![0, 1]) (ofCoeffs ![1, 0])
      (ofCoeffs ![0, 1]) (ofCoeffs ![13, 29]) (ofCoeffs ![2, 3]) [4, 4]
      (fun _ => ofCoeffs ![1, 0]) (fun _ _ => by decide)
      (fun _ _ j => by fin_cases j <;> simp) (fun _ _ j => by fin_cases j <;> simp)
      (fun _ _ j => by fin_cases j <;> simp) (fun _ _ j => by fin_cases j <;> simp)
      (fun _ _ j => by fin_cases j <;> simp) (fun _ _ _ _ j => by fin_cases j <;> simp)
      (fun _ _ => by norm_num [pkNoiseBound])
    simpa only [inp, eSm, polyResidues, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
      show (13 : ZMod 131071).val = 13 from ZMod.val_natCast_of_lt (by decide),
      show (29 : ZMod 131071).val = 29 from ZMod.val_natCast_of_lt (by decide),
      show (2 : ZMod 11).val = 2 from ZMod.val_natCast_of_lt (by decide),
      show (3 : ZMod 11).val = 3 from ZMod.val_natCast_of_lt (by decide)] using h
  have hbgv : shamirBgvDecryptPipelineResidues 2 11 131071 1 3 [1, 2] inp [4, 4] eSm = [2, 3] := by
    have h := shamirBgvDecryptPipelineResidues_correct (d := 2) (t := 11) (q := 131071)
      (k := 1) (n := 3) (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1) (B_sm := 1)
      (coalition := [1, 2]) (S := {1, 2}) (by decide)
      (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ => by decide)
      (ofCoeffs ![1, -1]) (ofCoeffs ![1, 0]) (ofCoeffs ![0, 1]) (ofCoeffs ![1, 0])
      (ofCoeffs ![0, 1]) (ofCoeffs ![13, 29]) (ofCoeffs ![2, 3]) [4, 4]
      (fun _ => ofCoeffs ![1, 0]) (fun _ _ => by decide)
      (fun _ _ _ j => by fin_cases j <;> simp) (fun _ _ _ j => by fin_cases j <;> simp)
      (fun _ _ _ j => by fin_cases j <;> simp) (fun _ _ _ j => by fin_cases j <;> simp)
      (fun _ _ _ j => by fin_cases j <;> simp) (fun _ _ _ _ _ j => by fin_cases j <;> simp)
      (fun _ _ _ => by norm_num [pkNoiseBound])
    simpa only [inp, eSm, polyResidues, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
      show (13 : ZMod 131071).val = 13 from ZMod.val_natCast_of_lt (by decide),
      show (29 : ZMod 131071).val = 29 from ZMod.val_natCast_of_lt (by decide),
      show (2 : ZMod 11).val = 2 from ZMod.val_natCast_of_lt (by decide),
      show (3 : ZMod 11).val = 3 from ZMod.val_natCast_of_lt (by decide)] using h
  refine ⟨hbfv, hbgv, by decide +kernel, hq, ?_⟩
  exact shamirCombinePipelineResidues_eq (by decide) (by decide) 1
    (fun _ _ => by decide) (fun _ _ => by decide) (fun _ => by decide) _ _ [4, 4]
    (fun _ => ofCoeffs ![1, 0])

-- W2: Boundary pipeline agreements (`d = 0`, `t = 1`, `t = 0`, and `S = ∅` with out-of-range
-- coalition `[7]`).
private example :
    let inp0 : ShamirEncryptInput := ⟨[], [], [], [], [], [], []⟩
    let inp1 : ShamirEncryptInput := ⟨[1], [0], [0], [0], [0], [2], [0]⟩
    shamirCombinePipelineResidues 0 5 0 1 1 [] ([], []) [] [] [] = [] ∧
    shamirBfvDecryptPipelineResidues 1 1 5 0 1 [7, 7] inp1 [] [[0]] = [0] ∧
    shamirBgvDecryptPipelineResidues 1 1 5 0 1 [7, 7] inp1 [] [[0]] = [0] ∧
    shamirBfvDecryptPipelineResidues 0 0 5 0 1 [] inp0 [] [] = [] ∧
    ∃ hq : Fact (Nat.Prime 5),
      let _ := hq
      let ct0 : Ciphertext 1 5 := ⟨ofCoeffs ![2], ofCoeffs ![3]⟩
      shamirCombinePipelineResidues 1 5 0 1 1 [7] (ctResidues ct0)
          (polyResidues (ofCoeffs ![1] : Negacyclic (ZMod 5) 1).coeffs) []
          (List.ofFn fun _ : Fin 1 => List.ofFn (0 : Negacyclic ℤ 1).coeffs) =
        polyResidues (ThresholdFHE.shamirCombine (∅ : Finset (Fin 1)) ct0
          fun i => ThresholdFHE.shamirPartial 1 1 ct0
            (ThresholdFHE.shamirShare (by decide : 0 < 1) (by decide : 1 < 5)
              (decodeShamirRand 1 5 0 [] (by decide) (by decide)) (ofCoeffs ![1]) i) 0).coeffs := by
  intro inp0 inp1
  have hq : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 5) := hq
  refine ⟨by decide, by decide, by decide, by decide, hq, ?_⟩
  exact shamirCombinePipelineResidues_eq (by decide) (by decide) 1
    (fun _ h => absurd h Finset.not_nonempty_empty)
    (fun _ h => absurd h Finset.not_nonempty_empty)
    (fun _ i => by
      fin_cases i
      simp) _ _ [] _

end Cslib.Crypto.RLWE.PublicKey
