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
`shamirBgvDecryptResidues`) into full-input uniform polynomial-time pipelines (background:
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
   `shamirBgvDecryptResidues`, and proves exact recovery of `m` for arbitrary (including composite
   and power-of-two) ciphertext moduli `q` via `Protocols.ThresholdRSA.sum_lagrangeInt_mul_eval`,
   `BFV.decrypt_correct_int`, and `BGV.decrypt_of_phase`.

## Scope

Reuses `encCtResidues`, `encIntPolyList` (from
`CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean`), `encList encNat`,
`encList encIntBin`, and `encUnary` directly, adding only `encShamirEncryptInput` for the
seven-field `ShamirEncryptInput` bundle. Only ring degree `d`, threshold `k`, and party count `n`
use unary `encUnary`; moduli `t, q`, `scale`, coalition indices (via `min i n`), keys, randomness,
smudging errors, and ciphertexts remain binary. `shamirBfvDecryptPipelineResidues_eq` gates its
coalition hypotheses on `d ≠ 0 → 1 < t` (since `t = 0` and `t = 1` collapse both sides to
`List.replicate d 0`). `shamirBgvDecryptPipelineResidues_eq` carries `[NeZero t]` because
`ZMod.val` loses signs on `ZMod 0 = ℤ`. Both `_correct` theorems hold for every ciphertext
modulus `q` (no primality assumption), assume `d ≠ 0 → Nat.Coprime (n!) t`, gate `hnodup`/`hbound`
on `d ≠ 0 → t ≠ 1` only (since `k + 1 ≤ S.card` implies `S.Nonempty`), and carry `[NeZero t]`
because `t = 0` collapses `BFV.delta q 0 = q / 0 = 0` in BFV and makes `t / 2 = 0` while
`ZMod 0 = ℤ` is unbounded in BGV. All definitions are computable. Registered under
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
  for arbitrary (possibly composite) `q` via integer-Lagrange reconstruction of `shamirShareWord`
  (`Protocols.ThresholdRSA.sum_lagrangeInt_mul_eval`), `BFV.decrypt_correct_int`, and
  `BGV.decrypt_of_phase`.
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

private theorem sum_lagrangeInt_mul_shareWord {d q k n : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (rsFlat : List ℕ) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card) :
    ∑ i ∈ S, (Protocols.ThresholdRSA.lagrangeInt n S i : ZMod q) •
        decodePolyResidues d q (shamirShareWord d q k (polyResidues s.coeffs) rsFlat i.val) =
      (Nat.factorial n : ZMod q) • s := by
  ext j
  let f : Polynomial ℤ :=
    Polynomial.C ((s.coeffs j).val : ℤ) +
      ∑ m ∈ Finset.range k,
        Polynomial.C ((rsFlat.getD (m * d + j.val) 0 : ℕ) : ℤ) * Polynomial.X ^ (m + 1)
  have hf_deg : f.degree < (S.card : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt Polynomial.degree_C_le
        (by exact_mod_cast lt_of_lt_of_le (Nat.zero_lt_succ k) hS)
    · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro m hm
      have hmk : m + 1 < k + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hm)
      exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
        (by exact_mod_cast lt_of_lt_of_le hmk hS)
  have hf_eval (i : Fin n) :
      ((f.eval ((i.val : ℤ) + 1) : ℤ) : ZMod q) =
        (decodePolyResidues d q
          (shamirShareWord d q k (polyResidues s.coeffs) rsFlat i.val)).coeffs j := by
    simp only [decodePolyResidues, shamirShareWord, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range, j.isLt, Option.map_some, Option.getD_some,
      Polynomial.natCast_evalCoeffListMod, Polynomial.eval_ofCoeffList, List.map_cons,
      Polynomial.evalCoeffList_cons]
    rw [Polynomial.evalCoeffList_map_eq_sum_range (Nat.cast (R := ZMod q)) 0 Nat.cast_zero _ _
      (n := k) (by simp)]
    simp only [f, polyResidues, List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.getD_some,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Int.cast_add, Int.cast_natCast, Int.cast_sum,
      Int.cast_mul, Int.cast_pow, Int.cast_one, ZMod.natCast_zmod_val, Finset.mul_sum]
    refine congrArg (s.coeffs j + ·) (Finset.sum_congr rfl fun m hm => ?_)
    have hmk : m < k := Finset.mem_range.mp hm
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hmk,
      Option.map_some, Option.getD_some, pow_succ]
    push_cast
    ring
  have hf0 : ((f.eval 0 : ℤ) : ZMod q) = s.coeffs j := by
    simp only [f, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  have hZ := congrArg (fun z : ℤ => (z : ZMod q))
    (Protocols.ThresholdRSA.sum_lagrangeInt_mul_eval hf_deg)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, hf_eval, hf0] at hZ
  simpa only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    smul_eq_mul] using hZ

private theorem shamirCombine_shareWord_eq {d q k n : ℕ} [NeZero q] (scale : ℤ)
    (s : Negacyclic (ZMod q) d) (rsFlat : List ℕ) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (ct : Ciphertext d q) (e_sm : Fin n → Negacyclic ℤ d) :
    ThresholdFHE.shamirCombine S ct
        (fun i => ThresholdFHE.shamirPartial n scale ct
          (decodePolyResidues d q (shamirShareWord d q k (polyResidues s.coeffs) rsFlat i.val))
          (e_sm i)) =
      ((Nat.factorial n ^ 2 : ℕ) : ZMod q) • ct.phase s -
        castPoly (scale • ∑ i ∈ S, Protocols.ThresholdRSA.lagrangeInt n S i • e_sm i) := by
  have hrec := sum_lagrangeInt_mul_shareWord s rsFlat S hS
  have hterm (i : Fin n) :
      (Protocols.ThresholdRSA.lagrangeInt n S i : ZMod q) •
          ThresholdFHE.shamirPartial n scale ct
            (decodePolyResidues d q (shamirShareWord d q k (polyResidues s.coeffs) rsFlat i.val))
            (e_sm i) =
        (Nat.factorial n : ZMod q) •
            (ct.mask * ((Protocols.ThresholdRSA.lagrangeInt n S i : ZMod q) •
              decodePolyResidues d q
                (shamirShareWord d q k (polyResidues s.coeffs) rsFlat i.val))) +
          castPoly (scale • (Protocols.ThresholdRSA.lagrangeInt n S i • e_sm i)) := by
    simp only [ThresholdFHE.shamirPartial, ThresholdFHE.partialScaled, smul_add, mul_smul_comm]
    congr 1
    · rw [smul_comm]
    · rw [map_zsmul, map_zsmul, map_zsmul, Int.cast_smul_eq_zsmul (ZMod q), smul_comm]
  simp only [ThresholdFHE.shamirCombine, ThresholdFHE.combine, Ciphertext.phase, hterm,
    Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.mul_sum, hrec, ← map_sum, smul_sub]
  rw [mul_smul_comm, ← mul_smul, ← sq, Nat.cast_pow]
  abel

private theorem shamirShares_decode_eq {d q k n : ℕ} [NeZero q] (s : Negacyclic (ZMod q) d)
    (rsFlat : List ℕ) :
    (List.range n).map (shamirShareWord d q k (polyResidues s.coeffs) rsFlat) =
      List.ofFn fun i : Fin n =>
        polyResidues (decodePolyResidues d q
          (shamirShareWord d q k (polyResidues s.coeffs) rsFlat i.val)).coeffs :=
  List.ext_getElem (by simp) fun i hi _ => by
    have hin : i < n := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, decodePolyResidues,
      Negacyclic.coeffs_ofCoeffs]
    refine List.ext_getElem (by simp [shamirShareWord, polyResidues]) fun j hj _ => ?_
    have hjd : j < d := by simpa [shamirShareWord, polyResidues] using hj
    have hlt := Polynomial.evalCoeffListMod_lt_modulus (p := q) (i + 1)
      ((polyResidues s.coeffs).getD j 0 ::
        (List.range k).map fun m => rsFlat.getD (m * d + j) 0)
    simp only [polyResidues, List.getElem_ofFn, shamirShareWord, List.getElem_map,
      List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hjd,
      Option.map_some, Option.getD_some]
    rw [ZMod.val_natCast_of_lt (by simpa [polyResidues, List.getD_eq_getElem?_getD] using hlt)]

private theorem bfvMQ_eq {d t q : ℕ} (m : Negacyclic (ZMod t) d) :
    padResidues d q ((polyResidues m.coeffs).map fun r => (q / t * (r % t)) % q) =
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

private theorem bgvMQ_eq {d t q : ℕ} [NeZero q] [NeZero t] (m : Negacyclic (ZMod t) d) :
    padResidues d q ((polyResidues m.coeffs).map fun r =>
      (valMinAbsResidue t r % (q : ℤ)).toNat) =
      polyResidues (castPoly (q := q) (centerLiftPoly m)).coeffs := by
  have hcl : ((polyResidues m.coeffs).map fun r => (valMinAbsResidue t r % (q : ℤ)).toNat) =
      polyResidues (castPoly (q := q) (centerLiftPoly m)).coeffs := by
    have hi := intResidues_castPoly (fun _ => NeZero.pos q) (centerLiftPoly m)
    have hmap : ((polyResidues m.coeffs).map fun r => (valMinAbsResidue t r % (q : ℤ)).toNat) =
        (List.ofFn (centerLiftPoly m).coeffs).map fun c => (c % (q : ℤ)).toNat :=
      List.ext_getElem (by simp [polyResidues]) fun j hj _ => by
        have hjd : j < d := by simpa [polyResidues] using hj
        simp only [List.getElem_map, polyResidues, List.getElem_ofFn, coeffs_centerLiftPoly,
          valMinAbsResidue_val]
    exact hmap.trans hi
  rw [hcl, padResidues_polyResidues]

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
    ThresholdFHE.shamirPartialsZip_eq scale (fun _ _ _ => hq.pos) ct _ e_sm]
  exact ThresholdFHE.shamirCombineResidues_eq (fun _ _ => hq.pos) (fun hd _ hne => hnodup hd hne)
    (fun hd _ hne => hbound hd hne) (fun hd _ => hS hd) ct _

/-- Exact semantic agreement for `shamirBfvDecryptPipelineResidues` against
`ThresholdFHE.shamirBfvDecrypt` on `PublicKey.encryptDet` and `PublicKey.keyGenDet`, with coalition
hypotheses gated on `d ≠ 0 → 1 < t`. -/
theorem shamirBfvDecryptPipelineResidues_eq {d t q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    {coalition : List ℕ} {S : Finset (Fin n)}
    (hnodup : d ≠ 0 → 1 < t → S.Nonempty → coalition.Nodup)
    (hbound : d ≠ 0 → 1 < t → S.Nonempty → ∀ i ∈ coalition, i < n)
    (hS : d ≠ 0 → 1 < t → ∀ i : Fin n, i ∈ S ↔ i.val ∈ coalition)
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
  have hct := shamirKeyGenEncrypt_eq 1 s ePk u e0 e1 a ((BFV.delta q t : ℤ) • BFV.plainLift m)
    _ (bfvMQ_eq m)
  dsimp only [shamirBfvDecryptPipelineResidues]
  rw [hct, intResidues_castPoly_eq, shamirShares_eq hkn hnq (castPoly s) rsFlat,
    ThresholdFHE.shamirPartialsZip_eq 1 (fun _ _ _ => hpos) ct _ e_sm]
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
  have hct := shamirKeyGenEncrypt_eq t s ePk u e0 e1 a (centerLiftPoly m) _ (bgvMQ_eq m)
  dsimp only [shamirBgvDecryptPipelineResidues]
  rw [hct, intResidues_castPoly_eq, shamirShares_eq hkn hnq (castPoly s) rsFlat,
    ThresholdFHE.shamirPartialsZip_eq (t : ℤ) (fun _ _ _ => hpos) ct _ e_sm]
  exact ThresholdFHE.shamirBgvDecryptResidues_eq hcop (fun _ _ _ => hpos)
    (fun hd ht _ hne => hnodup hd ht hne) (fun hd ht _ hne => hbound hd ht hne)
    (fun hd ht _ => hS hd ht) ct _

/-- End-to-end correctness of `shamirBfvDecryptPipelineResidues` for arbitrary (possibly
composite) ciphertext modulus `q`, reconstructing `shamirShareWord` directly over `ℤ` via
`Protocols.ThresholdRSA.sum_lagrangeInt_mul_eval` and applying `BFV.decrypt_correct_int`. -/
theorem shamirBfvDecryptPipelineResidues_correct {d t q k n B_s B_e B_u B_e' B_sm : ℕ}
    [NeZero t] (hcop : d ≠ 0 → Nat.Coprime (Nat.factorial n) t)
    {coalition : List ℕ} {S : Finset (Fin n)}
    (hnodup : d ≠ 0 → t ≠ 1 → coalition.Nodup)
    (hbound : d ≠ 0 → t ≠ 1 → ∀ i ∈ coalition, i < n)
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
      BFV.bfvDecryptResidues, ThresholdFHE.shamirCombineResidues, ThresholdFHE.combineResidues,
      subResidues, padResidues, scaleResidues, polyResidues]
  · by_cases ht : t = 1
    · subst ht
      exact List.ext_getElem
        (by simp [shamirBfvDecryptPipelineResidues, ThresholdFHE.shamirBfvDecryptResidues,
          BFV.bfvDecryptResidues, ThresholdFHE.shamirCombineResidues, ThresholdFHE.combineResidues,
          subResidues, padResidues, scaleResidues, polyResidues])
        fun _ _ _ => by simp [shamirBfvDecryptPipelineResidues,
          ThresholdFHE.shamirBfvDecryptResidues, BFV.bfvDecryptResidues, scaleResidues,
          polyResidues, Nat.mod_one, Subsingleton.elim _ (0 : ZMod 1)]
    · have hpos : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (hq hd ht)
      have : NeZero q := ⟨hpos.ne'⟩
      let ct := encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly ePk))
        (castPoly u) (castPoly e0) (castPoly e1) (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m))
      dsimp only [shamirBfvDecryptPipelineResidues]
      rw [shamirKeyGenEncrypt_eq 1 s ePk u e0 e1 a _ _ (bfvMQ_eq m), intResidues_castPoly_eq,
        shamirShares_decode_eq (castPoly s) rsFlat,
        ThresholdFHE.shamirPartialsZip_eq 1 (fun _ _ _ => hpos) ct _ e_sm,
        ThresholdFHE.shamirBfvDecryptResidues_eq (hcop hd) (fun _ _ _ _ => hnodup hd ht)
          (fun _ _ _ _ => hbound hd ht) (fun _ _ _ => hS_mem hd ht)]
      refine congrArg polyResidues (congrArg Negacyclic.coeffs ?_)
      let F : ℕ := Nat.factorial n ^ 2
      let m_int : Negacyclic ℤ d := (F : ℤ) • BFV.plainLift m
      let v : Negacyclic ℤ d := (F : ℤ) • (ePk * u + e1 - e0 * s) -
        ∑ i ∈ S, Protocols.ThresholdRSA.lagrangeInt n S i • e_sm i
      have hdec : BFV.decrypt t 0 ⟨0, ThresholdFHE.shamirCombine S ct
          fun i => ThresholdFHE.shamirPartial n 1 ct (decodePolyResidues d q
            (shamirShareWord d q k (polyResidues (castPoly (q := q) s).coeffs) rsFlat i.val))
            (e_sm i)⟩ = castPoly (q := t) m_int := by
        refine BFV.decrypt_correct_int 0 _ m_int v ?_ fun j => ?_
        · rw [Ciphertext.phase, mul_zero, sub_zero,
            shamirCombine_shareWord_eq 1 (castPoly s) rsFlat S (hS hd ht) ct e_sm,
            phase_encryptDet_keyGenDet, Nat.cast_one, one_smul, one_smul]
          ext j
          simp only [F, m_int, v, ← map_mul, coeffs_sub, coeffs_add, coeffs_smul, Pi.sub_apply,
            Pi.add_apply, Pi.smul_apply, coeffs_mapPoly, Int.coe_castRingHom, smul_eq_mul,
            Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
          ring
        · have hm_j : |m_int.coeffs j| ≤ (F * (t - 1) : ℕ) := by
            simpa only [m_int, coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast,
              Nat.cast_mul] using mul_le_mul_of_nonneg_left (BFV.abs_plainLift_le m j) (by omega)
          have h1 : |((F : ℤ) • (ePk * u + e1 - e0 * s)).coeffs j| ≤
              (F * pkNoiseBound d B_s B_e B_u B_e' : ℕ) := by
            simpa only [coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast,
              Nat.cast_mul] using mul_le_mul_of_nonneg_left
              (abs_pkNoise_le (hs hd ht) (he hd ht) (hu hd ht) (he₀ hd ht) (he₁ hd ht) j) (by omega)
          have hv_j := (abs_sub _ _).trans
            (add_le_add h1 (ThresholdFHE.abs_sum_lagrangeInt_smul_le S e_sm (hsm hd ht) j))
          have hq' : (2 : ℤ) * ((t : ℤ) * ((F * pkNoiseBound d B_s B_e B_u B_e' : ℕ) +
              (S.card * F * B_sm : ℕ)) + ((q % t : ℕ) : ℤ) * (F * (t - 1) : ℕ)) < (q : ℤ) := by
            exact_mod_cast hq hd ht
          simp only [F, v, coeffs_sub, Pi.sub_apply] at hm_j hv_j hq' ⊢
          nlinarith [Int.natCast_nonneg t, Int.natCast_nonneg (q % t)]
      rw [ThresholdFHE.shamirBfvDecrypt, hdec]
      simpa only [F, m_int, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod t), Int.cast_natCast,
        BFV.castPoly_plainLift] using ThresholdFHE.cancel_unit_factorial_sq (hcop hd) m

private theorem shamirBgv_shareWord_correct {d t q k n B_v B_sm : ℕ} [NeZero q]
    (hcop : Nat.Coprime (Nat.factorial n) t) (s : Negacyclic (ZMod q) d) (rsFlat : List ℕ)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card) (ct : Ciphertext d q) (v : Negacyclic ℤ d)
    (m : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly v) (hmod : castPoly (q := t) v = m)
    (hv : ∀ j, |v.coeffs j| ≤ (B_v : ℤ))
    (hsm : ∀ i ∈ S, ∀ j, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : 2 * (Nat.factorial n ^ 2 * B_v + S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    ThresholdFHE.shamirBgvDecrypt t hcop S ct
      (fun i => ThresholdFHE.shamirPartial n (t : ℤ) ct
        (decodePolyResidues d q (shamirShareWord d q k (polyResidues s.coeffs) rsFlat i.val))
        (e_sm i)) = m := by
  let F : ℕ := Nat.factorial n ^ 2
  let v' : Negacyclic ℤ d := (F : ℤ) • v -
    (t : ℤ) • ∑ i ∈ S, Protocols.ThresholdRSA.lagrangeInt n S i • e_sm i
  have hdec : BGV.decrypt t 0 ⟨0, ThresholdFHE.shamirCombine S ct
      (fun i => ThresholdFHE.shamirPartial n (t : ℤ) ct
        (decodePolyResidues d q (shamirShareWord d q k (polyResidues s.coeffs) rsFlat i.val))
        (e_sm i))⟩ = (F : ZMod t) • m := by
    refine BGV.decrypt_of_phase 0 _ v' _ ?_ ?_ fun j => ?_
    · rw [Ciphertext.phase, mul_zero, sub_zero,
        shamirCombine_shareWord_eq (t : ℤ) s rsFlat S hS ct e_sm, hphase]
      ext j
      simp only [F, v', coeffs_sub, coeffs_smul, Pi.sub_apply, Pi.smul_apply, coeffs_mapPoly,
        Int.coe_castRingHom, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    · simp only [v', map_sub, map_zsmul, ZMod.natCast_self, zero_smul, sub_zero, hmod,
        ← Int.cast_smul_eq_zsmul (ZMod t), Int.cast_natCast]
    · have h1 : |((F : ℤ) • v).coeffs j| ≤ (F * B_v : ℕ) := by
        simpa only [coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast,
          Nat.cast_mul] using mul_le_mul_of_nonneg_left (hv j) (by omega)
      have h2 := ThresholdFHE.abs_sum_lagrangeInt_smul_le S e_sm hsm j
      have htri := abs_sub (((F : ℤ) • v).coeffs j)
        ((t : ℤ) * (∑ i ∈ S, Protocols.ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs j)
      rw [abs_mul, Int.abs_natCast] at htri
      have hq' : (2 : ℤ) * ((F * B_v : ℕ) + (t : ℤ) * (S.card * F * B_sm : ℕ)) < (q : ℤ) := by
        exact_mod_cast (show F * B_v + t * (S.card * F * B_sm) =
          F * B_v + S.card * F * t * B_sm by ring) ▸ hq
      simp only [v', coeffs_sub, coeffs_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp only [coeffs_smul, Pi.smul_apply, smul_eq_mul] at htri h1
      nlinarith [Int.natCast_nonneg t]
  rw [ThresholdFHE.shamirBgvDecrypt, hdec]
  exact ThresholdFHE.cancel_unit_factorial_sq hcop m

/-- End-to-end correctness of `shamirBgvDecryptPipelineResidues` for arbitrary (possibly
composite) ciphertext modulus `q`, reconstructing `shamirShareWord` directly over `ℤ` via
`Protocols.ThresholdRSA.sum_lagrangeInt_mul_eval` and applying `BGV.decrypt_of_phase`. -/
theorem shamirBgvDecryptPipelineResidues_correct {d t q k n B_s B_e B_u B_e' B_sm : ℕ}
    [NeZero t] (hcop : d ≠ 0 → Nat.Coprime (Nat.factorial n) t)
    {coalition : List ℕ} {S : Finset (Fin n)}
    (hnodup : d ≠ 0 → t ≠ 1 → coalition.Nodup)
    (hbound : d ≠ 0 → t ≠ 1 → ∀ i ∈ coalition, i < n)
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
        fun _ _ _ => by simp [shamirBgvDecryptPipelineResidues,
          ThresholdFHE.shamirBgvDecryptResidues, BGV.bgvDecryptResidues, scaleResidues,
          polyResidues, Nat.mod_one, Subsingleton.elim _ (0 : ZMod 1)]
    · have hpos : 0 < q := by
        by_cases hteq : t = q
        · exact hteq ▸ NeZero.pos t
        · exact lt_of_le_of_lt (Nat.zero_le _) (hq hd ht hteq)
      have : NeZero q := ⟨hpos.ne'⟩
      let ct := encryptDet t (keyGenDet t (castPoly s) a (castPoly ePk))
        (castPoly u) (castPoly e0) (castPoly e1) (castPoly (centerLiftPoly m))
      dsimp only [shamirBgvDecryptPipelineResidues]
      rw [shamirKeyGenEncrypt_eq t s ePk u e0 e1 a _ _ (bgvMQ_eq m), intResidues_castPoly_eq,
        shamirShares_decode_eq (castPoly s) rsFlat,
        ThresholdFHE.shamirPartialsZip_eq (t : ℤ) (fun _ _ _ => hpos) ct _ e_sm,
        ThresholdFHE.shamirBgvDecryptResidues_eq (hcop hd) (fun _ _ _ => hpos)
          (fun _ _ _ _ => hnodup hd ht) (fun _ _ _ _ => hbound hd ht) (fun _ _ _ => hS_mem hd ht)]
      refine congrArg polyResidues (congrArg Negacyclic.coeffs ?_)
      by_cases hteq : t = q
      · subst hteq
        rw [ThresholdFHE.shamirBgvDecrypt,
          shamirCombine_shareWord_eq (t : ℤ) (castPoly s) rsFlat S (hS hd ht) ct e_sm,
          phase_encryptDet_keyGenDet, ZMod.natCast_self, zero_smul, zero_add,
          BGV.castPoly_smul_nat, ZMod.natCast_self, zero_smul, sub_zero,
          castPoly_centerLiftPoly, BGV.decrypt, Ciphertext.phase, mul_zero, sub_zero,
          castPoly_centerLiftPoly, ThresholdFHE.cancel_unit_factorial_sq (hcop hd)]
      · have htq : (t : ZMod q) ≠ 0 := fun h0 => by
          obtain ⟨m', hm'⟩ := (ZMod.natCast_eq_zero_iff t q).mp h0
          have hm2 : 2 ≤ m' := by
            by_contra h
            have := NeZero.pos t
            rcases (show m' = 0 ∨ m' = 1 by omega) with rfl | rfl <;> simp_all
          have hle : q ≤ t / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
          have hmul : q ≤ Nat.factorial n ^ 2 * (t / 2 + t * pkNoiseBound d B_s B_e B_u B_e') := by
            simpa only [one_mul] using Nat.mul_le_mul
              (Nat.one_le_pow 2 (Nat.factorial n) (Nat.factorial_pos n))
              (hle.trans (Nat.le_add_right _ _))
          have := hq hd ht hteq
          omega
        exact shamirBgv_shareWord_correct (hcop hd) (castPoly s) rsFlat S (hS hd ht) ct
          (centerLiftPoly m + (t : ℤ) • (ePk * u + e1 - e0 * s)) m e_sm
          (by
            rw [phase_encryptDet_keyGenDet, map_add, BGV.castPoly_smul_nat, add_comm]
            simp)
          (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero])
          (BGV.abs_encrypt_phase_le m
            (abs_pkNoise_le (hs hd ht htq) (he hd ht htq) (hu hd ht htq) (he₀ hd ht htq)
              (he₁ hd ht htq)))
          (hsm hd ht htq) (hq hd ht hteq)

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
      (coalition := [1, 2]) (S := {1, 2}) (fun _ => by decide)
      (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide)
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
      (coalition := [1, 2]) (S := {1, 2}) (fun _ => by decide)
      (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide)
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

-- W3: Composite-`q` correctness witnesses (`q = 131072 = 2^17` for BFV and BGV with active noise,
-- `q % t = 7 ≠ 0`, `modInv 3 11 = 4 ≠ 1`; and `t = q = 4` for BGV).
private example :
    let inp : ShamirEncryptInput :=
      ⟨[1, -1], [1, 0], [0, 1], [1, 0], [0, 1], [13, 29], [2, 3]⟩
    let inp4 : ShamirEncryptInput := ⟨[1], [2], [3], [1], [2], [3], [3]⟩
    let eSm : List (List ℤ) := [[1, 0], [1, 0], [1, 0]]
    ¬ Nat.Prime 131072 ∧ ¬ Nat.Prime 4 ∧
    shamirBfvDecryptPipelineResidues 2 11 131072 1 3 [1, 2] inp [4, 4] eSm = [2, 3] ∧
    shamirBgvDecryptPipelineResidues 2 11 131072 1 3 [1, 2] inp [4, 4] eSm = [2, 3] ∧
    shamirBgvDecryptPipelineResidues 1 4 4 0 1 [0] inp4 [] [[9]] = [3] := by
  intro inp inp4 eSm
  have hbfv := shamirBfvDecryptPipelineResidues_correct (d := 2) (t := 11) (q := 131072)
    (k := 1) (n := 3) (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1) (B_sm := 1)
    (coalition := [1, 2]) (S := {1, 2}) (fun _ => by decide)
    (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide)
    (ofCoeffs ![1, -1]) (ofCoeffs ![1, 0]) (ofCoeffs ![0, 1]) (ofCoeffs ![1, 0])
    (ofCoeffs ![0, 1]) (ofCoeffs ![13, 29]) (ofCoeffs ![2, 3]) [4, 4]
    (fun _ => ofCoeffs ![1, 0]) (fun _ _ => by decide)
    (fun _ _ j => by fin_cases j <;> simp) (fun _ _ j => by fin_cases j <;> simp)
    (fun _ _ j => by fin_cases j <;> simp) (fun _ _ j => by fin_cases j <;> simp)
    (fun _ _ j => by fin_cases j <;> simp) (fun _ _ _ _ j => by fin_cases j <;> simp)
    (fun _ _ => by norm_num [pkNoiseBound])
  have hbgv := shamirBgvDecryptPipelineResidues_correct (d := 2) (t := 11) (q := 131072)
    (k := 1) (n := 3) (B_s := 1) (B_e := 1) (B_u := 1) (B_e' := 1) (B_sm := 1)
    (coalition := [1, 2]) (S := {1, 2}) (fun _ => by decide)
    (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide)
    (ofCoeffs ![1, -1]) (ofCoeffs ![1, 0]) (ofCoeffs ![0, 1]) (ofCoeffs ![1, 0])
    (ofCoeffs ![0, 1]) (ofCoeffs ![13, 29]) (ofCoeffs ![2, 3]) [4, 4]
    (fun _ => ofCoeffs ![1, 0]) (fun _ _ => by decide)
    (fun _ _ _ j => by fin_cases j <;> simp) (fun _ _ _ j => by fin_cases j <;> simp)
    (fun _ _ _ j => by fin_cases j <;> simp) (fun _ _ _ j => by fin_cases j <;> simp)
    (fun _ _ _ j => by fin_cases j <;> simp) (fun _ _ _ _ _ j => by fin_cases j <;> simp)
    (fun _ _ _ => by norm_num [pkNoiseBound])
  have hbgv4 := shamirBgvDecryptPipelineResidues_correct (d := 1) (t := 4) (q := 4)
    (k := 0) (n := 1) (B_s := 0) (B_e := 0) (B_u := 0) (B_e' := 0) (B_sm := 0)
    (coalition := [0]) (S := {0}) (fun _ => by decide)
    (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide)
    (ofCoeffs ![1]) (ofCoeffs ![2]) (ofCoeffs ![3]) (ofCoeffs ![1])
    (ofCoeffs ![2]) (ofCoeffs ![3]) (ofCoeffs ![3]) []
    (fun _ => ofCoeffs ![9]) (fun _ _ => by decide)
    (fun _ _ h => absurd (ZMod.natCast_self 4) h) (fun _ _ h => absurd (ZMod.natCast_self 4) h)
    (fun _ _ h => absurd (ZMod.natCast_self 4) h) (fun _ _ h => absurd (ZMod.natCast_self 4) h)
    (fun _ _ h => absurd (ZMod.natCast_self 4) h) (fun _ _ h => absurd (ZMod.natCast_self 4) h)
    (fun _ _ h => absurd rfl h)
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · simpa only [inp, eSm, polyResidues, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
      show (13 : ZMod 131072).val = 13 from ZMod.val_natCast_of_lt (by decide),
      show (29 : ZMod 131072).val = 29 from ZMod.val_natCast_of_lt (by decide),
      show (2 : ZMod 11).val = 2 from ZMod.val_natCast_of_lt (by decide),
      show (3 : ZMod 11).val = 3 from ZMod.val_natCast_of_lt (by decide)] using hbfv
  · simpa only [inp, eSm, polyResidues, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
      show (13 : ZMod 131072).val = 13 from ZMod.val_natCast_of_lt (by decide),
      show (29 : ZMod 131072).val = 29 from ZMod.val_natCast_of_lt (by decide),
      show (2 : ZMod 11).val = 2 from ZMod.val_natCast_of_lt (by decide),
      show (3 : ZMod 11).val = 3 from ZMod.val_natCast_of_lt (by decide)] using hbgv
  · simpa only [inp4, polyResidues, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
      Matrix.cons_val_zero, show (3 : ZMod 4).val = 3 from ZMod.val_natCast_of_lt (by decide)]
      using hbgv4

end Cslib.Crypto.RLWE.PublicKey
