/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Native
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.TFHEGates
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.GatesNative
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.NativeParams

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Multi-Key TFHE Bootstrapping and Gates

Provides full-input polynomial-time native residue-list realizations, exact semantic equivalences,
and uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the multi-key
TFHE bootstrapping and gate layers in
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/TFHE.lean` and
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/TFHEGates.lean`, reusing `MKCtResidues`,
`encMKCtResidues`, `mkAddResidues`, `TFHEPBSParams`, `lweModSwitchResidues`,
`sampleExtractResidues`, `lweKeySwitchResidues`, and `signLUTResidues`:

1. **Framed binary encodings and projections** (`MKUniEncResidues`, `encMKUniEncResidues`,
   `mkUniEncResidues`, `MKLWECtResidues`, `encMKLWECtResidues`, `mkLWECtResidues`,
   `MKTFHEEvalKeysResidues`, `encMKTFHEEvalKeysResidues`, `mkTFHEEvalKeysResidues`).
2. **Hybrid external product, CMux, blind rotation, and PBS** (`mkExtProdResidues`,
   `mkCMuxResidues`, `mkBlindRotateResidues`, `mkPBSResidues`): derives `k := pk.length` and caps
   gadget decompositions via `min` so only `d` uses unary `encUnary`.
3. **Sample extraction, LWE key switching, full PBS, and Boolean gates**
   (`mkSampleExtractResidues`, `mkLWEKeySwitchResidues`, `mkFullPBSResidues`,
   `mkBootBinGateAffineResidues`, `mkBootBinGateResidues`).
4. **One-round smudged decoding and end-to-end gate pipeline** (`mkLWEPartialResidues`,
   `mkLWECombineResidues`, `mkLWEDecodeBoolResidues`, `mkTFHEGateEvalDecodePipelineResidues`):
   composes `mkBootBinGateResidues`, per-party `mkLWEPartialResidues`, and
   `mkLWEDecodeBoolResidues`.

## Scope

This module supplies native word-level residue arithmetic, semantic equivalences, and uniform
multi-tape Turing machine witnesses for multi-key TFHE bootstrapping, bootstrapped Boolean gates,
and smudged partial decoding. Modulus guards on the semantic equivalences are:
`mkExtProdResidues_eq` and `mkCMuxResidues_eq` guard `0 < q` on `d ≠ 0 → ℓ ≠ 0 → b ≠ 0 →`;
`mkBlindRotateResidues_eq` and `mkPBSResidues_eq` guard `0 < q` on `d ≠ 0 →`;
`mkSampleExtractResidues_eq` requires `[NeZero d]` and guards `0 < q` on `1 < d → k ≠ 0 →`;
`mkLWEKeySwitchResidues_eq` guards `0 < q` on `k ≠ 0 → d ≠ 0 → b_ks ≠ 0 → ℓ_ks ≠ 0 →`;
`mkFullPBSResidues_eq` requires `[NeZero d]` and guards `0 < q` unconditionally;
`mkBootBinGateAffineResidues_eq` and `mkLWEPartialResidues_eq` guard `0 < q` unconditionally;
`mkLWECombineResidues_eq` guards `0 < q` on `k ≠ 0 →`; and
`mkBootBinGateResidues_eq`, `mkLWEDecodeBoolResidues_eq`, and
`mkTFHEGateEvalDecodePipelineResidues_eq` require no `0 < q` guard (with `[NeZero d]` on the gate
and pipeline theorems, including `q = 0` and `q = 1`).
On the uniform polynomial-time witnesses, `d` is unary on ring-level operations, PBS, sample
extraction, gates, and the pipeline; `n` is unary on `mkLWEKeySwitchResidues`, `mkFullPBSResidues`,
`mkBootBinGateResidues`, and `mkTFHEGateEvalDecodePipelineResidues`; and all remaining parameters
(including `k`, `q`, `b`, `ℓ`, `b_ks`, `ℓ_ks`, `i`, `e_sm`, keys, and ciphertexts) are binary.
Gaussian/sub-Gaussian noise bounds, `8 ∣ q` decoding soundness, and `IND-CPA^D` security remain in
the companion algebraic and security modules. Headline theorems are collected in the result
registry entry `multikey-tfhe-native` (`CslibFrontierResults.Entries.MultiKeyTFHENative`).

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKUniEncResidues`,
  `Cslib.Crypto.RLWE.MultiKey.encMKUniEncResidues`, `Cslib.Crypto.RLWE.MultiKey.mkUniEncResidues`:
  native record, binary encoding, and canonical projection for `MKUniEnc`.
* `Cslib.Crypto.RLWE.MultiKey.MKLWECtResidues`,
  `Cslib.Crypto.RLWE.MultiKey.encMKLWECtResidues`, `Cslib.Crypto.RLWE.MultiKey.mkLWECtResidues`:
  native record, binary encoding, and canonical projection for `MKLWECiphertext`.
* `Cslib.Crypto.RLWE.MultiKey.MKTFHEEvalKeysResidues`,
  `Cslib.Crypto.RLWE.MultiKey.encMKTFHEBKResidues`,
  `Cslib.Crypto.RLWE.MultiKey.encMKTFHEEvalKeysResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkTFHEEvalKeysResidues`: bundled native evaluation keys, binary
  bootstrapping-key and evaluation-key encodings, and canonical projection.
* `Cslib.Crypto.RLWE.MultiKey.mkExtProdResidues`, `Cslib.Crypto.RLWE.MultiKey.mkCMuxResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBlindRotateResidues`, `Cslib.Crypto.RLWE.MultiKey.mkPBSResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkSampleExtractResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkLWEKeySwitchResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkFullPBSResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBootBinGateAffineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBootBinGateResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkLWEPartialResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkLWECombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkLWEDecodeBoolResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkTFHEGateEvalDecodePipelineResidues`: native residue evaluators
  and end-to-end bootstrapped gate evaluation-to-decode pipeline.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkExtProdResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkCMuxResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBlindRotateResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkPBSResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkSampleExtractResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkLWEKeySwitchResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkFullPBSResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBootBinGateAffineResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBootBinGateResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkLWEPartialResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkLWECombineResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkLWEDecodeBoolResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkTFHEGateEvalDecodePipelineResidues_eq`: exact semantic
  equivalences on canonical residue projections.
* `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkExtProdResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkCMuxResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBlindRotateResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkPBSResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkSampleExtractResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkLWEKeySwitchResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkFullPBSResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBootBinGateAffineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBootBinGateResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkLWEPartialResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkLWECombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkLWEDecodeBoolResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkTFHEGateEvalDecodePipelineResidues`:
  uniform `@[fun_prop]` polynomial-time Turing machine witnesses.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], Advances in Cryptology – EUROCRYPT
  2012, Lecture Notes in Computer Science 7237, pp. 483–501, Springer, 2012.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, Lecture Notes in Computer Science 10031, pp. 3–33, Springer, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  Advances in Cryptology – CRYPTO 2013, Lecture Notes in Computer Science 8042, pp. 75–92,
  Springer, 2013.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Negacyclic Cslib.Circuits Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.TFHE
open Turing.MultiTapeTM

/-! ### 1. Framed Binary Encodings and Canonical Projections -/

/-- Native residue-list representation of a party's multi-key uni-encryption `MKUniEnc d q ℓ`. -/
@[ext] structure MKUniEncResidues where
  /-- Gadget-shifted message encryption residue vector `dVec`. -/
  dVec : List (List ℕ)
  /-- Gadget-shifted randomness encryption residue vector `fVec`. -/
  fVec : List (List ℕ)
  deriving DecidableEq

/-- Binary encoding of `MKUniEncResidues` via `enc_structure`. -/
enc_structure encMKUniEncResidues : MKUniEncResidues where
  dVec : encPolyVecResidues, fVec : encPolyVecResidues

/-- Native residue-list representation of a `k`-party scalar `MKLWECiphertext k n q`. -/
@[ext] structure MKLWECtResidues where
  /-- Per-party scalar LWE mask residue vectors. -/
  masks : List (List ℕ)
  /-- Shared scalar body residue. -/
  body : ℕ
  deriving DecidableEq

/-- Binary encoding of `MKLWECtResidues` via `enc_structure`. -/
enc_structure encMKLWECtResidues : MKLWECtResidues where
  masks : encPolyVecResidues, body : encNat

/-- Bundled native evaluation keys `(a, a', pk, bk, ksk)` for multi-key TFHE bootstrapping. -/
@[ext] structure MKTFHEEvalKeysResidues where
  /-- First CRS gadget vector `a`. -/
  a : List (List ℕ)
  /-- Second CRS gadget vector `a'`. -/
  a' : List (List ℕ)
  /-- Per-party public-key gadget vectors `pk i`. -/
  pk : List (List (List ℕ))
  /-- Per-party uni-encrypted bootstrapping keys `bk i j`. -/
  bk : List (List MKUniEncResidues)
  /-- Per-party LWE key-switching keys `ksk i`. -/
  ksk : List (List (List (List ℕ × ℕ)))
  deriving DecidableEq

/-- Canonical binary encoding for per-party multi-key TFHE bootstrapping keys `bk i j`. -/
abbrev encMKTFHEBKResidues : List (List MKUniEncResidues) ↪ List Bool :=
  encList (encList encMKUniEncResidues)

/-- Binary encoding of `MKTFHEEvalKeysResidues` via `enc_structure`. -/
enc_structure encMKTFHEEvalKeysResidues : MKTFHEEvalKeysResidues where
  a : encPolyVecResidues, a' : encPolyVecResidues, pk : (encList encPolyVecResidues),
  bk : encMKTFHEBKResidues, ksk : (encList encLWEKSKResidues)

/-- Canonical residue projection of `MKUniEnc`. -/
@[expose] def mkUniEncResidues {d q ℓ : ℕ} (u : MKUniEnc d q ℓ) : MKUniEncResidues where
  dVec := polyVecResidues fun t => (u.dVec t).coeffs
  fVec := polyVecResidues fun t => (u.fVec t).coeffs

/-- Canonical residue projection of `MKLWECiphertext`. -/
@[expose] def mkLWECtResidues {k n q : ℕ} (ct : MKLWECiphertext k n q) : MKLWECtResidues where
  masks := polyVecResidues ct.masks
  body := ct.body.val

/-- Canonical residue projection of bundled multi-key TFHE evaluation keys. -/
@[expose] def mkTFHEEvalKeysResidues {k d q ℓ n ℓ_ks : ℕ}
    (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ)
    (ksk : Fin k → LWEKeySwitchKey d n q ℓ_ks) : MKTFHEEvalKeysResidues where
  a := polyVecResidues fun t => (a t).coeffs
  a' := polyVecResidues fun t => (a' t).coeffs
  pk := List.ofFn fun i => polyVecResidues fun t => (pk i t).coeffs
  bk := List.ofFn fun i => List.ofFn fun j => mkUniEncResidues (bk i j)
  ksk := List.ofFn fun i => lweKSKResidues (ksk i)

/-! ### 2. Native Multi-Key TFHE Operations -/

/-- Native hybrid external product realizing `mkExtProd`, deriving `k := pk.length` and capping
gadget decompositions at `min` of the paired key/CRS lengths and `ℓ` so only `d` is unary. -/
@[expose] def mkExtProdResidues (d q b ℓ i : ℕ) (a a' : List (List ℕ))
    (pk : List (List (List ℕ))) (u : MKUniEncResidues) (ct : MKCtResidues) : MKCtResidues :=
  let zero := List.replicate d 0
  let vtPk := (ct.masks.zip pk).map fun (mj, pkj) =>
    (polyDecompResidues d q b (min (max pkj.length u.dVec.length) ℓ) mj, pkj)
  let vb := polyDecompResidues d q b (min (max a.length u.dVec.length) ℓ) ct.body
  let wPos := (vtPk.map fun (vj, pkj) => negacyclicInnerResidues d q vj pkj).foldl
    (addResidues q) zero
  let w := subResidues q wPos (negacyclicInnerResidues d q vb a)
  let vw := polyDecompResidues d q b (min (max a'.length u.fVec.length) ℓ) w
  let wA' := negacyclicInnerResidues d q vw a'
  let masks := ((List.range vtPk.length).zip vtPk).map fun (j, vj, _) =>
    let t := negacyclicInnerResidues d q vj u.dVec
    if j = i then addResidues q t wA' else t
  let body := addResidues q (negacyclicInnerResidues d q vb u.dVec)
    (negacyclicInnerResidues d q vw u.fVec)
  ⟨masks, body⟩

/-- Native multi-key homomorphic CMux gate `ct₀ + (ct₁ - ct₀) ⊡ u` modulo `q`. -/
@[expose] def mkCMuxResidues (d q b ℓ i : ℕ) (a a' : List (List ℕ))
    (pk : List (List (List ℕ))) (u : MKUniEncResidues) (ct₀ ct₁ : MKCtResidues) : MKCtResidues :=
  let diff : MKCtResidues :=
    ⟨(ct₁.masks.zip ct₀.masks).map fun p => subResidues q p.1 p.2,
     subResidues q ct₁.body ct₀.body⟩
  mkAddResidues q ct₀ (mkExtProdResidues d q b ℓ i a a' pk u diff)

/-- Native multi-key blind rotation realizing `mkBlindRotate`, folding `mkCMuxResidues` over
`((List.range pk.length).zip (bk.zip a_lwe))` and `bki.zip ai`. Returns
`⟨List.replicate pk.length [], []⟩` when `d = 0` or `q = 0` so fold accumulators stay bounded. -/
@[expose] def mkBlindRotateResidues (d q b ℓ : ℕ) (a a' : List (List ℕ))
    (pk : List (List (List ℕ))) (bk : List (List MKUniEncResidues))
    (a_lwe : List (List ℕ)) (b_lwe : ℕ) (tv : List ℕ) : MKCtResidues :=
  if d = 0 || q = 0 then ⟨List.replicate pk.length [], []⟩
  else
    let init : MKCtResidues :=
      ⟨List.replicate pk.length (List.replicate d 0),
       monomialMulResidues d q (2 * d - b_lwe % (2 * d)) tv⟩
    ((List.range pk.length).zip (bk.zip a_lwe)).foldl
      (fun acc (i, bki, ai) =>
        (bki.zip ai).foldl
          (fun acc' (u, aj) =>
            let rot : MKCtResidues :=
              ⟨acc'.masks.map (monomialMulResidues d q aj),
               monomialMulResidues d q aj acc'.body⟩
            mkCMuxResidues d q b ℓ i a a' pk u acc' rot)
          acc)
      init

/-- Native multi-key PBS accumulator realizing `mkPBS`, modulus-switching `ct` to `2 * d` via
`lweModSwitchResidues` and calling `mkBlindRotateResidues`. -/
@[expose] def mkPBSResidues (d q b ℓ : ℕ) (a a' : List (List ℕ))
    (pk : List (List (List ℕ))) (bk : List (List MKUniEncResidues))
    (tv : List ℕ) (ct : MKLWECtResidues) : MKCtResidues :=
  let a_ms := ct.masks.map fun row => (lweModSwitchResidues q (2 * d) (row, 0)).1
  let b_ms := (lweModSwitchResidues q (2 * d) ([], ct.body)).2
  mkBlindRotateResidues d q b ℓ a a' pk bk a_ms b_ms tv

/-- Native multi-key RLWE-to-LWE sample extraction realizing `mkSampleExtract`, reusing
`sampleExtractResidues` on each party's mask polynomial. -/
@[expose] def mkSampleExtractResidues (d q : ℕ) (ct : MKCtResidues) : MKLWECtResidues where
  masks := ct.masks.map fun m => (sampleExtractResidues d q (m, [])).1
  body := ct.body.getD 0 0 % q

/-- Native per-party multi-key LWE key switching realizing `mkLWEKeySwitch`, reusing
`lweKeySwitchResidues` over `ksk.zip ct.masks`. -/
@[expose] def mkLWEKeySwitchResidues (d n q b_ks ℓ_ks : ℕ)
    (ksk : List (List (List (List ℕ × ℕ)))) (ct : MKLWECtResidues) : MKLWECtResidues :=
  let sw := (ksk.zip ct.masks).map fun (kski, mi) =>
    lweKeySwitchResidues d n q b_ks ℓ_ks kski (mi, 0)
  ⟨sw.map Prod.fst, (ct.body % q + (sw.map Prod.snd).sum) % q⟩

/-- Native full chainable multi-key TFHE programmable bootstrapping realizing `mkFullPBS`. -/
@[expose] def mkFullPBSResidues (d n q : ℕ) (p : TFHEPBSParams) (a a' : List (List ℕ))
    (pk : List (List (List ℕ))) (bk : List (List MKUniEncResidues))
    (ksk : List (List (List (List ℕ × ℕ)))) (tv : List ℕ) (ct : MKLWECtResidues) :
    MKLWECtResidues :=
  mkLWEKeySwitchResidues d n q p.bKs p.ellKs ksk
    (mkSampleExtractResidues d q (mkPBSResidues d q p.bG p.ellBr a a' pk bk tv ct))

/-- Native affine shifted-sum multi-key LWE input for `BootBinGate` (`.and`, `.or`, `.xor`). -/
@[expose] def mkBootBinGateAffineResidues (q : ℕ) (ct₁ ct₂ : MKLWECtResidues) :
    BootBinGate → MKLWECtResidues
  | .and =>
      ⟨(ct₁.masks.zip ct₂.masks).map fun p => addResidues q p.1 p.2,
       (ct₁.body + ct₂.body + (q - (q / 8) % q)) % q⟩
  | .or =>
      ⟨(ct₁.masks.zip ct₂.masks).map fun p => addResidues q p.1 p.2,
       (ct₁.body + ct₂.body + q / 8) % q⟩
  | .xor =>
      ⟨(ct₁.masks.zip ct₂.masks).map fun p => (addResidues q p.1 p.2).map fun x => (2 * x) % q,
       (2 * (ct₁.body + ct₂.body) + 2 * (q / 8)) % q⟩

/-- Native bootstrapped multi-key binary gate realizing `mkBootBinGate`, reusing
`signLUTResidues`. -/
@[expose] def mkBootBinGateResidues (d n q : ℕ) (p : TFHEPBSParams) (a a' : List (List ℕ))
    (pk : List (List (List ℕ))) (bk : List (List MKUniEncResidues))
    (ksk : List (List (List (List ℕ × ℕ)))) (op : BootBinGate)
    (ct₁ ct₂ : MKLWECtResidues) : MKLWECtResidues :=
  mkFullPBSResidues d n q p a a' pk bk ksk (signLUTResidues d q)
    (mkBootBinGateAffineResidues q ct₁ ct₂ op)

/-- Native 1-round smudged scalar LWE partial decryption share realizing `mkLWEPartial`. -/
@[expose] def mkLWEPartialResidues (q : ℕ) (mask s_i : List ℕ) (e_sm : ℤ) : ℕ :=
  let dot := ((mask.zip s_i).map fun x => x.1 * x.2 % q).sum % q
  (((dot : ℤ) + e_sm) % (q : ℤ)).toNat

/-- Native multi-key scalar LWE partial-share combination realizing `mkLWECombine`. -/
@[expose] def mkLWECombineResidues (q : ℕ) (body : ℕ) (partials : List ℕ) : ℕ :=
  ((((body % q : ℕ) : ℤ) - (partials.sum % q : ℕ)) % (q : ℤ)).toNat

/-- Native upper-half-circle sign-bit Boolean decoder realizing `mkLWEDecodeBool`. -/
@[expose] def mkLWEDecodeBoolResidues (q : ℕ) (body : ℕ) (partials : List ℕ) : Bool :=
  decide (mkLWECombineResidues q body partials < q / 2)

/-- End-to-end native multi-key TFHE gate evaluation, smudged partial decryption, and Boolean
decoding pipeline. -/
@[expose] def mkTFHEGateEvalDecodePipelineResidues (d n q : ℕ) (p : TFHEPBSParams)
    (keys : MKTFHEEvalKeysResidues) (op : BootBinGate) (ct₁ ct₂ : MKLWECtResidues)
    (s : List (List ℕ)) (e_sm : List ℤ) : Bool :=
  let ctOut := mkBootBinGateResidues d n q p keys.a keys.a' keys.pk keys.bk keys.ksk op ct₁ ct₂
  let partials := (ctOut.masks.zip (s.zip e_sm)).map fun (m, si, ei) =>
    mkLWEPartialResidues q m si ei
  mkLWEDecodeBoolResidues q ctOut.body partials

/-! ### 3. Bounds Helpers and Exact Semantic Equivalences -/

private theorem mkExtProdResidues_bounds (d q b ℓ i : ℕ) (hq : d ≠ 0 → q ≠ 0)
    (a a' : List (List ℕ)) (pk : List (List (List ℕ))) (u : MKUniEncResidues)
    (ct : MKCtResidues) :
    let out := mkExtProdResidues d q b ℓ i a a' pk u ct
    out.masks.length ≤ pk.length ∧
      (∀ m ∈ out.masks, m.length ≤ d ∧ ∀ r ∈ m, r < q) ∧
      out.body.length ≤ d ∧ ∀ r ∈ out.body, r < q := by
  dsimp only [mkExtProdResidues]
  refine ⟨by simp, fun m hm => ?_,
    (addResidues_bounds d q hq _ _ (negacyclicInnerResidues_bounds d q hq _ _).1).1,
    (addResidues_bounds d q hq _ _ (negacyclicInnerResidues_bounds d q hq _ _).1).2⟩
  obtain ⟨⟨_, vj, _⟩, _, rfl⟩ := List.mem_map.mp hm
  have ht := negacyclicInnerResidues_bounds d q hq vj u.dVec
  split_ifs
  · exact addResidues_bounds d q hq _ _ ht.1
  · exact ht

private theorem mkCMuxResidues_bounds (d q b ℓ i : ℕ) (hq : d ≠ 0 → q ≠ 0)
    (a a' : List (List ℕ)) (pk : List (List (List ℕ))) (u : MKUniEncResidues)
    (ct₀ ct₁ : MKCtResidues) (h₀ : ∀ m ∈ ct₀.masks, m.length ≤ d ∧ ∀ r ∈ m, r < q)
    (h₀b : ct₀.body.length ≤ d) :
    let out := mkCMuxResidues d q b ℓ i a a' pk u ct₀ ct₁
    out.masks.length ≤ pk.length ∧
      (∀ m ∈ out.masks, m.length ≤ d ∧ ∀ r ∈ m, r < q) ∧
      out.body.length ≤ d ∧ ∀ r ∈ out.body, r < q := by
  dsimp only [mkCMuxResidues, mkAddResidues]
  let diff : MKCtResidues :=
    ⟨(ct₁.masks.zip ct₀.masks).map fun p => subResidues q p.1 p.2, subResidues q ct₁.body ct₀.body⟩
  have hb := addResidues_bounds d q hq ct₀.body
    (mkExtProdResidues d q b ℓ i a a' pk u diff).body h₀b
  refine ⟨by
    simp only [List.length_map, List.length_zip]
    exact (min_le_right _ _).trans (mkExtProdResidues_bounds d q b ℓ i hq a a' pk u diff).1,
    fun m hm => ?_, hb.1, hb.2⟩
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hm
  exact addResidues_bounds d q hq x y (h₀ x (List.of_mem_zip hxy).1).1

private theorem mkExtProdResidues_eq_pos {k d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (i : Fin k) (u : MKUniEnc d q ℓ) (ct : MKCiphertext k d q) :
    mkExtProdResidues d q b ℓ i.val (polyVecResidues fun t => (a t).coeffs)
        (polyVecResidues fun t => (a' t).coeffs)
        (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs)
        (mkUniEncResidues u) (mkCtResidues ct) =
      mkCtResidues (mkExtProd b a a' pk i u ct) := by
  have hvtPk : ((mkCtResidues ct).masks.zip
        (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs)).map
        (fun (mj, pkj) =>
          (polyDecompResidues d q b (min (max pkj.length (mkUniEncResidues u).dVec.length) ℓ) mj,
           pkj)) =
      List.ofFn fun j : Fin k =>
        (polyVecResidues fun t => (castPoly (q := q) (polyDecomp b ℓ (ct.masks j) t)).coeffs,
         polyVecResidues fun t => (pk j t).coeffs) :=
    List.ext_getElem (by simp [mkCtResidues, polyVecResidues]) fun _ _ _ => by
      simp [mkCtResidues, mkUniEncResidues, polyVecResidues, polyDecompResidues_eq]
  have hwPos : (((List.ofFn fun j : Fin k =>
        (polyVecResidues fun t => (castPoly (q := q) (polyDecomp b ℓ (ct.masks j) t)).coeffs,
         polyVecResidues fun t => (pk j t).coeffs)).map fun (vj, pkj) =>
        negacyclicInnerResidues d q vj pkj).foldl (addResidues q) (List.replicate d 0)) =
      polyResidues (∑ j : Fin k, ∑ t : Fin ℓ,
        castPoly (q := q) (polyDecomp b ℓ (ct.masks j) t) * pk j t).coeffs := by
    rw [List.map_ofFn]
    have h := foldl_addResidues_eq
      (List.ofFn fun j : Fin k => ∑ t : Fin ℓ, castPoly (q := q) (polyDecomp b ℓ (ct.masks j) t) *
        pk j t) (fun _ _ => NeZero.pos q) 0
    simpa only [Function.comp_def, List.map_ofFn, negacyclicInnerResidues_castPoly,
      show (0 : Negacyclic (ZMod q) d).coeffs = 0 from rfl, polyResidues_zero, zero_add,
      List.sum_ofFn] using h
  have hni (p : Negacyclic (ZMod q) d) (g : Fin ℓ → Negacyclic (ZMod q) d) :
      negacyclicInnerResidues d q (polyDecompResidues d q b ℓ (polyResidues p.coeffs))
        (polyVecResidues fun t => (g t).coeffs) =
      polyResidues (∑ t : Fin ℓ, castPoly (q := q) (polyDecomp b ℓ p t) * g t).coeffs :=
    polyDecompResidues_eq b ℓ p ▸ negacyclicInnerResidues_castPoly _ _
  have hsub (p₁ p₂ : Negacyclic (ZMod q) d) :
      subResidues q (polyResidues p₁.coeffs) (polyResidues p₂.coeffs) =
        polyResidues (p₁ - p₂).coeffs := subResidues_polyResidues _ _
  have hpvLen {m : ℕ} (f : Fin m → Fin d → ZMod q) : (polyVecResidues f).length = m := by
    simp [polyVecResidues]
  unfold mkExtProdResidues
  dsimp only
  rw [hvtPk, hwPos]
  simp only [mkCtResidues, mkUniEncResidues, List.length_ofFn, hpvLen, max_self, Nat.min_self,
    hni, hsub, addResidues_polyResidues, mkExtProd]
  refine MKCtResidues.ext (List.ext_getElem (by simp [polyVecResidues]) fun j hj _ => ?_) rfl
  have hjk : j < k := by simpa [polyVecResidues] using hj
  simp only [polyVecResidues, List.getElem_map, List.getElem_zip, List.getElem_range,
    List.getElem_ofFn]
  by_cases hji : j = i.val
  · rw [ite_eq_left hji, ite_eq_left (Fin.ext hji : (⟨j, hjk⟩ : Fin k) = i),
      show negacyclicInnerResidues d q
        (List.ofFn fun t => polyResidues (castPoly (q := q)
          (polyDecomp b ℓ (ct.masks ⟨j, hjk⟩) t)).coeffs)
        (List.ofFn fun t => polyResidues (u.dVec t).coeffs) = _ from
        negacyclicInnerResidues_castPoly _ _, addResidues_polyResidues]
    rfl
  · rw [ite_eq_right hji, ite_eq_right (fun h => hji (congrArg Fin.val h) : (⟨j, hjk⟩ : Fin k) ≠ i),
      show negacyclicInnerResidues d q
        (List.ofFn fun t => polyResidues (castPoly (q := q)
          (polyDecomp b ℓ (ct.masks ⟨j, hjk⟩) t)).coeffs)
        (List.ofFn fun t => polyResidues (u.dVec t).coeffs) = _ from
        negacyclicInnerResidues_castPoly _ _, add_zero]

/-- `mkExtProdResidues` agrees with `mkExtProd` whenever `d ≠ 0 → ℓ ≠ 0 → b ≠ 0 → 0 < q`. -/
theorem mkExtProdResidues_eq {k d q ℓ : ℕ} (b : ℕ) (hq : d ≠ 0 → ℓ ≠ 0 → b ≠ 0 → 0 < q)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (i : Fin k) (u : MKUniEnc d q ℓ) (ct : MKCiphertext k d q) :
    mkExtProdResidues d q b ℓ i.val (polyVecResidues fun t => (a t).coeffs)
        (polyVecResidues fun t => (a' t).coeffs)
        (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs)
        (mkUniEncResidues u) (mkCtResidues ct) =
      mkCtResidues (mkExtProd b a a' pk i u ct) := by
  by_cases hd : d = 0
  · subst hd
    refine MKCtResidues.ext (List.ext_getElem (by simp [mkExtProdResidues, mkCtResidues,
      polyVecResidues]) fun _ _ _ => by
      simp only [mkExtProdResidues, mkCtResidues, polyVecResidues, List.getElem_map,
        List.getElem_zip, List.getElem_range, List.getElem_ofFn, negacyclicInnerResidues,
        addResidues, polyResidues]
      split_ifs <;> rfl)
      (by simp [mkExtProdResidues, mkCtResidues, polyResidues, negacyclicInnerResidues,
        addResidues])
  by_cases h0 : ℓ = 0 ∨ b = 0
  · have hz (l : ℕ) (p : List ℕ) (r : List (List ℕ)) :
        negacyclicInnerResidues d q (polyDecompResidues d q b (min l ℓ) p) r =
          List.replicate d 0 :=
      negacyclicInnerResidues_zero_left d q _ r fun _ hp _ hx => by
        rw [polyDecompResidues_eq_replicate_zero d q b (min l ℓ) p
          (h0.elim (fun h => Or.inr (Or.inl (by omega))) Or.inl)] at hp
        exact List.eq_of_mem_replicate (List.eq_of_mem_replicate hp ▸ hx)
    have hzero (p : Negacyclic (ZMod q) d) (g : Fin ℓ → Negacyclic (ZMod q) d) :
        ∑ t : Fin ℓ, castPoly (q := q) (polyDecomp b ℓ p t) * g t = 0 :=
      Finset.sum_eq_zero fun t _ => by
        rcases h0 with rfl | rfl
        · exact Fin.elim0 t
        · simp only [show polyDecomp 0 ℓ p t = 0 from
            Negacyclic.ext (funext fun _ => by simp [coeffs_polyDecomp]), map_zero, zero_mul]
    refine MKCtResidues.ext ?_ (by simp [mkExtProdResidues, mkCtResidues, mkExtProd, hzero, hz,
      addResidues_replicate_zero, polyResidues_zero])
    simp only [mkExtProdResidues, mkCtResidues, mkExtProd, polyVecResidues, hzero, add_zero,
      zero_add]
    exact List.ext_getElem (by simp) fun _ _ _ => by
      simp only [List.getElem_map, List.getElem_zip, List.getElem_range, List.getElem_ofFn, hz,
        addResidues_replicate_zero, ite_self]
      exact polyResidues_zero.symm
  · push Not at h0
    let : NeZero q := ⟨(hq hd h0.1 h0.2).ne'⟩
    exact mkExtProdResidues_eq_pos b a a' pk i u ct

private theorem mkCMuxResidues_eq_zero_param {k d q ℓ : ℕ} (b : ℕ) (h0 : ℓ = 0 ∨ b = 0)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (i : Fin k) (u : MKUniEnc d q ℓ) (ct₀ ct₁ : MKCiphertext k d q) :
    mkCMuxResidues d q b ℓ i.val (polyVecResidues fun t => (a t).coeffs)
        (polyVecResidues fun t => (a' t).coeffs)
        (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs)
        (mkUniEncResidues u) (mkCtResidues ct₀) (mkCtResidues ct₁) =
      mkCtResidues (mkCMux b a a' pk i u ct₀ ct₁) := by
  have hpd0 (p : Negacyclic (ZMod q) d) : polyDecomp b ℓ p = 0 := by
    rcases h0 with rfl | rfl
    · exact funext fun j => j.elim0
    · exact funext fun _ => Negacyclic.ext (funext fun _ => by simp [coeffs_polyDecomp])
  have hext0 : mkExtProd b a a' pk i u
      { masks := fun j => ct₁.masks j - ct₀.masks j, body := ct₁.body - ct₀.body } = ⟨0, 0⟩ :=
    MKCiphertext.ext (funext fun _ => by simp [mkExtProd, hpd0]) (by simp [mkExtProd, hpd0])
  have hinner0 (m : ℕ) (p : List ℕ) (r : List (List ℕ)) :
      negacyclicInnerResidues d q (polyDecompResidues d q b (min m ℓ) p) r =
        List.replicate d 0 :=
    negacyclicInnerResidues_zero_left d q _ r fun _ hp _ hx => by
      rw [polyDecompResidues_eq_replicate_zero d q b (min m ℓ) p
        (h0.elim (fun h => Or.inr (Or.inl (by omega))) Or.inl)] at hp
      exact List.eq_of_mem_replicate (List.eq_of_mem_replicate hp ▸ hx)
  have hinnerL (p : List ℕ) (r : List (List ℕ)) :
      negacyclicInnerResidues d q (polyDecompResidues d q b ℓ p) r = List.replicate d 0 :=
    negacyclicInnerResidues_zero_left d q _ r fun _ hp _ hx => by
      rw [polyDecompResidues_eq_replicate_zero d q b ℓ p
        (h0.elim (fun h => Or.inr (Or.inl h)) Or.inl)] at hp
      exact List.eq_of_mem_replicate (List.eq_of_mem_replicate hp ▸ hx)
  have haddZ (p : Fin d → ZMod q) :
      addResidues q (polyResidues p) (List.replicate d 0) = polyResidues p :=
    List.ext_getElem (by simp [addResidues, polyResidues]) fun _ _ _ => by
      simp only [addResidues, polyResidues, List.getElem_map, List.getElem_zip,
        List.getElem_ofFn, List.getElem_replicate, Nat.add_zero]
      cases q with | zero => exact Nat.mod_zero _ | succ _ => exact Nat.mod_eq_of_lt (ZMod.val_lt _)
  refine MKCtResidues.ext ?_ (by simp [mkCMuxResidues, mkAddResidues, mkExtProdResidues,
    mkCtResidues, mkCMux, hext0, MKCiphertext.add, hinner0, addResidues_replicate_zero, haddZ])
  simp only [mkCMuxResidues, mkAddResidues, mkExtProdResidues, mkCtResidues, mkCMux, hext0,
    MKCiphertext.add, polyVecResidues, Pi.zero_apply, add_zero]
  exact List.ext_getElem (by simp) fun _ _ _ => by simp [hinnerL, addResidues_replicate_zero, haddZ]

/-- `mkCMuxResidues` agrees with `mkCMux` whenever `d ≠ 0 → ℓ ≠ 0 → b ≠ 0 → 0 < q`. -/
theorem mkCMuxResidues_eq {k d q ℓ : ℕ} (b : ℕ) (hq : d ≠ 0 → ℓ ≠ 0 → b ≠ 0 → 0 < q)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (i : Fin k) (u : MKUniEnc d q ℓ) (ct₀ ct₁ : MKCiphertext k d q) :
    mkCMuxResidues d q b ℓ i.val (polyVecResidues fun t => (a t).coeffs)
        (polyVecResidues fun t => (a' t).coeffs)
        (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs)
        (mkUniEncResidues u) (mkCtResidues ct₀) (mkCtResidues ct₁) =
      mkCtResidues (mkCMux b a a' pk i u ct₀ ct₁) := by
  by_cases hd : d = 0
  · subst hd
    refine MKCtResidues.ext ?_ (by simp [mkCMuxResidues, mkAddResidues, mkExtProdResidues,
      mkCtResidues, polyResidues, negacyclicInnerResidues, addResidues])
    exact List.ext_getElem (by simp [mkCMuxResidues, mkAddResidues, mkExtProdResidues,
      mkCtResidues, polyVecResidues]) fun _ _ _ => by
      simp [mkCMuxResidues, mkAddResidues, mkExtProdResidues, mkCtResidues, polyVecResidues,
        polyResidues, negacyclicInnerResidues, addResidues]
  by_cases h0 : ℓ = 0 ∨ b = 0
  · exact mkCMuxResidues_eq_zero_param b h0 a a' pk i u ct₀ ct₁
  · push Not at h0
    let : NeZero q := ⟨(hq hd h0.1 h0.2).ne'⟩
    have hdiff : (⟨((mkCtResidues ct₁).masks.zip (mkCtResidues ct₀).masks).map
          fun p => subResidues q p.1 p.2,
          subResidues q (mkCtResidues ct₁).body (mkCtResidues ct₀).body⟩ : MKCtResidues) =
        mkCtResidues { masks := fun j => ct₁.masks j - ct₀.masks j, body := ct₁.body - ct₀.body } :=
      MKCtResidues.ext (List.ext_getElem (by simp [mkCtResidues, polyVecResidues]) fun _ _ _ => by
        simp only [mkCtResidues, polyVecResidues, List.getElem_map, List.getElem_zip,
          List.getElem_ofFn, subResidues_polyResidues, Negacyclic.coeffs_sub])
        (by simp [mkCtResidues, subResidues_polyResidues, Negacyclic.coeffs_sub])
    rw [mkCMuxResidues]
    dsimp only
    rw [hdiff, mkExtProdResidues_eq b hq,
      mkAddResidues_eq (fun _ => hq hd h0.1 h0.2), mkCMux]

private theorem mkBlindRotate_step_fold_eq {k d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (m : ℕ) (bki : Fin m → MKUniEnc d q ℓ) (ai : Fin m → ZMod (2 * d))
    (i : Fin k) (acc : MKCiphertext k d q) :
    ((List.ofFn fun j => mkUniEncResidues (bki j)).zip (List.ofFn fun j => (ai j).val)).foldl
      (fun acc' (u, aj) => mkCMuxResidues d q b ℓ i.val
        (polyVecResidues fun t => (a t).coeffs) (polyVecResidues fun t => (a' t).coeffs)
        (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs) u acc'
        ⟨acc'.masks.map (monomialMulResidues d q aj),
         monomialMulResidues d q aj acc'.body⟩) (mkCtResidues acc) =
    mkCtResidues (Fin.foldl m (fun acc' j =>
      mkCMux b a a' pk i (bki j) acc' (acc'.mulConst (negacyclicMonomial (ai j).val))) acc) := by
  have hrot (e : ℕ) (c : MKCiphertext k d q) :
      (⟨(mkCtResidues c).masks.map (monomialMulResidues d q e),
        monomialMulResidues d q e (mkCtResidues c).body⟩ : MKCtResidues) =
      mkCtResidues (c.mulConst (negacyclicMonomial e)) :=
    MKCtResidues.ext (by
      simp only [mkCtResidues, polyVecResidues, List.map_ofFn, Function.comp_def,
        monomialMulResidues_eq, MKCiphertext.mulConst, mul_comm])
      (by simp [mkCtResidues, monomialMulResidues_eq, MKCiphertext.mulConst, mul_comm])
  induction m generalizing acc with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons, List.foldl_cons]
    dsimp only
    rw [hrot, mkCMuxResidues_eq b (fun _ _ _ => NeZero.pos q), Fin.foldl_succ]
    exact ih (fun j => bki j.succ) (fun j => ai j.succ) _

/-- `mkBlindRotateResidues` agrees with `mkBlindRotate` whenever `d ≠ 0 → 0 < q`. -/
theorem mkBlindRotateResidues_eq {k d q ℓ n : ℕ} (hq : d ≠ 0 → 0 < q) (b : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ) (a_lwe : Fin k → Fin n → ZMod (2 * d))
    (b_lwe : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    mkBlindRotateResidues d q b ℓ (polyVecResidues fun t => (a t).coeffs)
        (polyVecResidues fun t => (a' t).coeffs)
        (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs)
        (List.ofFn fun i => List.ofFn fun j => mkUniEncResidues (bk i j))
        (List.ofFn fun i => List.ofFn fun j => (a_lwe i j).val)
        b_lwe.val (polyResidues tv.coeffs) =
      mkCtResidues (mkBlindRotate b a a' pk bk a_lwe b_lwe tv) := by
  by_cases hd : d = 0
  · subst hd
    exact MKCtResidues.ext (by simp [mkBlindRotateResidues, mkCtResidues, polyVecResidues,
      polyResidues, List.ofFn_const])
      (by simp [mkBlindRotateResidues, mkCtResidues, polyResidues])
  let : NeZero q := ⟨(hq hd).ne'⟩
  have houter : ∀ (m : ℕ) (iOf : Fin m → Fin k) (bk' : Fin m → Fin n → MKUniEnc d q ℓ)
      (a'l : Fin m → Fin n → ZMod (2 * d)) (acc : MKCiphertext k d q),
      (List.ofFn fun i : Fin m =>
        ((iOf i).val, List.ofFn fun j => mkUniEncResidues (bk' i j),
         List.ofFn fun j => (a'l i j).val)).foldl
        (fun acc (idx, bki, ai) => (bki.zip ai).foldl
          (fun acc' (u, aj) => mkCMuxResidues d q b ℓ idx
            (polyVecResidues fun t => (a t).coeffs) (polyVecResidues fun t => (a' t).coeffs)
            (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs) u acc'
            ⟨acc'.masks.map (monomialMulResidues d q aj),
             monomialMulResidues d q aj acc'.body⟩) acc) (mkCtResidues acc) =
      mkCtResidues (Fin.foldl m (fun acc i =>
        Fin.foldl n (fun acc' j =>
          mkCMux b a a' pk (iOf i) (bk' i j) acc'
            (acc'.mulConst (negacyclicMonomial (a'l i j).val))) acc) acc) := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _
      simp
    | succ m ih =>
      intro iOf bk' a'l acc
      rw [List.ofFn_succ, List.foldl_cons]
      dsimp only
      rw [mkBlindRotate_step_fold_eq, Fin.foldl_succ]
      exact ih (fun i => iOf i.succ) (fun i => bk' i.succ) (fun i => a'l i.succ) _
  have hb0 : (d = 0 || q = 0) = false := by simp [hd, (hq hd).ne']
  rw [mkBlindRotateResidues, ite_eq_right (by simp [hb0]), mkBlindRotate]
  have hinit : (⟨List.replicate k (List.replicate d 0),
      monomialMulResidues d q (2 * d - b_lwe.val % (2 * d)) (polyResidues tv.coeffs)⟩ :
      MKCtResidues) =
      mkCtResidues (⟨0, negacyclicMonomial (2 * d - b_lwe.val) * tv⟩ : MKCiphertext k d q) := by
    have : NeZero (2 * d) := ⟨by omega⟩
    rw [Nat.mod_eq_of_lt (ZMod.val_lt b_lwe), monomialMulResidues_eq]
    exact MKCtResidues.ext (by simp [mkCtResidues, polyVecResidues, polyResidues_zero,
      List.ofFn_const]) rfl
  have hr : List.range k = List.ofFn fun i : Fin k => i.val :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  simp only [List.length_ofFn, Cslib.ForMathlib.List.zip_ofFn, hr, hinit]
  exact houter k id bk a_lwe
    (⟨0, negacyclicMonomial (2 * d - b_lwe.val) * tv⟩ : MKCiphertext k d q)

/-- `mkPBSResidues` agrees with `mkPBS` whenever `d ≠ 0 → 0 < q`. -/
theorem mkPBSResidues_eq {k d q ℓ n : ℕ} (hq : d ≠ 0 → 0 < q) (b : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ) (f : ZMod (2 * d) → ZMod q)
    (ct : MKLWECiphertext k n q) :
    mkPBSResidues d q b ℓ (polyVecResidues fun t => (a t).coeffs)
        (polyVecResidues fun t => (a' t).coeffs)
        (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs)
        (List.ofFn fun i => List.ofFn fun j => mkUniEncResidues (bk i j))
        (polyResidues (testPoly f).coeffs) (mkLWECtResidues ct) =
      mkCtResidues (mkPBS b a a' pk bk f ct.masks ct.body) := by
  have ha : (mkLWECtResidues ct).masks.map
        (fun row => (lweModSwitchResidues q (2 * d) (row, 0)).1) =
      List.ofFn fun i => List.ofFn fun j => (ZMod.modulusSwitch (2 * d) (ct.masks i j)).val := by
    simp only [mkLWECtResidues, polyVecResidues, List.map_ofFn, Function.comp_def,
      lweModSwitchResidues, polyResidues, ZMod.modulusSwitch,
      Cslib.ForMathlib.ZMod.modulusSwitchResidue_val_eq]
  have hb : (lweModSwitchResidues q (2 * d) ([], (mkLWECtResidues ct).body)).2 =
      (ZMod.modulusSwitch (2 * d) ct.body).val :=
    Cslib.ForMathlib.ZMod.modulusSwitchResidue_val_eq q (2 * d) ct.body
  rw [mkPBSResidues, ha, hb, mkPBS]
  exact mkBlindRotateResidues_eq hq b a a' pk bk _ _ _

/-- `mkSampleExtractResidues` agrees with `mkSampleExtract` whenever `[NeZero d]` and
`1 < d → k ≠ 0 → 0 < q` (including `d = 1` or `k = 0` at `q = 0`). -/
theorem mkSampleExtractResidues_eq {k d q : ℕ} [NeZero d] (hq : 1 < d → k ≠ 0 → 0 < q)
    (ct : MKCiphertext k d q) :
    mkSampleExtractResidues d q (mkCtResidues ct) = mkLWECtResidues (mkSampleExtract ct) := by
  apply MKLWECtResidues.ext
  · simp only [mkSampleExtractResidues, mkCtResidues, mkLWECtResidues, polyVecResidues,
      List.map_ofFn, Function.comp_def, mkSampleExtract]
    refine congrArg List.ofFn <| funext fun i => ?_
    have hk : k ≠ 0 := Nat.ne_zero_of_lt i.isLt
    by_cases h1 : 1 < d
    · let : NeZero q := ⟨(hq h1 hk).ne'⟩
      have h := congrArg Prod.fst (sampleExtractResidues_eq (⟨ct.masks i, 0⟩ : Ciphertext d q))
      simpa [sampleExtractResidues, sampleExtractAtResidues, ctResidues, lweCtResidues] using h
    · have hd1 : d = 1 := by
        have := NeZero.pos d
        omega
      subst hd1
      simp only [sampleExtractResidues, sampleExtractAtResidues, List.range_one, List.map_singleton,
        le_refl, ↓reduceIte, Nat.sub_self, polyResidues, List.ofFn_succ, List.ofFn_zero,
        List.getD_cons_zero, sampleExtract_mask]
      cases q with
      | zero => simp [Nat.mod_zero]
      | succ _ => simp [Nat.mod_eq_of_lt (ZMod.val_lt _)]
  · simp only [mkSampleExtractResidues, mkCtResidues, mkLWECtResidues, mkSampleExtract,
      polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, NeZero.pos d, ↓reduceDIte,
      Option.getD_some]
    cases q with
    | zero => exact Nat.mod_zero _
    | succ _ => exact Nat.mod_eq_of_lt (ZMod.val_lt _)

/-- `mkLWEKeySwitchResidues` agrees with `mkLWEKeySwitch` whenever
`k ≠ 0 → d ≠ 0 → b_ks ≠ 0 → ℓ_ks ≠ 0 → 0 < q`. -/
theorem mkLWEKeySwitchResidues_eq {k d n q ℓ_ks : ℕ} (b_ks : ℕ)
    (hq : k ≠ 0 → d ≠ 0 → b_ks ≠ 0 → ℓ_ks ≠ 0 → 0 < q)
    (ksk : Fin k → LWEKeySwitchKey d n q ℓ_ks) (ct : MKLWECiphertext k d q) :
    mkLWEKeySwitchResidues d n q b_ks ℓ_ks (List.ofFn fun i => lweKSKResidues (ksk i))
        (mkLWECtResidues ct) =
      mkLWECtResidues (mkLWEKeySwitch b_ks ksk ct) := by
  have hzero (hsw : ∀ i : Fin k, lweKeySwitchResidues d n q b_ks ℓ_ks (lweKSKResidues (ksk i))
        (polyResidues (ct.masks i), 0) = (List.replicate n 0, 0))
      (hspecM : ∀ i : Fin k, (lweKeySwitch b_ks (ksk i) ⟨ct.masks i, 0⟩).mask = 0)
      (hspecB : ∀ i : Fin k, (lweKeySwitch b_ks (ksk i) ⟨ct.masks i, 0⟩).body = 0) :
      mkLWEKeySwitchResidues d n q b_ks ℓ_ks (List.ofFn fun i => lweKSKResidues (ksk i))
          (mkLWECtResidues ct) = mkLWECtResidues (mkLWEKeySwitch b_ks ksk ct) := by
    refine MKLWECtResidues.ext (by simp [mkLWEKeySwitchResidues, mkLWECtResidues,
      mkLWEKeySwitch, polyVecResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn,
      Function.comp_def, hsw, hspecM, polyResidues_zero, List.ofFn_const]) ?_
    simp only [mkLWEKeySwitchResidues, mkLWECtResidues, mkLWEKeySwitch, polyVecResidues,
      Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def, hsw, List.sum_ofFn,
      Vector.getElem_ofFn, hspecB, Finset.sum_const_zero, add_zero]
    cases q with | zero => simp | succ _ => simp [Nat.mod_eq_of_lt (ZMod.val_lt _)]
  by_cases h0 : k = 0 ∨ d = 0 ∨ b_ks = 0 ∨ ℓ_ks = 0
  · rcases h0 with rfl | rfl | rfl | rfl
    · exact hzero (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    · exact hzero (fun _ => by simp [lweKeySwitchResidues])
        (fun _ => by simp [lweKeySwitch_mask]) (fun _ => by simp [lweKeySwitch_body])
    · have hdig (v r : ℕ) : Radix.digit 1 v r = 0 := by
        simp [Radix.digit_eq_div_pow_mod, Nat.mod_one]
      exact hzero (fun _ => lweKeySwitchResidues_bks_zero _ _ _ _ _ _)
        (fun _ => by simp [lweKeySwitch_mask, hdig]) (fun _ => by simp [lweKeySwitch_body, hdig])
    · exact hzero (fun _ => by simp [lweKeySwitchResidues])
        (fun _ => by simp [lweKeySwitch_mask]) (fun _ => by simp [lweKeySwitch_body])
  · push Not at h0
    let : NeZero q := ⟨(hq h0.1 h0.2.1 h0.2.2.1 h0.2.2.2).ne'⟩
    have hsw (i : Fin k) : lweKeySwitchResidues d n q b_ks ℓ_ks (lweKSKResidues (ksk i))
        (polyResidues (ct.masks i), 0) =
        lweCtResidues (lweKeySwitch b_ks (ksk i) ⟨ct.masks i, 0⟩) := by
      simpa only [lweCtResidues, ZMod.val_zero] using
        lweKeySwitchResidues_eq b_ks (ksk i) ⟨ct.masks i, 0⟩
    refine MKLWECtResidues.ext (by simp [mkLWEKeySwitchResidues, mkLWECtResidues,
      mkLWEKeySwitch, polyVecResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn,
      Function.comp_def, hsw, lweCtResidues]) ?_
    simp only [mkLWEKeySwitchResidues, mkLWECtResidues, mkLWEKeySwitch, polyVecResidues,
      Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def, hsw, lweCtResidues,
      List.sum_ofFn, Vector.getElem_ofFn, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    have h := ZMod.val_natCast_of_lt (Nat.mod_lt
      (ct.body.val + ∑ i : Fin k, (lweKeySwitch b_ks (ksk i) ⟨ct.masks i, 0⟩).body.val)
      (NeZero.pos q))
    rw [← h, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sum]
    simp

/-- `mkFullPBSResidues` agrees with `mkFullPBS` whenever `[NeZero d]` and `0 < q`. -/
theorem mkFullPBSResidues_eq {k d q ℓ n ℓ_ks : ℕ} [NeZero d] (hq : 0 < q) (b b_ks : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ) (ksk : Fin k → LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : MKLWECiphertext k n q) :
    mkFullPBSResidues d n q ⟨b, b_ks, ℓ, ℓ_ks⟩ (polyVecResidues fun t => (a t).coeffs)
        (polyVecResidues fun t => (a' t).coeffs)
        (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs)
        (List.ofFn fun i => List.ofFn fun j => mkUniEncResidues (bk i j))
        (List.ofFn fun i => lweKSKResidues (ksk i))
        (polyResidues (testPoly f).coeffs) (mkLWECtResidues ct) =
      mkLWECtResidues (mkFullPBS b b_ks a a' pk bk ksk f ct) := by
  rw [mkFullPBSResidues, mkPBSResidues_eq (fun _ => hq), mkSampleExtractResidues_eq (fun _ _ => hq),
    mkLWEKeySwitchResidues_eq b_ks (fun _ _ _ _ => hq), mkFullPBS, materializeMKLWECt_eq]

/-- `mkBootBinGateAffineResidues` agrees with `mkBootBinGateAffine` whenever `0 < q`. -/
theorem mkBootBinGateAffineResidues_eq {k n q : ℕ} (hq : 0 < q)
    (ct₁ ct₂ : MKLWECiphertext k n q) (op : BootBinGate) :
    mkBootBinGateAffineResidues q (mkLWECtResidues ct₁) (mkLWECtResidues ct₂) op =
      mkLWECtResidues (mkBootBinGateAffine ct₁ ct₂ op) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hneg : (-((q / 8 : ℕ) : ZMod q)).val = (q - (q / 8) % q) % q := by
    rw [ZMod.neg_val', ZMod.val_natCast]
  cases op <;> apply MKLWECtResidues.ext
  · simp [mkBootBinGateAffineResidues, mkBootBinGateAffine, mkLWECtResidues, polyVecResidues,
      Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def, addResidues_polyResidues]
  · simp only [mkBootBinGateAffineResidues, mkBootBinGateAffine, mkLWECtResidues, sub_eq_add_neg,
      ZMod.val_add, hneg]
    simp only [Nat.add_mod, Nat.mod_mod]
  · simp [mkBootBinGateAffineResidues, mkBootBinGateAffine, mkLWECtResidues, polyVecResidues,
      Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def, addResidues_polyResidues]
  · simp only [mkBootBinGateAffineResidues, mkBootBinGateAffine, mkLWECtResidues, ZMod.val_add,
      ZMod.val_natCast]
    simp only [Nat.add_mod, Nat.mod_mod]
  · simp only [mkBootBinGateAffineResidues, mkBootBinGateAffine, mkLWECtResidues, polyVecResidues,
      Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def, addResidues_polyResidues]
    refine congrArg List.ofFn <| funext fun i => List.ext_getElem (by simp [polyResidues])
      fun j _ _ => by
        simp only [polyResidues, List.getElem_map, List.getElem_ofFn, two_mul, two_nsmul,
          Pi.add_apply, ZMod.val_add, Nat.add_mod, Nat.mod_mod]
  · simp only [mkBootBinGateAffineResidues, mkBootBinGateAffine, mkLWECtResidues, two_nsmul,
      two_mul, ZMod.val_add, ZMod.val_natCast]
    simp only [Nat.add_mod, Nat.mod_mod]

private theorem mkBlindRotate_zero {k d q ℓ n : ℕ} (b : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ) (al : Fin k → Fin n → ZMod (2 * d))
    (bl : ZMod (2 * d)) : mkBlindRotate b a a' pk bk al bl 0 = ⟨0, 0⟩ := by
  have hfold (i : Fin k) (m : ℕ) (bki : Fin m → MKUniEnc d q ℓ) (ai : Fin m → ZMod (2 * d)) :
      Fin.foldl m (fun acc j => mkCMux b a a' pk i (bki j) acc
        (acc.mulConst (negacyclicMonomial (ai j).val))) ⟨0, 0⟩ = ⟨0, 0⟩ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.foldl_succ, show mkCMux b a a' pk i (bki 0) ⟨0, 0⟩
          ((⟨0, 0⟩ : MKCiphertext k d q).mulConst (negacyclicMonomial (ai 0).val)) = ⟨0, 0⟩ from
        MKCiphertext.ext (funext fun _ => by simp [mkCMux, mkExtProd, MKCiphertext.add,
          MKCiphertext.mulConst]) (by simp [mkCMux, mkExtProd, MKCiphertext.add,
          MKCiphertext.mulConst])]
      exact ih _ _
  have houter (m : ℕ) (iOf : Fin m → Fin k) (bk' : Fin m → Fin n → MKUniEnc d q ℓ)
      (al' : Fin m → Fin n → ZMod (2 * d)) :
      Fin.foldl m (fun acc i => Fin.foldl n (fun acc' j => mkCMux b a a' pk (iOf i) (bk' i j) acc'
        (acc'.mulConst (negacyclicMonomial (al' i j).val))) acc) ⟨0, 0⟩ = ⟨0, 0⟩ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.foldl_succ, hfold]
      exact ih _ _ _
  rw [mkBlindRotate, mul_zero]
  exact houter k id bk al

/-- `mkBootBinGateResidues` agrees unconditionally with `mkBootBinGate` for `[NeZero d]`
(including `q = 0`, where both sides collapse to `(List.replicate k (List.replicate n 0), 0)`). -/
theorem mkBootBinGateResidues_eq {k d q ℓ n ℓ_ks : ℕ} [NeZero d] (b b_ks : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ) (ksk : Fin k → LWEKeySwitchKey d n q ℓ_ks)
    (op : BootBinGate) (ct₁ ct₂ : MKLWECiphertext k n q) :
    mkBootBinGateResidues d n q ⟨b, b_ks, ℓ, ℓ_ks⟩ (polyVecResidues fun t => (a t).coeffs)
        (polyVecResidues fun t => (a' t).coeffs)
        (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs)
        (List.ofFn fun i => List.ofFn fun j => mkUniEncResidues (bk i j))
        (List.ofFn fun i => lweKSKResidues (ksk i)) op
        (mkLWECtResidues ct₁) (mkLWECtResidues ct₂) =
      mkLWECtResidues (mkBootBinGate b b_ks a a' pk bk ksk op ct₁ ct₂) := by
  by_cases hq : q = 0
  · subst hq
    have hsign : signLUT d 0 = fun _ => 0 := funext fun _ => by simp [signLUT]
    have htp0 : testPoly (fun _ : ZMod (2 * d) => (0 : ZMod 0)) = 0 :=
      Negacyclic.ext (funext fun _ => rfl)
    have hdz (r : ℕ) : Radix.digit (2 ^ b_ks) 0 r = 0 := by simp [Radix.digit_eq_div_pow_mod]
    have hspec : mkBootBinGate b b_ks a a' pk bk ksk op ct₁ ct₂ = ⟨0, 0⟩ := by
      simp only [mkBootBinGate, mkFullPBS, mkPBS, hsign, htp0, mkBlindRotate_zero,
        materializeMKLWECt_eq]
      exact MKLWECiphertext.ext (funext fun _ => by
        simp only [mkLWEKeySwitch, mkSampleExtract, Vector.getElem_ofFn, lweKeySwitch_mask,
          sampleExtract_mask, Pi.zero_apply, show (0 : Negacyclic (ZMod 0) d).coeffs = 0 from rfl,
          neg_zero, dite_eq_ite, ite_self, ZMod.val_zero, hdz, Nat.cast_zero, zero_smul,
          Finset.sum_const_zero])
        (by simp [mkLWEKeySwitch, mkSampleExtract, lweKeySwitch_body, sampleExtract_mask, hdz])
    have hsw : ((List.ofFn fun i => lweKSKResidues (ksk i)).zip
          (List.replicate k (List.replicate d 0))).map
          (fun p => lweKeySwitchResidues d n 0 b_ks ℓ_ks p.1 (p.2, 0)) =
        List.replicate k (List.replicate n 0, 0) := by
      rw [← List.ofFn_const (n := k) (List.replicate d 0), Cslib.ForMathlib.List.zip_ofFn,
        List.map_ofFn]
      simp only [Function.comp_def, lweKeySwitchResidues_zero_ct, List.ofFn_const]
    have hse0 : (sampleExtractResidues d 0 ([], [])).1 = List.replicate d 0 :=
      List.ext_getElem (by simp [sampleExtractResidues, sampleExtractAtResidues]) fun _ _ _ => by
        simp [sampleExtractResidues, sampleExtractAtResidues]
    have hnat : mkBootBinGateResidues d n 0 ⟨b, b_ks, ℓ, ℓ_ks⟩
        (polyVecResidues fun t => (a t).coeffs) (polyVecResidues fun t => (a' t).coeffs)
        (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs)
        (List.ofFn fun i => List.ofFn fun j => mkUniEncResidues (bk i j))
        (List.ofFn fun i => lweKSKResidues (ksk i)) op
        (mkLWECtResidues ct₁) (mkLWECtResidues ct₂) =
        ⟨List.replicate k (List.replicate n 0), 0⟩ := by
      simp only [mkBootBinGateResidues, mkFullPBSResidues, mkPBSResidues, mkBlindRotateResidues,
        List.length_ofFn, decide_true, Bool.or_true, ↓reduceIte, mkSampleExtractResidues,
        List.map_replicate, hse0, List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none,
        Nat.mod_zero, mkLWEKeySwitchResidues, hsw, List.sum_replicate, smul_zero, Nat.zero_add]
    rw [hspec, hnat]
    exact MKLWECtResidues.ext (by simp [mkLWECtResidues, polyVecResidues,
      polyResidues_zero, List.ofFn_const]) rfl
  · rw [mkBootBinGateResidues, signLUTResidues_eq,
      mkBootBinGateAffineResidues_eq (Nat.pos_of_ne_zero hq),
      mkFullPBSResidues_eq (Nat.pos_of_ne_zero hq), mkBootBinGate]

/-- `mkLWEPartialResidues` agrees with `mkLWEPartial` whenever `0 < q`. -/
theorem mkLWEPartialResidues_eq {k n q : ℕ} (hq : 0 < q) (i : Fin k)
    (ct : MKLWECiphertext k n q) (s_i : Fin n → ZMod q) (e_sm : ℤ) :
    mkLWEPartialResidues q (polyResidues (ct.masks i)) (polyResidues s_i) e_sm =
      (mkLWEPartial i ct s_i e_sm).val := by
  let : NeZero q := ⟨hq.ne'⟩
  have hdot : (((polyResidues (ct.masks i)).zip (polyResidues s_i)).map
        fun x => x.1 * x.2 % q).sum % q = (ct.masks i ⬝ᵥ s_i).val := by
    have hmap : ((polyResidues (ct.masks i)).zip (polyResidues s_i)).map
        (fun x => x.1 * x.2 % q) = List.ofFn fun j => (ct.masks i j * s_i j).val :=
      List.ext_getElem (by simp [polyResidues]) fun j _ _ => by simp [polyResidues, ZMod.val_mul]
    rw [hmap, List.sum_ofFn, ← ZMod.val_natCast_of_lt (Nat.mod_lt _ hq), ZMod.natCast_mod,
      Nat.cast_sum]
    congr 1
    simp [dotProduct]
  rw [mkLWEPartialResidues]
  dsimp only
  rw [hdot, mkLWEPartial, ← ZMod.val_intCast, Int.toNat_natCast]
  congr 1
  push_cast
  simp

/-- `mkLWECombineResidues` agrees with `mkLWECombine` whenever `k ≠ 0 → 0 < q` (including
`k = 0` at `q = 0`). -/
theorem mkLWECombineResidues_eq {k n q : ℕ} (hq : k ≠ 0 → 0 < q)
    (ct : MKLWECiphertext k n q) (partials : Fin k → ZMod q) :
    mkLWECombineResidues q ct.body.val (List.ofFn fun i => (partials i).val) =
      (mkLWECombine ct partials).val := by
  cases k with
  | zero =>
    simp only [mkLWECombineResidues, mkLWECombine, List.ofFn_zero, List.sum_nil, Nat.zero_mod,
      Int.natCast_zero, sub_zero, Finset.univ_eq_empty, Finset.sum_empty]
    cases q with
    | zero => simp
    | succ q' =>
      let : NeZero (q' + 1) := ⟨Nat.succ_ne_zero q'⟩
      rw [Nat.mod_eq_of_lt (ZMod.val_lt _), ← Int.natCast_emod,
        Nat.mod_eq_of_lt (ZMod.val_lt _), Int.toNat_natCast]
  | succ k' =>
    let : NeZero q := ⟨(hq (Nat.succ_ne_zero k')).ne'⟩
    rw [mkLWECombineResidues, List.sum_ofFn, Nat.mod_eq_of_lt (ZMod.val_lt _),
      mkLWECombine, ← ZMod.val_intCast, Int.toNat_natCast]
    congr 1
    push_cast
    simp

/-- `mkLWEDecodeBoolResidues` agrees unconditionally with `mkLWEDecodeBool` (including `q = 0` and
`q = 1`). -/
theorem mkLWEDecodeBoolResidues_eq {k n q : ℕ} (ct : MKLWECiphertext k n q)
    (partials : Fin k → ZMod q) :
    mkLWEDecodeBoolResidues q ct.body.val (List.ofFn fun i => (partials i).val) =
      mkLWEDecodeBool q ct partials := by
  by_cases hq : q = 0
  · subst hq
    simp [mkLWEDecodeBoolResidues, mkLWEDecodeBool]
  · by_cases hk : k = 0
    · subst hk
      rw [mkLWEDecodeBoolResidues, mkLWEDecodeBool,
        mkLWECombineResidues_eq (fun h => absurd rfl h)]
    · rw [mkLWEDecodeBoolResidues, mkLWEDecodeBool,
        mkLWECombineResidues_eq (fun _ => Nat.pos_of_ne_zero hq)]

/-- `mkTFHEGateEvalDecodePipelineResidues` agrees unconditionally with multi-key gate evaluation,
smudged partial decryption, and Boolean decoding for `[NeZero d]` (including `q = 0` and `q = 1`).
-/
theorem mkTFHEGateEvalDecodePipelineResidues_eq {k d q ℓ n ℓ_ks : ℕ} [NeZero d] (b b_ks : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ) (ksk : Fin k → LWEKeySwitchKey d n q ℓ_ks)
    (op : BootBinGate) (ct₁ ct₂ : MKLWECiphertext k n q)
    (s : Fin k → Fin n → ZMod q) (e_sm : Fin k → ℤ) :
    mkTFHEGateEvalDecodePipelineResidues d n q ⟨b, b_ks, ℓ, ℓ_ks⟩
        (mkTFHEEvalKeysResidues a a' pk bk ksk) op
        (mkLWECtResidues ct₁) (mkLWECtResidues ct₂)
        (polyVecResidues s) (List.ofFn e_sm) =
      let ctOut := mkBootBinGate b b_ks a a' pk bk ksk op ct₁ ct₂
      mkLWEDecodeBool q ctOut (fun i => mkLWEPartial i ctOut (s i) (e_sm i)) := by
  by_cases hq : q = 0
  · subst hq
    simp [mkTFHEGateEvalDecodePipelineResidues, mkLWEDecodeBoolResidues, mkLWEDecodeBool]
  · rw [mkTFHEGateEvalDecodePipelineResidues, mkTFHEEvalKeysResidues,
      mkBootBinGateResidues_eq]
    have hparts : ((mkLWECtResidues (mkBootBinGate b b_ks a a' pk bk ksk op ct₁ ct₂)).masks.zip
          ((polyVecResidues s).zip (List.ofFn e_sm))).map
          (fun (m, si, ei) => mkLWEPartialResidues q m si ei) =
        List.ofFn fun i : Fin k =>
          (mkLWEPartial i (mkBootBinGate b b_ks a a' pk bk ksk op ct₁ ct₂) (s i) (e_sm i)).val := by
      simp only [mkLWECtResidues, polyVecResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn,
        Function.comp_def, mkLWEPartialResidues_eq (Nat.pos_of_ne_zero hq)]
    dsimp only
    rw [hparts]
    exact mkLWEDecodeBoolResidues_eq _ _

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Turing Machine Witnesses -/

private theorem computableInPolyTime_mkExtProdMasks {α : Type} {enc : α ↪ List Bool}
    {d q i : α → ℕ} {u : α → MKUniEncResidues}
    {vtPk : α → List (List (List ℕ) × List (List ℕ))} {wA' : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hi : ComputableInPolyTime i enc encNat) (hu : ComputableInPolyTime u enc encMKUniEncResidues)
    (hvtPk : ComputableInPolyTime vtPk enc
      (encList (encProd encPolyVecResidues encPolyVecResidues)))
    (hwA' : ComputableInPolyTime wA' enc (encList encNat)) :
    ComputableInPolyTime (fun x =>
      ((List.range (vtPk x).length).zip (vtPk x)).map fun (j, vj, _) =>
        let t := negacyclicInnerResidues (d x) (q x) vj (u x).dVec
        if decide (j = i x) then addResidues (q x) t (wA' x) else t)
      enc encPolyVecResidues := by
  let encPair := encProd encPolyVecResidues encPolyVecResidues
  let encCtx := encProd enc (encProd (encList encPair) (encList encNat))
  let encEntry := encProd encUnary encPair
  have heqNat : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (encProd encNat encNat) encBool := by realize_ppt
  have hj := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.fst encUnary encPair).comp (ComputableInPolyTime.snd encCtx encEntry))
  have hi' := hi.comp
    ((ComputableInPolyTime.fst enc (encProd (encList encPair) (encList encNat))).comp
      (ComputableInPolyTime.fst encCtx encEntry))
  have hmCell : ComputableInPolyTime
      (fun x : (α × (List (List (List ℕ) × List (List ℕ)) × List ℕ)) ×
          (ℕ × (List (List ℕ) × List (List ℕ))) =>
        let t := negacyclicInnerResidues (d x.1.1) (q x.1.1) x.2.2.1 (u x.1.1).dVec
        if decide (x.2.1 = i x.1.1) then addResidues (q x.1.1) t x.1.2.2 else t)
      (encProd encCtx encEntry) (encList encNat) :=
    ComputableInPolyTime.ite (heqNat.comp (hj.prod hi')) (by realize_ppt) (by realize_ppt)
  exact (ComputableInPolyTime.mapWith hmCell ComputableInPolyTime.id'
    (by realize_ppt : ComputableInPolyTime
      (fun p : α × (List (List (List ℕ) × List (List ℕ)) × List ℕ) =>
        (List.range p.2.1.length).zip p.2.1) encCtx (encList encEntry))).comp
    (ComputableInPolyTime.id'.prod (hvtPk.prod hwA'))

/-- `mkExtProdResidues` is computable in uniform polynomial time with unary `d` and all other
inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_mkExtProdResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ i : α → ℕ} {a a' : α → List (List ℕ)} {pk : α → List (List (List ℕ))}
    {u : α → MKUniEncResidues} {ct : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hi : ComputableInPolyTime i enc encNat) (ha : ComputableInPolyTime a enc encPolyVecResidues)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hpk : ComputableInPolyTime pk enc (encList encPolyVecResidues))
    (hu : ComputableInPolyTime u enc encMKUniEncResidues)
    (hct : ComputableInPolyTime ct enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkExtProdResidues (d x) (q x) (b x) (ℓ x) (i x) (a x) (a' x) (pk x) (u x) (ct x))
      enc encMKCtResidues := by
  let encPair := encProd encPolyVecResidues encPolyVecResidues
  have _ := ComputableInPolyTime.binary_min_unary'
    (by realize_ppt : ComputableInPolyTime (fun x => max (a x).length (u x).dVec.length) enc
      encUnary) hℓ
  have _ := ComputableInPolyTime.binary_min_unary'
    (by realize_ppt : ComputableInPolyTime (fun x => max (a' x).length (u x).fVec.length) enc
      encUnary) hℓ
  let vtPk (x : α) := ((ct x).masks.zip (pk x)).map fun (mj, pkj) =>
    (polyDecompResidues (d x) (q x) (b x) (min (max pkj.length (u x).dVec.length) (ℓ x)) mj, pkj)
  have hvtPk : ComputableInPolyTime vtPk enc (encList encPair) := by
    have hcell : ComputableInPolyTime
        (fun p : α × (List ℕ × List (List ℕ)) =>
          (polyDecompResidues (d p.1) (q p.1) (b p.1)
            (min (max p.2.2.length (u p.1).dVec.length) (ℓ p.1)) p.2.1, p.2.2))
        (encProd enc (encProd (encList encNat) encPolyVecResidues)) encPair := by
      have _ := ComputableInPolyTime.binary_min_unary'
        (by realize_ppt : ComputableInPolyTime
          (fun p : α × (List ℕ × List (List ℕ)) => max p.2.2.length (u p.1).dVec.length)
          (encProd enc (encProd (encList encNat) encPolyVecResidues)) encUnary)
        (hℓ.comp (ComputableInPolyTime.fst enc _))
      realize_ppt
    exact ComputableInPolyTime.mapWith hcell ComputableInPolyTime.id' (by realize_ppt)
  let wPos (x : α) := ((vtPk x).map fun vp => negacyclicInnerResidues (d x) (q x) vp.1 vp.2).foldl
    (addResidues (q x)) (List.replicate (d x) 0)
  have hwPos : ComputableInPolyTime wPos enc (encList encNat) :=
    computableInPolyTime_foldl_addResidues hd hq
      (ComputableInPolyTime.mapWith (by realize_ppt : ComputableInPolyTime
        (fun p : α × (List (List ℕ) × List (List ℕ)) =>
          negacyclicInnerResidues (d p.1) (q p.1) p.2.1 p.2.2)
        (encProd enc encPair) (encList encNat)) ComputableInPolyTime.id' hvtPk)
  let vb (x : α) := polyDecompResidues (d x) (q x) (b x)
    (min (max (a x).length (u x).dVec.length) (ℓ x)) (ct x).body
  let w (x : α) := subResidues (q x) (wPos x) (negacyclicInnerResidues (d x) (q x) (vb x) (a x))
  let vw (x : α) := polyDecompResidues (d x) (q x) (b x)
    (min (max (a' x).length (u x).fVec.length) (ℓ x)) (w x)
  let wA' (x : α) := negacyclicInnerResidues (d x) (q x) (vw x) (a' x)
  have hvb : ComputableInPolyTime vb enc encPolyVecResidues := by realize_ppt [vb]
  have hw : ComputableInPolyTime w enc (encList encNat) := by realize_ppt [w]
  have hvw : ComputableInPolyTime vw enc encPolyVecResidues := by realize_ppt [vw]
  have hwA' : ComputableInPolyTime wA' enc (encList encNat) := by realize_ppt [wA']
  exact (encMKCtResidues_mk_polyTime (computableInPolyTime_mkExtProdMasks hd hq hi hu hvtPk hwA')
    (by realize_ppt : ComputableInPolyTime (fun x => addResidues (q x)
      (negacyclicInnerResidues (d x) (q x) (vb x) (u x).dVec)
      (negacyclicInnerResidues (d x) (q x) (vw x) (u x).fVec)) enc (encList encNat))).of_enc_eq
    fun x => congrArg encMKCtResidues <| MKCtResidues.ext
      (by simp only [mkExtProdResidues, vtPk, wA', vw, w, wPos, vb, List.map_inj_left]
          intro ⟨_, _, _⟩ _
          simp) rfl

/-- `mkCMuxResidues` is computable in uniform polynomial time with unary `d` and all other inputs
binary. -/
@[fun_prop]
theorem computableInPolyTime_mkCMuxResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ i : α → ℕ} {a a' : α → List (List ℕ)} {pk : α → List (List (List ℕ))}
    {u : α → MKUniEncResidues} {ct₀ ct₁ : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hi : ComputableInPolyTime i enc encNat) (ha : ComputableInPolyTime a enc encPolyVecResidues)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hpk : ComputableInPolyTime pk enc (encList encPolyVecResidues))
    (hu : ComputableInPolyTime u enc encMKUniEncResidues)
    (h₀ : ComputableInPolyTime ct₀ enc encMKCtResidues)
    (h₁ : ComputableInPolyTime ct₁ enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkCMuxResidues (d x) (q x) (b x) (ℓ x) (i x) (a x) (a' x) (pk x) (u x)
        (ct₀ x) (ct₁ x))
      enc encMKCtResidues := by
  realize_ppt [mkCMuxResidues]

private theorem mkBlindRotateInit_bounds (d q k b_lwe : ℕ) (tv : List ℕ) :
    let acc : MKCtResidues :=
      if d = 0 || q = 0 then ⟨List.replicate k [], []⟩
      else ⟨List.replicate k (List.replicate d 0),
        monomialMulResidues d q (2 * d - b_lwe % (2 * d)) tv⟩
    acc.masks.length ≤ k ∧ (∀ m ∈ acc.masks, m.length ≤ d ∧ ∀ r ∈ m, r < q) ∧
      acc.body.length ≤ d ∧ ∀ r ∈ acc.body, r < q := by
  by_cases h0 : d = 0 ∨ q = 0
  · simp [h0]
  push Not at h0
  have hm := monomialMulResidues_bounds d q (2 * d - b_lwe % (2 * d)) (fun _ => h0.2) tv
  simp only [show (d = 0 || q = 0) = false by simp [h0.1, h0.2], Bool.false_eq_true, ↓reduceIte,
    List.length_replicate, le_refl, true_and, hm.1]
  refine ⟨fun m hm' => ?_, hm.2⟩
  rw [List.eq_of_mem_replicate hm']
  exact ⟨by simp, fun r hr => by simpa [List.eq_of_mem_replicate hr] using Nat.pos_of_ne_zero h0.2⟩

/-- `mkBlindRotateResidues` is computable in uniform polynomial time with unary `d` and all other
inputs binary (deriving `k := pk.length` and per-party `n` from list lengths). -/
@[fun_prop]
theorem computableInPolyTime_mkBlindRotateResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ b_lwe : α → ℕ} {a a' : α → List (List ℕ)} {pk : α → List (List (List ℕ))}
    {bk : α → List (List MKUniEncResidues)} {a_lwe : α → List (List ℕ)} {tv : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (ha : ComputableInPolyTime a enc encPolyVecResidues)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hpk : ComputableInPolyTime pk enc (encList encPolyVecResidues))
    (hbk : ComputableInPolyTime bk enc encMKTFHEBKResidues)
    (halwe : ComputableInPolyTime a_lwe enc encPolyVecResidues)
    (hblwe : ComputableInPolyTime b_lwe enc encNat)
    (htv : ComputableInPolyTime tv enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => mkBlindRotateResidues (d x) (q x) (b x) (ℓ x) (a x) (a' x) (pk x) (bk x)
        (a_lwe x) (b_lwe x) (tv x))
      enc encMKCtResidues := by
  let inv (x : α) (acc : MKCtResidues) := acc.masks.length ≤ (pk x).length ∧
    (∀ m ∈ acc.masks, m.length ≤ d x ∧ ∀ r ∈ m, r < q x) ∧
    acc.body.length ≤ d x ∧ ∀ r ∈ acc.body, r < q x
  let size (x : α) := 2 * ((pk x).length * (2 * (d x * (2 * (encNat (q x)).length + 1)) + 1)) +
    1 + d x * (2 * (encNat (q x)).length + 1)
  have hdB : PolyBounded (fun x => (enc x).length) d :=
    hd.polyBounded_length.mono fun x => by simp [encUnary_apply]
  have hkB := hpk.polyBounded_length.mono fun x => length_le_length_encList _ (pk x)
  have hqB := hq.polyBounded_length
  let encEntry := encProd encNat (encProd encMKUniEncResidues encNat)
  let entries (x : α) := ((List.range (pk x).length).zip ((bk x).zip (a_lwe x))).flatMap
    fun (i, bki, ai) => (bki.zip ai).map fun (u, aj) => (i, u, aj)
  let init (x : α) : MKCtResidues :=
    if d x = 0 || q x = 0 then ⟨List.replicate (pk x).length [], []⟩
    else ⟨List.replicate (pk x).length (List.replicate (d x) 0),
          monomialMulResidues (d x) (q x) (2 * d x - b_lwe x % (2 * d x)) (tv x)⟩
  let step (x : α) (acc : MKCtResidues) (e : ℕ × MKUniEncResidues × ℕ) : MKCtResidues :=
    if d x = 0 || q x = 0 then ⟨List.replicate (pk x).length [], []⟩
    else mkCMuxResidues (d x) (q x) (b x) (ℓ x) e.1 (a x) (a' x) (pk x) e.2.1 acc
      ⟨acc.masks.map (monomialMulResidues (d x) (q x) e.2.2),
       monomialMulResidues (d x) (q x) e.2.2 acc.body⟩
  have hfold := ComputableInPolyTime.foldlWith_inv (encP := enc) (encA := encEntry)
    (encL := encList encEntry) (encB := encMKCtResidues) ComputableInPolyTime.id'
    (by realize_ppt [entries] : ComputableInPolyTime entries enc (encList encEntry))
    (by realize_ppt [init] : ComputableInPolyTime init enc encMKCtResidues)
    (by realize_ppt [step] : ComputableInPolyTime
      (fun p : (α × MKCtResidues) × (ℕ × MKUniEncResidues × ℕ) => step p.1.1 p.1.2 p.2)
      (encProd (encProd enc encMKCtResidues) encEntry) encMKCtResidues) inv
    (fun x => mkBlindRotateInit_bounds (d x) (q x) (pk x).length (b_lwe x) (tv x))
    (fun x acc _ _ hinv => by
      by_cases h0 : d x = 0 ∨ q x = 0
      · simp [inv, step, h0]
      push Not at h0
      simp only [inv, step, h0.1, h0.2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact mkCMuxResidues_bounds _ _ _ _ _ (fun _ => h0.2) _ _ _ _ _ _ hinv.2.1 hinv.2.2.1)
    (size := size) (by growth_poly)
    (fun _ acc hinv => encMKCtResidues_length_le_of_bounds _ _ _ acc hinv.1 hinv.2.1 hinv.2.2)
  refine hfold.of_enc_eq fun x => congrArg encMKCtResidues ?_
  by_cases h0 : d x = 0 ∨ q x = 0
  · simp only [mkBlindRotateResidues, init, step,
      show (d x = 0 || q x = 0) = true by rcases h0 with h | h <;> simp [h], ↓reduceIte]
    induction (entries x) with | nil => rfl | cons _ _ ih => exact ih
  · push Not at h0
    simp only [mkBlindRotateResidues, entries, init, step,
      show (d x = 0 || q x = 0) = false by simp [h0.1, h0.2], Bool.false_eq_true, ↓reduceIte,
      List.foldl_flatMap, List.foldl_map]

/-- `mkPBSResidues` is computable in uniform polynomial time with unary `d` and all other inputs
binary. -/
@[fun_prop]
theorem computableInPolyTime_mkPBSResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {a a' : α → List (List ℕ)} {pk : α → List (List (List ℕ))}
    {bk : α → List (List MKUniEncResidues)} {tv : α → List ℕ} {ct : α → MKLWECtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (ha : ComputableInPolyTime a enc encPolyVecResidues)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hpk : ComputableInPolyTime pk enc (encList encPolyVecResidues))
    (hbk : ComputableInPolyTime bk enc encMKTFHEBKResidues)
    (htv : ComputableInPolyTime tv enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encMKLWECtResidues) :
    ComputableInPolyTime
      (fun x => mkPBSResidues (d x) (q x) (b x) (ℓ x) (a x) (a' x) (pk x) (bk x) (tv x) (ct x))
      enc encMKCtResidues := by
  realize_ppt [mkPBSResidues]

/-- `mkSampleExtractResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `ct`. -/
@[fun_prop]
theorem computableInPolyTime_mkSampleExtractResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {ct : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encMKCtResidues) :
    ComputableInPolyTime (fun x => mkSampleExtractResidues (d x) (q x) (ct x))
      enc encMKLWECtResidues := by
  realize_ppt [mkSampleExtractResidues]

/-- `mkLWEKeySwitchResidues` is computable in uniform polynomial time with unary `n` and binary
`d`, `q`, `b_ks`, `ℓ_ks`, `ksk`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_mkLWEKeySwitchResidues {α : Type} {enc : α ↪ List Bool}
    {d n q b_ks ℓ_ks : α → ℕ} {ksk : α → List (List (List (List ℕ × ℕ)))}
    {ct : α → MKLWECtResidues}
    (hd : ComputableInPolyTime d enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ_ks enc encNat)
    (hksk : ComputableInPolyTime ksk enc (encList encLWEKSKResidues))
    (hct : ComputableInPolyTime ct enc encMKLWECtResidues) :
    ComputableInPolyTime
      (fun x => mkLWEKeySwitchResidues (d x) (n x) (q x) (b_ks x) (ℓ_ks x) (ksk x) (ct x))
      enc encMKLWECtResidues := by
  realize_ppt [mkLWEKeySwitchResidues]

/-- `mkFullPBSResidues` is computable in uniform polynomial time with unary `d`, `n` and all other
inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_mkFullPBSResidues {α : Type} {enc : α ↪ List Bool}
    {d n q : α → ℕ} {p : α → TFHEPBSParams} {a a' : α → List (List ℕ)}
    {pk : α → List (List (List ℕ))} {bk : α → List (List MKUniEncResidues)}
    {ksk : α → List (List (List (List ℕ × ℕ)))} {tv : α → List ℕ} {ct : α → MKLWECtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hp : ComputableInPolyTime p enc encTFHEPBSParams)
    (ha : ComputableInPolyTime a enc encPolyVecResidues)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hpk : ComputableInPolyTime pk enc (encList encPolyVecResidues))
    (hbk : ComputableInPolyTime bk enc encMKTFHEBKResidues)
    (hksk : ComputableInPolyTime ksk enc (encList encLWEKSKResidues))
    (htv : ComputableInPolyTime tv enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encMKLWECtResidues) :
    ComputableInPolyTime
      (fun x => mkFullPBSResidues (d x) (n x) (q x) (p x) (a x) (a' x) (pk x) (bk x) (ksk x)
        (tv x) (ct x))
      enc encMKLWECtResidues := by
  realize_ppt [mkFullPBSResidues]

/-- `mkBootBinGateAffineResidues` is computable in uniform polynomial time with all inputs binary.
-/
@[fun_prop]
theorem computableInPolyTime_mkBootBinGateAffineResidues {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {ct₁ ct₂ : α → MKLWECtResidues} {op : α → BootBinGate}
    (hq : ComputableInPolyTime q enc encNat)
    (h₁ : ComputableInPolyTime ct₁ enc encMKLWECtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encMKLWECtResidues)
    (hop : ComputableInPolyTime op enc encBootBinGate) :
    ComputableInPolyTime (fun x => mkBootBinGateAffineResidues (q x) (ct₁ x) (ct₂ x) (op x))
      enc encMKLWECtResidues := by
  let : Finite BootBinGate := Finite.of_injective
    (fun | .and => (0 : Fin 3) | .or => 1 | .xor => 2)
    (fun a b h => by cases a <;> cases b <;> cases h <;> rfl)
  have htag (target : BootBinGate) :
      ComputableInPolyTime (fun x => decide (op x = target)) enc encBool :=
    (ComputableInPolyTime.of_finite (encIn := encBootBinGate) (encOut := encBool)
      fun o => decide (o = target)).comp hop
  have hAnd : ComputableInPolyTime (fun x => mkBootBinGateAffineResidues (q x) (ct₁ x) (ct₂ x)
      .and) enc encMKLWECtResidues := by realize_ppt [mkBootBinGateAffineResidues]
  have hOr : ComputableInPolyTime (fun x => mkBootBinGateAffineResidues (q x) (ct₁ x) (ct₂ x)
      .or) enc encMKLWECtResidues := by realize_ppt [mkBootBinGateAffineResidues]
  have hXor : ComputableInPolyTime (fun x => mkBootBinGateAffineResidues (q x) (ct₁ x) (ct₂ x)
      .xor) enc encMKLWECtResidues := by realize_ppt [mkBootBinGateAffineResidues]
  exact (ComputableInPolyTime.ite (htag .and) hAnd
    (ComputableInPolyTime.ite (htag .or) hOr hXor)).of_enc_eq fun x => by
    cases op x <;> rfl

/-- `mkBootBinGateResidues` is computable in uniform polynomial time with unary `d`, `n` and all
other inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_mkBootBinGateResidues {α : Type} {enc : α ↪ List Bool}
    {d n q : α → ℕ} {p : α → TFHEPBSParams} {a a' : α → List (List ℕ)}
    {pk : α → List (List (List ℕ))} {bk : α → List (List MKUniEncResidues)}
    {ksk : α → List (List (List (List ℕ × ℕ)))} {op : α → BootBinGate}
    {ct₁ ct₂ : α → MKLWECtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hp : ComputableInPolyTime p enc encTFHEPBSParams)
    (ha : ComputableInPolyTime a enc encPolyVecResidues)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hpk : ComputableInPolyTime pk enc (encList encPolyVecResidues))
    (hbk : ComputableInPolyTime bk enc encMKTFHEBKResidues)
    (hksk : ComputableInPolyTime ksk enc (encList encLWEKSKResidues))
    (hop : ComputableInPolyTime op enc encBootBinGate)
    (h₁ : ComputableInPolyTime ct₁ enc encMKLWECtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encMKLWECtResidues) :
    ComputableInPolyTime
      (fun x => mkBootBinGateResidues (d x) (n x) (q x) (p x) (a x) (a' x) (pk x) (bk x) (ksk x)
        (op x) (ct₁ x) (ct₂ x))
      enc encMKLWECtResidues := by
  realize_ppt [mkBootBinGateResidues]

/-- `mkLWEPartialResidues` is computable in uniform polynomial time with all inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_mkLWEPartialResidues {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {mask s_i : α → List ℕ} {e_sm : α → ℤ}
    (hq : ComputableInPolyTime q enc encNat)
    (hm : ComputableInPolyTime mask enc (encList encNat))
    (hs : ComputableInPolyTime s_i enc (encList encNat))
    (he : ComputableInPolyTime e_sm enc encIntBin) :
    ComputableInPolyTime (fun x => mkLWEPartialResidues (q x) (mask x) (s_i x) (e_sm x))
      enc encNat := by
  realize_ppt [mkLWEPartialResidues]

/-- `mkLWECombineResidues` is computable in uniform polynomial time with all inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_mkLWECombineResidues {α : Type} {enc : α ↪ List Bool}
    {q body : α → ℕ} {partials : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime body enc encNat)
    (hp : ComputableInPolyTime partials enc (encList encNat)) :
    ComputableInPolyTime (fun x => mkLWECombineResidues (q x) (body x) (partials x))
      enc encNat := by
  realize_ppt [mkLWECombineResidues]

/-- `mkLWEDecodeBoolResidues` is computable in uniform polynomial time with all inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_mkLWEDecodeBoolResidues {α : Type} {enc : α ↪ List Bool}
    {q body : α → ℕ} {partials : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime body enc encNat)
    (hp : ComputableInPolyTime partials enc (encList encNat)) :
    ComputableInPolyTime (fun x => mkLWEDecodeBoolResidues (q x) (body x) (partials x))
      enc encBool := by
  realize_ppt [mkLWEDecodeBoolResidues]

/-- `mkTFHEGateEvalDecodePipelineResidues` is computable in uniform polynomial time with unary
`d`, `n` and all other inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_mkTFHEGateEvalDecodePipelineResidues {α : Type} {enc : α ↪ List Bool}
    {d n q : α → ℕ} {p : α → TFHEPBSParams} {keys : α → MKTFHEEvalKeysResidues}
    {op : α → BootBinGate} {ct₁ ct₂ : α → MKLWECtResidues}
    {s : α → List (List ℕ)} {e_sm : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hp : ComputableInPolyTime p enc encTFHEPBSParams)
    (hkeys : ComputableInPolyTime keys enc encMKTFHEEvalKeysResidues)
    (hop : ComputableInPolyTime op enc encBootBinGate)
    (h₁ : ComputableInPolyTime ct₁ enc encMKLWECtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encMKLWECtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => mkTFHEGateEvalDecodePipelineResidues (d x) (n x) (q x) (p x) (keys x) (op x)
        (ct₁ x) (ct₂ x) (s x) (e_sm x))
      enc encBool := by
  realize_ppt [mkTFHEGateEvalDecodePipelineResidues]

/-! ### 5. Concrete Active Witnesses, Boundaries, and Guard Separations -/

private def mkP2 {q : ℕ} (c₀ c₁ : ZMod q) : Negacyclic (ZMod q) 2 :=
  Negacyclic.ofCoeffs fun j => if j = 0 then c₀ else c₁
private def wAS : Fin 2 → Negacyclic (ZMod 16) 2 := fun | 0 => mkP2 3 5 | 1 => mkP2 7 2
private def wA'S : Fin 2 → Negacyclic (ZMod 16) 2 := fun | 0 => mkP2 1 6 | 1 => mkP2 4 9
private def wPKS : Fin 2 → Fin 2 → Negacyclic (ZMod 16) 2 :=
  fun | 0, 0 => mkP2 2 3 | 0, 1 => mkP2 5 1 | 1, 0 => mkP2 1 4 | 1, 1 => mkP2 3 7
private def wU00S : MKUniEnc 2 16 2 :=
  ⟨fun | 0 => mkP2 3 1 | 1 => mkP2 2 5, fun | 0 => mkP2 1 2 | 1 => mkP2 4 3⟩
private def wU01S : MKUniEnc 2 16 2 :=
  ⟨fun | 0 => mkP2 2 7 | 1 => mkP2 1 3, fun | 0 => mkP2 5 1 | 1 => mkP2 2 6⟩
private def wU10S : MKUniEnc 2 16 2 :=
  ⟨fun | 0 => mkP2 4 2 | 1 => mkP2 3 1, fun | 0 => mkP2 2 3 | 1 => mkP2 1 5⟩
private def wU11S : MKUniEnc 2 16 2 :=
  ⟨fun | 0 => mkP2 1 5 | 1 => mkP2 4 2, fun | 0 => mkP2 3 2 | 1 => mkP2 5 1⟩
private def wBKS : Fin 2 → Fin 2 → MKUniEnc 2 16 2 :=
  fun | 0, 0 => wU00S | 0, 1 => wU01S | 1, 0 => wU10S | 1, 1 => wU11S
private def mkKSKEntry (a b c d e f : ZMod 16) (r : Fin 2) : LWECiphertext 2 16 :=
  if r = 0 then ⟨fun | 0 => a | 1 => b, c⟩ else ⟨fun | 0 => d | 1 => e, f⟩
private def wKSKS : Fin 2 → LWEKeySwitchKey 2 2 16 2 :=
  fun
  | 0 => ⟨fun | 0 => mkKSKEntry 1 2 3 4 1 5 | 1 => mkKSKEntry 2 3 1 1 5 2⟩
  | 1 => ⟨fun | 0 => mkKSKEntry 3 1 4 2 4 1 | 1 => mkKSKEntry 1 3 2 5 2 3⟩
private def wCtR0S : MKCiphertext 2 2 16 := ⟨fun | 0 => mkP2 3 5 | 1 => mkP2 2 7, mkP2 4 9⟩
private def wCtR1S : MKCiphertext 2 2 16 := ⟨fun | 0 => mkP2 6 1 | 1 => mkP2 5 3, mkP2 11 2⟩
private def wLwe1S : MKLWECiphertext 2 2 16 :=
  ⟨fun | 0, 0 => 5 | 0, 1 => 9 | 1, 0 => 3 | 1, 1 => 11, 6⟩
private def wLwe2S : MKLWECiphertext 2 2 16 :=
  ⟨fun | 0, 0 => 7 | 0, 1 => 2 | 1, 0 => 10 | 1, 1 => 4, 9⟩
private def wSS : Fin 2 → Fin 2 → ZMod 16 := fun | 0, 0 => 3 | 0, 1 => 5 | 1, 0 => 2 | 1, 1 => 7
private def wES : Fin 2 → ℤ := fun | 0 => -1 | 1 => 2
private def wETrueS : Fin 2 → ℤ := fun | 0 => 0 | 1 => 3

example :
    let ext := mkCtResidues (mkExtProd 2 wAS wA'S wPKS 0 wU00S wCtR0S)
    let cmux := mkCtResidues (mkCMux 2 wAS wA'S wPKS 1 wU10S wCtR0S wCtR1S)
    let br := mkCtResidues (mkBlindRotate 2 wAS wA'S wPKS wBKS
      (fun i j => ZMod.modulusSwitch 4 (wLwe1S.masks i j)) (ZMod.modulusSwitch 4 wLwe1S.body)
      (testPoly (signLUT 2 16)))
    let pbs := mkCtResidues (mkPBS 2 wAS wA'S wPKS wBKS (signLUT 2 16) wLwe1S.masks wLwe1S.body)
    let se := mkLWECtResidues (mkSampleExtract (mkPBS 2 wAS wA'S wPKS wBKS (signLUT 2 16)
      wLwe1S.masks wLwe1S.body))
    (ext.masks, ext.body) = ([[2, 5], [14, 13]], [14, 13]) ∧
    (cmux.masks, cmux.body) = ([[12, 4], [1, 15]], [2, 2]) ∧
    (br.masks, br.body) = ([[9, 6], [9, 14]], [11, 7]) ∧
    (pbs.masks, pbs.body) = ([[9, 6], [9, 14]], [11, 7]) ∧
    se = ⟨[[9, 10], [9, 2]], 11⟩ ∧
    mkLWECtResidues (mkLWEKeySwitch 2 wKSKS
      (mkSampleExtract (mkPBS 2 wAS wA'S wPKS wBKS (signLUT 2 16) wLwe1S.masks wLwe1S.body))) =
      ⟨[[1, 12], [7, 1]], 14⟩ ∧
    mkLWECtResidues (mkFullPBS 2 2 wAS wA'S wPKS wBKS wKSKS (signLUT 2 16) wLwe1S) =
      ⟨[[1, 12], [7, 1]], 14⟩ := by
  dsimp only
  have hExt := mkExtProdResidues_eq 2 (fun _ _ _ => by omega) wAS wA'S wPKS 0 wU00S wCtR0S
  have hCMux := mkCMuxResidues_eq 2 (fun _ _ _ => by omega) wAS wA'S wPKS 1 wU10S wCtR0S wCtR1S
  have hBR := mkBlindRotateResidues_eq (fun _ => by omega) 2 wAS wA'S wPKS wBKS
    (fun i j => ZMod.modulusSwitch 4 (wLwe1S.masks i j)) (ZMod.modulusSwitch 4 wLwe1S.body)
    (testPoly (signLUT 2 16))
  have hPBS := mkPBSResidues_eq (fun _ => by omega) 2 wAS wA'S wPKS wBKS (signLUT 2 16) wLwe1S
  have hSE := mkSampleExtractResidues_eq (fun _ _ => by omega)
    (mkPBS 2 wAS wA'S wPKS wBKS (signLUT 2 16) wLwe1S.masks wLwe1S.body)
  have hKS := mkLWEKeySwitchResidues_eq 2 (fun _ _ _ _ => by omega) wKSKS
    (mkSampleExtract (mkPBS 2 wAS wA'S wPKS wBKS (signLUT 2 16) wLwe1S.masks wLwe1S.body))
  have hFPBS := mkFullPBSResidues_eq (by omega) 2 2 wAS wA'S wPKS wBKS wKSKS (signLUT 2 16) wLwe1S
  have hPBSVal : mkPBSResidues 2 16 2 2 (polyVecResidues fun t => (wAS t).coeffs)
      (polyVecResidues fun t => (wA'S t).coeffs)
      (List.ofFn fun j => polyVecResidues fun t => (wPKS j t).coeffs)
      (List.ofFn fun i => List.ofFn fun j => mkUniEncResidues (wBKS i j))
      (polyResidues (testPoly (signLUT 2 16)).coeffs) (mkLWECtResidues wLwe1S) =
      ⟨[[9, 6], [9, 14]], [11, 7]⟩ := by
    refine MKCtResidues.ext ?_ ?_ <;> decide
  have hSEVal : mkLWECtResidues (mkSampleExtract (mkPBS 2 wAS wA'S wPKS wBKS (signLUT 2 16)
      wLwe1S.masks wLwe1S.body)) = ⟨[[9, 10], [9, 2]], 11⟩ := by
    rw [← hSE, ← hPBS, hPBSVal]
    decide
  refine ⟨?_, ?_, ?_, ?_, hSEVal, ?_, ?_⟩
  · rw [← hExt]
    decide
  · rw [← hCMux]
    decide
  · rw [← hBR]
    simp only [← Cslib.ForMathlib.ZMod.modulusSwitchResidue_val_eq]
    decide
  · rw [← hPBS, hPBSVal]
  · rw [← hKS, hSEVal]
    decide
  · rw [← hFPBS]
    decide

example :
    mkLWECtResidues (mkBootBinGateAffine wLwe1S wLwe2S .and) = ⟨[[12, 11], [13, 15]], 13⟩ ∧
    mkLWECtResidues (mkBootBinGateAffine wLwe1S wLwe2S .or) = ⟨[[12, 11], [13, 15]], 1⟩ ∧
    mkLWECtResidues (mkBootBinGateAffine wLwe1S wLwe2S .xor) = ⟨[[8, 6], [10, 14]], 2⟩ ∧
    mkLWECtResidues (mkBootBinGate 2 2 wAS wA'S wPKS wBKS wKSKS .and wLwe1S wLwe2S) =
      ⟨[[2, 4], [10, 14]], 10⟩ ∧
    mkLWECtResidues (mkBootBinGate 2 2 wAS wA'S wPKS wBKS wKSKS .or wLwe1S wLwe2S) =
      ⟨[[7, 14], [11, 10]], 0⟩ ∧
    mkLWECtResidues (mkBootBinGate 2 2 wAS wA'S wPKS wBKS wKSKS .xor wLwe1S wLwe2S) =
      ⟨[[15, 10], [11, 15]], 14⟩ ∧
    (mkLWEPartial 0 (mkBootBinGate 2 2 wAS wA'S wPKS wBKS wKSKS .and wLwe1S wLwe2S) (wSS 0)
      (wES 0)).val = 9 ∧
    (mkLWEPartial 1 (mkBootBinGate 2 2 wAS wA'S wPKS wBKS wKSKS .and wLwe1S wLwe2S) (wSS 1)
      (wES 1)).val = 8 ∧
    (mkLWECombine (⟨0, 10⟩ : MKLWECiphertext 2 2 16) (fun | 0 => 9 | 1 => 8)).val = 9 ∧
    mkLWEDecodeBool 16 (⟨0, 10⟩ : MKLWECiphertext 2 2 16) (fun | 0 => 9 | 1 => 8) = false ∧
    mkLWEDecodeBool 16 (⟨0, 10⟩ : MKLWECiphertext 2 2 16) (fun | 0 => 1 | 1 => 2) = true ∧
    (let ctOut := mkBootBinGate 2 2 wAS wA'S wPKS wBKS wKSKS .and wLwe1S wLwe2S
     mkLWEDecodeBool 16 ctOut (fun i => mkLWEPartial i ctOut (wSS i) (wES i))) = false ∧
    (let ctOut := mkBootBinGate 2 2 wAS wA'S wPKS wBKS wKSKS .or wLwe1S wLwe2S
     mkLWEDecodeBool 16 ctOut (fun i => mkLWEPartial i ctOut (wSS i) (wES i))) = false ∧
    (let ctOut := mkBootBinGate 2 2 wAS wA'S wPKS wBKS wKSKS .xor wLwe1S wLwe2S
     mkLWEDecodeBool 16 ctOut (fun i => mkLWEPartial i ctOut (wSS i) (wES i))) = false ∧
    (let ctOut := mkBootBinGate 2 2 wAS wA'S wPKS wBKS wKSKS .and wLwe1S wLwe2S
     mkLWEDecodeBool 16 ctOut (fun i => mkLWEPartial i ctOut (wSS i) (wETrueS i))) = true := by
  have hAnd : mkLWECtResidues (mkBootBinGate 2 2 wAS wA'S wPKS wBKS wKSKS .and wLwe1S wLwe2S) =
      ⟨[[2, 4], [10, 14]], 10⟩ := by
    rw [← mkBootBinGateResidues_eq 2 2 wAS wA'S wPKS wBKS wKSKS .and wLwe1S wLwe2S]
    decide
  refine ⟨?_, ?_, ?_, hAnd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mkBootBinGateAffineResidues_eq (by omega) wLwe1S wLwe2S .and]
    decide
  · rw [← mkBootBinGateAffineResidues_eq (by omega) wLwe1S wLwe2S .or]
    decide
  · rw [← mkBootBinGateAffineResidues_eq (by omega) wLwe1S wLwe2S .xor]
    decide
  · rw [← mkBootBinGateResidues_eq 2 2 wAS wA'S wPKS wBKS wKSKS .or wLwe1S wLwe2S]
    decide
  · rw [← mkBootBinGateResidues_eq 2 2 wAS wA'S wPKS wBKS wKSKS .xor wLwe1S wLwe2S]
    decide
  · rw [← mkLWEPartialResidues_eq (by omega) 0 _ (wSS 0) (wES 0)]
    have hm : polyResidues ((mkBootBinGate 2 2 wAS wA'S wPKS wBKS wKSKS .and wLwe1S wLwe2S).masks
        0) = [2, 4] := by
      have := congrArg (fun x => x.masks.getD 0 []) hAnd
      simpa [mkLWECtResidues, polyVecResidues] using this
    rw [hm]
    decide
  · rw [← mkLWEPartialResidues_eq (by omega) 1 _ (wSS 1) (wES 1)]
    have hm : polyResidues ((mkBootBinGate 2 2 wAS wA'S wPKS wBKS wKSKS .and wLwe1S wLwe2S).masks
        1) = [10, 14] := by
      have := congrArg (fun x => x.masks.getD 1 []) hAnd
      simpa [mkLWECtResidues, polyVecResidues] using this
    rw [hm]
    decide
  · rw [← mkLWECombineResidues_eq (fun _ => by omega)]
    decide
  · rw [← mkLWEDecodeBoolResidues_eq]
    decide
  · rw [← mkLWEDecodeBoolResidues_eq]
    decide
  · dsimp only
    rw [← mkTFHEGateEvalDecodePipelineResidues_eq 2 2 wAS wA'S wPKS wBKS wKSKS .and wLwe1S wLwe2S
      wSS wES]
    decide
  · dsimp only
    rw [← mkTFHEGateEvalDecodePipelineResidues_eq 2 2 wAS wA'S wPKS wBKS wKSKS .or wLwe1S wLwe2S
      wSS wES]
    decide
  · dsimp only
    rw [← mkTFHEGateEvalDecodePipelineResidues_eq 2 2 wAS wA'S wPKS wBKS wKSKS .xor wLwe1S wLwe2S
      wSS wES]
    decide
  · dsimp only
    rw [← mkTFHEGateEvalDecodePipelineResidues_eq 2 2 wAS wA'S wPKS wBKS wKSKS .and wLwe1S wLwe2S
      wSS wETrueS]
    decide

example :
    let a0 : Fin 1 → Negacyclic (ZMod 0) 0 := 0
    let pk0 : Fin 1 → Fin 1 → Negacyclic (ZMod 0) 0 := 0
    let bk0 : Fin 1 → Fin 1 → MKUniEnc 0 0 1 := fun _ _ => ⟨0, 0⟩
    let ksk0 : Fin 1 → LWEKeySwitchKey 0 1 0 1 := fun _ => ⟨fun _ _ => ⟨0, 0⟩⟩
    let ctR0 : MKCiphertext 1 0 0 := ⟨0, 0⟩
    let ctL0 : MKLWECiphertext 1 0 0 := ⟨0, 0⟩
    let a1 : Fin 1 → Negacyclic (ZMod 0) 1 := 0
    let pk1 : Fin 1 → Fin 1 → Negacyclic (ZMod 0) 1 := 0
    let u1 : MKUniEnc 1 0 1 := ⟨0, 0⟩
    let ctR1 : MKCiphertext 1 1 0 := ⟨0, 0⟩
    let ctRK0 : MKCiphertext 0 2 0 := ⟨Fin.elim0, 0⟩
    let ctL1 : MKLWECiphertext 1 1 0 := ⟨0, 0⟩
    let aE : Fin 0 → Negacyclic (ZMod 0) 1 := Fin.elim0
    let pkE : Fin 1 → Fin 0 → Negacyclic (ZMod 0) 1 := fun _ => Fin.elim0
    let uE : MKUniEnc 1 0 0 := ⟨Fin.elim0, Fin.elim0⟩
    let kskK0 : Fin 0 → LWEKeySwitchKey 1 1 0 1 := Fin.elim0
    let ctLK0 : MKLWECiphertext 0 1 0 := ⟨Fin.elim0, 0⟩
    let kskB0 : Fin 1 → LWEKeySwitchKey 1 1 0 1 := fun _ => ⟨fun _ _ => ⟨0, 0⟩⟩
    let kskL0 : Fin 1 → LWEKeySwitchKey 1 1 0 0 := fun _ => ⟨fun _ => Fin.elim0⟩
    mkExtProdResidues 0 0 1 1 0 (polyVecResidues fun t => (a0 t).coeffs)
      (polyVecResidues fun t => (a0 t).coeffs)
      (List.ofFn fun j => polyVecResidues fun t => (pk0 j t).coeffs)
      (mkUniEncResidues (⟨0, 0⟩ : MKUniEnc 0 0 1)) (mkCtResidues ctR0) =
      mkCtResidues (mkExtProd 1 a0 a0 pk0 0 (⟨0, 0⟩ : MKUniEnc 0 0 1) ctR0) ∧
    mkExtProdResidues 1 0 1 0 0 (polyVecResidues fun t => (aE t).coeffs)
      (polyVecResidues fun t => (aE t).coeffs)
      (List.ofFn fun j => polyVecResidues fun t => (pkE j t).coeffs)
      (mkUniEncResidues uE) (mkCtResidues ctR1) =
      mkCtResidues (mkExtProd 1 aE aE pkE 0 uE ctR1) ∧
    mkExtProdResidues 1 0 0 1 0 (polyVecResidues fun t => (a1 t).coeffs)
      (polyVecResidues fun t => (a1 t).coeffs)
      (List.ofFn fun j => polyVecResidues fun t => (pk1 j t).coeffs)
      (mkUniEncResidues u1) (mkCtResidues ctR1) =
      mkCtResidues (mkExtProd 0 a1 a1 pk1 0 u1 ctR1) ∧
    mkBlindRotateResidues 0 0 1 1 (polyVecResidues fun t => (a0 t).coeffs)
      (polyVecResidues fun t => (a0 t).coeffs)
      (List.ofFn fun j => polyVecResidues fun t => (pk0 j t).coeffs)
      (List.ofFn fun i => List.ofFn fun j => mkUniEncResidues (bk0 i j))
      (List.ofFn fun _ : Fin 1 => List.ofFn fun _ : Fin 1 => (0 : ZMod 0).val) 0
      (polyResidues (0 : Negacyclic (ZMod 0) 0).coeffs) =
      mkCtResidues (mkBlindRotate 1 a0 a0 pk0 bk0 0 0 0) ∧
    mkSampleExtractResidues 1 0 (mkCtResidues ctR1) = mkLWECtResidues (mkSampleExtract ctR1) ∧
    mkSampleExtractResidues 2 0 (mkCtResidues ctRK0) = mkLWECtResidues (mkSampleExtract ctRK0) ∧
    mkLWEKeySwitchResidues 0 1 0 1 1 (List.ofFn fun i => lweKSKResidues (ksk0 i))
      (mkLWECtResidues ctL0) = mkLWECtResidues (mkLWEKeySwitch 1 ksk0 ctL0) ∧
    mkLWEKeySwitchResidues 1 1 0 1 1 (List.ofFn fun i => lweKSKResidues (kskK0 i))
      (mkLWECtResidues ctLK0) = mkLWECtResidues (mkLWEKeySwitch 1 kskK0 ctLK0) ∧
    mkLWEKeySwitchResidues 1 1 0 0 1 (List.ofFn fun i => lweKSKResidues (kskB0 i))
      (mkLWECtResidues ctL1) = mkLWECtResidues (mkLWEKeySwitch 0 kskB0 ctL1) ∧
    mkLWEKeySwitchResidues 1 1 0 1 0 (List.ofFn fun i => lweKSKResidues (kskL0 i))
      (mkLWECtResidues ctL1) = mkLWECtResidues (mkLWEKeySwitch 1 kskL0 ctL1) ∧
    mkLWECombineResidues 0 ctLK0.body.val (List.ofFn fun i => ((0 : Fin 0 → ZMod 0) i).val) =
      (mkLWECombine ctLK0 0).val :=
  ⟨by simpa only [Fin.val_zero] using
     mkExtProdResidues_eq 1 (fun h => absurd rfl h) (0 : Fin 1 → Negacyclic (ZMod 0) 0)
       0 0 (0 : Fin 1) ⟨0, 0⟩ ⟨0, 0⟩,
   by simpa only [Fin.val_zero] using
     mkExtProdResidues_eq 1 (fun _ h => absurd rfl h) (Fin.elim0 : Fin 0 → Negacyclic (ZMod 0) 1)
       Fin.elim0 (fun _ => Fin.elim0) (0 : Fin 1) ⟨Fin.elim0, Fin.elim0⟩ ⟨0, 0⟩,
   by simpa only [Fin.val_zero] using
     mkExtProdResidues_eq 0 (fun _ _ h => absurd rfl h) (0 : Fin 1 → Negacyclic (ZMod 0) 1)
       0 0 (0 : Fin 1) ⟨0, 0⟩ ⟨0, 0⟩,
   mkBlindRotateResidues_eq (fun h => absurd rfl h) 1 _ _ _ _ 0 0 0,
   mkSampleExtractResidues_eq (fun h _ => by omega) _,
   mkSampleExtractResidues_eq (fun _ h => absurd rfl h) _,
   mkLWEKeySwitchResidues_eq 1 (fun _ h => absurd rfl h) _ _,
   mkLWEKeySwitchResidues_eq 1 (fun h => absurd rfl h) _ _,
   mkLWEKeySwitchResidues_eq 0 (fun _ _ h => absurd rfl h) _ _,
   mkLWEKeySwitchResidues_eq 1 (fun _ _ _ h => absurd rfl h) _ _,
   mkLWECombineResidues_eq (fun h => absurd rfl h) _ 0⟩

example :
    let a0 : Fin 1 → Negacyclic (ZMod 0) 1 := 0
    let pk0 : Fin 1 → Fin 1 → Negacyclic (ZMod 0) 1 := 0
    let bk0 : Fin 1 → Fin 1 → MKUniEnc 1 0 1 := fun _ _ => ⟨0, 0⟩
    let ksk0 : Fin 1 → LWEKeySwitchKey 1 1 0 1 := fun _ => ⟨fun _ _ => ⟨0, 0⟩⟩
    let ct0 : MKLWECiphertext 1 1 0 := ⟨0, 0⟩
    let s0 : Fin 1 → Fin 1 → ZMod 0 := 0
    let a1 : Fin 1 → Negacyclic (ZMod 1) 1 := 0
    let pk1 : Fin 1 → Fin 1 → Negacyclic (ZMod 1) 1 := 0
    let bk1 : Fin 1 → Fin 1 → MKUniEnc 1 1 1 := fun _ _ => ⟨0, 0⟩
    let ksk1 : Fin 1 → LWEKeySwitchKey 1 1 1 1 := fun _ => ⟨fun _ _ => ⟨0, 0⟩⟩
    let ct1 : MKLWECiphertext 1 1 1 := ⟨0, 0⟩
    let s1 : Fin 1 → Fin 1 → ZMod 1 := 0
    let e : Fin 1 → ℤ := 0
    mkBootBinGateResidues 1 1 0 ⟨1, 1, 1, 1⟩ (polyVecResidues fun t => (a0 t).coeffs)
      (polyVecResidues fun t => (a0 t).coeffs)
      (List.ofFn fun j => polyVecResidues fun t => (pk0 j t).coeffs)
      (List.ofFn fun i => List.ofFn fun j => mkUniEncResidues (bk0 i j))
      (List.ofFn fun i => lweKSKResidues (ksk0 i)) .and (mkLWECtResidues ct0)
      (mkLWECtResidues ct0) =
      mkLWECtResidues (mkBootBinGate 1 1 a0 a0 pk0 bk0 ksk0 .and ct0 ct0) ∧
    mkLWEDecodeBoolResidues 0 ct0.body.val (List.ofFn fun _ : Fin 1 => (0 : ZMod 0).val) =
      mkLWEDecodeBool 0 ct0 0 ∧
    (mkTFHEGateEvalDecodePipelineResidues 1 1 0 ⟨1, 1, 1, 1⟩
      (mkTFHEEvalKeysResidues a0 a0 pk0 bk0 ksk0) .and (mkLWECtResidues ct0) (mkLWECtResidues ct0)
      (polyVecResidues s0) (List.ofFn e) =
      let ctOut := mkBootBinGate 1 1 a0 a0 pk0 bk0 ksk0 .and ct0 ct0
      mkLWEDecodeBool 0 ctOut (fun i => mkLWEPartial i ctOut (s0 i) (e i))) ∧
    (mkTFHEGateEvalDecodePipelineResidues 1 1 1 ⟨1, 1, 1, 1⟩
      (mkTFHEEvalKeysResidues a1 a1 pk1 bk1 ksk1) .and (mkLWECtResidues ct1) (mkLWECtResidues ct1)
      (polyVecResidues s1) (List.ofFn e) =
      let ctOut := mkBootBinGate 1 1 a1 a1 pk1 bk1 ksk1 .and ct1 ct1
      mkLWEDecodeBool 1 ctOut (fun i => mkLWEPartial i ctOut (s1 i) (e i))) :=
  ⟨mkBootBinGateResidues_eq 1 1 _ _ _ _ _ _ _ _,
   mkLWEDecodeBoolResidues_eq _ _,
   mkTFHEGateEvalDecodePipelineResidues_eq 1 1 _ _ _ _ _ _ _ _ _ _,
   mkTFHEGateEvalDecodePipelineResidues_eq 1 1 _ _ _ _ _ _ _ _ _ _⟩

example :
    let p1 : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs fun _ => 1
    let a : Fin 1 → Negacyclic (ZMod 0) 1 := fun _ => p1
    let a' : Fin 1 → Negacyclic (ZMod 0) 1 := 0
    let pk : Fin 1 → Fin 1 → Negacyclic (ZMod 0) 1 := 0
    let u : MKUniEnc 1 0 1 := ⟨0, fun _ => p1⟩
    let ct1 : MKCiphertext 1 1 0 := ⟨0, p1⟩
    mkExtProdResidues 1 0 1 1 0 (polyVecResidues fun t => (a t).coeffs)
      (polyVecResidues fun t => (a' t).coeffs)
      (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs)
      (mkUniEncResidues u) (mkCtResidues ct1) ≠
      mkCtResidues (mkExtProd 1 a a' pk 0 u ct1) := by
  dsimp only
  intro h
  have hb := congrArg MKCtResidues.body h
  have hl : (mkExtProdResidues 1 0 1 1 0 [[1]] [[0]] [[[0]]] ⟨[[0]], [[1]]⟩
      ⟨[[0]], [1]⟩).body = [0] := by decide
  have hr : (mkCtResidues (mkExtProd 1 (fun _ : Fin 1 =>
        Negacyclic.ofCoeffs fun _ : Fin 1 => (1 : ZMod 0))
      0 0 (0 : Fin 1) ⟨0, fun _ => Negacyclic.ofCoeffs fun _ => 1⟩
      ⟨0, Negacyclic.ofCoeffs fun _ => 1⟩)).body = [1] := by
    simp only [mkCtResidues, polyResidues, mkExtProd, List.ofFn_succ, List.ofFn_zero,
      Fin.isValue, Negacyclic.coeffs_add, Pi.add_apply]
    rfl
  have harg : (mkExtProdResidues 1 0 1 1 0 (polyVecResidues fun _ : Fin 1 =>
      (Negacyclic.ofCoeffs fun _ : Fin 1 => (1 : ZMod 0)).coeffs)
      (polyVecResidues fun _ : Fin 1 => (0 : Negacyclic (ZMod 0) 1).coeffs)
      (List.ofFn fun _ : Fin 1 => polyVecResidues fun _ : Fin 1 =>
        (0 : Negacyclic (ZMod 0) 1).coeffs)
      (mkUniEncResidues (⟨0, fun _ => Negacyclic.ofCoeffs fun _ => 1⟩ : MKUniEnc 1 0 1))
      (mkCtResidues (⟨0, Negacyclic.ofCoeffs fun _ => 1⟩ : MKCiphertext 1 1 0))).body =
    (mkExtProdResidues 1 0 1 1 0 [[1]] [[0]] [[[0]]] ⟨[[0]], [[1]]⟩ ⟨[[0]], [1]⟩).body := by
    simp [mkUniEncResidues, mkCtResidues, polyVecResidues, polyResidues]
  exact absurd (hl ▸ harg ▸ hr ▸ hb) (by decide)

example :
    let p1 : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs fun _ => 1
    let a : Fin 1 → Negacyclic (ZMod 0) 1 := fun _ => p1
    let a' : Fin 1 → Negacyclic (ZMod 0) 1 := 0
    let pk : Fin 1 → Fin 1 → Negacyclic (ZMod 0) 1 := 0
    let u : MKUniEnc 1 0 1 := ⟨0, fun _ => p1⟩
    let ct0 : MKCiphertext 1 1 0 := ⟨0, 0⟩
    let ct1 : MKCiphertext 1 1 0 := ⟨0, p1⟩
    mkCMuxResidues 1 0 1 1 0 (polyVecResidues fun t => (a t).coeffs)
      (polyVecResidues fun t => (a' t).coeffs)
      (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs)
      (mkUniEncResidues u) (mkCtResidues ct0) (mkCtResidues ct1) ≠
      mkCtResidues (mkCMux 1 a a' pk 0 u ct0 ct1) := by
  dsimp only
  intro h
  have hb := congrArg MKCtResidues.body h
  have hl : (mkCMuxResidues 1 0 1 1 0 [[1]] [[0]] [[[0]]] ⟨[[0]], [[1]]⟩
      ⟨[[0]], [0]⟩ ⟨[[0]], [1]⟩).body = [0] := by decide
  have hr : (mkCtResidues (mkCMux 1 (fun _ : Fin 1 =>
        Negacyclic.ofCoeffs fun _ : Fin 1 => (1 : ZMod 0))
      0 0 (0 : Fin 1) ⟨0, fun _ => Negacyclic.ofCoeffs fun _ => 1⟩ ⟨0, 0⟩
      ⟨0, Negacyclic.ofCoeffs fun _ => 1⟩)).body = [1] := by
    simp only [mkCtResidues, polyResidues, mkCMux, mkExtProd, MKCiphertext.add,
      List.ofFn_succ, List.ofFn_zero, Fin.isValue, Negacyclic.coeffs_add, Pi.add_apply, zero_add]
    rfl
  have harg : (mkCMuxResidues 1 0 1 1 0 (polyVecResidues fun _ : Fin 1 =>
      (Negacyclic.ofCoeffs fun _ : Fin 1 => (1 : ZMod 0)).coeffs)
      (polyVecResidues fun _ : Fin 1 => (0 : Negacyclic (ZMod 0) 1).coeffs)
      (List.ofFn fun _ : Fin 1 => polyVecResidues fun _ : Fin 1 =>
        (0 : Negacyclic (ZMod 0) 1).coeffs)
      (mkUniEncResidues (⟨0, fun _ => Negacyclic.ofCoeffs fun _ => 1⟩ : MKUniEnc 1 0 1))
      (mkCtResidues (⟨0, 0⟩ : MKCiphertext 1 1 0))
      (mkCtResidues (⟨0, Negacyclic.ofCoeffs fun _ => 1⟩ : MKCiphertext 1 1 0))).body =
    (mkCMuxResidues 1 0 1 1 0 [[1]] [[0]] [[[0]]] ⟨[[0]], [[1]]⟩
      ⟨[[0]], [0]⟩ ⟨[[0]], [1]⟩).body := by
    simp [mkUniEncResidues, mkCtResidues, polyVecResidues, polyResidues]
  exact absurd (hl ▸ harg ▸ hr ▸ hb) (by decide)

example :
    let p1 : Negacyclic (ZMod 0) 1 := Negacyclic.ofCoeffs fun _ => 1
    let pX : Negacyclic (ZMod 0) 2 := Negacyclic.ofCoeffs fun j => if j = 1 then 1 else 0
    let ksk : Fin 1 → LWEKeySwitchKey 1 1 0 1 := fun _ => ⟨fun _ _ => ⟨0, p1.coeffs 0⟩⟩
    let ct1 : MKLWECiphertext 1 1 0 := ⟨fun _ _ => 1, 0⟩
    let a : Fin 1 → Negacyclic (ZMod 0) 1 := 0
    let pk : Fin 1 → Fin 1 → Negacyclic (ZMod 0) 1 := 0
    let bk : Fin 1 → Fin 1 → MKUniEnc 1 0 1 := fun _ _ => ⟨0, 0⟩
    let ctX : MKCiphertext 1 2 0 := ⟨fun _ => pX, 0⟩
    mkBlindRotateResidues 1 0 1 1 (polyVecResidues fun t => (a t).coeffs)
      (polyVecResidues fun t => (a t).coeffs)
      (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs)
      (List.ofFn fun i => List.ofFn fun j => mkUniEncResidues (bk i j))
      (List.ofFn fun _ : Fin 1 => List.ofFn fun _ : Fin 1 => 0) 0 (polyResidues p1.coeffs) ≠
      mkCtResidues (mkBlindRotate 1 a a pk bk 0 0 p1) ∧
    mkPBSResidues 1 0 1 1 (polyVecResidues fun t => (a t).coeffs)
      (polyVecResidues fun t => (a t).coeffs)
      (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs)
      (List.ofFn fun i => List.ofFn fun j => mkUniEncResidues (bk i j))
      (polyResidues (testPoly (d := 1) (fun _ => (1 : ZMod 0))).coeffs) (mkLWECtResidues ct1) ≠
      mkCtResidues (mkPBS 1 a a pk bk (fun _ => 1) ct1.masks ct1.body) ∧
    mkSampleExtractResidues 2 0 (mkCtResidues ctX) ≠ mkLWECtResidues (mkSampleExtract ctX) ∧
    mkLWEKeySwitchResidues 1 1 0 1 1 (List.ofFn fun i => lweKSKResidues (ksk i))
      (mkLWECtResidues ct1) ≠ mkLWECtResidues (mkLWEKeySwitch 1 ksk ct1) := by
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hm := congrArg (fun x => x.masks.map List.length) h
    simp [mkBlindRotateResidues, mkCtResidues, polyVecResidues, polyResidues] at hm
  · have hm := congrArg (fun x => x.masks.map List.length) h
    simp [mkPBSResidues, mkBlindRotateResidues, mkCtResidues, polyVecResidues, polyResidues] at hm
  · have hm := congrArg MKLWECtResidues.masks h
    simp [mkSampleExtractResidues, sampleExtractResidues, sampleExtractAtResidues, mkCtResidues,
      mkLWECtResidues, polyVecResidues, polyResidues, mkSampleExtract, sampleExtract_mask] at hm
  · have hb := congrArg MKLWECtResidues.body h
    simp [mkLWEKeySwitchResidues, lweKeySwitchResidues, lweKSKResidues, mkLWECtResidues,
      polyVecResidues, polyResidues, mkLWEKeySwitch, lweKeySwitch_body,
      Radix.digit_eq_div_pow_mod] at hb

example :
    let a : Fin 1 → Negacyclic (ZMod 0) 1 := 0
    let pk : Fin 1 → Fin 1 → Negacyclic (ZMod 0) 1 := 0
    let bk : Fin 1 → Fin 1 → MKUniEnc 1 0 1 := fun _ _ => ⟨0, 0⟩
    let ksk : Fin 1 → LWEKeySwitchKey 1 1 0 1 := fun _ => ⟨fun _ _ => ⟨0, 1⟩⟩
    let ct1 : MKLWECiphertext 1 1 0 := ⟨fun _ _ => 1, 0⟩
    mkFullPBSResidues 1 1 0 ⟨1, 1, 1, 1⟩ (polyVecResidues fun t => (a t).coeffs)
      (polyVecResidues fun t => (a t).coeffs)
      (List.ofFn fun j => polyVecResidues fun t => (pk j t).coeffs)
      (List.ofFn fun i => List.ofFn fun j => mkUniEncResidues (bk i j))
      (List.ofFn fun i => lweKSKResidues (ksk i))
      (polyResidues (testPoly (d := 1) (fun _ => (1 : ZMod 0))).coeffs) (mkLWECtResidues ct1) ≠
      mkLWECtResidues (mkFullPBS 1 1 a a pk bk ksk (fun _ => 1) ct1) := by
  dsimp only
  intro h
  have hb := congrArg MKLWECtResidues.body h
  have hl : (mkFullPBSResidues 1 1 0 ⟨1, 1, 1, 1⟩
      (polyVecResidues fun _ : Fin 1 => (0 : Negacyclic (ZMod 0) 1).coeffs)
      (polyVecResidues fun _ : Fin 1 => (0 : Negacyclic (ZMod 0) 1).coeffs)
      (List.ofFn fun _ : Fin 1 =>
        polyVecResidues fun _ : Fin 1 => (0 : Negacyclic (ZMod 0) 1).coeffs)
      (List.ofFn fun _ : Fin 1 => List.ofFn fun _ : Fin 1 =>
        mkUniEncResidues (⟨0, 0⟩ : MKUniEnc 1 0 1))
      (List.ofFn fun _ : Fin 1 =>
        lweKSKResidues (⟨fun _ _ => ⟨0, 1⟩⟩ : LWEKeySwitchKey 1 1 0 1))
      (polyResidues (testPoly (d := 1) (fun _ => (1 : ZMod 0))).coeffs)
      (mkLWECtResidues (⟨fun _ _ => 1, 0⟩ : MKLWECiphertext 1 1 0))).body = 0 := by
    simp [mkFullPBSResidues, mkPBSResidues, mkBlindRotateResidues, mkSampleExtractResidues,
      mkLWEKeySwitchResidues, sampleExtractResidues, sampleExtractAtResidues,
      lweKeySwitchResidues, lweKSKResidues]
  have hr : (mkLWECtResidues (mkFullPBS 1 1
      (0 : Fin 1 → Negacyclic (ZMod 0) 1) (0 : Fin 1 → Negacyclic (ZMod 0) 1)
      (0 : Fin 1 → Fin 1 → Negacyclic (ZMod 0) 1)
      (fun _ _ => (⟨0, 0⟩ : MKUniEnc 1 0 1))
      (fun _ => (⟨fun _ _ => ⟨0, 1⟩⟩ : LWEKeySwitchKey 1 1 0 1))
      (fun _ => 1) (⟨fun _ _ => 1, 0⟩ : MKLWECiphertext 1 1 0))).body = 1 := by
    simp [mkLWECtResidues, mkFullPBS, mkPBS, mkBlindRotate, mkSampleExtract, mkLWEKeySwitch,
      lweKeySwitch_body, testPoly, materializeMKLWECt_eq, negacyclicMonomial,
      Fin.foldl_succ, ZMod.modulusSwitch, sampleExtract_mask, Radix.digit_eq_div_pow_mod]
    rfl
  exact absurd (hl ▸ hr ▸ hb) (by decide)

example :
    let ct1 : MKLWECiphertext 1 1 0 := ⟨0, 1⟩
    let ct2 : MKLWECiphertext 1 1 0 := ⟨0, -1⟩
    let ct0 : MKLWECiphertext 1 1 0 := ⟨0, 0⟩
    let s0 : Fin 1 → ZMod 0 := 0
    mkBootBinGateAffineResidues 0 (mkLWECtResidues ct1) (mkLWECtResidues ct2) .and ≠
      mkLWECtResidues (mkBootBinGateAffine ct1 ct2 .and) ∧
    mkBootBinGateAffineResidues 0 (mkLWECtResidues ct1) (mkLWECtResidues ct2) .or ≠
      mkLWECtResidues (mkBootBinGateAffine ct1 ct2 .or) ∧
    mkBootBinGateAffineResidues 0 (mkLWECtResidues ct1) (mkLWECtResidues ct2) .xor ≠
      mkLWECtResidues (mkBootBinGateAffine ct1 ct2 .xor) ∧
    mkLWEPartialResidues 0 (polyResidues (ct0.masks 0)) (polyResidues s0) (-1) ≠
      (mkLWEPartial 0 ct0 s0 (-1)).val ∧
    mkLWECombineResidues 0 ct0.body.val (List.ofFn fun _ : Fin 1 => (1 : ZMod 0).val) ≠
      (mkLWECombine ct0 (fun _ => 1)).val := by
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_, ?_⟩
  · have hb := congrArg MKLWECtResidues.body h
    simp [mkBootBinGateAffineResidues, mkBootBinGateAffine, mkLWECtResidues] at hb
  · have hb := congrArg MKLWECtResidues.body h
    simp [mkBootBinGateAffineResidues, mkBootBinGateAffine, mkLWECtResidues] at hb
  · have hb := congrArg MKLWECtResidues.body h
    simp [mkBootBinGateAffineResidues, mkBootBinGateAffine, mkLWECtResidues] at hb
  · simp [mkLWEPartialResidues, mkLWEPartial, polyResidues]
  · simp [mkLWECombineResidues, mkLWECombine]

end Cslib.Crypto.RLWE.MultiKey
