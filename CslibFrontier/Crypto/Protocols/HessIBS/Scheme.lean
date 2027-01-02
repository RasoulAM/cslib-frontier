/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HessIBS
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.CanonicalMembership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level Hess identity-based signatures over bi-decodable pairing families

This module builds the word-level algorithms, polynomial-time and strict-PPT certificates,
verification equivalence, completeness, and fork key-extraction theorems for Florian Hess's
pairing-based identity-based signature scheme (`CslibFrontier.Crypto.Protocols.HessIBS`) over a
`BiDecodablePairingGroupFamily` (using `DecodablePairingGroupFamily` for the `G₀`-only signature
codecs and `hessVerifyCheckWord`).

In the `PairingGroupFamily` conventions, `P.G₀` plays the role of the identity-hash and signature
group (`G₁` in `Params`), `P.G₁` plays the role of the master-public-key group (`G₂` in `Params`),
and `P.GT` is the target group. Every description `d : P.G₀.Desc` yields fixed parameters
`toParams P d` whose pairing is left-nondegenerate at `g₂` (`leftNondegenerate_toParams`).
The Fiat-Shamir hash oracle `H₂` binds `(id, msg, r)` via `encodeHashPoint` (an identity-bound
variant of Hess's `h(m, r)` over an asymmetric Type-3 pairing with fixed `p₁ = g₀` and nonzero
`sampleNonzeroExp` setup/nonce sampling) so that equal-index forks automatically share the target
identity, message, and pairing commitment. `hessRecoverCommitWord` validates canonical non-identity
`G₁` membership on `mpkWord`, canonical non-identity `G₀` membership on `qidWord`, canonical `G₀`
membership on `uWord`, and canonical nonzero reduced scalar encoding
(`PrimeOrderGroupFamily.isScalarWord` and `vWord != []`) on `vWord`, returning `Option (List Bool)`,
while `hessVerifyCheckWord` validates canonical pair framing, canonical `G₀` membership on `u`, and
canonical nonzero reduced scalar encoding on `v`.

## Main definitions

* `Cslib.Crypto.Protocols.HessIBS.toParams`: fixed `Params` induced by a pairing family and `d`.
* `Cslib.Crypto.Protocols.HessIBS.encodeSig`, `Cslib.Crypto.Protocols.HessIBS.decodeSig`,
  `Cslib.Crypto.Protocols.HessIBS.isValidSig`, `Cslib.Crypto.Protocols.HessIBS.encodeHashPoint`:
  canonical word codecs for Hess signatures `(u, v) ∈ G₀ × ZMod q` and hash inputs `(id, msg, r)`.
* `Cslib.Crypto.Protocols.HessIBS.hessSetupWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessExtractWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessCommitWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessSignCoreWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessRecoverCommitWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessVerifyCheckWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessExtractKeyWord`:
  word-level master setup, key extraction, signing, validated commitment recovery, verification,
  and fork extraction.

## Main results

* `Cslib.Crypto.Protocols.HessIBS.isPPTOn_hessSetupWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessExtractWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessCommitWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessSignCoreWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessRecoverCommitWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessVerifyCheckWord`,
  `Cslib.Crypto.Protocols.HessIBS.computableInPolyTime_hessExtractKeyWord`:
  uniform strict-PPT and polynomial-time certificates for every word-level algorithm.
* `Cslib.Crypto.Protocols.HessIBS.hessRecoverCommitWord_eq_some_iff`,
  `Cslib.Crypto.Protocols.HessIBS.hessVerifyCheckWord_eq_true_iff`,
  `Cslib.Crypto.Protocols.HessIBS.hessVerifyCheckWord_iff_verify`,
  `Cslib.Crypto.Protocols.HessIBS.hessVerifyCheckWord_hessSignCoreWord`,
  `Cslib.Crypto.Protocols.HessIBS.hessExtractKeyWord_of_fork`:
  validated commitment recovery and verification characterizations, completeness, and fork key
  recovery.

## References

* Florian Hess, *Efficient Identity Based Signature Schemes Based on Pairings*, Selected Areas in
  Cryptography (SAC 2002), LNCS 2595, 2003. No `references.bib` or `register_result` entry is
  added here (primary-source bibliography and registry verification remain open under `#5293` and
  `#640`).
-/

public section

namespace Cslib.Crypto.Protocols.HessIBS

open Cslib.Crypto
open Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Bridge to `Params` and compound encodings -/

/-- Fixed Hess IBS `Params` induced by a `PairingGroupFamily` `P` and description `d`, mapping
`P.G₀` to `G₁`, `P.G₁` to `G₂`, and `P.GT` to `GT`. -/
@[expose] def toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  p₁ := P.G₀.generator d
  g₂ := P.G₁.generator d
  pair := P.pair d

/-- The pairing of `toParams P d` is left-nondegenerate at `g₂`. -/
theorem leftNondegenerate_toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ∀ x : P.G₀.Carrier d, (toParams P d).pair x (toParams P d).g₂ = 0 → x = 0 :=
  fun _ hx => P.pair_right_generator_injective d (by simpa [toParams] using hx)

/-- In `toParams P d`, commitment `commit k` equals `k • P.GT.generator d`. -/
@[simp] theorem toParams_commit (P : PairingGroupFamily) (d : P.G₀.Desc)
    (k : ZMod (P.G₀.order d)) :
    (toParams P d).commit k = k • P.GT.generator d := by
  change k • P.pair d (P.G₀.generator d) (P.G₁.generator d) = k • P.GT.generator d
  rw [P.pair_generator d]

/-- Canonical framing of a pair of bitstrings. -/
abbrev encWordPair : List Bool × List Bool ↪ List Bool :=
  encProd encBits encBits

/-- Canonical framing of a triple of bitstrings. -/
abbrev encWordTriple : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits encWordPair

/-- Encoding of `(d, w)` for a group description and bitstring. -/
abbrev encDescWord (P : PairingGroupFamily) : P.G₀.Desc × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc encBits

/-- Encoding of `(d, k)` for a group description and binary natural number. -/
abbrev encDescNat (P : PairingGroupFamily) : P.G₀.Desc × ℕ ↪ List Bool :=
  encProd P.G₀.encDesc encNat

/-- Encoding of `(d, w₁, w₂)` for a group description and pair of bitstrings. -/
abbrev encDescWordPair (P : PairingGroupFamily) :
    P.G₀.Desc × List Bool × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc encWordPair

/-- Encoding of `(d, sk, k, v)` for word-level signing core inputs. -/
abbrev encDescWordNatWord (P : PairingGroupFamily) :
    P.G₀.Desc × List Bool × ℕ × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits (encProd encNat encBits))

/-- Encoding of `(d, w₁, w₂, w₃, w₄)` for four-word operations over a group description. -/
abbrev encDescFourWords (P : PairingGroupFamily) :
    P.G₀.Desc × List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits (encProd encBits encWordPair))

/-- Total pair decoder for framing pairs of bitstrings. -/
@[expose] def hessPairDecoder : Decoder encWordPair :=
  Decoder.bits.pair Decoder.bits

/-- Total triple decoder for `(id, msg, sig)` bitstring triples. -/
@[expose] def hessTripleDecoder : Decoder encWordTriple :=
  Decoder.bits.pair hessPairDecoder

private theorem encScalar_eq_mod_bits (P : PairingGroupFamily) (d : P.G₀.Desc) (k : ℕ) :
    P.G₀.encScalar d (k : ZMod (P.G₀.order d)) = (k % P.G₀.order d).bits := by
  simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
    ZMod.val_natCast]

private theorem ofBits_encScalar (P : PairingGroupFamily) (d : P.G₀.Desc)
    (v : ZMod (P.G₀.order d)) :
    ofBits (P.G₀.encScalar d v) = v.val := by
  simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
    ofBits_bits]

private theorem ofBits_encScalar_cast (P : PairingGroupFamily) (d : P.G₀.Desc)
    (v : ZMod (P.G₀.order d)) :
    (ofBits (P.G₀.encScalar d v) : ZMod (P.G₀.order d)) = v := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [ofBits_encScalar, ZMod.natCast_zmod_val]

private theorem encScalar_bne_nil (P : PairingGroupFamily) (d : P.G₀.Desc)
    (v : ZMod (P.G₀.order d)) :
    (P.G₀.encScalar d v != []) = decide (v ≠ 0) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have h0 : P.G₀.encScalar d 0 = [] := by
    simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
      ZMod.val_zero, show (0 : ℕ).bits = [] from rfl]
  simp only [← h0, bne, Bool.beq_eq_decide_eq, (P.G₀.encScalar d).injective.eq_iff, ne_eq,
    decide_not]

/-! ### Canonical signature and hash-point encodings -/

/-- Canonical word encoding of a Hess IBS signature `(u, v) ∈ G₀ × ZMod q`. -/
@[expose] def encodeSig (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sig : Signature (P.G₀.Carrier d) (P.G₀.order d)) : List Bool :=
  encWordPair (P.G₀.encode d sig.u, P.G₀.encScalar d sig.v)

/-- Canonical framing of a Fiat–Shamir hash query `(id, msg, rWord)` for `H₂`. -/
@[expose] def encodeHashPoint (id msg rWord : List Bool) : List Bool :=
  encWordTriple (id, msg, rWord)

/-- `encodeHashPoint` is injective in `(id, msg, rWord)`. -/
theorem encodeHashPoint_injective :
    Function.Injective fun ((id, msg, rWord) : List Bool × List Bool × List Bool) =>
      encodeHashPoint id msg rWord :=
  encWordTriple.injective

/-- Equality of `encodeHashPoint` values reduces to componentwise equality. -/
theorem encodeHashPoint_eq_iff {id₁ msg₁ r₁ id₂ msg₂ r₂ : List Bool} :
    encodeHashPoint id₁ msg₁ r₁ = encodeHashPoint id₂ msg₂ r₂ ↔
      id₁ = id₂ ∧ msg₁ = msg₂ ∧ r₁ = r₂ := by
  simpa only [Prod.mk.injEq] using
    encodeHashPoint_injective.eq_iff (a := (id₁, msg₁, r₁)) (b := (id₂, msg₂, r₂))

/-- Decoding a canonically encoded Hess signature recovers its `(u, v)` word pair. -/
theorem hessPairDecoder_decode_encodeSig (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sig : Signature (P.G₀.Carrier d) (P.G₀.order d)) :
    hessPairDecoder.decode (encodeSig P d sig) =
      (P.G₀.encode d sig.u, P.G₀.encScalar d sig.v) :=
  hessPairDecoder.decode_enc _

/-- `encodeSig` is injective on `Signature (P.G₀.Carrier d) (P.G₀.order d)`. -/
theorem encodeSig_injective (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Function.Injective (encodeSig P d) := by
  intro s₁ s₂ h
  have hp := encWordPair.injective h
  exact Signature.ext (P.G₀.encode_injective d (congrArg Prod.fst hp))
    ((P.G₀.encScalar d).injective (congrArg Prod.snd hp))

/-- Canonical decoder for a word-level Hess IBS signature `(u, v)`. Rejects non-canonical outer
pair framings, non-canonical `G₀` elements, and non-canonical scalar encodings. -/
@[expose] def decodeSig (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : List Bool) : Option (Signature (P.G₀.Carrier d) (P.G₀.order d)) :=
  let uv := hessPairDecoder.decode w
  if w == encWordPair uv then
    match P.decode₀ d uv.1 with
    | some u =>
      let v : ZMod (P.G₀.order d) := (ofBits uv.2 : ZMod (P.G₀.order d))
      if uv.2 == P.G₀.encScalar d v then some ⟨u, v⟩ else none
    | none => none
  else none

/-- Boolean polynomial-time recognizer for canonical word-level Hess IBS signatures. -/
@[expose] def isValidSig (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : List Bool) : Bool :=
  let uv := hessPairDecoder.decode w
  (w == encWordPair uv) && P.isElem₀ (d, uv.1) && P.G₀.isScalarWord d uv.2

/-- Decoding a canonically encoded Hess signature recovers it. -/
@[simp] theorem decodeSig_encodeSig (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (sig : Signature (P.G₀.Carrier d) (P.G₀.order d)) :
    decodeSig P d (encodeSig P.toPairingGroupFamily d sig) = some sig := by
  simp only [decodeSig, encodeSig, hessPairDecoder.decode_enc, beq_self_eq_true, ↓reduceIte,
    P.decode₀_encode, ofBits_encScalar_cast]

/-- `decodeSig` succeeds only on canonical encodings. -/
theorem encodeSig_eq_of_decodeSig_eq_some {P : DecodablePairingGroupFamily} {d : P.G₀.Desc}
    {w : List Bool} {sig : Signature (P.G₀.Carrier d) (P.G₀.order d)}
    (h : decodeSig P d w = some sig) :
    w = encodeSig P.toPairingGroupFamily d sig := by
  simp only [decodeSig] at h
  split_ifs at h with hframe hsc
  · cases hdec : P.decode₀ d (hessPairDecoder.decode w).1 with
    | none => simp only [hdec, reduceCtorEq] at h
    | some u =>
      simp only [hdec, Option.some.injEq] at h
      subst h
      exact (beq_iff_eq.mp hframe).trans
        (congrArg encWordPair (Prod.ext (P.encode_eq_of_decode₀_eq_some hdec) (beq_iff_eq.mp hsc)))
  · cases hdec : P.decode₀ d (hessPairDecoder.decode w).1 <;> simp only [hdec, reduceCtorEq] at h

/-- `isValidSig` agrees exactly with `(decodeSig P d w).isSome`. -/
theorem isValidSig_iff_decodeSig_isSome (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : List Bool) :
    isValidSig P d w = (decodeSig P d w).isSome := by
  simp only [isValidSig, decodeSig, PrimeOrderGroupFamily.isScalarWord,
    ← encScalar_eq_mod_bits P.toPairingGroupFamily d,
    DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
    DecodablePairingGroupFamily.toDecodableG₀]
  cases hframe : (w == encWordPair (hessPairDecoder.decode w)) with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Option.isSome_none]
  | true =>
    cases hdec : P.decode₀ d (hessPairDecoder.decode w).1 with
    | none => simp only [↓reduceIte, Option.isSome_none, Bool.and_false, Bool.false_and]
    | some u =>
      have hcomm :
          (P.G₀.encScalar d (ofBits (hessPairDecoder.decode w).2 : ZMod (P.G₀.order d)) ==
            (hessPairDecoder.decode w).2) =
          ((hessPairDecoder.decode w).2 ==
            P.G₀.encScalar d (ofBits (hessPairDecoder.decode w).2 : ZMod (P.G₀.order d))) := by
        simp only [Bool.beq_eq_decide_eq, eq_comm]
      rw [hcomm]
      cases ((hessPairDecoder.decode w).2 ==
          P.G₀.encScalar d (ofBits (hessPairDecoder.decode w).2 : ZMod (P.G₀.order d))) <;>
        simp only [↓reduceIte, Bool.false_eq_true, Option.isSome_some, Option.isSome_none,
          Bool.and_true, Bool.and_false]

/-- Canonical Hess signature validity is computable in polynomial time. -/
theorem computableInPolyTime_isValidSig (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => isValidSig P p.1 p.2)
      (encDescWord P.toPairingGroupFamily) encBool := by
  have _ := P.computableInPolyTime_isElem₀
  have _ := hessPairDecoder.computableInPolyTime
  realize_ppt [isValidSig, encDescWord]

/-! ### Word-level Hess IBS algorithms and efficiency certificates -/

/-- Word-level master key generation `(mpkWord, mskWord)` using `P.G₁.toFamily.nonzeroSigKeyGen`,
drawing a nonzero master secret `s ∈ {1, ..., q - 1}` so `mpkWord ≠ P.G₁.encode d 0`. -/
@[expose] noncomputable def hessSetupWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (List Bool × List Bool) :=
  P.G₁.toFamily.nonzeroSigKeyGen n d

/-- `hessSetupWord` is uniformly strict PPT in `(1^n, d)`. -/
theorem isPPTOn_hessSetupWord (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) encWordPair
      (fun p : ℕ × P.G₀.Desc => hessSetupWord P p.1 p.2) :=
  P.G₁.toFamily.isPPTOn_nonzeroSigKeyGen

/-- `hessSetupWord` is within `(P.G₀.order d)⁻¹ + 1 / 2 ^ n` statistical distance of ideal uniform
master key generation `(P.G₁.encode d (s • g₁), P.G₀.encScalar d s)`. -/
theorem closeTo_hessSetupWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    CloseTo
      (ProbComp.eval (hessSetupWord P n d))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun s =>
        (P.G₁.encode d (s • P.G₁.generator d), P.G₀.encScalar d s))
      ((P.G₀.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) := by
  simpa only [hessSetupWord, PrimeOrderGroupFamily.Companion.toFamily,
    PrimeOrderGroupFamily.encScalar] using P.G₁.toFamily.closeTo_nonzeroSigKeyGen_uniform n d

/-- Word-level identity key extraction: given master secret word `mskWord` and identity hash point
word `qidWord`, returns `s • qid` encoded in `G₀`. -/
@[expose] def hessExtractWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (mskWord qidWord : List Bool) : List Bool :=
  P.G₀.smul (d, ofBits mskWord, qidWord)

/-- `hessExtractWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessExtractWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × List Bool × List Bool =>
        hessExtractWord P p.1 p.2.1 p.2.2)
      (encDescWordPair P) encBits := by
  have _ := P.G₀.computableInPolyTime_smul
  realize_ppt [hessExtractWord, encDescWordPair, encWordPair]

/-- On canonical inputs, `hessExtractWord` computes `P.G₀.encode d (s • qid)`. -/
theorem hessExtractWord_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (qid : P.G₀.Carrier d) :
    hessExtractWord P d (P.G₀.encScalar d s) (P.G₀.encode d qid) =
      P.G₀.encode d (s • qid) := by
  simp only [hessExtractWord, P.G₀.smul_encode, ofBits_encScalar_cast]

/-- Word-level pairing commitment `k • g_T` encoded in `GT`. -/
@[expose] def hessCommitWord (P : PairingGroupFamily) (d : P.G₀.Desc) (k : ℕ) : List Bool :=
  P.GT.smul (d, k, P.GT.encode d (P.GT.generator d))

/-- `hessCommitWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessCommitWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × ℕ => hessCommitWord P p.1 p.2)
      (encDescNat P) encBits := by
  have _ := P.GT.computableInPolyTime_smul
  have _ := P.GT.computableInPolyTime_generator
  realize_ppt [hessCommitWord, encDescNat]

/-- `hessCommitWord` computes `P.GT.encode d ((toParams P d).commit k)`. -/
theorem hessCommitWord_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (k : ℕ) :
    hessCommitWord P d k = P.GT.encode d ((toParams P d).commit (k : ZMod (P.G₀.order d))) := by
  simp only [hessCommitWord, P.GT.smul_encode, toParams_commit]

/-- Word-level signing core: given extracted secret word `skWord`, nonce `k`, and Fiat–Shamir
challenge word `vWord`, returns `encWordPair (v • sk + k • g₀, vWord)`. -/
@[expose] def hessSignCoreWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (skWord : List Bool) (k : ℕ) (vWord : List Bool) : List Bool :=
  let vSk := P.G₀.smul (d, ofBits vWord, skWord)
  let kG₀ := P.G₀.smul (d, k, P.G₀.encode d (P.G₀.generator d))
  encWordPair (P.G₀.add (d, vSk, kG₀), vWord)

/-- `hessSignCoreWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessSignCoreWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × ℕ × List Bool =>
        hessSignCoreWord P p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encDescWordNatWord P) encBits := by
  have _ := P.G₀.computableInPolyTime_add
  have _ := P.G₀.computableInPolyTime_smul
  have _ := P.G₀.computableInPolyTime_generator
  realize_ppt [hessSignCoreWord, encDescWordNatWord]

/-- On canonical inputs, `hessSignCoreWord` matches `encodeSig` of `Params.sign`. -/
theorem hessSignCoreWord_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sk : P.G₀.Carrier d) (k : ℕ) (v : ZMod (P.G₀.order d)) :
    hessSignCoreWord P d (P.G₀.encode d sk) k (P.G₀.encScalar d v) =
      encodeSig P d ⟨v • sk + (k : ZMod (P.G₀.order d)) • P.G₀.generator d, v⟩ := by
  simp only [hessSignCoreWord, encodeSig, P.G₀.smul_encode, P.G₀.add_encode, ofBits_encScalar_cast]

/-- Word-level pairing commitment recovery `e(u, g₂) - v • e(qid, mpk)` encoded in `GT`, returning
`some` iff `mpkWord` is a canonical non-identity `G₁` element, `qidWord` is a canonical
non-identity `G₀` element, `uWord` is a canonical `G₀` element, and `vWord` is a canonical nonzero
reduced scalar word (`PrimeOrderGroupFamily.isScalarWord` and `vWord != []`), and `none`
otherwise. -/
@[expose] def hessRecoverCommitWord (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (mpkWord qidWord uWord vWord : List Bool) : Option (List Bool) :=
  if P.isElem₁ (d, mpkWord) && (mpkWord != P.G₁.encode d 0) &&
      P.isElem₀ (d, qidWord) && (qidWord != P.G₀.encode d 0) &&
      P.isElem₀ (d, uWord) && P.G₀.isScalarWord d vWord && (vWord != []) then
    let e₁ := P.pairEncoded (d, uWord, P.G₁.encode d (P.G₁.generator d))
    let e₂ := P.pairEncoded (d, qidWord, mpkWord)
    let negV := P.G₀.order d - ofBits vWord % P.G₀.order d
    some (P.GT.add (d, e₁, P.GT.smul (d, negV, e₂)))
  else
    none

/-- `hessRecoverCommitWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessRecoverCommitWord (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        hessRecoverCommitWord P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encDescFourWords P.toPairingGroupFamily) (encSilentOption encBits) := by
  have _ := P.GT.computableInPolyTime_add
  have _ := P.GT.computableInPolyTime_smul
  have _ := P.computableInPolyTime_pairEncoded
  have _ := P.G₁.computableInPolyTime_generator
  have _ := P.G₀.computableInPolyTime_order
  exact ComputableInPolyTime.ite (by realize_ppt [encDescFourWords, encWordPair])
    ((ComputableInPolyTime.optionSome encBits).comp
      (by realize_ppt [encDescFourWords, encWordPair]))
    (ComputableInPolyTime.const none)

/-- On canonical non-identity `mpk`/`qid`, canonical `u`, and nonzero `v`, `hessRecoverCommitWord`
returns `some (P.GT.encode d (pair u g₂ - v • pair qid mpk))`. -/
theorem hessRecoverCommitWord_encode (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (mpk : P.G₁.Carrier d) (qid u : P.G₀.Carrier d) (v : ZMod (P.G₀.order d))
    (hmpk : mpk ≠ 0) (hqid : qid ≠ 0) (hv : v ≠ 0) :
    hessRecoverCommitWord P d (P.G₁.encode d mpk) (P.G₀.encode d qid)
        (P.G₀.encode d u) (P.G₀.encScalar d v) =
      some (P.GT.encode d ((toParams P.toPairingGroupFamily d).pair u
          (toParams P.toPairingGroupFamily d).g₂ -
        v • (toParams P.toPairingGroupFamily d).pair qid mpk)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have h1 : P.isElem₁ (d, P.G₁.encode d mpk) = true := P.G₁Dec.isElem_encode d mpk
  have h2 : P.isElem₀ (d, P.G₀.encode d qid) = true := P.toDecodableG₀.isElem_encode d qid
  have h3 : P.isElem₀ (d, P.G₀.encode d u) = true := P.toDecodableG₀.isElem_encode d u
  have hmpkNe : (P.G₁.encode d mpk != P.G₁.encode d 0) = true := by
    rw [P.G₁.toFamily.bne_encode_zero, decide_eq_true hmpk]
  have hqidNe : (P.G₀.encode d qid != P.G₀.encode d 0) = true := by
    rw [P.G₀.bne_encode_zero, decide_eq_true hqid]
  have hvNe : (P.G₀.encScalar d v != []) = true := by
    rw [encScalar_bne_nil, decide_eq_true hv]
  simp only [hessRecoverCommitWord, h1, h2, h3, hmpkNe, hqidNe, hvNe,
    P.G₀.isScalarWord_encScalar, Bool.and_self, ↓reduceIte, P.pairEncoded_encode, P.GT.smul_encode,
    P.GT.add_encode, ZMod.natCast_sub_mod_eq_neg, ofBits_encScalar_cast, neg_smul,
    ← sub_eq_add_neg, toParams]

/-- Exact characterization of `hessRecoverCommitWord`: it returns `some rWord` iff `mpkWord` and
`qidWord` canonically encode nonzero `G₁`/`G₀` elements, `uWord` canonically encodes a `G₀`
element, `vWord` is a canonical nonzero reduced scalar word, and `rWord` equals the encoded
recovered commitment in `GT`. -/
theorem hessRecoverCommitWord_eq_some_iff (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (mpkWord qidWord uWord vWord rWord : List Bool) :
    hessRecoverCommitWord P d mpkWord qidWord uWord vWord = some rWord ↔
      ∃ (mpk : P.G₁.Carrier d) (qid u : P.G₀.Carrier d) (v : ZMod (P.G₀.order d)),
        mpk ≠ 0 ∧ qid ≠ 0 ∧ v ≠ 0 ∧
        mpkWord = P.G₁.encode d mpk ∧ qidWord = P.G₀.encode d qid ∧
        uWord = P.G₀.encode d u ∧ vWord = P.G₀.encScalar d v ∧
        rWord = P.GT.encode d ((toParams P.toPairingGroupFamily d).pair u
          (toParams P.toPairingGroupFamily d).g₂ -
          v • (toParams P.toPairingGroupFamily d).pair qid mpk) := by
  constructor
  · intro h
    dsimp only [hessRecoverCommitWord] at h
    split_ifs at h with hcond
    have hcond' := hcond
    simp only [Bool.and_eq_true, PrimeOrderGroupFamily.isScalarWord_eq_true_iff] at hcond'
    obtain ⟨⟨⟨⟨⟨⟨h1, hmpkNe⟩, h2⟩, hqidNe⟩, h3⟩, ⟨v, hv⟩⟩, hvNe⟩ := hcond'
    obtain ⟨mpk, _, hmpkEnc⟩ := P.G₁Dec.exists_decode_eq_some_of_isElem h1
    obtain ⟨qid, _, hqidEnc⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem h2
    obtain ⟨u, _, huEnc⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem h3
    change P.G₁.Carrier d at mpk
    change P.G₁.encode d mpk = mpkWord at hmpkEnc
    change P.G₀.Carrier d at qid u
    change P.G₀.encode d qid = qidWord at hqidEnc
    change P.G₀.encode d u = uWord at huEnc
    have hmpk0 : mpk ≠ 0 := fun h0 =>
      bne_iff_ne.mp hmpkNe (hmpkEnc.symm.trans (congrArg _ h0))
    have hqid0 : qid ≠ 0 := fun h0 =>
      bne_iff_ne.mp hqidNe (hqidEnc.symm.trans (congrArg _ h0))
    have hv0 : v ≠ 0 := by
      rw [hv, encScalar_bne_nil, decide_eq_true_eq] at hvNe
      exact hvNe
    have henc := hessRecoverCommitWord_encode P d mpk qid u v hmpk0 hqid0 hv0
    rw [hmpkEnc, hqidEnc, huEnc, ← hv] at henc
    have hrec : hessRecoverCommitWord P d mpkWord qidWord uWord vWord = some rWord := by
      simp only [hessRecoverCommitWord, hcond, ↓reduceIte]
      exact h
    exact ⟨mpk, qid, u, v, hmpk0, hqid0, hv0, hmpkEnc.symm, hqidEnc.symm, huEnc.symm, hv,
      Option.some.inj (hrec.symm.trans henc)⟩
  · rintro ⟨mpk, qid, u, v, hmpk0, hqid0, hv0, rfl, rfl, rfl, rfl, rfl⟩
    exact hessRecoverCommitWord_encode P d mpk qid u v hmpk0 hqid0 hv0

/-- Recovering the commitment from `u = v • (s • qid) + k • g₀` under nonzero `s`, `qid`, and `v`
recovers `some (P.GT.encode d (k • g_T))`. -/
theorem hessRecoverCommitWord_sign (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {s : ZMod (P.G₀.order d)} (hs : s ≠ 0) {qid : P.G₀.Carrier d} (hqid : qid ≠ 0)
    (k : ZMod (P.G₀.order d)) {v : ZMod (P.G₀.order d)} (hv : v ≠ 0) :
    hessRecoverCommitWord P d (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d qid)
        (P.G₀.encode d (v • (s • qid) + k • P.G₀.generator d)) (P.G₀.encScalar d v) =
      some (P.GT.encode d (k • P.GT.generator d)) := by
  have hmpk : s • P.G₁.generator d ≠ 0 := fun h0 =>
    hs (P.G₁.toFamily.smul_generator_injective d (by simpa only [zero_smul] using h0))
  simp only [hessRecoverCommitWord_encode P d _ _ _ _ hmpk hqid hv, toParams, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, P.pair_generator d, smul_smul, add_sub_cancel_left]

/-- Word-level signature verification predicate given the signature word and expected `H₂`
challenge word: checks canonical pair framing, `G₀` membership of `u`, canonical nonzero reduced
scalar encoding (`PrimeOrderGroupFamily.isScalarWord` and `uv.2 != []`) of `v`, and challenge
match. -/
@[expose] def hessVerifyCheckWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sigWord h₂Word : List Bool) : Bool :=
  let uv := hessPairDecoder.decode sigWord
  (sigWord == encWordPair uv) && P.isElem₀ (d, uv.1) &&
    P.G₀.isScalarWord d uv.2 && (uv.2 != []) && (uv.2 == h₂Word)

/-- `hessVerifyCheckWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessVerifyCheckWord (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool => hessVerifyCheckWord P p.1 p.2.1 p.2.2)
      (encDescWordPair P.toPairingGroupFamily) encBool := by
  have _ := P.computableInPolyTime_isElem₀
  have _ := hessPairDecoder.computableInPolyTime
  realize_ppt [hessVerifyCheckWord, encDescWordPair, encWordPair]

/-- Word-level fork key extraction `(v₁ - v₂)⁻¹ • (u₁ - u₂)` encoded in `G₀`. -/
@[expose] def hessExtractKeyWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₁Word v₁Word u₂Word v₂Word : List Bool) : List Bool :=
  let q := P.G₀.order d
  let dv := (ofBits v₁Word % q + (q - ofBits v₂Word % q)) % q
  let inv := BinaryGcd.modInv dv q
  let du := P.G₀.add (d, u₁Word, P.G₀.smul (d, q - 1, u₂Word))
  P.G₀.smul (d, inv, du)

/-- `hessExtractKeyWord` is computable in polynomial time. -/
theorem computableInPolyTime_hessExtractKeyWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        hessExtractKeyWord P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encDescFourWords P) encBits := by
  have _ := P.G₀.computableInPolyTime_smul
  have _ := P.G₀.computableInPolyTime_add
  have _ := P.G₀.computableInPolyTime_order
  have _ : ComputableInPolyTime (fun x : ℕ × ℕ => BinaryGcd.modInv x.1 x.2)
      (encProd encNat encNat) encNat :=
    ComputableInPolyTime.binary_modInv' (by fun_prop) (by fun_prop)
  realize_ppt [hessExtractKeyWord, encDescFourWords, encWordPair]

/-- On canonical inputs with `v₁ ≠ v₂`, `hessExtractKeyWord` computes
`P.G₀.encode d (extractKey ⟨u₁, v₁⟩ ⟨u₂, v₂⟩)`. -/
theorem hessExtractKeyWord_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₁ u₂ : P.G₀.Carrier d) {v₁ v₂ : ZMod (P.G₀.order d)} (hv : v₁ ≠ v₂) :
    hessExtractKeyWord P d (P.G₀.encode d u₁) (P.G₀.encScalar d v₁)
        (P.G₀.encode d u₂) (P.G₀.encScalar d v₂) =
      P.G₀.encode d (extractKey ⟨u₁, v₁⟩ ⟨u₂, v₂⟩) := by
  have hprime := P.G₀.prime_order d
  have : NeZero (P.G₀.order d) := ⟨hprime.ne_zero⟩
  set dv := (ofBits (P.G₀.encScalar d v₁) % P.G₀.order d +
    (P.G₀.order d - ofBits (P.G₀.encScalar d v₂) % P.G₀.order d)) % P.G₀.order d
  have hdvCast : (dv : ZMod (P.G₀.order d)) = v₁ - v₂ := by
    simp only [dv, ZMod.natCast_mod, Nat.cast_add, ofBits_encScalar_cast,
      ZMod.natCast_sub_mod_eq_neg, ← sub_eq_add_neg]
  have hdvPos : 1 ≤ dv := Nat.pos_of_ne_zero fun h0 =>
    sub_ne_zero.mpr hv (by rw [← hdvCast, h0, Nat.cast_zero])
  have hinv : (BinaryGcd.modInv dv (P.G₀.order d) : ZMod (P.G₀.order d)) = (v₁ - v₂)⁻¹ :=
    hdvCast ▸ BinaryGcd.natCast_modInv_eq_inv_of_prime hprime hdvPos (Nat.mod_lt _ hprime.pos)
  simp only [hessExtractKeyWord, P.G₀.smul_encode, P.G₀.add_encode, ZMod.natCast_self_sub_one,
    neg_smul, one_smul, ← sub_eq_add_neg, extractKey]
  change P.G₀.encode d ((BinaryGcd.modInv dv (P.G₀.order d) : ZMod (P.G₀.order d)) • (u₁ - u₂)) = _
  rw [hinv]

/-! ### Word-level verification equivalence, completeness, and fork extraction -/

/-- `hessVerifyCheckWord` on a canonically encoded signature reduces to nonvanishing of `sig.v`
and challenge equality. -/
theorem hessVerifyCheckWord_encodeSig (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sig : Signature (P.G₀.Carrier d) (P.G₀.order d)) (h₂Word : List Bool) :
    hessVerifyCheckWord P d (encodeSig P.toPairingGroupFamily d sig) h₂Word =
      (decide (sig.v ≠ 0) && (P.G₀.encScalar d sig.v == h₂Word)) := by
  have he : P.isElem₀ (d, P.G₀.encode d sig.u) = true := P.toDecodableG₀.isElem_encode d sig.u
  simp only [hessVerifyCheckWord, encodeSig, hessPairDecoder.decode_enc, beq_self_eq_true, he,
    P.G₀.isScalarWord_encScalar, encScalar_bne_nil, Bool.true_and]

/-- Exact characterization of `hessVerifyCheckWord`: it accepts `(sigWord, h₂Word)` iff `sigWord`
is the canonical encoding of some `(u, v) ∈ G₀ × ZMod q` with `v ≠ 0` and `h₂Word` equals the
canonical scalar encoding `P.G₀.encScalar d v`. -/
theorem hessVerifyCheckWord_eq_true_iff (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sigWord h₂Word : List Bool) :
    hessVerifyCheckWord P d sigWord h₂Word = true ↔
      ∃ (u : P.G₀.Carrier d) (v : ZMod (P.G₀.order d)),
        v ≠ 0 ∧ sigWord = encodeSig P.toPairingGroupFamily d ⟨u, v⟩ ∧
        h₂Word = P.G₀.encScalar d v := by
  constructor
  · intro hchk
    simp only [hessVerifyCheckWord, Bool.and_eq_true, beq_iff_eq,
      PrimeOrderGroupFamily.isScalarWord_eq_true_iff] at hchk
    obtain ⟨⟨⟨⟨hframe, helem⟩, ⟨v, hv⟩⟩, hvNe⟩, heq⟩ := hchk
    obtain ⟨u, _, huEnc⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem helem
    have hv0 : v ≠ 0 := by
      rw [hv, encScalar_bne_nil, decide_eq_true_eq] at hvNe
      exact hvNe
    exact ⟨u, v, hv0, hframe.trans (congrArg encWordPair (Prod.ext huEnc.symm hv)),
      heq.symm.trans hv⟩
  · rintro ⟨u, v, hv0, rfl, rfl⟩
    simp only [hessVerifyCheckWord_encodeSig, decide_eq_true hv0, beq_self_eq_true, Bool.and_self]

/-- Word-level verification against a hash function `H : (List Bool × List Bool) → GT → ZMod q`
under non-identity `mpk` and `qid` is equivalent to decoding a canonical signature with nonzero
challenge that satisfies `(toParams P d).Verify H`. -/
theorem hessVerifyCheckWord_iff_verify (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (H : (List Bool × List Bool) → P.GT.Carrier d → ZMod (P.G₀.order d))
    {mpk : P.G₁.Carrier d} (hmpk : mpk ≠ 0) {qid : P.G₀.Carrier d} (hqid : qid ≠ 0)
    (id msg sigWord : List Bool) :
    (let uv := hessPairDecoder.decode sigWord
     let rWord := hessRecoverCommitWord P d
       (P.G₁.encode d mpk) (P.G₀.encode d qid) uv.1 uv.2
     ∃ r : P.GT.Carrier d, rWord = some (P.GT.encode d r) ∧
       hessVerifyCheckWord P.toDecodablePairingGroupFamily d sigWord
         (P.G₀.encScalar d (H (id, msg) r)) = true) ↔
    ∃ sig : Signature (P.G₀.Carrier d) (P.G₀.order d),
      sig.v ≠ 0 ∧ sigWord = encodeSig P.toPairingGroupFamily d sig ∧
      (toParams P.toPairingGroupFamily d).Verify H mpk qid (id, msg) sig := by
  constructor
  · rintro ⟨r, hr, hchk⟩
    obtain ⟨u, v, hv0, rfl, hv⟩ :=
      (hessVerifyCheckWord_eq_true_iff P.toDecodablePairingGroupFamily d sigWord _).mp hchk
    obtain rfl : H (id, msg) r = v := (P.G₀.encScalar d).injective hv
    simp only [hessPairDecoder_decode_encodeSig,
      hessRecoverCommitWord_encode P d mpk qid u _ hmpk hqid hv0, Option.some.injEq] at hr
    exact ⟨⟨u, H (id, msg) r⟩, hv0, rfl, by simp [Params.Verify, P.GT.encode_injective d hr]⟩
  · rintro ⟨sig, hv0, rfl, hver⟩
    refine ⟨_, ?_, by
      rw [← hver]
      simp only [hessVerifyCheckWord_encodeSig, decide_eq_true hv0, beq_self_eq_true,
        Bool.and_self]⟩
    simp only [hessPairDecoder_decode_encodeSig,
      hessRecoverCommitWord_encode P d mpk qid sig.u sig.v hmpk hqid hv0]

/-- **Word-level completeness**: for every nonzero master secret `s`, nonzero identity hash `qid`,
message `(id, msg)`, and nonce `k` whose challenge `H (id, msg) (commit k)` is nonzero,
`hessSignCoreWord` produces a signature accepted by `hessVerifyCheckWord` with recovered commitment
`some (hessCommitWord P d k)`. -/
theorem hessVerifyCheckWord_hessSignCoreWord (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (H : (List Bool × List Bool) → P.GT.Carrier d → ZMod (P.G₀.order d))
    {s : ZMod (P.G₀.order d)} (hs : s ≠ 0) {qid : P.G₀.Carrier d} (hqid : qid ≠ 0)
    (id msg : List Bool) (k : ℕ)
    (hv : H (id, msg) ((toParams P.toPairingGroupFamily d).commit (k : ZMod (P.G₀.order d))) ≠ 0) :
    let skWord := hessExtractWord P.toPairingGroupFamily d (P.G₀.encScalar d s) (P.G₀.encode d qid)
    let r := (toParams P.toPairingGroupFamily d).commit (k : ZMod (P.G₀.order d))
    let sigWord := hessSignCoreWord P.toPairingGroupFamily d skWord k
      (P.G₀.encScalar d (H (id, msg) r))
    let uv := hessPairDecoder.decode sigWord
    hessRecoverCommitWord P d
        (P.G₁.encode d ((toParams P.toPairingGroupFamily d).mpk s))
        (P.G₀.encode d qid) uv.1 uv.2 =
      some (hessCommitWord P.toPairingGroupFamily d k) ∧
    hessVerifyCheckWord P.toDecodablePairingGroupFamily d sigWord
      (P.G₀.encScalar d (H (id, msg) r)) = true := by
  rw [toParams_commit] at hv
  simp only [hessExtractWord_encode, hessSignCoreWord_encode, hessPairDecoder_decode_encodeSig,
    hessVerifyCheckWord_encodeSig, toParams_commit, decide_eq_true hv, beq_self_eq_true,
    Bool.and_self, and_true, Params.mpk, hessCommitWord_eq]
  exact hessRecoverCommitWord_sign P d hs hqid _ hv

/-- **Word-level fork key extraction**: given two valid word-level signatures recovering the same
commitment word under nonzero `mpk = s • g₁` and nonzero `qid` with distinct challenge scalars
`v₁ ≠ v₂`, `hessExtractKeyWord` recovers `P.G₀.encode d (s • qid)`. -/
theorem hessExtractKeyWord_of_fork (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {s : ZMod (P.G₀.order d)} (hs : s ≠ 0) {qid : P.G₀.Carrier d} (hqid : qid ≠ 0)
    {sig₁Word sig₂Word : List Bool} {v₁ v₂ : ZMod (P.G₀.order d)}
    (h₁ : hessVerifyCheckWord P.toDecodablePairingGroupFamily d sig₁Word (P.G₀.encScalar d v₁) =
      true)
    (h₂ : hessVerifyCheckWord P.toDecodablePairingGroupFamily d sig₂Word (P.G₀.encScalar d v₂) =
      true)
    (hcomm :
      hessRecoverCommitWord P d
          (P.G₁.encode d ((toParams P.toPairingGroupFamily d).mpk s)) (P.G₀.encode d qid)
          (hessPairDecoder.decode sig₁Word).1 (hessPairDecoder.decode sig₁Word).2 =
      hessRecoverCommitWord P d
          (P.G₁.encode d ((toParams P.toPairingGroupFamily d).mpk s)) (P.G₀.encode d qid)
          (hessPairDecoder.decode sig₂Word).1 (hessPairDecoder.decode sig₂Word).2)
    (hv : v₁ ≠ v₂) :
    hessExtractKeyWord P.toPairingGroupFamily d
        (hessPairDecoder.decode sig₁Word).1 (hessPairDecoder.decode sig₁Word).2
        (hessPairDecoder.decode sig₂Word).1 (hessPairDecoder.decode sig₂Word).2 =
      P.G₀.encode d (s • qid) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hmpk : (toParams P.toPairingGroupFamily d).mpk s ≠ 0 := fun h0 =>
    hs (P.G₁.toFamily.smul_generator_injective d
      (by simpa only [Params.mpk, toParams, zero_smul] using h0))
  obtain ⟨u₁, v₁', hv₁0, rfl, hv₁⟩ :=
    (hessVerifyCheckWord_eq_true_iff P.toDecodablePairingGroupFamily d sig₁Word _).mp h₁
  obtain ⟨u₂, v₂', hv₂0, rfl, hv₂⟩ :=
    (hessVerifyCheckWord_eq_true_iff P.toDecodablePairingGroupFamily d sig₂Word _).mp h₂
  obtain rfl : v₁ = v₁' := (P.G₀.encScalar d).injective hv₁
  obtain rfl : v₂ = v₂' := (P.G₀.encScalar d).injective hv₂
  simp only [hessPairDecoder_decode_encodeSig,
    hessRecoverCommitWord_encode P d _ _ _ _ hmpk hqid hv₁0,
    hessRecoverCommitWord_encode P d _ _ _ _ hmpk hqid hv₂0, Option.some.injEq] at hcomm ⊢
  rw [hessExtractKeyWord_encode P.toPairingGroupFamily d u₁ u₂ hv,
    (toParams P.toPairingGroupFamily d).extractKey_of_fork
      (leftNondegenerate_toParams P.toPairingGroupFamily d) s qid ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
      (P.GT.encode_injective d hcomm) hv]

end Cslib.Crypto.Protocols.HessIBS
