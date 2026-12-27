/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.CanonicalMembership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level BGLS verifiably encrypted signatures over decodable pairing families

This module builds the word-level algorithms, polynomial-time and strict-PPT certificates,
soundness, completeness, universal adjudication soundness, uniqueness, and statistical
re-randomization hiding for the asymmetric BGLS verifiably encrypted signature scheme
(`CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig`) over a
`BiDecodablePairingGroupFamily` (using `DecodablePairingGroupFamily` for the `G₀`-only VES codecs,
and `BiDecodablePairingGroupFamily` for `isValidAdjKeyWord`, `vesCreateWord`, `vesVerifyWord`,
`vesReRandWord`, and `vesAdjudicateWord`, which enforce canonical subgroup membership,
non-identity, cross-group Type-3 adjudicator key consistency `e(pkA₁, g₁) = e(g₀, pkA₂)`,
canonical nonzero secret scalars, key-to-secret matching during adjudication, and canonical VES
framing).

In the `PairingGroupFamily` conventions, `P.G₀` plays the role of the signature/digest/blinding
group (`G₁` in `Params`), `P.G₁` plays the role of the verification-key group (`G₂` in `Params`),
and `P.GT` is the target group. Every description `d : P.G₀.Desc` yields fixed parameters
`toParams P d` satisfying `Params.LeftNondegenerate` (`leftNondegenerate_toParams`).

## Main definitions

* `Cslib.Crypto.VerifiablyEncryptedSig.toParams`: fixed `Params` induced by a pairing family and
  group description `d`.
* `Cslib.Crypto.VerifiablyEncryptedSig.encodeVES`, `decodeVES`, `isValidVES`:
  canonical word codecs for VES pairs `(ω, μ) ∈ G₀ × G₀`.
* `Cslib.Crypto.VerifiablyEncryptedSig.isValidAdjKeyWord`: cross-group Type-3 adjudicator
  public-key validation (`G₀`/`G₁` membership, non-identity, and `e(pkA₁, g₁) = e(g₀, pkA₂)`).
* `Cslib.Crypto.VerifiablyEncryptedSig.vesSignerKeyGenWord`, `vesAdjKeyGenWord`: word-level
  nonzero-exponent signer and adjudicator key generation.
* `Cslib.Crypto.VerifiablyEncryptedSig.vesCreateWord`, `vesVerifyWord`,
  `vesReRandWord`, `vesAdjudicateWord`: validated word-level VES creation, verification,
  public re-randomization, and verification-and-key-gated adjudication algorithms (with
  accompanying `IsPPTOn` and `ComputableInPolyTime` certificates).
* `Cslib.Crypto.VerifiablyEncryptedSig.vesExtractRawWord`: unchecked raw word-level extraction
  helper `ω - skA • μ` for post-verification and internal reduction use.

## Main results

* `isValidAdjKeyWord_eq_true_iff`: raw-word characterization for cross-group adjudicator key
  checks.
* `vesVerifyWord_eq_true_iff`, `vesVerifyWord_iff_verifyVES`, `vesVerifyWord_zero_ves_eq_false`:
  raw-word and canonical characterizations of `vesVerifyWord`, plus unconditional rejection of the
  zero VES `⟨0, 0⟩`.
* `vesVerifyWord_vesCreateWord`, `vesVerifyWord_vesCreateWord_of_keyGen`: word-level completeness
  of `vesCreateWord` for nonzero keys and digests, including full support completeness for
  `vesSignerKeyGenWord` and `vesAdjKeyGenWord`.
* `vesVerifyWord_vesReRandWord`, `vesAdjudicateWord_vesReRandWord`: validated public
  re-randomization avoids linkable no-ops and preserves validity and adjudication.
* `blsVerify_vesAdjudicateWord_of_eq_some`, `blsVerify_vesAdjudicateWord_of_vesVerifyWord`,
  `vesAdjudicateWord_eq_blsSign_of_vesVerifyWord`: universal word-level adjudication soundness and
  uniqueness for checked `vesAdjudicateWord`.
* `closeTo_vesReRandWord_vesCreateWord`: `(2 : ℝ≥0) / P.G₀.order d + (2 : ℝ≥0) / 2 ^ n`
  statistical re-randomization hiding for every valid word-level VES.

## References

* D. Boneh, C. Gentry, B. Lynn, and H. Shacham, *Aggregate and Verifiably Encrypted Signatures from
  Bilinear Maps*, EUROCRYPT 2003.
-/

public section

namespace Cslib.Crypto.VerifiablyEncryptedSig

open Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Bridge to `Params` and compound encodings -/

/-- Fixed BGLS `Params` induced by a `PairingGroupFamily` `P` and description `d`, mapping `P.G₀`
to the signature/blinding group and `P.G₁` to the verification-key group. -/
@[expose] def toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) where
  g₁ := P.G₀.generator d
  g₂ := P.G₁.generator d
  pair := P.pair d

/-- Every `PairingGroupFamily` description satisfies `Params.LeftNondegenerate`. -/
theorem leftNondegenerate_toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    (toParams P d).LeftNondegenerate := fun x hx =>
  P.pair_right_generator_injective d (by simpa only [toParams, map_zero, LinearMap.zero_apply]
    using hx)

private theorem pkA₂_ne_zero_of_adjudicatorKeyValid {P : PairingGroupFamily} {d : P.G₀.Desc}
    {pkA₁ : P.G₀.Carrier d} {pkA₂ : P.G₁.Carrier d}
    (hpkA₁ : pkA₁ ≠ 0) (hkey : (toParams P d).AdjudicatorKeyValid pkA₁ pkA₂) : pkA₂ ≠ 0 :=
  fun h0 => hpkA₁ (leftNondegenerate_toParams P d pkA₁
    (by simpa only [Params.AdjudicatorKeyValid, h0, map_zero] using hkey))

/-- Total decoder for framed bit-string pairs `(w₁, w₂)`. -/
@[expose] def vesPairDecoder : Decoder (encProd encBits encBits) :=
  Decoder.pair Decoder.bits Decoder.bits

/-- Framed encoding of a word-level `(w₁, w₂)` pair (`encProd` length-frames `w₁`). -/
abbrev encWordPair : (List Bool × List Bool) ↪ List Bool :=
  encProd encBits encBits

/-- Framed encoding of `(1ⁿ, d)` for key generation (`encProd` length-frames `1ⁿ`). -/
abbrev encVESKeyGenInput (P : PairingGroupFamily) : (ℕ × P.G₀.Desc) ↪ List Bool :=
  encProd encUnary P.G₀.encDesc

/-- Framed encoding of `((pkA₁, pkA₂), skA)` returned by `vesAdjKeyGenWord` (`encProd`
length-frames every component except the last). -/
abbrev encVESAdjKeyPair : ((List Bool × List Bool) × List Bool) ↪ List Bool :=
  encProd encWordPair encBits

/-- Framed encoding of `(1ⁿ, d, skS, pkA₁, pkA₂, h)` for `vesCreateWord` (`encProd` length-frames
every component except the last). -/
abbrev encVESCreateInput (P : PairingGroupFamily) :
    (ℕ × P.G₀.Desc × List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encWordPair)))

/-- Framed encoding of `(d, pkS, pkA₁, pkA₂, h, ves)` for `vesVerifyWord` (`encProd` length-frames
every component except the last). -/
abbrev encVESVerifyInput (P : PairingGroupFamily) :
    (P.G₀.Desc × List Bool × List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits (encProd encBits (encProd encBits encWordPair)))

/-- Framed encoding of `(1ⁿ, d, pkA₁, pkA₂, ves)` for `vesReRandWord` (`encProd` length-frames every
component except the last). -/
abbrev encVESReRandInput (P : PairingGroupFamily) :
    (ℕ × P.G₀.Desc × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc (encProd encBits encWordPair))

/-- Framed encoding of `(d, pkS, pkA₁, pkA₂, skA, h, ves)` for `vesAdjudicateWord` (`encProd`
length-frames every component except the last). -/
abbrev encVESAdjudicateInput (P : PairingGroupFamily) :
    (P.G₀.Desc × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool) ↪
      List Bool :=
  encProd P.G₀.encDesc
    (encProd encBits (encProd encBits (encProd encBits (encProd encBits encWordPair))))

/-! ### Canonical word codecs for VES pairs -/

/-- Canonical word encoding of a typed VES pair `⟨ω, μ⟩ ∈ G₀ × G₀`. -/
@[expose] def encodeVES (P : PairingGroupFamily) (d : P.G₀.Desc) (v : VES (P.G₀.Carrier d)) :
    List Bool :=
  encWordPair (P.G₀.encode d v.omega, P.G₀.encode d v.mu)

/-- Canonical decoder for a word-encoded VES pair: checks exact pair framing and `P.decode₀` on
both components. -/
@[expose] def decodeVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (w : List Bool) :
    Option (VES (P.G₀.Carrier d)) :=
  let p := vesPairDecoder.decode w
  if encWordPair p = w then
    match P.decode₀ d p.1, P.decode₀ d p.2 with
    | some ω, some μ => some ⟨ω, μ⟩
    | _, _ => none
  else none

/-- Boolean canonical validity test for a word-encoded VES pair. -/
@[expose] def isValidVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (w : List Bool) : Bool :=
  let p := vesPairDecoder.decode w
  decide (encWordPair p = w) && P.isElem₀ (d, p.1) && P.isElem₀ (d, p.2)

/-- Decoding an encoded VES recovers the original value. -/
@[simp] theorem decodeVES_encodeVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (v : VES (P.G₀.Carrier d)) :
    decodeVES P d (encodeVES P.toPairingGroupFamily d v) = some v := by
  simp only [decodeVES, encodeVES, vesPairDecoder, Decoder.decode_enc, ↓reduceIte,
    P.decode₀_encode]

/-- A word that decodes to `some v` equals `encodeVES P d v`. -/
theorem encodeVES_eq_of_decodeVES_eq_some (P : DecodablePairingGroupFamily) {d : P.G₀.Desc}
    {w : List Bool} {v : VES (P.G₀.Carrier d)} (h : decodeVES P d w = some v) :
    w = encodeVES P.toPairingGroupFamily d v := by
  unfold decodeVES at h
  dsimp only at h
  split_ifs at h with hframe
  · cases h1 : P.decode₀ d (vesPairDecoder.decode w).1 with
    | none => simp [h1] at h
    | some ω =>
      cases h2 : P.decode₀ d (vesPairDecoder.decode w).2 with
      | none => simp [h1, h2] at h
      | some μ =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        have hw1 := P.encode_eq_of_decode₀_eq_some h1
        have hw2 := P.encode_eq_of_decode₀_eq_some h2
        rw [← hframe, encodeVES, ← hw1, ← hw2]

/-- `isValidVES` is true iff `decodeVES` returns `some _`. -/
theorem isValidVES_eq_isSome_decodeVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : List Bool) :
    isValidVES P d w = (decodeVES P d w).isSome := by
  unfold isValidVES decodeVES DecodablePairingGroupFamily.isElem₀
    DecodablePrimeOrderGroupFamily.isElem DecodablePairingGroupFamily.toDecodableG₀
  dsimp only
  by_cases hframe : encWordPair (vesPairDecoder.decode w) = w
  · simp only [hframe, decide_true, Bool.true_and, ↓reduceIte]
    cases P.decode₀ d (vesPairDecoder.decode w).1 <;>
      cases P.decode₀ d (vesPairDecoder.decode w).2 <;> rfl
  · simp only [hframe, decide_false, Bool.false_and, ↓reduceIte, Option.isSome_none]

/-- Every canonical encoded VES passes `isValidVES`. -/
@[simp] theorem isValidVES_encodeVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (v : VES (P.G₀.Carrier d)) :
    isValidVES P d (encodeVES P.toPairingGroupFamily d v) = true := by
  rw [isValidVES_eq_isSome_decodeVES, decodeVES_encodeVES]; rfl

/-- `isValidVES` is computable in polynomial time. -/
@[local fun_prop]
theorem computableInPolyTime_isValidVES (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => isValidVES P p.1 p.2)
      (encProd P.G₀.encDesc encBits) encBool := by
  have _ : ComputableInPolyTime encWordPair (encProd encBits encBits) encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  realize_ppt [isValidVES]

/-! ### Word-level signer and adjudicator key generation -/

/-- Ideal word-level signer key distribution for uniform nonzero `skS : (ZMod (P.G₀.order d))ˣ`. -/
@[expose] noncomputable def vesSignerIdealKeyGen (P : PairingGroupFamily) (d : P.G₀.Desc) :
    PMF (List Bool × List Bool) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map fun skS =>
    (P.G₁.encode d ((skS : ZMod (P.G₀.order d)) • P.G₁.generator d),
      P.G₁.toFamily.encScalar d skS)

/-- Word-level signer key generation: samples nonzero `skS ← P.G₀.sampleNonzeroExp n d` and
outputs the encoded non-identity verification key `skS • g₁` together with `(skS % q).bits`. -/
@[expose] noncomputable def vesSignerKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (List Bool × List Bool) := do
  let skS ← P.G₀.sampleNonzeroExp n d
  return (P.G₁.smul (d, skS, P.G₁.encode d (P.G₁.generator d)), (skS % P.G₀.order d).bits)

/-- Output distribution of `vesSignerKeyGenWord`. -/
theorem eval_vesSignerKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp.eval (vesSignerKeyGenWord P n d) =
      ((ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))).map
        fun skS : ZMod (P.G₀.order d) =>
          (P.G₁.encode d (skS • P.G₁.generator d), P.G₁.toFamily.encScalar d skS) := by
  rw [vesSignerKeyGenWord, ProbComp.eval_bind, PMF.map_comp]
  simp only [ProbComp.eval_pure, P.G₁.smul_encode, PrimeOrderGroupFamily.encScalar,
    Function.Embedding.coeFn_mk, encNat_apply]
  rw [← PMF.bind_pure_comp]
  congr 1 with s : 1
  simp only [Function.comp_apply, ZMod.val_natCast]

/-- Every key pair in the support of `vesSignerKeyGenWord` comes from a nonzero secret scalar
`skS ≠ 0` and has non-identity encoded public key `pkS ≠ P.G₁.encode d 0`. -/
theorem mem_support_vesSignerKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pkS skSWord : List Bool}
    (hmem : (pkS, skSWord) ∈ (ProbComp.eval (vesSignerKeyGenWord P n d)).support) :
    ∃ skS : ZMod (P.G₀.order d), skS ≠ 0 ∧
      pkS = P.G₁.encode d (skS • P.G₁.generator d) ∧
      skSWord = P.G₁.toFamily.encScalar d skS ∧
      pkS ≠ P.G₁.encode d 0 := by
  rw [eval_vesSignerKeyGenWord, PMF.mem_support_map_iff] at hmem
  obtain ⟨skS, hskMem, hEq⟩ := hmem
  rw [PMF.mem_support_map_iff] at hskMem
  obtain ⟨s, hsMem, rfl⟩ := hskMem
  have hne : (s : ZMod (P.G₀.order d)) ≠ 0 :=
    P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hsMem
  cases hEq
  refine ⟨(s : ZMod (P.G₀.order d)), hne, rfl, rfl, (P.G₁.encode_injective d).ne ?_⟩
  intro h0
  exact hne (P.G₁.toFamily.smul_generator_injective d (by simpa only [zero_smul] using h0))

/-- Word-level signer key generation is within `1 / 2 ^ n` of `vesSignerIdealKeyGen`. -/
theorem closeTo_vesSignerKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    CloseTo (vesSignerIdealKeyGen P d) (ProbComp.eval (vesSignerKeyGenWord P n d))
      (1 / 2 ^ n : ℝ≥0) := by
  rw [vesSignerIdealKeyGen, eval_vesSignerKeyGenWord]
  simpa only [PMF.map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind, Function.comp_def] using
    (P.G₀.closeTo_sampleNonzeroExp_units n d).symm.map fun skS : ZMod (P.G₀.order d) =>
      (P.G₁.encode d (skS • P.G₁.generator d), P.G₁.toFamily.encScalar d skS)

/-- Word-level signer key generation is uniform strict PPT. -/
theorem isPPTOn_vesSignerKeyGenWord (P : PairingGroupFamily) :
    IsPPTOn (encVESKeyGenInput P) encWordPair (fun x => vesSignerKeyGenWord P x.1 x.2) := by
  realize_ppt [vesSignerKeyGenWord]

/-- Ideal word-level adjudicator key distribution for uniform nonzero
`skA : (ZMod (P.G₀.order d))ˣ`. -/
@[expose] noncomputable def vesAdjIdealKeyGen (P : PairingGroupFamily) (d : P.G₀.Desc) :
    PMF ((List Bool × List Bool) × List Bool) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map fun skA =>
    ((P.G₀.encode d ((skA : ZMod (P.G₀.order d)) • P.G₀.generator d),
      P.G₁.encode d ((skA : ZMod (P.G₀.order d)) • P.G₁.generator d)),
      P.G₀.encScalar d skA)

/-- Word-level adjudicator key generation: samples nonzero `skA ← P.G₀.sampleNonzeroExp n d` and
outputs the matched non-identity public-key pair `(skA • g₀, skA • g₁)` together with
`(skA % q).bits`. -/
@[expose] noncomputable def vesAdjKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp ((List Bool × List Bool) × List Bool) := do
  let skA ← P.G₀.sampleNonzeroExp n d
  return ((P.G₀.smul (d, skA, P.G₀.encode d (P.G₀.generator d)),
    P.G₁.smul (d, skA, P.G₁.encode d (P.G₁.generator d))), (skA % P.G₀.order d).bits)

/-- Output distribution of `vesAdjKeyGenWord`. -/
theorem eval_vesAdjKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp.eval (vesAdjKeyGenWord P n d) =
      ((ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))).map
        fun skA => ((P.G₀.encode d (skA • P.G₀.generator d),
          P.G₁.encode d (skA • P.G₁.generator d)), P.G₀.encScalar d skA) := by
  rw [vesAdjKeyGenWord, ProbComp.eval_bind, PMF.map_comp]
  simp only [ProbComp.eval_pure, P.G₀.smul_encode, P.G₁.smul_encode,
    PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply]
  rw [← PMF.bind_pure_comp]
  congr 1 with s : 1
  simp only [Function.comp_apply, ZMod.val_natCast]

/-- Every adjudicator key tuple in the support of `vesAdjKeyGenWord` comes from a nonzero secret
scalar `skA ≠ 0` and has non-identity public keys `pkA₁ ≠ P.G₀.encode d 0` and
`pkA₂ ≠ P.G₁.encode d 0`. -/
theorem mem_support_vesAdjKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pkA₁ pkA₂ skAWord : List Bool}
    (hmem : ((pkA₁, pkA₂), skAWord) ∈ (ProbComp.eval (vesAdjKeyGenWord P n d)).support) :
    ∃ skA : ZMod (P.G₀.order d), skA ≠ 0 ∧
      pkA₁ = P.G₀.encode d (skA • P.G₀.generator d) ∧
      pkA₂ = P.G₁.encode d (skA • P.G₁.generator d) ∧
      skAWord = P.G₀.encScalar d skA ∧
      pkA₁ ≠ P.G₀.encode d 0 ∧ pkA₂ ≠ P.G₁.encode d 0 := by
  rw [eval_vesAdjKeyGenWord, PMF.mem_support_map_iff] at hmem
  obtain ⟨skA, hskMem, hEq⟩ := hmem
  rw [PMF.mem_support_map_iff] at hskMem
  obtain ⟨s, hsMem, rfl⟩ := hskMem
  have hne : (s : ZMod (P.G₀.order d)) ≠ 0 :=
    P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hsMem
  cases hEq
  refine ⟨(s : ZMod (P.G₀.order d)), hne, rfl, rfl, rfl, (P.G₀.encode_injective d).ne ?_,
    (P.G₁.encode_injective d).ne ?_⟩
  · intro h0
    exact hne (P.G₀.smul_generator_injective d (by simpa only [zero_smul] using h0))
  · intro h0
    exact hne (P.G₁.toFamily.smul_generator_injective d (by simpa only [zero_smul] using h0))

/-- Word-level adjudicator key generation is within `1 / 2 ^ n` of `vesAdjIdealKeyGen`. -/
theorem closeTo_vesAdjKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    CloseTo (vesAdjIdealKeyGen P d) (ProbComp.eval (vesAdjKeyGenWord P n d)) (1 / 2 ^ n : ℝ≥0) := by
  rw [vesAdjIdealKeyGen, eval_vesAdjKeyGenWord]
  simpa only [PMF.map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind, Function.comp_def] using
    (P.G₀.closeTo_sampleNonzeroExp_units n d).symm.map fun skA : ZMod (P.G₀.order d) =>
      ((P.G₀.encode d (skA • P.G₀.generator d), P.G₁.encode d (skA • P.G₁.generator d)),
        P.G₀.encScalar d skA)

/-- Word-level adjudicator key generation is uniform strict PPT. -/
theorem isPPTOn_vesAdjKeyGenWord (P : PairingGroupFamily) :
    IsPPTOn (encVESKeyGenInput P) encVESAdjKeyPair (fun x => vesAdjKeyGenWord P x.1 x.2) := by
  realize_ppt [vesAdjKeyGenWord]

/-! ### Cross-group adjudicator key validation and word-level VES algorithms -/

/-- Word-level Type-3 adjudicator public-key validation over a `BiDecodablePairingGroupFamily`:
checks canonical `G₀` membership and non-identity of `pkA₁Word`, canonical `G₁` membership and
non-identity of `pkA₂Word`, and cross-group pairing consistency
`e(pkA₁, g₁) = e(g₀, pkA₂)` (`Params.AdjudicatorKeyValid`). -/
@[expose] def isValidAdjKeyWord (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkA₁Word pkA₂Word : List Bool) : Bool :=
  P.isElem₀ (d, pkA₁Word) && (pkA₁Word != P.G₀.encode d 0) &&
    P.isElem₁ (d, pkA₂Word) && (pkA₂Word != P.G₁.encode d 0) &&
    decide (P.pairEncoded (d, pkA₁Word, P.G₁.encode d (P.G₁.generator d)) =
      P.pairEncoded (d, P.G₀.encode d (P.G₀.generator d), pkA₂Word))

/-- `isValidAdjKeyWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isValidAdjKeyWord (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool =>
        isValidAdjKeyWord P x.1 x.2.1 x.2.2)
      (encDescBitsPair P.G₀.encDesc) encBool := by
  realize_ppt [isValidAdjKeyWord, bne]

/-- Raw word-level characterization of `isValidAdjKeyWord`: accepts `(pkA₁Word, pkA₂Word)` iff they
canonically encode non-identity elements `pkA₁ ∈ G₀ \ {0}` and `pkA₂ ∈ G₁ \ {0}` satisfying
`Params.AdjudicatorKeyValid`. -/
theorem isValidAdjKeyWord_eq_true_iff (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkA₁Word pkA₂Word : List Bool) :
    isValidAdjKeyWord P d pkA₁Word pkA₂Word = true ↔
      ∃ (pkA₁ : P.G₀.Carrier d) (pkA₂ : P.G₁.Carrier d),
        pkA₁ ≠ 0 ∧ pkA₂ ≠ 0 ∧
        pkA₁Word = P.G₀.encode d pkA₁ ∧
        pkA₂Word = P.G₁.encode d pkA₂ ∧
        (toParams P.toPairingGroupFamily d).AdjudicatorKeyValid pkA₁ pkA₂ := by
  simp only [isValidAdjKeyWord, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨h1Elem, h1Ne⟩, h2Elem⟩, h2Ne⟩, hpair⟩
    obtain ⟨pkA₁, -, h1⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem h1Elem
    obtain ⟨pkA₂, -, h2⟩ := P.G₁Dec.exists_decode_eq_some_of_isElem h2Elem
    change P.G₀.Carrier d at pkA₁
    change P.G₁.Carrier d at pkA₂
    change P.G₀.encode d pkA₁ = pkA₁Word at h1
    change P.G₁.encode d pkA₂ = pkA₂Word at h2
    rw [← h1, (P.G₀.encode_injective d).ne_iff] at h1Ne
    rw [← h2, (P.G₁.encode_injective d).ne_iff] at h2Ne
    rw [← h1, ← h2, P.pairEncoded_encode, P.pairEncoded_encode,
      (P.GT.encode_injective d).eq_iff] at hpair
    exact ⟨pkA₁, pkA₂, h1Ne, h2Ne, h1.symm, h2.symm, hpair⟩
  · rintro ⟨pkA₁, pkA₂, h1Ne, h2Ne, rfl, rfl, hkey⟩
    refine ⟨⟨⟨⟨P.toDecodableG₀.isElem_encode d pkA₁, (P.G₀.encode_injective d).ne h1Ne⟩,
      P.G₁Dec.isElem_encode d pkA₂⟩, (P.G₁.encode_injective d).ne h2Ne⟩, ?_⟩
    rw [P.pairEncoded_encode, P.pairEncoded_encode]
    exact congrArg (P.GT.encode d) hkey

private theorem ofBits_encScalar_cast (F : PrimeOrderGroupFamily) (d : F.Desc)
    (a : ZMod (F.order d)) : (ofBits (F.encScalar d a) : ZMod (F.order d)) = a := by
  simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
    ofBits_bits, ZMod.natCast_zmod_val]

private theorem isNonzeroScalarWord_iff (F : PrimeOrderGroupFamily) (d : F.Desc) (w : List Bool) :
    (F.isScalarWord d w && (w != [])) = true ↔
      ∃ a : ZMod (F.order d), a ≠ 0 ∧ w = F.encScalar d a := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simp only [Bool.and_eq_true, bne_iff_ne, F.isScalarWord_eq_true_iff]
  constructor
  · rintro ⟨⟨a, rfl⟩, hne⟩
    refine ⟨a, ?_, rfl⟩
    intro h0
    subst h0
    exact hne (by simp [PrimeOrderGroupFamily.encScalar, encNat_apply])
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, rfl⟩, ?_⟩
    intro hnil
    apply ha
    have hval : a.val = 0 := by
      have hof := congrArg ofBits hnil
      simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
        ofBits_bits] at hof
      exact hof
    exact (ZMod.val_eq_zero a).mp hval

/-- Validated word-level VES creation over a `BiDecodablePairingGroupFamily`: checks that `skSWord`
is a canonical nonzero scalar, `(pkA₁Word, pkA₂Word)` passes `isValidAdjKeyWord` (canonical
non-identity `G₀`/`G₁` keys satisfying `e(pkA₁, g₁) = e(g₀, pkA₂)`), and `hWord` is a canonical
non-identity `G₀` digest, returning `none` on invalid inputs and
`some (encWordPair (skS • h + r • pkA₁, r • g₀))` for `r ← P.G₀.sampleNonzeroExp n d` on valid
inputs. -/
@[expose] noncomputable def vesCreateWord (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (skSWord pkA₁Word pkA₂Word hWord : List Bool) :
    ProbComp (Option (List Bool)) := do
  if P.G₀.isScalarWord d skSWord && (skSWord != []) &&
      isValidAdjKeyWord P d pkA₁Word pkA₂Word &&
      P.isElem₀ (d, hWord) && (hWord != P.G₀.encode d 0) then
    let r ← P.G₀.sampleNonzeroExp n d
    let ω := P.G₀.add (d, P.G₀.smul (d, ofBits skSWord, hWord), P.G₀.smul (d, r, pkA₁Word))
    let μ := P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))
    return some (encWordPair (ω, μ))
  else
    return none

/-- Word-level VES creation is uniform strict PPT. -/
theorem isPPTOn_vesCreateWord (P : BiDecodablePairingGroupFamily) :
    IsPPTOn (encVESCreateInput P.toPairingGroupFamily) (encOption encBits)
      (fun x => vesCreateWord P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  realize_ppt [vesCreateWord, bne]

/-- Word-level VES verification on an encoded digest `hWord` over a
`BiDecodablePairingGroupFamily`: validates canonical `G₁` membership and non-identity of
`pkSWord`, cross-group adjudicator key consistency `isValidAdjKeyWord` on `(pkA₁Word, pkA₂Word)`,
canonical `G₀` membership and non-identity of `hWord`, canonical framing and `G₀` membership of
`vesWord` via `isValidVES`, and checks `pair ω g₁ = pair h pkS + pair μ pkA₂` in `GT`. -/
@[expose] def vesVerifyWord (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkSWord pkA₁Word pkA₂Word hWord vesWord : List Bool) : Bool :=
  let p := vesPairDecoder.decode vesWord
  P.isElem₁ (d, pkSWord) && (pkSWord != P.G₁.encode d 0) &&
    isValidAdjKeyWord P d pkA₁Word pkA₂Word &&
    P.isElem₀ (d, hWord) && (hWord != P.G₀.encode d 0) &&
    isValidVES P.toDecodablePairingGroupFamily d vesWord &&
    decide (P.pairEncoded (d, p.1, P.G₁.encode d (P.G₁.generator d)) =
      P.GT.add (d, P.pairEncoded (d, hWord, pkSWord), P.pairEncoded (d, p.2, pkA₂Word)))

/-- `vesVerifyWord` is computable in polynomial time. -/
theorem computableInPolyTime_vesVerifyWord (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun x : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool × List Bool =>
        vesVerifyWord P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (encVESVerifyInput P.toPairingGroupFamily) encBool := by
  realize_ppt [vesVerifyWord, bne]

/-- Word-level public re-randomization of an encoded VES pair over a
`BiDecodablePairingGroupFamily`: validates cross-group adjudicator key consistency
`isValidAdjKeyWord` on `(pkA₁Word, pkA₂Word)` and canonical VES framing/`G₀` membership of
`vesWord` via `isValidVES`, returning `none` on invalid inputs and
`some (encWordPair (ω + r' • pkA₁, μ + r' • g₀))` for a fresh nonzero blinding scalar
`r' ← P.G₀.sampleNonzeroExp n d` on valid inputs. -/
@[expose] noncomputable def vesReRandWord (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (pkA₁Word pkA₂Word vesWord : List Bool) : ProbComp (Option (List Bool)) := do
  if isValidAdjKeyWord P d pkA₁Word pkA₂Word &&
      isValidVES P.toDecodablePairingGroupFamily d vesWord then
    let r' ← P.G₀.sampleNonzeroExp n d
    let p := vesPairDecoder.decode vesWord
    let ω' := P.G₀.add (d, p.1, P.G₀.smul (d, r', pkA₁Word))
    let μ' := P.G₀.add (d, p.2, P.G₀.smul (d, r', P.G₀.encode d (P.G₀.generator d)))
    return some (encWordPair (ω', μ'))
  else
    return none

/-- `vesReRandWord` is uniform strict PPT. -/
theorem isPPTOn_vesReRandWord (P : BiDecodablePairingGroupFamily) :
    IsPPTOn (encVESReRandInput P.toPairingGroupFamily) (encOption encBits)
      (fun x => vesReRandWord P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  realize_ppt [vesReRandWord]

/-- Unchecked raw word-level VES extraction: given adjudicator secret key word `skAWord` and VES
word `vesWord`, computes `ω - skA • μ = ω + (q - skA % q) • μ` without checking `isValidVES` or
`vesVerifyWord`. Only guaranteed to return a canonical `G₀` element word on canonical inputs;
callers performing scheme adjudication must use `vesAdjudicateWord`. -/
@[expose] def vesExtractRawWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (skAWord vesWord : List Bool) : List Bool :=
  let p := vesPairDecoder.decode vesWord
  let q := P.G₀.order d
  P.G₀.add (d, p.1, P.G₀.smul (d, q - ofBits skAWord % q, p.2))

/-- `vesExtractRawWord` is computable in polynomial time. -/
theorem computableInPolyTime_vesExtractRawWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool =>
        vesExtractRawWord P x.1 x.2.1 x.2.2)
      (encDescBitsPair P.G₀.encDesc) encBits := by
  realize_ppt [vesExtractRawWord]

/-- On canonical inputs, `vesExtractRawWord` equals the encoded algebraic adjudication
`adjudicate skA v`. -/
theorem vesExtractRawWord_encodeVES (P : PairingGroupFamily) (d : P.G₀.Desc)
    (skA : ZMod (P.G₀.order d)) (v : VES (P.G₀.Carrier d)) :
    vesExtractRawWord P d (P.G₀.encScalar d skA) (encodeVES P d v) =
      P.G₀.encode d (adjudicate skA v) := by
  simp only [vesExtractRawWord, encodeVES, vesPairDecoder, Decoder.decode_enc, P.G₀.smul_encode,
    ZMod.natCast_sub_mod_eq_neg, ofBits_encScalar_cast P.G₀ d skA, neg_smul, P.G₀.add_encode,
    ← sub_eq_add_neg, adjudicate]

/-- Checked word-level adjudication over a `BiDecodablePairingGroupFamily`: validates that `skAWord`
is a canonical nonzero scalar matching both adjudicator public-key components (`skA • g₀ = pkA₁Word`
and `skA • g₁ = pkA₂Word`), validates `(pkSWord, pkA₁Word, pkA₂Word, hWord, vesWord)` via
`vesVerifyWord` (enforcing canonical subgroup membership, non-identity, cross-group adjudicator key
consistency, canonical VES framing, and the pairing equation), and extracts `ω - skA • μ` via
`vesExtractRawWord`, returning `none` whenever any check fails. -/
@[expose] def vesAdjudicateWord (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkSWord pkA₁Word pkA₂Word skAWord hWord vesWord : List Bool) : Option (List Bool) :=
  if P.G₀.isScalarWord d skAWord && (skAWord != []) &&
      decide (P.G₀.smul (d, ofBits skAWord, P.G₀.encode d (P.G₀.generator d)) = pkA₁Word) &&
      decide (P.G₁.smul (d, ofBits skAWord, P.G₁.encode d (P.G₁.generator d)) = pkA₂Word) &&
      vesVerifyWord P d pkSWord pkA₁Word pkA₂Word hWord vesWord then
    some (vesExtractRawWord P.toPairingGroupFamily d skAWord vesWord)
  else
    none

/-- `vesAdjudicateWord` is computable in polynomial time. -/
theorem computableInPolyTime_vesAdjudicateWord (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun x : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool =>
        vesAdjudicateWord P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
      (encVESAdjudicateInput P.toPairingGroupFamily) (encOption encBits) := by
  have _ := computableInPolyTime_vesVerifyWord P
  have _ := computableInPolyTime_vesExtractRawWord P.toPairingGroupFamily
  realize_ppt [vesAdjudicateWord, bne]

/-- Checked `vesAdjudicateWord` rejects with `none` whenever `vesVerifyWord` returns `false`. -/
theorem vesAdjudicateWord_eq_none_of_verify_eq_false (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {pkSWord pkA₁Word pkA₂Word skAWord hWord vesWord : List Bool}
    (hver : vesVerifyWord P d pkSWord pkA₁Word pkA₂Word hWord vesWord = false) :
    vesAdjudicateWord P d pkSWord pkA₁Word pkA₂Word skAWord hWord vesWord = none := by
  simp only [vesAdjudicateWord, hver, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-! ### Verification equivalence, completeness, soundness, uniqueness, and hiding -/

/-- Raw word-level characterization of `vesVerifyWord`: verification accepts arbitrary bit strings
`(pkSWord, pkA₁Word, pkA₂Word, hWord, vesWord)` iff they are canonical encodings of group elements
`pkS ∈ G₁ \ {0}`, a consistent adjudicator pair `(pkA₁, pkA₂) ∈ (G₀ \ {0}) × (G₁ \ {0})`,
`h ∈ G₀ \ {0}`, and `v : VES G₀` satisfying `Params.verifyVES`. -/
theorem vesVerifyWord_eq_true_iff (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkSWord pkA₁Word pkA₂Word hWord vesWord : List Bool) :
    vesVerifyWord P d pkSWord pkA₁Word pkA₂Word hWord vesWord = true ↔
      ∃ (pkS : P.G₁.Carrier d) (pkA₁ : P.G₀.Carrier d) (pkA₂ : P.G₁.Carrier d)
        (h : P.G₀.Carrier d) (v : VES (P.G₀.Carrier d)),
        pkS ≠ 0 ∧ pkA₁ ≠ 0 ∧ pkA₂ ≠ 0 ∧ h ≠ 0 ∧
        pkSWord = P.G₁.encode d pkS ∧
        pkA₁Word = P.G₀.encode d pkA₁ ∧
        pkA₂Word = P.G₁.encode d pkA₂ ∧
        hWord = P.G₀.encode d h ∧
        vesWord = encodeVES P.toPairingGroupFamily d v ∧
        (toParams P.toPairingGroupFamily d).AdjudicatorKeyValid pkA₁ pkA₂ ∧
        (toParams P.toPairingGroupFamily d).verifyVES pkS pkA₂ h v := by
  simp only [vesVerifyWord, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
    isValidAdjKeyWord_eq_true_iff, isValidVES_eq_isSome_decodeVES]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hpkSElem, hpkSNe⟩, ⟨pkA₁, pkA₂, hpkA₁Ne, hpkA₂Ne, rfl, rfl, hkey⟩⟩,
        hhElem⟩, hhNe⟩, hvesSome⟩, hpair⟩
    obtain ⟨pkS, -, hpkS⟩ := P.G₁Dec.exists_decode_eq_some_of_isElem hpkSElem
    obtain ⟨h, -, hh⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem hhElem
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hvesSome
    have hves := encodeVES_eq_of_decodeVES_eq_some P.toDecodablePairingGroupFamily hv
    change P.G₁.Carrier d at pkS
    change P.G₀.Carrier d at h
    change P.G₁.encode d pkS = pkSWord at hpkS
    change P.G₀.encode d h = hWord at hh
    rw [← hpkS, (P.G₁.encode_injective d).ne_iff] at hpkSNe
    rw [← hh, (P.G₀.encode_injective d).ne_iff] at hhNe
    rw [hves, ← hpkS, ← hh, encodeVES, vesPairDecoder, Decoder.decode_enc,
      P.pairEncoded_encode, P.pairEncoded_encode, P.pairEncoded_encode, P.GT.add_encode,
      (P.GT.encode_injective d).eq_iff] at hpair
    exact ⟨pkS, pkA₁, pkA₂, h, v, hpkSNe, hpkA₁Ne, hpkA₂Ne, hhNe, hpkS.symm, rfl, rfl, hh.symm,
      hves, hkey, hpair⟩
  · rintro ⟨pkS, pkA₁, pkA₂, h, v, hpkSNe, hpkA₁Ne, hpkA₂Ne, hhNe, rfl, rfl, rfl, rfl, rfl,
      hkey, hver⟩
    refine ⟨⟨⟨⟨⟨⟨P.G₁Dec.isElem_encode d pkS, (P.G₁.encode_injective d).ne hpkSNe⟩,
      ⟨pkA₁, pkA₂, hpkA₁Ne, hpkA₂Ne, rfl, rfl, hkey⟩⟩, P.toDecodableG₀.isElem_encode d h⟩,
      (P.G₀.encode_injective d).ne hhNe⟩, by simp [decodeVES_encodeVES]⟩, ?_⟩
    rw [encodeVES, vesPairDecoder, Decoder.decode_enc, P.pairEncoded_encode,
      P.pairEncoded_encode, P.pairEncoded_encode, P.GT.add_encode]
    exact congrArg (P.GT.encode d) hver

/-- Word-level VES verification holds on canonical `(pkS, pkA₁, pkA₂, h)` iff `pkS ≠ 0`, `pkA₁ ≠ 0`,
`pkA₂ ≠ 0`, `h ≠ 0`, `AdjudicatorKeyValid pkA₁ pkA₂`, and `vesWord` is the canonical encoding of a
typed VES satisfying `Params.verifyVES`. -/
theorem vesVerifyWord_iff_verifyVES (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkS : P.G₁.Carrier d) (pkA₁ : P.G₀.Carrier d) (pkA₂ : P.G₁.Carrier d)
    (h : P.G₀.Carrier d) (vesWord : List Bool) :
    vesVerifyWord P d (P.G₁.encode d pkS) (P.G₀.encode d pkA₁) (P.G₁.encode d pkA₂)
        (P.G₀.encode d h) vesWord = true ↔
      pkS ≠ 0 ∧ pkA₁ ≠ 0 ∧ pkA₂ ≠ 0 ∧ h ≠ 0 ∧
      (toParams P.toPairingGroupFamily d).AdjudicatorKeyValid pkA₁ pkA₂ ∧
      ∃ v : VES (P.G₀.Carrier d), vesWord = encodeVES P.toPairingGroupFamily d v ∧
        (toParams P.toPairingGroupFamily d).verifyVES pkS pkA₂ h v := by
  rw [vesVerifyWord_eq_true_iff]
  constructor
  · rintro ⟨pkS', pkA₁', pkA₂', h', v, hpkSNe, hpkA₁Ne, hpkA₂Ne, hhNe, hpkS, hpkA₁, hpkA₂, hh,
      hves, hkey, hver⟩
    cases P.G₁.encode_injective d hpkS
    cases P.G₀.encode_injective d hpkA₁
    cases P.G₁.encode_injective d hpkA₂
    cases P.G₀.encode_injective d hh
    exact ⟨hpkSNe, hpkA₁Ne, hpkA₂Ne, hhNe, hkey, v, hves, hver⟩
  · rintro ⟨hpkSNe, hpkA₁Ne, hpkA₂Ne, hhNe, hkey, v, hves, hver⟩
    exact ⟨pkS, pkA₁, pkA₂, h, v, hpkSNe, hpkA₁Ne, hpkA₂Ne, hhNe, rfl, rfl, rfl, rfl, hves,
      hkey, hver⟩

/-- Because `vesVerifyWord` requires non-identity `(pkS, pkA₁, pkA₂, h)`, the all-zero VES `⟨0, 0⟩`
is unconditionally rejected for every `(pkSWord, pkA₁Word, pkA₂Word, hWord)`. -/
theorem vesVerifyWord_zero_ves_eq_false (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkSWord pkA₁Word pkA₂Word hWord : List Bool) :
    vesVerifyWord P d pkSWord pkA₁Word pkA₂Word hWord
      (encodeVES P.toPairingGroupFamily d (⟨0, 0⟩ : VES (P.G₀.Carrier d))) = false := by
  rw [Bool.eq_false_iff, ne_eq, vesVerifyWord_eq_true_iff]
  rintro ⟨pkS, pkA₁, pkA₂, h, v, hpkSNe, -, -, hhNe, -, -, -, -, hvesEq, -, hver⟩
  have hv : v = ⟨0, 0⟩ := by
    have hdec := congrArg (decodeVES P.toDecodablePairingGroupFamily d) hvesEq
    simp only [decodeVES_encodeVES, Option.some.injEq] at hdec
    exact hdec.symm
  subst hv
  obtain ⟨α, hαEq⟩ := P.G₁.toFamily.smul_generator_surjective d pkS
  change ZMod (P.G₀.order d) at α
  change α • P.G₁.generator d = pkS at hαEq
  subst hαEq
  have hα : α ≠ 0 := fun h0 => hpkSNe (by simp only [h0, zero_smul])
  have hpair0 : P.pair d h (α • P.G₁.generator d) = 0 := by
    simpa only [Params.verifyVES, toParams, map_zero, LinearMap.zero_apply, add_zero]
      using hver.symm
  rw [map_smul, ← LinearMap.map_smul₂] at hpair0
  have hαh : α • h = 0 := P.pair_right_generator_injective d (by simpa only [map_zero,
    LinearMap.zero_apply] using hpair0)
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  exact (smul_eq_zero.mp hαh).elim hα hhNe

/-- Output law of `vesCreateWord` on canonical valid inputs. -/
theorem eval_vesCreateWord_eq (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {skS : ZMod (P.G₀.order d)} {pkA₁ h : P.G₀.Carrier d} {pkA₂ : P.G₁.Carrier d}
    (hskS : skS ≠ 0) (hpkA₁ : pkA₁ ≠ 0) (hh : h ≠ 0)
    (hkey : (toParams P.toPairingGroupFamily d).AdjudicatorKeyValid pkA₁ pkA₂) :
    ProbComp.eval (vesCreateWord P n d (P.G₁.toFamily.encScalar d skS)
        (P.G₀.encode d pkA₁) (P.G₁.encode d pkA₂) (P.G₀.encode d h)) =
      ((ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))).map
        fun r => some (encodeVES P.toPairingGroupFamily d
          ((toParams P.toPairingGroupFamily d).createVES skS pkA₁ h r)) := by
  have hskValid : (P.G₀.isScalarWord d (P.G₁.toFamily.encScalar d skS) &&
      (P.G₁.toFamily.encScalar d skS != [])) = true :=
    (isNonzeroScalarWord_iff P.G₀ d _).mpr ⟨skS, hskS, rfl⟩
  have hadjValid : isValidAdjKeyWord P d (P.G₀.encode d pkA₁) (P.G₁.encode d pkA₂) = true :=
    (isValidAdjKeyWord_eq_true_iff P d _ _).mpr
      ⟨pkA₁, pkA₂, hpkA₁, pkA₂_ne_zero_of_adjudicatorKeyValid hpkA₁ hkey, rfl, rfl, hkey⟩
  have hhElem : P.isElem₀ (d, P.G₀.encode d h) = true := P.toDecodableG₀.isElem_encode d h
  have hhNe : (P.G₀.encode d h != P.G₀.encode d 0) = true :=
    bne_iff_ne.mpr ((P.G₀.encode_injective d).ne hh)
  rw [vesCreateWord, hskValid, hadjValid, hhElem, hhNe]
  simp only [Bool.and_self, ↓reduceIte]
  rw [ProbComp.eval_bind, PMF.map_comp, ← PMF.bind_pure_comp]
  congr 1 with r : 1
  simp only [ProbComp.eval_pure, Function.comp_apply, P.G₀.smul_encode, P.G₀.add_encode,
    ofBits_encScalar_cast P.G₁.toFamily d skS, encodeVES, Params.createVES, toParams]

/-- `vesCreateWord` fails closed with `PMF.pure none` whenever `skSWord` is zero/non-canonical,
`(pkA₁Word, pkA₂Word)` fails `isValidAdjKeyWord`, or `hWord` is identity/non-canonical. -/
theorem eval_vesCreateWord_of_invalid (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {skSWord pkA₁Word pkA₂Word hWord : List Bool}
    (hinv : (P.G₀.isScalarWord d skSWord && (skSWord != []) &&
      isValidAdjKeyWord P d pkA₁Word pkA₂Word &&
      P.isElem₀ (d, hWord) && (hWord != P.G₀.encode d 0)) = false) :
    ProbComp.eval (vesCreateWord P n d skSWord pkA₁Word pkA₂Word hWord) = PMF.pure none := by
  simp only [vesCreateWord, hinv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

/-- Every ciphertext in the support of `vesCreateWord` on valid inputs is `some vesWord` with a
nonzero blinding scalar `r ≠ 0`, so its blinding component `μ = r • g₀` is nonzero and its masked
component `ω` never exposes the unblinded BLS signature `skS • h`. -/
theorem mem_support_vesCreateWord (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {skS : ZMod (P.G₀.order d)} {pkA₁ h : P.G₀.Carrier d} {pkA₂ : P.G₁.Carrier d}
    (hskS : skS ≠ 0) (hpkA₁ : pkA₁ ≠ 0) (hh : h ≠ 0)
    (hkey : (toParams P.toPairingGroupFamily d).AdjudicatorKeyValid pkA₁ pkA₂)
    {out : Option (List Bool)}
    (hmem : out ∈ (ProbComp.eval (vesCreateWord P n d (P.G₁.toFamily.encScalar d skS)
      (P.G₀.encode d pkA₁) (P.G₁.encode d pkA₂) (P.G₀.encode d h))).support) :
    ∃ r : ZMod (P.G₀.order d), r ≠ 0 ∧
      out = some (encodeVES P.toPairingGroupFamily d
        ((toParams P.toPairingGroupFamily d).createVES skS pkA₁ h r)) ∧
      ((toParams P.toPairingGroupFamily d).createVES skS pkA₁ h r).mu ≠ 0 ∧
      ((toParams P.toPairingGroupFamily d).createVES skS pkA₁ h r).omega ≠ skS • h := by
  rw [eval_vesCreateWord_eq P n d hskS hpkA₁ hh hkey, PMF.mem_support_map_iff] at hmem
  obtain ⟨r, hrMem, rfl⟩ := hmem
  rw [PMF.mem_support_map_iff] at hrMem
  obtain ⟨rN, hrNMem, rfl⟩ := hrMem
  have hr : (rN : ZMod (P.G₀.order d)) ≠ 0 :=
    P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hrNMem
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  refine ⟨(rN : ZMod (P.G₀.order d)), hr, rfl, ?_, ?_⟩
  · simp only [Params.createVES, toParams, ne_eq, smul_eq_zero, not_or]
    exact ⟨hr, P.G₀.generator_ne_zero d⟩
  · simp only [Params.createVES, ne_eq, add_eq_left, smul_eq_zero, not_or]
    exact ⟨hr, hpkA₁⟩

/-- Word-level completeness: every output in the support of `vesCreateWord` on valid nonzero keys
and digest is `some vesWord` passing `vesVerifyWord`. -/
theorem vesVerifyWord_vesCreateWord (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {skS : ZMod (P.G₀.order d)} {pkA₁ h : P.G₀.Carrier d} {pkA₂ : P.G₁.Carrier d}
    (hskS : skS ≠ 0) (hpkA₁ : pkA₁ ≠ 0) (hh : h ≠ 0)
    (hkey : (toParams P.toPairingGroupFamily d).AdjudicatorKeyValid pkA₁ pkA₂)
    {out : Option (List Bool)}
    (hmem : out ∈ (ProbComp.eval (vesCreateWord P n d (P.G₁.toFamily.encScalar d skS)
      (P.G₀.encode d pkA₁) (P.G₁.encode d pkA₂) (P.G₀.encode d h))).support) :
    ∃ vesWord, out = some vesWord ∧
      vesVerifyWord P d (P.G₁.encode d (skS • P.G₁.generator d)) (P.G₀.encode d pkA₁)
        (P.G₁.encode d pkA₂) (P.G₀.encode d h) vesWord = true := by
  rw [eval_vesCreateWord_eq P n d hskS hpkA₁ hh hkey, PMF.mem_support_map_iff] at hmem
  obtain ⟨r, -, rfl⟩ := hmem
  have hpkS : skS • P.G₁.generator d ≠ 0 := by
    intro h0
    exact hskS (P.G₁.toFamily.smul_generator_injective d (by simpa only [zero_smul] using h0))
  refine ⟨_, rfl, (vesVerifyWord_iff_verifyVES P d _ _ _ _ _).mpr
    ⟨hpkS, hpkA₁, pkA₂_ne_zero_of_adjudicatorKeyValid hpkA₁ hkey, hh, hkey, _, rfl,
      (toParams P.toPairingGroupFamily d).verifyVES_createVES hkey⟩⟩

private theorem vesAdjudicateWord_canonical_cond (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {skA : ZMod (P.G₀.order d)} (hskA : skA ≠ 0) :
    (P.G₀.isScalarWord d (P.G₀.encScalar d skA) && (P.G₀.encScalar d skA != []) &&
      decide (P.G₀.smul (d, ofBits (P.G₀.encScalar d skA), P.G₀.encode d (P.G₀.generator d)) =
        P.G₀.encode d (skA • P.G₀.generator d)) &&
      decide (P.G₁.smul (d, ofBits (P.G₀.encScalar d skA), P.G₁.encode d (P.G₁.generator d)) =
        P.G₁.encode d (skA • P.G₁.generator d))) = true := by
  have hskValid : (P.G₀.isScalarWord d (P.G₀.encScalar d skA) &&
      (P.G₀.encScalar d skA != [])) = true :=
    (isNonzeroScalarWord_iff P.G₀ d _).mpr ⟨skA, hskA, rfl⟩
  simp only [hskValid, Bool.true_and, P.G₀.smul_encode, P.G₁.smul_encode,
    ofBits_encScalar_cast P.G₀ d skA, decide_true]

/-- Full keygen-to-adjudication completeness: every signer key pair from `vesSignerKeyGenWord`,
every adjudicator key tuple from `vesAdjKeyGenWord`, every nonzero digest `h ≠ 0`, and every output
in the support of `vesCreateWord` is `some vesWord` passing `vesVerifyWord` and adjudicating via
`vesAdjudicateWord` to `some (P.G₀.encode d (skS • h))`. -/
theorem vesVerifyWord_vesCreateWord_of_keyGen (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) {pkS skSWord pkA₁ pkA₂ skAWord : List Bool} {out : Option (List Bool)}
    {h : P.G₀.Carrier d}
    (hS : (pkS, skSWord) ∈ (ProbComp.eval (vesSignerKeyGenWord P.toPairingGroupFamily n d)).support)
    (hA : ((pkA₁, pkA₂), skAWord) ∈
      (ProbComp.eval (vesAdjKeyGenWord P.toPairingGroupFamily n d)).support)
    (hh : h ≠ 0)
    (hves : out ∈ (ProbComp.eval (vesCreateWord P n d skSWord pkA₁ pkA₂
      (P.G₀.encode d h))).support) :
    ∃ vesWord, out = some vesWord ∧
      vesVerifyWord P d pkS pkA₁ pkA₂ (P.G₀.encode d h) vesWord = true ∧
      vesAdjudicateWord P d pkS pkA₁ pkA₂ skAWord (P.G₀.encode d h) vesWord =
        some (P.G₀.smul (d, ofBits skSWord, P.G₀.encode d h)) := by
  obtain ⟨skS, hskS, rfl, rfl, -⟩ := mem_support_vesSignerKeyGenWord P.toPairingGroupFamily n d hS
  obtain ⟨skA, hskA, rfl, rfl, rfl, -, -⟩ :=
    mem_support_vesAdjKeyGenWord P.toPairingGroupFamily n d hA
  have hpkA₁ : skA • P.G₀.generator d ≠ 0 := fun h0 =>
    hskA (P.G₀.smul_generator_injective d (by simpa only [zero_smul] using h0))
  obtain ⟨vesWord, rfl, hver⟩ :=
    vesVerifyWord_vesCreateWord P n d (pkA₂ := skA • P.G₁.generator d) hskS hpkA₁ hh
      ((toParams P.toPairingGroupFamily d).adjudicatorKeyValid_of_sk skA) hves
  refine ⟨vesWord, rfl, hver, ?_⟩
  obtain ⟨-, -, -, -, -, v, rfl, hv⟩ := (vesVerifyWord_iff_verifyVES P d _ _ _ h vesWord).mp hver
  rw [vesAdjudicateWord, vesAdjudicateWord_canonical_cond P d hskA, hver]
  simp only [Bool.and_self, ↓reduceIte, vesExtractRawWord_encodeVES,
    (toParams P.toPairingGroupFamily d).adjudicate_eq_sign_of_verifyVES
      (leftNondegenerate_toParams P.toPairingGroupFamily d) hv, P.G₀.smul_encode,
    ofBits_encScalar_cast P.G₁.toFamily d skS]

/-- Output law of `vesReRandWord` on a canonical valid adjudicator key pair `(pkA₁, pkA₂)` and
canonical VES pair `v`. -/
theorem eval_vesReRandWord_encodeVES (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pkA₁ : P.G₀.Carrier d} {pkA₂ : P.G₁.Carrier d}
    (hpkA₁ : pkA₁ ≠ 0)
    (hkey : (toParams P.toPairingGroupFamily d).AdjudicatorKeyValid pkA₁ pkA₂)
    (v : VES (P.G₀.Carrier d)) :
    ProbComp.eval (vesReRandWord P n d (P.G₀.encode d pkA₁) (P.G₁.encode d pkA₂)
        (encodeVES P.toPairingGroupFamily d v)) =
      ((ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))).map
        fun r' => some (encodeVES P.toPairingGroupFamily d
          ((toParams P.toPairingGroupFamily d).reRand pkA₁ r' v)) := by
  have hadj : isValidAdjKeyWord P d (P.G₀.encode d pkA₁) (P.G₁.encode d pkA₂) = true :=
    (isValidAdjKeyWord_eq_true_iff P d _ _).mpr
      ⟨pkA₁, pkA₂, hpkA₁, pkA₂_ne_zero_of_adjudicatorKeyValid hpkA₁ hkey, rfl, rfl, hkey⟩
  rw [vesReRandWord, hadj, isValidVES_encodeVES]
  simp only [Bool.and_self, ↓reduceIte]
  rw [ProbComp.eval_bind, PMF.map_comp, ← PMF.bind_pure_comp]
  congr 1 with r' : 1
  simp only [ProbComp.eval_pure, Function.comp_apply, encodeVES, vesPairDecoder, Decoder.decode_enc,
    P.G₀.smul_encode, P.G₀.add_encode, Params.reRand, toParams]

/-- `vesReRandWord` returns `PMF.pure none` whenever `(pkA₁Word, pkA₂Word)` fails
`isValidAdjKeyWord` or `vesWord` fails `isValidVES`. -/
theorem eval_vesReRandWord_of_invalid (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pkA₁Word pkA₂Word vesWord : List Bool}
    (hinv : (isValidAdjKeyWord P d pkA₁Word pkA₂Word &&
      isValidVES P.toDecodablePairingGroupFamily d vesWord) = false) :
    ProbComp.eval (vesReRandWord P n d pkA₁Word pkA₂Word vesWord) = PMF.pure none := by
  simp only [vesReRandWord, hinv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

/-- Word-level public re-randomization on valid inputs always returns `some vesWord'` strictly
distinct from `vesWord` (avoiding linkable `r' = 0` no-ops) and preserves `vesVerifyWord`. -/
theorem vesVerifyWord_vesReRandWord (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pkS pkA₂ : P.G₁.Carrier d} {pkA₁ h : P.G₀.Carrier d} {vesWord : List Bool}
    {out : Option (List Bool)}
    (hver : vesVerifyWord P d (P.G₁.encode d pkS) (P.G₀.encode d pkA₁) (P.G₁.encode d pkA₂)
      (P.G₀.encode d h) vesWord = true)
    (hmem : out ∈ (ProbComp.eval (vesReRandWord P n d (P.G₀.encode d pkA₁) (P.G₁.encode d pkA₂)
      vesWord)).support) :
    ∃ vesWord', out = some vesWord' ∧ vesWord' ≠ vesWord ∧
      vesVerifyWord P d (P.G₁.encode d pkS) (P.G₀.encode d pkA₁) (P.G₁.encode d pkA₂)
        (P.G₀.encode d h) vesWord' = true := by
  obtain ⟨hpkS, hpkA₁, hpkA₂, hh, hkey, v, rfl, hv⟩ :=
    (vesVerifyWord_iff_verifyVES P d pkS pkA₁ pkA₂ h vesWord).mp hver
  rw [eval_vesReRandWord_encodeVES P n d hpkA₁ hkey, PMF.mem_support_map_iff] at hmem
  obtain ⟨r', hr'Mem, rfl⟩ := hmem
  rw [PMF.mem_support_map_iff] at hr'Mem
  obtain ⟨r'N, hr'NMem, rfl⟩ := hr'Mem
  have hr' : (r'N : ZMod (P.G₀.order d)) ≠ 0 :=
    P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hr'NMem
  refine ⟨_, rfl, ?_, (vesVerifyWord_iff_verifyVES P d pkS pkA₁ pkA₂ h _).mpr
    ⟨hpkS, hpkA₁, hpkA₂, hh, hkey, _, rfl,
      (toParams P.toPairingGroupFamily d).verifyVES_reRand hkey hv⟩⟩
  intro heq
  have hdec := congrArg (decodeVES P.toDecodablePairingGroupFamily d) heq
  simp only [decodeVES_encodeVES, Option.some.injEq] at hdec
  have hmu := congrArg VES.mu hdec
  simp only [Params.reRand, toParams, add_eq_left] at hmu
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  exact (smul_eq_zero.mp hmu).elim hr' (P.G₀.generator_ne_zero d)

/-- Word-level public re-randomization leaves checked `vesAdjudicateWord` invariant on valid
ciphertexts. -/
theorem vesAdjudicateWord_vesReRandWord (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pkS : P.G₁.Carrier d} (skA : ZMod (P.G₀.order d)) {h : P.G₀.Carrier d} {vesWord : List Bool}
    {out : Option (List Bool)}
    (hver : vesVerifyWord P d (P.G₁.encode d pkS) (P.G₀.encode d (skA • P.G₀.generator d))
      (P.G₁.encode d (skA • P.G₁.generator d)) (P.G₀.encode d h) vesWord = true)
    (hmem : out ∈ (ProbComp.eval (vesReRandWord P n d (P.G₀.encode d (skA • P.G₀.generator d))
      (P.G₁.encode d (skA • P.G₁.generator d)) vesWord)).support) :
    ∃ vesWord', out = some vesWord' ∧
      vesAdjudicateWord P d (P.G₁.encode d pkS) (P.G₀.encode d (skA • P.G₀.generator d))
        (P.G₁.encode d (skA • P.G₁.generator d)) (P.G₀.encScalar d skA)
        (P.G₀.encode d h) vesWord' =
      vesAdjudicateWord P d (P.G₁.encode d pkS) (P.G₀.encode d (skA • P.G₀.generator d))
        (P.G₁.encode d (skA • P.G₁.generator d)) (P.G₀.encScalar d skA)
        (P.G₀.encode d h) vesWord := by
  obtain ⟨-, hpkA₁, hpkA₂, -, hkey, v, rfl, -⟩ :=
    (vesVerifyWord_iff_verifyVES P d pkS _ _ h vesWord).mp hver
  have hskA : skA ≠ 0 := fun h0 => hpkA₂ (by simp only [h0, zero_smul])
  obtain ⟨vesWord', hout, -, hver'⟩ := vesVerifyWord_vesReRandWord P n d hver hmem
  rw [eval_vesReRandWord_encodeVES P n d hpkA₁ hkey, PMF.mem_support_map_iff] at hmem
  obtain ⟨r', -, hr'Eq⟩ := hmem
  have hvesEq : vesWord' = encodeVES P.toPairingGroupFamily d
      ((toParams P.toPairingGroupFamily d).reRand (skA • P.G₀.generator d) r' v) :=
    Option.some.inj (hout.symm.trans hr'Eq.symm)
  refine ⟨vesWord', hout, ?_⟩
  have hcond := vesAdjudicateWord_canonical_cond P d hskA
  rw [vesAdjudicateWord, hcond, hver', vesAdjudicateWord, hcond, hver]
  simp only [Bool.and_self, ↓reduceIte, hvesEq, vesExtractRawWord_encodeVES]
  exact congrArg (some ∘ P.G₀.encode d)
    (adjudicate_reRand (toParams P.toPairingGroupFamily d) skA r' v)

/-- Universal word-level raw extraction soundness: on any valid word VES, `vesExtractRawWord`
yields a canonically encoded word BLS signature passing the native BLS verification check. -/
theorem blsVerify_vesExtractRawWord_of_vesVerifyWord (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {pkS : P.G₁.Carrier d} {skA : ZMod (P.G₀.order d)} {h : P.G₀.Carrier d}
    {vesWord : List Bool}
    (hver : vesVerifyWord P d (P.G₁.encode d pkS) (P.G₀.encode d (skA • P.G₀.generator d))
      (P.G₁.encode d (skA • P.G₁.generator d)) (P.G₀.encode d h) vesWord = true) :
    let sigWord := vesExtractRawWord P.toPairingGroupFamily d (P.G₀.encScalar d skA) vesWord
    P.isElem₀ (d, sigWord) = true ∧
      P.pairEncoded (d, P.G₀.encode d h, P.G₁.encode d pkS) =
        P.pairEncoded (d, sigWord, P.G₁.encode d (P.G₁.generator d)) := by
  obtain ⟨-, -, -, -, -, v, rfl, hv⟩ := (vesVerifyWord_iff_verifyVES P d pkS _ _ h vesWord).mp hver
  dsimp only
  rw [vesExtractRawWord_encodeVES]
  refine ⟨DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d _, ?_⟩
  rw [P.pairEncoded_encode, P.pairEncoded_encode]
  exact congrArg (P.GT.encode d)
    ((toParams P.toPairingGroupFamily d).verifyBLS_adjudicate_of_verifyVES hv).symm

/-- Universal raw-word adjudication soundness: whenever `vesAdjudicateWord` returns `some sigWord`
on arbitrary input bit strings (including adversarially crafted keys, secret-key words, or VES
words), `sigWord` is a canonically encoded `G₀` word passing native BLS verification against
`(pkSWord, hWord)`. -/
theorem blsVerify_vesAdjudicateWord_of_eq_some (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {pkSWord pkA₁Word pkA₂Word skAWord hWord vesWord sigWord : List Bool}
    (hadj : vesAdjudicateWord P d pkSWord pkA₁Word pkA₂Word skAWord hWord vesWord = some sigWord) :
    P.isElem₀ (d, sigWord) = true ∧
      P.pairEncoded (d, hWord, pkSWord) =
        P.pairEncoded (d, sigWord, P.G₁.encode d (P.G₁.generator d)) := by
  unfold vesAdjudicateWord at hadj
  split_ifs at hadj with hc
  simp only [Option.some.injEq] at hadj
  subst hadj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hsk, hpkA₁⟩, hpkA₂⟩, hver⟩ := hc
  obtain ⟨skA, -, rfl⟩ := (isNonzeroScalarWord_iff P.G₀ d skAWord).mp
    (by simpa only [Bool.and_eq_true] using hsk)
  rw [P.G₀.smul_encode, ofBits_encScalar_cast P.G₀ d skA] at hpkA₁
  rw [P.G₁.smul_encode, ofBits_encScalar_cast P.G₀ d skA] at hpkA₂
  subst hpkA₁ hpkA₂
  obtain ⟨pkS, -, -, h, -, -, -, -, -, rfl, -, -, rfl, -, -, -⟩ :=
    (vesVerifyWord_eq_true_iff P d _ _ _ _ _).mp hver
  exact blsVerify_vesExtractRawWord_of_vesVerifyWord P d hver

/-- Universal word-level adjudication soundness: checked `vesAdjudicateWord` on any valid word VES
(even adversarially crafted) returns `some sigWord` where `sigWord` is a canonically encoded word
BLS signature passing the native BLS verification check. -/
theorem blsVerify_vesAdjudicateWord_of_vesVerifyWord (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {pkS : P.G₁.Carrier d} {skA : ZMod (P.G₀.order d)} {h : P.G₀.Carrier d}
    {vesWord : List Bool}
    (hver : vesVerifyWord P d (P.G₁.encode d pkS) (P.G₀.encode d (skA • P.G₀.generator d))
      (P.G₁.encode d (skA • P.G₁.generator d)) (P.G₀.encode d h) vesWord = true) :
    ∃ sigWord,
      vesAdjudicateWord P d (P.G₁.encode d pkS) (P.G₀.encode d (skA • P.G₀.generator d))
        (P.G₁.encode d (skA • P.G₁.generator d)) (P.G₀.encScalar d skA)
        (P.G₀.encode d h) vesWord = some sigWord ∧
      P.isElem₀ (d, sigWord) = true ∧
      P.pairEncoded (d, P.G₀.encode d h, P.G₁.encode d pkS) =
        P.pairEncoded (d, sigWord, P.G₁.encode d (P.G₁.generator d)) := by
  obtain ⟨-, -, hpkA₂, -, -, -, -, -⟩ := (vesVerifyWord_iff_verifyVES P d pkS _ _ h vesWord).mp hver
  have hskA : skA ≠ 0 := fun h0 => hpkA₂ (by simp only [h0, zero_smul])
  obtain ⟨helem, hpair⟩ := blsVerify_vesExtractRawWord_of_vesVerifyWord P d hver
  exact ⟨vesExtractRawWord P.toPairingGroupFamily d (P.G₀.encScalar d skA) vesWord,
    by simp only [vesAdjudicateWord, vesAdjudicateWord_canonical_cond P d hskA, hver, Bool.and_self,
      ↓reduceIte], helem, hpair⟩

/-- Word-level adjudication uniqueness: checked `vesAdjudicateWord` on any valid word VES under
`(skS • g₁, skA • g₀, skA • g₁)` recovers `some (P.G₀.encode d (skS • h))`. -/
theorem vesAdjudicateWord_eq_blsSign_of_vesVerifyWord (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {skS skA : ZMod (P.G₀.order d)} {h : P.G₀.Carrier d} {vesWord : List Bool}
    (hver : vesVerifyWord P d (P.G₁.encode d (skS • P.G₁.generator d))
      (P.G₀.encode d (skA • P.G₀.generator d)) (P.G₁.encode d (skA • P.G₁.generator d))
      (P.G₀.encode d h) vesWord = true) :
    vesAdjudicateWord P d (P.G₁.encode d (skS • P.G₁.generator d))
      (P.G₀.encode d (skA • P.G₀.generator d)) (P.G₁.encode d (skA • P.G₁.generator d))
      (P.G₀.encScalar d skA) (P.G₀.encode d h) vesWord =
      some (P.G₀.encode d (skS • h)) := by
  obtain ⟨-, -, hpkA₂, -, -, v, rfl, hv⟩ :=
    (vesVerifyWord_iff_verifyVES P d _ _ _ h vesWord).mp hver
  have hskA : skA ≠ 0 := fun h0 => hpkA₂ (by simp only [h0, zero_smul])
  simp only [vesAdjudicateWord, vesAdjudicateWord_canonical_cond P d hskA, hver, Bool.and_self,
    ↓reduceIte, vesExtractRawWord_encodeVES,
    (toParams P.toPairingGroupFamily d).adjudicate_eq_sign_of_verifyVES
      (leftNondegenerate_toParams P.toPairingGroupFamily d) hv]

/-- Word-level statistical re-randomization hiding: for any valid word VES `vesWord`,
re-randomizing it with `vesReRandWord` is within statistical distance
`2 / P.G₀.order d + 2 / 2 ^ n` of `vesCreateWord` on the same digest `h`. -/
theorem closeTo_vesReRandWord_vesCreateWord (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (skS skA : ZMod (P.G₀.order d)) (h : P.G₀.Carrier d) {vesWord : List Bool}
    (hver : vesVerifyWord P d (P.G₁.encode d (skS • P.G₁.generator d))
      (P.G₀.encode d (skA • P.G₀.generator d)) (P.G₁.encode d (skA • P.G₁.generator d))
      (P.G₀.encode d h) vesWord = true) :
    CloseTo
      (ProbComp.eval (vesReRandWord P n d (P.G₀.encode d (skA • P.G₀.generator d))
        (P.G₁.encode d (skA • P.G₁.generator d)) vesWord))
      (ProbComp.eval (vesCreateWord P n d (P.G₁.toFamily.encScalar d skS)
        (P.G₀.encode d (skA • P.G₀.generator d)) (P.G₁.encode d (skA • P.G₁.generator d))
        (P.G₀.encode d h)))
      ((2 : ℝ≥0) / P.G₀.order d + (2 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  obtain ⟨hpkS, hpkA₁, -, hh, hkey, v, rfl, hv⟩ :=
    (vesVerifyWord_iff_verifyVES P d _ _ _ h vesWord).mp hver
  have hskS : skS ≠ 0 := fun h0 => hpkS (by simp only [h0, zero_smul])
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let _ : Fintype (P.G₀.Carrier d) := P.toPairingGroupFamily.fintypeG₀ d
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    simpa only [ZMod.card] using
      (Fintype.card_of_bijective (P.G₀.smul_generator_bijective d)).symm
  have hideal :
      ((toParams P.toPairingGroupFamily d).reRandDist (skA • P.G₀.generator d) v).map
          (some ∘ encodeVES P.toPairingGroupFamily d) =
        ((toParams P.toPairingGroupFamily d).createVESDist skS
          (skA • P.G₀.generator d) h).map (some ∘ encodeVES P.toPairingGroupFamily d) :=
    congrArg (PMF.map (some ∘ encodeVES P.toPairingGroupFamily d))
      ((toParams P.toPairingGroupFamily d).reRandDist_eq_createVESDist hcard
        (P.G₀.generator_ne_zero d) (leftNondegenerate_toParams P.toPairingGroupFamily d)
        skS skA h hv)
  have h1 : CloseTo
      (ProbComp.eval (vesReRandWord P n d (P.G₀.encode d (skA • P.G₀.generator d))
        (P.G₁.encode d (skA • P.G₁.generator d)) (encodeVES P.toPairingGroupFamily d v)))
      (((toParams P.toPairingGroupFamily d).reRandDist (skA • P.G₀.generator d) v).map
        (some ∘ encodeVES P.toPairingGroupFamily d))
      (((P.G₀.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [eval_vesReRandWord_encodeVES P n d hpkA₁ hkey, Params.reRandDist]
    simpa only [PMF.map_comp, Function.comp_def] using
      (P.G₀.closeTo_sampleNonzeroExp_uniform n d).symm.map
        (fun r' => some (encodeVES P.toPairingGroupFamily d
          ((toParams P.toPairingGroupFamily d).reRand (skA • P.G₀.generator d) r' v)))
  have h2 : CloseTo
      (((toParams P.toPairingGroupFamily d).createVESDist skS (skA • P.G₀.generator d) h).map
        (some ∘ encodeVES P.toPairingGroupFamily d))
      (ProbComp.eval (vesCreateWord P n d (P.G₁.toFamily.encScalar d skS)
        (P.G₀.encode d (skA • P.G₀.generator d)) (P.G₁.encode d (skA • P.G₁.generator d))
        (P.G₀.encode d h)))
      (((P.G₀.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [eval_vesCreateWord_eq P n d hskS hpkA₁ hh hkey, Params.createVESDist]
    simpa only [PMF.map_comp, Function.comp_def] using
      (P.G₀.closeTo_sampleNonzeroExp_uniform n d).map
        (fun r => some (encodeVES P.toPairingGroupFamily d
          ((toParams P.toPairingGroupFamily d).createVES skS (skA • P.G₀.generator d) h r)))
  refine (h1.trans (hideal ▸ h2)).mono ?_
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
  apply le_of_eq
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

end Cslib.Crypto.VerifiablyEncryptedSig
