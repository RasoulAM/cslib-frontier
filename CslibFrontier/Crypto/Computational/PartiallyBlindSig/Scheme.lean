/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PartiallyBlindSig
public import CslibFrontier.Crypto.Computational.DiscreteLog.CanonicalMembership
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.SchnorrIdentification
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Algebra.Module.TwoRepresentations
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Computational Abe–Okamoto partially blind Schnorr-OR signatures over prime-order groups

This module realizes the Abe–Okamoto partially blind Schnorr-OR signature scheme over a
`PrimeOrderGroupFamily` `F`:

1. **Wire structures and `enc_structure` encodings**: bit-level wire structures and canonical
   conversions to/from `Cslib.Crypto.Protocols.PartiallyBlindSig`.
2. **Polynomial-time word algorithms and algebraic bridges**: word-level signer, blinding,
   unblinding, and verification algorithms certified in `ComputableInPolyTime`, paired with exact
   equivalence lemmas to the typed algebraic operations and four-move completeness.
3. **Fair-coin `sampleExp` / `sampleNonzeroExp` samplers and interactive ROM execution**: nonzero
   signer commitment nonce (`sampleNonzeroExp`) with randomized nonzero info-branch shift
   (`pbsShiftSignerCoinsWord`), blinding-coin sampler (`pbsSampleBlindingCoins`) with randomized
   nonzero two-branch shift (`pbsSampleNonzeroBlindingCoins`, exact uniform on non-identity
   commitments `(F.Carrier d \ {0})²` with zero bias), nonzero key and tag generation
   (`sampleNonzeroExp`), and interactive word-ROM session and verification procedures certified
   strict PPT / oracle-PPT with explicit statistical-distance bounds
   (`(F.order d)⁻¹ + 3 / 2 ^ n`, `3 / 2 ^ n` to nonzero units, `4 / 2 ^ n`, `6 / 2 ^ n`,
   `2 / 2 ^ n`).
4. **Static-info Word-ROM and Native-ROM scheme interface**: word-level Sigma protocol, OR
   witness extractor, injective ROM point embedding, and native static-info scheme bridging
   `wordEufCmaGame` to `FiatShamir.fiatShamir`.

**Scope.** Key generation, tag sampling, signer real-branch commitment nonces, and randomized
non-identity commitment fallback shifts use `F.sampleNonzeroExp n d` within statistical distance
`2 ^ (-n)` per draw of uniform nonzero exponents, while
`DecodablePrimeOrderGroupFamily.pbsVerifyWord`, `pbsViewValidWord`, `pbsSignSessionHonest`,
`pbsROMVerify`, and `pbsStaticInfoEncodedROMScheme` validate canonical non-identity subgroup
elements (`pbsKeyValid`), canonical move-1 commitment subgroup membership (`pbsCommitValid`),
canonical nonzero secret scalars (`pbsSecretKeyValid`), canonical
response/signature scalars, and non-identity commitments on both OR branches (`cm.a ≠ encode 0` and
`cm.b ≠ encode 0`); `pbsStaticInfoNativeROMScheme` models static-tag unblinded signing on a shared
public tag `z`. Interactive two-session partial blindness and computational ROM EUF-CMA security
under `F.DiscreteLog` live in `CslibFrontier.Crypto.Computational.PartiallyBlindSig.Security`.

## Main definitions

* `PbsSignerCoinsWord`, `PbsBlindingCoinsWord`, `PbsCommitPairWord`, `PbsSignerRespWord`,
  `PbsSignatureWord`, `PbsSessionInput`, `PbsVerifyInput`, `decoderPbsSignatureWord`, and
  `decodeCanonicalPbsSignatureWord`: bit-level wire types, domain records, `enc_structure`
  encodings, and total/canonical signature decoders.
* `pbsSignerCommitWord`, `pbsShiftSignerCoinsWord`, `pbsShiftSignerCoins`, `pbsBlindCommitWord`,
  `pbsShiftBlindingCoinsWord`, `pbsShiftBlindingCoins`, `pbsIdealNonzeroBlindingCoins`,
  `pbsSampleNonzeroBlindingCoins`, `pbsBlindChallengeWord`, `pbsSignerRespondWord`,
  `pbsUnblindWord`, `pbsReconCommitWord`, `pbsSigCanonical`, `pbsRespCanonical`,
  `pbsSecretKeyValid`: deterministic word-level four-move signature operations, unbiased randomized
  non-identity commitment shift helpers, and canonical scalar checks.
* `pbsSampleSignerCoins`, `pbsSampleBlindingCoins`, `pbsIdealBlindingCoins`,
  `pbsStaticInfoKeyGen`, `DecodablePrimeOrderGroupFamily.pbsKeyValid`,
  `DecodablePrimeOrderGroupFamily.pbsCommitValid`,
  `DecodablePrimeOrderGroupFamily.pbsVerifyWord`,
  `DecodablePrimeOrderGroupFamily.pbsViewValidWord`,
  `DecodablePrimeOrderGroupFamily.pbsSignSessionHonest`,
  `DecodablePrimeOrderGroupFamily.pbsROMVerify`: native fair-coin samplers and interactive ROM
  signing/verification protocols (with non-identity subgroup, two-branch commitment, and canonical
  scalar validation).
* `pbsWordSigma`, `PbsOrWitnessRel`, `pbsWordSimulate`, `pbsWordExtract`, `pbsHashPointEmbedding`,
  `pbsIdealWitnessKeyGen`, `pbsWordROMScheme`, `pbsDecodedForger`,
  `DecodablePrimeOrderGroupFamily.pbsStaticInfoEncodedROMScheme`,
  `DecodablePrimeOrderGroupFamily.pbsStaticInfoNativeROMScheme`: static-info Word-ROM and
  Native-ROM interface.

## Main results

* `pbsIdealNonzeroBlindingCoins_apply`, `map_blindCommit_a_pbsIdealNonzeroBlindingCoins_apply`,
  `map_blindCommit_b_pbsIdealNonzeroBlindingCoins_apply`: exact unbiased uniformity of randomized
  non-identity blinding coins over `(F.Carrier d \ {0})²`.
* `DecodablePrimeOrderGroupFamily.pbsVerifyWord_unblind_honest`,
  `DecodablePrimeOrderGroupFamily.pbsViewValidWord_honest`,
  `DecodablePrimeOrderGroupFamily.pbsSignSessionHonest_complete`,
  `DecodablePrimeOrderGroupFamily.pbsSignSessionHonest_complete_of_mem_support`,
  `DecodablePrimeOrderGroupFamily.pbsStaticInfoNativeROMScheme_correct`:
  four-move deterministic, interactive ROM, and honest-support static-info completeness.
* `isPPTOn_pbsSampleSignerCoins`, `closeTo_pbsSampleSignerCoins_units`,
  `closeTo_pbsSampleSignerCoins`, `isPPTOn_pbsSampleBlindingCoins`,
  `closeTo_pbsSampleBlindingCoins`, `isPPTOn_pbsSampleNonzeroBlindingCoins`,
  `closeTo_pbsSampleNonzeroBlindingCoins`, `isPPTOn_pbsStaticInfoKeyGen`,
  `exists_of_mem_support_pbsStaticInfoKeyGen`,
  `DecodablePrimeOrderGroupFamily.isOraclePPTOn_pbsSignSessionHonest`,
  `DecodablePrimeOrderGroupFamily.isOraclePPTOn_pbsROMVerify`: uniform strict PPT and oracle-PPT
  certificates, nonzero keygen/nonce support guarantees, and statistical-distance bounds.
* `pbsWordSigma_complete`, `pbsWordSigma_specialHVZK`, `pbsWordSigma_specialSoundness`,
  `pbsWordSigma_commit_map_fst_le`, `pbsWordROMScheme_correct`: Sigma-protocol properties and
  ideal Word-ROM scheme correctness.
* `exists_closeTo_wordEufCmaGame_pbsStaticInfoNativeROMScheme`: parameter-only query budget
  and statistical-distance bridge from `wordEufCmaGame` on `pbsStaticInfoNativeROMScheme` to
  `eufCmaGame` on `pbsWordROMScheme`.

## References

* Masayuki Abe and Tatsuaki Okamoto, *Provably Secure Partially Blind Signatures*, CRYPTO 2000.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2, 19.6, and 19.7.2.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
  Protocols.SigmaProtocol Protocols.ROMSignature OracleComp
open scoped ENNReal NNReal

/-! ### Wire structures and encodings -/

/-- Word-level signer coins `(u, s, d)` for one Abe–Okamoto signing session. -/
@[ext] structure PbsSignerCoinsWord where
  /-- Binary word for nonce `u`. -/
  u : List Bool
  /-- Binary word for simulated witness response `s`. -/
  s : List Bool
  /-- Binary word for simulated OR challenge `d`. -/
  d : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsSignerCoinsWord` as `(u, s, d)`. -/
enc_structure encPbsSignerCoinsWord : PbsSignerCoinsWord where
  u : encBits, s : encBits, d : encBits

/-- Word-level user blinding coins `(t₁, t₂, t₃, t₄)` for one session. -/
@[ext] structure PbsBlindingCoinsWord where
  /-- Binary word for `t₁`. -/
  t₁ : List Bool
  /-- Binary word for `t₂`. -/
  t₂ : List Bool
  /-- Binary word for `t₃`. -/
  t₃ : List Bool
  /-- Binary word for `t₄`. -/
  t₄ : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsBlindingCoinsWord` as `(t₁, t₂, t₃, t₄)`. -/
enc_structure encPbsBlindingCoinsWord : PbsBlindingCoinsWord where
  t₁ : encBits, t₂ : encBits, t₃ : encBits, t₄ : encBits

/-- Word-level commitment pair `(a, b)` of encoded group elements. -/
@[ext] structure PbsCommitPairWord where
  /-- Encoded `pk`-branch commitment `a`. -/
  a : List Bool
  /-- Encoded `z`-branch commitment `b`. -/
  b : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsCommitPairWord` as `(a, b)`. -/
enc_structure encPbsCommitPairWord : PbsCommitPairWord where
  a : encBits, b : encBits

/-- Word-level signer third-move response `(r, c, s, d)`. -/
@[ext] structure PbsSignerRespWord where
  /-- Binary word for `r`. -/
  r : List Bool
  /-- Binary word for `c`. -/
  c : List Bool
  /-- Binary word for `s`. -/
  s : List Bool
  /-- Binary word for `d`. -/
  d : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsSignerRespWord` as `(r, c, s, d)`. -/
enc_structure encPbsSignerRespWord : PbsSignerRespWord where
  r : encBits, c : encBits, s : encBits, d : encBits

/-- Word-level unblinded Abe–Okamoto partially blind signature `(rho, omega, sigma, delta)`. -/
@[ext] structure PbsSignatureWord where
  /-- Binary word for `ρ`. -/
  rho : List Bool
  /-- Binary word for `ω`. -/
  omega : List Bool
  /-- Binary word for `σ`. -/
  sigma : List Bool
  /-- Binary word for `δ`. -/
  delta : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsSignatureWord` as `(rho, omega, sigma, delta)`. -/
dec_structure encPbsSignatureWord decoderPbsSignatureWord : PbsSignatureWord where
  rho : Decoder.bits, omega : Decoder.bits, sigma : Decoder.bits, delta : Decoder.bits

/-- Decode `raw` into a `PbsSignatureWord`, returning the non-canonical sentinel
`⟨[false], [], [], []⟩` whenever `encPbsSignatureWord` does not round-trip to `raw`. -/
@[expose] def decodeCanonicalPbsSignatureWord (raw : List Bool) : PbsSignatureWord :=
  let sig := decoderPbsSignatureWord.decode raw
  if encPbsSignatureWord sig == raw then sig else ⟨[false], [], [], []⟩

/-- `decodeCanonicalPbsSignatureWord` inverts `encPbsSignatureWord`. -/
theorem decodeCanonicalPbsSignatureWord_enc (sig : PbsSignatureWord) :
    decodeCanonicalPbsSignatureWord (encPbsSignatureWord sig) = sig := by
  simp only [decodeCanonicalPbsSignatureWord, Decoder.decode_enc, beq_self_eq_true, ↓reduceIte]

/-- Composition polynomial-time certificate for `decodeCanonicalPbsSignatureWord`. -/
@[fun_prop] theorem computableInPolyTime_decodeCanonicalPbsSignatureWord
    {α : Type} {encIn : α ↪ List Bool} {raw : α → List Bool}
    (hraw : ComputableInPolyTime raw encIn encBits) :
    ComputableInPolyTime (fun p => decodeCanonicalPbsSignatureWord (raw p))
      encIn encPbsSignatureWord := by
  have henc : ComputableInPolyTime (fun s : PbsSignatureWord => encPbsSignatureWord s)
      encPbsSignatureWord encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  realize_ppt [decodeCanonicalPbsSignatureWord]

/-- Encoding of a pair `(pk, z)` or `(sk, z)` as framed bit strings. -/
abbrev encPbsKeyPairWord : (List Bool × List Bool) ↪ List Bool :=
  encProd encBits encBits

/-- Encoding of a partially blind signature random-oracle point `(cm', z, msg)`. -/
abbrev encPbsHashInput : (PbsCommitPairWord × List Bool × List Bool) ↪ List Bool :=
  encProd encPbsCommitPairWord (encProd encBits encBits)

variable (F : PrimeOrderGroupFamily)

/-! ### Typed-to-word conversions -/

/-- Canonical word encoding of typed `SignerCoins (F.order d)`. -/
@[expose] def toPbsSignerCoinsWord (d : F.Desc) (sc : SignerCoins (F.order d)) :
    PbsSignerCoinsWord :=
  ⟨F.encScalar d sc.u, F.encScalar d sc.s, F.encScalar d sc.d⟩

/-- Total scalar decoding of `PbsSignerCoinsWord` modulo `F.order d`. -/
@[expose] def decodePbsSignerCoins (d : F.Desc) (sc : PbsSignerCoinsWord) :
    SignerCoins (F.order d) :=
  ⟨ofBits sc.u, ofBits sc.s, ofBits sc.d⟩

@[simp] theorem decodePbsSignerCoins_toWord (d : F.Desc) (sc : SignerCoins (F.order d)) :
    F.decodePbsSignerCoins d (F.toPbsSignerCoinsWord d sc) = sc := by
  simp [decodePbsSignerCoins, toPbsSignerCoinsWord, encScalar, encNat_apply, ofBits_bits]

/-- Canonical word encoding of typed `BlindingCoins (F.order d)`. -/
def toPbsBlindingCoinsWord (d : F.Desc) (bc : BlindingCoins (F.order d)) :
    PbsBlindingCoinsWord :=
  ⟨F.encScalar d bc.t₁, F.encScalar d bc.t₂, F.encScalar d bc.t₃, F.encScalar d bc.t₄⟩

/-- Total scalar decoding of `PbsBlindingCoinsWord` modulo `F.order d`. -/
@[expose] def decodePbsBlindingCoins (d : F.Desc) (bc : PbsBlindingCoinsWord) :
    BlindingCoins (F.order d) :=
  ⟨ofBits bc.t₁, ofBits bc.t₂, ofBits bc.t₃, ofBits bc.t₄⟩

@[simp] theorem decodePbsBlindingCoins_toWord (d : F.Desc) (bc : BlindingCoins (F.order d)) :
    F.decodePbsBlindingCoins d (F.toPbsBlindingCoinsWord d bc) = bc := by
  simp [decodePbsBlindingCoins, toPbsBlindingCoinsWord, encScalar, encNat_apply, ofBits_bits]

/-- Canonical word encoding of `CommitPair (F.Carrier d)`. -/
@[expose] def toPbsCommitPairWord (d : F.Desc) (cm : CommitPair (F.Carrier d)) :
    PbsCommitPairWord :=
  ⟨F.encode d cm.a, F.encode d cm.b⟩

/-- Canonical word encoding of typed `SignerResp (F.order d)`. -/
@[expose] def toPbsSignerRespWord (d : F.Desc) (resp : SignerResp (F.order d)) :
    PbsSignerRespWord :=
  ⟨F.encScalar d resp.r, F.encScalar d resp.c, F.encScalar d resp.s, F.encScalar d resp.d⟩

/-- Total scalar decoding of `PbsSignerRespWord` modulo `F.order d`. -/
@[expose] def decodePbsSignerResp (d : F.Desc) (resp : PbsSignerRespWord) :
    SignerResp (F.order d) :=
  ⟨ofBits resp.r, ofBits resp.c, ofBits resp.s, ofBits resp.d⟩

@[simp] theorem decodePbsSignerResp_toWord (d : F.Desc) (resp : SignerResp (F.order d)) :
    F.decodePbsSignerResp d (F.toPbsSignerRespWord d resp) = resp := by
  ext <;> simp [decodePbsSignerResp, toPbsSignerRespWord, encScalar, encNat_apply, ofBits_bits]

/-- Canonical word encoding of typed `PartiallyBlindSig.Signature (F.order d)`. -/
@[expose] def toPbsSignatureWord (d : F.Desc)
    (sig : Protocols.PartiallyBlindSig.Signature (F.order d)) : PbsSignatureWord :=
  ⟨F.encScalar d sig.rho, F.encScalar d sig.omega, F.encScalar d sig.sigma, F.encScalar d sig.delta⟩

/-- Total scalar decoding of `PbsSignatureWord` modulo `F.order d`. -/
@[expose] def decodePbsSignature (d : F.Desc) (sig : PbsSignatureWord) :
    Protocols.PartiallyBlindSig.Signature (F.order d) :=
  ⟨ofBits sig.rho, ofBits sig.omega, ofBits sig.sigma, ofBits sig.delta⟩

@[simp] theorem decodePbsSignature_toWord (d : F.Desc)
    (sig : Protocols.PartiallyBlindSig.Signature (F.order d)) :
    F.decodePbsSignature d (F.toPbsSignatureWord d sig) = sig := by
  ext <;> simp [decodePbsSignature, toPbsSignatureWord, encScalar, encNat_apply, ofBits_bits]

/-! ### Word-level protocol operations and polynomial-time certificates -/

/-- Word-level signer first-move commitment `(u • g, s • g + d • z)`. -/
@[expose] def pbsSignerCommitWord (d : F.Desc) (z : List Bool) (sc : PbsSignerCoinsWord) :
    PbsCommitPairWord :=
  let g := F.encode d (F.generator d)
  ⟨F.smul (d, ofBits sc.u, g),
   F.add (d, F.smul (d, ofBits sc.s, g), F.smul (d, ofBits sc.d, z))⟩

/-- `pbsSignerCommitWord` matches `PartiallyBlindSig.signerCommit` on canonical `z`. -/
@[simp] theorem pbsSignerCommitWord_encode (d : F.Desc) (zv : F.Carrier d)
    (sc : PbsSignerCoinsWord) :
    F.pbsSignerCommitWord d (F.encode d zv) sc =
      F.toPbsCommitPairWord d (signerCommit (F.generator d) zv (F.decodePbsSignerCoins d sc)) := by
  simp [pbsSignerCommitWord, toPbsCommitPairWord, signerCommit, decodePbsSignerCoins,
    F.smul_encode, F.add_encode]

/-- Composition polynomial-time certificate for `pbsSignerCommitWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsSignerCommitWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {z : α → List Bool} {sc : α → PbsSignerCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hz : ComputableInPolyTime z encIn encBits)
    (hsc : ComputableInPolyTime sc encIn encPbsSignerCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsSignerCommitWord (d p) (z p) (sc p))
      encIn encPbsCommitPairWord := by
  realize_ppt [pbsSignerCommitWord]

/-- Word-level user blinded commitment `(a + t₁•g + t₂•pk, b + t₃•g + t₄•z)`. -/
@[expose] def pbsBlindCommitWord (d : F.Desc) (pk z : List Bool) (cm : PbsCommitPairWord)
    (bc : PbsBlindingCoinsWord) : PbsCommitPairWord :=
  let g := F.encode d (F.generator d)
  ⟨F.add (d, cm.a, F.add (d, F.smul (d, ofBits bc.t₁, g), F.smul (d, ofBits bc.t₂, pk))),
   F.add (d, cm.b, F.add (d, F.smul (d, ofBits bc.t₃, g), F.smul (d, ofBits bc.t₄, z)))⟩

/-- `pbsBlindCommitWord` matches `PartiallyBlindSig.blindCommit` on canonical elements. -/
@[simp] theorem pbsBlindCommitWord_encode (d : F.Desc) (u zv : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (bc : PbsBlindingCoinsWord) :
    F.pbsBlindCommitWord d (F.encode d u) (F.encode d zv) (F.toPbsCommitPairWord d cm) bc =
      F.toPbsCommitPairWord d
        (blindCommit (F.generator d) u zv cm (F.decodePbsBlindingCoins d bc)) := by
  simp [pbsBlindCommitWord, toPbsCommitPairWord, blindCommit, decodePbsBlindingCoins,
    F.smul_encode, F.add_encode, add_assoc]

/-- Composition polynomial-time certificate for `pbsBlindCommitWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsBlindCommitWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z : α → List Bool} {cm : α → PbsCommitPairWord}
    {bc : α → PbsBlindingCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits)
    (hcm : ComputableInPolyTime cm encIn encPbsCommitPairWord)
    (hbc : ComputableInPolyTime bc encIn encPbsBlindingCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsBlindCommitWord (d p) (pk p) (z p) (cm p) (bc p))
      encIn encPbsCommitPairWord := by
  realize_ppt [pbsBlindCommitWord]

/-- Shift `sc.s` by a nonzero offset `rs` modulo `F.order d` whenever the signer info-branch
commitment `s • g + d • z` hits `F.encode d 0` (leaving `sc.u` and `sc.d` unchanged), ensuring
non-identity info-branch commitments without bias when `rs` is uniform nonzero. -/
@[expose] def pbsShiftSignerCoinsWord (d : F.Desc) (z : List Bool) (sc : PbsSignerCoinsWord)
    (rs : List Bool) : PbsSignerCoinsWord :=
  let g := F.encode d (F.generator d)
  let b := F.add (d, F.smul (d, ofBits sc.s, g), F.smul (d, ofBits sc.d, z))
  if b == F.encode d 0 then
    ⟨sc.u, ((ofBits sc.s + ofBits rs) % F.order d).bits, sc.d⟩
  else
    sc

/-- Composition polynomial-time certificate for `pbsShiftSignerCoinsWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsShiftSignerCoinsWord
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {z : α → List Bool} {sc : α → PbsSignerCoinsWord} {rs : α → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hz : ComputableInPolyTime z encIn encBits)
    (hsc : ComputableInPolyTime sc encIn encPbsSignerCoinsWord)
    (hrs : ComputableInPolyTime rs encIn encBits) :
    ComputableInPolyTime (fun p => F.pbsShiftSignerCoinsWord (d p) (z p) (sc p) (rs p))
      encIn encPbsSignerCoinsWord := by
  have hord := F.computableInPolyTime_order
  realize_ppt [pbsShiftSignerCoinsWord]

/-- Typed counterpart of `pbsShiftSignerCoinsWord`: shifts `sc.s` by `+ rs` in `ZMod (F.order d)`
whenever `sc.s • g + sc.d • z = 0`. -/
@[expose] noncomputable def pbsShiftSignerCoins (d : F.Desc) (z : F.Carrier d)
    (sc : SignerCoins (F.order d)) (rs : ZMod (F.order d)) : SignerCoins (F.order d) :=
  haveI : DecidableEq (F.Carrier d) := Classical.decEq _
  if sc.s • F.generator d + sc.d • z = 0 then
    ⟨sc.u, sc.s + rs, sc.d⟩
  else
    sc

/-- `pbsShiftSignerCoins` preserves the real-branch commitment nonce `sc.u`. -/
@[simp] theorem pbsShiftSignerCoins_u (d : F.Desc) (zv : F.Carrier d)
    (sc : SignerCoins (F.order d)) (rs : ZMod (F.order d)) :
    (F.pbsShiftSignerCoins d zv sc rs).u = sc.u := by
  classical
  dsimp only [pbsShiftSignerCoins]
  split_ifs <;> rfl

/-- `pbsShiftSignerCoinsWord` preserves the real-branch commitment nonce word `sc.u`. -/
@[simp] theorem pbsShiftSignerCoinsWord_u (d : F.Desc) (z : List Bool)
    (sc : PbsSignerCoinsWord) (rs : List Bool) :
    (F.pbsShiftSignerCoinsWord d z sc rs).u = sc.u := by
  dsimp only [pbsShiftSignerCoinsWord]
  split_ifs <;> rfl

/-- `pbsShiftSignerCoinsWord` commutes with `decodePbsSignerCoins` on encoded group elements. -/
@[simp] theorem decodePbsSignerCoins_pbsShiftSignerCoinsWord (d : F.Desc) (zv : F.Carrier d)
    (sc : PbsSignerCoinsWord) (rs : List Bool) :
    F.decodePbsSignerCoins d (F.pbsShiftSignerCoinsWord d (F.encode d zv) sc rs) =
      F.pbsShiftSignerCoins d zv (F.decodePbsSignerCoins d sc) (ofBits rs) := by
  classical
  simp only [pbsShiftSignerCoinsWord, pbsShiftSignerCoins, F.smul_encode, F.add_encode]
  by_cases h0 : (ofBits sc.s : ZMod (F.order d)) • F.generator d +
      (ofBits sc.d : ZMod (F.order d)) • zv = 0
  · simp [h0, decodePbsSignerCoins, ofBits_bits, ZMod.natCast_mod, Nat.cast_add]
  · simp [h0, beq_eq_false_iff_ne.mpr ((F.encode_injective d).ne h0), decodePbsSignerCoins]

/-- `pbsShiftSignerCoinsWord` on canonical words matches `toPbsSignerCoinsWord` of
`pbsShiftSignerCoins`. -/
@[simp] theorem pbsShiftSignerCoinsWord_toWord (d : F.Desc) (zv : F.Carrier d)
    (sc : SignerCoins (F.order d)) (rs : ZMod (F.order d)) :
    F.pbsShiftSignerCoinsWord d (F.encode d zv) (F.toPbsSignerCoinsWord d sc) (F.encScalar d rs) =
      F.toPbsSignerCoinsWord d (F.pbsShiftSignerCoins d zv sc rs) := by
  classical
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simp only [pbsShiftSignerCoinsWord, pbsShiftSignerCoins, toPbsSignerCoinsWord, encScalar,
    Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, ZMod.natCast_zmod_val,
    F.smul_encode, F.add_encode]
  by_cases h0 : sc.s • F.generator d + sc.d • zv = 0
  · simp [h0, ← ZMod.val_natCast, Nat.cast_add]
  · simp [h0, beq_eq_false_iff_ne.mpr ((F.encode_injective d).ne h0)]

/-- For any nonzero offset `rs ≠ 0`, `pbsShiftSignerCoins` produces a non-identity info-branch
signer commitment. -/
theorem signerCommit_b_pbsShiftSignerCoins_ne_zero (d : F.Desc) (zv : F.Carrier d)
    (sc : SignerCoins (F.order d)) {rs : ZMod (F.order d)} (hrs : rs ≠ 0) :
    (signerCommit (F.generator d) zv (F.pbsShiftSignerCoins d zv sc rs)).b ≠ 0 := by
  classical
  dsimp only [pbsShiftSignerCoins]
  split_ifs with h0
  · have hb : (signerCommit (F.generator d) zv ⟨sc.u, sc.s + rs, sc.d⟩).b =
        (sc.s • F.generator d + sc.d • zv) + rs • F.generator d := by
      simp only [signerCommit, add_smul]
      abel
    rw [hb, h0, zero_add]
    exact smul_ne_zero hrs (F.generator_ne_zero d)
  · simpa only [signerCommit] using h0

/-- Shift `bc.t₁` by a nonzero offset `ra` modulo `F.order d` whenever the blinded real-branch
commitment hits `F.encode d 0`, and shift `bc.t₃` by a nonzero offset `rb` modulo `F.order d`
whenever the blinded info-branch commitment hits `F.encode d 0` (leaving `t₂, t₄` unchanged).
With uniform independent units `(ra, rb)`, this produces an exact unbiased uniform distribution
over blinding coins yielding non-identity commitments `(a', b') ∈ (F.Carrier d \ {0})²`. -/
@[expose] def pbsShiftBlindingCoinsWord (d : F.Desc) (pk z : List Bool) (cm : PbsCommitPairWord)
    (bc : PbsBlindingCoinsWord) (ra rb : List Bool) : PbsBlindingCoinsWord :=
  let g := F.encode d (F.generator d)
  let a' := F.add (d, cm.a, F.add (d, F.smul (d, ofBits bc.t₁, g), F.smul (d, ofBits bc.t₂, pk)))
  let b' := F.add (d, cm.b, F.add (d, F.smul (d, ofBits bc.t₃, g), F.smul (d, ofBits bc.t₄, z)))
  let t₁' := if a' == F.encode d 0 then ((ofBits bc.t₁ + ofBits ra) % F.order d).bits else bc.t₁
  let t₃' := if b' == F.encode d 0 then ((ofBits bc.t₃ + ofBits rb) % F.order d).bits else bc.t₃
  ⟨t₁', bc.t₂, t₃', bc.t₄⟩

/-- Composition polynomial-time certificate for `pbsShiftBlindingCoinsWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsShiftBlindingCoinsWord
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z : α → List Bool} {cm : α → PbsCommitPairWord}
    {bc : α → PbsBlindingCoinsWord} {ra rb : α → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits)
    (hcm : ComputableInPolyTime cm encIn encPbsCommitPairWord)
    (hbc : ComputableInPolyTime bc encIn encPbsBlindingCoinsWord)
    (hra : ComputableInPolyTime ra encIn encBits)
    (hrb : ComputableInPolyTime rb encIn encBits) :
    ComputableInPolyTime
        (fun p => F.pbsShiftBlindingCoinsWord (d p) (pk p) (z p) (cm p) (bc p) (ra p) (rb p))
      encIn encPbsBlindingCoinsWord := by
  have hord := F.computableInPolyTime_order
  realize_ppt [pbsShiftBlindingCoinsWord]

/-- Typed counterpart of `pbsShiftBlindingCoinsWord`: shifts `bc.t₁` by `+ ra` when
`cm.a + (bc.t₁ • g + bc.t₂ • pk) = 0` and shifts `bc.t₃` by `+ rb` when
`cm.b + (bc.t₃ • g + bc.t₄ • z) = 0`. -/
@[expose] noncomputable def pbsShiftBlindingCoins (d : F.Desc) (pk z : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (bc : BlindingCoins (F.order d))
    (ra rb : ZMod (F.order d)) : BlindingCoins (F.order d) :=
  haveI : DecidableEq (F.Carrier d) := Classical.decEq _
  ⟨if cm.a + (bc.t₁ • F.generator d + bc.t₂ • pk) = 0 then bc.t₁ + ra else bc.t₁,
   bc.t₂,
   if cm.b + (bc.t₃ • F.generator d + bc.t₄ • z) = 0 then bc.t₃ + rb else bc.t₃,
   bc.t₄⟩

/-- `pbsShiftBlindingCoinsWord` commutes with `decodePbsBlindingCoins` on encoded group elements. -/
@[simp] theorem decodePbsBlindingCoins_pbsShiftBlindingCoinsWord (d : F.Desc) (u zv : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (bc : PbsBlindingCoinsWord) (ra rb : List Bool) :
    F.decodePbsBlindingCoins d
        (F.pbsShiftBlindingCoinsWord d (F.encode d u) (F.encode d zv)
          (F.toPbsCommitPairWord d cm) bc ra rb) =
      F.pbsShiftBlindingCoins d u zv cm (F.decodePbsBlindingCoins d bc)
        (ofBits ra) (ofBits rb) := by
  classical
  simp only [pbsShiftBlindingCoinsWord, pbsShiftBlindingCoins, toPbsCommitPairWord,
    decodePbsBlindingCoins, F.smul_encode, F.add_encode]
  ext
  · by_cases h0 : cm.a + ((ofBits bc.t₁ : ZMod (F.order d)) • F.generator d +
        (ofBits bc.t₂ : ZMod (F.order d)) • u) = 0
    · simp [h0, ofBits_bits, ZMod.natCast_mod, Nat.cast_add]
    · simp [h0, beq_eq_false_iff_ne.mpr ((F.encode_injective d).ne h0)]
  · rfl
  · by_cases h0 : cm.b + ((ofBits bc.t₃ : ZMod (F.order d)) • F.generator d +
        (ofBits bc.t₄ : ZMod (F.order d)) • zv) = 0
    · simp [h0, ofBits_bits, ZMod.natCast_mod, Nat.cast_add]
    · simp [h0, beq_eq_false_iff_ne.mpr ((F.encode_injective d).ne h0)]
  · rfl

/-- `pbsShiftBlindingCoinsWord` on canonical words matches `toPbsBlindingCoinsWord` of
`pbsShiftBlindingCoins`. -/
@[simp] theorem pbsShiftBlindingCoinsWord_toWord (d : F.Desc) (u zv : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (bc : BlindingCoins (F.order d))
    (ra rb : ZMod (F.order d)) :
    F.pbsShiftBlindingCoinsWord d (F.encode d u) (F.encode d zv) (F.toPbsCommitPairWord d cm)
        (F.toPbsBlindingCoinsWord d bc) (F.encScalar d ra) (F.encScalar d rb) =
      F.toPbsBlindingCoinsWord d (F.pbsShiftBlindingCoins d u zv cm bc ra rb) := by
  classical
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simp only [pbsShiftBlindingCoinsWord, pbsShiftBlindingCoins, toPbsCommitPairWord,
    toPbsBlindingCoinsWord, encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
    ZMod.natCast_zmod_val, F.smul_encode, F.add_encode]
  ext
  · by_cases h0 : cm.a + (bc.t₁ • F.generator d + bc.t₂ • u) = 0
    · simp [h0, ← ZMod.val_natCast, Nat.cast_add]
    · simp [h0, beq_eq_false_iff_ne.mpr ((F.encode_injective d).ne h0)]
  · rfl
  · by_cases h0 : cm.b + (bc.t₃ • F.generator d + bc.t₄ • zv) = 0
    · simp [h0, ← ZMod.val_natCast, Nat.cast_add]
    · simp [h0, beq_eq_false_iff_ne.mpr ((F.encode_injective d).ne h0)]
  · rfl

/-- For any nonzero offset `ra ≠ 0`, `pbsShiftBlindingCoins` produces a non-identity blinded
real-branch commitment. -/
theorem blindCommit_a_pbsShiftBlindingCoins_ne_zero (d : F.Desc) (u zv : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (bc : BlindingCoins (F.order d))
    {ra : ZMod (F.order d)} (hra : ra ≠ 0) (rb : ZMod (F.order d)) :
    (blindCommit (F.generator d) u zv cm (F.pbsShiftBlindingCoins d u zv cm bc ra rb)).a ≠ 0 := by
  classical
  dsimp only [pbsShiftBlindingCoins, blindCommit]
  split_ifs with h0
  · have ha : cm.a + (bc.t₁ + ra) • F.generator d + bc.t₂ • u =
        (cm.a + (bc.t₁ • F.generator d + bc.t₂ • u)) + ra • F.generator d := by
      rw [add_smul]
      abel
    rw [ha, h0, zero_add]
    exact smul_ne_zero hra (F.generator_ne_zero d)
  · simpa only [add_assoc] using h0

/-- For any nonzero offset `rb ≠ 0`, `pbsShiftBlindingCoins` produces a non-identity blinded
info-branch commitment. -/
theorem blindCommit_b_pbsShiftBlindingCoins_ne_zero (d : F.Desc) (u zv : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (bc : BlindingCoins (F.order d))
    (ra : ZMod (F.order d)) {rb : ZMod (F.order d)} (hrb : rb ≠ 0) :
    (blindCommit (F.generator d) u zv cm (F.pbsShiftBlindingCoins d u zv cm bc ra rb)).b ≠ 0 := by
  classical
  dsimp only [pbsShiftBlindingCoins, blindCommit]
  split_ifs with h0
  · have hb : cm.b + (bc.t₃ + rb) • F.generator d + bc.t₄ • zv =
        (cm.b + (bc.t₃ • F.generator d + bc.t₄ • zv)) + rb • F.generator d := by
      rw [add_smul]
      abel
    rw [hb, h0, zero_add]
    exact smul_ne_zero hrb (F.generator_ne_zero d)
  · simpa only [add_assoc] using h0

/-- For prime `q`, replacing a single excluded residue `b` by `b + r` with an independent uniform
unit `r : (ZMod q)ˣ` maps uniform `(x, r)` to the exact uniform distribution over `ZMod q \ {b}`
(point mass `(q - 1)⁻¹` for every `y ≠ b` and `0` at `y = b`). -/
private theorem sum_shiftEq_eq {q : ℕ} [Fact q.Prime] (b y : ZMod q) :
    ∑ p : ZMod q × (ZMod q)ˣ,
      (if (if p.1 = b then p.1 + (p.2 : ZMod q) else p.1) = y then
        (PMF.uniformOfFintype (ZMod q × (ZMod q)ˣ)) p else 0) =
      if y = b then 0 else ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqtop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, ZMod.card, ZMod.card_units,
    Nat.cast_mul, Fintype.sum_prod_type]
  by_cases hyb : y = b
  · subst hyb
    simp only [↓reduceIte]
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun r _ => by
      by_cases hxb : x = y <;> simp [hxb, r.ne_zero]
  · simp only [hyb, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hyb, Finset.mem_univ y⟩),
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun _ _ => by
        simp only [Finset.mem_erase] at hx
        simp [hx.1, hx.2.1],
      add_zero]
    simp only [↓reduceIte, hyb]
    let r₀ : (ZMod q)ˣ := Units.mk0 (y - b) (sub_ne_zero.mpr hyb)
    rw [Finset.sum_eq_single r₀ (fun r _ hr => by
          have hne : b + (r : ZMod q) ≠ y := fun h => hr (Units.ext (by
            simp only [r₀, Units.val_mk0]
            exact eq_sub_of_add_eq' h))
          simp [hne]) (fun h => absurd (Finset.mem_univ r₀) h)]
    simp only [r₀, Units.val_mk0, add_sub_cancel, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      ZMod.card_units, nsmul_eq_mul, ← one_add_mul]
    rw [show (1 : ℝ≥0∞) + ((q - 1 : ℕ) : ℝ≥0∞) = (q : ℝ≥0∞) from by
        exact_mod_cast (by omega : 1 + (q - 1) = q),
      ENNReal.mul_inv (Or.inl hq0) (Or.inl hqtop), ← mul_assoc,
      ENNReal.mul_inv_cancel hq0 hqtop, one_mul]

/-- Single-branch non-identity shift law: shifting uniform `t₁ : ZMod q` by an independent uniform
unit `r : (ZMod q)ˣ` whenever `a₀ + (t₁ • g + t₂ • h) = 0` equals sampling a uniform unit
`v : (ZMod q)ˣ` and setting `t₁ := v - α₀ - t₂ * β` (where `α₀ • g = a₀` and `β • g = h`). -/
private theorem map_shiftBranch_eq (d : F.Desc) [DecidableEq (F.Carrier d)] (a₀ h : F.Carrier d) :
    (PMF.uniformOfFintype ((ZMod (F.order d) × (ZMod (F.order d))ˣ) × ZMod (F.order d))).map
      (fun ((t₁, r), t₂) =>
        (if a₀ + (t₁ • F.generator d + t₂ • h) = 0 then t₁ + (r : ZMod (F.order d)) else t₁, t₂)) =
      let α₀ := Classical.choose (F.smul_generator_surjective d a₀)
      let β := Classical.choose (F.smul_generator_surjective d h)
      (PMF.uniformOfFintype ((ZMod (F.order d))ˣ × ZMod (F.order d))).map
        fun (v, t₂) => ((v : ZMod (F.order d)) - α₀ - t₂ * β, t₂) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  set α₀ := Classical.choose (F.smul_generator_surjective d a₀)
  set β := Classical.choose (F.smul_generator_surjective d h)
  have hinner (t₂ : ZMod q) :
      (PMF.uniformOfFintype (ZMod q × (ZMod q)ˣ)).map (fun p =>
        if p.1 = -(α₀ + t₂ * β) then p.1 + (p.2 : ZMod q) else p.1) =
      (PMF.uniformOfFintype (ZMod q)ˣ).map fun v : (ZMod q)ˣ => v.val - α₀ - t₂ * β := by
    ext y
    simp only [PMF.map_apply, tsum_fintype, eq_comm (a := y), sum_shiftEq_eq]
    by_cases hy : -(α₀ + t₂ * β) = y
    · simp [← hy, sub_sub, sub_eq_iff_eq_add, Units.ne_zero]
    · simp only [hy, ↓reduceIte]
      simp [PMF.uniformOfFintype_apply, q, Nat.totient_prime (F.prime_order d),
        show ∀ v : (ZMod q)ˣ, v.val - α₀ - t₂ * β = y ↔ v = Units.mk0 (y + (α₀ + t₂ * β))
          (fun hz => hy (eq_neg_of_add_eq_zero_left hz).symm) from fun v => by
            rw [Units.ext_iff, Units.val_mk0, sub_sub, sub_eq_iff_eq_add]]
  convert congrArg (fun f : ZMod q → PMF (ZMod q) =>
    (PMF.uniformOfFintype (ZMod q)).bind fun t₂ => (f t₂).map fun y => (y, t₂))
      (funext hinner) using 1
  · relabel_uniform (Equiv.prodComm (ZMod q × (ZMod q)ˣ) (ZMod q)) with p
    have h0 : a₀ + (p.1.1 • F.generator d + p.2 • h) = 0 ↔ p.1.1 = -(α₀ + p.2 * β) := by
      have : a₀ + (p.1.1 • F.generator d + p.2 • h) = (p.1.1 + (α₀ + p.2 * β)) • F.generator d := by
        rw [← Classical.choose_spec (F.smul_generator_surjective d a₀),
          ← Classical.choose_spec (F.smul_generator_surjective d h), smul_smul, add_smul, add_smul]
        abel
      rw [this, smul_eq_zero, or_iff_left (F.generator_ne_zero d), add_eq_zero_iff_eq_neg]
    simp [h0]
  · dsimp only
    relabel_uniform (Equiv.prodComm (ZMod q)ˣ (ZMod q))

/-- Single-branch non-identity shift mass: shifting a uniform `t₁ : ZMod q` by a uniform unit
`r : (ZMod q)ˣ` whenever `a₀ + (t₁ • g + t₂ • h) = 0` produces exact point mass
`(q * (q - 1))⁻¹` on every `(y₁, y₂)` with `a₀ + (y₁ • g + y₂ • h) ≠ 0`, and `0` otherwise. -/
private theorem map_shiftBranch_apply (d : F.Desc) [DecidableEq (F.Carrier d)]
    (a₀ h : F.Carrier d) (y₁ y₂ : ZMod (F.order d)) :
    ((PMF.uniformOfFintype ((ZMod (F.order d) × (ZMod (F.order d))ˣ) × ZMod (F.order d))).map
      fun ((t₁, r), t₂) =>
        (if a₀ + (t₁ • F.generator d + t₂ • h) = 0 then t₁ + (r : ZMod (F.order d)) else t₁,
         t₂)) (y₁, y₂) =
      if a₀ + (y₁ • F.generator d + y₂ • h) = 0 then 0
      else ((F.order d : ℝ≥0∞) * ((F.order d - 1 : ℕ) : ℝ≥0∞))⁻¹ := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [F.map_shiftBranch_eq d a₀ h, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type_right]
  set α₀ := Classical.choose (F.smul_generator_surjective d a₀)
  set β := Classical.choose (F.smul_generator_surjective d h)
  have h0 : a₀ + (y₁ • F.generator d + y₂ • h) = 0 ↔ y₁ + (α₀ + y₂ * β) = 0 := by
    have : a₀ + (y₁ • F.generator d + y₂ • h) = (y₁ + (α₀ + y₂ * β)) • F.generator d := by
      rw [← Classical.choose_spec (F.smul_generator_surjective d a₀),
        ← Classical.choose_spec (F.smul_generator_surjective d h), smul_smul, add_smul, add_smul]
      abel
    rw [this, smul_eq_zero, or_iff_left (F.generator_ne_zero d)]
  dsimp only
  rw [Finset.sum_eq_single y₂]
  · simp only [Prod.mk.injEq, and_true, sub_sub, eq_sub_iff_add_eq]
    by_cases hs : y₁ + (α₀ + y₂ * β) = 0
    · simp [h0, hs, eq_comm (a := (0 : ZMod (F.order d))), Units.ne_zero]
    · simp [h0, hs, PMF.uniformOfFintype_apply, Fintype.card_prod, ZMod.card,
        Nat.totient_prime (F.prime_order d), mul_comm, show ∀ v : (ZMod (F.order d))ˣ,
          y₁ + (α₀ + y₂ * β) = v.val ↔ v = Units.mk0 _ hs from fun v => by
            rw [Units.ext_iff, Units.val_mk0, eq_comm]]
  · exact fun _ _ hne => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Ideal uniform distribution on blinding coins yielding non-identity blinded commitments on both
OR branches, realized by applying `pbsShiftBlindingCoins` to uniform raw blinding coins and
independent uniform nonzero shift units `(ra, rb)`. -/
@[expose] noncomputable def pbsIdealNonzeroBlindingCoins (d : F.Desc) (pk z : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) : PMF (BlindingCoins (F.order d)) :=
  (PMF.uniformOfFintype
    (BlindingCoins (F.order d) × (ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ)).map
    fun (bc, ra, rb) =>
      F.pbsShiftBlindingCoins d pk z cm bc (ra : ZMod (F.order d)) (rb : ZMod (F.order d))

/-- Exact point mass of `pbsIdealNonzeroBlindingCoins`: uniform with mass
`(q ^ 2 * (q - 1) ^ 2)⁻¹` on every blinding-coin tuple giving `(a', b') ∈ (F.Carrier d \ {0})²`
and `0` whenever `a' = 0` or `b' = 0` (zero bias toward `F.generator d` or any other element). -/
theorem pbsIdealNonzeroBlindingCoins_apply (d : F.Desc) (pk z : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (bcStar : BlindingCoins (F.order d)) :
    F.pbsIdealNonzeroBlindingCoins d pk z cm bcStar =
      if (blindCommit (F.generator d) pk z cm bcStar).a ≠ 0 ∧
          (blindCommit (F.generator d) pk z cm bcStar).b ≠ 0 then
        ((((F.order d : ℝ≥0) ^ 2 * ((F.order d - 1 : ℕ) : ℝ≥0) ^ 2)⁻¹ : ℝ≥0))
      else 0 := by
  classical
  let q := F.order d
  let T := (ZMod q × (ZMod q)ˣ) × ZMod q
  let fA : T → ZMod q × ZMod q := fun ((t₁, ra), t₂) =>
    (if cm.a + (t₁ • F.generator d + t₂ • pk) = 0 then t₁ + (ra : ZMod q) else t₁, t₂)
  let fB : T → ZMod q × ZMod q := fun ((t₃, rb), t₄) =>
    (if cm.b + (t₃ • F.generator d + t₄ • z) = 0 then t₃ + (rb : ZMod q) else t₃, t₄)
  let eIn : (BlindingCoins q × (ZMod q)ˣ × (ZMod q)ˣ) ≃ T × T :=
    { toFun := fun (bc, ra, rb) => (((bc.t₁, ra), bc.t₂), ((bc.t₃, rb), bc.t₄))
      invFun := fun (((t₁, ra), t₂), ((t₃, rb), t₄)) => (⟨t₁, t₂, t₃, t₄⟩, ra, rb)
      left_inv := fun ⟨⟨_, _, _, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
  let eOut : (ZMod q × ZMod q) × (ZMod q × ZMod q) ≃ BlindingCoins q :=
    { toFun := fun ((t₁, t₂), (t₃, t₄)) => ⟨t₁, t₂, t₃, t₄⟩
      invFun := fun bc => ((bc.t₁, bc.t₂), (bc.t₃, bc.t₄))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have hlaw : F.pbsIdealNonzeroBlindingCoins d pk z cm =
      (((PMF.uniformOfFintype T).map fA).bind fun a =>
        ((PMF.uniformOfFintype T).map fB).map fun b => (a, b)).map eOut := by
    simp only [pbsIdealNonzeroBlindingCoins, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
    relabel_uniform eIn with p
    simp [eIn, eOut, fA, fB, pbsShiftBlindingCoins]
  rw [hlaw, PMF.map_equiv_apply, PMF.bind_map_prodMk_apply]
  have hA := F.map_shiftBranch_apply d cm.a pk bcStar.t₁ bcStar.t₂
  have hB := F.map_shiftBranch_apply d cm.b z bcStar.t₃ bcStar.t₄
  change ((PMF.uniformOfFintype T).map fA) (bcStar.t₁, bcStar.t₂) *
      ((PMF.uniformOfFintype T).map fB) (bcStar.t₃, bcStar.t₄) = _
  rw [hA, hB]
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  have hqm0 : ((q - 1 : ℕ) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (F.prime_order d).one_lt).ne'
  simp only [blindCommit, add_assoc]
  by_cases ha : cm.a + (bcStar.t₁ • F.generator d + bcStar.t₂ • pk) = 0
  · simp [ha]
  · by_cases hb : cm.b + (bcStar.t₃ • F.generator d + bcStar.t₄ • z) = 0
    · simp [ha, hb]
    · simp only [ha, hb, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rw [← ENNReal.coe_natCast q, ← ENNReal.coe_natCast (q - 1), ← ENNReal.coe_mul,
        ← ENNReal.coe_inv (mul_ne_zero hq0 hqm0), ← ENNReal.coe_mul]
      refine congrArg ((↑) : ℝ≥0 → ℝ≥0∞) ?_
      rw [← mul_inv]
      congr 1
      ring

/-- The blinded real-branch commitment induced by `pbsIdealNonzeroBlindingCoins` is exactly uniform
over `F.Carrier d \ {0}`: every non-identity element (including `F.generator d`) has exact
probability `(F.order d - 1)⁻¹`, and `0` has probability `0`. -/
theorem map_blindCommit_a_pbsIdealNonzeroBlindingCoins_apply (d : F.Desc) (pk z : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (target : F.Carrier d) :
    ((F.pbsIdealNonzeroBlindingCoins d pk z cm).map fun bc =>
      (blindCommit (F.generator d) pk z cm bc).a) target =
      if target = 0 then 0 else ((((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0)) := by
  classical
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  rw [PMF.map_apply, tsum_fintype]
  by_cases ht : target = 0
  · subst ht
    simp only [↓reduceIte]
    exact Finset.sum_eq_zero fun bc _ => by
      by_cases h : (blindCommit (F.generator d) pk z cm bc).a = 0
      · simp [h.symm, F.pbsIdealNonzeroBlindingCoins_apply]
      · simp [Ne.symm h]
  · simp only [ht, ↓reduceIte]
    let e : BlindingCoins q ≃ (ZMod q × ZMod q) × (ZMod q × ZMod q) :=
      ⟨fun bc => ((bc.t₂, bc.t₁), (bc.t₄, bc.t₃)), fun ((t₂, t₁), (t₄, t₃)) => ⟨t₁, t₂, t₃, t₄⟩,
        fun ⟨_, _, _, _⟩ => rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl⟩
    let w : ℝ≥0∞ := ((((q : ℝ≥0) ^ 2 * ((q - 1 : ℕ) : ℝ≥0) ^ 2)⁻¹ : ℝ≥0))
    let fA (t₂ t₁ : ZMod q) : ℝ≥0∞ := if cm.a + t₁ • F.generator d + t₂ • pk = target then 1 else 0
    let fB (t₄ t₃ : ZMod q) : ℝ≥0∞ := if cm.b + t₃ • F.generator d + t₄ • z ≠ 0 then 1 else 0
    rw [Fintype.sum_equiv e _ (fun p => fA p.1.1 p.1.2 * (fB p.2.1 p.2.2 * w)) (fun bc => by
        rw [F.pbsIdealNonzeroBlindingCoins_apply, eq_comm (a := target)]
        dsimp only [e, Equiv.coe_fn_mk, blindCommit, fA, fB]
        by_cases ha : cm.a + bc.t₁ • F.generator d + bc.t₂ • pk = target
        · by_cases hb : cm.b + bc.t₃ • F.generator d + bc.t₄ • z = 0
          · simp only [ha, hb, ne_eq, not_true_eq_false, and_false, ↓reduceIte, ENNReal.coe_zero,
              zero_mul, mul_zero]
          · simp only [ha, hb, ht, ne_eq, not_false_eq_true, and_self, ↓reduceIte, one_mul, w, q]
        · simp only [ha, ↓reduceIte, zero_mul])]
    rw [show (∑ p : (ZMod q × ZMod q) × (ZMod q × ZMod q), fA p.1.1 p.1.2 * (fB p.2.1 p.2.2 * w)) =
        (∑ t₂, ∑ t₁, fA t₂ t₁) * ((∑ t₄, ∑ t₃, fB t₄ t₃) * w) by
      simp only [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]]
    have hlin (a b : F.Carrier d) :
        ∃ c : ZMod q, ∀ t : ZMod q, a + t • F.generator d = b ↔ t = c := by
      obtain ⟨c, hc⟩ := F.smul_generator_surjective d (b - a)
      refine ⟨c, fun t => ?_⟩
      have hsub : a + t • F.generator d - b = (t - c) • F.generator d := by
        rw [sub_smul, show c • F.generator d = b - a from hc]
        abel
      rw [← sub_eq_zero, hsub, smul_eq_zero, or_iff_left (F.generator_ne_zero d), sub_eq_zero]
    have hA (t₂ : ZMod q) : ∑ t₁, fA t₂ t₁ = 1 := by
      obtain ⟨cT, hcT⟩ := hlin (cm.a + t₂ • pk) target
      simp [fA, add_right_comm, hcT]
    have hB (t₄ : ZMod q) : ∑ t₃, fB t₄ t₃ = ((q - 1 : ℕ) : ℝ≥0∞) := by
      obtain ⟨cB, hcB⟩ := hlin (cm.b + t₄ • z) 0
      simp only [fB, add_right_comm, hcB, ne_eq, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ cB),
        Finset.card_univ, ZMod.card]
    simp_rw [hA, hB]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, w]
    have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    have hqm0 : ((q - 1 : ℕ) : ℝ≥0) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (F.prime_order d).one_lt).ne'
    rw [← ENNReal.coe_natCast q, ← ENNReal.coe_natCast (q - 1), ← ENNReal.coe_mul,
      ← ENNReal.coe_mul, ← ENNReal.coe_mul]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by
      dsimp only [q] at hq0 hqm0 ⊢
      field_simp)

/-- The blinded info-branch commitment induced by `pbsIdealNonzeroBlindingCoins` is exactly uniform
over `F.Carrier d \ {0}`: every non-identity element has exact probability `(F.order d - 1)⁻¹`,
and `0` has probability `0`. -/
theorem map_blindCommit_b_pbsIdealNonzeroBlindingCoins_apply (d : F.Desc) (pk z : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (target : F.Carrier d) :
    ((F.pbsIdealNonzeroBlindingCoins d pk z cm).map fun bc =>
      (blindCommit (F.generator d) pk z cm bc).b) target =
      if target = 0 then 0 else ((((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0)) := by
  have hswap :
      (F.pbsIdealNonzeroBlindingCoins d pk z cm).map
        (fun bc => (blindCommit (F.generator d) pk z cm bc).b) =
      (F.pbsIdealNonzeroBlindingCoins d z pk ⟨cm.b, cm.a⟩).map
        (fun bc => (blindCommit (F.generator d) z pk ⟨cm.b, cm.a⟩ bc).a) := by
    let e : (BlindingCoins (F.order d) × (ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ) ≃
        (BlindingCoins (F.order d) × (ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ) :=
      { toFun := fun (bc, ra, rb) => (⟨bc.t₃, bc.t₄, bc.t₁, bc.t₂⟩, rb, ra)
        invFun := fun (bc, rb, ra) => (⟨bc.t₃, bc.t₄, bc.t₁, bc.t₂⟩, ra, rb)
        left_inv := fun ⟨⟨_, _, _, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _, _⟩, _, _⟩ => rfl }
    simp only [pbsIdealNonzeroBlindingCoins, PMF.map_comp]
    relabel_uniform e
  rw [hswap]
  exact F.map_blindCommit_a_pbsIdealNonzeroBlindingCoins_apply d z pk ⟨cm.b, cm.a⟩ target

/-- Word-level blinded challenge `((eps - t₂ - t₄) mod q).bits`. -/
@[expose] def pbsBlindChallengeWord (d : F.Desc) (eps : List Bool)
    (bc : PbsBlindingCoinsWord) : List Bool :=
  let q := F.order d
  ((ofBits eps + (q - ofBits bc.t₂ % q) + (q - ofBits bc.t₄ % q)) % q).bits

/-- Scalar cast of `pbsBlindChallengeWord`. -/
@[simp] theorem pbsBlindChallengeWord_cast (d : F.Desc) (eps : List Bool)
    (bc : PbsBlindingCoinsWord) :
    (ofBits (F.pbsBlindChallengeWord d eps bc) : ZMod (F.order d)) =
      (ofBits eps : ZMod (F.order d)) - ofBits bc.t₂ - ofBits bc.t₄ := by
  simp only [pbsBlindChallengeWord, ofBits_bits, ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_sub_mod_eq_neg, ← sub_eq_add_neg]

/-- Composition polynomial-time certificate for `pbsBlindChallengeWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsBlindChallengeWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {eps : α → List Bool} {bc : α → PbsBlindingCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (heps : ComputableInPolyTime eps encIn encBits)
    (hbc : ComputableInPolyTime bc encIn encPbsBlindingCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsBlindChallengeWord (d p) (eps p) (bc p)) encIn encBits := by
  realize_ppt [pbsBlindChallengeWord]

/-- Word-level signer third-move response `(u - (e - d)*sk, e - d, s, d) mod q`. -/
@[expose] def pbsSignerRespondWord (d : F.Desc) (sk e : List Bool) (sc : PbsSignerCoinsWord) :
    PbsSignerRespWord :=
  let q := F.order d
  let c := (ofBits e + (q - ofBits sc.d % q)) % q
  let r := (ofBits sc.u + (q - (c * ofBits sk) % q)) % q
  ⟨r.bits, c.bits, (ofBits sc.s % q).bits, (ofBits sc.d % q).bits⟩

/-- `pbsSignerRespondWord` matches `PartiallyBlindSig.signerRespond` after decoding. -/
@[simp] theorem decodePbsSignerResp_pbsSignerRespondWord (d : F.Desc) (sk e : List Bool)
    (sc : PbsSignerCoinsWord) :
    F.decodePbsSignerResp d (F.pbsSignerRespondWord d sk e sc) =
      signerRespond (ofBits sk : ZMod (F.order d)) (F.decodePbsSignerCoins d sc) (ofBits e) := by
  ext <;> simp [decodePbsSignerResp, pbsSignerRespondWord, signerRespond, decodePbsSignerCoins,
    ofBits_bits, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg,
    ← sub_eq_add_neg]

/-- Composition polynomial-time certificate for `pbsSignerRespondWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsSignerRespondWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {sk e : α → List Bool} {sc : α → PbsSignerCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hsk : ComputableInPolyTime sk encIn encBits)
    (he : ComputableInPolyTime e encIn encBits)
    (hsc : ComputableInPolyTime sc encIn encPbsSignerCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsSignerRespondWord (d p) (sk p) (e p) (sc p))
      encIn encPbsSignerRespWord := by
  realize_ppt [pbsSignerRespondWord]

/-- Word-level unblinding `(r + t₁, c + t₂, s + t₃, d + t₄) mod q`. -/
@[expose] def pbsUnblindWord (d : F.Desc) (resp : PbsSignerRespWord)
    (bc : PbsBlindingCoinsWord) : PbsSignatureWord :=
  let q := F.order d
  ⟨((ofBits resp.r + ofBits bc.t₁) % q).bits,
   ((ofBits resp.c + ofBits bc.t₂) % q).bits,
   ((ofBits resp.s + ofBits bc.t₃) % q).bits,
   ((ofBits resp.d + ofBits bc.t₄) % q).bits⟩

/-- `pbsUnblindWord` matches `PartiallyBlindSig.unblind` canonically. -/
@[simp] theorem pbsUnblindWord_eq (d : F.Desc) (resp : PbsSignerRespWord)
    (bc : PbsBlindingCoinsWord) :
    F.pbsUnblindWord d resp bc =
      F.toPbsSignatureWord d (unblind (F.decodePbsSignerResp d resp)
        (F.decodePbsBlindingCoins d bc)) := by
  ext <;> simp [pbsUnblindWord, toPbsSignatureWord, unblind, decodePbsSignerResp,
    decodePbsBlindingCoins, encScalar, encNat_apply, ← ZMod.val_natCast, Nat.cast_add]

/-- Composition polynomial-time certificate for `pbsUnblindWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsUnblindWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {resp : α → PbsSignerRespWord} {bc : α → PbsBlindingCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hresp : ComputableInPolyTime resp encIn encPbsSignerRespWord)
    (hbc : ComputableInPolyTime bc encIn encPbsBlindingCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsUnblindWord (d p) (resp p) (bc p))
      encIn encPbsSignatureWord := by
  realize_ppt [pbsUnblindWord]

/-- Word-level verifier commitment reconstruction `(ρ•g + ω•pk, σ•g + δ•z)`. -/
@[expose] def pbsReconCommitWord (d : F.Desc) (pk z : List Bool) (sig : PbsSignatureWord) :
    PbsCommitPairWord :=
  let g := F.encode d (F.generator d)
  ⟨F.add (d, F.smul (d, ofBits sig.rho, g), F.smul (d, ofBits sig.omega, pk)),
   F.add (d, F.smul (d, ofBits sig.sigma, g), F.smul (d, ofBits sig.delta, z))⟩

/-- `pbsReconCommitWord` matches `PartiallyBlindSig.reconCommit` on canonical elements. -/
@[simp] theorem pbsReconCommitWord_encode (d : F.Desc) (u zv : F.Carrier d)
    (sig : PbsSignatureWord) :
    F.pbsReconCommitWord d (F.encode d u) (F.encode d zv) sig =
      F.toPbsCommitPairWord d (reconCommit (F.generator d) u zv (F.decodePbsSignature d sig)) := by
  simp [pbsReconCommitWord, toPbsCommitPairWord, reconCommit, decodePbsSignature,
    F.smul_encode, F.add_encode]

/-- Composition polynomial-time certificate for `pbsReconCommitWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsReconCommitWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z : α → List Bool} {sig : α → PbsSignatureWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encPbsSignatureWord) :
    ComputableInPolyTime (fun p => F.pbsReconCommitWord (d p) (pk p) (z p) (sig p))
      encIn encPbsCommitPairWord := by
  realize_ppt [pbsReconCommitWord]

/-- Boolean check that all four scalar fields of `sig : PbsSignatureWord` satisfy
`ofBits s < F.order d` and `(ofBits s).bits == s`. -/
@[expose] def pbsSigCanonical (d : F.Desc) (sig : PbsSignatureWord) : Bool :=
  (decide (ofBits sig.rho < F.order d) && ((ofBits sig.rho).bits == sig.rho)) &&
  (decide (ofBits sig.omega < F.order d) && ((ofBits sig.omega).bits == sig.omega)) &&
  (decide (ofBits sig.sigma < F.order d) && ((ofBits sig.sigma).bits == sig.sigma)) &&
  (decide (ofBits sig.delta < F.order d) && ((ofBits sig.delta).bits == sig.delta))

/-- Every canonically encoded `toPbsSignatureWord` satisfies `pbsSigCanonical`. -/
@[simp] theorem pbsSigCanonical_toWord (d : F.Desc)
    (sig : Protocols.PartiallyBlindSig.Signature (F.order d)) :
    F.pbsSigCanonical d (F.toPbsSignatureWord d sig) = true := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simp [pbsSigCanonical, toPbsSignatureWord, encScalar, encNat_apply, ofBits_bits, ZMod.val_lt]

/-- `pbsSigCanonical` on `decodeCanonicalPbsSignatureWord raw` checks both canonical wire framing
`encPbsSignatureWord sig == raw` and canonical scalar bounds/bits on `sig`. -/
@[simp] theorem pbsSigCanonical_decodeCanonicalPbsSignatureWord (d : F.Desc) (raw : List Bool) :
    F.pbsSigCanonical d (decodeCanonicalPbsSignatureWord raw) =
      ((encPbsSignatureWord (decoderPbsSignatureWord.decode raw) == raw) &&
        F.pbsSigCanonical d (decoderPbsSignatureWord.decode raw)) := by
  dsimp only [decodeCanonicalPbsSignatureWord]
  cases encPbsSignatureWord (decoderPbsSignatureWord.decode raw) == raw
  · have hf : ((ofBits [false]).bits == [false]) = false := rfl
    simp [pbsSigCanonical, hf]
  · simp

/-- Signature words formed directly from `pbsSignerRespondWord` satisfy `pbsSigCanonical`. -/
@[simp] theorem pbsSigCanonical_pbsSignerRespondWord (d : F.Desc) (sk e : List Bool)
    (sc : PbsSignerCoinsWord) :
    let resp := F.pbsSignerRespondWord d sk e sc
    F.pbsSigCanonical d ⟨resp.r, resp.c, resp.s, resp.d⟩ = true := by
  simp [pbsSigCanonical, pbsSignerRespondWord, ofBits_bits, Nat.mod_lt _ (F.prime_order d).pos]

/-- Composition polynomial-time certificate for `pbsSigCanonical`. -/
@[fun_prop] theorem computableInPolyTime_pbsSigCanonical {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {sig : α → PbsSignatureWord}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsig : ComputableInPolyTime sig encIn encPbsSignatureWord) :
    ComputableInPolyTime (fun p => F.pbsSigCanonical (d p) (sig p)) encIn encBool := by
  have hord := F.computableInPolyTime_order
  realize_ppt [pbsSigCanonical]

/-- Boolean check that all four scalar fields of `resp : PbsSignerRespWord` satisfy
`ofBits s < F.order d` and `(ofBits s).bits == s`. -/
@[expose] def pbsRespCanonical (d : F.Desc) (resp : PbsSignerRespWord) : Bool :=
  F.pbsSigCanonical d ⟨resp.r, resp.c, resp.s, resp.d⟩

/-- Every canonically encoded `toPbsSignerRespWord` satisfies `pbsRespCanonical`. -/
@[simp] theorem pbsRespCanonical_toWord (d : F.Desc) (resp : SignerResp (F.order d)) :
    F.pbsRespCanonical d (F.toPbsSignerRespWord d resp) = true :=
  F.pbsSigCanonical_toWord d ⟨resp.r, resp.c, resp.s, resp.d⟩

/-- Responses produced by `pbsSignerRespondWord` satisfy `pbsRespCanonical`. -/
@[simp] theorem pbsRespCanonical_pbsSignerRespondWord (d : F.Desc) (sk e : List Bool)
    (sc : PbsSignerCoinsWord) :
    F.pbsRespCanonical d (F.pbsSignerRespondWord d sk e sc) = true :=
  F.pbsSigCanonical_pbsSignerRespondWord d sk e sc

/-- Composition polynomial-time certificate for `pbsRespCanonical`. -/
@[fun_prop] theorem computableInPolyTime_pbsRespCanonical {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {resp : α → PbsSignerRespWord}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hresp : ComputableInPolyTime resp encIn encPbsSignerRespWord) :
    ComputableInPolyTime (fun p => F.pbsRespCanonical (d p) (resp p)) encIn encBool := by
  realize_ppt [pbsRespCanonical]

/-- Boolean check that `sk : List Bool` is a canonical nonzero scalar `< F.order d`
(`(sk != []) && F.isScalarWord d sk`). -/
@[expose] def pbsSecretKeyValid (d : F.Desc) (sk : List Bool) : Bool :=
  (sk != []) && F.isScalarWord d sk

/-- On `F.encScalar d x`, `pbsSecretKeyValid` decides `x ≠ 0`. -/
@[simp] theorem pbsSecretKeyValid_encScalar (d : F.Desc) (x : ZMod (F.order d)) :
    F.pbsSecretKeyValid d (F.encScalar d x) = decide (x ≠ 0) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have h0 : F.encScalar d 0 = [] := by
    simp [encScalar, encNat_apply, show (0 : ℕ).bits = [] from rfl]
  simp only [pbsSecretKeyValid, F.isScalarWord_encScalar, Bool.and_true, ← h0]
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, (F.encScalar d).injective.ne_iff]

/-- `pbsSecretKeyValid d sk = true` iff `sk = F.encScalar d x` for a nonzero
`x : ZMod (F.order d)`. -/
theorem pbsSecretKeyValid_eq_true_iff (d : F.Desc) (sk : List Bool) :
    F.pbsSecretKeyValid d sk = true ↔
      ∃ x : ZMod (F.order d), x ≠ 0 ∧ sk = F.encScalar d x := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  rw [pbsSecretKeyValid, Bool.and_eq_true, bne_iff_ne, F.isScalarWord_eq_true_iff]
  refine ⟨fun ⟨hne, x, hx⟩ => ⟨x, fun h => hne ?_, hx⟩, fun ⟨x, hx, hsk⟩ => ?_⟩
  · subst h hx
    simp [encScalar, encNat_apply, show (0 : ℕ).bits = [] from rfl]
  · subst hsk
    have hvalid : F.pbsSecretKeyValid d (F.encScalar d x) = true := by simp [hx]
    exact ⟨bne_iff_ne.mp (Bool.and_eq_true_iff.mp hvalid).1, x, rfl⟩

/-- Composition polynomial-time certificate for `pbsSecretKeyValid`. -/
@[fun_prop] theorem computableInPolyTime_pbsSecretKeyValid {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {sk : α → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encBits) :
    ComputableInPolyTime (fun p => F.pbsSecretKeyValid (d p) (sk p)) encIn encBool := by
  realize_ppt [pbsSecretKeyValid]

/-! ### Fair-coin samplers and native ROM execution -/

/-- Fair-coin sampler of `PbsSignerCoinsWord`: draws nonzero commitment nonce
`u ← F.sampleNonzeroExp n d` and simulated branch scalars `s, dv ← F.sampleExp n d`. -/
@[expose] noncomputable def pbsSampleSignerCoins (n : ℕ) (d : F.Desc) :
    ProbComp PbsSignerCoinsWord := do
  let u ← F.sampleNonzeroExp n d
  let s ← F.sampleExp n d
  let dv ← F.sampleExp n d
  return ⟨(u % F.order d).bits, (s % F.order d).bits, (dv % F.order d).bits⟩

/-- `pbsSampleSignerCoins` is uniform strict PPT. -/
theorem isPPTOn_pbsSampleSignerCoins :
    IsPPTOn (encProd encUnary F.encDesc) encPbsSignerCoinsWord
      (fun input => F.pbsSampleSignerCoins input.1 input.2) := by
  realize_ppt [pbsSampleSignerCoins]

/-- Every `sc` in `(ProbComp.eval (F.pbsSampleSignerCoins n d)).support` has nonzero commitment
nonce `(ofBits sc.u : ZMod (F.order d)) ≠ 0` (so `sc.u ≠ []`). -/
theorem ofBits_u_ne_zero_of_mem_pbsSampleSignerCoins (n : ℕ) (d : F.Desc)
    {sc : PbsSignerCoinsWord}
    (hsc : sc ∈ (ProbComp.eval (F.pbsSampleSignerCoins n d)).support) :
    (ofBits sc.u : ZMod (F.order d)) ≠ 0 := by
  supp_cases hsc [pbsSampleSignerCoins] with ⟨u, hu, s, -, dv, -, rfl⟩
  simp only [ofBits_bits, ZMod.natCast_mod]
  exact F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hu

/-- `pbsSampleSignerCoins` is within `3 / 2 ^ n` of uniform nonzero-nonce
`(ZMod (F.order d))ˣ × ZMod (F.order d) × ZMod (F.order d)` triples. -/
theorem closeTo_pbsSampleSignerCoins_units (n : ℕ) (d : F.Desc) :
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    CloseTo
      ((PMF.uniformOfFintype ((ZMod (F.order d))ˣ × ZMod (F.order d) × ZMod (F.order d))).map
        fun (u, s, dv) => F.toPbsSignerCoinsWord d ⟨(u : ZMod (F.order d)), s, dv⟩)
      (ProbComp.eval (F.pbsSampleSignerCoins n d)) (3 / 2 ^ n : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hu := (F.closeTo_sampleNonzeroExp_units n d).symm
  have h1 := F.closeTo_uniform_sampleExp n d
  convert hu.bind fun u _ => h1.bind fun s _ =>
    h1.map fun dv => F.toPbsSignerCoinsWord d ⟨u, s, dv⟩ using 1
  · relabel_uniform
      (Equiv.refl ((ZMod (F.order d))ˣ × ZMod (F.order d) × ZMod (F.order d)))
  · simp only [pbsSampleSignerCoins, pmf_norm, toPbsSignerCoinsWord, encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_natCast, ← PMF.bind_pure_comp]
  · exact_mod_cast (by ring : (3 / 2 ^ n : ℝ≥0) = 1 / 2 ^ n + (1 / 2 ^ n + 1 / 2 ^ n))

/-- `pbsSampleSignerCoins` is within `(F.order d)⁻¹ + 3 / 2 ^ n` of uniform
`ZMod (F.order d)` triples. -/
theorem closeTo_pbsSampleSignerCoins (n : ℕ) (d : F.Desc) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        fun (u, s, dv) => F.toPbsSignerCoinsWord d ⟨u, s, dv⟩)
      (ProbComp.eval (F.pbsSampleSignerCoins n d))
      ((F.order d : ℝ≥0)⁻¹ + 3 / 2 ^ n : ℝ≥0) := by
  have hu := F.closeTo_sampleNonzeroExp_uniform n d
  have h1 := F.closeTo_uniform_sampleExp n d
  convert hu.bind fun u _ => h1.bind fun s _ =>
    h1.map fun dv => F.toPbsSignerCoinsWord d ⟨u, s, dv⟩ using 1
  · relabel_uniform (Equiv.refl (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))
  · simp only [pbsSampleSignerCoins, pmf_norm, toPbsSignerCoinsWord, encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_natCast, ← PMF.bind_pure_comp]
  · exact_mod_cast (by ring :
      ((F.order d : ℝ≥0)⁻¹ + 3 / 2 ^ n : ℝ≥0) =
        ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n) + (1 / 2 ^ n + 1 / 2 ^ n))

/-- Fair-coin `sampleExp` sampler of `PbsBlindingCoinsWord` (`4` exponent draws). -/
noncomputable def pbsSampleBlindingCoins (n : ℕ) (d : F.Desc) :
    ProbComp PbsBlindingCoinsWord := do
  let t₁ ← F.sampleExp n d
  let t₂ ← F.sampleExp n d
  let t₃ ← F.sampleExp n d
  let t₄ ← F.sampleExp n d
  return ⟨(t₁ % F.order d).bits, (t₂ % F.order d).bits,
    (t₃ % F.order d).bits, (t₄ % F.order d).bits⟩

/-- `pbsSampleBlindingCoins` is uniform strict PPT. -/
theorem isPPTOn_pbsSampleBlindingCoins :
    IsPPTOn (encProd encUnary F.encDesc) encPbsBlindingCoinsWord
      (fun input => F.pbsSampleBlindingCoins input.1 input.2) := by
  realize_ppt [pbsSampleBlindingCoins]

/-- Ideal uniform law of encoded blinding coins. -/
@[expose] noncomputable def pbsIdealBlindingCoins (d : F.Desc) : PMF PbsBlindingCoinsWord :=
  (PMF.uniformOfFintype (BlindingCoins (F.order d))).map (F.toPbsBlindingCoinsWord d)

/-- `pbsSampleBlindingCoins` is within `4 / 2 ^ n` of `pbsIdealBlindingCoins`. -/
theorem closeTo_pbsSampleBlindingCoins (n : ℕ) (d : F.Desc) :
    CloseTo (F.pbsIdealBlindingCoins d) (ProbComp.eval (F.pbsSampleBlindingCoins n d))
      (4 / 2 ^ n : ℝ≥0) := by
  have h1 := F.closeTo_uniform_sampleExp n d
  convert h1.bind fun t₁ _ => h1.bind fun t₂ _ => h1.bind fun t₃ _ =>
    h1.map fun t₄ => F.toPbsBlindingCoinsWord d ⟨t₁, t₂, t₃, t₄⟩ using 1
  · rw [pbsIdealBlindingCoins]
    relabel_uniform (⟨fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, fun x => (x.t₁, x.t₂, x.t₃, x.t₄),
      fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩ : _ ≃ BlindingCoins (F.order d))
  · simp only [pbsSampleBlindingCoins, pmf_norm, toPbsBlindingCoinsWord, encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_natCast, ← PMF.bind_pure_comp]
  · exact_mod_cast (by ring : (4 / 2 ^ n : ℝ≥0) = 1 / 2 ^ n + (1 / 2 ^ n + (1 / 2 ^ n + 1 / 2 ^ n)))

/-- Input record `(secParam, desc, pk, tag, cm)` of `pbsSampleNonzeroBlindingCoins`. -/
@[ext] structure PbsBlindingInput (F : PrimeOrderGroupFamily) where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Signer public key word. -/
  pk : List Bool
  /-- Shared public info tag word. -/
  tag : List Bool
  /-- Signer commitment pair word. -/
  cm : PbsCommitPairWord

/-- Encoding of `PbsBlindingInput F`. -/
enc_structure encPbsBlindingInput (F : PrimeOrderGroupFamily) : PbsBlindingInput F where
  secParam : encUnary, desc : (F.encDesc), pk : encBits, tag : encBits, cm : encPbsCommitPairWord

/-- Fair-coin strict-PPT sampler of non-identity blinding coins (`4` `sampleExp` draws plus `2`
`sampleNonzeroExp` shift draws), applying `pbsShiftBlindingCoinsWord` to ensure non-identity
blinded commitments on both OR branches without bias. -/
@[expose] noncomputable def pbsSampleNonzeroBlindingCoins (n : ℕ) (d : F.Desc)
    (pk z : List Bool) (cm : PbsCommitPairWord) : ProbComp PbsBlindingCoinsWord := do
  let bc ← F.pbsSampleBlindingCoins n d
  let ra ← F.sampleNonzeroExp n d
  let rb ← F.sampleNonzeroExp n d
  return F.pbsShiftBlindingCoinsWord d pk z cm bc (ra % F.order d).bits (rb % F.order d).bits

/-- `pbsSampleNonzeroBlindingCoins` is uniform strict PPT. -/
theorem isPPTOn_pbsSampleNonzeroBlindingCoins :
    IsPPTOn (encPbsBlindingInput F) encPbsBlindingCoinsWord
      (fun p => F.pbsSampleNonzeroBlindingCoins p.secParam p.desc p.pk p.tag p.cm) := by
  have hs := F.isPPTOn_pbsSampleBlindingCoins
  have hn := F.isPPTOn_sampleNonzeroExp
    (n := fun p : PbsBlindingInput F => p.secParam)
    (d := fun p : PbsBlindingInput F => p.desc) (by fun_prop) (by fun_prop)
  realize_ppt [pbsSampleNonzeroBlindingCoins]

/-- Every `bc` in `(ProbComp.eval (F.pbsSampleNonzeroBlindingCoins n d (F.encode d u)
(F.encode d zv) (F.toPbsCommitPairWord d cm))).support` yields non-identity blinded commitments on
both OR branches. -/
theorem blindCommit_ne_zero_of_mem_pbsSampleNonzeroBlindingCoins (n : ℕ) (d : F.Desc)
    (u zv : F.Carrier d) (cm : CommitPair (F.Carrier d)) {bc : PbsBlindingCoinsWord}
    (hbc : bc ∈ (ProbComp.eval (F.pbsSampleNonzeroBlindingCoins n d (F.encode d u)
      (F.encode d zv) (F.toPbsCommitPairWord d cm))).support) :
    (blindCommit (F.generator d) u zv cm (F.decodePbsBlindingCoins d bc)).a ≠ 0 ∧
      (blindCommit (F.generator d) u zv cm (F.decodePbsBlindingCoins d bc)).b ≠ 0 := by
  supp_cases hbc [pbsSampleNonzeroBlindingCoins] with ⟨bcRaw, -, ra, hra, rb, hrb, rfl⟩
  rw [F.decodePbsBlindingCoins_pbsShiftBlindingCoinsWord]
  have hra0 : (ofBits (ra % F.order d).bits : ZMod (F.order d)) ≠ 0 := by
    simpa only [ofBits_bits, ZMod.natCast_mod] using
      F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hra
  have hrb0 : (ofBits (rb % F.order d).bits : ZMod (F.order d)) ≠ 0 := by
    simpa only [ofBits_bits, ZMod.natCast_mod] using
      F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hrb
  exact ⟨F.blindCommit_a_pbsShiftBlindingCoins_ne_zero d u zv cm _ hra0 _,
    F.blindCommit_b_pbsShiftBlindingCoins_ne_zero d u zv cm _ _ hrb0⟩

/-- `pbsSampleNonzeroBlindingCoins` is within `6 / 2 ^ n` of `pbsIdealNonzeroBlindingCoins`
encoded via `toPbsBlindingCoinsWord`. -/
theorem closeTo_pbsSampleNonzeroBlindingCoins (n : ℕ) (d : F.Desc) (u zv : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) :
    CloseTo ((F.pbsIdealNonzeroBlindingCoins d u zv cm).map (F.toPbsBlindingCoinsWord d))
      (ProbComp.eval (F.pbsSampleNonzeroBlindingCoins n d (F.encode d u) (F.encode d zv)
        (F.toPbsCommitPairWord d cm)))
      (6 / 2 ^ n : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hbc := F.closeTo_pbsSampleBlindingCoins n d
  have hu := (F.closeTo_sampleNonzeroExp_units n d).symm
  convert hbc.bind fun bcW _ => hu.bind fun ra _ => hu.map fun rb =>
      F.pbsShiftBlindingCoinsWord d (F.encode d u) (F.encode d zv) (F.toPbsCommitPairWord d cm)
        bcW (F.encScalar d ra) (F.encScalar d rb) using 1
  · simp only [pbsIdealNonzeroBlindingCoins, pbsIdealBlindingCoins, pmf_norm,
      Function.comp_def, ← PMF.bind_pure_comp, F.pbsShiftBlindingCoinsWord_toWord]
    relabel_uniform (Equiv.refl (BlindingCoins (F.order d) × (ZMod (F.order d))ˣ ×
      (ZMod (F.order d))ˣ))
  · simp only [pbsSampleNonzeroBlindingCoins, pmf_norm, encScalar, Function.Embedding.coeFn_mk,
      encNat_apply, ZMod.val_natCast, ← PMF.bind_pure_comp]
  · exact_mod_cast (by ring : (6 / 2 ^ n : ℝ≥0) = 4 / 2 ^ n + (1 / 2 ^ n + 1 / 2 ^ n))

/-- Static-info key generation: draw independent nonzero secret and public-tag exponents
`sk ← F.sampleNonzeroExp n d` and `α ← F.sampleNonzeroExp n d`, set
`pk := F.smul (d, sk, F.encode d (F.generator d))` and
`z := F.smul (d, α, F.encode d (F.generator d))`, and return
`(encPbsKeyPairWord (pk, z), encPbsKeyPairWord ((sk % F.order d).bits, z))`. -/
@[expose] noncomputable def pbsStaticInfoKeyGen (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool × List Bool) := do
  let sk ← F.sampleNonzeroExp n d
  let α ← F.sampleNonzeroExp n d
  let g := F.encode d (F.generator d)
  let z := F.smul (d, α, g)
  return (encPbsKeyPairWord (F.smul (d, sk, g), z), encPbsKeyPairWord ((sk % F.order d).bits, z))

/-- `pbsStaticInfoKeyGen` is uniform strict PPT. -/
theorem isPPTOn_pbsStaticInfoKeyGen :
    IsPPTOn (encProd encUnary F.encDesc) encPbsKeyPairWord
      (fun input => F.pbsStaticInfoKeyGen input.1 input.2) := by
  realize_ppt [pbsStaticInfoKeyGen]

/-- Every key pair in the support of `pbsStaticInfoKeyGen` consists of canonical non-identity
group elements `pk = F.encode d (x • F.generator d)` and `z = F.encode d (α • F.generator d)` with
`x ≠ 0` and `α ≠ 0`, paired with canonical secret scalar `F.encScalar d x`. -/
theorem exists_of_mem_support_pbsStaticInfoKeyGen (n : ℕ) (d : F.Desc)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.pbsStaticInfoKeyGen n d)).support) :
    ∃ x α : ZMod (F.order d), x ≠ 0 ∧ α ≠ 0 ∧
      x • F.generator d ≠ 0 ∧ α • F.generator d ≠ 0 ∧
      keys = (encPbsKeyPairWord
          (F.encode d (x • F.generator d), F.encode d (α • F.generator d)),
        encPbsKeyPairWord (F.encScalar d x, F.encode d (α • F.generator d))) := by
  supp_cases hkeys [pbsStaticInfoKeyGen] with ⟨sk, hsk, α, hα, rfl⟩
  have hsk0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hsk
  have hα0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hα
  refine ⟨sk, α, hsk0, hα0, smul_ne_zero hsk0 (F.generator_ne_zero d),
    smul_ne_zero hα0 (F.generator_ne_zero d), ?_⟩
  simp [F.smul_encode, encScalar, encNat_apply, ZMod.val_natCast]

/-- Ideal uniform nonzero static-info key generation. -/
private noncomputable def pbsStaticInfoIdealKeyGen (d : F.Desc) :
    PMF (List Bool × List Bool) :=
  (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x =>
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun α =>
      (encPbsKeyPairWord
          (F.encode d ((x : ZMod (F.order d)) • F.generator d),
            F.encode d ((α : ZMod (F.order d)) • F.generator d)),
        encPbsKeyPairWord
          (F.encScalar d (x : ZMod (F.order d)),
            F.encode d ((α : ZMod (F.order d)) • F.generator d)))

/-- `pbsStaticInfoKeyGen` is within `2 / 2 ^ n` of `pbsStaticInfoIdealKeyGen`. -/
private theorem closeTo_pbsStaticInfoKeyGen (n : ℕ) (d : F.Desc) :
    CloseTo (F.pbsStaticInfoIdealKeyGen d) (ProbComp.eval (F.pbsStaticInfoKeyGen n d))
      (2 / 2 ^ n : ℝ≥0) := by
  have h1 := (F.closeTo_sampleNonzeroExp_units n d).symm
  convert h1.bind (fun x _ => h1.map fun α =>
    (encPbsKeyPairWord (F.encode d (x • F.generator d), F.encode d (α • F.generator d)),
      encPbsKeyPairWord (F.encScalar d x, F.encode d (α • F.generator d)))) using 1
  · simp [pbsStaticInfoIdealKeyGen, pmf_norm, ← PMF.bind_pure_comp]
  · simp [pbsStaticInfoKeyGen, pmf_norm, F.smul_encode, encScalar, encNat_apply, ZMod.val_natCast]
  · exact_mod_cast (by ring : (2 / 2 ^ n : ℝ≥0) = 1 / 2 ^ n + 1 / 2 ^ n)

/-! ### Static-info word-ROM and native-ROM schemes -/

/-- Witness-indistinguishable Schnorr-OR Sigma protocol for Abe-Okamoto static-info signatures
with non-identity commitments on both OR branches (`t.2.a ≠ 0` and `t.2.b ≠ 0`). -/
@[expose] noncomputable def pbsWordSigma (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    SigmaProtocol (ZMod (F.order d) ⊕ ZMod (F.order d)) (F.Carrier d × F.Carrier d)
      (F.Carrier d × CommitPair (F.Carrier d)) (BitString m) PbsSignatureWord where
  State := SignerCoins (F.order d)
  commit w y :=
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    (PMF.uniformOfFintype
      ((ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ × ZMod (F.order d))).map
      fun (u, v, d') =>
        match w with
        | .inl _ =>
          let α := Classical.choose (F.smul_generator_surjective d y.2)
          let sc : SignerCoins (F.order d) :=
            ⟨(u : ZMod (F.order d)), (v : ZMod (F.order d)) - d' * α, d'⟩
          ((y.2, signerCommit (F.generator d) y.2 sc), sc)
        | .inr _ =>
          let x := Classical.choose (F.smul_generator_surjective d y.1)
          let sc : SignerCoins (F.order d) :=
            ⟨(u : ZMod (F.order d)) - d' * x, d', (v : ZMod (F.order d))⟩
          ((y.2, ⟨sc.u • F.generator d + sc.s • y.1, sc.d • F.generator d⟩), sc)
  respond w _ sc eps :=
    match w with
    | .inl x =>
      let resp := signerRespond x sc (F.challengeEmbedding d hm eps)
      F.toPbsSignatureWord d ⟨resp.r, resp.c, resp.s, resp.d⟩
    | .inr α =>
      let d' := F.challengeEmbedding d hm eps - sc.s
      let s' := sc.d - d' * α
      F.toPbsSignatureWord d ⟨sc.u, sc.s, s', d'⟩
  verify y t eps sigW :=
    let sig := F.decodePbsSignature d sigW
    F.pbsSigCanonical d sigW &&
      decide (t.1 = y.2 ∧ t.2.a ≠ 0 ∧ t.2.b ≠ 0 ∧ reconCommit (F.generator d) y.1 y.2 sig = t.2 ∧
        sig.omega + sig.delta = F.challengeEmbedding d hm eps)

/-- Witness relation `(inl x, (pk, z)) ↦ x•g = pk`, `(inr α, (pk, z)) ↦ α•g = z`. -/
@[expose] def PbsOrWitnessRel (d : F.Desc) :
    (ZMod (F.order d) ⊕ ZMod (F.order d)) → (F.Carrier d × F.Carrier d) → Prop
  | .inl x, (pk, _) => x • F.generator d = pk
  | .inr α, (_, z) => α • F.generator d = z

noncomputable instance (d : F.Desc) : DecidableRel (F.PbsOrWitnessRel d) :=
  fun _ _ => Classical.propDecidable _

/-- Characterization of `pbsWordSigma` acceptance. -/
theorem pbsWordSigma_accepts_iff (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (y : F.Carrier d × F.Carrier d) (t : F.Carrier d × CommitPair (F.Carrier d))
    (eps : BitString m) (sigW : PbsSignatureWord) :
    (F.pbsWordSigma d hm).Accepts y t eps sigW ↔
      F.pbsSigCanonical d sigW = true ∧
        t.1 = y.2 ∧ t.2.a ≠ 0 ∧ t.2.b ≠ 0 ∧
        reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW) = t.2 ∧
        (F.decodePbsSignature d sigW).omega + (F.decodePbsSignature d sigW).delta =
          F.challengeEmbedding d hm eps := by
  simp only [SigmaProtocol.Accepts, pbsWordSigma, Bool.and_eq_true, decide_eq_true_eq]

/-- `pbsWordSigma` is complete for `PbsOrWitnessRel`. -/
theorem pbsWordSigma_complete (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordSigma d hm).Complete (F.PbsOrWitnessRel d) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hshift (y : F.Carrier d) (c : ZMod (F.order d)) (hc : c • F.generator d = y)
      (u : (ZMod (F.order d))ˣ) (d' : ZMod (F.order d)) :
      ((u : ZMod (F.order d)) - d' * c) • F.generator d + d' • y =
        (u : ZMod (F.order d)) • F.generator d := by
    rw [← hc, ← mul_smul, ← add_smul, sub_add_cancel]
  intro w ⟨pk, z⟩ hw eps tr hmem
  rcases w with x | α <;>
    (simp only [SigmaProtocol.transcript, pbsWordSigma, pmf_norm] at hmem
     rcases (PMF.mem_support_map_iff _ _ _).mp hmem with ⟨⟨u, v, d'⟩, -, rfl⟩
     dsimp only [PbsOrWitnessRel] at hw
     subst hw)
  · simp only [pbsWordSigma_accepts_iff, pbsSigCanonical_toWord, decodePbsSignature_toWord,
      reconCommit, signerRespond, signerCommit, CommitPair.mk.injEq, sub_add_cancel, true_and,
      and_true]
    exact ⟨smul_ne_zero u.ne_zero (F.generator_ne_zero d),
      hshift z _ (Classical.choose_spec (F.smul_generator_surjective d z)) v d' ▸
        smul_ne_zero v.ne_zero (F.generator_ne_zero d),
      by rw [← mul_smul, ← add_smul, sub_add_cancel]⟩
  · simp only [pbsWordSigma_accepts_iff, pbsSigCanonical_toWord, decodePbsSignature_toWord,
      reconCommit, CommitPair.mk.injEq,
      hshift pk _ (Classical.choose_spec (F.smul_generator_surjective d pk)) u d',
      add_sub_cancel, true_and, and_true]
    exact ⟨smul_ne_zero u.ne_zero (F.generator_ne_zero d),
      smul_ne_zero v.ne_zero (F.generator_ne_zero d),
      by rw [← mul_smul, ← add_smul, sub_add_cancel]⟩

/-- Witness-free OR simulator for `pbsWordSigma` preserving non-identity commitments on both OR
branches (`recon.a ≠ 0` and `recon.b ≠ 0`). -/
@[expose] noncomputable def pbsWordSimulate (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (y : F.Carrier d × F.Carrier d) (eps : BitString m) :
    PMF ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) :=
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let x := Classical.choose (F.smul_generator_surjective d y.1)
  let α := Classical.choose (F.smul_generator_surjective d y.2)
  (PMF.uniformOfFintype ((ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ × ZMod (F.order d))).map
    fun (u, v, omega) =>
      let rho := (u : ZMod (F.order d)) - omega * x
      let delta := F.challengeEmbedding d hm eps - omega
      let sigma := (v : ZMod (F.order d)) - delta * α
      let sig : Protocols.PartiallyBlindSig.Signature (F.order d) := ⟨rho, omega, sigma, delta⟩
      ((y.2, reconCommit (F.generator d) y.1 y.2 sig), F.toPbsSignatureWord d sig)

/-- `pbsWordSigma` satisfies exact `SpecialHVZK` with `pbsWordSimulate`. -/
theorem pbsWordSigma_specialHVZK (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordSigma d hm).SpecialHVZK (F.PbsOrWitnessRel d) (F.pbsWordSimulate d hm) where
  accepts y eps tr hmem := by
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    supp_cases hmem [pbsWordSimulate] with ⟨⟨u, v, omega⟩, -, rfl⟩
    set x := Classical.choose (F.smul_generator_surjective d y.1)
    have hx : x • F.generator d = y.1 := Classical.choose_spec (F.smul_generator_surjective d y.1)
    set α := Classical.choose (F.smul_generator_surjective d y.2)
    have hα : α • F.generator d = y.2 := Classical.choose_spec (F.smul_generator_surjective d y.2)
    have hua : ((u : ZMod (F.order d)) - omega * x) • F.generator d + omega • y.1 =
        (u : ZMod (F.order d)) • F.generator d := by
      rw [← hx, ← mul_smul, ← add_smul, sub_add_cancel]
    have hvb : ((v : ZMod (F.order d)) - (F.challengeEmbedding d hm eps - omega) * α) •
        F.generator d + (F.challengeEmbedding d hm eps - omega) • y.2 =
        (v : ZMod (F.order d)) • F.generator d := by
      rw [← hα, ← mul_smul, ← add_smul, sub_add_cancel]
    simp only [pbsWordSigma_accepts_iff, pbsSigCanonical_toWord, decodePbsSignature_toWord,
      reconCommit, hua, hvb, add_sub_cancel, true_and, and_true]
    exact ⟨smul_ne_zero u.ne_zero (F.generator_ne_zero d),
      smul_ne_zero v.ne_zero (F.generator_ne_zero d)⟩
  transcript_eq w y hw eps := by
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    rcases y with ⟨pk, z⟩
    set c₀ := F.challengeEmbedding d hm eps
    let T := (ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ × ZMod (F.order d)
    simp only [SigmaProtocol.transcript, pbsWordSimulate, pbsWordSigma]
    symm
    rcases w with x | α
    · dsimp only [PbsOrWitnessRel] at hw
      have hxEq : Classical.choose (F.smul_generator_surjective d pk) = x :=
        F.smul_generator_injective d
          ((Classical.choose_spec (F.smul_generator_surjective d pk)).trans hw.symm)
      relabel_uniform (⟨fun (u, v, d') => (u, v, c₀ - d'),
        fun (u, v, c) => (u, v, c₀ - c), fun ⟨_, _, _⟩ => by simp only [sub_sub_cancel],
        fun ⟨_, _, _⟩ => by simp only [sub_sub_cancel]⟩ : T ≃ T) with abc
      rcases abc with ⟨u, v, d'⟩
      simp only [Equiv.coe_fn_mk, Prod.mk.injEq, CommitPair.mk.injEq,
        signerCommit, reconCommit, signerRespond, c₀, hxEq, sub_sub_cancel, true_and, and_true]
      subst hw
      module
    · dsimp only [PbsOrWitnessRel] at hw
      have hαEq : Classical.choose (F.smul_generator_surjective d z) = α :=
        F.smul_generator_injective d
          ((Classical.choose_spec (F.smul_generator_surjective d z)).trans hw.symm)
      relabel_uniform (Equiv.refl T) with abc
      rcases abc with ⟨u, v, d'⟩
      simp only [Equiv.refl_apply, Prod.mk.injEq, CommitPair.mk.injEq,
        reconCommit, hαEq, true_and, and_true]
      subst hw
      module

/-- Two-fork OR-branch extractor for `pbsWordSigma`. -/
@[expose] noncomputable def pbsWordExtract (d : F.Desc) {m : ℕ} (_ : 2 ^ m ≤ F.order d)
    (_ : F.Carrier d × F.Carrier d) (_ : F.Carrier d × CommitPair (F.Carrier d))
    (_ : BitString m) (sigW₁ : PbsSignatureWord) (_ : BitString m) (sigW₂ : PbsSignatureWord) :
    ZMod (F.order d) ⊕ ZMod (F.order d) :=
  let s₁ := F.decodePbsSignature d sigW₁
  let s₂ := F.decodePbsSignature d sigW₂
  if s₁.omega ≠ s₂.omega then
    .inl (extractDlog s₁.rho s₁.omega s₂.rho s₂.omega)
  else
    .inr (extractDlog s₁.sigma s₁.delta s₂.sigma s₂.delta)

/-- `pbsWordSigma` satisfies `SpecialSoundness` via `PartiallyBlindSig.extract_witness_of_fork`
and `inv_sub_mul_sub_smul_eq_of_smul_add_smul_eq`. -/
theorem pbsWordSigma_specialSoundness (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordSigma d hm).SpecialSoundness (F.PbsOrWitnessRel d) (F.pbsWordExtract d hm) := by
  intro ⟨pk, z⟩ ⟨z', cm'⟩ eps₁ sigW₁ eps₂ sigW₂ hne hv₁ hv₂
  obtain ⟨-, rfl, -, -, hrec₁, hchal₁⟩ := (F.pbsWordSigma_accepts_iff d hm _ _ _ _).mp hv₁
  obtain ⟨-, -, -, -, hrec₂, hchal₂⟩ := (F.pbsWordSigma_accepts_iff d hm _ _ _ _).mp hv₂
  have hrecon := hrec₁.trans hrec₂.symm
  dsimp only [pbsWordExtract]
  split_ifs with hω
  · exact inv_sub_mul_sub_smul_eq_of_smul_add_smul_eq (congrArg CommitPair.a hrecon) hω
  · exact (extract_witness_of_fork hrecon
      (hchal₁ ▸ hchal₂ ▸ (F.challengeEmbedding d hm).injective.ne hne)).elim
      (fun h => absurd h.1 hω) And.right

/-- Unpredictable commitments for `pbsWordSigma`: `≤ (F.order d - 1)⁻¹` via the `a`-commitment. -/
theorem pbsWordSigma_commit_map_fst_le (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (w : ZMod (F.order d) ⊕ ZMod (F.order d)) (y : F.Carrier d × F.Carrier d)
    (t : F.Carrier d × CommitPair (F.Carrier d)) :
    ((F.pbsWordSigma d hm).commit w y).map Prod.fst t ≤ ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  classical
  have hsmul (g : F.Carrier d) :
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
        (fun u : (ZMod (F.order d))ˣ => (u : ZMod (F.order d)) • F.generator d)) g ≤
        ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply]
    rcases em (∃ a : (ZMod (F.order d))ˣ, (a : ZMod (F.order d)) • F.generator d = g)
      with ⟨a, rfl⟩ | hg
    · rw [tsum_eq_single a]
      · simp only [↓reduceIte, PMF.uniformOfFintype_apply, ZMod.card_units, le_rfl]
      · intro b hb
        simp only [(F.smul_generator_injective d).eq_iff, Units.val_inj, hb.symm, ↓reduceIte]
    · simp only [show ∀ a : (ZMod (F.order d))ˣ, g ≠ (a : ZMod (F.order d)) • F.generator d from
        fun a h => hg ⟨a, h.symm⟩, ↓reduceIte, tsum_zero, zero_le]
  refine (PMF.le_map_apply _ (fun p => p.2.a) t).trans ?_
  have hproj :
      (((F.pbsWordSigma d hm).commit w y).map Prod.fst).map (fun p => p.2.a) =
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
          (fun u : (ZMod (F.order d))ˣ => (u : ZMod (F.order d)) • F.generator d) := by
    cases w with
    | inl _ =>
      simpa only [pbsWordSigma, signerCommit, PMF.map_comp, Function.comp_def] using
        (PMF.map_comp (f := Prod.fst) (g := fun u : (ZMod (F.order d))ˣ =>
            (u : ZMod (F.order d)) • F.generator d)
          (PMF.uniformOfFintype
            ((ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ × ZMod (F.order d)))).symm.trans
          (by rw [PMF.uniformOfFintype_prod_map_fst])
    | inr _ =>
      have hx : Classical.choose (F.smul_generator_surjective d y.1) • F.generator d = y.1 :=
        Classical.choose_spec (F.smul_generator_surjective d y.1)
      have hfn : (fun p : (ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ × ZMod (F.order d) =>
          ((p.1 : ZMod (F.order d)) - p.2.2 * Classical.choose (F.smul_generator_surjective d y.1))
            • F.generator d + p.2.2 • y.1) =
          (fun u : (ZMod (F.order d))ˣ => (u : ZMod (F.order d)) • F.generator d) ∘ Prod.fst := by
        funext ⟨u, v, d'⟩
        dsimp only [Function.comp_def]
        rw [sub_smul, mul_smul, hx, sub_add_cancel]
      rw [pbsWordSigma]
      dsimp only
      rw [PMF.map_comp, PMF.map_comp]
      change PMF.map (fun p : (ZMod (F.order d))ˣ × (ZMod (F.order d))ˣ × ZMod (F.order d) =>
        ((p.1 : ZMod (F.order d)) - p.2.2 * Classical.choose (F.smul_generator_surjective d y.1)) •
          F.generator d + p.2.2 • y.1) _ = _
      rw [hfn, ← PMF.map_comp, PMF.uniformOfFintype_prod_map_fst]
  exact hproj ▸ hsmul t.2.a

/-- Injective ROM hash embedding mapping `(msg, (z, cm'))` to `encPbsHashInput (cm', z, msg)`. -/
@[expose] def pbsHashPointEmbedding (d : F.Desc) :
    (List Bool × (F.Carrier d × CommitPair (F.Carrier d))) ↪ List Bool where
  toFun := fun (msg, (z, cm)) =>
    encPbsHashInput (F.toPbsCommitPairWord d cm, F.encode d z, msg)
  inj' := fun (msg₁, (z₁, cm₁)) (msg₂, (z₂, cm₂)) h => by
    obtain ⟨hcm, hzm⟩ := Prod.mk.inj (encPbsHashInput.injective h)
    obtain ⟨hz, hmsg⟩ := Prod.mk.inj hzm
    exact Prod.ext hmsg (Prod.ext (F.encode_injective d hz) (CommitPair.ext
      (F.encode_injective d (congrArg PbsCommitPairWord.a hcm))
      (F.encode_injective d (congrArg PbsCommitPairWord.b hcm))))

/-- Ideal static-info witness-statement key generator over uniform units `((x, α_z) ← units)`. -/
@[expose] noncomputable def pbsIdealWitnessKeyGen (d : F.Desc) :
    PMF ((ZMod (F.order d) ⊕ ZMod (F.order d)) × (F.Carrier d × F.Carrier d)) :=
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x =>
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun α =>
      (.inl (x : ZMod (F.order d)),
        ((x : ZMod (F.order d)) • F.generator d, (α : ZMod (F.order d)) • F.generator d))

theorem mem_support_pbsIdealWitnessKeyGen (d : F.Desc)
    {key : (ZMod (F.order d) ⊕ ZMod (F.order d)) × (F.Carrier d × F.Carrier d)}
    (h : key ∈ (F.pbsIdealWitnessKeyGen d).support) : F.PbsOrWitnessRel d key.1 key.2 := by
  supp_cases h [pbsIdealWitnessKeyGen]
  rfl

/-- Canonical word-ROM Fiat–Shamir instantiation of Abe–Okamoto static-info signatures. -/
@[expose] noncomputable def pbsWordROMScheme (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    ROMSignature.Scheme (F.Carrier d × F.Carrier d)
      ((ZMod (F.order d) ⊕ ZMod (F.order d)) × (F.Carrier d × F.Carrier d))
      (List Bool) ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord)
      (List Bool) (BitString m) :=
  fiatShamir (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) (F.pbsIdealWitnessKeyGen d)

/-- Word-ROM scheme correctness. -/
theorem pbsWordROMScheme_correct (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordROMScheme d hm).Correct :=
  fiatShamir_correct (F.pbsHashPointEmbedding d) (F.pbsWordSigma_complete d hm)
    fun _ h => F.mem_support_pbsIdealWitnessKeyGen d h

/-- Adapt a word forger `A` to the canonical statement `(pk, z)` and `(T × Z)` output of
`pbsWordROMScheme`. Non-canonically framed raw signature words decode to the rejected sentinel
`⟨[false], [], [], []⟩` via `decodeCanonicalPbsSignatureWord`. -/
@[expose] def pbsDecodedForger (d : F.Desc) {Digest : Type}
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest) :
    Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) Digest where
  Coins := A.Coins
  coins := A.coins
  forge y coins :=
    (fun out : List Bool × List Bool =>
      let sigW := decodeCanonicalPbsSignatureWord out.2
      let cm := reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW)
      (out.1, ((y.2, cm), sigW))) <$>
    OracleComp.interpret (OracleComp.sumHandler
      (fun msg => (fun s : _ × PbsSignatureWord => encPbsSignatureWord s.2) <$>
        OracleComp.query (spec := ForgerSpec _ _ _ Digest) (Sum.inl msg))
      (fun word => OracleComp.query (spec := ForgerSpec _ _ _ Digest) (Sum.inr word)))
      (A.forge (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coins)

/-- Preserves both call budgets of any word forger. -/
theorem callBounded_pbsDecodedForger (d : F.Desc) {Digest : Type}
    {A : Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) : (F.pbsDecodedForger d A).CallBounded Qs Qro := by
  intro y coins
  refine ⟨?_, ?_⟩ <;> exact (isCostBounded_map_iff _ _ _).mpr <|
    IsCostBounded.interpret (fun q => by
      cases q <;> [exact (isCostBounded_map_iff _ _ _).mpr (.query _); exact .query _])
      (by first | exact (hA _ coins).1 | exact (hA _ coins).2)

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
  Protocols.SigmaProtocol Protocols.ROMSignature OracleComp PrimeOrderGroupFamily
open scoped ENNReal NNReal

/-- Input record `(secParam, desc, width, pk, sk, tag, msg)` of `pbsSignSessionHonest`. -/
@[ext] structure PbsSessionInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Challenge bit-length. -/
  width : ℕ
  /-- Signer public key word. -/
  pk : List Bool
  /-- Signer secret key word. -/
  sk : List Bool
  /-- Shared public info tag word. -/
  tag : List Bool
  /-- Signed message word. -/
  msg : List Bool

/-- Encoding of `PbsSessionInput F`. -/
enc_structure encPbsSessionInput (F : DecodablePrimeOrderGroupFamily) : PbsSessionInput F where
  secParam : encUnary, desc : (F.encDesc), width : encUnary, pk : encBits,
  sk : encBits, tag : encBits, msg : encBits

/-- Input record `(desc, width, pk, tag, msg, sig)` of `pbsROMVerify`. -/
@[ext] structure PbsVerifyInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Group description. -/
  desc : F.Desc
  /-- Challenge bit-length. -/
  width : ℕ
  /-- Signer public key word. -/
  pk : List Bool
  /-- Shared public info tag word. -/
  tag : List Bool
  /-- Signed message word. -/
  msg : List Bool
  /-- Partially blind signature word. -/
  sig : PbsSignatureWord

/-- Encoding of `PbsVerifyInput F`. -/
enc_structure encPbsVerifyInput (F : DecodablePrimeOrderGroupFamily) : PbsVerifyInput F where
  desc : (F.encDesc), width : encUnary, pk : encBits, tag : encBits,
  msg : encBits, sig : encPbsSignatureWord

variable (F : DecodablePrimeOrderGroupFamily)

/-- Boolean public key and tag validation on `(d, pk, z)`: requires both `pk` and `z` to be
canonical non-identity encodings in `F.Carrier d` (`F.isElem` and `!= F.encode d 0`). -/
@[expose] def pbsKeyValid (d : F.Desc) (pk z : List Bool) : Bool :=
  F.isElem (d, pk) && !(pk == F.encode d 0) && F.isElem (d, z) && !(z == F.encode d 0)

/-- On encoded group elements, `pbsKeyValid` decides whether both elements are nonzero. -/
@[simp] theorem pbsKeyValid_encode (d : F.Desc) (u zv : F.Carrier d) :
    F.pbsKeyValid d (F.encode d u) (F.encode d zv) = (decide (u ≠ 0) && decide (zv ≠ 0)) := by
  by_cases hu : u = 0 <;> by_cases hzv : zv = 0 <;>
    simp [pbsKeyValid, hu, hzv, (F.encode_injective d).eq_iff]

/-- `pbsKeyValid d pk z = true` iff `pk` and `z` encode nonzero elements of `F.Carrier d`. -/
theorem pbsKeyValid_eq_true_iff (d : F.Desc) (pk z : List Bool) :
    F.pbsKeyValid d pk z = true ↔
      ∃ u zv : F.Carrier d, u ≠ 0 ∧ zv ≠ 0 ∧ F.encode d u = pk ∧ F.encode d zv = z := by
  constructor
  · intro h
    simp only [pbsKeyValid, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    obtain ⟨⟨⟨hpkE, hpk0⟩, hzE⟩, hz0⟩ := h
    obtain ⟨u, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hpkE
    obtain ⟨zv, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hzE
    exact ⟨u, zv, fun h => hpk0 (congrArg _ h), fun h => hz0 (congrArg _ h), rfl, rfl⟩
  · rintro ⟨u, zv, hu, hzv, rfl, rfl⟩
    simp [hu, hzv]

/-- Composition polynomial-time certificate for `pbsKeyValid`. -/
@[fun_prop] theorem computableInPolyTime_pbsKeyValid {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z : α → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits) :
    ComputableInPolyTime (fun p => F.pbsKeyValid (d p) (pk p) (z p)) encIn encBool := by
  realize_ppt [pbsKeyValid]

/-- Boolean canonical subgroup-membership check on a word-level commitment pair `(a, b)`:
`true` iff both `cm.a` and `cm.b` are canonical encodings in `F.Carrier d`. -/
@[expose] def pbsCommitValid (d : F.Desc) (cm : PbsCommitPairWord) : Bool :=
  F.isElem (d, cm.a) && F.isElem (d, cm.b)

/-- Every canonically encoded `toPbsCommitPairWord` satisfies `pbsCommitValid`. -/
@[simp] theorem pbsCommitValid_toWord (d : F.Desc) (cm : CommitPair (F.Carrier d)) :
    F.pbsCommitValid d (F.toPbsCommitPairWord d cm) = true := by
  simp [pbsCommitValid, toPbsCommitPairWord]

/-- `pbsCommitValid d cm = true` iff `cm` encodes a canonical `CommitPair (F.Carrier d)`. -/
theorem pbsCommitValid_eq_true_iff (d : F.Desc) (cm : PbsCommitPairWord) :
    F.pbsCommitValid d cm = true ↔
      ∃ cm' : CommitPair (F.Carrier d), F.toPbsCommitPairWord d cm' = cm := by
  constructor
  · intro h
    simp only [pbsCommitValid, Bool.and_eq_true] at h
    obtain ⟨a, -, ha⟩ := F.exists_decode_eq_some_of_isElem h.1
    obtain ⟨b, -, hb⟩ := F.exists_decode_eq_some_of_isElem h.2
    exact ⟨⟨a, b⟩, PbsCommitPairWord.ext ha hb⟩
  · rintro ⟨cm', rfl⟩
    exact F.pbsCommitValid_toWord d cm'

/-- Composition polynomial-time certificate for `pbsCommitValid`. -/
@[fun_prop] theorem computableInPolyTime_pbsCommitValid {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {cm : α → PbsCommitPairWord}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hcm : ComputableInPolyTime cm encIn encPbsCommitPairWord) :
    ComputableInPolyTime (fun p => F.pbsCommitValid (d p) (cm p)) encIn encBool := by
  realize_ppt [pbsCommitValid]

/-- Word-level signature verification enforcing canonical non-identity subgroup membership on
`(pk, z)` (`F.pbsKeyValid d pk z`), non-identity reconstructed commitments on both OR branches
(`!(cm.a == F.encode d 0)` and `!(cm.b == F.encode d 0)`), canonical `< F.order d` binary
encodings on all four signature scalars (`F.pbsSigCanonical d sig`), and
`(omega + delta) = eps (mod q)` for the digest `eps`. -/
@[expose] def pbsVerifyWord (d : F.Desc) (pk z : List Bool) (sig : PbsSignatureWord)
    (eps : List Bool) : Bool :=
  let cm := F.pbsReconCommitWord d pk z sig
  F.pbsKeyValid d pk z &&
    !(cm.a == F.encode d 0) &&
    !(cm.b == F.encode d 0) &&
    F.pbsSigCanonical d sig &&
    ((ofBits sig.omega + ofBits sig.delta) % F.order d == ofBits eps % F.order d)

/-- `pbsVerifyWord` holds iff `(pk, z)` passes `pbsKeyValid`, both reconstructed commitments are
non-identity, `sig` satisfies `pbsSigCanonical`, and `omega + delta = eps` in
`ZMod (F.order d)`. -/
theorem pbsVerifyWord_eq_true_iff (d : F.Desc) (pk z : List Bool) (sig : PbsSignatureWord)
    (eps : List Bool) :
    F.pbsVerifyWord d pk z sig eps = true ↔
      F.pbsKeyValid d pk z = true ∧
        (F.pbsReconCommitWord d pk z sig).a ≠ F.encode d 0 ∧
        (F.pbsReconCommitWord d pk z sig).b ≠ F.encode d 0 ∧
        F.pbsSigCanonical d sig = true ∧
        (F.decodePbsSignature d sig).omega + (F.decodePbsSignature d sig).delta =
          (ofBits eps : ZMod (F.order d)) := by
  simp only [pbsVerifyWord, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    decodePbsSignature, beq_iff_eq, ← ZMod.natCast_eq_natCast_iff' (c := F.order d),
    Nat.cast_add, and_assoc]

/-- Composition polynomial-time certificate for `pbsVerifyWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsVerifyWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z : α → List Bool} {sig : α → PbsSignatureWord} {eps : α → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encPbsSignatureWord)
    (heps : ComputableInPolyTime eps encIn encBits) :
    ComputableInPolyTime (fun p => F.pbsVerifyWord (d p) (pk p) (z p) (sig p) (eps p))
      encIn encBool := by
  realize_ppt [pbsVerifyWord]

/-- Full 4-move word-level completeness: for valid `sk`, nonzero canonical `u, zv`, coins `sc, bc`
with nonzero blinded commitments on both branches, and any digest word `eps`, unblinding recovers
`blindCommit` and passes `pbsVerifyWord`. -/
theorem pbsVerifyWord_unblind_honest (d : F.Desc) (sk : List Bool) (u zv : F.Carrier d)
    (hu : u ≠ 0) (hzv : zv ≠ 0)
    (hsk : (ofBits sk : ZMod (F.order d)) • F.generator d = u) (sc : PbsSignerCoinsWord)
    (bc : PbsBlindingCoinsWord) (eps : List Bool)
    (ha : (blindCommit (F.generator d) u zv
      (signerCommit (F.generator d) zv (F.decodePbsSignerCoins d sc))
      (F.decodePbsBlindingCoins d bc)).a ≠ 0)
    (hb : (blindCommit (F.generator d) u zv
      (signerCommit (F.generator d) zv (F.decodePbsSignerCoins d sc))
      (F.decodePbsBlindingCoins d bc)).b ≠ 0) :
    let cm := F.pbsSignerCommitWord d (F.encode d zv) sc
    let cm' := F.pbsBlindCommitWord d (F.encode d u) (F.encode d zv) cm bc
    let e := F.pbsBlindChallengeWord d eps bc
    let resp := F.pbsSignerRespondWord d sk e sc
    let sig := F.pbsUnblindWord d resp bc
    F.pbsReconCommitWord d (F.encode d u) (F.encode d zv) sig = cm' ∧
      F.pbsVerifyWord d (F.encode d u) (F.encode d zv) sig eps = true := by
  subst hsk
  have hrecEq : reconCommit (F.generator d) ((ofBits sk : ZMod (F.order d)) • F.generator d) zv
      (unblind (signerRespond (ofBits sk : ZMod (F.order d)) (F.decodePbsSignerCoins d sc)
        ((ofBits eps : ZMod (F.order d)) - ofBits bc.t₂ - ofBits bc.t₄))
        (F.decodePbsBlindingCoins d bc)) =
      blindCommit (F.generator d) ((ofBits sk : ZMod (F.order d)) • F.generator d) zv
        (signerCommit (F.generator d) zv (F.decodePbsSignerCoins d sc))
        (F.decodePbsBlindingCoins d bc) := by
    ext <;> simp only [reconCommit, unblind, blindCommit, signerRespond, signerCommit] <;> module
  have hrecWord :
      F.pbsReconCommitWord d (F.encode d ((ofBits sk : ZMod (F.order d)) • F.generator d))
        (F.encode d zv)
        (F.pbsUnblindWord d (F.pbsSignerRespondWord d sk (F.pbsBlindChallengeWord d eps bc) sc)
          bc) =
      F.pbsBlindCommitWord d (F.encode d ((ofBits sk : ZMod (F.order d)) • F.generator d))
        (F.encode d zv) (F.pbsSignerCommitWord d (F.encode d zv) sc) bc := by
    simp only [pbsSignerCommitWord_encode, pbsBlindCommitWord_encode, pbsUnblindWord_eq,
      pbsReconCommitWord_encode, decodePbsSignature_toWord,
      decodePbsSignerResp_pbsSignerRespondWord, pbsBlindChallengeWord_cast, hrecEq]
  refine ⟨hrecWord, ?_⟩
  rw [pbsVerifyWord_eq_true_iff, hrecWord, F.pbsSignerCommitWord_encode,
    F.pbsBlindCommitWord_encode]
  simp only [F.pbsKeyValid_encode, hu, hzv, ne_eq, not_false_eq_true, decide_true, Bool.and_self,
    toPbsCommitPairWord, (F.encode_injective d).ne_iff, ha, hb, pbsUnblindWord_eq,
    pbsSigCanonical_toWord, decodePbsSignature_toWord, decodePbsSignerResp_pbsSignerRespondWord,
    pbsBlindChallengeWord_cast, true_and]
  simp only [unblind, signerRespond, decodePbsBlindingCoins]
  ring

/-- Word-level signer transcript check: validates canonical non-identity subgroup membership
`F.pbsKeyValid d pk z`, canonical `< F.order d` response scalars `F.pbsRespCanonical d resp`,
non-identity commitments on both OR branches (`!(cm.a == F.encode d 0)` and
`!(cm.b == F.encode d 0)`), and the three Abe-Okamoto transcript equations (`a = r•g + c•pk`,
`b = s•g + d•z`, `c + d ≡ e mod q`). -/
@[expose] def pbsViewValidWord (d : F.Desc) (pk z : List Bool) (cm : PbsCommitPairWord)
    (e : List Bool) (resp : PbsSignerRespWord) : Bool :=
  let g := F.encode d (F.generator d)
  let q := F.order d
  F.pbsKeyValid d pk z &&
    F.pbsRespCanonical d resp &&
    !(cm.a == F.encode d 0) &&
    !(cm.b == F.encode d 0) &&
    (cm.a == F.add (d, F.smul (d, ofBits resp.r, g), F.smul (d, ofBits resp.c, pk))) &&
    (cm.b == F.add (d, F.smul (d, ofBits resp.s, g), F.smul (d, ofBits resp.d, z))) &&
    ((ofBits resp.c + ofBits resp.d) % q == ofBits e % q)

/-- `pbsViewValidWord` on encoded group elements holds iff `u ≠ 0`, `zv ≠ 0`, `resp` has canonical
`< F.order d` scalars, `cm.a ≠ 0`, `cm.b ≠ 0`, and `PartiallyBlindSig.ViewValid` holds. -/
theorem pbsViewValidWord_eq_true_iff (d : F.Desc) (u zv : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (e : List Bool) (resp : PbsSignerRespWord) :
    F.pbsViewValidWord d (F.encode d u) (F.encode d zv) (F.toPbsCommitPairWord d cm) e resp =
        true ↔
      u ≠ 0 ∧ zv ≠ 0 ∧ F.pbsRespCanonical d resp = true ∧ cm.a ≠ 0 ∧ cm.b ≠ 0 ∧
        ViewValid (F.generator d) u zv cm (ofBits e) (F.decodePbsSignerResp d resp) := by
  simp only [pbsViewValidWord, F.pbsKeyValid_encode, toPbsCommitPairWord, decodePbsSignerResp,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq,
    F.smul_encode, F.add_encode, (F.encode_injective d).ne_iff, (F.encode_injective d).eq_iff,
    ← ZMod.natCast_eq_natCast_iff' (c := F.order d), Nat.cast_add]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨hu, hzv⟩, hcan⟩, hca⟩, hcb⟩, ha⟩, hb⟩, hc⟩ =>
      ⟨hu, hzv, hcan, hca, hcb, ⟨ha, hb, hc⟩⟩,
    fun ⟨hu, hzv, hcan, hca, hcb, ⟨ha, hb, hc⟩⟩ =>
      ⟨⟨⟨⟨⟨⟨⟨hu, hzv⟩, hcan⟩, hca⟩, hcb⟩, ha⟩, hb⟩, hc⟩⟩

/-- `pbsViewValidWord` rejects any commitment word failing canonical subgroup membership
`pbsCommitValid`. -/
theorem pbsViewValidWord_eq_false_of_pbsCommitValid_eq_false (d : F.Desc) (pk z : List Bool)
    (cm : PbsCommitPairWord) (e : List Bool) (resp : PbsSignerRespWord)
    (hcm : F.pbsCommitValid d cm = false) :
    F.pbsViewValidWord d pk z cm e resp = false := by
  rw [Bool.eq_false_iff]
  intro hv
  simp only [pbsViewValidWord, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨hkey, -⟩, -⟩, -⟩, haEq⟩, hbEq⟩, -⟩ := hv
  obtain ⟨u, zv, -, -, rfl, rfl⟩ := (F.pbsKeyValid_eq_true_iff d pk z).mp hkey
  have ha : cm.a = F.encode d ((ofBits resp.r : ZMod (F.order d)) • F.generator d +
      (ofBits resp.c : ZMod (F.order d)) • u) := by
    simpa only [F.smul_encode, F.add_encode] using haEq
  have hb : cm.b = F.encode d ((ofBits resp.s : ZMod (F.order d)) • F.generator d +
      (ofBits resp.d : ZMod (F.order d)) • zv) := by
    simpa only [F.smul_encode, F.add_encode] using hbEq
  have hvalid : F.pbsCommitValid d cm = true := by
    simp only [pbsCommitValid, ha, hb, F.isElem_encode, Bool.and_self]
  exact Bool.false_ne_true (hcm.symm.trans hvalid)

/-- Composition polynomial-time certificate for `pbsViewValidWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsViewValidWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z e : α → List Bool} {cm : α → PbsCommitPairWord}
    {resp : α → PbsSignerRespWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits)
    (hcm : ComputableInPolyTime cm encIn encPbsCommitPairWord)
    (he : ComputableInPolyTime e encIn encBits)
    (hresp : ComputableInPolyTime resp encIn encPbsSignerRespWord) :
    ComputableInPolyTime (fun p => F.pbsViewValidWord (d p) (pk p) (z p) (cm p) (e p) (resp p))
      encIn encBool := by
  realize_ppt [pbsViewValidWord]

/-- Honest word-level signer commitment and response satisfy `pbsViewValidWord` for any challenge
word `e` whenever `u ≠ 0`, `zv ≠ 0`, `(ofBits sk : ZMod q) • g = u`, `(ofBits sc.u : ZMod q) ≠ 0`,
and `(signerCommit g zv (decodePbsSignerCoins d sc)).b ≠ 0`. -/
theorem pbsViewValidWord_honest (d : F.Desc) (sk : List Bool) (u zv : F.Carrier d)
    (hu : u ≠ 0) (hzv : zv ≠ 0)
    (hsk : (ofBits sk : ZMod (F.order d)) • F.generator d = u) (sc : PbsSignerCoinsWord)
    (hu0 : (ofBits sc.u : ZMod (F.order d)) ≠ 0)
    (hb0 : (signerCommit (F.generator d) zv (F.decodePbsSignerCoins d sc)).b ≠ 0)
    (e : List Bool) :
    F.pbsViewValidWord d (F.encode d u) (F.encode d zv)
      (F.pbsSignerCommitWord d (F.encode d zv) sc) e (F.pbsSignerRespondWord d sk e sc) = true := by
  subst hsk
  rw [F.pbsSignerCommitWord_encode, F.pbsViewValidWord_eq_true_iff,
    F.decodePbsSignerResp_pbsSignerRespondWord]
  exact ⟨hu, hzv, F.pbsRespCanonical_pbsSignerRespondWord d sk e sc,
    smul_ne_zero hu0 (F.generator_ne_zero d), hb0,
    viewValid_honest (F.generator d) zv (ofBits sk : ZMod (F.order d))
      (F.decodePbsSignerCoins d sc) (ofBits e)⟩

/-- Native strict oracle-PPT four-move Abe-Okamoto signing session in the word ROM. Validates
`F.pbsKeyValid d pk z`, `F.pbsSecretKeyValid d sk`, and
`F.smul (d, ofBits sk, F.encode d (F.generator d)) == pk`, shifts signer info-branch coins via
`pbsShiftSignerCoinsWord` and samples unbiased non-identity blinding coins via
`pbsSampleNonzeroBlindingCoins`, queries the hash oracle once on `(cm', z, msg)`, and returns
`none` if key/secret-key validation or `pbsViewValidWord` fails. -/
@[expose] noncomputable def pbsSignSessionHonest (n : ℕ) (d : F.Desc) (m : ℕ)
    (pk sk z msg : List Bool) : FunctionOracleComp Unit (Option PbsSignatureWord) :=
  if F.pbsKeyValid d pk z && F.pbsSecretKeyValid d sk &&
      (F.smul (d, ofBits sk, F.encode d (F.generator d)) == pk) then do
    let scRaw ← ProbOracleComp.sample (F.pbsSampleSignerCoins n d)
    let rs ← ProbOracleComp.sample (F.sampleNonzeroExp n d)
    let sc := F.pbsShiftSignerCoinsWord d z scRaw (rs % F.order d).bits
    let cm := F.pbsSignerCommitWord d z sc
    let bc ← ProbOracleComp.sample (F.pbsSampleNonzeroBlindingCoins n d pk z cm)
    let cm' := F.pbsBlindCommitWord d pk z cm bc
    let eps ← List.take m <$> ProbOracleComp.query ((), encPbsHashInput (cm', z, msg))
    let e := F.pbsBlindChallengeWord d eps bc
    let resp := F.pbsSignerRespondWord d sk e sc
    if F.pbsViewValidWord d pk z cm e resp then
      return some (F.pbsUnblindWord d resp bc)
    else
      return none
  else
    return none

/-- `pbsSignSessionHonest` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_pbsSignSessionHonest :
    IsOraclePPTOn (encPbsSessionInput F) (encSilentOption encPbsSignatureWord)
      (fun p => F.pbsSignSessionHonest p.secParam p.desc p.width p.pk p.sk p.tag p.msg) := by
  have hs1 := F.isPPTOn_pbsSampleSignerCoins
  have hs2 := F.isPPTOn_pbsSampleBlindingCoins
  have hs3 := F.isPPTOn_sampleNonzeroExp
    (n := fun p : PbsSessionInput F => p.secParam)
    (d := fun p : PbsSessionInput F => p.desc) (by fun_prop) (by fun_prop)
  realize_ppt [pbsSignSessionHonest, pbsSampleNonzeroBlindingCoins]

/-- Native word-ROM verification of a `PbsSignatureWord` against public key `pk`, tag `z`,
message `msg`, and `m`-bit hash oracle. Validates canonical non-identity subgroup membership
`F.pbsKeyValid d pk z`, canonical `< F.order d` binary scalar encodings (`pbsSigCanonical`), and
non-identity reconstructed commitments on both OR branches before querying the random oracle. -/
@[expose] def pbsROMVerify (d : F.Desc) (m : ℕ) (pk z msg : List Bool)
    (sig : PbsSignatureWord) : FunctionOracleComp Unit Bool :=
  let cm' := F.pbsReconCommitWord d pk z sig
  if F.pbsKeyValid d pk z && F.pbsSigCanonical d sig &&
      !(cm'.a == F.encode d 0) && !(cm'.b == F.encode d 0) then do
    let eps ← List.take m <$> ProbOracleComp.query ((), encPbsHashInput (cm', z, msg))
    return F.pbsVerifyWord d pk z sig eps
  else
    return false

/-- `pbsROMVerify` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_pbsROMVerify :
    IsOraclePPTOn (encPbsVerifyInput F) encBool
      (fun p => F.pbsROMVerify p.desc p.width p.pk p.tag p.msg p.sig) := by
  realize_ppt [pbsROMVerify]

/-- Exact completeness of the native four-move signing session followed by `pbsROMVerify` against
any shared lazy uniform `m`-bit random oracle under canonical nonzero secret scalar `sk` matching
`u` and nonzero canonical tag `zv ≠ 0`. -/
theorem pbsSignSessionHonest_complete (n : ℕ) (d : F.Desc) (m : ℕ) (sk : List Bool)
    (u zv : F.Carrier d) (hskCan : F.pbsSecretKeyValid d sk = true) (hzv : zv ≠ 0)
    (hsk : (ofBits sk : ZMod (F.order d)) • F.generator d = u)
    (msg : List Bool) (cache : List (List Bool × BitString m)) :
    (ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st =>
        ((ROMSignature.oracle (BitString m) q.2 st).map (Prod.map List.ofFn id)))
      (do
        match ← F.pbsSignSessionHonest n d m (F.encode d u) sk (F.encode d zv) msg with
        | none => return false
        | some sig => F.pbsROMVerify d m (F.encode d u) (F.encode d zv) msg sig)
      cache).map Prod.fst = PMF.pure true := by
  obtain ⟨x, hx, hskEq⟩ := (F.pbsSecretKeyValid_eq_true_iff d sk).mp hskCan
  have hskCast : (ofBits sk : ZMod (F.order d)) = x := by
    rw [hskEq]
    simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
      ZMod.natCast_zmod_val]
  have hu : u ≠ 0 := hsk ▸ hskCast ▸ smul_ne_zero hx (F.generator_ne_zero d)
  simp only [pbsSignSessionHonest, F.pbsKeyValid_encode, hu, hzv, ne_eq, not_false_eq_true,
    decide_true, hskCan, F.smul_encode, hsk, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    runWith_norm, pmf_norm]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun scRaw hscRaw => ?_).trans
    (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun rs hrs => ?_).trans
    (PMF.bind_const _ _)
  set sc := F.pbsShiftSignerCoinsWord d (F.encode d zv) scRaw (rs % F.order d).bits
  have hu0 : (ofBits sc.u : ZMod (F.order d)) ≠ 0 := by
    simpa only [sc, F.pbsShiftSignerCoinsWord_u] using
      F.ofBits_u_ne_zero_of_mem_pbsSampleSignerCoins n d hscRaw
  have hb0 : (signerCommit (F.generator d) zv (F.decodePbsSignerCoins d sc)).b ≠ 0 := by
    rw [show F.decodePbsSignerCoins d sc =
        F.pbsShiftSignerCoins d zv (F.decodePbsSignerCoins d scRaw)
          (ofBits (rs % F.order d).bits) from F.decodePbsSignerCoins_pbsShiftSignerCoinsWord ..]
    exact F.signerCommit_b_pbsShiftSignerCoins_ne_zero d zv _ (by
      simpa only [ofBits_bits, ZMod.natCast_mod] using
        F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hrs)
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun bc hbc => ?_).trans
    (PMF.bind_const _ _)
  obtain ⟨ha, hb⟩ := F.blindCommit_ne_zero_of_mem_pbsSampleNonzeroBlindingCoins n d u zv
    (signerCommit (F.generator d) zv (F.decodePbsSignerCoins d sc))
    (by rwa [← F.pbsSignerCommitWord_encode])
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ⟨c₀, st₀⟩ hc₀ => ?_).trans
    (PMF.bind_const _ _)
  obtain ⟨hrec, hver⟩ :=
    F.pbsVerifyWord_unblind_honest d sk u zv hu hzv hsk sc bc (List.ofFn c₀) ha hb
  obtain ⟨-, hrecA, hrecB, hcan, -⟩ := (F.pbsVerifyWord_eq_true_iff d _ _ _ (List.ofFn c₀)).mp hver
  rw [hrec] at hrecA hrecB
  have hor := ROMSignature.run_oracle_of_lookup_eq_some
    (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hc₀).1
  dsimp only [StateT.run] at hor
  simp only [List.take_of_length_le (by rw [List.length_ofFn] : (List.ofFn c₀).length ≤ m),
    F.pbsViewValidWord_honest d sk u zv hu hzv hsk sc hu0 hb0 _, ↓reduceIte, pbsROMVerify,
    F.pbsKeyValid_encode, hu, hzv, ne_eq, not_false_eq_true, decide_true, hcan, hrec,
    beq_eq_false_iff_ne.mpr hrecA, beq_eq_false_iff_ne.mpr hrecB, Bool.not_false, Bool.and_self,
    runWith_norm, pmf_norm, hor, hver]

/-- Full honest-support completeness of the native four-move signing session followed by
`pbsROMVerify` for every key pair in `(ProbComp.eval (F.pbsStaticInfoKeyGen n d)).support`. -/
theorem pbsSignSessionHonest_complete_of_mem_support (n : ℕ) (d : F.Desc) (m : ℕ)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.pbsStaticInfoKeyGen n d)).support)
    (msg : List Bool) (cache : List (List Bool × BitString m)) :
    let (pk, z) := (Decoder.bits.pair Decoder.bits).decode keys.1
    let (sk, _) := (Decoder.bits.pair Decoder.bits).decode keys.2
    (ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st =>
        ((ROMSignature.oracle (BitString m) q.2 st).map (Prod.map List.ofFn id)))
      (do
        match ← F.pbsSignSessionHonest n d m pk sk z msg with
        | none => return false
        | some sig => F.pbsROMVerify d m pk z msg sig)
      cache).map Prod.fst = PMF.pure true := by
  obtain ⟨x, α, hx, -, -, hαg, rfl⟩ := F.exists_of_mem_support_pbsStaticInfoKeyGen n d hkeys
  dsimp only
  simp only [Decoder.decode_enc]
  refine F.pbsSignSessionHonest_complete n d m (F.encScalar d x) _ _ ?_ hαg ?_ msg cache
  · simp only [F.pbsSecretKeyValid_encScalar, ne_eq, hx, not_false_eq_true, decide_true]
  · simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
      ZMod.natCast_zmod_val]

/-- Concrete word-interface static-info scheme with explicit key and signer-coin laws.
Signing validates canonical key-pair framing, canonical nonzero `F.pbsSecretKeyValid d sk`, and
non-identity subgroup tag `z`, and shifts signer info-branch coins via `pbsShiftSignerCoinsWord`;
verification validates canonical key-pair and signature wire framing, non-identity subgroup
membership `F.pbsKeyValid d pk z`, canonical `< F.order d` binary scalar encodings
(`pbsSigCanonical`), and non-identity reconstructed commitments on both OR branches. -/
@[expose] noncomputable def pbsStaticInfoEncodedROMScheme (d : F.Desc) (m : ℕ)
    (keyLaw : PMF (List Bool × List Bool))
    (coinsLaw : PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))) :
    ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString m) where
  keyGen := keyLaw
  SignCoins := ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)
  signCoins _ _ := coinsLaw
  sign skz msg := fun (u, s, dv, rs) =>
    let (sk, z) := (Decoder.bits.pair Decoder.bits).decode skz
    if (encPbsKeyPairWord (sk, z) == skz) && F.pbsSecretKeyValid d sk &&
        F.isElem (d, z) && !(z == F.encode d 0) then
      let scW := F.pbsShiftSignerCoinsWord d z (F.toPbsSignerCoinsWord d ⟨u, s, dv⟩)
        (F.encScalar d rs)
      let cmW := F.pbsSignerCommitWord d z scW
      (fun eps =>
        let resp := F.pbsSignerRespondWord d sk (List.ofFn eps) scW
        encPbsSignatureWord ⟨resp.r, resp.c, resp.s, resp.d⟩) <$>
        OracleComp.query (encPbsHashInput (cmW, z, msg))
    else
      pure []
  verify pkz msg sigWord :=
    let (pk, z) := (Decoder.bits.pair Decoder.bits).decode pkz
    let sigW := decoderPbsSignatureWord.decode sigWord
    let cmW := F.pbsReconCommitWord d pk z sigW
    if (encPbsKeyPairWord (pk, z) == pkz) && (encPbsSignatureWord sigW == sigWord) &&
        F.pbsKeyValid d pk z && F.pbsSigCanonical d sigW &&
        !(cmW.a == F.encode d 0) && !(cmW.b == F.encode d 0) then
      (fun eps => F.pbsVerifyWord d pk z sigW (List.ofFn eps)) <$>
        OracleComp.query (encPbsHashInput (cmW, z, msg))
    else
      pure false

/-- **The Abe-Okamoto static-info signature scheme in the ROM** with native `sampleNonzeroExp`
keygen, public tag generation, real-branch commitment nonces (`pbsSampleSignerCoins`), and
randomized nonzero info-branch fallback shifts (`sampleNonzeroExp`). -/
@[expose] noncomputable def pbsStaticInfoNativeROMScheme (n : ℕ) (d : F.Desc) (m : ℕ) :
    ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString m) :=
  F.pbsStaticInfoEncodedROMScheme d m (ProbComp.eval (F.pbsStaticInfoKeyGen n d))
    ((ProbComp.eval (F.pbsSampleSignerCoins n d)).bind fun sc =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).map fun rs : ℕ =>
        (ofBits sc.u, ofBits sc.s, ofBits sc.d, (rs : ZMod (F.order d))))

/-- Full honest-support correctness of `pbsStaticInfoNativeROMScheme`: every signature generated
from any key pair in `pbsStaticInfoKeyGen.support` verifies in the shared random oracle. -/
theorem pbsStaticInfoNativeROMScheme_correct (n : ℕ) (d : F.Desc) (m : ℕ) :
    (F.pbsStaticInfoNativeROMScheme n d m).Correct := by
  intro keys hkeys msg coins hcoins cache sig hsigned cache₁ hverified
  obtain ⟨x, α, hx, -, hxg, hαg, rfl⟩ := F.exists_of_mem_support_pbsStaticInfoKeyGen n d hkeys
  rcases coins with ⟨u, s, dv, rs⟩
  dsimp only [pbsStaticInfoNativeROMScheme,
    pbsStaticInfoEncodedROMScheme] at hcoins hsigned hverified
  rcases (by simpa only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] using
    (PMF.mem_support_iff _ _).mpr hcoins) with ⟨scRaw, hscRaw, rsNat, hrsNat, huEq, -, -, hrsEq⟩
  have hu0 : u ≠ 0 := huEq ▸ F.ofBits_u_ne_zero_of_mem_pbsSampleSignerCoins n d hscRaw
  have hrs0 : rs ≠ 0 := hrsEq ▸ F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hrsNat
  simp only [Decoder.decode_enc, beq_self_eq_true, F.pbsSecretKeyValid_encScalar, ne_eq, hx,
    not_false_eq_true, decide_true, F.isElem_encode,
    beq_eq_false_iff_ne.mpr ((F.encode_injective d).ne hαg),
    Bool.not_false, Bool.and_self, ↓reduceIte] at hsigned hverified
  supp_cases hsigned [OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map] with
    ⟨⟨eps, st₁⟩, hr, rfl⟩
  have hsk : (ofBits (F.encScalar d x) : ZMod (F.order d)) • F.generator d = x • F.generator d := by
    simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
      ZMod.natCast_zmod_val]
  set scW := F.pbsShiftSignerCoinsWord d (F.encode d (α • F.generator d))
    (F.toPbsSignerCoinsWord d ⟨u, s, dv⟩) (F.encScalar d rs)
  set resp := F.pbsSignerRespondWord d (F.encScalar d x) (List.ofFn eps) scW
  have hscWu : (ofBits scW.u : ZMod (F.order d)) ≠ 0 := by
    simpa only [scW, F.pbsShiftSignerCoinsWord_u, toPbsSignerCoinsWord, encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, ZMod.natCast_zmod_val] using hu0
  have hscWb : (signerCommit (F.generator d) (α • F.generator d)
      (F.decodePbsSignerCoins d scW)).b ≠ 0 := by
    rw [show scW = F.toPbsSignerCoinsWord d
        (F.pbsShiftSignerCoins d (α • F.generator d) ⟨u, s, dv⟩ rs)
      from F.pbsShiftSignerCoinsWord_toWord .., F.decodePbsSignerCoins_toWord]
    exact F.signerCommit_b_pbsShiftSignerCoins_ne_zero d _ _ hrs0
  obtain ⟨-, -, -, hcmA, hcmB, hvv⟩ := (F.pbsViewValidWord_eq_true_iff d _ _ _ _ _).mp <| by
    simpa only [F.pbsSignerCommitWord_encode] using
      F.pbsViewValidWord_honest d (F.encScalar d x) _ _ hxg hαg hsk scW hscWu hscWb (List.ofFn eps)
  have hrec : F.pbsReconCommitWord d (F.encode d (x • F.generator d))
      (F.encode d (α • F.generator d)) ⟨resp.r, resp.c, resp.s, resp.d⟩ =
      F.pbsSignerCommitWord d (F.encode d (α • F.generator d)) scW := by
    rw [F.pbsReconCommitWord_encode, F.pbsSignerCommitWord_encode]
    exact congrArg (F.toPbsCommitPairWord d)
      (CommitPair.ext hvv.commitA_eq.symm hvv.commitB_eq.symm)
  have hcmA' : (F.pbsSignerCommitWord d (F.encode d (α • F.generator d)) scW).a ≠ F.encode d 0 := by
    simpa only [F.pbsSignerCommitWord_encode, toPbsCommitPairWord, (F.encode_injective d).ne_iff]
      using hcmA
  have hcmB' : (F.pbsSignerCommitWord d (F.encode d (α • F.generator d)) scW).b ≠ F.encode d 0 := by
    simpa only [F.pbsSignerCommitWord_encode, toPbsCommitPairWord, (F.encode_injective d).ne_iff]
      using hcmB
  have hcan : F.pbsSigCanonical d ⟨resp.r, resp.c, resp.s, resp.d⟩ = true :=
    F.pbsSigCanonical_pbsSignerRespondWord d (F.encScalar d x) (List.ofFn eps) scW
  simp only [Decoder.decode_enc, beq_self_eq_true, F.pbsKeyValid_encode, hxg, hαg, ne_eq,
    not_false_eq_true, decide_true, hcan, hrec, beq_eq_false_iff_ne.mpr hcmA',
    beq_eq_false_iff_ne.mpr hcmB', Bool.not_false, Bool.and_self, ↓reduceIte,
    OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map] at hverified
  dsimp only [oracle, StateT.run] at hr
  have hor := ROMSignature.run_oracle_of_lookup_eq_some
    (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hr).1
  rw [hor] at hverified
  supp_cases hverified
  exact (F.pbsVerifyWord_eq_true_iff d _ _ _ _).mpr
    ⟨by simp [F.pbsKeyValid_encode, hxg, hαg], hrec ▸ hcmA', hrec ▸ hcmB', hcan, hvv.chal_eq⟩

private theorem pbsStaticInfoEncodedROMScheme_sign_eq {d : F.Desc} {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (keyLaw : PMF (List Bool × List Bool))
    (coinsLaw : PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))
    {x : ZMod (F.order d)} (hx : x ≠ 0) (pk : F.Carrier d) {zv : F.Carrier d} (hzv : zv ≠ 0)
    (msg : List Bool)
    (p : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) :
    let sc := F.pbsShiftSignerCoins d zv ⟨p.1, p.2.1, p.2.2.1⟩ p.2.2.2
    (F.pbsStaticInfoEncodedROMScheme d m keyLaw coinsLaw).sign
        (encPbsKeyPairWord (F.encScalar d x, F.encode d zv)) msg p =
      (fun s : (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord =>
          encPbsSignatureWord s.2) <$>
        (F.pbsWordROMScheme d hm).sign (.inl x, (pk, zv)) msg
          ((zv, signerCommit (F.generator d) zv sc), sc) := by
  simp only [pbsStaticInfoEncodedROMScheme, pbsWordROMScheme, fiatShamir, pbsWordSigma,
    pbsHashPointEmbedding, Decoder.decode_enc, beq_self_eq_true, F.pbsSecretKeyValid_encScalar,
    decide_eq_true hx, F.isElem_encode, beq_eq_false_iff_ne.mpr ((F.encode_injective d).ne hzv),
    Bool.not_false, Bool.and_self, ↓reduceIte, Functor.map_map, F.pbsShiftSignerCoinsWord_toWord,
    pbsSignerCommitWord_encode, decodePbsSignerCoins_toWord]
  refine congrArg (· <$> _) (funext fun eps => congrArg encPbsSignatureWord ?_)
  ext <;> simp [pbsSignerRespondWord, toPbsSignerCoinsWord, toPbsSignatureWord, encScalar,
    encNat_apply, ofBits_bits, ← ZMod.val_natCast, Nat.cast_sub (ZMod.val_lt _).le, signerRespond,
    sub_eq_add_neg, show F.challengeEmbedding d hm eps = ofBits (List.ofFn eps) from rfl]

private theorem runWith_pbsStaticInfoEncodedROMScheme_verify_bind {d : F.Desc} {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) (keyLaw : PMF (List Bool × List Bool))
    (coinsLaw : PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))
    {pk zv : F.Carrier d} (hpk : pk ≠ 0) (hzv : zv ≠ 0) (msg rawSig : List Bool)
    (cache : List (List Bool × BitString m)) (log : List (List Bool)) :
    (runWith (oracle (BitString m))
      ((F.pbsStaticInfoEncodedROMScheme d m keyLaw coinsLaw).verify
        (encPbsKeyPairWord (F.encode d pk, F.encode d zv)) msg rawSig) cache).bind
        (fun v => PMF.pure (v.1 && !@List.contains (List Bool) instBEqOfDecidableEq log msg)) =
      (runWith (oracle (BitString m))
        ((F.pbsWordROMScheme d hm).verify (pk, zv) msg
          ((zv, reconCommit (F.generator d) pk zv
              (F.decodePbsSignature d (decodeCanonicalPbsSignatureWord rawSig))),
            decodeCanonicalPbsSignatureWord rawSig)) cache).bind
        (fun v => PMF.pure (v.1 && !@List.contains (List Bool) instBEqOfDecidableEq log msg)) := by
  simp only [pbsStaticInfoEncodedROMScheme, pbsWordROMScheme, fiatShamir, pbsWordSigma,
    Decoder.decode_enc, beq_self_eq_true, F.pbsKeyValid_encode, decide_eq_true hpk, Bool.true_and,
    decide_eq_true hzv, Bool.and_true, F.pbsSigCanonical_decodeCanonicalPbsSignatureWord]
  cases hok : (encPbsSignatureWord (decoderPbsSignatureWord.decode rawSig) == rawSig) &&
      F.pbsSigCanonical d (decoderPbsSignatureWord.decode rawSig)
  · simp [runWith_norm, pmf_norm]
  · obtain ⟨hframe, hsig⟩ := Bool.and_eq_true_iff.mp hok
    simp only [decodeCanonicalPbsSignatureWord, hframe, ↓reduceIte, Bool.true_and,
      F.pbsReconCommitWord_encode, toPbsCommitPairWord]
    set cm := reconCommit (F.generator d) pk zv
      (F.decodePbsSignature d (decoderPbsSignatureWord.decode rawSig))
    by_cases hab : cm.a ≠ 0 ∧ cm.b ≠ 0
    · simp only [beq_eq_false_iff_ne.mpr ((F.encode_injective d).ne hab.1), Bool.not_false,
        beq_eq_false_iff_ne.mpr ((F.encode_injective d).ne hab.2), Bool.and_self, ↓reduceIte]
      refine congrArg (fun f => (runWith _ (f <$> _) _).bind _) (funext fun eps =>
        Bool.eq_iff_iff.mpr (by simp [F.pbsVerifyWord_eq_true_iff, F.pbsKeyValid_encode, cm,
          F.pbsReconCommitWord_encode, toPbsCommitPairWord, (F.encode_injective d).ne_iff, hpk,
          hzv, hab, hsig, show F.challengeEmbedding d hm eps = ofBits (List.ofFn eps) from rfl]))
    · rcases not_and_or.mp hab with h | h <;>
        simp [not_not.mp h, runWith_norm, pmf_norm, PMF.bind_const]

/-- Ideal uniform distribution over signer coins `(u, s, d)` with nonzero `u` paired with an
independent uniform nonzero info-branch shift unit `rs ∈ (ZMod q)ˣ`. -/
private noncomputable def pbsIdealNonzeroCoins (d : F.Desc) :
    PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) :=
  (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
    (PMF.uniformOfFintype ((ZMod (F.order d) × (ZMod (F.order d))ˣ) × ZMod (F.order d))).map
      fun ((s, rs), dv) => ((u : ZMod (F.order d)), s, dv, (rs : ZMod (F.order d)))

/-- Applying `pbsShiftSignerCoins` to `pbsIdealNonzeroCoins` reproduces the `pbsWordROMScheme`
signing-coin distribution with non-identity commitments on both OR branches. -/
private theorem pbsWordROMScheme_signCoins_eq (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (x : ZMod (F.order d)) (pk zv : F.Carrier d) (msg : List Bool) :
    (F.pbsWordROMScheme d hm).signCoins (.inl x, (pk, zv)) msg =
      (F.pbsIdealNonzeroCoins d).map fun (u, s, dv, rs) =>
        let sc := F.pbsShiftSignerCoins d zv ⟨u, s, dv⟩ rs
        ((zv, signerCommit (F.generator d) zv sc), sc) := by
  classical
  have hsh := F.map_shiftBranch_eq d 0 zv
  simp only [zero_add, (smul_eq_zero.mp (Classical.choose_spec
    (F.smul_generator_surjective d 0))).resolve_right (F.generator_ne_zero d), sub_zero] at hsh
  dsimp only [pbsWordROMScheme, fiatShamir, pbsWordSigma]
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind, pbsIdealNonzeroCoins, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun u => ?_)
  have h := congrArg (PMF.map fun (s', dv) => ((zv, signerCommit (F.generator d) zv ⟨↑u, s', dv⟩),
    (⟨↑u, s', dv⟩ : SignerCoins (F.order d)))) hsh.symm
  simp only [PMF.map_comp] at h ⊢
  refine h.trans (congrArg (fun f => PMF.map f _) (funext fun ⟨⟨s, rs⟩, dv⟩ => ?_))
  simp only [Function.comp_def, pbsShiftSignerCoins]
  split_ifs <;> rfl

/-- Sampling `(pbsSampleSignerCoins, sampleNonzeroExp)` is within statistical distance `4 / 2 ^ n`
of `pbsIdealNonzeroCoins`. -/
private theorem closeTo_pbsSampleSignerAndShiftCoins (n : ℕ) (d : F.Desc) :
    CloseTo
      ((ProbComp.eval (F.pbsSampleSignerCoins n d)).bind fun sc =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).map fun rs : ℕ =>
          ((ofBits sc.u : ZMod (F.order d)), (ofBits sc.s : ZMod (F.order d)),
            (ofBits sc.d : ZMod (F.order d)), (rs : ZMod (F.order d))))
      (F.pbsIdealNonzeroCoins d) (4 / 2 ^ n : ℝ≥0) := by
  let q := F.order d
  convert (F.closeTo_pbsSampleSignerCoins_units n d).symm.bind fun w _ =>
      (F.closeTo_sampleNonzeroExp_units n d).map fun rs =>
        ((ofBits w.u : ZMod q), (ofBits w.s : ZMod q), (ofBits w.d : ZMod q), rs) using 1
  · simp only [PMF.map_comp, Function.comp_def]
  · simp only [pbsIdealNonzeroCoins, pmf_norm, toPbsSignerCoinsWord, encScalar, encNat_apply,
      Function.Embedding.coeFn_mk, ofBits_bits, ZMod.natCast_zmod_val, ← PMF.bind_pure_comp]
    relabel_uniform (Equiv.mk (fun p : ((ZMod q)ˣ × ZMod q × ZMod q) × (ZMod q)ˣ =>
      (p.1.1, ((p.1.2.1, p.2), p.1.2.2))) (fun p => ((p.1, p.2.1.1, p.2.2), p.2.1.2))
      (fun _ => rfl) (fun _ => rfl))
  · exact_mod_cast (by ring : (4 / 2 ^ n : ℝ≥0) = 3 / 2 ^ n + 1 / 2 ^ n)

private theorem runWith_pbsDecodedForger (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (keyLaw : PMF (List Bool × List Bool))
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    {x : ZMod (F.order d)} (hx : x ≠ 0) (pk : F.Carrier d) {zv : F.Carrier d} (hzv : zv ≠ 0)
    (pk₀ zv₀ : F.Carrier d) (coins : A.Coins)
    (state : List (List Bool × BitString m) × List (List Bool)) :
    runWith (handler (F.pbsWordROMScheme d hm) (.inl x, (pk, zv)))
      ((F.pbsDecodedForger d A).forge (pk₀, zv₀) coins) state =
      (runWith (handler (F.pbsStaticInfoEncodedROMScheme d m keyLaw (F.pbsIdealNonzeroCoins d))
        (encPbsKeyPairWord (F.encScalar d x, F.encode d zv)))
        (A.forge (encPbsKeyPairWord (F.encode d pk₀, F.encode d zv₀)) coins) state).map
          (Prod.map (Prod.map id (fun raw =>
            let sigW := decodeCanonicalPbsSignatureWord raw
            ((zv₀, reconCommit (F.generator d) pk₀ zv₀ (F.decodePbsSignature d sigW)), sigW)))
            id) := by
  simp only [pbsDecodedForger, runWith_map, ← OracleComp.substitute_eq_interpret]
  refine congrArg (PMF.map _) ((OracleComp.runWith_substitute ..).trans
    (congrArg (fun f => runWith f _ _) (funext fun q => ?_)))
  rcases q with msg | word
  · funext st
    simp only [sumHandler, handler, ← OracleComp.runWith_eq_run_interpret, runWith_norm, pmf_norm]
    rw [F.pbsWordROMScheme_signCoins_eq d hm x pk zv msg, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    rw [F.pbsStaticInfoEncodedROMScheme_sign_eq hm keyLaw _ hx pk hzv msg p]
    simp only [runWith_map, pmf_norm, Prod.map, id_eq]
    rfl
  · simp [sumHandler, handler]

/-- Adaptive signing pays `4 / 2 ^ n` sampler error per signing call, retaining cache and log. -/
private theorem closeTo_runWith_pbsStaticInfoEncodedROMScheme (n : ℕ) (d : F.Desc) (m : ℕ)
    (keyLaw₁ keyLaw₂ : PMF (List Bool × List Bool)) (sk : List Bool) {α : Type}
    (program : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m)) α)
    {Qs : ℕ} (h : IsCostBounded signingCost program Qs)
    (state : List (List Bool × BitString m) × List (List Bool)) :
    CloseTo
      (runWith (handler (F.pbsStaticInfoEncodedROMScheme d m keyLaw₁
        ((ProbComp.eval (F.pbsSampleSignerCoins n d)).bind fun sc =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).map fun rs : ℕ =>
            (ofBits sc.u, ofBits sc.s, ofBits sc.d, (rs : ZMod (F.order d))))) sk) program state)
      (runWith (handler (F.pbsStaticInfoEncodedROMScheme d m keyLaw₂
        (F.pbsIdealNonzeroCoins d)) sk)
        program state)
      (Qs * (4 / 2 ^ n : ℝ≥0)) := by
  refine Cslib.OracleComp.IsCostBounded.closeTo_runWith h (fun q st => ?_) state
  rcases q with msg | word
  · simp only [signingCost, handler, pbsStaticInfoEncodedROMScheme, Nat.cast_one, one_mul]
    exact (F.closeTo_pbsSampleSignerAndShiftCoins n d).bind_left _
  · simp [signingCost, handler]

/-- Statistical distance between `pbsStaticInfoNativeROMScheme` and canonical `pbsWordROMScheme`. -/
theorem closeTo_eufCmaGame_pbsStaticInfoNativeROMScheme (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    CloseTo (eufCmaGame (F.pbsStaticInfoNativeROMScheme n d m) A)
      (eufCmaGame (F.pbsWordROMScheme d hm) (F.pbsDecodedForger d A))
      ((4 * Qs + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  let S₀ := F.pbsStaticInfoEncodedROMScheme d m (F.pbsStaticInfoIdealKeyGen d)
    (F.pbsIdealNonzeroCoins d)
  have heq : eufCmaGame S₀ A = eufCmaGame (F.pbsWordROMScheme d hm) (F.pbsDecodedForger d A) := by
    change (F.pbsStaticInfoIdealKeyGen d).bind _ =
      ((F.pbsIdealWitnessKeyGen d).map fun k => (k.2, k)).bind _
    simp only [pmf_norm, ← OracleComp.runWith_eq_run_interpret, pbsIdealWitnessKeyGen,
      PrimeOrderGroupFamily.pbsStaticInfoIdealKeyGen]
    refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun α =>
      congrArg (PMF.bind _) (funext fun coins => ?_)))
    have hαg := smul_ne_zero α.ne_zero (F.generator_ne_zero d)
    rw [F.runWith_pbsDecodedForger d hm _ A x.ne_zero _ hαg _ _ coins ([], []), PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun ⟨⟨msg, raw⟩, cache, log⟩ => by
      simpa only [S₀, Function.comp_def, Prod.map, id_eq] using
        F.runWith_pbsStaticInfoEncodedROMScheme_verify_bind hm _ _
          (smul_ne_zero x.ne_zero (F.generator_ne_zero d)) hαg msg raw cache log)
  rw [pbsStaticInfoNativeROMScheme, ← heq]
  simp only [S₀, eufCmaGame, ← OracleComp.runWith_eq_run_interpret]
  refine ((F.closeTo_pbsStaticInfoKeyGen n d).symm.bind (δ := Qs * (4 / 2 ^ n : ℝ≥0)) fun k _ =>
    CloseTo.bind_right A.coins fun c _ => (F.closeTo_runWith_pbsStaticInfoEncodedROMScheme n d m
      _ _ k.2 (A.forge k.1 c) (hA k.1 c).1 ([], [])).bind_left _).mono (le_of_eq ?_)
  exact_mod_cast (by simpa [Nat.cast_add, Nat.cast_mul] using
    (by ring : (2 / 2 ^ n : ℝ≥0) + Qs * (4 / 2 ^ n) = (4 * Qs + 2) * (1 / 2 ^ n)))

/-- Transport an oracle-PPT native word forger against `pbsStaticInfoNativeROMScheme` to a
parameter-only query budget and `pbsWordROMScheme`. -/
theorem exists_closeTo_wordEufCmaGame_pbsStaticInfoNativeROMScheme
    (description : ℕ → F.Desc)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    (width : ℕ → ℕ) (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    {program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprogram : IsOraclePPT (encProd encBits encBits) program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      IsOraclePPTOn encReplayInput (encProd encBits encBits)
        (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word))
          c e keyC keyD) ∧
      ∀ n,
        let A := savedCoinForger machine (encBitString (width n)) c e keyC keyD n
        let budget := savedCoinBudget c e keyC keyD n
        A.CallBounded budget budget ∧
        CloseTo
          (wordEufCmaGame (encBitString (width n))
            (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) (program n))
          (eufCmaGame (F.pbsWordROMScheme (description n) (hwq n))
            (F.pbsDecodedForger (description n) A))
          ((4 * budget + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  obtain ⟨genC, genD, hgenLength⟩ := F.isPPTOn_pbsStaticInfoKeyGen.length_le
  obtain ⟨keyC, keyD, hinputBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n =>
        genC * ((encProd encUnary F.encDesc (n, description n)).length + 1) ^ genD by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      fun_prop)
  obtain ⟨k, Control, hfinite, machine, c, e, hefficient, hgame⟩ :=
    exists_eufCmaGame_savedCoinForger (gen := fun n => F.pbsStaticInfoKeyGen n (description n))
      (program := program) (fun n keys hkeys => (length_le_encProd_left encBits encBits keys).trans
        ((hgenLength (n, description n) keys hkeys).trans (hinputBound n))) hprogram
  exact ⟨k, Control, hfinite, machine, c, e, keyC, keyD, hefficient, fun n =>
    let ⟨hbudget, heq⟩ := hgame n (BitString (width n)) (encBitString (width n))
      (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) rfl
    ⟨hbudget, heq ▸ F.closeTo_eufCmaGame_pbsStaticInfoNativeROMScheme n (description n)
      (hwq n) _ hbudget⟩⟩

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
