/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Computational.ElGamal.Decodable
public import CslibFrontier.Crypto.Computational.ThresholdElGamal.Scheme
public import CslibFrontier.Crypto.Protocols.Threshold.Coalition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.List.GetD

/-!
# Static-Corruption IND-CPA Security of `(t, n)` Threshold ElGamal under `DDH`

This module formalizes static-corruption chosen-plaintext security (`Encryption.INDCPAOn`,
`Encryption.INDCPA`) for word-level trusted-dealer `(t, n)` threshold ElGamal encryption over any
prime-order group family `F : PrimeOrderGroupFamily`, assuming only `F.DDH`. While
[BonehShoup2023] Sections 11.5 (Exercise 11.5, p. 459), 22.1.1 (Lemma 22.1 and Corollary 22.2,
pp. 928–929), and 22.5.2 (pp. 977–978) supply the underlying ElGamal encryption and
Shamir/Lagrange-in-the-exponent building blocks, this trusted-dealer static-corruption
`Encryption.INDCPAOn` / `Encryption.INDCPA` reduction (without a partial-decryption oracle or DKG,
and distinct from [BonehShoup2023] Section 22.3 / Attack Game 22.5) is an original composition of
those components:

1. **Static-corruption view and strict-PPT scheme algorithms:**
   * `Cslib.Crypto.ThresholdElGamal.AdversaryView`,
     `Cslib.Crypto.ThresholdElGamal.encAdversaryView`: the adversary's Phase-1 input containing
     the full `PublicKey` (`desc`, `params`, joint key `α • g`, all `n` verification keys
     `sk_i • g`) together with the corrupted coalition's `PartyShare`s.
   * `Cslib.Crypto.ThresholdElGamal.thresholdElGamalKeyGenProb`,
     `Cslib.Crypto.ThresholdElGamal.isWellFormedThresholdView`,
     `Cslib.Crypto.ThresholdElGamal.thresholdElGamalEncryptProb`: strict-PPT (`IsPPTOn`)
     key-generation (with nonzero secret scalar via `PrimeOrderGroupFamily.sampleNonzeroExp`) and
     validated encryption (checking canonical `AdversaryView` framing, subgroup membership and
     non-identity of `jointKey`, verification-key count and membership, and plaintext membership,
     sampling nonzero ephemeral randomness via `PrimeOrderGroupFamily.sampleNonzeroExp`, and
     failing closed to `pure []` on invalid inputs) plugging directly into `Encryption.gameOn` and
     `Encryption.INDCPAOn`, together with support-level decryption correctness
     `Cslib.Crypto.ThresholdElGamal.thresholdDecryptWord_thresholdElGamalEncryptProb`.
2. **Exact share simulation and Lagrange verification-key interpolation:**
   * `Cslib.Crypto.ThresholdElGamal.simulateViewFromExps` (using
     `Cslib.Crypto.Protocols.Threshold.extendCorruptList`): extends any unauthorized `Nodup`
     corrupt coalition (`corrupt.length ≤ threshold - 1`) in polynomial time to `threshold - 1`
     parties, samples random scalar shares, and computes all `n` honest verification keys
     in the exponent via `F.lagrangeCombine` from `(0, u)` and those `threshold - 1` shares.
   * `Cslib.Crypto.ThresholdElGamal.map_restrict_fill_uniform`: exact uniformity (via
     `Shamir.uniformOfFintype_map_restrict_share`) of the restricted Shamir share vector proving
     the real keygen view and simulated view are identically distributed.
3. **Reduction to `DDH`, threshold break boundary, and fixed-group non-vacuity:**
   * `Cslib.Crypto.ThresholdElGamal.thresholdElGamalCPAGameOn`,
     `Cslib.Crypto.ThresholdElGamal.thresholdToDDHDistinguisher`: ideal-exponent threshold
     IND-CPA game and its certified uniform strict-PPT `DDH` distinguisher.
   * `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpaOn_thresholdElGamal`,
     `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpa_thresholdElGamalBit`: under `F.DDH`,
     static-corruption threshold ElGamal satisfies `Encryption.INDCPAOn` and `Encryption.INDCPA`.
   * `Cslib.Crypto.ThresholdElGamal.not_thresholdINDCPA_corruptThreshold`: when `threshold` or more
     valid distinct shares are corrupted, a uniform strict-PPT adversary decrypts using
     `partialDecryptWord` and `thresholdDecryptWord` with advantage `1`, refuting
     `Encryption.INDCPA`.
   * `Cslib.Crypto.ThresholdElGamal.not_thresholdINDCPA_const`: unconditional non-vacuity for any
     fixed group `d₀`.

## Main definitions

* `Cslib.Crypto.ThresholdElGamal.AdversaryView`,
  `Cslib.Crypto.ThresholdElGamal.encAdversaryView`
* `Cslib.Crypto.ThresholdElGamal.corruptPartyShares`,
  `Cslib.Crypto.ThresholdElGamal.extractJointKeyWord`,
  `Cslib.Crypto.ThresholdElGamal.isWellFormedThresholdView`
* `Cslib.Crypto.ThresholdElGamal.thresholdElGamalKeyGenProb`,
  `Cslib.Crypto.ThresholdElGamal.thresholdElGamalEncryptProb`
* `Cslib.Crypto.ThresholdElGamal.simulateViewFromExps`
* `Cslib.Crypto.ThresholdElGamal.AdmitsThresholdGroupElementsOn`,
  `Cslib.Crypto.ThresholdElGamal.thresholdElGamalCPAGameOn`,
  `Cslib.Crypto.ThresholdElGamal.thresholdToDDHDistinguisher`

## Ideal-sampling step

* `Cslib.Crypto.ThresholdElGamal.advantage_thresholdElGamalCPAGameOn_le_ideal`,
  `Cslib.Crypto.ThresholdElGamal.negligible_thresholdElGamalCPAGameOn_ideal`

## Main results

* `Cslib.Crypto.ThresholdElGamal.isWellFormedThresholdView_eq_true_iff`,
  `Cslib.Crypto.ThresholdElGamal.thresholdElGamalEncryptProb_of_invalid`,
  `Cslib.Crypto.ThresholdElGamal.thresholdElGamalEncryptProb_ne_cleartext`
* `Cslib.Crypto.ThresholdElGamal.isPPTOn_thresholdElGamalKeyGenProb`,
  `Cslib.Crypto.ThresholdElGamal.isPPTOn_thresholdElGamalEncryptProb`,
  `Cslib.Crypto.ThresholdElGamal.thresholdDecryptWord_thresholdElGamalEncryptProb`
* `Cslib.Crypto.ThresholdElGamal.map_restrict_fill_uniform`
* `Cslib.Crypto.ThresholdElGamal.isPPT_thresholdToDDHDistinguisher`
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpaOn_thresholdElGamal`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpa_thresholdElGamalBit`,
  `Cslib.Crypto.ThresholdElGamal.decodable_groupMsg_indcpaOn`
* `Cslib.Crypto.ThresholdElGamal.not_thresholdINDCPA_corruptThreshold`,
  `Cslib.Crypto.ThresholdElGamal.not_thresholdINDCPA_const`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 11.5 (p. 445, Exercise 11.5, p. 459), 22.1.1 (Lemma 22.1
  and Corollary 22.2, pp. 928–929), and 22.5.2 (pp. 977–978).
* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.ThresholdElGamal

open Cslib.Probability Turing.MultiTapeTM Cslib.Crypto.Encryption
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.Threshold
open scoped ENNReal NNReal

/-! ## Static-corruption adversary view and word-level scheme algorithms -/

/-- Static-corruption adversary view for `(t, n)` threshold ElGamal: the public key
(`desc`, `params`, `jointKey`, `verifyKeys`) and the corrupt coalition's `PartyShare`s. -/
@[ext]
structure AdversaryView (Desc : Type) where
  /-- Public group parameters, `(t, n)` configuration, joint key, and verification keys. -/
  publicKey : PublicKey Desc
  /-- Secret shares held by the statically corrupted coalition. -/
  corruptShares : List PartyShare
  deriving DecidableEq

/-- Bit-string framing for `AdversaryView`. -/
enc_structure encAdversaryView (Desc : Type) (encDesc : Desc ↪ List Bool) :
    AdversaryView Desc where
  publicKey : (encPublicKey Desc encDesc), corruptShares : (encList encPartyShare)

/-- Extract the statically corrupted parties' `PartyShare`s from `shares` at `0`-based indices. -/
@[expose] def corruptPartyShares (shares : List PartyShare) (corrupt : List ℕ) :
    List PartyShare :=
  corrupt.map fun i => shares.getD i ⟨0, 0⟩

/-- `corruptPartyShares` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_corruptPartyShares {α : Type} {enc : α ↪ List Bool}
    {shares : α → List PartyShare} {corrupt : α → List ℕ}
    (hs : ComputableInPolyTime shares enc (encList encPartyShare))
    (hc : ComputableInPolyTime corrupt enc (encList encUnary)) :
    ComputableInPolyTime (fun a => corruptPartyShares (shares a) (corrupt a)) enc
      (encList encPartyShare) := by
  realize_ppt [corruptPartyShares]

/-- Extract the joint public-key word from an encoded `AdversaryView`. -/
@[expose] def extractJointKeyWord (viewWord : List Bool) : List Bool :=
  undelimit (dropDelimited (dropDelimited (undelimit viewWord)))

/-- On an encoded `AdversaryView`, `extractJointKeyWord` recovers `view.publicKey.jointKey`. -/
theorem extractJointKeyWord_encAdversaryView {Desc : Type} (encDesc : Desc ↪ List Bool)
    (view : AdversaryView Desc) :
    extractJointKeyWord (encAdversaryView Desc encDesc view) = view.publicKey.jointKey := by
  simp only [extractJointKeyWord, encAdversaryView_apply, encPublicKey_apply, encProd_apply,
    encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append]

/-- `extractJointKeyWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_extractJointKeyWord :
    ComputableInPolyTime extractJointKeyWord encBits encBits := by
  realize_ppt [extractJointKeyWord]

private def decodeThresholdParams (w : List Bool) : ThresholdParams :=
  ⟨(undelimit w).length, (dropDelimited w).length⟩

private theorem decodeThresholdParams_enc (params : ThresholdParams) :
    decodeThresholdParams (encThresholdParams params) = params := by
  simp [decodeThresholdParams, encThresholdParams_apply, encProd_apply, encUnary_apply,
    undelimit_delimit_append, dropDelimited_delimit_append]

@[local fun_prop, local program_certificate]
private theorem computableInPolyTime_decodeThresholdParams {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => decodeThresholdParams (w a)) enc encThresholdParams := by
  have _ := ComputableInPolyTime.length_bits
  realize_ppt [decodeThresholdParams]

private def decodePartyShares (w : List Bool) : List PartyShare :=
  (frames w).map fun s => ⟨ofBits (undelimit s), ofBits (dropDelimited s)⟩

private theorem decodePartyShares_encList (shs : List PartyShare) :
    decodePartyShares (encList encPartyShare shs) = shs := by
  rw [decodePartyShares, frames_encList, List.map_map]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [encPartyShare_apply, encProd_apply, undelimit_delimit_append, dropDelimited_delimit_append]

@[local fun_prop, local program_certificate]
private theorem computableInPolyTime_decodePartyShares {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => decodePartyShares (w a)) enc (encList encPartyShare) := by
  have _ := computableInPolyTime_frames
  have _ := ComputableInPolyTime.bitsToNat
  realize_ppt [decodePartyShares]

/-- Word-level strict-PPT static-corruption threshold key generation, returning
`(encAdversaryView view, encKeyBundle bundle)` for `Encryption.gameOn`. -/
@[expose] noncomputable def thresholdElGamalKeyGenProb (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let bundle ← thresholdKeyGenWord F d params n
  let view : AdversaryView F.Desc :=
    ⟨bundle.publicKey, corruptPartyShares bundle.shares (corrupt n)⟩
  pure (encAdversaryView F.Desc F.encDesc view, encKeyBundle F.Desc F.encDesc bundle)

/-- `thresholdElGamalKeyGenProb` is uniform strict PPT when `d`, `params`, and `corrupt` are
computable in polynomial time. -/
theorem isPPTOn_thresholdElGamalKeyGenProb (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary)) :
    IsPPTOn encUnary (encProd encBits encBits)
      (thresholdElGamalKeyGenProb F d params corrupt) := by
  realize_ppt [thresholdElGamalKeyGenProb]

/-- Validate a threshold ElGamal adversary-view word `viewWord` for group `d` using
group-membership predicate `isElem`: `viewWord` is canonically framed as
`encAdversaryView F.Desc F.encDesc ⟨⟨d, params, jk, vks⟩, cs⟩`, `jk` satisfies `isElem (d, jk)`
and differs from the identity encoding `F.encode d 0`, `vks.length = params.numParties`, and
every verification key in `vks` satisfies `isElem (d, vk)`. -/
@[expose] def isWellFormedThresholdView (F : PrimeOrderGroupFamily)
    (isElem : F.Desc × List Bool → Bool) (d : F.Desc) (viewWord : List Bool) : Bool :=
  let pkWord := undelimit viewWord
  let rest₁ := dropDelimited pkWord
  let pWord := undelimit rest₁
  let params : ThresholdParams := ⟨(undelimit pWord).length, (dropDelimited pWord).length⟩
  let rest₂ := dropDelimited rest₁
  let jk := undelimit rest₂
  let vks := frames (dropDelimited rest₂)
  let cs := (frames (dropDelimited viewWord)).map fun s =>
    ⟨ofBits (undelimit s), ofBits (dropDelimited s)⟩
  let view : AdversaryView F.Desc := ⟨⟨d, params, jk, vks⟩, cs⟩
  (encAdversaryView F.Desc F.encDesc view == viewWord) &&
    isElem (d, jk) && (jk != F.encode d 0) &&
    (vks.length == params.numParties) &&
    vks.all fun vk => isElem (d, vk)

/-- When `isElem` accepts exactly the canonical encodings of group elements,
`isWellFormedThresholdView` holds iff `viewWord` is the canonical encoding of an `AdversaryView`
on group `d` with non-identity joint key `u ≠ 0` and `params.numParties` group-element
verification keys. -/
theorem isWellFormedThresholdView_eq_true_iff (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : F.Desc) (viewWord : List Bool) :
    isWellFormedThresholdView F isElem d viewWord = true ↔
      ∃ (params : ThresholdParams) (u : F.Carrier d) (vks : List (F.Carrier d))
        (cs : List PartyShare),
        u ≠ 0 ∧ vks.length = params.numParties ∧
          viewWord = encAdversaryView F.Desc F.encDesc
            ⟨⟨d, params, F.encode d u, vks.map (F.encode d)⟩, cs⟩ := by
  constructor
  · intro h
    dsimp only [isWellFormedThresholdView] at h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true, hmem,
      Set.mem_range] at h
    obtain ⟨⟨⟨⟨hview, ⟨u, hu⟩⟩, hu0⟩, hlen⟩, hvks⟩ := h
    have liftList : ∀ l : List (List Bool),
        (∀ vk ∈ l, ∃ y : F.Carrier d, F.encode d y = vk) →
        ∃ vks : List (F.Carrier d), vks.map (F.encode d) = l := by
      intro l hl
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons hd tl ih =>
        obtain ⟨y, hy⟩ := hl hd List.mem_cons_self
        obtain ⟨ys, hys⟩ := ih fun vk hvk => hl vk (List.mem_cons_of_mem _ hvk)
        exact ⟨y :: ys, by simp [hy, hys]⟩
    obtain ⟨vks, hvks_eq⟩ := liftList _ hvks
    refine ⟨decodeThresholdParams (undelimit (dropDelimited (undelimit viewWord))), u, vks,
      decodePartyShares (dropDelimited viewWord),
      fun h0 => hu0 (hu ▸ congrArg (F.encode d) h0), ?_, ?_⟩
    · rw [← List.length_map (F.encode d), hvks_eq, hlen]
      rfl
    · conv_lhs => rw [← hview]
      exact congrArg (encAdversaryView F.Desc F.encDesc)
        (AdversaryView.ext (PublicKey.ext rfl rfl hu.symm hvks_eq.symm) rfl)
  · rintro ⟨params, u, vks, cs, hu0, hlen, rfl⟩
    have h1 : decodeThresholdParams (undelimit (dropDelimited
        (undelimit (encAdversaryView F.Desc F.encDesc
          ⟨⟨d, params, F.encode d u, vks.map (F.encode d)⟩, cs⟩)))) = params := by
      simp only [encAdversaryView_apply, encPublicKey_apply, encProd_apply,
        undelimit_delimit_append, dropDelimited_delimit_append, decodeThresholdParams_enc]
    have h2 : decodePartyShares (dropDelimited (encAdversaryView F.Desc F.encDesc
        ⟨⟨d, params, F.encode d u, vks.map (F.encode d)⟩, cs⟩)) = cs := by
      simp only [encAdversaryView_apply, encProd_apply, dropDelimited_delimit_append,
        decodePartyShares_encList]
    have h3 : frames (dropDelimited (dropDelimited (dropDelimited
        (undelimit (encAdversaryView F.Desc F.encDesc
          ⟨⟨d, params, F.encode d u, vks.map (F.encode d)⟩, cs⟩))))) =
        vks.map (F.encode d) := by
      simp [encAdversaryView_apply, encPublicKey_apply, encProd_apply, encBits_apply,
        undelimit_delimit_append, dropDelimited_delimit_append, frames_encList]
    have h4 := extractJointKeyWord_encAdversaryView F.encDesc
      (⟨⟨d, params, F.encode d u, vks.map (F.encode d)⟩, cs⟩ : AdversaryView F.Desc)
    unfold isWellFormedThresholdView
    dsimp only
    change (encAdversaryView F.Desc F.encDesc ⟨⟨d,
        decodeThresholdParams (undelimit (dropDelimited (undelimit _))),
        extractJointKeyWord _, frames (dropDelimited (dropDelimited (dropDelimited (undelimit _)))),
        ⟩, decodePartyShares (dropDelimited _)⟩ == _) &&
      isElem (d, extractJointKeyWord _) && (extractJointKeyWord _ != F.encode d 0) &&
      ((frames (dropDelimited (dropDelimited (dropDelimited (undelimit _))))).length ==
        (decodeThresholdParams (undelimit (dropDelimited (undelimit _)))).numParties) &&
      (frames (dropDelimited (dropDelimited (dropDelimited (undelimit _))))).all
        (fun vk => isElem (d, vk)) = true
    rw [h1, h2, h3, h4]
    simp [hmem, hu0, hlen, (F.encode_injective d).ne_iff]

private theorem isWellFormedThresholdView_dealKeySharesWord (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d : F.Desc) (params : ThresholdParams) (corrupt : List ℕ) (sk : ℕ) (tail : List ℕ)
    (hsk : (sk : ZMod (F.order d)) ≠ 0) :
    let bundle := dealKeySharesWord F d params (sk :: tail)
    isWellFormedThresholdView F isElem d
      (encAdversaryView F.Desc F.encDesc
        ⟨bundle.publicKey, corruptPartyShares bundle.shares corrupt⟩) = true := by
  intro bundle
  rw [isWellFormedThresholdView_eq_true_iff F hmem]
  let vks : List (F.Carrier d) :=
    ((List.range params.numParties).map (· + 1)).map fun p =>
      (Polynomial.evalCoeffListMod (F.order d) p (sk :: tail) : ZMod (F.order d)) • F.generator d
  refine ⟨params, (sk : ZMod (F.order d)) • F.generator d, vks,
    corruptPartyShares bundle.shares corrupt, smul_ne_zero hsk (F.generator_ne_zero d),
    by simp [vks], ?_⟩
  congr 1
  refine AdversaryView.ext (PublicKey.ext rfl rfl ?_ ?_) rfl
  · simp [bundle, dealKeySharesWord, F.encodeElGamalPublicKey_eq_encode]
  · simp [bundle, dealKeySharesWord, vks, List.map_map, Function.comp_def,
      F.encodeElGamalPublicKey_eq_encode]

private theorem computableInPolyTime_isWellFormedThresholdView (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {viewWord : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hv : ComputableInPolyTime viewWord enc encBits) :
    ComputableInPolyTime (fun a => isWellFormedThresholdView F isElem (d a) (viewWord a))
      enc encBool := by
  have hparams : ComputableInPolyTime
      (fun a => decodeThresholdParams (undelimit (dropDelimited (undelimit (viewWord a)))))
      enc encThresholdParams :=
    computableInPolyTime_decodeThresholdParams (by realize_ppt)
  have hcs : ComputableInPolyTime (fun a => decodePartyShares (dropDelimited (viewWord a)))
      enc (encList encPartyShare) :=
    computableInPolyTime_decodePartyShares (by realize_ppt)
  have hvks : ComputableInPolyTime
      (fun a => frames (dropDelimited (dropDelimited (dropDelimited (undelimit (viewWord a))))))
      enc (encList encBits) := by
    have _ := computableInPolyTime_frames
    realize_ppt
  have hview : ComputableInPolyTime
      (fun a => encAdversaryView F.Desc F.encDesc
        ⟨⟨d a, decodeThresholdParams (undelimit (dropDelimited (undelimit (viewWord a)))),
          extractJointKeyWord (viewWord a),
          frames (dropDelimited (dropDelimited (dropDelimited (undelimit (viewWord a)))))⟩,
          decodePartyShares (dropDelimited (viewWord a))⟩) enc encBits :=
    (by realize_ppt : ComputableInPolyTime
      (fun a => (⟨⟨d a, decodeThresholdParams (undelimit (dropDelimited (undelimit (viewWord a)))),
        extractJointKeyWord (viewWord a),
        frames (dropDelimited (dropDelimited (dropDelimited (undelimit (viewWord a)))))⟩,
        decodePartyShares (dropDelimited (viewWord a))⟩ : AdversaryView F.Desc))
      enc (encAdversaryView F.Desc F.encDesc)).encoding_comp
  have hlen : ComputableInPolyTime
      (fun a => (frames (dropDelimited (dropDelimited (dropDelimited
        (undelimit (viewWord a)))))).length ==
        (decodeThresholdParams (undelimit (dropDelimited (undelimit (viewWord a))))).numParties)
      enc encBool :=
    (ComputableInPolyTime.length_list_binary' hvks).beq
      (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt))
  have hall : ComputableInPolyTime
      (fun a => (frames (dropDelimited (dropDelimited (dropDelimited
        (undelimit (viewWord a)))))).all fun vk => isElem (d a, vk)) enc encBool :=
    ComputableInPolyTime.allWith hisElem hd hvks
  have hzero := F.computableInPolyTime_encode_zero hd
  have hjk : ComputableInPolyTime (fun a => extractJointKeyWord (viewWord a)) enc encBits := by
    realize_ppt
  have hfull : ComputableInPolyTime
      (fun a => (encAdversaryView F.Desc F.encDesc
        ⟨⟨d a, decodeThresholdParams (undelimit (dropDelimited (undelimit (viewWord a)))),
          extractJointKeyWord (viewWord a),
          frames (dropDelimited (dropDelimited (dropDelimited (undelimit (viewWord a)))))⟩,
          decodePartyShares (dropDelimited (viewWord a))⟩ == viewWord a) &&
        isElem (d a, extractJointKeyWord (viewWord a)) &&
        (extractJointKeyWord (viewWord a) != F.encode (d a) 0) &&
        ((frames (dropDelimited (dropDelimited (dropDelimited
          (undelimit (viewWord a)))))).length ==
          (decodeThresholdParams
            (undelimit (dropDelimited (undelimit (viewWord a))))).numParties) &&
        (frames (dropDelimited (dropDelimited (dropDelimited
          (undelimit (viewWord a)))))).all fun vk => isElem (d a, vk)) enc encBool := by
    realize_ppt
  exact hfull.of_enc_eq fun _ => rfl

/-- Word-level strict-PPT threshold ElGamal encryption taking an encoded `AdversaryView` as the
public-key input of `Encryption.gameOn`: validates `viewWord` via `isWellFormedThresholdView`
and plaintext group membership via `isElem` (failing closed to `pure []` on invalid views or
out-of-group plaintexts), and samples nonzero ephemeral randomness via `F.sampleNonzeroExp`. -/
@[expose] noncomputable def thresholdElGamalEncryptProb (F : PrimeOrderGroupFamily)
    (isElem : F.Desc × List Bool → Bool) {Msg : Type}
    (encodeMsg : F.Desc → Msg → List Bool) (d : ℕ → F.Desc) (n : ℕ) (viewWord : List Bool)
    (m : Msg) : ProbComp (List Bool) :=
  if isWellFormedThresholdView F isElem (d n) viewWord && isElem (d n, encodeMsg (d n) m) then
    do
      let b ← F.sampleNonzeroExp n (d n)
      let p := F.encodeElGamalEncrypt (d n, extractJointKeyWord viewWord, encodeMsg (d n) m, b)
      pure (encCiphertext ⟨p.1, p.2⟩)
  else
    pure []

/-- `thresholdElGamalEncryptProb` fails closed to `pure []` whenever `viewWord` fails
`isWellFormedThresholdView` or the encoded plaintext fails `isElem`. -/
theorem thresholdElGamalEncryptProb_of_invalid (F : PrimeOrderGroupFamily)
    (isElem : F.Desc × List Bool → Bool) {Msg : Type}
    (encodeMsg : F.Desc → Msg → List Bool) (d : ℕ → F.Desc) (n : ℕ) (viewWord : List Bool)
    (m : Msg)
    (h : isWellFormedThresholdView F isElem (d n) viewWord = false ∨
      isElem (d n, encodeMsg (d n) m) = false) :
    thresholdElGamalEncryptProb F isElem encodeMsg d n viewWord m = pure [] := by
  rcases h with hv | hm
  · simp [thresholdElGamalEncryptProb, hv]
  · simp [thresholdElGamalEncryptProb, hm]

/-- `thresholdElGamalEncryptProb` never emits the zero-randomness cleartext ciphertext
`encCiphertext ⟨F.encode (d n) 0, encodeMsg (d n) m⟩`, and on every well-formed view and
group-element plaintext `F.encode (d n) x` emits non-identity ephemeral `c₁ ≠ F.encode (d n) 0`
and strictly masked body `c₂ ≠ F.encode (d n) x`. -/
theorem thresholdElGamalEncryptProb_ne_cleartext (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    {Msg : Type} (encodeMsg : F.Desc → Msg → List Bool) (d : ℕ → F.Desc) (n : ℕ)
    (viewWord : List Bool) (m : Msg) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (thresholdElGamalEncryptProb F isElem encodeMsg d n viewWord m)).support) :
    ct ≠ encCiphertext ⟨F.encode (d n) 0, encodeMsg (d n) m⟩ ∧
      (∀ x : F.Carrier (d n),
        isWellFormedThresholdView F isElem (d n) viewWord = true →
        encodeMsg (d n) m = F.encode (d n) x →
        undelimit ct ≠ F.encode (d n) 0 ∧ dropDelimited ct ≠ F.encode (d n) x) := by
  by_cases hguard :
      isWellFormedThresholdView F isElem (d n) viewWord = true ∧
        isElem (d n, encodeMsg (d n) m) = true
  · simp only [thresholdElGamalEncryptProb, hguard.1, hguard.2, Bool.and_self, ↓reduceIte] at hct
    supp_cases hct with ⟨b, hb, rfl⟩
    have hb0 : (b : ZMod (F.order (d n))) ≠ 0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp n _ hb
    have hbg : (b : ZMod (F.order (d n))) • F.generator (d n) ≠ 0 :=
      smul_ne_zero hb0 (F.generator_ne_zero (d n))
    have hc1 : F.encode (d n) ((b : ZMod (F.order (d n))) • F.generator (d n)) ≠
        F.encode (d n) 0 := (F.encode_injective (d n)).ne hbg
    refine ⟨?_, fun x hv hm => ?_⟩
    · intro heq
      have hfst := congrArg undelimit heq
      simp only [encCiphertext_apply, encProd_apply, encBits_apply, undelimit_delimit_append,
        PrimeOrderGroupFamily.encodeElGamalEncrypt, PrimeOrderGroupFamily.encRand,
        F.smul_encode] at hfst
      exact hc1 hfst
    · obtain ⟨params, u, vks, cs, hu0, _, rfl⟩ :=
        (isWellFormedThresholdView_eq_true_iff F hmem (d n) viewWord).mp hv
      simp only [encCiphertext_apply, encProd_apply, encBits_apply, undelimit_delimit_append,
        dropDelimited_delimit_append, extractJointKeyWord_encAdversaryView, hm,
        PrimeOrderGroupFamily.encodeElGamalEncrypt, PrimeOrderGroupFamily.encRand,
        PrimeOrderGroupFamily.encPk, PrimeOrderGroupFamily.encMsg, F.smul_encode, F.add_encode]
      refine ⟨hc1, (F.encode_injective (d n)).ne fun heq => ?_⟩
      have hbu : (b : ZMod (F.order (d n))) • u = 0 := add_eq_right.mp heq
      exact smul_ne_zero hb0 hu0 hbu
  · have hfalse : (isWellFormedThresholdView F isElem (d n) viewWord &&
        isElem (d n, encodeMsg (d n) m)) = false := by
      cases hv : isWellFormedThresholdView F isElem (d n) viewWord <;>
        cases hm : isElem (d n, encodeMsg (d n) m) <;> simp_all
    simp only [thresholdElGamalEncryptProb, hfalse, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    refine ⟨fun heq => delimit_ne_nil _ (List.append_eq_nil_iff.mp heq.symm).1,
      fun x hv hm => absurd ⟨hv, (hmem (d n) _).mpr ⟨x, hm.symm⟩⟩ hguard⟩

/-- `thresholdElGamalEncryptProb` is uniform strict PPT whenever `isElem`, `encodeMsg`, and `d`
are computable in polynomial time. -/
theorem isPPTOn_thresholdElGamalEncryptProb (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    {Msg : Type} {encMsg : Msg ↪ List Bool} {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, viewWord, m⟩ => thresholdElGamalEncryptProb F isElem encodeMsg d n viewWord m) := by
  have _ := F.computableInPolyTime_encodeElGamalEncrypt
  have _ := computableInPolyTime_isWellFormedThresholdView F hisElem
    (enc := encKeyedInput encMsg) (d := fun p => d p.1) (viewWord := fun p => p.2.1)
    (by realize_ppt) (by realize_ppt)
  realize_ppt [thresholdElGamalEncryptProb]

/-! ## Constructive superset completion and share simulation -/

/-- Construct a simulated `AdversaryView` from joint key element `u : F.Carrier d` and scalar
shares `exps` evaluated at `extendCorruptList params.numParties (params.threshold - 1) corrupt`:
every verification key is interpolated in the exponent using `F.lagrangeCombine` from
`(0, u)` and the simulated party points. -/
@[expose] def simulateViewFromExps (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (corrupt : List ℕ) (u : F.Carrier d)
    (exps : List ℕ) : AdversaryView F.Desc :=
  let full := extendCorruptList params.numParties (params.threshold - 1) corrupt
  let pairs := full.zip exps
  let fullShares : List PartyShare := pairs.map fun q => ⟨q.1 + 1, q.2 % F.order d⟩
  let nodes : List (ℕ × F.Carrier d) :=
    (0, u) :: pairs.map fun q => (q.1 + 1, (q.2 : ZMod (F.order d)) • F.generator d)
  let vks := ((List.range params.numParties).map (· + 1)).map fun x =>
    F.encode d (F.lagrangeCombine d x nodes)
  ⟨⟨d, params, F.encode d u, vks⟩, fullShares.take corrupt.length⟩

private theorem simulateViewFromExps_congr_mod (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (corrupt : List ℕ) (u : F.Carrier d) (exps : List ℕ) :
    simulateViewFromExps F d params corrupt u exps =
      simulateViewFromExps F d params corrupt u (exps.map (· % F.order d)) := by
  have hzip {β : Type} (f : ℕ → ℕ → β) (hf : ∀ a b, f a (b % F.order d) = f a b) :
      ((extendCorruptList params.numParties (params.threshold - 1) corrupt).zip exps).map
        (fun q => f q.1 q.2) =
      ((extendCorruptList params.numParties (params.threshold - 1) corrupt).zip
        (exps.map (· % F.order d))).map (fun q => f q.1 q.2) :=
    List.ext_getElem (by simp) fun k hk _ => by simp [hf]
  simp only [simulateViewFromExps,
    hzip (fun a b => (a + 1, (b : ZMod (F.order d)) • F.generator d)) (by simp),
    hzip (fun a b => (⟨a + 1, b % F.order d⟩ : PartyShare)) (by simp)]

/-- Polynomial-time computability of `simulateViewFromExps` from polynomial-time schedules and
exponent lists. -/
theorem computableInPolyTime_simulateViewFromExps (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {params : α → ThresholdParams}
    {corrupt : α → List ℕ} {u : (a : α) → F.Carrier (d a)} {exps : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime params enc encThresholdParams)
    (hc : ComputableInPolyTime corrupt enc (encList encUnary))
    (hu : ComputableInPolyTime (fun a => F.encode (d a) (u a)) enc encBits)
    (he : ComputableInPolyTime exps enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => simulateViewFromExps F (d a) (params a) (corrupt a) (u a) (exps a)) enc
      (encAdversaryView F.Desc F.encDesc) := by
  let pairs (a : α) :=
    (extendCorruptList (params a).numParties ((params a).threshold - 1) (corrupt a)).zip (exps a)
  have _ := F.computableInPolyTime_encodeElGamalPublicKey
  have hnodes : ComputableInPolyTime
      (fun q : α × ℕ => ((0, u q.1) :: (pairs q.1).map fun r =>
        (r.1 + 1, (r.2 : ZMod (F.order (d q.1))) • F.generator (d q.1))).map
        fun s => (s.1, F.encode (d q.1) s.2))
      (encProd enc encNat) (encList (encProd encNat encBits)) :=
    (by realize_ppt : ComputableInPolyTime (fun q : α × ℕ => (0, F.encode (d q.1) (u q.1)) ::
      (pairs q.1).map fun r => (r.1 + 1, F.encodeElGamalPublicKey (d q.1, r.2)))
      (encProd enc encNat) (encList (encProd encNat encBits))).of_enc_eq
      fun q => by simp [F.encodeElGamalPublicKey_eq_encode, List.map_map, Function.comp_def]
  have _ := ComputableInPolyTime.mapWith
    (F.computableInPolyTime_encode_lagrangeCombine (by realize_ppt) (.snd enc encNat) hnodes) .id'
    (by realize_ppt : ComputableInPolyTime
      (fun a => (List.range (params a).numParties).map (· + 1)) enc (encList encNat))
  realize_ppt [simulateViewFromExps]

private theorem evalCoeffListMod_eq_share_val (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (α : ZMod (F.order d))
    (r : Shamir.Randomness (params.shamirParams F d h)) (i : Fin params.numParties) :
    Polynomial.evalCoeffListMod (F.order d) (i.val + 1) (α.val :: (List.ofFn r).map ZMod.val) =
      (Shamir.share (params.shamirParams F d h) r α i).val := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  rw [← ZMod.val_natCast_of_lt (Polynomial.evalCoeffListMod_lt_modulus (p := F.order d) _ _)]
  congr 1
  simpa [ThresholdParams.shamirParams, Shamir.zmodShamirParams, ZMod.natCast_zmod_val] using
    evalCoeffListMod_cast_eq_share F d params h α.val ((List.ofFn r).map ZMod.val)
      (by simp [ThresholdParams.shamirParams, Shamir.zmodShamirParams]) i

/-- **Algebraic simulation identity**: the real `AdversaryView` dealt by `dealKeySharesWord` from
`(α, r)` equals `simulateViewFromExps` evaluated at `(α • g)` and the honest shares of `(α, r)` on
`extendCorruptList`. -/
private theorem view_dealKeySharesWord_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (corrupt : List ℕ)
    (hnodup : corrupt.Nodup) (hbound : ∀ i ∈ corrupt, i < params.numParties)
    (hle : corrupt.length ≤ params.threshold - 1) (α : ZMod (F.order d))
    (r : Shamir.Randomness (params.shamirParams F d h)) :
    let bundle := dealKeySharesWord F d params (α.val :: (List.ofFn r).map ZMod.val)
    let full := extendCorruptList params.numParties (params.threshold - 1) corrupt
    let exps := full.map fun idx =>
      if hlt : idx < params.numParties then
        (Shamir.share (params.shamirParams F d h) r α ⟨idx, hlt⟩).val
      else 0
    (⟨bundle.publicKey, corruptPartyShares bundle.shares corrupt⟩ : AdversaryView F.Desc) =
      simulateViewFromExps F d params corrupt (α • F.generator d) exps := by
  intro bundle full exps
  let P := params.shamirParams F d h
  let f := Shamir.Polynomial.sharingPolynomial α (Shamir.Polynomial.tailPolynomial P.threshold r)
  have hlen : full.length = params.threshold - 1 :=
    extendCorruptList_length ((Nat.sub_le _ _).trans h.2.1) hle
  have hfull_lt : ∀ i ∈ full, i < params.numParties := fun _ hi => extendCorruptList_lt hbound hi
  have hfdeg : f.degree < (0 :: full.map (· + 1)).length :=
    (_root_.Polynomial.degree_le_natDegree.trans <| WithBot.coe_le_coe.mpr <|
      Shamir.Polynomial.natDegree_sharingPolynomial_le α _
        (Shamir.Polynomial.tailPolynomial_degree_lt _ r)).trans_lt <|
      WithBot.coe_lt_coe.mpr (by
        simp [ThresholdParams.shamirParams, Shamir.zmodShamirParams, hlen])
  have hnodes : ((0 :: full.map (· + 1)).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup := by
    simp only [List.map_cons, List.nodup_cons, List.map_map, List.mem_map, Function.comp_def,
      Nat.cast_zero, not_exists, not_and]
    exact ⟨fun j hj => P.point_nonzero ⟨j, hfull_lt j hj⟩, (extendCorruptList_nodup hnodup).map_on
      fun i hi j hj hij => Fin.val_eq_of_eq (P.point_injective (a₁ := ⟨i, hfull_lt i hi⟩)
        (a₂ := ⟨j, hfull_lt j hj⟩) hij)⟩
  have hnodesEq : (0, α • F.generator d) :: (full.zip exps).map (fun q =>
        (q.1 + 1, (q.2 : ZMod (F.order d)) • F.generator d)) =
      (0 :: full.map (· + 1)).map fun (j : ℕ) =>
        (j, f.eval (j : ZMod (F.order d)) • F.generator d) :=
    congrArg₂ List.cons (by simp [f, Shamir.Polynomial.sharingPolynomial_eval]) <|
      List.ext_getElem (by simp [exps]) fun k hk _ => by
        simp [exps, hfull_lt _ (List.getElem_mem (by simpa [exps] using hk : k < full.length)),
          Shamir.share, f, P, ThresholdParams.shamirParams, Shamir.zmodShamirParams]
  dsimp only [full] at hlen
  refine AdversaryView.ext (PublicKey.ext rfl rfl
    (by simp [bundle, dealKeySharesWord, simulateViewFromExps, F.encodeElGamalPublicKey_eq_encode])
    (List.ext_getElem (by simp [bundle, dealKeySharesWord, simulateViewFromExps]) fun i hi _ => by
      simp only [bundle, dealKeySharesWord, simulateViewFromExps, List.getElem_map,
        List.getElem_range, F.encodeElGamalPublicKey_eq_encode,
        evalCoeffListMod_eq_share_val F d params h α r
          ⟨i, by simpa [bundle, dealKeySharesWord] using hi⟩, ZMod.natCast_zmod_val]
      rw [hnodesEq, F.lagrangeCombine_eval_smul d hnodes hfdeg (i + 1) (F.generator d)]
      simp only [Shamir.share, f, P, ThresholdParams.shamirParams, Shamir.point_zmodShamirParams]))
    (List.ext_getElem (by simp only [corruptPartyShares, simulateViewFromExps, exps, full,
      List.length_map, List.length_take, List.length_zip, min_self, hlen]; omega) fun k hk _ => by
      have hk' : k < corrupt.length := by simpa [corruptPartyShares] using hk
      have hlt := hbound _ (List.getElem_mem hk')
      simp only [corruptPartyShares, simulateViewFromExps, List.getElem_take, List.getElem_map,
        List.getElem_zip, exps]
      rw [List.getD_eq_getElem _ _ (by simp [bundle, dealKeySharesWord, hlt])]
      simp only [bundle, dealKeySharesWord, full, extendCorruptList, List.getElem_map,
        List.getElem_range, evalCoeffListMod_eq_share_val F d params h α r ⟨corrupt[k], hlt⟩,
        List.getElem_append_left hk', hlt, ↓reduceDIte, Nat.mod_eq_of_lt (ZMod.val_lt _)])

/-- **Exact share simulation distribution identity**: for any secret `α : ZMod (F.order d)` and
any unauthorized `Nodup` coalition, the Shamir shares on `extendCorruptList` induced by a
uniform `Randomness` vector have the exact uniform distribution `(Fin (t - 1) → ZMod q)`. -/
theorem map_restrict_fill_uniform (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (corrupt : List ℕ)
    (hnodup : corrupt.Nodup) (hbound : ∀ i ∈ corrupt, i < params.numParties)
    (hle : corrupt.length ≤ params.threshold - 1) (α : ZMod (F.order d)) :
    (PMF.uniformOfFintype (Shamir.Randomness (params.shamirParams F d h))).map
      (fun r =>
        (extendCorruptList params.numParties (params.threshold - 1) corrupt).map fun idx =>
          if hlt : idx < params.numParties then
            (Shamir.share (params.shamirParams F d h) r α ⟨idx, hlt⟩).val
          else 0) =
      (PMF.uniformOfFintype (Fin (params.threshold - 1) → ZMod (F.order d))).map
        (fun y => List.ofFn fun k : Fin (params.threshold - 1) => (y k).val) := by
  let full := extendCorruptList params.numParties (params.threshold - 1) corrupt
  have hlen : full.length = params.threshold - 1 :=
    extendCorruptList_length ((Nat.sub_le _ _).trans h.2.1) hle
  have hfull_lt : ∀ i ∈ full, i < params.numParties := fun _ hi => extendCorruptList_lt hbound hi
  let fullFin : List (Fin params.numParties) := full.attach.map fun ⟨i, hi⟩ => ⟨i, hfull_lt i hi⟩
  have hfin_nodup : fullFin.Nodup :=
    (List.nodup_attach.mpr (extendCorruptList_nodup hnodup)).map_on fun _ _ _ _ hab =>
      Subtype.ext (Fin.mk.inj hab)
  let e : Fin (params.threshold - 1) ≃ fullFin.toFinset :=
    { toFun := fun k => ⟨fullFin[k.val]'(by simp [fullFin, hlen]),
        List.mem_toFinset.mpr (List.getElem_mem _)⟩
      invFun := fun i => ⟨fullFin.idxOf i.val, by
        simpa [fullFin, hlen] using List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp i.property)⟩
      left_inv := fun k => Fin.ext (hfin_nodup.idxOf_getElem k.val (by simp [fullFin, hlen]))
      right_inv := fun i => Subtype.ext (List.getElem_idxOf _) }
  have hsh := Shamir.uniformOfFintype_map_restrict_share (params.shamirParams F d h)
    fullFin.toFinset (le_of_eq ((List.toFinset_card_of_nodup hfin_nodup).trans
      (by simp [fullFin, hlen, ThresholdParams.shamirParams, Shamir.zmodShamirParams]))) α
  let : Nonempty (ZMod (F.order d)) := ⟨0⟩
  trans (PMF.uniformOfFintype (fullFin.toFinset → ZMod (F.order d))).map
      (fun g => List.ofFn fun k : Fin (params.threshold - 1) => (g (e k)).val)
  · rw [← hsh, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r =>
      List.ext_getElem (by simp [full, hlen]) fun k hk _ => by
        simp [full, fullFin, e, hfull_lt _ (List.getElem_mem (by simpa [full] using hk))])
  · relabel_uniform (Equiv.piCongrLeft' (fun _ => ZMod (F.order d)) e.symm)

/-! ## Ideal IND-CPA game, certified DDH reduction, and `Encryption.INDCPAOn` -/

/-- The admissibility predicate `valid` admits only group elements under `encodeMsg` for every
threshold adversary view whose public group description lies in `(setup n).support`. -/
@[expose] def AdmitsThresholdGroupElementsOn (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {Msg : Type} (encodeMsg : F.Desc → Msg → List Bool)
    (valid : ℕ → List Bool → Msg → Msg → Bool) : Prop :=
  ∀ n, ∀ d ∈ (setup n).support, ∀ (params : ThresholdParams) (jointKey : List Bool)
    (vks : List (List Bool)) (cs : List PartyShare) (m₀ m₁ : Msg),
    valid n (encAdversaryView F.Desc F.encDesc ⟨⟨d, params, jointKey, vks⟩, cs⟩) m₀ m₁ = true →
      (∃ x₀ : F.Carrier d, encodeMsg d m₀ = F.encode d x₀) ∧
        (∃ x₁ : F.Carrier d, encodeMsg d m₁ = F.encode d x₁)

/-- Every pair of bit messages encodes group elements via `F.encodeBit`, so the always-true
predicate satisfies `AdmitsThresholdGroupElementsOn`. -/
theorem admitsThresholdGroupElementsOn_encodeBit (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) :
    AdmitsThresholdGroupElementsOn F setup F.encodeBit (fun _ _ _ _ => true) :=
  fun _ d _ _ _ _ _ m₀ m₁ _ =>
    ⟨⟨F.bitElement d m₀, F.encodeBit_eq_encode_bitElement d m₀⟩,
     ⟨F.bitElement d m₁, F.encodeBit_eq_encode_bitElement d m₁⟩⟩

/-- Ideal-exponent static-corruption threshold IND-CPA experiment over `setup : ℕ → PMF F.Desc`
and `(params, corrupt)`. -/
@[expose] noncomputable def thresholdElGamalCPAGameOn (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let r ← PMF.uniformOfFintype (Fin ((params n).threshold - 1) → ZMod (F.order d))
  let coeffs := α.val :: (List.ofFn r).map ZMod.val
  let bundle := dealKeySharesWord F d (params n) coeffs
  let view : AdversaryView F.Desc :=
    ⟨bundle.publicKey, corruptPartyShares bundle.shares (corrupt n)⟩
  let viewWord := encAdversaryView F.Desc F.encDesc view
  let choice ← ProbComp.eval (adversary.choose n viewWord)
  if valid n viewWord choice.msg₀ choice.msg₁ then
    let β ← PMF.uniformOfFintype (ZMod (F.order d))
    let m := if bit then choice.msg₁ else choice.msg₀
    let ct : Ciphertext :=
      ⟨F.encode d (β • F.generator d),
        F.add (d, F.encode d ((α * β) • F.generator d), encodeMsg d m)⟩
    ProbComp.eval (adversary.guess n choice.state (encCiphertext ct))
  else
    PMF.pure false

/-- **Certified DDH distinguisher** from a static-corruption threshold ElGamal adversary: given
a DDH challenge `(d, u, v, w)`, it samples `(params n).threshold - 1` scalar shares, interpolates
all honest verification keys in the exponent via `F.lagrangeCombine`, passes the simulated
`AdversaryView` to `adversary.choose`, and masks the challenge message using `w`. -/
@[expose] noncomputable def thresholdToDDHDistinguisher (F : PrimeOrderGroupFamily)
    (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) : F.DDHDistinguisher :=
  fun n d u v w => do
    let exps ← OracleComp.replicate ((params n).threshold - 1) (F.sampleExp n d)
    let viewWord := encAdversaryView F.Desc F.encDesc
      (simulateViewFromExps F d (params n) (corrupt n) u exps)
    let choice ← adversary.choose n viewWord
    if valid n viewWord choice.msg₀ choice.msg₁ then
      let m := if bit then choice.msg₁ else choice.msg₀
      let ct : Ciphertext := ⟨F.encode d v, F.add (d, F.encode d w, encodeMsg d m)⟩
      adversary.guess n choice.state (encCiphertext ct)
    else
      pure false

/-- `thresholdToDDHDistinguisher` is uniform strict PPT whenever `params`, `corrupt`, `valid`,
`encodeMsg`, and `adversary` are efficient. -/
theorem isPPT_thresholdToDDHDistinguisher {F : PrimeOrderGroupFamily}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    {adversary : Encryption.AdversaryOf Msg}
    (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) (bit : Bool) :
    (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary bit).IsPPT := by
  have hch := hA.choose.on
  have hgu := hA.guess
  have _ := @F.encDDHInput_secParam_polyTime
  have _ := @F.encDDHInput_groupParameters_polyTime
  have _ := @F.encDDHInput_leftPublic_polyTime
  have _ := @F.encDDHInput_rightPublic_polyTime
  have _ := @F.encDDHInput_candidateShared_polyTime
  have _ := (computableInPolyTime_simulateViewFromExps F
    (enc := encProd F.encDDHInput (encList encNat)) (d := fun q => q.1.groupParameters)
    (params := fun q => params q.1.secParam) (corrupt := fun q => corrupt q.1.secParam)
    (u := fun q => q.1.leftPublic) (exps := fun q => q.2) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)).encoding_comp
  realize_ppt [PrimeOrderGroupFamily.DDHDistinguisher.IsPPT,
    CyclicGroupFamily.DDHDistinguisherFor.IsPPTWith, thresholdToDDHDistinguisher]

private noncomputable def thresholdCPACont (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) (d : F.Desc)
    (α : ZMod (F.order d)) (view : AdversaryView F.Desc) : Game :=
  let viewWord := encAdversaryView F.Desc F.encDesc view
  (ProbComp.eval (adversary.choose n viewWord)).bind fun choice =>
    if valid n viewWord choice.msg₀ choice.msg₁ then
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        ProbComp.eval (adversary.guess n choice.state (encCiphertext
          ⟨F.encode d (β • F.generator d), F.add (d, F.encode d ((α * β) • F.generator d),
            encodeMsg d (if bit then choice.msg₁ else choice.msg₀))⟩))
    else PMF.pure false

private noncomputable def thresholdElGamalSimGame (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (PMF.uniformOfFintype (Fin ((params n).threshold - 1) → ZMod (F.order d))).bind fun y =>
        thresholdCPACont F valid encodeMsg adversary bit n d α
          (simulateViewFromExps F d (params n) (corrupt n) (α • F.generator d)
            (List.ofFn fun k => (y k).val))

private theorem thresholdElGamalSimGame_eq_cpaGameOn (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, (params n).Valid F d) (hnodup : (corrupt n).Nodup)
    (hbound : ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : (corrupt n).length ≤ (params n).threshold - 1) :
    thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary bit n =
      thresholdElGamalSimGame F valid encodeMsg setup params corrupt adversary bit n := by
  simp only [thresholdElGamalCPAGameOn, thresholdElGamalSimGame, rhl_inline]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd =>
    Probability.PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  refine Eq.trans ?_
    ((congrArg (PMF.bind · fun exps => thresholdCPACont F valid encodeMsg adversary bit n d α
        (simulateViewFromExps F d (params n) (corrupt n) (α • F.generator d) exps))
      (map_restrict_fill_uniform F d (params n) (hvalid d hd)
        (corrupt n) hnodup hbound hle α)).trans (PMF.bind_map ..))
  rw [PMF.bind_map]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun r _ =>
    congrArg (thresholdCPACont F valid encodeMsg adversary bit n d α)
      (view_dealKeySharesWord_eq F d (params n) (hvalid d hd) (corrupt n) hnodup hbound hle α r)

private theorem advantage_ddhRealGame_thresholdElGamalSimGame_le (F : PrimeOrderGroupFamily)
    {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Game.advantage
      (F.ddhRealGame setup
        (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary bit) n)
      (thresholdElGamalSimGame F valid encodeMsg setup params corrupt adversary bit n) ≤
      (((params n).threshold - 1 : ℕ) : ℝ≥0) / 2 ^ n := by
  rw [F.ddhRealGame_eq]
  refine Game.advantage_bind_le_of_support (setup n) _ _ fun d _ =>
    le_of_eq_of_le (congrArg₂ Game.advantage ?_ ?_)
      (F.advantage_bind_iid_sampleExp_le n d ((params n).threshold - 1) fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          thresholdCPACont F valid encodeMsg adversary bit n d α
            (simulateViewFromExps F d (params n) (corrupt n) (α • F.generator d)
              (List.ofFn fun k => (a k).val)))
  · simp only [eval_ddhRealExperiment, thresholdToDDHDistinguisher, thresholdCPACont, rhl_inline]
    rhl_swap left exps to_front
    simp only [ProbComp.eval_replicate_iid, rhl_inline]
    peel_binds e α
    simp only [simulateViewFromExps_congr_mod F d (params n) (corrupt n) (α • F.generator d)
      (List.ofFn e), List.map_ofFn, ← ZMod.val_natCast, apply_ite ProbComp.eval, rhl_inline]
    rhl_swap left choice to_front
    peel_binds choice
    split_ifs <;> simp only [PMF.bind_const]
  · simp only [PMF.iid_uniformOfFintype, rhl_inline]
    rhl_swap left y to_front

private theorem ddhRandomGame_thresholdToDDHDistinguisher_false_eq_true (F : PrimeOrderGroupFamily)
    {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : AdmitsThresholdGroupElementsOn F setup encodeMsg valid) :
    F.ddhRandomGame setup
        (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary false) n =
      F.ddhRandomGame setup
        (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary true) n := by
  simp only [F.ddhRandomGame_eq, Game.withSetup, eval_ddhRandomExperiment,
    thresholdToDDHDistinguisher, Bool.false_eq_true, ↓reduceIte, apply_ite ProbComp.eval,
    rhl_inline]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
  rhl_swap left c after choice
  rhl_swap right c after choice
  peel_binds α β exps choice
  split_ifs with hv
  · obtain ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩ := hsound n d hd _ _ _ _ _ _ hv
    simp only [hx₀, hx₁, F.add_encode]
    let k x := ProbComp.eval (adversary.guess n choice.state
      (encCiphertext ⟨F.encode d (β • F.generator d), F.encode d x⟩))
    exact (F.uniform_smul_generator_add d x₀ k).trans (F.uniform_smul_generator_add d x₁ k).symm
  · rfl

/-- Ideal-sampling step toward `DDH.indcpaOn_thresholdElGamal`, not the cited result: quantitative
DDH bound for the ideal-exponent threshold IND-CPA game `thresholdElGamalCPAGameOn`. -/
theorem advantage_thresholdElGamalCPAGameOn_le_ideal (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, (params n).Valid F d) (hnodup : (corrupt n).Nodup)
    (hbound : ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : (corrupt n).length ≤ (params n).threshold - 1)
    (hsound : AdmitsThresholdGroupElementsOn F setup encodeMsg valid) :
    Game.advantage
        (thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary false n)
        (thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary true n) ≤
      Game.advantage
        (F.ddhRealGame setup
          (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary false) n)
        (F.ddhRandomGame setup
          (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary false) n) +
      Game.advantage
        (F.ddhRealGame setup
          (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary true) n)
        (F.ddhRandomGame setup
          (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary true) n) +
      2 * ((((params n).threshold - 1 : ℕ) : ℝ≥0) / 2 ^ n) := by
  rw [thresholdElGamalSimGame_eq_cpaGameOn F valid encodeMsg setup params corrupt adversary false n
      hvalid hnodup hbound hle,
    thresholdElGamalSimGame_eq_cpaGameOn F valid encodeMsg setup params corrupt adversary true n
      hvalid hnodup hbound hle]
  let D := thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary
  have hsim (b : Bool) := (Game.advantage_comm ..).trans_le
    (advantage_ddhRealGame_thresholdElGamalSimGame_le F valid encodeMsg setup params corrupt
      adversary b n)
  have htri := (Game.advantage_triangle (F.ddhRealGame setup (D false) n)
    (F.ddhRandomGame setup (D false) n) (F.ddhRealGame setup (D true) n)).trans_eq <|
    congrArg (Game.advantage _ _ + ·) <| by
      rw [ddhRandomGame_thresholdToDDHDistinguisher_false_eq_true F valid encodeMsg setup params
        corrupt adversary n hsound, Game.advantage_comm]
  have hring (a b e : ℝ≥0) : e + (a + b) + e = a + b + 2 * e := by ring
  exact (Game.advantage_four_hop_le (hsim false) (hsim true)).trans
    ((add_le_add (add_le_add le_rfl htri) le_rfl).trans_eq (hring _ _ _))

/-- Ideal-sampling step toward `DDH.indcpaOn_thresholdElGamal`, not the cited result: ideal-exponent
threshold ElGamal IND-CPA negligibility under `DDH` over an arbitrary setup law
`setup : ℕ → PMF F.Desc` and polynomial-time `(params, corrupt)` with at most `threshold - 1`
corruptions. -/
theorem negligible_thresholdElGamalCPAGameOn_ideal {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hDDH : F.DDH setup)
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hsound : AdmitsThresholdGroupElementsOn F setup encodeMsg valid)
    (hpValid : ∀ n, ∀ d ∈ (setup n).support, (params n).Valid F d)
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1)
    {adversary : Encryption.AdversaryOf Msg} (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) :
    Negligible fun n =>
      Game.advantage
        (thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary false n)
        (thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary true n) := by
  have h0 := hDDH _ (isPPT_thresholdToDDHDistinguisher hp hc hvalid hencMsg hA false)
  have h1 := hDDH _ (isPPT_thresholdToDDHDistinguisher hp hc hvalid hencMsg hA true)
  have herr := ((ComputableInPolyTime.unary_sub' (encThresholdParams_threshold_polyTime hp)
    (ComputableInPolyTime.const 1)).polynomiallyBounded.negligible_div_two_pow).const_mul 2
  negligible using fun n => advantage_thresholdElGamalCPAGameOn_le_ideal F valid encodeMsg setup
    params corrupt adversary n (hpValid n) (hnodup n) (hbound n) (hle n) hsound

private theorem dealKeySharesWord_cons_ofFn (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) {m : ℕ} (a₀ : ℕ) (cs : Fin m → ℕ) :
    dealKeySharesWord F d params (a₀ :: List.ofFn cs) =
      dealKeySharesWord F d params
        ((a₀ : ZMod (F.order d)).val ::
          (List.ofFn fun j : Fin m => (cs j : ZMod (F.order d))).map ZMod.val) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have heval (x : ℕ) : Polynomial.evalCoeffListMod (F.order d) x (a₀ :: List.ofFn cs) =
      Polynomial.evalCoeffListMod (F.order d) x ((a₀ : ZMod (F.order d)).val ::
        (List.ofFn fun j : Fin m => (cs j : ZMod (F.order d))).map ZMod.val) := by
    rw [← ZMod.val_natCast_of_lt (Polynomial.evalCoeffListMod_lt_modulus (p := F.order d) x _),
      ← ZMod.val_natCast_of_lt (Polynomial.evalCoeffListMod_lt_modulus (p := F.order d) x
        ((a₀ : ZMod (F.order d)).val :: _))]
    exact congrArg ZMod.val (by
      simp [Polynomial.natCast_evalCoeffListMod, List.map_ofFn, Function.comp_def])
  simp only [dealKeySharesWord, heval]
  simp [F.encodeElGamalPublicKey_eq_encode]

/-- The strict-PPT experiment `Encryption.gameOn` for
`(thresholdElGamalKeyGenProb, thresholdElGamalEncryptProb)` is within statistical distance
`((params n).threshold + 1) / 2 ^ n + 2 * (F.order (d n))⁻¹` of the ideal-exponent game
`thresholdElGamalCPAGameOn`. -/
theorem advantage_gameOn_thresholdElGamal_le_ideal (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool) (d : ℕ → F.Desc)
    (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (hsound : AdmitsThresholdGroupElementsOn F (fun m => PMF.pure (d m)) encodeMsg valid)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (ht1 : 1 ≤ (params n).threshold) :
    Game.advantage
      (ProbComp.eval
        (gameOn valid (thresholdElGamalKeyGenProb F d params corrupt)
          (thresholdElGamalEncryptProb F isElem encodeMsg d) adversary bit n))
      (thresholdElGamalCPAGameOn F valid encodeMsg (fun m => PMF.pure (d m)) params corrupt
        adversary bit n) ≤
      (((params n).threshold + 1 : ℕ) : ℝ≥0) / 2 ^ n + 2 * (F.order (d n) : ℝ≥0)⁻¹ := by
  let m := (params n).threshold - 1
  let mkView (α : ZMod (F.order (d n))) (r : Fin m → ZMod (F.order (d n))) : List Bool :=
    let b := dealKeySharesWord F (d n) (params n) (α.val :: (List.ofFn r).map ZMod.val)
    encAdversaryView _ F.encDesc ⟨b.publicKey, corruptPartyShares b.shares (corrupt n)⟩
  let K (α β : ZMod (F.order (d n))) (r : Fin m → ZMod (F.order (d n))) : Game :=
    (ProbComp.eval (adversary.choose n (mkView α r))).bind fun ch =>
      if valid n (mkView α r) ch.msg₀ ch.msg₁ then
        ProbComp.eval (adversary.guess n ch.state (encCiphertext
          ⟨F.encode (d n) (β • F.generator (d n)),
            F.add (d n, F.encode (d n) ((α * β) • F.generator (d n)),
              encodeMsg (d n) (if bit then ch.msg₁ else ch.msg₀))⟩))
      else PMF.pure false
  let Ktail (α β : ZMod (F.order (d n))) : Game :=
    (PMF.iid (ProbComp.eval (F.sampleExp n (d n))) m).bind fun cs => K α β fun j => cs j
  let mid : Game := (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind (Ktail α)
  have h1 : Game.advantage (ProbComp.eval (gameOn valid (thresholdElGamalKeyGenProb F d params
      corrupt) (thresholdElGamalEncryptProb F isElem encodeMsg d) adversary bit n)) mid ≤
      2 * (F.order (d n) : ℝ≥0)⁻¹ + 2 / 2 ^ n := by
    refine le_of_eq_of_le (congrArg (Game.advantage · mid) ?_)
      (F.advantage_bind_sampleNonzeroExp_pair_le n (d n) Ktail)
    simp only [gameOn, thresholdElGamalKeyGenProb, thresholdKeyGenWord, rhl_inline,
      ProbComp.eval_replicate_iid, Ktail, K, mkView, m]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_
    rhl_swap right b after cs
    peel_binds cs
    have hwf := isWellFormedThresholdView_dealKeySharesWord F hmem (d n) (params n) (corrupt n)
      a (List.ofFn cs) (F.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) ha)
    rhl_swap right b after ch
    rw [dealKeySharesWord_cons_ofFn] at hwf ⊢
    peel_binds ch
    by_cases hv : valid n (mkView a fun j => cs j) ch.msg₀ ch.msg₁ = true
    · simp only [mkView, m] at hv
      obtain ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩ := hsound n (d n) (by simp) _ _ _ _ ch.msg₀ ch.msg₁ hv
      have hm : isElem (d n, encodeMsg (d n) (if bit then ch.msg₁ else ch.msg₀)) = true := by
        cases bit <;> exact (hmem (d n) _).mpr ⟨_, by first | exact hx₀.symm | exact hx₁.symm⟩
      simp only [hv, ↓reduceIte, thresholdElGamalEncryptProb, hwf, hm, Bool.and_self,
        extractJointKeyWord_encAdversaryView, rhl_inline]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
      simp [dealKeySharesWord, F.encodeElGamalPublicKey_eq_encode, F.smul_encode, smul_smul,
        PrimeOrderGroupFamily.encodeElGamalEncrypt, PrimeOrderGroupFamily.encRand,
        PrimeOrderGroupFamily.encPk, PrimeOrderGroupFamily.encMsg,
        mul_comm (b : ZMod (F.order (d n)))]
    · simp only [mkView, m, Bool.not_eq_true] at hv
      simpa only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure] using
        (PMF.bind_const _ _).symm
  have h2 : Game.advantage mid (thresholdElGamalCPAGameOn F valid encodeMsg
      (fun m => PMF.pure (d m)) params corrupt adversary bit n) ≤ (m : ℝ≥0) / 2 ^ n := by
    refine le_of_eq_of_le (congrArg (Game.advantage mid) ?_)
      (Game.advantage_bind_le_nnreal _ _ _ fun α => Game.advantage_bind_le_nnreal _ _ _ fun β =>
        F.advantage_bind_iid_sampleExp_le n (d n) m (K α β))
    simp only [thresholdElGamalCPAGameOn, rhl_inline, ← PMF.iid_uniformOfFintype, K, mkView]
    rhl_swap right β after r
    peel_binds α r
    rhl_swap right β after ch
    peel_binds ch
    split_ifs <;> first | rfl | exact (PMF.bind_const _ _).symm
  refine (Game.advantage_triangle _ mid _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [show (params n).threshold + 1 = 2 + m by omega, Nat.cast_add, Nat.cast_ofNat]
  ring

end Cslib.Crypto.ThresholdElGamal

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Probability Turing.MultiTapeTM Cslib.Crypto.Encryption
open Cslib.Crypto.ThresholdElGamal
open scoped NNReal

/-- **Computational static-corruption `(t, n)` threshold ElGamal IND-CPA security under `DDH`**:
for any group description schedule `d : ℕ → F.Desc`, polynomial-time parameters `params`,
polynomial-time corrupt coalition `corrupt` with `(corrupt n).Nodup`, entries `< numParties`, and
`(corrupt n).length ≤ threshold - 1`, polynomial-time `encodeMsg`, and polynomial-time `valid`
admitting only group elements on `d n`, `(thresholdElGamalKeyGenProb, thresholdElGamalEncryptProb)`
satisfies `Encryption.INDCPAOn valid encMsg` whenever `F.DDH (fun n => PMF.pure (d n))` holds. -/
theorem DDH.indcpaOn_thresholdElGamal {F : PrimeOrderGroupFamily}
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : AdmitsThresholdGroupElementsOn F (fun n => PMF.pure (d n)) encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hpValid : ∀ n, (params n).Valid F (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    INDCPAOn valid encMsg
      (thresholdElGamalKeyGenProb F d params corrupt)
      (thresholdElGamalEncryptProb F isElem encodeMsg d) := by
  intro adversary hA
  have hmid := negligible_thresholdElGamalCPAGameOn_ideal hDDH hp hc hvalid hencMsg hsound
    (fun n _ hd => (PMF.mem_support_pure_iff ..).mp hd ▸ hpValid n) hnodup hbound hle hA
  have herr := (ComputableInPolyTime.unary_add' (encThresholdParams_threshold_polyTime hp)
    (ComputableInPolyTime.const 1)).polynomiallyBounded.negligible_div_two_pow
  have hord := hDDH.negligible_inv_order
  negligible using fun n => Game.advantage_four_hop_le
    (advantage_gameOn_thresholdElGamal_le_ideal F hmem valid encodeMsg d params corrupt hsound
      adversary false n (hpValid n).1)
    (advantage_gameOn_thresholdElGamal_le_ideal F hmem valid encodeMsg d params corrupt hsound
      adversary true n (hpValid n).1)

/-- **Bit-message specialization of `DDH.indcpaOn_thresholdElGamal`** (`Encryption.INDCPA` using
`F.encodeBit`). -/
theorem DDH.indcpa_thresholdElGamalBit {F : PrimeOrderGroupFamily}
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    {d : ℕ → F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hpValid : ∀ n, (params n).Valid F (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    INDCPA
      (thresholdElGamalKeyGenProb F d params corrupt)
      (thresholdElGamalEncryptProb F isElem F.encodeBit d) :=
  hDDH.indcpaOn_thresholdElGamal hmem hp hc (ComputableInPolyTime.const true)
    (admitsThresholdGroupElementsOn_encodeBit F _) F.computableInPolyTime_encodeBit
    hpValid hnodup hbound hle

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.ThresholdElGamal

open Cslib.Probability Turing.MultiTapeTM Cslib.Crypto.Encryption
open Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal NNReal

/-- Any `DecodablePrimeOrderGroupFamily` satisfies `Encryption.INDCPAOn` over word-encoded group
elements (filtered by `F.elGamalGroupValid d`) whenever `F.DDH (fun n => PMF.pure (d n))` holds
and each `corrupt n` is an unauthorized `Nodup` subset of `0 .. (params n).numParties - 1`. -/
theorem decodable_groupMsg_indcpaOn (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hpValid : ∀ n, (params n).Valid F.toPrimeOrderGroupFamily (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    INDCPAOn (F.elGamalGroupValid d) encBits
      (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
      (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily F.isElem (fun _ m => m) d) :=
  hDDH.indcpaOn_thresholdElGamal F.isElem_eq_true_iff hp hc
    (F.computableInPolyTime_elGamalGroupValid hd)
    (fun n d' hd' _ _ _ _ m₀ m₁ hv =>
      F.admitsGroupElementsOn_elGamalGroupValid d n d' hd' [] m₀ m₁ hv)
    (by fun_prop) hpValid hnodup hbound hle

/-! ## Support-level decryption correctness, break boundary, and fixed-group non-vacuity -/

private theorem flatMap_toList_of_mapM_eq_some {α β : Type*} {f : α → Option β} {l : List α}
    {r : List β} (h : l.mapM f = some r) :
    l.flatMap (fun x => (f x).toList) = r := by
  have hf := List.mapM_eq_some_iff_forall₂.mp h
  clear h
  induction hf with
  | nil => rfl
  | cons ha _ ih => simp [ha, ih]

private theorem thresholdDecrypt_dealKeySharesWord_eq (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    (coalition : List ℕ) (hnodup : coalition.Nodup)
    (hbound : ∀ i ∈ coalition, i < params.numParties) (hge : params.threshold ≤ coalition.length)
    (coeffs : List ℕ) (hlen : coeffs.length = params.threshold) (m : F.Carrier d) (β : ℕ) :
    let bundle := dealKeySharesWord F.toPrimeOrderGroupFamily d params coeffs
    let ctWord := F.toPrimeOrderGroupFamily.encodeElGamalEncrypt
      (d, bundle.publicKey.jointKey, F.encode d m, β)
    let ct : Ciphertext := ⟨ctWord.1, ctWord.2⟩
    ((corruptPartyShares bundle.shares coalition).mapM fun sh =>
      partialDecryptWord F d sh ct).bind
      (fun dShares => thresholdDecryptWord F d params dShares ct) = some (F.encode d m) := by
  intro bundle ctWord ct
  rcases coeffs with _ | ⟨sk, rList⟩
  · exact absurd (hlen ▸ h.1) (by decide)
  have hrl : rList.length = params.threshold - 1 := by simp only [List.length_cons] at hlen; omega
  let r : Shamir.Randomness (params.shamirParams F.toPrimeOrderGroupFamily d h) := fun j =>
    (rList[j.val]'(lt_of_lt_of_eq j.isLt hrl.symm) : ZMod (F.order d))
  let sList : List (Fin params.numParties) := coalition.attach.map fun ⟨i, hi⟩ => ⟨i, hbound i hi⟩
  have hct_eq : ct = ⟨F.encode d ((β : ZMod (F.order d)) • F.generator d),
      F.encode d ((β : ZMod (F.order d)) • ((sk : ZMod (F.order d)) • F.generator d) + m)⟩ := by
    simp only [ct, ctWord, bundle, dealKeySharesWord, List.headD_cons,
      PrimeOrderGroupFamily.encodeElGamalPublicKey_eq_encode,
      PrimeOrderGroupFamily.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt,
      ElGamal.encrypt, smul_smul, mul_comm (β : ZMod (F.order d)) (sk : ZMod (F.order d))]
  let dMap : Fin params.numParties → F.Carrier d :=
    fun i => Protocols.SecretSharing.ThresholdElGamal.partialDecrypt
      (Shamir.share (params.shamirParams F.toPrimeOrderGroupFamily d h) r sk i)
      ((β : ZMod (F.order d)) • F.generator d,
        (β : ZMod (F.order d)) • ((sk : ZMod (F.order d)) • F.generator d) + m)
  have hmapM :
      ((corruptPartyShares bundle.shares coalition).mapM fun sh =>
        partialDecryptWord F d sh ct) =
        some (sList.map fun i => (⟨i.val + 1, F.encode d (dMap i)⟩ : DecryptionShare)) := by
    simp only [hct_eq, partialDecryptWord_encode]
    refine (List.mapM_pure (m := Option)).trans
      (congrArg some (List.ext_getElem (by simp [corruptPartyShares, sList]) fun k hk _ => ?_))
    have hk' : k < coalition.length := by simpa [corruptPartyShares] using hk
    have hlt := hbound _ (List.getElem_mem hk')
    simp only [corruptPartyShares, sList, List.getElem_map, List.getElem_attach]
    rw [List.getD_eq_getElem _ _ (by simp [bundle, dealKeySharesWord, hlt])]
    simp only [bundle, dealKeySharesWord, List.getElem_map, List.getElem_range, dMap,
      evalCoeffListMod_cast_eq_share F.toPrimeOrderGroupFamily d params h sk rList hrl
        ⟨coalition[k], hlt⟩]
    rfl
  rw [hmapM, Option.bind_some, hct_eq]
  exact thresholdDecryptWord_smul F d params h r sk m β (sList := sList)
    ((List.nodup_attach.mpr hnodup).map_on fun _ _ _ _ hab => Subtype.ext (Fin.mk.inj hab))
    (by simpa [sList] using hge)

/-- **Threshold ElGamal decryption correctness on `ProbComp` outputs**: for any `(viewWord, skWord)`
in the support of `thresholdElGamalKeyGenProb`, any group element `m : F.Carrier (d n)`, any
ciphertext word in the support of `thresholdElGamalEncryptProb (fun _ x => x) d n viewWord
(F.encode (d n) m)`, and any authorized `Nodup` coalition of at least `(params n).threshold`
parties, `skWord` encodes a `KeyBundle` whose partial decryptions via `partialDecryptWord` and
`thresholdDecryptWord` recover `some (F.encode (d n) m)`. -/
theorem thresholdDecryptWord_thresholdElGamalEncryptProb (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ) (n : ℕ)
    (hvalid : (params n).Valid F.toPrimeOrderGroupFamily (d n))
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval
      (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt n)).support)
    {coalition : List ℕ} (hnodup : coalition.Nodup)
    (hbound : ∀ i ∈ coalition, i < (params n).numParties)
    (hge : (params n).threshold ≤ coalition.length)
    (m : F.Carrier (d n)) {ctWord : List Bool}
    (hct : ctWord ∈ (ProbComp.eval (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily F.isElem
      (fun _ x => x) d n keys.1 (F.encode (d n) m))).support) :
    ∃ bundle : KeyBundle F.Desc,
      keys.2 = encKeyBundle F.Desc F.encDesc bundle ∧
      let ct : Ciphertext := ⟨undelimit ctWord, dropDelimited ctWord⟩
      ((corruptPartyShares bundle.shares coalition).mapM fun sh =>
        partialDecryptWord F (d n) sh ct).bind
        (fun dShares => thresholdDecryptWord F (d n) (params n) dShares ct) =
        some (F.encode (d n) m) := by
  supp_cases hkeys [thresholdElGamalKeyGenProb, thresholdKeyGenWord] with
    ⟨_, ⟨sk, hsk, tail, hrep, rfl⟩, rfl⟩
  rw [ProbComp.mem_support_replicate_iff] at hrep
  have hwf := isWellFormedThresholdView_dealKeySharesWord F.toPrimeOrderGroupFamily
    F.isElem_eq_true_iff (d n) (params n) (corrupt n) sk tail
    (F.toPrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) hsk)
  simp only [thresholdElGamalEncryptProb, hwf, F.isElem_encode, Bool.and_self, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hct
  obtain ⟨β, _, rfl⟩ := hct
  refine ⟨dealKeySharesWord F.toPrimeOrderGroupFamily (d n) (params n) (sk :: tail), rfl, ?_⟩
  simp only [extractJointKeyWord_encAdversaryView, encCiphertext_apply, encProd_apply,
    encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append]
  have hlen : (sk :: tail).length = (params n).threshold := by
    simp only [List.length_cons, hrep.1]
    have := hvalid.1
    omega
  exact thresholdDecrypt_dealKeySharesWord_eq F (d n) (params n) hvalid coalition hnodup
    hbound hge (sk :: tail) hlen m β

/-- Uniform strict-PPT adversary that takes `threshold` valid corrupted shares and decrypts the
challenge ciphertext using `partialDecryptWord` and `thresholdDecryptWord`. -/
def corruptCoalitionBitAdversary (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) : Encryption.Adversary where
  choose _ viewWord := pure ⟨⟨false, true⟩, viewWord⟩
  guess n viewWord ctWord :=
    let params := decodeThresholdParams (undelimit (dropDelimited (undelimit viewWord)))
    let corruptShares := decodePartyShares (dropDelimited viewWord)
    let ct : Ciphertext := ⟨undelimit ctWord, dropDelimited ctWord⟩
    let dShares := corruptShares.flatMap fun sh => (partialDecryptWord F (d n) sh ct).toList
    let decWord := thresholdDecryptWord F (d n) params dShares ct
    pure (decWord == some (F.toPrimeOrderGroupFamily.encodeBit (d n) true))

/-- `corruptCoalitionBitAdversary` is uniform strict PPT whenever `d` is computable in polynomial
time. -/
theorem isPPT_corruptCoalitionBitAdversary (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (corruptCoalitionBitAdversary F d).IsPPT where
  choose := by realize_ppt [corruptCoalitionBitAdversary]
  guess := by
    have _ := F.toPrimeOrderGroupFamily.computableInPolyTime_encodeBit
    have htoList : ComputableInPolyTime
        (fun q : (F.Desc × Ciphertext) × PartyShare =>
          (partialDecryptWord F q.1.1 q.2 q.1.2).toList)
        (encProd (encProd F.encDesc encCiphertext) encPartyShare) (encList encDecryptionShare) := by
      have helim : ComputableInPolyTime
          (fun q : (F.Desc × Ciphertext) × PartyShare =>
            (partialDecryptWord F q.1.1 q.2 q.1.2).elim ([] : List DecryptionShare) (fun s => [s]))
          (encProd (encProd F.encDesc encCiphertext) encPartyShare) (encList encDecryptionShare) :=
        ComputableInPolyTime.optionElimWithInput (by realize_ppt) (.const []) (by realize_ppt)
      exact helim.of_enc_eq fun q => by cases partialDecryptWord F q.1.1 q.2 q.1.2 <;> rfl
    have hflat := ComputableInPolyTime.flatMapWith (encIn := encGuessInput) htoList
      (par := fun p : ℕ × List Bool × List Bool => (d p.1, ⟨undelimit p.2.2, dropDelimited p.2.2⟩))
      (by realize_ppt)
      (computableInPolyTime_decodePartyShares (w := fun p => dropDelimited p.2.1) (by realize_ppt))
    have hpar : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          decodeThresholdParams (undelimit (dropDelimited (undelimit p.2.1))))
        encGuessInput encThresholdParams :=
      computableInPolyTime_decodeThresholdParams (by realize_ppt)
    have hdec := computableInPolyTime_thresholdDecryptWord F (enc := encGuessInput)
      (d := fun p : ℕ × List Bool × List Bool => d p.1) (by realize_ppt) hpar hflat
      (ct := fun p : ℕ × List Bool × List Bool => ⟨undelimit p.2.2, dropDelimited p.2.2⟩)
      (by realize_ppt)
    have hsome : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          some (F.toPrimeOrderGroupFamily.encodeBit (d p.1) true))
        encGuessInput (encSilentOption encBits) :=
      (ComputableInPolyTime.optionSome encBits).comp (by realize_ppt)
    have hcmp : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          thresholdDecryptWord F (d p.1)
              (decodeThresholdParams (undelimit (dropDelimited (undelimit p.2.1))))
              ((decodePartyShares (dropDelimited p.2.1)).flatMap fun sh =>
                (partialDecryptWord F (d p.1) sh ⟨undelimit p.2.2, dropDelimited p.2.2⟩).toList)
              ⟨undelimit p.2.2, dropDelimited p.2.2⟩ ==
            some (F.toPrimeOrderGroupFamily.encodeBit (d p.1) true))
        encGuessInput encBool :=
      (hdec.decide_eq' hsome).of_enc_eq fun _ => by simp [Bool.beq_eq_decide_eq]
    simpa only [corruptCoalitionBitAdversary] using hcmp.isPPTOn

/-- Whenever `corrupt n` contains at least `(params n).threshold` distinct valid party indices,
`corruptCoalitionBitAdversary` achieves IND-CPA advantage `1` at security parameter `n`. -/
theorem advantage_corruptCoalitionBitAdversary_eq_one (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ) (n : ℕ)
    (hvalid : (params n).Valid F.toPrimeOrderGroupFamily (d n))
    (hnodup : (corrupt n).Nodup)
    (hbound : ∀ i ∈ corrupt n, i < (params n).numParties)
    (hge : (params n).threshold ≤ (corrupt n).length) :
    Game.advantage
      (ProbComp.eval (gameOn (fun _ _ _ _ => true)
        (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
        (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily F.isElem
          F.toPrimeOrderGroupFamily.encodeBit d)
        (corruptCoalitionBitAdversary F d) false n))
      (ProbComp.eval (gameOn (fun _ _ _ _ => true)
        (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
        (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily F.isElem
          F.toPrimeOrderGroupFamily.encodeBit d)
        (corruptCoalitionBitAdversary F d) true n)) = 1 := by
  have hside (b : Bool) : ∀ out ∈ (ProbComp.eval (gameOn (fun _ _ _ _ => true)
      (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
      (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily F.isElem
        F.toPrimeOrderGroupFamily.encodeBit d)
      (corruptCoalitionBitAdversary F d) b n)).support, out = b := by
    intro out hout
    supp_cases hout [gameOn, corruptCoalitionBitAdversary, thresholdElGamalKeyGenProb,
      thresholdKeyGenWord] with ⟨_, ⟨_, ⟨sk, hsk, tail, hrep, rfl⟩, rfl⟩, ctWord, hct, rfl⟩
    have hwf := isWellFormedThresholdView_dealKeySharesWord F.toPrimeOrderGroupFamily
      F.isElem_eq_true_iff (d n) (params n) (corrupt n) sk tail
      (F.toPrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) hsk)
    have hite : (if b = true then true else false) = b := by cases b <;> rfl
    have hmb : F.isElem (d n, F.toPrimeOrderGroupFamily.encodeBit (d n) b) = true := by
      rw [PrimeOrderGroupFamily.encodeBit_eq_encode_bitElement]
      exact F.isElem_encode _ _
    simp only [thresholdElGamalEncryptProb, hite, hwf, hmb, Bool.and_self, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hct
    obtain ⟨β, _, rfl⟩ := hct
    simp only [extractJointKeyWord_encAdversaryView]
    simp only [encAdversaryView_apply, encPublicKey_apply, encProd_apply,
      dropDelimited_delimit_append, undelimit_delimit_append, decodeThresholdParams_enc,
      decodePartyShares_encList, encCiphertext_apply, encBits_apply]
    have hlen : (sk :: tail).length = (params n).threshold := by
      simp only [List.length_cons, ((ProbComp.mem_support_replicate_iff _ _ _).mp hrep).1]
      have := hvalid.1
      omega
    obtain ⟨dShares, hmapM, hdec⟩ := Option.bind_eq_some_iff.mp
      (thresholdDecrypt_dealKeySharesWord_eq F (d n) (params n) hvalid (corrupt n) hnodup hbound hge
        (sk :: tail) hlen (F.toPrimeOrderGroupFamily.bitElement (d n) b) β)
    have hflat := flatMap_toList_of_mapM_eq_some hmapM
    have hpar : (dealKeySharesWord F.toPrimeOrderGroupFamily (d n) (params n)
        (sk :: tail)).publicKey.params = params n := rfl
    cases b <;> simp [PrimeOrderGroupFamily.encodeBit_eq_encode_bitElement, hpar, hflat, hdec,
      (F.toPrimeOrderGroupFamily.encode_injective (d n)).eq_iff,
      (F.toPrimeOrderGroupFamily.bitElement_injective (d n)).eq_iff]
  exact Game.advantage_eq_one_of_support Bool.false_ne_true (hside false) (hside true)

/-- **Threshold break boundary**: whenever `corrupt n` contains at least `(params n).threshold`
distinct valid party indices, an explicit uniform strict-PPT adversary distinguishes bit `false`
from bit `true` with advantage `1` at every security parameter, refuting `Encryption.INDCPA`. -/
theorem not_thresholdINDCPA_corruptThreshold (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hvalid : ∀ n, (params n).Valid F.toPrimeOrderGroupFamily (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hge : ∀ n, (params n).threshold ≤ (corrupt n).length) :
    ¬ Encryption.INDCPA
      (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
      (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily F.isElem
        F.toPrimeOrderGroupFamily.encodeBit d) :=
  fun hsec => not_negligible_const one_ne_zero <|
    (hsec (corruptCoalitionBitAdversary F d) (isPPT_corruptCoalitionBitAdversary F hd)).congr
      fun n => advantage_corruptCoalitionBitAdversary_eq_one F d params corrupt n
        (hvalid n) (hnodup n) (hbound n) (hge n)

/-- Uniform strict-PPT adversary testing whether the challenge ciphertext on fixed group `d₀` uses
unit ephemeral randomness `β = 1` (i.e., `c₁ = F.encode d₀ (F.generator d₀)` and
`c₂ = F.add (d₀, jointKeyWord, F.encodeBit d₀ true)`). -/
def unitEphemeralBitAdversary (F : PrimeOrderGroupFamily) (d₀ : F.Desc) :
    Encryption.Adversary where
  choose _ viewWord := pure ⟨⟨false, true⟩, extractJointKeyWord viewWord⟩
  guess _ jointKeyWord ctWord :=
    pure ((undelimit ctWord == F.encode d₀ (F.generator d₀)) &&
      (dropDelimited ctWord == F.add (d₀, jointKeyWord, F.encodeBit d₀ true)))

/-- `unitEphemeralBitAdversary` is uniform strict PPT. -/
theorem isPPT_unitEphemeralBitAdversary (F : PrimeOrderGroupFamily) (d₀ : F.Desc) :
    (unitEphemeralBitAdversary F d₀).IsPPT where
  choose := by realize_ppt [unitEphemeralBitAdversary]
  guess := by realize_ppt [unitEphemeralBitAdversary]

private theorem eval_game_unitEphemeral (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d₀ : F.Desc) (params₀ : ThresholdParams) (corrupt₀ : List ℕ) (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn (fun _ _ _ _ => true)
      (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
      (thresholdElGamalEncryptProb F isElem F.encodeBit (fun _ => d₀))
      (unitEphemeralBitAdversary F d₀) bit n) =
      (ProbComp.eval (F.sampleNonzeroExp n d₀)).bind fun b =>
        PMF.pure (bit && decide ((1 : ZMod (F.order d₀)) = (b : ZMod (F.order d₀)))) := by
  simp only [gameOn, thresholdElGamalKeyGenProb, thresholdKeyGenWord,
    unitEphemeralBitAdversary, ite_true, pmf_norm]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_).trans (PMF.bind_const _ _)
  have hsk0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d₀ hsk
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun tail _ => ?_).trans (PMF.bind_const _ _)
  have hite : (if bit = true then true else false) = bit := by cases bit <;> rfl
  have hwf := isWellFormedThresholdView_dealKeySharesWord F hmem d₀ params₀ corrupt₀ sk tail hsk0
  have hmb : isElem (d₀, F.encodeBit d₀ bit) = true :=
    (hmem d₀ _).mpr ⟨F.bitElement d₀ bit, (F.encodeBit_eq_encode_bitElement d₀ bit).symm⟩
  rw [show (if bit = true then true else false) = bit from hite,
    thresholdElGamalEncryptProb, hwf, hmb]
  simp only [Bool.and_self, ↓reduceIte, extractJointKeyWord_encAdversaryView, encCiphertext_apply,
    encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    dealKeySharesWord, F.encodeElGamalPublicKey_eq_encode, F.encodeBit_eq_encode_bitElement,
    F.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt, ElGamal.encrypt,
    F.add_encode, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  congr 1
  by_cases hb1 : (1 : ZMod (F.order d₀)) = (b : ZMod (F.order d₀))
  · have h1g : (b : ZMod (F.order d₀)) • F.generator d₀ = F.generator d₀ := by
      rw [← hb1, one_smul]
    have hc1 : (F.encode d₀ ((b : ZMod (F.order d₀)) • F.generator d₀) ==
        F.encode d₀ (F.generator d₀)) = true := by simp [h1g]
    rw [hc1, Bool.true_and, ← hb1, one_smul, decide_eq_true rfl, Bool.and_true]
    cases bit
    · simp only [PrimeOrderGroupFamily.bitElement, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact beq_false_of_ne ((F.encode_injective d₀).ne fun heq =>
        F.generator_ne_zero d₀ (add_eq_left.mp heq.symm))
    · simp [PrimeOrderGroupFamily.bitElement]
  · have hne : (b : ZMod (F.order d₀)) • F.generator d₀ ≠ F.generator d₀ := fun heq =>
      hb1 ((F.smul_generator_injective d₀ (by simpa [one_smul] using heq)).symm)
    rw [beq_false_of_ne ((F.encode_injective d₀).ne hne), Bool.false_and,
      decide_eq_false hb1, Bool.and_false]

/-- `unitEphemeralBitAdversary` detects unit ephemeral randomness `β = 1` with advantage at least
`(F.order d₀ : ℝ≥0)⁻¹ - 1 / 2 ^ n` for every `(params₀, corrupt₀)`. -/
theorem inv_order_le_advantage_unitEphemeral_add (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d₀ : F.Desc) (params₀ : ThresholdParams) (corrupt₀ : List ℕ) (n : ℕ) :
    (F.order d₀ : ℝ≥0)⁻¹ ≤
      Game.advantage
        (ProbComp.eval (gameOn (fun _ _ _ _ => true)
          (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
          (thresholdElGamalEncryptProb F isElem F.encodeBit (fun _ => d₀))
          (unitEphemeralBitAdversary F d₀) false n))
        (ProbComp.eval (gameOn (fun _ _ _ _ => true)
          (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
          (thresholdElGamalEncryptProb F isElem F.encodeBit (fun _ => d₀))
          (unitEphemeralBitAdversary F d₀) true n)) + (1 : ℝ≥0) / 2 ^ n := by
  have : Fact (F.order d₀).Prime := ⟨F.prime_order d₀⟩
  rw [eval_game_unitEphemeral F hmem d₀ params₀ corrupt₀ false n,
    eval_game_unitEphemeral F hmem d₀ params₀ corrupt₀ true n]
  simp only [Bool.false_and, Bool.true_and, PMF.bind_const]
  let idealU : Game := (PMF.uniformOfFintype (ZMod (F.order d₀))ˣ).bind fun u =>
    PMF.pure (decide ((1 : ZMod (F.order d₀)) = (u : ZMod (F.order d₀))))
  have hcard : Fintype.card (ZMod (F.order d₀))ˣ = F.order d₀ - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (F.prime_order d₀)]
  have hq2 : 2 ≤ F.order d₀ := (F.prime_order d₀).two_le
  have hpos : (0 : ℝ≥0) < (F.order d₀ - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hideal : Game.advantage (PMF.pure false) idealU = ((F.order d₀ - 1 : ℕ) : ℝ≥0)⁻¹ := by
    have hdec : ∀ u : (ZMod (F.order d₀))ˣ,
        decide ((1 : ZMod (F.order d₀)) = (u : ZMod (F.order d₀))) = decide ((1 : _) = u) :=
      fun u => decide_eq_decide.mpr (by rw [← Units.val_one, ← Units.ext_iff])
    rw [Game.advantage_comm, Game.advantage_pure_false, Game.succProbability, ← ENNReal.coe_inj,
      ENNReal.coe_toNNReal (idealU.apply_ne_top _), ENNReal.coe_inv hpos.ne', ENNReal.coe_natCast]
    simp only [idealU, hdec, PMF.uniformOfFintype_bind_decide_eq_apply_true, hcard]
  have hinv_le : (F.order d₀ : ℝ≥0)⁻¹ ≤ ((F.order d₀ - 1 : ℕ) : ℝ≥0)⁻¹ :=
    inv_anti₀ hpos (by exact_mod_cast Nat.sub_le (F.order d₀) 1)
  rw [← hideal] at hinv_le
  refine hinv_le.trans ?_
  game_trans using [le_rfl,
    F.advantage_bind_sampleNonzeroExp_units_le n d₀ fun z => PMF.pure (decide ((1 : _) = z))]

/-- **Unconditional fixed-group non-vacuity**: for every prime-order group family `F`, every fixed
group description `d₀`, and any constant `(params₀, corrupt₀)`, static-corruption threshold ElGamal
fails `Encryption.INDCPA` unconditionally because unit ephemeral randomness `β = 1` occurs with
probability `≈ (F.order d₀ - 1)⁻¹ ≥ (F.order d₀)⁻¹`. -/
theorem not_thresholdINDCPA_const (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d₀ : F.Desc) (params₀ : ThresholdParams) (corrupt₀ : List ℕ) :
    ¬ Encryption.INDCPA
      (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
      (thresholdElGamalEncryptProb F isElem F.encodeBit (fun _ => d₀)) := by
  intro hsec
  have hneg := hsec (unitEphemeralBitAdversary F d₀) (isPPT_unitEphemeralBitAdversary F d₀)
  have hpow : Negligible fun n => (1 : ℝ≥0) / 2 ^ n := by simpa using negligible_inv_two_pow
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (F.prime_order d₀).ne_zero))
    (by negligible using fun n =>
      inv_order_le_advantage_unitEphemeral_add F hmem d₀ params₀ corrupt₀ n)

end Cslib.Crypto.ThresholdElGamal
