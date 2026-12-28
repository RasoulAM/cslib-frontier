/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Primitives.ChameleonHash.ProbComp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Online–Offline and Chameleon Signatures via Hash-then-Sign

Constructs hash-then-sign chameleon / online–offline signatures over `ChameleonHash` (following
Krawczyk and Rabin, NDSS 2000; plain-prose reference, no section or theorem locators claimed),
both generically over any typed `ChameleonHash` and `Signature.Scheme` and computationally over
`PrimeOrderGroupFamily.dlChameleonHash` and any `WordSignatureScheme`.

1. **Generic typed chameleon signature (`ChameleonSignature.scheme`):**
   Pairs any `ch : ChameleonHash CHKey Trapdoor Msg Rand Out` (`[Fintype Rand] [Nonempty Rand]`)
   with a base `Signature.Scheme` signing digests `Out`:
   - `sign (ssk, hk) m` samples uniform `r : Rand`, signs `ch.hash hk m r` under `base`, and returns
     `(r, σ)`.
   - `verify (spk, hk) m (r, σ)` checks `base.verify spk (ch.hash hk m r) σ`.
   - `adaptSig ch td m₀ m (r₀, σ₀) = (ch.forge td m₀ r₀ m, σ₀)` adapts a precomputed signature on a
     dummy message `m₀` to any target message `m` with zero online calls to `base.sign`.
   - **Correctness (`scheme_correct`, `verify_adaptSig`):** both honest signing and trapdoor-adapted
     offline–online signing verify whenever `base.Correct` and `ch.ValidKey hk td`.
   - **Exact distribution equivalence / non-transferability (`eval_onlineOfflineSign_eq_sign`):**
     applying `ChameleonHash.eval_forge_pair_eq` (via `ChameleonHash.forgeEquiv`), offline
     precomputation on `m₀` followed by online `adaptSig` produces the exact same `PMF` as fresh
     signing on `m`.
   - **Trapdoor forgeability (`trapdoorForger`,
     `succProbability_eufCmaExperiment_trapdoorForger_eq_one`):** holding a valid trapdoor `td` for
     `hk` breaks `eufCmaExperiment` with probability `1` in one query (`m₀ ≠ m₁`), confirming both
     recipient forgeability and necessity of withholding `td`.

2. **Fair-coin word-level discrete-log chameleon signatures (`dlChameleonSigSign`,
   `dlChameleonSigVerify`, `dlChameleonSigAdapt`, `dlChameleonSigEufCmaGame`):**
   Instantiates hash-then-sign over `PrimeOrderGroupFamily.dlChameleonHash` for any
   `DecodablePrimeOrderGroupFamily` `F` using fair-coin valid key generation
   (`dlChameleonWordKeyGenProb`), strictly nonzero fair-coin randomness (`sampleNonzeroExp`),
   fail-closed input validation, polynomial-time word forging (`dlChameleonForgeNat`), and an
   arbitrary `WordSignatureScheme` `S`:
   - **Correctness, subgroup/key/framing/nonzero-randomness validation, and statistical
     non-transferability (`dlChameleonSigVerify_eq_false_of_isElem_false`,
     `dlChameleonSigVerify_encode_zero`, `dlChameleonSigVerify_eq_false_of_ne_encProd`,
     `dlChameleonSigVerify_zero_rand`, `encodePedersenCommit_ne_of_dlChameleonSigVerify`,
     `dlChameleonSigSign_eq_pure_none_of_isElem_false`, `dlChameleonSigSign_encode_zero`,
     `dlChameleonSigSign_eq_pure_none_of_invalid_msg`,
     `zero_rand_notMem_support_dlChameleonSigSign`, `none_notMem_support_dlChameleonSigSign`,
     `dlChameleonSigVerify_sign`, `dlChameleonSigVerify_sign_keyGen`,
     `dlChameleonSigVerify_adapt`, `advantage_dlChameleonSigAdapt_sign_le`):** signing,
     verification, and adaptation fail closed on invalid or identity chameleon public keys,
     non-canonical message/trapdoor/randomness words, non-canonical pair framings, and zero
     randomness or zero trapdoors; honest fair-coin key generation always emits a canonical
     non-identity subgroup element; every verifying signature binds its commitment digest uniquely
     to the recipient public key; honest and adapted signatures verify on canonical
     `ZMod (F.order d)` message words (`ValidPedersenMessage`); and online-offline adapted
     signatures lie within `2 * (F.order d)⁻¹ + 2 / 2 ^ n` statistical distance of fresh signatures
     for any valid key-trapdoor pair.
   - **Certified PPT EUF-CMA reduction (`dlChameleonSigToBaseForger`,
     `dlChameleonSigToCollisionFinder`, `succProbability_dlChameleonSigEufCmaGame_le`,
     `succProbability_dlChameleonSigEufCmaGame_le_discreteLog`, `eufCMA_dlChameleonSig`):** any
     adaptive `IsOraclePPT` forger against `dlChameleonSigEufCmaGame` reduces with certified PPT
     witnesses to either forging against `S` or finding a collision in `F.dlChameleonWordHash` (and
     hence, under `F.DiscreteLog`, solving discrete logarithms with bound
     `≤ Base + 2 * DLOG + 1 / 2 ^ n`).

## Main definitions

* `Cslib.Crypto.ChameleonSignature.scheme`: generic hash-then-sign `Signature.Scheme` over a
  `ChameleonHash` and a base `Signature.Scheme`.
* `Cslib.Crypto.ChameleonSignature.adaptSig`,
  `Cslib.Crypto.ChameleonSignature.onlineOfflineSign`,
  `Cslib.Crypto.ChameleonSignature.trapdoorForger`: online–offline / trapdoor adaptation, composed
  online–offline signing, and 1-query trapdoor recipient forger.
* `Cslib.Crypto.ChameleonSignature.dlChameleonSigSign`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigVerify`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigAdapt`: fair-coin word-level DL chameleon signing,
  verification, and polynomial-time online–offline adaptation.
* `Cslib.Crypto.ChameleonSignature.dlChameleonSigEufCmaGame`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigToBaseForger`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigToCollisionFinder`: fair-coin adaptive EUF-CMA
  game and its certified PPT base-signature and chameleon-collision reductions.

## Main results

* `Cslib.Crypto.ChameleonSignature.scheme_correct`,
  `Cslib.Crypto.ChameleonSignature.verify_adaptSig`,
  `Cslib.Crypto.ChameleonSignature.eval_onlineOfflineSign_eq_sign`,
  `Cslib.Crypto.ChameleonSignature.succProbability_eufCmaExperiment_trapdoorForger_eq_one`:
  correctness, adaptation invariance, exact distribution equivalence / non-transferability, and
  probability-`1` trapdoor forgeability for `ChameleonSignature.scheme`.
* `Cslib.Crypto.ChameleonSignature.isPPTOn_dlChameleonSigSign`,
  `Cslib.Crypto.ChameleonSignature.computableInPolyTime_dlChameleonSigVerify`,
  `Cslib.Crypto.ChameleonSignature.computableInPolyTime_dlChameleonSigAdapt`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigVerify_eq_false_of_isElem_false`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigVerify_encode_zero`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigVerify_eq_false_of_ne_encProd`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigVerify_zero_rand`,
  `Cslib.Crypto.ChameleonSignature.encodePedersenCommit_ne_of_dlChameleonSigVerify`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigSign_eq_pure_none_of_isElem_false`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigSign_encode_zero`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigSign_eq_pure_none_of_invalid_msg`,
  `Cslib.Crypto.ChameleonSignature.zero_rand_notMem_support_dlChameleonSigSign`,
  `Cslib.Crypto.ChameleonSignature.none_notMem_support_dlChameleonSigSign`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigAdapt_eq_none_of_ne_encProd`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigAdapt_zero_td`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigAdapt_zero_rand`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigVerify_sign`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigVerify_sign_keyGen`,
  `Cslib.Crypto.ChameleonSignature.dlChameleonSigVerify_adapt`,
  `Cslib.Crypto.ChameleonSignature.advantage_dlChameleonSigAdapt_sign_le`: efficiency, canonical
  subgroup/non-identity key, signature-framing, and nonzero-randomness/trapdoor validation,
  recipient-binding, correctness (including honest keygen), and
  `2 * (F.order d)⁻¹ + 2 / 2 ^ n` fair-coin non-transferability for DL chameleon signatures.
* `Cslib.Crypto.ChameleonSignature.isOraclePPT_dlChameleonSigToBaseForger`,
  `Cslib.Crypto.ChameleonSignature.isPPTOn_dlChameleonSigToCollisionFinder`,
  `Cslib.Crypto.ChameleonSignature.succProbability_dlChameleonSigEufCmaGame_le`,
  `Cslib.Crypto.ChameleonSignature.succProbability_dlChameleonSigEufCmaGame_le_discreteLog`,
  `Cslib.Crypto.ChameleonSignature.eufCMA_dlChameleonSig`: concrete and asymptotic adaptive EUF-CMA
  security from `S.EUFCMA` and `F.DiscreteLog`.

## References

* H. Krawczyk, T. Rabin, *Chameleon Hashing and Signatures*, NDSS 2000.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Attack Game 13.1 and Definition 13.2 (pp. 529–530).
-/

public section

namespace Cslib.Crypto.ChameleonSignature

open Probability Turing.MultiTapeTM PrimeOrderGroupFamily
open scoped NNReal

/-! ### 1. Generic typed hash-then-sign / online–offline chameleon signatures -/

section Generic

variable {CHKey Trapdoor Msg Rand Out SigPK SigSK BaseSig : Type}

/-- Hash-then-sign chameleon signature scheme over `ch : ChameleonHash CHKey Trapdoor Msg Rand Out`
and a base `Signature.Scheme` signing digests in `Out`. The signing key `(ssk, hk)` holds only the
public chameleon key `hk` (not the trapdoor); signatures are pairs `(r, σ) : Rand × BaseSig`. -/
@[expose] noncomputable def scheme [Fintype Rand] [Nonempty Rand]
    (ch : ChameleonHash CHKey Trapdoor Msg Rand Out)
    (chKeyGen : ProbComp (CHKey × Trapdoor))
    (base : Signature.Scheme SigPK SigSK Out BaseSig) :
    Signature.Scheme (SigPK × CHKey) (SigSK × CHKey) Msg (Rand × BaseSig) where
  keyGen := do
    let (spk, ssk) ← base.keyGen
    let (hk, _) ← chKeyGen
    return ((spk, hk), (ssk, hk))
  sign sk m := do
    let r ← ProbComp.uniform Rand
    let σ ← base.sign sk.1 (ch.hash sk.2 m r)
    return (r, σ)
  verify pk m sig := base.verify pk.1 (ch.hash pk.2 m sig.1) sig.2

/-- Deterministic online / trapdoor signature adaptation: using trapdoor `td`, adapt a signature
`(r₀, σ₀)` on dummy message `m₀` into `(ch.forge td m₀ r₀ m, σ₀)` on target message `m` with zero
calls to the underlying signature scheme. -/
@[expose] def adaptSig (ch : ChameleonHash CHKey Trapdoor Msg Rand Out)
    (td : Trapdoor) (m₀ m : Msg) (sig : Rand × BaseSig) : Rand × BaseSig :=
  (ch.forge td m₀ sig.1 m, sig.2)

/-- Online–offline signing: precompute a fresh signature on dummy message `m₀` offline, then adapt
it online to `m` via `adaptSig ch td m₀ m`. -/
@[expose] noncomputable def onlineOfflineSign [Fintype Rand] [Nonempty Rand]
    (ch : ChameleonHash CHKey Trapdoor Msg Rand Out)
    (base : Signature.Scheme SigPK SigSK Out BaseSig)
    (ssk : SigSK) (hk : CHKey) (td : Trapdoor) (m₀ m : Msg) : ProbComp (Rand × BaseSig) := do
  let r₀ ← ProbComp.uniform Rand
  let σ₀ ← base.sign ssk (ch.hash hk m₀ r₀)
  return adaptSig ch td m₀ m (r₀, σ₀)

/-- Standard correctness: if `base` is correct, then `ChameleonSignature.scheme ch chKeyGen base`
is correct. -/
theorem scheme_correct [Fintype Rand] [Nonempty Rand]
    (ch : ChameleonHash CHKey Trapdoor Msg Rand Out)
    (chKeyGen : ProbComp (CHKey × Trapdoor))
    {base : Signature.Scheme SigPK SigSK Out BaseSig} (hbase : base.Correct) :
    (scheme ch chKeyGen base).Correct := by
  intro keys hkeys m sig hsig
  supp_cases hkeys [scheme] with ⟨bkeys, hbkeys, ckeys, _, rfl⟩
  supp_cases hsig [scheme] with ⟨r, σ, hσ, rfl⟩
  exact hbase bkeys hbkeys (ch.hash ckeys.1 m r) σ hσ

/-- Trapdoor / online–offline adaptation preserves verification exactly under any valid key pair
`ch.ValidKey hk td`. -/
theorem verify_adaptSig [Fintype Rand] [Nonempty Rand]
    (ch : ChameleonHash CHKey Trapdoor Msg Rand Out)
    (chKeyGen : ProbComp (CHKey × Trapdoor))
    (base : Signature.Scheme SigPK SigSK Out BaseSig)
    {hk : CHKey} {td : Trapdoor} (hvalid : ch.ValidKey hk td)
    (spk : SigPK) (m₀ m : Msg) (sig : Rand × BaseSig) :
    (scheme ch chKeyGen base).verify (spk, hk) m (adaptSig ch td m₀ m sig) =
      (scheme ch chKeyGen base).verify (spk, hk) m₀ sig := by
  simp only [scheme, adaptSig, ch.hash_forge hvalid m₀ sig.1 m]

/-- **Exact online–offline distribution equivalence / non-transferability**: under any valid
key-trapdoor pair `ch.ValidKey hk td`, precomputing a signature on any dummy message `m₀` and
adapting it via `ch.forge` induces the exact same `PMF` as fresh signing on `m`. -/
theorem eval_onlineOfflineSign_eq_sign [Fintype Rand] [Nonempty Rand]
    (ch : ChameleonHash CHKey Trapdoor Msg Rand Out)
    (chKeyGen : ProbComp (CHKey × Trapdoor))
    (base : Signature.Scheme SigPK SigSK Out BaseSig)
    (ssk : SigSK) {hk : CHKey} {td : Trapdoor} (hvalid : ch.ValidKey hk td) (m₀ m : Msg) :
    ProbComp.eval (onlineOfflineSign ch base ssk hk td m₀ m) =
      ProbComp.eval ((scheme ch chKeyGen base).sign (ssk, hk) m) := by
  have hpair := ch.eval_forge_pair_eq hvalid m₀ m
  have hbind := congrArg
    (fun μ => μ.bind fun p => (ProbComp.eval (base.sign ssk p.1)).map fun σ => (p.2, σ)) hpair
  simpa only [rhl_inline, onlineOfflineSign, scheme, adaptSig, ProbComp.eval_uniform, PMF.map]
    using hbind

/-- One-query trapdoor recipient forger: queries `m₀` once and adapts the returned signature to `m₁`
using the chameleon trapdoor `td`. -/
@[expose] def trapdoorForger (ch : ChameleonHash CHKey Trapdoor Msg Rand Out)
    (td : Trapdoor) (m₀ m₁ : Msg) :
    Signature.Forger (SigPK × CHKey) Msg (Rand × BaseSig) :=
  fun _ => do
    let sig₀ ← ProbOracleComp.query m₀
    return (m₁, adaptSig ch td m₀ m₁ sig₀)

/-- **Recipient forgeability / necessity of withholding the trapdoor**: when the chameleon key pair
is `(hk, td)` with `ch.ValidKey hk td` and `m₁ ≠ m₀`, `trapdoorForger ch td m₀ m₁` wins
`eufCmaExperiment` with probability `1` against any correct base signature scheme. -/
theorem succProbability_eufCmaExperiment_trapdoorForger_eq_one
    [Fintype Rand] [Nonempty Rand] [Inhabited Rand] [Inhabited BaseSig] [DecidableEq Msg]
    (ch : ChameleonHash CHKey Trapdoor Msg Rand Out)
    {base : Signature.Scheme SigPK SigSK Out BaseSig} (hbase : base.Correct)
    {hk : CHKey} {td : Trapdoor} (hvalid : ch.ValidKey hk td)
    {m₀ m₁ : Msg} (hne : m₁ ≠ m₀) :
    ((scheme ch (pure (hk, td)) base).eufCmaExperiment
      (trapdoorForger ch td m₀ m₁)).succProbability = 1 := by
  have heval :
      ProbComp.eval ((scheme ch (pure (hk, td)) base).eufCmaExperiment
        (trapdoorForger ch td m₀ m₁)) = PMF.pure true := by
    simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, trapdoorForger, scheme,
      ProbOracleComp.runLogWith, ProbOracleComp.logOracle_run, Signer.ofSign_apply,
      ProbComp.eval_uniform, rhl_inline]
    refine (PMF.bind_congr_on_support _ _ _ fun bkeys hbkeys => ?_).trans (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ _ fun r₀ _ => ?_).trans (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ _ fun σ₀ hσ₀ => ?_).trans (PMF.bind_const _ _)
    have hv := hbase bkeys hbkeys (ch.hash hk m₀ r₀) σ₀ hσ₀
    simp [adaptSig, ch.hash_forge hvalid m₀ r₀ m₁, hv, freshMessage, hne]
  simp [Experiment.succProbability, Game.succProbability, heval]

end Generic

/-! ### 2. Fair-coin word-level discrete-log chameleon signatures -/

section DiscreteLogWord

variable (F : DecodablePrimeOrderGroupFamily) (S : WordSignatureScheme)

/-- Fair-coin word-level signing for the DL chameleon signature scheme: validates canonical
prime-order subgroup membership `F.isElem (d, encPk)`, non-identity `encPk != F.encode d 0`, and
canonical message `F.validPedersenMessageBool d m` (failing closed with `none` otherwise), draws
strictly nonzero randomness `r ← F.sampleNonzeroExp n d`, hashes `(ofBits m, r)` via
`F.encodePedersenCommit`, signs the digest under `S.sign ssk`, and returns
`some (encProd encBits encBits (r.bits, σ))`. -/
@[expose] noncomputable def dlChameleonSigSign (n : ℕ) (d : F.Desc)
    (encPk ssk m : List Bool) : ProbComp (Option (List Bool)) :=
  if F.isElem (d, encPk) && (encPk != F.encode d 0) && F.validPedersenMessageBool d m then do
    let r ← F.sampleNonzeroExp n d
    let digest := F.encodePedersenCommit (d, encPk, ofBits m, r)
    let σ ← S.sign ssk digest
    return some (encProd encBits encBits (r.bits, σ))
  else
    return none

/-- Deterministic word-level verification for the DL chameleon signature scheme: checks canonical
prime-order subgroup membership `F.isElem (d, encPk)`, rejects the identity chameleon public key
`F.encode d 0`, decodes `(rWord, σ)` from `sig` checking canonical `encProd encBits encBits` pair
framing, checks that `m` is canonical and `rWord` is canonical and nonzero (`pair.1 != []`) modulo
`F.order d`, and verifies `σ` on `F.encodePedersenCommit (d, encPk, ofBits m, ofBits rWord)` under
`S.verify spk`. -/
@[expose] def dlChameleonSigVerify (d : F.Desc) (encPk spk m sig : List Bool) : Bool :=
  let pair := (Decoder.bits.pair Decoder.bits).decode sig
  F.isElem (d, encPk) && (encPk != F.encode d 0) &&
    (encProd encBits encBits pair == sig) &&
    F.validPedersenMessageBool d m && F.validPedersenMessageBool d pair.1 &&
    (pair.1 != []) &&
    S.verify spk (F.encodePedersenCommit (d, encPk, ofBits m, ofBits pair.1)) pair.2

/-- Polynomial-time online/trapdoor adaptation on words: validates canonical nonzero trapdoor `td`,
canonical messages `m₀` and `m`, canonical `encProd encBits encBits` signature framing, and
canonical nonzero randomness `r₀Word`, then computes
`r' = dlChameleonForgeNat (F.order d) (ofBits td) (ofBits m₀) (ofBits r₀Word) (ofBits m)` and
returns `some (encProd encBits encBits (r'.bits, σ₀))` when `r' ≠ 0`, failing closed with `none` on
invalid inputs or zero forged randomness. -/
@[expose] def dlChameleonSigAdapt (d : F.Desc) (td m₀ m sig : List Bool) : Option (List Bool) :=
  let pair := (Decoder.bits.pair Decoder.bits).decode sig
  if F.validPedersenMessageBool d td && (td != []) &&
      F.validPedersenMessageBool d m₀ && F.validPedersenMessageBool d m &&
      (encProd encBits encBits pair == sig) &&
      F.validPedersenMessageBool d pair.1 && (pair.1 != []) then
    let r' := dlChameleonForgeNat (F.order d) (ofBits td) (ofBits m₀) (ofBits pair.1) (ofBits m)
    if r' == 0 then none
    else some (encProd encBits encBits (r'.bits, pair.2))
  else
    none

private theorem encode_ne_zero_of_validKey (d : F.Desc) {pk : F.Carrier d}
    {sk : ZMod (F.order d)} (hvalid : (F.dlChameleonHash d).ValidKey pk sk) :
    F.encode d pk ≠ F.encode d 0 := by
  intro heq
  have hpk0 : pk = 0 := F.encode_injective d heq
  have hsmul : sk • F.generator d = (0 : ZMod (F.order d)) • F.generator d := by
    rw [hvalid.2, hpk0, zero_smul]
  exact hvalid.1 (F.smul_generator_injective d hsmul)

private theorem bits_ne_nil_of_ne_zero {r : ℕ} (hr : r ≠ 0) : r.bits ≠ [] := by
  intro h
  have h0 := congrArg ofBits h
  rw [ofBits_bits] at h0
  exact hr h0

private theorem validNonzero_bits (d : F.Desc) {r : ℕ} (hr0 : r ≠ 0) (hrlt : r < F.order d) :
    F.validPedersenMessageBool d r.bits = true ∧ r.bits ≠ [] :=
  ⟨(F.validPedersenMessageBool_eq_true_iff _ _).mpr
    ⟨by simpa only [ofBits_bits] using hrlt, by simp only [ofBits_bits]⟩,
  bits_ne_nil_of_ne_zero hr0⟩

/-- Verification on an `encProd encBits encBits`-encoded `(rWord, σ)` signature enforces canonical
subgroup membership `F.isElem (d, encPk)`, rejects the identity chameleon public key
`F.encode d 0`, checks canonicality of `m` and canonical nonzeroness of `rWord`, and verifies `σ`
on `F.encodePedersenCommit (d, encPk, ofBits m, ofBits rWord)`. -/
theorem dlChameleonSigVerify_encProd (d : F.Desc) (encPk spk m rWord σ : List Bool) :
    dlChameleonSigVerify F S d encPk spk m (encProd encBits encBits (rWord, σ)) =
      (F.isElem (d, encPk) && (encPk != F.encode d 0) && F.validPedersenMessageBool d m &&
        F.validPedersenMessageBool d rWord && (rWord != []) &&
        S.verify spk (F.encodePedersenCommit (d, encPk, ofBits m, ofBits rWord)) σ) := by
  unfold dlChameleonSigVerify
  rw [(Decoder.bits.pair Decoder.bits).decode_enc]
  simp only [beq_self_eq_true, Bool.and_true]

/-- `dlChameleonSigVerify` rejects any chameleon public key word `encPk` that fails canonical
subgroup membership `F.isElem (d, encPk)`. -/
theorem dlChameleonSigVerify_eq_false_of_isElem_false (d : F.Desc) (encPk spk m sig : List Bool)
    (hnot : F.isElem (d, encPk) = false) :
    dlChameleonSigVerify F S d encPk spk m sig = false := by
  simp only [dlChameleonSigVerify, hnot, Bool.false_and]

/-- `dlChameleonSigVerify` always rejects the identity chameleon public key `F.encode d 0`. -/
theorem dlChameleonSigVerify_encode_zero (d : F.Desc) (spk m sig : List Bool) :
    dlChameleonSigVerify F S d (F.encode d 0) spk m sig = false := by
  simp only [dlChameleonSigVerify, bne_self_eq_false, Bool.and_false, Bool.false_and]

/-- `dlChameleonSigVerify` rejects any signature word `sig` that is not canonically framed by
`encProd encBits encBits`. -/
theorem dlChameleonSigVerify_eq_false_of_ne_encProd (d : F.Desc) (encPk spk m sig : List Bool)
    (hne : encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode sig) ≠ sig) :
    dlChameleonSigVerify F S d encPk spk m sig = false := by
  simp only [dlChameleonSigVerify, beq_eq_false_iff_ne.mpr hne, Bool.and_false, Bool.false_and]

/-- `dlChameleonSigVerify` always rejects zero randomness (`rWord = []`), preventing
key-independent digests. -/
theorem dlChameleonSigVerify_zero_rand (d : F.Desc) (encPk spk m σ : List Bool) :
    dlChameleonSigVerify F S d encPk spk m (encProd encBits encBits ([], σ)) = false := by
  rw [dlChameleonSigVerify_encProd]
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_and]

/-- **Recipient-binding of verifying signatures**: because `dlChameleonSigVerify` enforces
canonical nonzero randomness modulo prime `F.order d`, no verifying signature under `pk₁` shares
its commitment digest with any distinct recipient key `pk₂ ≠ pk₁`. -/
theorem encodePedersenCommit_ne_of_dlChameleonSigVerify
    {d : F.Desc} {pk₁ pk₂ : F.Carrier d} {spk m sig : List Bool}
    (hne : pk₁ ≠ pk₂)
    (hver : dlChameleonSigVerify F S d (F.encode d pk₁) spk m sig = true) :
    let rWord := ((Decoder.bits.pair Decoder.bits).decode sig).1
    F.encodePedersenCommit (d, F.encode d pk₁, ofBits m, ofBits rWord) ≠
      F.encodePedersenCommit (d, F.encode d pk₂, ofBits m, ofBits rWord) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  unfold dlChameleonSigVerify at hver
  simp only [Bool.and_eq_true, bne_iff_ne, validPedersenMessageBool_eq_true_iff] at hver
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨hrlt, hrbits⟩⟩, hrnil⟩, _⟩ := hver
  set rWord := ((Decoder.bits.pair Decoder.bits).decode sig).1
  have hrpos : ofBits rWord ≠ 0 := fun h0 => hrnil (by rw [← hrbits, h0]; rfl)
  have hrz : (ofBits rWord : ZMod (F.order d)) ≠ 0 := by
    intro h0
    have hdvd : F.order d ∣ ofBits rWord := (ZMod.natCast_eq_zero_iff _ _).mp h0
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hrpos) hdvd) (by omega)
  dsimp only
  intro hcom
  rw [encodePedersenCommit_encode, encodePedersenCommit_encode] at hcom
  have hped := F.encode_injective d hcom
  simp only [pedersenCommit] at hped
  have hsmul : (ofBits rWord : ZMod (F.order d)) • pk₁ =
      (ofBits rWord : ZMod (F.order d)) • pk₂ := add_left_cancel hped
  have hpk : pk₁ = pk₂ := by
    calc pk₁ = ((ofBits rWord : ZMod (F.order d))⁻¹ * (ofBits rWord : ZMod (F.order d))) • pk₁ := by
          rw [inv_mul_cancel₀ hrz, one_smul]
      _ = (ofBits rWord : ZMod (F.order d))⁻¹ • ((ofBits rWord : ZMod (F.order d)) • pk₁) :=
          mul_smul _ _ _
      _ = (ofBits rWord : ZMod (F.order d))⁻¹ • ((ofBits rWord : ZMod (F.order d)) • pk₂) := by
          rw [hsmul]
      _ = ((ofBits rWord : ZMod (F.order d))⁻¹ * (ofBits rWord : ZMod (F.order d))) • pk₂ :=
          (mul_smul _ _ _).symm
      _ = pk₂ := by rw [inv_mul_cancel₀ hrz, one_smul]
  exact hne hpk

/-- `dlChameleonSigSign` fails closed with `pure none` on any chameleon public key failing
`F.isElem (d, encPk)`. -/
theorem dlChameleonSigSign_eq_pure_none_of_isElem_false (n : ℕ) (d : F.Desc)
    (encPk ssk m : List Bool) (hnot : F.isElem (d, encPk) = false) :
    dlChameleonSigSign F S n d encPk ssk m = pure none := by
  simp only [dlChameleonSigSign, hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `dlChameleonSigSign` fails closed with `pure none` on the identity chameleon public key
`F.encode d 0`. -/
theorem dlChameleonSigSign_encode_zero (n : ℕ) (d : F.Desc) (ssk m : List Bool) :
    dlChameleonSigSign F S n d (F.encode d 0) ssk m = pure none := by
  simp only [dlChameleonSigSign, bne_self_eq_false, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

/-- `dlChameleonSigSign` fails closed with `pure none` on any non-canonical message word `m`. -/
theorem dlChameleonSigSign_eq_pure_none_of_invalid_msg (n : ℕ) (d : F.Desc)
    (encPk ssk m : List Bool) (hnot : F.validPedersenMessageBool d m = false) :
    dlChameleonSigSign F S n d encPk ssk m = pure none := by
  simp only [dlChameleonSigSign, hnot, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- Honest signing `dlChameleonSigSign` never emits zero randomness (`rWord = []`) in its
support. -/
theorem zero_rand_notMem_support_dlChameleonSigSign (n : ℕ) (d : F.Desc)
    (encPk ssk m σ : List Bool) :
    some (encProd encBits encBits ([], σ)) ∉
      (ProbComp.eval (dlChameleonSigSign F S n d encPk ssk m)).support := by
  intro hmem
  unfold dlChameleonSigSign at hmem
  split_ifs at hmem
  · supp_cases hmem with ⟨r, hr, σ', _, heq⟩
    have hr1 := (F.mem_support_sampleNonzeroExp n d hr).1
    have hpair := Prod.mk.inj ((encProd encBits encBits).injective (Option.some.inj heq))
    exact bits_ne_nil_of_ne_zero (by omega) hpair.1.symm
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff, reduceCtorEq] at hmem

/-- On valid canonical non-identity public keys and canonical messages, `dlChameleonSigSign` never
fails (`none` lies outside its support). -/
theorem none_notMem_support_dlChameleonSigSign {n : ℕ} {d : F.Desc}
    {encPk ssk m : List Bool}
    (hisElem : F.isElem (d, encPk) = true)
    (hpk : encPk ≠ F.encode d 0)
    (hm : F.ValidPedersenMessage d m) :
    none ∉ (ProbComp.eval (dlChameleonSigSign F S n d encPk ssk m)).support := by
  intro hmem
  have hcond : (F.isElem (d, encPk) && (encPk != F.encode d 0) &&
      F.validPedersenMessageBool d m) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, validPedersenMessageBool_eq_true_iff]
    exact ⟨⟨hisElem, hpk⟩, hm⟩
  unfold dlChameleonSigSign at hmem
  simp only [hcond, ↓reduceIte] at hmem
  supp_cases hmem with ⟨r, _, σ, _, heq⟩
  cases heq

/-- Adaptation on an `encProd encBits encBits`-encoded `(r₀Word, σ₀)` signature checks canonical
nonzero trapdoor `td`, canonical messages `m₀` and `m`, canonical nonzero `r₀Word`, and nonzero
forged randomness `r'`, replacing `r₀Word` by `r'.bits` while keeping `σ₀` unchanged. -/
theorem dlChameleonSigAdapt_encProd (d : F.Desc) (td m₀ m r₀Word σ₀ : List Bool) :
    dlChameleonSigAdapt F d td m₀ m (encProd encBits encBits (r₀Word, σ₀)) =
      if F.validPedersenMessageBool d td && (td != []) &&
          F.validPedersenMessageBool d m₀ && F.validPedersenMessageBool d m &&
          F.validPedersenMessageBool d r₀Word && (r₀Word != []) then
        let r' := dlChameleonForgeNat (F.order d) (ofBits td) (ofBits m₀) (ofBits r₀Word)
          (ofBits m)
        if r' == 0 then none
        else some (encProd encBits encBits (r'.bits, σ₀))
      else
        none := by
  unfold dlChameleonSigAdapt
  rw [(Decoder.bits.pair Decoder.bits).decode_enc]
  simp only [beq_self_eq_true, Bool.and_true]

/-- `dlChameleonSigAdapt` fails closed with `none` on any signature word not canonically framed by
`encProd encBits encBits`. -/
theorem dlChameleonSigAdapt_eq_none_of_ne_encProd (d : F.Desc) (td m₀ m sig : List Bool)
    (hne : encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode sig) ≠ sig) :
    dlChameleonSigAdapt F d td m₀ m sig = none := by
  simp only [dlChameleonSigAdapt, beq_eq_false_iff_ne.mpr hne, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

/-- `dlChameleonSigAdapt` fails closed with `none` on the zero trapdoor word `[]`. -/
theorem dlChameleonSigAdapt_zero_td (d : F.Desc) (m₀ m sig : List Bool) :
    dlChameleonSigAdapt F d [] m₀ m sig = none := by
  simp only [dlChameleonSigAdapt, bne_self_eq_false, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

/-- `dlChameleonSigAdapt` fails closed with `none` on any zero-randomness signature
`encProd encBits encBits ([], σ₀)`. -/
theorem dlChameleonSigAdapt_zero_rand (d : F.Desc) (td m₀ m σ₀ : List Bool) :
    dlChameleonSigAdapt F d td m₀ m (encProd encBits encBits ([], σ₀)) = none := by
  rw [dlChameleonSigAdapt_encProd]
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- `dlChameleonSigSign` is uniformly strict PPT on computed inputs. -/
@[program_certificate, fun_prop]
theorem isPPTOn_dlChameleonSigSign {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} {encPk ssk m : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpk : ComputableInPolyTime encPk enc encBits)
    (hssk : ComputableInPolyTime ssk enc encBits)
    (hm : ComputableInPolyTime m enc encBits) :
    IsPPTOn enc (encOption encBits)
      (fun a => dlChameleonSigSign F S (n a) (d a) (encPk a) (ssk a) (m a)) := by
  have _ := F.computableInPolyTime_encodePedersenCommit
  have _ := F.computableInPolyTime_validPedersenMessageBool
  have _ := F.computableInPolyTime_encode_zero hd
  have _ := F.isPPTOn_sampleNonzeroExp hn hd
  unfold dlChameleonSigSign
  realize_ppt

/-- `dlChameleonSigVerify` is computable in polynomial time on computed inputs. -/
@[fun_prop]
theorem computableInPolyTime_dlChameleonSigVerify {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {encPk spk m sig : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpk : ComputableInPolyTime encPk enc encBits)
    (hspk : ComputableInPolyTime spk enc encBits)
    (hm : ComputableInPolyTime m enc encBits)
    (hsig : ComputableInPolyTime sig enc encBits) :
    ComputableInPolyTime
      (fun a => dlChameleonSigVerify F S (d a) (encPk a) (spk a) (m a) (sig a)) enc encBool := by
  have _ := F.computableInPolyTime_encodePedersenCommit
  have _ := F.computableInPolyTime_validPedersenMessageBool
  have _ := F.computableInPolyTime_encode_zero hd
  have _ : ComputableInPolyTime
      (fun a => encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode (sig a)))
      enc encBits :=
    ((Decoder.bits.pair Decoder.bits).computableInPolyTime.comp hsig).encoding_comp
  unfold dlChameleonSigVerify
  realize_ppt

/-- `dlChameleonSigAdapt` is computable in polynomial time on computed inputs. -/
@[fun_prop]
theorem computableInPolyTime_dlChameleonSigAdapt {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {td m₀ m sig : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (htd : ComputableInPolyTime td enc encBits)
    (hm₀ : ComputableInPolyTime m₀ enc encBits)
    (hm : ComputableInPolyTime m enc encBits)
    (hsig : ComputableInPolyTime sig enc encBits) :
    ComputableInPolyTime
      (fun a => dlChameleonSigAdapt F (d a) (td a) (m₀ a) (m a) (sig a))
      enc (encOption encBits) := by
  have _ := F.computableInPolyTime_validPedersenMessageBool
  have _ : ComputableInPolyTime
      (fun a => encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode (sig a)))
      enc encBits :=
    ((Decoder.bits.pair Decoder.bits).computableInPolyTime.comp hsig).encoding_comp
  unfold dlChameleonSigAdapt
  realize_ppt

/-- Every signature emitted by `dlChameleonSigSign` verifies under `dlChameleonSigVerify` for any
supported `S`-key pair. -/
theorem dlChameleonSigVerify_sign {n : ℕ} {d : F.Desc} {encPk spk ssk m sig : List Bool}
    (hkeys : (spk, ssk) ∈ (ProbComp.eval (S.keyGen n)).support)
    (hsig : some sig ∈ (ProbComp.eval (dlChameleonSigSign F S n d encPk ssk m)).support) :
    dlChameleonSigVerify F S d encPk spk m sig = true := by
  unfold dlChameleonSigSign at hsig
  split_ifs at hsig with hcond
  · supp_cases hsig with ⟨r, hr, σ, hσ, heq⟩
    cases heq
    obtain ⟨hr1, hrlt⟩ := F.mem_support_sampleNonzeroExp n d hr
    obtain ⟨hrm, hrne⟩ := validNonzero_bits F d (by omega) hrlt
    have hv := S.verify_sign n spk ssk hkeys _ σ hσ
    simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    rw [dlChameleonSigVerify_encProd]
    simp only [Bool.and_eq_true, bne_iff_ne, ofBits_bits]
    exact ⟨⟨⟨⟨⟨hcond.1.1, hcond.1.2⟩, hcond.2⟩, hrm⟩, hrne⟩, hv⟩
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff, reduceCtorEq] at hsig

/-- Honest fair-coin key generation `F.dlChameleonWordKeyGenProb` always emits a canonical
non-identity subgroup public key (`F.isElem` and `≠ F.encode d 0`), so every supported output of
`dlChameleonSigSign` on a canonical message `F.ValidPedersenMessage d m` succeeds (`some sig`) and
verifies under `dlChameleonSigVerify`. -/
theorem dlChameleonSigVerify_sign_keyGen {n : ℕ} {d : F.Desc}
    {chPk td spk ssk m : List Bool} {out : Option (List Bool)}
    (hch : (chPk, td) ∈ (ProbComp.eval (F.dlChameleonWordKeyGenProb n d)).support)
    (hkeys : (spk, ssk) ∈ (ProbComp.eval (S.keyGen n)).support)
    (hm : F.ValidPedersenMessage d m)
    (hout : out ∈ (ProbComp.eval
      (dlChameleonSigSign F S n d (dropDelimited chPk) ssk m)).support) :
    ∃ sig, out = some sig ∧
      dlChameleonSigVerify F S d (dropDelimited chPk) spk m sig = true := by
  rw [F.eval_dlChameleonWordKeyGenProb n d, PMF.mem_support_map_iff] at hch
  obtain ⟨⟨pk, sk⟩, hkv, hpair⟩ := hch
  obtain ⟨rfl, _⟩ := Prod.mk.inj hpair
  have hvalid := F.validKey_of_mem_support_dlChameleonKeyGenProb n d hkv
  have hdrop : dropDelimited (encProd F.encDesc encBits (d, F.encode d pk)) = F.encode d pk := by
    simp only [encProd_apply, encBits_apply, dropDelimited_delimit_append]
  have hisElem : F.isElem (d, dropDelimited (encProd F.encDesc encBits (d, F.encode d pk))) =
      true := by
    rw [hdrop]
    exact F.isElem_encode d pk
  have hne : dropDelimited (encProd F.encDesc encBits (d, F.encode d pk)) ≠ F.encode d 0 := by
    rw [hdrop]
    exact encode_ne_zero_of_validKey F d hvalid
  cases out with
  | none => exact absurd hout (none_notMem_support_dlChameleonSigSign F S hisElem hne hm)
  | some sig => exact ⟨sig, rfl, dlChameleonSigVerify_sign F S hkeys hout⟩

/-- Word-level trapdoor / online-offline adaptation preserves verification whenever
`dlChameleonSigAdapt` succeeds under a valid key-trapdoor pair. -/
theorem dlChameleonSigVerify_adapt {d : F.Desc} {pk : F.Carrier d}
    {td spk m₀ m sig sig' : List Bool}
    (hvalid : (F.dlChameleonHash d).ValidKey pk (ofBits td))
    (hver : dlChameleonSigVerify F S d (F.encode d pk) spk m₀ sig = true)
    (hadapt : dlChameleonSigAdapt F d td m₀ m sig = some sig') :
    dlChameleonSigVerify F S d (F.encode d pk) spk m sig' = true := by
  unfold dlChameleonSigVerify at hver
  simp only [Bool.and_eq_true] at hver
  obtain ⟨⟨⟨⟨⟨⟨hpkElem, hpkNe⟩, _⟩, _⟩, _⟩, _⟩, hSver⟩ := hver
  unfold dlChameleonSigAdapt at hadapt
  dsimp only at hadapt
  split_ifs at hadapt with hcond hr0
  have hsig' := Option.some.inj hadapt
  subst hsig'
  simp only [Bool.and_eq_true] at hcond
  have hr'ne0 : dlChameleonForgeNat (F.order d) (ofBits td) (ofBits m₀)
      (ofBits ((Decoder.bits.pair Decoder.bits).decode sig).1) (ofBits m) ≠ 0 := by
    simpa only [beq_iff_eq] using hr0
  set r' := dlChameleonForgeNat (F.order d) (ofBits td) (ofBits m₀)
    (ofBits ((Decoder.bits.pair Decoder.bits).decode sig).1) (ofBits m)
  obtain ⟨hr'm, hr'nil⟩ := validNonzero_bits F d hr'ne0 (Nat.mod_lt _ (F.prime_order d).pos)
  have hhash : F.encodePedersenCommit (d, F.encode d pk, ofBits m, ofBits r'.bits) =
      F.encodePedersenCommit
        (d, F.encode d pk, ofBits m₀, ofBits ((Decoder.bits.pair Decoder.bits).decode sig).1) := by
    simp only [encodePedersenCommit_encode, ofBits_bits, r', dlChameleonForgeNat_cast]
    exact congrArg (F.encode d) ((F.dlChameleonHash d).hash_forge hvalid (ofBits m₀)
      (ofBits ((Decoder.bits.pair Decoder.bits).decode sig).1) (ofBits m))
  rw [dlChameleonSigVerify_encProd, hhash]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hpkElem, hpkNe⟩, hcond.1.1.1.2⟩, hr'm⟩, bne_iff_ne.mpr hr'nil⟩, hSver⟩

/-- **Fair-coin statistical online-offline equivalence / non-transferability
(`≤ 2 * (F.order d)⁻¹ + 2 / 2 ^ n`)**: for any valid key-trapdoor pair `(pk, sk)` and canonical
dummy message `m₀`, precomputing a word-level DL chameleon signature on `m₀` and adapting it with
`dlChameleonSigAdapt` is within `2 * (F.order d)⁻¹ + 2 / 2 ^ n` distinguishing advantage of
freshly signing `m`. -/
theorem advantage_dlChameleonSigAdapt_sign_le (n : ℕ) (d : F.Desc)
    {pk : F.Carrier d} {sk : ZMod (F.order d)} (hvalid : (F.dlChameleonHash d).ValidKey pk sk)
    (ssk : List Bool) {m₀ : List Bool} (hm₀ : F.ValidPedersenMessage d m₀)
    (m : List Bool) (D : Option (List Bool) → Game) :
    Game.advantage
      ((ProbComp.eval ((·.bind (dlChameleonSigAdapt F d sk.val.bits m₀ m)) <$>
        dlChameleonSigSign F S n d (F.encode d pk) ssk m₀)).bind D)
      ((ProbComp.eval (dlChameleonSigSign F S n d (F.encode d pk) ssk m)).bind D) ≤
      2 * (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  cases hm : F.validPedersenMessageBool d m
  · have hA (sig : List Bool) : dlChameleonSigAdapt F d sk.val.bits m₀ m sig = none := by
      simp only [dlChameleonSigAdapt, hm, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
    have hL : (ProbComp.eval ((·.bind (dlChameleonSigAdapt F d sk.val.bits m₀ m)) <$>
        dlChameleonSigSign F S n d (F.encode d pk) ssk m₀)).bind D = D none := by
      simp only [ProbComp.eval_map, PMF.bind_map, Function.comp_def]
      refine (PMF.bind_congr_on_support _ _ _ fun o _ => ?_).trans (PMF.bind_const _ _)
      cases o <;> simp only [Option.bind_none, Option.bind_some, hA]
    rw [hL, dlChameleonSigSign_eq_pure_none_of_invalid_msg F S n d _ ssk m hm]
    simp only [ProbComp.eval_pure, PMF.pure_bind, Game.advantage_self, zero_le]
  · have hpkNe := bne_iff_ne.mpr (encode_ne_zero_of_validKey F d hvalid)
    have hm₀B := (F.validPedersenMessageBool_eq_true_iff _ _).mpr hm₀
    obtain ⟨hskB, hskNe⟩ := validNonzero_bits F d (mt (ZMod.val_eq_zero sk).mp hvalid.1) sk.val_lt
    let cont : F.Carrier d × ZMod (F.order d) → Game := fun p =>
      if p.2 = 0 then D none
      else (ProbComp.eval (S.sign ssk (F.encode d p.1))).bind fun σ =>
        D (some (encProd encBits encBits (p.2.val.bits, σ)))
    have hL : (ProbComp.eval ((·.bind (dlChameleonSigAdapt F d sk.val.bits m₀ m)) <$>
          dlChameleonSigSign F S n d (F.encode d pk) ssk m₀)).bind D =
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun r =>
          cont ((F.dlChameleonHash d).hash pk (ofBits m₀) r,
            (F.dlChameleonHash d).forge sk (ofBits m₀) r (ofBits m)) := by
      simp only [dlChameleonSigSign, F.isElem_encode, hpkNe, hm₀B, Bool.and_self, ↓reduceIte,
        rhl_inline, encodePedersenCommit_encode, dlChameleonHash, Option.bind_some, cont]
      refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      obtain ⟨hr1, hrlt⟩ := F.mem_support_sampleNonzeroExp n d hr
      obtain ⟨hrB, hrNe⟩ := validNonzero_bits F d (by omega) hrlt
      simp only [dlChameleonSigAdapt_encProd, hskB, bne_iff_ne.mpr hskNe, hm₀B, hm, hrB,
        bne_iff_ne.mpr hrNe, Bool.and_self, ↓reduceIte, ofBits_bits, dlChameleonForgeNat_eq_val,
        ZMod.natCast_zmod_val, beq_iff_eq, ZMod.val_eq_zero]
      by_cases hf0 : dlChameleonForge (F.order d) sk (ofBits m₀) r (ofBits m) = 0 <;>
        simp only [hf0, ↓reduceIte, PMF.bind_const]
    have hR : (ProbComp.eval (dlChameleonSigSign F S n d (F.encode d pk) ssk m)).bind D =
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun r' =>
          cont ((F.dlChameleonHash d).hash pk (ofBits m) r', r') := by
      simp only [dlChameleonSigSign, F.isElem_encode, hpkNe, hm, Bool.and_self, ↓reduceIte,
        rhl_inline, encodePedersenCommit_encode, dlChameleonHash, cont]
      refine PMF.bind_congr_on_support _ _ _ fun r' hr' => ?_
      simp only [F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hr', ↓reduceIte,
        ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d hr').2]
    rw [hL, hR]
    let fR := fun r : ZMod (F.order d) => cont ((F.dlChameleonHash d).hash pk (ofBits m₀) r,
      (F.dlChameleonHash d).forge sk (ofBits m₀) r (ofBits m))
    let fI := fun r' : ZMod (F.order d) => cont ((F.dlChameleonHash d).hash pk (ofBits m) r', r')
    have hmid : (PMF.uniformOfFintype (ZMod (F.order d))).bind fR =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fI := by
      simpa only [fR, fI, pmf_norm] using congrArg (·.bind cont)
        ((F.dlChameleonHash d).eval_forge_pair_eq hvalid (ofBits m₀) (ofBits m))
    game_trans using [F.advantage_bind_sampleNonzeroExp_le n d fR, hmid,
      F.advantage_bind_sampleNonzeroExp_le n d fI]

/-! ### 3. Adaptive EUF-CMA game and certified PPT reductions -/

/-- Fair-coin adaptive EUF-CMA experiment for the DL chameleon signature scheme with group
generator `gen : ℕ → ProbComp F.Desc` and base `WordSignatureScheme` `S`. Uses fair-coin valid key
generation `dlChameleonWordKeyGenProb` (withholding the trapdoor from the forger), answers
canonical queries via `SignatureScheme.signingOracleOn`, and accepts fresh verified forgeries. -/
@[expose] noncomputable def dlChameleonSigEufCmaGame (gen : ℕ → ProbComp F.Desc)
    (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let d ← gen n
  let chKeys ← F.dlChameleonWordKeyGenProb n d
  let sigKeys ← S.keyGen n
  let encPk := dropDelimited chKeys.1
  let pk := encProd encBits encBits (sigKeys.1, chKeys.1)
  let out ← ((adversary n pk).runState
    (SignatureScheme.signingOracleOn (F.validPedersenMessageBool d)
      (fun ssk m => (·.getD []) <$> dlChameleonSigSign F S n d encPk ssk m) sigKeys.2)).run []
  let ((mStar, sigStar), queried) := out
  return !queried.contains mStar && dlChameleonSigVerify F S d encPk sigKeys.1 mStar sigStar

private noncomputable def dlChameleonPairOracle (n : ℕ) (d : F.Desc) (encPk ssk : List Bool)
    (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun log =>
    if F.validPedersenMessageBool d request.2 then do
      let r ← F.sampleNonzeroExp n d
      let σ ← S.sign ssk (F.encodePedersenCommit (d, encPk, ofBits request.2, r))
      return (encProd encBits encBits (r.bits, σ), (request.2, r.bits) :: log)
    else
      return ([], log)

private def dlChameleonCollisionOf (d : F.Desc) (encPk : List Bool)
    (out : (List Bool × List Bool) × List (List Bool × List Bool)) : List Bool × List Bool :=
  let ((mStar, sigStar), log) := out
  let (rStar, _) := (Decoder.bits.pair Decoder.bits).decode sigStar
  let digestStar := F.encodePedersenCommit (d, encPk, ofBits mStar, ofBits rStar)
  let found := (log.find? fun p =>
    F.encodePedersenCommit (d, encPk, ofBits p.1, ofBits p.2) == digestStar).getD ([], [])
  (encProd encBits encBits (mStar, rStar), encProd encBits encBits found)

/-- **Collision-finding reduction** from a DL chameleon signature `Forger` to a
`CollisionFinderFor (F.Desc × List Bool)` against `F.dlChameleonWordHash`. -/
noncomputable def dlChameleonSigToCollisionFinder (adversary : Forger) :
    CollisionFinderFor (F.Desc × List Bool) :=
  fun n input => do
    let (d, encPk) := input
    let sigKeys ← S.keyGen n
    let pk := encProd encBits encBits (sigKeys.1, encProd F.encDesc encBits (d, encPk))
    let out ← ((adversary n pk).runState
      (dlChameleonPairOracle F S n d encPk sigKeys.2)).run []
    return dlChameleonCollisionOf F d encPk out

private noncomputable def dlChameleonBaseHandler (bound : ℕ → ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (encPk : List Bool) (request : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  if F.validPedersenMessageBool d request.2 then do
    let r ← ProbOracleComp.sample (F.sampleNonzeroExp n d)
    let digest := F.encodePedersenCommit (d, encPk, ofBits request.2, r)
    let σ ← List.take (bound n digest.length) <$> ProbOracleComp.query ((), digest)
    return encProd encBits encBits (r.bits, σ)
  else
    pure []

/-- **Base-signature reduction** from a DL chameleon signature `Forger` to an adaptive `Forger`
against `S.eufCmaGame`. -/
noncomputable def dlChameleonSigToBaseForger (gen : ℕ → ProbComp F.Desc)
    (bound : ℕ → ℕ → ℕ) (adversary : Forger) : Forger :=
  fun n spk => do
    let d ← ProbOracleComp.sample (gen n)
    let chKeys ← ProbOracleComp.sample (F.dlChameleonWordKeyGenProb n d)
    let encPk := dropDelimited chKeys.1
    let pk := encProd encBits encBits (spk, chKeys.1)
    let (mStar, sigStar) ← ProbOracleComp.simulate
      (dlChameleonBaseHandler F bound n d encPk) (adversary n pk)
    let (rStar, σStar) := (Decoder.bits.pair Decoder.bits).decode sigStar
    return (F.encodePedersenCommit (d, encPk, ofBits mStar, ofBits rStar), σStar)

/-! #### Certified PPT witnesses for both reductions -/

/-- `dlChameleonSigToCollisionFinder` is uniformly strict PPT whenever `adversary` is oracle PPT. -/
theorem isPPTOn_dlChameleonSigToCollisionFinder {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn F.encDiscreteLogInput (encProd encBits encBits)
      (fun p => dlChameleonSigToCollisionFinder F S adversary p.1 p.2) := by
  have _ := F.computableInPolyTime_encodePedersenCommit
  have _ := F.computableInPolyTime_validPedersenMessageBool
  have _ := F.computableInPolyTime_order
  let encCaller := encProd F.encDiscreteLogInput (encProd encBits encBits)
  have hordLen : ComputableInPolyTime
      (fun p : ((ℕ × F.Desc × List Bool) × (List Bool × List Bool)) × List Bool =>
        (encNat (F.order p.1.1.2.1)).length)
      (encProd encCaller encBits) encUnary := by realize_ppt
  have hhandler : IsPPTOn
      (encHandlerCall encCaller (encFinEnum Unit) (encList (encProd encBits encBits)))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun ⟨caller, req, log⟩ =>
        dlChameleonPairOracle F S caller.1.1 caller.1.2.1 caller.1.2.2 caller.2.2 req log) := by
    unfold dlChameleonPairOracle
    realize_ppt
  have hrun := hadversary.on.run_interpret_preprocess_of_cons_le
    (input := encCaller) (operationEncoding := encFinEnum Unit)
    (entryEncoding := encProd encBits encBits)
    (handler := fun caller req log =>
      dlChameleonPairOracle F S caller.1.1 caller.1.2.1 caller.1.2.2 caller.2.2 req log)
    (prepare := fun caller : (ℕ × F.Desc × List Bool) × (List Bool × List Bool) =>
      (caller.1.1, encProd encBits encBits
        (caller.2.1, encProd F.encDesc encBits (caller.1.2.1, caller.1.2.2))))
    (initial := fun _ => [])
    (entryBound := fun caller w => 2 * w.length + (encNat (F.order caller.1.2.1)).length + 2)
    (by realize_ppt) hhandler (by realize_ppt)
    (by have hordPoly := hordLen.polyBounded; growth_poly [hordPoly])
    (by
      rintro ⟨⟨n, d, encPk⟩, ⟨spk, ssk⟩⟩ req log result hres
      unfold dlChameleonPairOracle at hres
      split_ifs at hres with hval
      · supp_cases hres with ⟨r, hr, σ, _, rfl⟩
        have hrlt := (F.mem_support_sampleNonzeroExp n d hr).2
        have hrlen : r.bits.length ≤ (encNat (F.order d)).length := by
          simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.size_le_size hrlt.le
        refine Or.inr ⟨(req.2, r.bits), rfl, ?_⟩
        enc_len [hrlen]
      · supp_cases hres
        exact Or.inl rfl)
  change IsPPTOn encCaller _ (fun caller =>
    ((adversary caller.1.1 (encProd encBits encBits
      (caller.2.1, encProd F.encDesc encBits (caller.1.2.1, caller.1.2.2)))).runState
      (dlChameleonPairOracle F S caller.1.1 caller.1.2.1 caller.1.2.2 caller.2.2)).run []) at hrun
  unfold dlChameleonSigToCollisionFinder dlChameleonCollisionOf
  realize_ppt

/-- `dlChameleonSigToBaseForger` is uniformly strict oracle PPT whenever `gen` is PPT, `bound` is
polynomial-time in unary, and `adversary` is oracle PPT. -/
theorem isOraclePPT_dlChameleonSigToBaseForger {gen : ℕ → ProbComp F.Desc}
    (hgen : IsPPTOn encUnary F.encDesc gen)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (dlChameleonSigToBaseForger F gen bound adversary) := by
  have _ := F.computableInPolyTime_encodePedersenCommit
  have _ := F.computableInPolyTime_validPedersenMessageBool
  have _ := F.isPPTOn_dlChameleonWordKeyGenProb
  realize_oracle_ppt [dlChameleonSigToBaseForger, dlChameleonBaseHandler]

/-! #### Log couplings and two-branch EUF-CMA reduction -/

private theorem eval_run_signingOracleOn_eq_map_pairOracle (n : ℕ) (d : F.Desc)
    (encPk ssk : List Bool) (hisElem : F.isElem (d, encPk) = true) (hpk : encPk ≠ F.encode d 0)
    {α : Type} (program : FunctionOracleComp Unit α) :
    ProbComp.eval ((program.runState
      (SignatureScheme.signingOracleOn (F.validPedersenMessageBool d)
        (fun ssk' m => (·.getD []) <$> dlChameleonSigSign F S n d encPk ssk' m) ssk)).run []) =
    (ProbComp.eval ((program.runState
      (dlChameleonPairOracle F S n d encPk ssk)).run [])).map fun r => (r.1, r.2.map Prod.fst) := by
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState]
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun q log => ProbComp.eval (dlChameleonPairOracle F S n d encPk ssk q log))
    (oracle' := fun q queried => ProbComp.eval
      (SignatureScheme.signingOracleOn (F.validPedersenMessageBool d)
        (fun ssk' m => (·.getD []) <$> dlChameleonSigSign F S n d encPk ssk' m) ssk q queried))
    (represent := fun log => log.map Prod.fst)
    (step := by
      rintro ⟨⟨⟩, msg⟩ log
      dsimp only [dlChameleonPairOracle, SignatureScheme.signingOracleOn, dlChameleonSigSign]
      cases hval : F.validPedersenMessageBool d msg
      · simp only [Bool.false_eq_true, ↓reduceIte, rhl_inline]
      · simp only [hisElem, bne_iff_ne.mpr hpk, Bool.and_self, ↓reduceIte, rhl_inline,
          Option.getD_some, List.map_cons])
    program []
  simpa using hsim.symm

private theorem eval_run_dlChameleonBaseHandler (n : ℕ) (d : F.Desc) (encPk ssk : List Bool)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign ssk msg)).support →
      sig.length ≤ bound n msg.length)
    {α : Type} (program : FunctionOracleComp Unit α) :
    ProbOracleComp.runWith (fun q state => ProbComp.eval (S.signingOracle ssk q state))
      (ProbOracleComp.simulate (dlChameleonBaseHandler F bound n d encPk) program) [] =
    (ProbComp.eval ((program.runState
      (dlChameleonPairOracle F S n d encPk ssk)).run [])).map fun r =>
        (r.1,
          r.2.map fun p => F.encodePedersenCommit (d, encPk, ofBits p.1, ofBits p.2)) := by
  rw [ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun q log => ProbComp.eval (dlChameleonPairOracle F S n d encPk ssk q log))
    (oracle' := fun q state =>
      ProbOracleComp.runWith (fun q' s' => ProbComp.eval (S.signingOracle ssk q' s'))
        (dlChameleonBaseHandler F bound n d encPk q) state)
    (represent := fun log =>
      log.map fun p => F.encodePedersenCommit (d, encPk, ofBits p.1, ofBits p.2))
    (step := by
      rintro ⟨⟨⟩, msg⟩ log
      dsimp only [dlChameleonPairOracle, dlChameleonBaseHandler]
      split_ifs with hval
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
          SignatureScheme.signingOracleOn, ↓reduceIte, rhl_inline]
        refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
        refine PMF.bind_congr_on_support _ _ _ fun σ hσ => ?_
        simp [ofBits_bits, List.take_of_length_le (hbound _ σ hσ)]
      · simp only [ProbOracleComp.runWith_pure, rhl_inline])
    program []
  simpa using hsim.symm

private theorem valid_mem_log_of_run_dlChameleonPairOracle (n : ℕ) (d : F.Desc)
    (encPk ssk : List Bool) {α : Type} (program : FunctionOracleComp Unit α)
    {res : α} {log : List (List Bool × List Bool)}
    (hmem : (res, log) ∈ (ProbComp.eval ((program.runState
      (dlChameleonPairOracle F S n d encPk ssk)).run [])).support) :
    ∀ p ∈ log, F.validPedersenMessageBool d p.1 = true ∧
      F.validPedersenMessageBool d p.2 = true := by
  refine ProbOracleComp.runWith_invariant _ (fun s => ∀ p ∈ s,
    F.validPedersenMessageBool d p.1 = true ∧ F.validPedersenMessageBool d p.2 = true)
    ?_ program [] (by simp) res log (by rwa [ProbOracleComp.eval_runState] at hmem)
  intro ⟨⟨⟩, msg⟩ s hs _ s' hstep
  dsimp only [dlChameleonPairOracle] at hstep
  split_ifs at hstep with hval
  · supp_cases hstep with ⟨r, hr, σ, _, _, rfl⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hrlt := (F.mem_support_sampleNonzeroExp n d hr).2
      exact ⟨hval, (F.validPedersenMessageBool_eq_true_iff d r.bits).mpr
        ⟨by simpa [ofBits_bits] using hrlt, by simp [ofBits_bits]⟩⟩
    · exact hs p hp'
  · supp_cases hstep with ⟨_, rfl⟩
    exact hs

private theorem isCollisionFor_dlChameleonCollisionOf (n : ℕ) (d : F.Desc) (encPk : List Bool)
    {mStar sigStar : List Bool} {log : List (List Bool × List Bool)}
    (hlog : ∀ p ∈ log, F.validPedersenMessageBool d p.1 = true ∧
      F.validPedersenMessageBool d p.2 = true)
    (hfresh : !(log.map Prod.fst).contains mStar = true)
    (hmStar : F.validPedersenMessageBool d mStar = true)
    (hrStar : F.validPedersenMessageBool d
      ((Decoder.bits.pair Decoder.bits).decode sigStar).1 = true)
    (hfind : (log.find? fun p =>
      F.encodePedersenCommit (d, encPk, ofBits p.1, ofBits p.2) ==
        F.encodePedersenCommit (d, encPk, ofBits mStar,
          ofBits ((Decoder.bits.pair Decoder.bits).decode sigStar).1)).isSome = true) :
    let pair := dlChameleonCollisionOf F d encPk ((mStar, sigStar), log)
    isCollisionFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
      F.dlChameleonWordHash F.validDLChameleonInput n (d, encPk) pair.1 pair.2 = true := by
  obtain ⟨⟨m, r⟩, hmr⟩ := Option.isSome_iff_exists.mp hfind
  have hmem := List.mem_of_find?_eq_some hmr
  have hdig := List.find?_some hmr
  rw [beq_iff_eq] at hdig
  have hnotmem : mStar ∉ log.map Prod.fst := by simpa [List.contains_iff_mem] using hfresh
  have hneMsg : mStar ≠ m := fun h => hnotmem (h ▸ List.mem_map_of_mem hmem)
  obtain ⟨hm, hr⟩ := hlog (m, r) hmem
  simp only [dlChameleonCollisionOf, hmr, Option.getD_some, isCollisionFor_eq_true_iff,
    validDLChameleonInput_encProd, dlChameleonWordHash_encProd, Bool.and_eq_true]
  exact ⟨⟨hmStar, hrStar⟩, ⟨hm, hr⟩,
    fun h => hneMsg (congrArg Prod.fst ((encProd encBits encBits).injective h)), hdig.symm⟩

/-- **Concrete two-branch EUF-CMA reduction**: for any `bound` upper-bounding `S`-signature lengths
and any `adversary : Forger`, forging against `dlChameleonSigEufCmaGame` succeeds at most as often
as forging against `S.eufCmaGame` plus finding a collision in `F.dlChameleonWordHash` under
fair-coin valid keys `fun m => ProbComp.eval (F.dlChameleonPublicKeyGenProb gen m)`. -/
theorem succProbability_dlChameleonSigEufCmaGame_le (gen : ℕ → ProbComp F.Desc)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ bound n msg.length)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (dlChameleonSigEufCmaGame F S gen adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (S.eufCmaGame (dlChameleonSigToBaseForger F gen bound adversary) n)) +
      Game.succProbability
        (collisionGameFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
          (fun m => ProbComp.eval (F.dlChameleonPublicKeyGenProb gen m))
          F.dlChameleonWordHash F.validDLChameleonInput
          (dlChameleonSigToCollisionFinder F S adversary) n) := by
  simp only [rhl_inline, dlChameleonSigEufCmaGame, WordSignatureScheme.eufCmaGame,
    dlChameleonSigToBaseForger, ← ProbOracleComp.runState.eq_def, collisionGameFor, Game.withSetup,
    collisionExperiment, F.eval_dlChameleonWordKeyGenProb, F.eval_dlChameleonPublicKeyGenProb,
    dlChameleonPublicKeyDistProb, dlChameleonSigToCollisionFinder, encProd_apply, encBits_apply,
    dropDelimited_delimit_append]
  conv_rhs =>
    arg 1
    tactic =>
      rhl_swap left keys after x
      rfl
  refine Game.succProbability_bind_le_add_on_support _ fun d _ =>
    Game.succProbability_bind_le_add_on_support _ fun kv hkv =>
      Game.succProbability_bind_le_add_on_support _ fun keys hkeys => ?_
  have hpk := encode_ne_zero_of_validKey F d
    (F.validKey_of_mem_support_dlChameleonKeyGenProb n d hkv)
  rw [eval_run_signingOracleOn_eq_map_pairOracle F S n d (F.encode d kv.1) keys.2
      (F.isElem_encode d kv.1) hpk,
    ProbOracleComp.eval_runState (ProbOracleComp.simulate _ _),
    eval_run_dlChameleonBaseHandler F S n d (F.encode d kv.1) keys.2 (hbound n keys hkeys),
    PMF.bind_map, PMF.bind_map]
  refine Game.succProbability_bind_le_add_on_support _ fun ⟨⟨mStar, sigStar⟩, log⟩ hout => ?_
  have hlog := valid_mem_log_of_run_dlChameleonPairOracle F S n d (F.encode d kv.1) keys.2 _ hout
  dsimp only [Function.comp_apply]
  cases hwin : (!(log.map Prod.fst).contains mStar &&
      dlChameleonSigVerify F S d (F.encode d kv.1) keys.1 mStar sigStar)
  · simp [Game.succProbability]
  · simp only [dlChameleonSigVerify, Bool.and_eq_true] at hwin
    obtain ⟨hfresh, ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hmStar⟩, hrStar⟩, _⟩, hSver⟩⟩ := hwin
    set digestStar := F.encodePedersenCommit
      (d, F.encode d kv.1, ofBits mStar, ofBits ((Decoder.bits.pair Decoder.bits).decode sigStar).1)
    cases hfind : (log.find? fun p =>
        F.encodePedersenCommit (d, F.encode d kv.1, ofBits p.1, ofBits p.2) == digestStar).isSome
    · have hnotmem : (log.map fun p =>
          F.encodePedersenCommit (d, F.encode d kv.1, ofBits p.1, ofBits p.2)).contains
          digestStar = false :=
        Bool.eq_false_iff.mpr fun hmem => by
          obtain ⟨p, hp, hdig⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
          exact Bool.false_ne_true
            (hfind.symm.trans (List.find?_isSome.mpr ⟨p, hp, beq_iff_eq.mpr hdig⟩))
      simp only [hnotmem, Bool.not_false, Bool.true_and, hSver]
      exact le_add_right le_rfl
    · rw [isCollisionFor_dlChameleonCollisionOf F n d (F.encode d kv.1) hlog hfresh hmStar hrStar
        hfind]
      exact le_add_left le_rfl

/-- **Concrete end-to-end EUF-CMA bound under `DiscreteLog`**: composes
`succProbability_dlChameleonSigEufCmaGame_le` with
`succProbability_collisionGameFor_dlChameleonWordHash_le_discreteLogGame`. -/
theorem succProbability_dlChameleonSigEufCmaGame_le_discreteLog (gen : ℕ → ProbComp F.Desc)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ bound n msg.length)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (dlChameleonSigEufCmaGame F S gen adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (S.eufCmaGame (dlChameleonSigToBaseForger F gen bound adversary) n)) +
      2 * Game.succProbability
        (F.discreteLogGame (fun m => ProbComp.eval (gen m))
          (F.dlChameleonWordHashToDLAdversary
            (dlChameleonSigToCollisionFinder F S adversary)) n) +
      1 / 2 ^ n := by
  have h1 := succProbability_dlChameleonSigEufCmaGame_le F S gen hbound adversary n
  have h2 := F.succProbability_collisionGameFor_dlChameleonWordHash_le_discreteLogGame
    (fun m => ProbComp.eval (gen m)) (dlChameleonSigToCollisionFinder F S adversary) n
  have hdist : (fun m => ProbComp.eval (F.dlChameleonPublicKeyGenProb gen m)) =
      F.dlChameleonPublicKeyDistProb (fun m => ProbComp.eval (gen m)) :=
    funext (F.eval_dlChameleonPublicKeyGenProb gen)
  rw [hdist] at h1
  exact (h1.trans (add_le_add le_rfl h2)).trans_eq (add_assoc _ _ _).symm

/-- **End-to-end adaptive EUF-CMA security of fair-coin DL chameleon signatures under
`DiscreteLog`**: combining `S.EUFCMA`, PPT group generation `gen`, and
`F.DiscreteLog (fun n => ProbComp.eval (gen n))` proves EUF-CMA security of
`dlChameleonSigEufCmaGame` against every uniform strict oracle-PPT forger. -/
theorem eufCMA_dlChameleonSig {S : WordSignatureScheme} (hS : S.EUFCMA)
    {gen : ℕ → ProbComp F.Desc} (hgen : IsPPTOn encUnary F.encDesc gen)
    (hDL : F.DiscreteLog fun n => ProbComp.eval (gen n)) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (dlChameleonSigEufCmaGame F S gen adversary n))
      (fun _ _ => PMF.pure false)
      (IsOraclePPT (encProd encBits encBits)) := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S.toSignatureScheme.exists_sign_length_bound
  have hCR := DiscreteLog.collisionResistantForOn_dlChameleonWordHash hDL
  refine Game.Indistinguishable.of_negligible_succProbability fun adversary hadversary => ?_
  have hbase := hS.negligible _
    (isOraclePPT_dlChameleonSigToBaseForger F hgen hboundPoly hadversary)
  have hcol := hCR.negligible _ (isPPTOn_dlChameleonSigToCollisionFinder F S hadversary)
  have hdist : (fun m => ProbComp.eval (F.dlChameleonPublicKeyGenProb gen m)) =
      F.dlChameleonPublicKeyDistProb (fun m => ProbComp.eval (gen m)) :=
    funext (F.eval_dlChameleonPublicKeyGenProb gen)
  have hbound' : ∀ n,
      Game.succProbability (ProbComp.eval (dlChameleonSigEufCmaGame F S gen adversary n)) ≤
        Game.succProbability
          (ProbComp.eval (S.eufCmaGame (dlChameleonSigToBaseForger F gen bound adversary) n)) +
        Game.succProbability
          (collisionGameFor (Param := F.Desc × List Bool) (Digest := fun _ => List Bool)
            (F.dlChameleonPublicKeyDistProb fun m => ProbComp.eval (gen m))
            F.dlChameleonWordHash F.validDLChameleonInput
            (dlChameleonSigToCollisionFinder F S adversary) n) := fun n => by
    simpa only [hdist] using succProbability_dlChameleonSigEufCmaGame_le F S gen hbound adversary n
  negligible using hbound'

end DiscreteLogWord

end Cslib.Crypto.ChameleonSignature
