/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Signature.Scheme
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindCompare
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Tag-based encryption, selective-tag CCA, and the Canetti–Halevi–Katz transform

This module formalizes tag-based public-key bit encryption (`TagPKE`), full two-phase adaptive
chosen-ciphertext security for bit encryption (`BitCCA2Adversary`), and the Canetti–Halevi–Katz /
Kiltz transform from selective-tag chosen-ciphertext security plus a strong one-time signature
scheme (`Cslib.Crypto.Signature.Scheme`) to IND-CCA2 security ([CanettiHaleviKatz2004], Section 3,
Theorem 1, pp. 7–8 in IACR ePrint 2003/182; [Kiltz2006], Section 3.2 and Section 4.1, Theorem 4.1,
p. 8 in the TCC 2006 full version; noted for lattice trapdoor encryption in
[MicciancioPeikert2012], Section 6.3, p. 34, numbering following IACR ePrint 2011/501), tracked as
the IND-CCA2 layer for Micciancio–Peikert encryption in #13172.

Canetti, Halevi, and Katz ([CanettiHaleviKatz2004], Section 3, Theorem 1, ePrint 2003/182)
formulated this transform from selective-ID identity-based encryption; Kiltz ([Kiltz2006], Section
3.2 and Section 4.1, Theorem 4.1, TCC 2006 full version) abstracted it to tag-based encryption
(`TagPKE`), which is the interface formalized here.

Given a tag-based scheme `S : TagPKE PK SK Tag Ct`, a signature scheme
`OTS : Signature.Scheme VK OTSK Ct Sig`, and an injective tag encoding `encodeVK : VK → Tag`,
`TagPKE.cca2Encrypt` samples a fresh one-time key pair `(vk, sk_ots)`, encrypts `μ` under tag
`encodeVK vk`, and signs the ciphertext body to produce a `CHKCiphertext`; `TagPKE.cca2Decrypt`
checks the signature before decrypting (`TagPKE.cca2_correct`). The main theorem
`TagPKE.cca2Advantage_le` is a concrete intermediate step toward the cited theorem (#5293, #13172):
it bounds the full two-phase IND-CCA2 advantage of any `BitCCA2Adversary` by the selective-tag CCA
advantage of `TagPKE.cca2ToSelTag` plus the one-time strong forging probability of
`TagPKE.cca2ToForger` in `Signature.Scheme.oneTimeSufCmaExperiment`. The word-level instantiation,
certified uniform strict oracle-PPT reductions (`TagPKE.wordCca2ToSelTag`,
`TagPKE.wordCca2ToForger`), and asymptotic `Encryption.INDCCA2` headline (`TagPKE.word_indcca2`)
live in `CslibFrontier.Crypto.Protocols.PKE.TagCHK.Word`.

## Main definitions

* `Cslib.Crypto.Protocols.TagPKE`: tag-based public-key bit encryption.
* `Cslib.Crypto.Protocols.TagPKE.Correct`: every honestly encrypted bit decrypts to itself under
  every tag.
* `Cslib.Crypto.Protocols.TagPKE.restrictedDec`: tag-restricted decryption oracle refusing the
  committed tag.
* `Cslib.Crypto.Protocols.TagPKE.SelTagAdversary`: two-phase selective-tag chosen-ciphertext
  adversary with `ProbOracleComp` decryption-oracle access.
* `Cslib.Crypto.Protocols.TagPKE.selTagGame`, `Cslib.Crypto.Protocols.TagPKE.selTagAdvantage`:
  selective-tag chosen-ciphertext game and advantage.
* `Cslib.Crypto.Protocols.CHKCiphertext`: CHK ciphertext record `(vk, ct, sig)`.
* `Cslib.Crypto.Protocols.BitCCA2Adversary`: full two-phase adaptive chosen-ciphertext adversary
  for bit encryption with `ProbOracleComp` decryption-oracle access in both phases.
* `Cslib.Crypto.Protocols.TagPKE.cca2Encrypt`, `Cslib.Crypto.Protocols.TagPKE.cca2Decrypt`,
  `Cslib.Crypto.Protocols.TagPKE.cca2Game`, `Cslib.Crypto.Protocols.TagPKE.cca2Advantage`: the
  CHK transform and its two-phase IND-CCA2 game and advantage.
* `Cslib.Crypto.Protocols.TagPKE.cca2ToSelTag`, `Cslib.Crypto.Protocols.TagPKE.cca2ToForger`:
  the explicit `@[expose]` selective-tag and one-time strong-forgery reductions.

## Main results

* `Cslib.Crypto.Protocols.TagPKE.cca2_correct`: decryption correctness of the CHK transform from
  `TagPKE.Correct` and `Signature.Scheme.Correct`.
* `Cslib.Crypto.Protocols.TagPKE.cca2Advantage_le`: concrete intermediate step toward the CHK /
  Kiltz IND-CCA2 theorem ([CanettiHaleviKatz2004], Section 3, Theorem 1, ePrint 2003/182;
  [Kiltz2006], Section 4.1, Theorem 4.1, TCC 2006 full version; noted for lattice trapdoor
  encryption in [MicciancioPeikert2012], Section 6.3, p. 34, ePrint 2011/501), bounding
  `cca2Advantage` by `selTagAdvantage (cca2ToSelTag ...) + (OTS.oneTimeSufCmaExperiment
  (cca2ToForger ...)).succProbability`.

## Scope

* All definitions and bounds are concrete at fixed schemes over `ProbComp`, `ProbOracleComp`, and
  `Experiment`, specialized to one-bit messages (`Bool`). Both `SelTagAdversary` and
  `BitCCA2Adversary` make arbitrary adaptive `ProbOracleComp` decryption queries before and after
  the challenge.
* `cca2ToSelTag` and `cca2ToForger` are concrete typed reductions without direct typed `IsPPT`
  certificates; their certified uniform strict oracle-PPT word-level counterparts
  (`wordCca2ToSelTag`, `wordCca2ToForger`) and the asymptotic `Encryption.INDCCA2` theorem
  (`word_indcca2`) are formalized in `CslibFrontier.Crypto.Protocols.PKE.TagCHK.Word`
  (#5293, #13172).

## References

* [R. Canetti, S. Halevi, J. Katz, *Chosen-Ciphertext Security from Identity-Based
  Encryption*][CanettiHaleviKatz2004], EUROCRYPT 2004, LNCS 3027, pp. 207–222; Section 3,
  Theorem 1 (pp. 7–8 in IACR ePrint 2003/182).
* [E. Kiltz, *Chosen-Ciphertext Security from Tag-Based Encryption*][Kiltz2006], TCC 2006, LNCS
  3876, pp. 581–600; Section 3.2 and Section 4.1, Theorem 4.1 (p. 8 in the TCC 2006 full version).
* [D. Micciancio, C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Section 6.3, p. 34 Construction remark on full CCA2 via
  strongly unforgeable one-time signatures (numbering following IACR ePrint 2011/501; Theorem 6.3
  on p. 35 proves CCA1 security of the underlying tag-based scheme).
-/

public section

namespace Cslib.Crypto.Protocols

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Tag-based public-key encryption and selective-tag CCA -/

/-- A tag-based public-key encryption scheme for one-bit messages ([Kiltz2006], Section 3.2,
TCC 2006 full version) with public keys `PK`, secret keys `SK`, tags `Tag`, and ciphertext bodies
`Ct`. -/
structure TagPKE (PK SK Tag Ct : Type) where
  /-- Key generation. -/
  keyGen : ProbComp (PK × SK)
  /-- Encryption of a bit under a tag. -/
  encrypt : PK → Tag → Bool → ProbComp Ct
  /-- Deterministic decryption under a tag. -/
  decrypt : SK → PK → Tag → Ct → Option Bool

namespace TagPKE

variable {PK SK Tag Ct : Type}

/-- A tag-based scheme is correct when decryption recovers every honestly encrypted bit under
every tag, mirroring `Cslib.Crypto.PKE.Correct`. -/
@[expose] def Correct (S : TagPKE PK SK Tag Ct) : Prop :=
  ∀ keys ∈ (ProbComp.eval S.keyGen).support, ∀ tag μ,
    ∀ ct ∈ (ProbComp.eval (S.encrypt keys.1 tag μ)).support,
      S.decrypt keys.2 keys.1 tag ct = some μ

/-- The decryption oracle of the selective-tag game: it refuses queries on the committed `tag`. -/
@[expose] def restrictedDec [DecidableEq Tag] (S : TagPKE PK SK Tag Ct) (sk : SK) (pk : PK)
    (tag : Tag) (q : Tag × Ct) : Option Bool :=
  if q.1 = tag then none else S.decrypt sk pk q.1 q.2

/-- A two-phase selective-tag (weak) chosen-ciphertext adversary ([Kiltz2006], Section 3.2,
TCC 2006 full version): it commits to the challenge tag before seeing the public key, and accesses
the tag-restricted decryption oracle via `ProbOracleComp` in both phases. -/
structure SelTagAdversary (PK Tag Ct : Type) where
  /-- Adversary state carried across phases. -/
  St : Type
  /-- Commit to the challenge tag before seeing `pk`. -/
  commit : ProbComp (Tag × St)
  /-- Phase 1: given saved state and `pk`, query the tag-restricted decryption oracle. -/
  phase1 : St → PK → ProbOracleComp (fun _ : Tag × Ct => Option Bool) St
  /-- Phase 2: given state and challenge body, query the restricted oracle and guess the bit. -/
  phase2 : St → Ct → ProbOracleComp (fun _ : Tag × Ct => Option Bool) Bool

/-- The selective-tag CCA experiment: outputs whether the adversary guessed the hidden bit. -/
@[expose] noncomputable def selTagGame [DecidableEq Tag] (S : TagPKE PK SK Tag Ct)
    (A : SelTagAdversary PK Tag Ct) : Experiment := do
  let (tag, st0) ← A.commit
  let (pk, sk) ← S.keyGen
  let decO : Tag × Ct → ProbComp (Option Bool) := fun q => pure (S.restrictedDec sk pk tag q)
  let st1 ← (A.phase1 st0 pk).run decO
  let μ ← ProbComp.uniform Bool
  let ct ← S.encrypt pk tag μ
  let μ' ← (A.phase2 st1 ct).run decO
  return (μ' == μ)

/-- Selective-tag CCA advantage: distance of the bit-guessing probability from `1 / 2`. -/
@[expose] noncomputable def selTagAdvantage [DecidableEq Tag] (S : TagPKE PK SK Tag Ct)
    (A : SelTagAdversary PK Tag Ct) : ℝ≥0 :=
  Game.guessingAdvantage (ProbComp.eval (S.selTagGame A))

end TagPKE

/-! ### CHK ciphertexts and two-phase bit IND-CCA2 adversaries -/

/-- A Canetti–Halevi–Katz ciphertext ([CanettiHaleviKatz2004], Section 3, ePrint 2003/182;
[Kiltz2006], Section 4.1, TCC 2006 full version) consisting of a fresh one-time verification key,
the underlying tag-based ciphertext body, and a one-time signature on that body. -/
structure CHKCiphertext (VK Ct Sig : Type) where
  /-- Fresh one-time verification key. -/
  vk : VK
  /-- Underlying tag-based ciphertext body encrypted under `encodeVK vk`. -/
  ct : Ct
  /-- One-time signature authenticating `ct` under `vk`. -/
  sig : Sig
  deriving DecidableEq

/-- A full two-phase adaptive chosen-ciphertext adversary for bit encryption with public keys `PK`
and ciphertexts `C`: `phase1` queries the full decryption oracle before the challenge, and `phase2`
receives the challenge ciphertext and queries the decryption oracle refusing only the challenge. -/
structure BitCCA2Adversary (PK C : Type) where
  /-- Adversary state carried from Phase 1 to Phase 2. -/
  St : Type
  /-- Phase 1 (pre-challenge): given `pk`, make adaptive decryption queries. -/
  phase1 : PK → ProbOracleComp (fun _ : C => Option Bool) St
  /-- Phase 2 (post-challenge): given state and challenge ciphertext, make adaptive decryption
  queries (excluding the challenge) and guess the hidden bit. -/
  phase2 : St → C → ProbOracleComp (fun _ : C => Option Bool) Bool

/-! ### The Canetti–Halevi–Katz / Kiltz transform -/

namespace TagPKE

variable {PK SK Tag Ct VK OTSK Sig : Type}

/-- CHK encryption: sample a fresh one-time signature key pair, encrypt `μ` under `encodeVK vk`,
and sign the ciphertext body. -/
@[expose] def cca2Encrypt (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (pk : PK) (μ : Bool) : ProbComp (CHKCiphertext VK Ct Sig) := do
  let (vk, skOts) ← OTS.keyGen
  let ct ← S.encrypt pk (encodeVK vk) μ
  let σ ← OTS.sign skOts ct
  return ⟨vk, ct, σ⟩

/-- CHK decryption: reject invalid signatures, otherwise decrypt under `encodeVK c.vk`. -/
@[expose] def cca2Decrypt (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (sk : SK) (pk : PK) (c : CHKCiphertext VK Ct Sig) : Option Bool :=
  if OTS.verify c.vk c.ct c.sig then S.decrypt sk pk (encodeVK c.vk) c.ct else none

/-- **CHK decryption correctness**: when the tag-based encryption scheme `S` and the signature
scheme `OTS` are both correct, `cca2Decrypt` recovers every honestly encrypted bit. -/
theorem cca2_correct {S : TagPKE PK SK Tag Ct} {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (hS : S.Correct) (hOTS : OTS.Correct)
    {keys : PK × SK} (hkeys : keys ∈ (ProbComp.eval S.keyGen).support) (μ : Bool)
    {c : CHKCiphertext VK Ct Sig}
    (hc : c ∈ (ProbComp.eval (S.cca2Encrypt (OTS := OTS) encodeVK keys.1 μ)).support) :
    S.cca2Decrypt (OTS := OTS) encodeVK keys.2 keys.1 c = some μ := by
  unfold cca2Encrypt at hc
  supp_cases hc
  rename_i kOts hkOts ct hct σ hσ
  simp only [cca2Decrypt, hOTS kOts hkOts ct σ hσ, ↓reduceIte]
  exact hS keys hkeys (encodeVK kOts.1) μ ct hct

/-- The full two-phase IND-CCA2 experiment for the CHK transform: Phase 1 queries the full
decryption oracle, the challenger encrypts a uniform hidden bit `μ`, and Phase 2 queries the
decryption oracle refusing only the challenge ciphertext `c`. -/
@[expose] noncomputable def cca2Game [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) : Experiment := do
  let (pk, sk) ← S.keyGen
  let st1 ← (A.phase1 pk).run fun c' => pure (S.cca2Decrypt (OTS := OTS) encodeVK sk pk c')
  let μ ← ProbComp.uniform Bool
  let c ← S.cca2Encrypt (OTS := OTS) encodeVK pk μ
  let μ' ← (A.phase2 st1 c).run fun c' =>
    pure (if c' = c then none else S.cca2Decrypt (OTS := OTS) encodeVK sk pk c')
  return (μ' == μ)

/-- Two-phase IND-CCA2 advantage of the CHK scheme. -/
@[expose] noncomputable def cca2Advantage [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) : ℝ≥0 :=
  Game.guessingAdvantage (ProbComp.eval (S.cca2Game (OTS := OTS) encodeVK A))

/-- The selective-tag adversary built from a two-phase CCA2 adversary: it commits to `encodeVK vk`
for a fresh one-time key pair `(vk, skOts)`, simulates Phase 1 against the tag-restricted oracle
while refusing `vk`, and in Phase 2 signs the challenge body and simulates Phase 2. -/
@[expose] def cca2ToSelTag [DecidableEq VK]
    {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) :
    SelTagAdversary PK Tag Ct where
  St := (VK × OTSK) × Option A.St
  commit := do
    let kOts ← OTS.keyGen
    return (encodeVK kOts.1, (kOts, none))
  phase1 st pk := do
    let ((vk, skOts), _) := st
    let simO : CHKCiphertext VK Ct Sig →
        ProbOracleComp (fun _ : Tag × Ct => Option Bool) (Option Bool) := fun c =>
      if c.vk = vk then pure none
      else if OTS.verify c.vk c.ct c.sig then ProbOracleComp.query (encodeVK c.vk, c.ct)
      else pure none
    let st1 ← ProbOracleComp.simulate simO (A.phase1 pk)
    return ((vk, skOts), some st1)
  phase2 st ct := match st with
    | (_, none) => pure false
    | ((vk, skOts), some st1) => do
      let σ ← ProbOracleComp.sample (OTS.sign skOts ct)
      let simO : CHKCiphertext VK Ct Sig →
          ProbOracleComp (fun _ : Tag × Ct => Option Bool) (Option Bool) := fun c =>
        if c.vk = vk then pure none
        else if OTS.verify c.vk c.ct c.sig then ProbOracleComp.query (encodeVK c.vk, c.ct)
        else pure none
      ProbOracleComp.simulate simO (A.phase2 st1 ⟨vk, ct, σ⟩)

/-- The one-time strong forger built from a two-phase CCA2 adversary: it samples `(pk, sk)` and
runs Phase 1 while refusing `vk`; if Phase 1 submits a valid signature under `vk`, it outputs that
forgery immediately with zero signing queries; otherwise it encrypts a uniform bit under
`encodeVK vk`, queries the signing oracle once on the challenge body, runs Phase 2 while refusing
`vk`, and outputs the first valid non-challenge forgery under `vk` (or the challenge pair if none).
-/
@[expose] noncomputable def cca2ToForger [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) :
    Signature.Forger VK Ct Sig := fun vk => do
  let (pk, sk) ← ProbOracleComp.sample S.keyGen
  let simO : CHKCiphertext VK Ct Sig → Option Bool := fun c =>
    if c.vk = vk then none
    else if OTS.verify c.vk c.ct c.sig then S.decrypt sk pk (encodeVK c.vk) c.ct
    else none
  let latch (bad : CHKCiphertext VK Ct Sig → Bool) (c : CHKCiphertext VK Ct Sig) :
      StateT (Option (Ct × Sig)) ProbComp (Option Bool) := fun found =>
    pure (simO c, match found with
      | some pair => some pair
      | none => if bad c then some (c.ct, c.sig) else none)
  let bad1 : CHKCiphertext VK Ct Sig → Bool := fun c' =>
    decide (c'.vk = vk ∧ OTS.verify vk c'.ct c'.sig = true)
  let (st1, hit1) ← ProbOracleComp.sample (((A.phase1 pk).runState (latch bad1)).run none)
  match hit1 with
  | some pair => return pair
  | none =>
    let μ ← ProbOracleComp.sample (ProbComp.uniform Bool)
    let ct ← ProbOracleComp.sample (S.encrypt pk (encodeVK vk) μ)
    let σ ← ProbOracleComp.query ct
    let c : CHKCiphertext VK Ct Sig := ⟨vk, ct, σ⟩
    let bad2 : CHKCiphertext VK Ct Sig → Bool := fun c' =>
      decide (c'.vk = c.vk ∧ OTS.verify c.vk c'.ct c'.sig = true ∧ c' ≠ c)
    let (_, hit2) ← ProbOracleComp.sample (((A.phase2 st1 c).runState (latch bad2)).run none)
    match hit2 with
    | some pair => return pair
    | none => return (ct, σ)

/-! ### Proof of `cca2Advantage_le` -/

private def simOracle [DecidableEq VK] (S : TagPKE PK SK Tag Ct)
    (OTS : Signature.Scheme VK OTSK Ct Sig) (encodeVK : VK → Tag) (vk : VK) (sk : SK) (pk : PK)
    (c : CHKCiphertext VK Ct Sig) : Option Bool :=
  if c.vk = vk then none
  else if OTS.verify c.vk c.ct c.sig then S.decrypt sk pk (encodeVK c.vk) c.ct
  else none

private def isBadPhase1 [DecidableEq VK] (OTS : Signature.Scheme VK OTSK Ct Sig) (vk : VK)
    (c' : CHKCiphertext VK Ct Sig) : Bool :=
  decide (c'.vk = vk ∧ OTS.verify vk c'.ct c'.sig = true)

private def isBadPhase2 [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (OTS : Signature.Scheme VK OTSK Ct Sig) (c c' : CHKCiphertext VK Ct Sig) : Bool :=
  decide (c'.vk = c.vk ∧ OTS.verify c.vk c'.ct c'.sig = true ∧ c' ≠ c)

private def latchOracle (O : CHKCiphertext VK Ct Sig → Option Bool)
    (bad : CHKCiphertext VK Ct Sig → Bool) (c : CHKCiphertext VK Ct Sig) :
    StateT (Option (Ct × Sig)) ProbComp (Option Bool) := fun found =>
  pure (O c, match found with
    | some pair => some pair
    | none => if bad c then some (c.ct, c.sig) else none)

private noncomputable abbrev flaggedHandler (O : CHKCiphertext VK Ct Sig → Option Bool)
    (bad : CHKCiphertext VK Ct Sig → Bool) :
    CHKCiphertext VK Ct Sig → StateT Bool PMF (Option Bool) :=
  OracleComp.latchHandler (fun c => PMF.pure (O c)) fun c _ => bad c

private theorem eval_runState_latchOracle {α : Type}
    (O : CHKCiphertext VK Ct Sig → Option Bool) (bad : CHKCiphertext VK Ct Sig → Bool)
    (prog : ProbOracleComp (fun _ : CHKCiphertext VK Ct Sig => Option Bool) α) :
    ProbComp.eval ((prog.runState (latchOracle O bad)).run none) =
      ProbOracleComp.runWith (OracleComp.firstHitHandler (fun c => PMF.pure (O c))
        fun c _ => if bad c then some (c.ct, c.sig) else none) prog none := by
  rw [ProbOracleComp.eval_runState]
  congr 1 with c (_ | _) <;>
    simp [latchOracle, OracleComp.firstHitHandler_apply, ProbComp.eval_pure]

private theorem eval_runState_latchOracle_map {α : Type}
    (O : CHKCiphertext VK Ct Sig → Option Bool) (bad : CHKCiphertext VK Ct Sig → Bool)
    (prog : ProbOracleComp (fun _ : CHKCiphertext VK Ct Sig => Option Bool) α) :
    (ProbComp.eval ((prog.runState (latchOracle O bad)).run none)).map
        (Prod.map id Option.isSome) =
      ProbOracleComp.runWith (flaggedHandler O bad) prog false := by
  rw [eval_runState_latchOracle, ProbOracleComp.runWith_firstHitHandler_map_isSome]
  have hpred : (fun (c : CHKCiphertext VK Ct Sig) (_ : Option Bool) =>
      (if bad c then some (c.ct, c.sig) else none).isSome) = fun c _ => bad c :=
    funext₂ fun c _ => by cases bad c <;> rfl
  simp only [flaggedHandler, hpred, Option.isSome_none]

private theorem phase1_agree_of_not_bad [DecidableEq VK] (S : TagPKE PK SK Tag Ct)
    {OTS : Signature.Scheme VK OTSK Ct Sig} (encodeVK : VK → Tag)
    (vk : VK) (sk : SK) (pk : PK) (c' : CHKCiphertext VK Ct Sig)
    (h : isBadPhase1 OTS vk c' = false) :
    S.cca2Decrypt (OTS := OTS) encodeVK sk pk c' = simOracle S OTS encodeVK vk sk pk c' := by
  simp only [isBadPhase1, decide_eq_false_iff_not, not_and] at h
  unfold cca2Decrypt simOracle
  by_cases hvk : c'.vk = vk
  · have hv : OTS.verify vk c'.ct c'.sig = false := by
      cases hv' : OTS.verify vk c'.ct c'.sig
      · rfl
      · exact False.elim (h hvk hv')
    simp [hvk, hv]
  · simp [hvk]

private theorem phase2_agree_of_not_bad [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig} (encodeVK : VK → Tag)
    (sk : SK) (pk : PK) (c c' : CHKCiphertext VK Ct Sig)
    (h : isBadPhase2 OTS c c' = false) :
    (if c' = c then none else S.cca2Decrypt (OTS := OTS) encodeVK sk pk c') =
      simOracle S OTS encodeVK c.vk sk pk c' := by
  simp only [isBadPhase2, decide_eq_false_iff_not, not_and, not_not] at h
  unfold cca2Decrypt simOracle
  by_cases h1 : c' = c
  · simp [h1]
  · by_cases h2 : c'.vk = c.vk
    · have hv : OTS.verify c.vk c'.ct c'.sig = false := by
        cases hv' : OTS.verify c.vk c'.ct c'.sig
        · rfl
        · exact False.elim (h1 (h h2 hv'))
      simp [h1, h2, hv]
    · simp [h1, h2]

private noncomputable def cca2Game1 [DecidableEq VK]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) : Experiment := do
  let (vk, skOts) ← OTS.keyGen
  let (pk, sk) ← S.keyGen
  let simO := fun c => pure (simOracle S OTS encodeVK vk sk pk c)
  let st1 ← (A.phase1 pk).run simO
  let μ ← ProbComp.uniform Bool
  let ct ← S.encrypt pk (encodeVK vk) μ
  let σ ← OTS.sign skOts ct
  let μ' ← (A.phase2 st1 ⟨vk, ct, σ⟩).run simO
  return (μ' == μ)

private noncomputable def cca2BadGame [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) : Game :=
  (ProbComp.eval OTS.keyGen).bind fun ⟨vk, skOts⟩ =>
  (ProbComp.eval S.keyGen).bind fun ⟨pk, sk⟩ =>
  let simO := simOracle S OTS encodeVK vk sk pk
  (ProbOracleComp.runWith (flaggedHandler simO (isBadPhase1 OTS vk)) (A.phase1 pk) false).bind
    fun ⟨st1, b1⟩ =>
      if b1 then PMF.pure true
      else
        (ProbComp.eval (ProbComp.uniform Bool)).bind fun μ =>
        (ProbComp.eval (S.encrypt pk (encodeVK vk) μ)).bind fun ct =>
        (ProbComp.eval (OTS.sign skOts ct)).bind fun σ =>
          (ProbOracleComp.runWith (flaggedHandler simO (isBadPhase2 OTS ⟨vk, ct, σ⟩))
            (A.phase2 st1 ⟨vk, ct, σ⟩) false).map Prod.snd

private noncomputable def jointPhase2 [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig))
    (vk : VK) (skOts : OTSK) (pk : PK)
    (O₂ : CHKCiphertext VK Ct Sig → CHKCiphertext VK Ct Sig → Option Bool)
    (x : A.St × Bool) : PMF (Bool × Bool) :=
  (ProbComp.eval (ProbComp.uniform Bool)).bind fun μ =>
  (ProbComp.eval (S.encrypt pk (encodeVK vk) μ)).bind fun ct =>
  (ProbComp.eval (OTS.sign skOts ct)).bind fun σ =>
  (ProbOracleComp.runWith (flaggedHandler (O₂ ⟨vk, ct, σ⟩) (isBadPhase2 OTS ⟨vk, ct, σ⟩))
    (A.phase2 x.1 ⟨vk, ct, σ⟩) x.2).map fun y => (y.1 == μ, y.2)

private theorem jointPhase2_absorb [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig))
    (vk : VK) (skOts : OTSK) (pk : PK)
    (O₂ : CHKCiphertext VK Ct Sig → CHKCiphertext VK Ct Sig → Option Bool)
    {x : A.St × Bool} (hx : x.2 = true) {y : Bool × Bool}
    (hy : y ∈ (S.jointPhase2 (OTS := OTS) encodeVK A vk skOts pk O₂ x).support) :
    y.2 = true := by
  unfold jointPhase2 at hy
  rw [hx] at hy
  supp_cases hy
  rename_i μ _ ct _ σ _ z hz
  exact ProbOracleComp.runWith_invariant _ (· = true)
    (fun _ _ hb _ _ hmem => by
      simp only [flaggedHandler, OracleComp.latchHandler_apply, PMF.monad_map_eq_map,
        PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq, hb, Bool.true_or] at hmem
      exact hmem.2)
    (A.phase2 x.1 ⟨vk, ct, σ⟩) true rfl z.1 z.2 hz

private theorem jointPhase2_map_fst [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig))
    (vk : VK) (skOts : OTSK) (pk : PK)
    (O₂ : CHKCiphertext VK Ct Sig → CHKCiphertext VK Ct Sig → Option Bool)
    (x : A.St × Bool) :
    (S.jointPhase2 (OTS := OTS) encodeVK A vk skOts pk O₂ x).map Prod.fst =
      (ProbComp.eval (ProbComp.uniform Bool)).bind fun μ =>
      (ProbComp.eval (S.encrypt pk (encodeVK vk) μ)).bind fun ct =>
      (ProbComp.eval (OTS.sign skOts ct)).bind fun σ =>
      (ProbComp.eval ((A.phase2 x.1 ⟨vk, ct, σ⟩).run fun c' =>
        pure (O₂ ⟨vk, ct, σ⟩ c'))).bind fun μ' => PMF.pure (μ' == μ) := by
  simp only [jointPhase2, PMF.map_bind, PMF.map_comp]
  refine PMF.bind_congr_on_support _ _ _ fun μ _ =>
    PMF.bind_congr_on_support _ _ _ fun ct _ =>
    PMF.bind_congr_on_support _ _ _ fun σ _ => ?_
  have hcomp : Prod.fst ∘ (fun y : Bool × Bool => (y.1 == μ, y.2)) =
      (fun μ' => μ' == μ) ∘ Prod.fst := rfl
  rw [hcomp, ← PMF.map_comp, ProbOracleComp.runWith_latchHandler_map_fst,
    ProbOracleComp.interpret_pure_eq_eval_run]
  rfl

private theorem jointPhase2_map_snd [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig))
    (vk : VK) (skOts : OTSK) (pk : PK)
    (O₂ : CHKCiphertext VK Ct Sig → CHKCiphertext VK Ct Sig → Option Bool)
    (st1 : A.St) (b1 : Bool) :
    (S.jointPhase2 (OTS := OTS) encodeVK A vk skOts pk O₂ (st1, b1)).map Prod.snd =
      if b1 then PMF.pure true
      else
        (ProbComp.eval (ProbComp.uniform Bool)).bind fun μ =>
        (ProbComp.eval (S.encrypt pk (encodeVK vk) μ)).bind fun ct =>
        (ProbComp.eval (OTS.sign skOts ct)).bind fun σ =>
        (ProbOracleComp.runWith (flaggedHandler (O₂ ⟨vk, ct, σ⟩) (isBadPhase2 OTS ⟨vk, ct, σ⟩))
          (A.phase2 st1 ⟨vk, ct, σ⟩) false).map Prod.snd := by
  cases b1 with
  | false =>
    simp only [jointPhase2, Bool.false_eq_true, ↓reduceIte, PMF.map_bind, PMF.map_comp]
    rfl
  | true =>
    simp only [↓reduceIte]
    exact Cslib.Probability.PMF.map_eq_pure_iff.mpr fun _ hy =>
      S.jointPhase2_absorb encodeVK A vk skOts pk O₂ rfl hy

private theorem jointPhase2_apply_eq_of_good [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig))
    (vk : VK) (skOts : OTSK) (pk : PK) (sk : SK)
    {x : A.St × Bool} (hx : x.2 ≠ true) {y : Bool × Bool} (hy : y.2 ≠ true) :
    S.jointPhase2 (OTS := OTS) encodeVK A vk skOts pk
        (fun c => simOracle S OTS encodeVK c.vk sk pk) x y =
      S.jointPhase2 (OTS := OTS) encodeVK A vk skOts pk
        (fun c c' => if c' = c then none else S.cca2Decrypt (OTS := OTS) encodeVK sk pk c')
        x y := by
  have hxf : x.2 = false := Bool.eq_false_iff.mpr hx
  simp only [jointPhase2, hxf, PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun μ => congrArg _ (tsum_congr fun ct => congrArg _
    (tsum_congr fun σ => congrArg _ (tsum_congr fun z => ?_)))
  split_ifs with heq
  · rw [heq] at hy
    exact (ProbOracleComp.identicalUntilBad_latchHandler _ _ _ fun c' _ hc' =>
      congrArg (fun o => PMF.pure o _)
        (S.phase2_agree_of_not_bad encodeVK sk pk ⟨vk, ct, σ⟩ c' hc')).symm.run_apply
      (A.phase2 x.1 ⟨vk, ct, σ⟩) false z.1 z.2 hy
  · rfl

private noncomputable def jointGame [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig))
    (O₁ : VK → SK → PK → CHKCiphertext VK Ct Sig → Option Bool)
    (O₂ : SK → PK → CHKCiphertext VK Ct Sig → CHKCiphertext VK Ct Sig → Option Bool) :
    PMF (Bool × Bool) :=
  (ProbComp.eval OTS.keyGen).bind fun ⟨vk, skOts⟩ =>
  (ProbComp.eval S.keyGen).bind fun ⟨pk, sk⟩ =>
  (ProbOracleComp.runWith (flaggedHandler (O₁ vk sk pk) (isBadPhase1 OTS vk))
    (A.phase1 pk) false).bind
    (S.jointPhase2 (OTS := OTS) encodeVK A vk skOts pk (O₂ sk pk))

private theorem jointGame_map_fst [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig))
    (O₁ : VK → SK → PK → CHKCiphertext VK Ct Sig → Option Bool)
    (O₂ : SK → PK → CHKCiphertext VK Ct Sig → CHKCiphertext VK Ct Sig → Option Bool) :
    (S.jointGame (OTS := OTS) encodeVK A O₁ O₂).map Prod.fst =
      (ProbComp.eval OTS.keyGen).bind fun ⟨vk, skOts⟩ =>
      (ProbComp.eval S.keyGen).bind fun ⟨pk, sk⟩ =>
      (ProbComp.eval ((A.phase1 pk).run fun c' => pure (O₁ vk sk pk c'))).bind fun st1 =>
      (ProbComp.eval (ProbComp.uniform Bool)).bind fun μ =>
      (ProbComp.eval (S.encrypt pk (encodeVK vk) μ)).bind fun ct =>
      (ProbComp.eval (OTS.sign skOts ct)).bind fun σ =>
      (ProbComp.eval ((A.phase2 st1 ⟨vk, ct, σ⟩).run fun c' =>
        pure (O₂ sk pk ⟨vk, ct, σ⟩ c'))).bind fun μ' => PMF.pure (μ' == μ) := by
  simp only [jointGame, PMF.map_bind, jointPhase2_map_fst]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨vk, skOts⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  rw [← ProbOracleComp.interpret_pure_eq_eval_run (A.phase1 pk) (O₁ vk sk pk),
    ← ProbOracleComp.runWith_latchHandler_map_fst _ (fun c _ => isBadPhase1 OTS vk c) _ false,
    PMF.bind_map]
  rfl

private theorem eval_cca2Game_comm [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) :
    ProbComp.eval (S.cca2Game (OTS := OTS) encodeVK A) =
      (ProbComp.eval OTS.keyGen).bind fun ⟨vk, skOts⟩ =>
      (ProbComp.eval S.keyGen).bind fun ⟨pk, sk⟩ =>
      (ProbComp.eval ((A.phase1 pk).run fun c' =>
        pure (S.cca2Decrypt (OTS := OTS) encodeVK sk pk c'))).bind fun st1 =>
      (ProbComp.eval (ProbComp.uniform Bool)).bind fun μ =>
      (ProbComp.eval (S.encrypt pk (encodeVK vk) μ)).bind fun ct =>
      (ProbComp.eval (OTS.sign skOts ct)).bind fun σ =>
      (ProbComp.eval ((A.phase2 st1 ⟨vk, ct, σ⟩).run fun c' =>
        pure (if c' = ⟨vk, ct, σ⟩ then none
          else S.cca2Decrypt (OTS := OTS) encodeVK sk pk c'))).bind fun μ' =>
      PMF.pure (μ' == μ) := by
  simp only [cca2Game, cca2Encrypt, ProbComp.eval_bind, ProbComp.eval_pure]
  pmf_swap

private theorem advantage_game_game1_le [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) :
    Game.advantage (ProbComp.eval (S.cca2Game (OTS := OTS) encodeVK A))
        (ProbComp.eval (S.cca2Game1 (OTS := OTS) encodeVK A)) ≤
      Game.succProbability (S.cca2BadGame (OTS := OTS) encodeVK A) := by
  let jointReal := S.jointGame (OTS := OTS) encodeVK A
    (fun _ sk pk c' => S.cca2Decrypt (OTS := OTS) encodeVK sk pk c')
    (fun sk pk c c' => if c' = c then none else S.cca2Decrypt (OTS := OTS) encodeVK sk pk c')
  let jointSim := S.jointGame (OTS := OTS) encodeVK A
    (fun vk sk pk => simOracle S OTS encodeVK vk sk pk)
    (fun sk pk c => simOracle S OTS encodeVK c.vk sk pk)
  have hgood : ∀ y : Bool × Bool, y.2 ≠ true → jointSim y = jointReal y := fun y hy => by
    simp only [jointSim, jointReal, jointGame, PMF.bind_apply]
    refine tsum_congr fun ⟨vk, skOts⟩ => congrArg _ (tsum_congr fun ⟨pk, sk⟩ => congrArg _ ?_)
    have h1 := (ProbOracleComp.identicalUntilBad_latchHandler
      (fun c' => PMF.pure (S.cca2Decrypt (OTS := OTS) encodeVK sk pk c'))
      (fun c' => PMF.pure (simOracle S OTS encodeVK vk sk pk c'))
      (fun c' _ => isBadPhase1 OTS vk c')
      fun c' _ hc' => by rw [S.phase1_agree_of_not_bad encodeVK vk sk pk c' hc']).symm
    exact PMF.bind_apply_eq_of_good (bad := (· = true))
      (fun x hx => h1.run_apply (A.phase1 pk) false x.1 x.2 hx)
      (fun x hx y' hy' => S.jointPhase2_apply_eq_of_good encodeVK A vk skOts pk sk hx hy')
      (fun _ hx _ hy' => S.jointPhase2_absorb encodeVK A vk skOts pk _ hx hy')
      (fun _ hx _ hy' => S.jointPhase2_absorb encodeVK A vk skOts pk _ hx hy')
      y hy
  have hclose : CloseTo jointReal jointSim (jointSim.toOuterMeasure {y | y.2 = true}) :=
    (CloseTo.of_le_off_event {y : Bool × Bool | y.2 = true}
      fun y hy => le_of_eq (hgood y hy)).symm
  have hsndSim : jointSim.toOuterMeasure {y | y.2 = true} =
      S.cca2BadGame (OTS := OTS) encodeVK A true := by
    have hmap : jointSim.map Prod.snd = S.cca2BadGame (OTS := OTS) encodeVK A := by
      simp only [jointSim, jointGame, cca2BadGame, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨vk, skOts⟩ _ =>
        PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ =>
        PMF.bind_congr_on_support _ _ _ fun ⟨st1, b1⟩ _ =>
          S.jointPhase2_map_snd encodeVK A vk skOts pk _ st1 b1
    rw [← hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  have hcoe := Game.coe_advantage_map_le_of_closeTo hclose Prod.fst
  rw [jointGame_map_fst, jointGame_map_fst, ← S.eval_cca2Game_comm encodeVK A, hsndSim,
    ← Game.coe_succProbability_ennreal] at hcoe
  exact ENNReal.coe_le_coe.mp (by
    simpa only [cca2Game1, ProbComp.eval_bind, ProbComp.eval_pure] using hcoe)

private theorem eval_cca2BadGame_eq_forger [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    [Inhabited Sig] (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) :
    S.cca2BadGame (OTS := OTS) encodeVK A =
      ProbComp.eval (OTS.oneTimeSufCmaExperiment (S.cca2ToForger (OTS := OTS) encodeVK A)) := by
  rw [Signature.Scheme.oneTimeSufCmaExperiment, eval_forgeExperiment_eq]
  simp only [cca2BadGame, cca2ToForger, ProbOracleComp.runLogWith, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨vk, skOts⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  dsimp only
  let simO := simOracle S OTS encodeVK vk sk pk
  rw [← eval_runState_latchOracle_map simO (isBadPhase1 OTS vk) (A.phase1 pk), PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨st1, hit1⟩ hhit1 => ?_
  cases hit1 with
  | some pair =>
    rw [eval_runState_latchOracle] at hhit1
    obtain ⟨c, -, -, hhit⟩ := ProbOracleComp.exists_of_mem_support_runWith_firstHitHandler hhit1
    cases hbad : isBadPhase1 OTS vk c <;>
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq] at hhit
    subst hhit
    simp only [isBadPhase1, decide_eq_true_eq] at hbad
    simp [Function.comp_def, Option.isSome, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_pure, PMF.map, freshPair, hbad.2]
  | none =>
    simp only [Function.comp_def, Prod.map_apply, id_eq, Option.isSome, Bool.false_eq_true,
      ↓reduceIte,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
      StateT.run_bind, StateT.run_lift, ProbOracleComp.logOracle_run, Signer.oneTime_nil,
      Signer.ofSign_apply, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun μ _ =>
      PMF.bind_congr_on_support _ _ _ fun ct _ =>
      PMF.bind_congr_on_support _ _ _ fun σ _ => ?_
    let c : CHKCiphertext VK Ct Sig := ⟨vk, ct, σ⟩
    rw [← eval_runState_latchOracle_map simO (isBadPhase2 OTS c) (A.phase2 st1 c), PMF.map_comp]
    simp only [PMF.map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨_, hit2⟩ hhit2 => ?_
    cases hit2 with
    | some pair =>
      rw [eval_runState_latchOracle] at hhit2
      obtain ⟨c', -, -, hhit⟩ := ProbOracleComp.exists_of_mem_support_runWith_firstHitHandler hhit2
      cases hbad : isBadPhase2 OTS c c' <;>
        simp only [hbad, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq] at hhit
      subst hhit
      simp only [isBadPhase2, decide_eq_true_eq] at hbad
      obtain ⟨hvk, hv, hne⟩ := hbad
      have hpair : (c'.ct, c'.sig) ≠ (ct, σ) := fun heq => hne (by
        rcases c' with ⟨_, _, _⟩
        simp_all [c])
      simp [c, Option.isSome, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
        freshPair, hv, hpair]
    | none =>
      simp [Option.isSome, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
        freshPair]

private theorem run_simTagOracle [DecidableEq Tag] [DecidableEq VK]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (henc : Function.Injective encodeVK)
    (vk : VK) (sk : SK) (pk : PK) (c : CHKCiphertext VK Ct Sig) :
    (if c.vk = vk then pure none
      else if OTS.verify c.vk c.ct c.sig then ProbOracleComp.query (encodeVK c.vk, c.ct)
      else pure none : ProbOracleComp (fun _ : Tag × Ct => Option Bool) (Option Bool)).run
        (fun q => pure (S.restrictedDec sk pk (encodeVK vk) q)) =
      pure (simOracle S OTS encodeVK vk sk pk c) := by
  unfold simOracle restrictedDec
  by_cases hvk : c.vk = vk
  · simp [hvk]
  · by_cases hv : OTS.verify c.vk c.ct c.sig = true
    · simp [hvk, hv, henc.eq_iff]
    · simp [hvk, hv]

private theorem eval_cca2Game1 [DecidableEq Tag] [DecidableEq VK]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (henc : Function.Injective encodeVK)
    (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) :
    ProbComp.eval (S.cca2Game1 (OTS := OTS) encodeVK A) =
      ProbComp.eval (S.selTagGame (cca2ToSelTag (OTS := OTS) encodeVK A)) := by
  simp only [cca2Game1, selTagGame, cca2ToSelTag, ProbOracleComp.run_bind,
    ProbOracleComp.run_pure, ProbOracleComp.run_sample, ProbOracleComp.run_simulate,
    S.run_simTagOracle encodeVK henc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]

/-- Concrete intermediate step toward the Canetti–Halevi–Katz / Kiltz tag-based IND-CCA2 theorem
([CanettiHaleviKatz2004], Section 3, Theorem 1, pp. 7–8 in IACR ePrint 2003/182; [Kiltz2006],
Section 4.1, Theorem 4.1, p. 8 in the TCC 2006 full version; noted for lattice trapdoor encryption
in [MicciancioPeikert2012], Section 6.3, p. 34, IACR ePrint 2011/501); this concrete per-instance
step does not state the asymptotic cited theorem directly (see
`CslibFrontier.Crypto.Protocols.PKE.TagCHK.Word` for the certified word-level reductions
`wordCca2ToSelTag` / `wordCca2ToForger` and asymptotic headline `word_indcca2`, #5293, #13172). For
any two-phase bit-CCA2 adversary `A` and injective tag encoding `encodeVK`, the CHK IND-CCA2
advantage is at most the selective-tag CCA advantage of `cca2ToSelTag` plus the one-time strong
forging probability of `cca2ToForger`. -/
theorem cca2Advantage_le [DecidableEq Tag] [DecidableEq VK] [DecidableEq Ct]
    [DecidableEq Sig] [Inhabited Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (henc : Function.Injective encodeVK)
    (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) :
    S.cca2Advantage (OTS := OTS) encodeVK A ≤
      S.selTagAdvantage (cca2ToSelTag (OTS := OTS) encodeVK A) +
        (OTS.oneTimeSufCmaExperiment (S.cca2ToForger (OTS := OTS) encodeVK A)).succProbability := by
  have h1 := S.advantage_game_game1_le (OTS := OTS) encodeVK A
  rw [S.eval_cca2BadGame_eq_forger encodeVK A] at h1
  unfold cca2Advantage selTagAdvantage
  rw [← S.eval_cca2Game1 encodeVK henc]
  exact (Game.advantage_triangle _ (ProbComp.eval (S.cca2Game1 (OTS := OTS) encodeVK A)) _).trans
    ((add_le_add h1 le_rfl).trans_eq (add_comm _ _))

end TagPKE

end Cslib.Crypto.Protocols
