/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncNet
public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSig.PPT
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Tactic.EncLen

/-!
# Signature-based protocol, ports, and simulator for `fSyncSigWord` over `fSyncNet`

Defines the concrete `n`-party protocol `syncSigProtocol S n sender rounds` targeting the
synchronous multi-signer ideal-PKI functionality `fSyncSigWord n sender rounds` (and
`fsyncSig n sender rounds (List Bool)`) from a stateless `WordSignatureScheme` `S` and the
signature-free synchronous channel and round-`0` key-registration functionality
`fSyncNet n rounds (SyncSignedChain n)` (`#1212`), together with total binary `WordPort`
presentations, the straight-line lazy-signing simulator `syncSigSim`, exact single-activation
equations for `syncSigProtocol`, and basic chain-verification and prefix-lookup lemmas.

Potential-padded state codecs, per-step length bounds, and polynomial-time transition helpers live
in `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/StateCodec.lean`; uniform strict-PPT
certificates for `syncSigProtocol`, `syncSigSim`, and `compSim` live in
`CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/Certificates.lean`. This module defines
the protocol, simulator, and single-step specification only: the EUF-CMA forger reduction
machine and strict oracle-PPT certificate live in
`CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/ForgerCertificate.lean`, lazy-to-eager
simulation equivalence lives in
`CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/LazySim.lean`, identical-until-bad
coupling lives in `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/Simulation.lean`, and
the EUF-CMA advantage bounds and `Computational.EmulatesOn` theorems live in
`CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/Realize.lean`. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed.

## Protocol, corruption, and PKI model

* **Value-level signed chains (`SyncSignedChain`).** A wire packet carries `msg : List Bool` and
  an ordered list `entries : List (SyncSignedEntry n)` of `(signer, sig)` pairs.
  `SyncSignedChain.verify` checks `head? = some sender`, `Nodup`, `length = r + 1`, and
  `S.verify pk msg sig = true` against the registered directory `pks : Fin n → Option (List Bool)`
  (rejecting unregistered signers `pks p = none`), without inspecting `C` or any ledger.
* **Honest key generation and inter-party isolation (`syncSigHybrid`).** At initialization, each
  honest party `i ∉ C` independently samples `(pk_i, sk_i) ← S.keyGen κ`; corrupted parties `i ∈ C`
  receive the dummy placeholder `⟨[], []⟩` and are never run by `syncSigHybrid` (their outer party
  port returns `none`, matching `DolevStrong.dsHybrid`). Each honest activation of party `i` reads
  only `keys i` and queries `fSyncNet` only at party index `i`; `keys` is immutable after `init`.
* **Rushing, rogue-key-capable PKI.** The adversary may call `SyncSigNetQ.publishKey i` to make an
  honest party `i ∉ C` register its key pk_i in round `0` before `i` receives its round-`0`
  input, inspect registered keys via `SyncNetBackQ.inspectKey`, and register arbitrary
  `pk_j : List Bool` for any corrupted `j ∈ C` (including copying an honest key) via `fSyncNet`'s
  routed party port during round `0`. Each honest party also registers pk_i on its accepted
  round-`0` `sendRound`, so `fSyncNet`'s round-`0` barrier guarantees every honest key is
  registered before round `1`.
* **Straight-line lazy-signing simulator (`syncSigSim`).** `syncSigSim` samples independent real
  key pairs for honest parties and tracks a shadow `SyncNetState`. Because `fSyncSigWord` does not
  activate the simulator on honest `sendRound`, `syncSigSim` signs an honest party's round-`r`
  outbox lazily on the first `inspectParty i` (or on `advanceRound`) and caches the result. Raw
  adversary injections are buffered locally; on a successful `advanceRound`, `syncSigSim` forwards
  every injection passing `SyncSignedChain.verify` to `fSyncSigWord`'s `inject` backdoor before
  advancing `fSyncSigWord`.
* **No `of_finite` / `Decoder.finite` on payloads, keys, or signatures.** All wire ports use
  `Decoder.bits`, `Decoder.nat`, `Decoder.list`, `Decoder.finFn`, `sortedFinsetDecoder`, and
  `WordPort.finDecoder n` for fixed `n ≥ 1`. All definitions in this module are computable.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncSignedEntry`, `Cslib.Crypto.Protocols.UC.SyncSignedChain`,
  `Cslib.Crypto.Protocols.UC.SyncSignedChain.toChain`,
  `Cslib.Crypto.Protocols.UC.SyncSignedChain.verify`: concrete value-level signed chains and
  directory-based verification.
* `Cslib.Crypto.Protocols.UC.SyncSigKeyPair`, `Cslib.Crypto.Protocols.UC.encSyncSignedEntry`,
  `Cslib.Crypto.Protocols.UC.encSyncSignedChain`, `Cslib.Crypto.Protocols.UC.encSignedChainSet`,
  `Cslib.Crypto.Protocols.UC.syncNetInPort`, `Cslib.Crypto.Protocols.UC.syncNetBackPort`,
  `Cslib.Crypto.Protocols.UC.syncSigProtoNetPort`, `Cslib.Crypto.Protocols.UC.syncSigFullNetPort`,
  `Cslib.Crypto.Protocols.UC.syncSigRealNetPort`,
  `Cslib.Crypto.Protocols.UC.SyncSigExecSpec`: binary encodings, total word ports, and query spec.
* `Cslib.Crypto.Protocols.UC.syncSigHybrid`, `Cslib.Crypto.Protocols.UC.syncSigProtocol`,
  `Cslib.Crypto.Protocols.UC.syncSigProtocolStep`: the `fSyncNet`-hybrid protocol, its composition
  with `fSyncNet`, and its closed single-activation step.
* `Cslib.Crypto.Protocols.UC.SyncSigSimState`, `Cslib.Crypto.Protocols.UC.SyncSigPartyView`,
  `Cslib.Crypto.Protocols.UC.syncSigSim`: the straight-line dummy-adversary simulator targeting
  `fSyncSigWord` / `fsyncSig`.

## Main results

* `Cslib.Crypto.Protocols.UC.syncSigProtocol_init_eq`,
  `Cslib.Crypto.Protocols.UC.syncSigProtocol_handle_eq`: exact unfolding of `syncSigProtocol` over
  `fSyncNet` into `sampleHonestKeys` and `syncSigProtocolStep`.
* `Cslib.Crypto.Protocols.UC.SyncSignedChain.verify_iff`,
  `Cslib.Crypto.Protocols.UC.SyncSignedChain.verify_mono`: propositional specification and
  directory-extension monotonicity of `SyncSignedChain.verify`.
* `Cslib.Crypto.Protocols.UC.pickPrefixChain?_spec`: `pickPrefixChain?` returns a verified prefix
  chain whenever the stripped prefix is present.
* `Cslib.Crypto.Protocols.UC.signRoundBatch_empty`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_sampleHonestKeys`,
  `Cslib.Crypto.Protocols.UC.isCostBounded_pollSyncSigParties`: empty-batch signing and
  key-sampling / party-polling query and cost bounds.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4 (pp. 661–663): synchronous authenticated signature-chain model.
* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  Sections 2.2–2.3: UC signatures from EUF-CMA (background context; original formulation here).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC hybrid protocols.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Concrete signed chains, key pairs, and wire encodings -/

/-- One `(signer, sig)` entry of a value-level signed chain. -/
structure SyncSignedEntry (n : ℕ) : Type where
  /-- Claimed signer identity. -/
  signer : Fin n
  /-- Candidate signature bit string on the enclosing chain's `msg`. -/
  sig : List Bool
  deriving DecidableEq, Repr

/-- A concrete value-level signed chain transmitted over `fSyncNet`: a `List Bool` payload paired
with an ordered list of `(signer, sig)` entries (`sender` at the head, cosigners appended). -/
structure SyncSignedChain (n : ℕ) : Type where
  /-- Broadcast message payload. -/
  msg : List Bool
  /-- Ordered signer-and-signature entries. -/
  entries : List (SyncSignedEntry n)
  deriving DecidableEq, Repr

/-- A public/secret key pair of a `WordSignatureScheme`. -/
structure SyncSigKeyPair : Type where
  /-- Public verification key. -/
  pk : List Bool
  /-- Secret signing key. -/
  sk : List Bool
  deriving DecidableEq, Repr

/-- Strip signatures from a concrete signed chain to recover its `SyncSigChain`. -/
@[expose] def SyncSignedChain.toChain {n : ℕ} (sc : SyncSignedChain n) :
    SyncSigChain n (List Bool) :=
  { msg := sc.msg, signers := sc.entries.map SyncSignedEntry.signer }

/-- Verify a concrete signed chain at 0-indexed round `r` against the registered public-key
directory `pks`. Independent of the corruption set and of any signing ledger. -/
@[expose] def SyncSignedChain.verify {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (pks : Fin n → Option (List Bool)) (r : ℕ) (sc : SyncSignedChain n) : Bool :=
  let signers := sc.entries.map SyncSignedEntry.signer
  decide (signers.head? = some sender) &&
    decide signers.Nodup &&
    decide (signers.length = r + 1) &&
    sc.entries.all fun e =>
      (pks e.signer).elim false fun pk => S.verify pk sc.msg e.sig

/-- Bijective equivalence between `SyncSignedEntry n` and `Fin n × List Bool`. -/
@[expose] def syncSignedEntryEquiv (n : ℕ) : SyncSignedEntry n ≃ Fin n × List Bool :=
  port_equiv% (SyncSignedEntry n ≃ Fin n × List Bool)
    | ⟨signer, sig⟩ <=> (signer, sig)

/-- Framed binary encoding of `SyncSignedEntry n`: framed `encFinEnum (Fin n)` signer followed by
unframed `encBits` signature. -/
@[expose] def encSyncSignedEntry (n : ℕ) : SyncSignedEntry n ↪ List Bool :=
  (syncSignedEntryEquiv n).toEmbedding.trans (encProd (encFinEnum (Fin n)) encBits)

/-- Total polynomial-time decoder for `encSyncSignedEntry n`. -/
@[expose] def syncSignedEntryDecoder (n : ℕ) [NeZero n] : Decoder (encSyncSignedEntry n) :=
  ((WordPort.finDecoder n).pair Decoder.bits).mapEquiv (syncSignedEntryEquiv n)

/-- Bijective equivalence between `SyncSignedChain n` and `List Bool × List (SyncSignedEntry n)`. -/
@[expose] def syncSignedChainEquiv (n : ℕ) :
    SyncSignedChain n ≃ List Bool × List (SyncSignedEntry n) :=
  port_equiv% (SyncSignedChain n ≃ List Bool × List (SyncSignedEntry n))
    | ⟨msg, entries⟩ <=> (msg, entries)

/-- Framed binary encoding of `SyncSignedChain n`: framed `encBits` payload followed by framed
entry list `encList (encSyncSignedEntry n)`. -/
@[expose] def encSyncSignedChain (n : ℕ) : SyncSignedChain n ↪ List Bool :=
  (syncSignedChainEquiv n).toEmbedding.trans (encProd encBits (encList (encSyncSignedEntry n)))

/-- Total polynomial-time decoder for `encSyncSignedChain n`. -/
@[expose] def syncSignedChainDecoder (n : ℕ) [NeZero n] : Decoder (encSyncSignedChain n) :=
  (Decoder.bits.pair (Decoder.list (syncSignedEntryDecoder n))).mapEquiv (syncSignedChainEquiv n)

/-- Canonical sorted-set binary encoding of `Finset (SyncSignedChain n)`. -/
abbrev encSignedChainSet (n : ℕ) : Finset (SyncSignedChain n) ↪ List Bool :=
  encSortedFinset (encSyncSignedChain n)

/-- Framed binary encoding and total decoder for `SyncSigKeyPair` (framed `pk`, then raw `sk`). -/
dec_structure encSyncSigKeyPair syncSigKeyPairDecoder : SyncSigKeyPair where
  pk : Decoder.bits,
  sk : Decoder.bits

/-- Exact encoded bit length of `encSyncSignedEntry n e`. -/
theorem length_encSyncSignedEntry {n : ℕ} (e : SyncSignedEntry n) :
    (encSyncSignedEntry n e).length = 2 * e.signer.val + e.sig.length + 1 := by
  change (encProd (encFinEnum (Fin n)) encBits (e.signer, e.sig)).length = _
  rw [length_encProd, encFinEnum_fin_apply, encUnary_apply, List.length_replicate, encBits_apply]
  dsimp only
  omega

/-- Exact encoded bit length of `encSyncSignedChain n sc`. -/
theorem length_encSyncSignedChain {n : ℕ} (sc : SyncSignedChain n) :
    (encSyncSignedChain n sc).length =
      2 * sc.msg.length + (encList (encSyncSignedEntry n) sc.entries).length + 1 := by
  change (encProd encBits (encList (encSyncSignedEntry n)) (sc.msg, sc.entries)).length = _
  enc_len

/-! ### Protocol network interface and binary word ports -/

/-- Outer network query of `syncSigHybrid`: prompt honest party `i` to register its public key in
`fSyncNet` during round `0` (before `i` need receive its round-`0` input). -/
inductive SyncSigNetQ (n : ℕ) : Type
  | publishKey (i : Fin n)
  deriving DecidableEq, Repr

/-- Outer network reply of `syncSigHybrid`. -/
inductive SyncSigNetR : Type
  | ack
  deriving DecidableEq, Repr

/-- Full network query type of `syncSigProtocol`: `SyncSigNetQ n` beside the statically routed
network port of `fSyncNet n rounds (SyncSignedChain n)`. -/
abbrev SyncSigFullNetQ (n : ℕ) : Type :=
  SyncSigNetQ n ⊕ RoutedNetQ n (SyncNetIn (SyncSignedChain n)) (SyncNetBackQ n (SyncSignedChain n))

/-- Full network reply type of `syncSigProtocol`. -/
abbrev SyncSigFullNetR (n : ℕ) : Type :=
  SyncSigNetR ⊕ RoutedNetR (SyncNetOut n (SyncSignedChain n)) (SyncNetBackR (SyncSignedChain n))

/-- Statically routed network query type of `syncSigProtocol`. -/
abbrev SyncSigRealQ (n : ℕ) : Type :=
  RoutedNetQ n (SyncSigIn n (List Bool)) (SyncSigFullNetQ n)

/-- Statically routed network reply type of `syncSigProtocol`. -/
abbrev SyncSigRealR (n : ℕ) : Type :=
  RoutedNetR (SyncSigOut n (List Bool)) (SyncSigFullNetR n)

/-- Statically routed network query type of `fSyncSigWord` / `fsyncSig`. -/
abbrev SyncSigIdealQ (n : ℕ) : Type :=
  RoutedNetQ n (SyncSigIn n (List Bool)) (SyncSigBackQ n (List Bool))

/-- Statically routed network reply type of `fSyncSigWord` / `fsyncSig`. -/
abbrev SyncSigIdealR (n : ℕ) : Type :=
  RoutedNetR (SyncSigOut n (List Bool)) (SyncSigBackR n (List Bool))

/-- Environment-facing query specification of `syncSigProtocol` behind `corruptRouter`. -/
abbrev SyncSigExecSpec (n : ℕ) :
    (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigRealQ n → Type :=
  execSpec n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
    (SyncSigRealQ n) (SyncSigRealR n)

/-- Equivalence presenting `SyncNetIn (SyncSignedChain n)` as an optional sum. -/
@[expose] def syncNetInEquiv (n : ℕ) :
    SyncNetIn (SyncSignedChain n) ≃
      Option (List Bool ⊕ (ℕ × Finset (SyncSignedChain n))) :=
  port_equiv% (SyncNetIn (SyncSignedChain n) ≃
      Option (List Bool ⊕ (ℕ × Finset (SyncSignedChain n))))
    | .readInbox <=> none
    | .registerKey pk <=> some (.inl pk)
    | .sendRound r pkts <=> some (.inr (r, pkts))

/-- Equivalence presenting `SyncNetOut n (SyncSignedChain n)` as an optional tuple. -/
@[expose] def syncNetOutEquiv (n : ℕ) :
    SyncNetOut n (SyncSignedChain n) ≃
      Option (ℕ × Bool × (Fin n → Option (List Bool)) × Finset (SyncSignedChain n)) :=
  port_equiv% (SyncNetOut n (SyncSignedChain n) ≃
      Option (ℕ × Bool × (Fin n → Option (List Bool)) × Finset (SyncSignedChain n)))
    | .ack <=> none
    | .inbox r rdy pks pkts <=> some (r, rdy, pks, pkts)

/-- Equivalence presenting `SyncNetBackQ n (SyncSignedChain n)` as an optional sum. -/
@[expose] def syncNetBackQEquiv (n : ℕ) :
    SyncNetBackQ n (SyncSignedChain n) ≃
      Option (Fin n ⊕ (Fin n ⊕ (Fin n × SyncSignedChain n))) :=
  port_equiv% (SyncNetBackQ n (SyncSignedChain n) ≃
      Option (Fin n ⊕ (Fin n ⊕ (Fin n × SyncSignedChain n))))
    | .advanceRound <=> none
    | .inspectKey i <=> some (.inl i)
    | .inspectParty i <=> some (.inr (.inl i))
    | .inject j pkt <=> some (.inr (.inr (j, pkt)))

/-- Equivalence presenting `SyncNetBackR (SyncSignedChain n)` as a right-nested sum. -/
@[expose] def syncNetBackREquiv (n : ℕ) :
    SyncNetBackR (SyncSignedChain n) ≃
      Option (List Bool) ⊕ ((ℕ × Bool × Finset (SyncSignedChain n)) ⊕ (Bool ⊕ Bool)) :=
  port_equiv% (SyncNetBackR (SyncSignedChain n) ≃
      Option (List Bool) ⊕ ((ℕ × Bool × Finset (SyncSignedChain n)) ⊕ (Bool ⊕ Bool)))
    | .key pk <=> .inl pk
    | .partyView r rdy outbox <=> .inr (.inl (r, rdy, outbox))
    | .injected ok <=> .inr (.inr (.inl ok))
    | .advanced ok <=> .inr (.inr (.inr ok))

/-- Equivalence between `SyncSigNetQ n` and `Fin n`. -/
@[expose] def syncSigNetQEquiv (n : ℕ) : SyncSigNetQ n ≃ Fin n :=
  port_equiv% (SyncSigNetQ n ≃ Fin n)
    | .publishKey i <=> i

/-- Equivalence between `SyncSigNetR` and `Unit`. -/
@[expose] def syncSigNetREquiv : SyncSigNetR ≃ Unit :=
  port_equiv% (SyncSigNetR ≃ Unit)
    | .ack <=> ()

/-- Total binary per-party word port for `fSyncNet n rounds (SyncSignedChain n)` (binary `encNat`
rounds, `encFinFn` key directory, canonical `encSignedChainSet` packet sets). -/
@[expose] def syncNetInPort (n : ℕ) [NeZero n] :
    WordPort (SyncNetIn (SyncSignedChain n)) (SyncNetOut n (SyncSignedChain n)) :=
  let dSet := sortedFinsetDecoder (syncSignedChainDecoder n)
  let dQ := Decoder.option (Decoder.bits.sum (Decoder.nat.pair dSet))
  let dR := Decoder.option
    (Decoder.nat.pair (Decoder.bool.pair
      ((Decoder.finFn n (Decoder.option Decoder.bits)).pair dSet)))
  WordPort.ofEquiv (syncNetInEquiv n) dQ (syncNetOutEquiv n) dR

/-- Total binary `n`-party word port for `fSyncNet n rounds (SyncSignedChain n)`. -/
abbrev syncNetPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × SyncNetIn (SyncSignedChain n))
      (Option (SyncNetOut n (SyncSignedChain n))) :=
  WordPort.party (syncNetInPort n)

/-- Total binary backdoor word port for `fSyncNet n rounds (SyncSignedChain n)`. -/
@[expose] def syncNetBackPort (n : ℕ) [NeZero n] :
    WordPort (SyncNetBackQ n (SyncSignedChain n)) (SyncNetBackR (SyncSignedChain n)) :=
  let dFin := WordPort.finDecoder n
  let dSet := sortedFinsetDecoder (syncSignedChainDecoder n)
  let dQ := Decoder.option (dFin.sum (dFin.sum (dFin.pair (syncSignedChainDecoder n))))
  let dR := (Decoder.option Decoder.bits).sum
    ((Decoder.nat.pair (Decoder.bool.pair dSet)).sum (Decoder.bool.sum Decoder.bool))
  WordPort.ofEquiv (syncNetBackQEquiv n) dQ (syncNetBackREquiv n) dR

/-- Total binary outer-network word port for `syncSigHybrid`. -/
@[expose] def syncSigProtoNetPort (n : ℕ) [NeZero n] : WordPort (SyncSigNetQ n) SyncSigNetR :=
  WordPort.ofEquiv (syncSigNetQEquiv n) (WordPort.finDecoder n) syncSigNetREquiv Decoder.unit

/-- Total binary full-network word port for `syncSigProtocol`. -/
abbrev syncSigFullNetPort (n : ℕ) [NeZero n] :
    WordPort (SyncSigFullNetQ n) (SyncSigFullNetR n) :=
  WordPort.sum (syncSigProtoNetPort n) (WordPort.sum (syncNetPartyPort n) (syncNetBackPort n))

/-- Total binary statically routed network word port for `syncSigProtocol`. -/
abbrev syncSigRealNetPort (n : ℕ) [NeZero n] :
    WordPort (SyncSigRealQ n) (SyncSigRealR n) :=
  WordPort.sum (syncSigPartyPort n) (syncSigFullNetPort n)

/-! ### Inbox verification and batch signing -/

/-- Filter a party's previous-round raw packet inbox to packets passing `SyncSignedChain.verify` at
round `curR - 1` (empty in round `0`). -/
@[expose] def verifiedInbox {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (pks : Fin n → Option (List Bool)) (curR : ℕ)
    (prevPkts : Finset (SyncSignedChain n)) : Finset (SyncSignedChain n) :=
  if curR = 0 then ∅ else prevPkts.filter fun sc => sc.verify S sender pks (curR - 1) = true

/-- Honest provenance check parameterized directly by the current round and stripped previous-round
inbox (matches `SyncSigWordState.canSendChain`). -/
@[expose] def canSendFrom {n : ℕ} (sender i : Fin n) (curR : ℕ)
    (prev : Finset (SyncSigChain n (List Bool))) (ch : SyncSigChain n (List Bool)) : Bool :=
  if curR = 0 then
    decide (i = sender ∧ ch.signers = [sender])
  else
    decide (ch.signers.getLast? = some i ∧ i ∉ ch.signers.dropLast ∧
      { msg := ch.msg, signers := ch.signers.dropLast } ∈ prev)

/-- Canonical first verified signed chain in `verPrev` (sorted by `encSyncSignedChain n`) whose
stripped chain equals `{ msg := ch.msg, signers := ch.signers.dropLast }`. -/
@[expose] def pickPrefixChain? {n : ℕ} (verPrev : Finset (SyncSignedChain n))
    (ch : SyncSigChain n (List Bool)) : Option (SyncSignedChain n) :=
  (sortedFinsetList (encSyncSignedChain n) verPrev).find? fun sc =>
    sc.toChain == { msg := ch.msg, signers := ch.signers.dropLast }

/-- Prefix entries selected by `pickPrefixChain?` (empty when absent). -/
@[expose] def pickPrefixEntries {n : ℕ} (verPrev : Finset (SyncSignedChain n))
    (ch : SyncSigChain n (List Bool)) : List (SyncSignedEntry n) :=
  (pickPrefixChain? verPrev ch).elim [] SyncSignedChain.entries

/-- Subset of `chains` passing `canSendFrom` against the verified previous-round inbox. -/
@[expose] def validSendChains {n : ℕ} (S : WordSignatureScheme) (sender i : Fin n) (curR : ℕ)
    (pks : Fin n → Option (List Bool)) (prevPkts : Finset (SyncSignedChain n))
    (chains : Finset (SyncSigChain n (List Bool))) : Finset (SyncSigChain n (List Bool)) :=
  let prev := (verifiedInbox S sender pks curR prevPkts).image SyncSignedChain.toChain
  chains.filter fun ch => canSendFrom sender i curR prev ch = true

/-- Canonical sorted listing of `validSendChains`. -/
@[expose] def validSendList {n : ℕ} (S : WordSignatureScheme) (sender i : Fin n) (curR : ℕ)
    (pks : Fin n → Option (List Bool)) (prevPkts : Finset (SyncSignedChain n))
    (chains : Finset (SyncSigChain n (List Bool))) : List (SyncSigChain n (List Bool)) :=
  sortedFinsetList (encSyncSigChain n) (validSendChains S sender i curR pks prevPkts chains)

/-- Attach a freshly generated signature `sig` from party `i` to the canonical verified prefix of
`ch` (empty prefix in round `0`). -/
@[expose] def extendSignedChain {n : ℕ} (i : Fin n) (curR : ℕ)
    (verPrev : Finset (SyncSignedChain n)) (ch : SyncSigChain n (List Bool))
    (sig : List Bool) : SyncSignedChain n :=
  { msg := ch.msg
    entries := (if curR = 0 then [] else pickPrefixEntries verPrev ch) ++ [⟨i, sig⟩] }

/-- Assemble a `Finset` of signed chains by zipping `items` with their signatures `sigs`. -/
@[expose] def assembleSignedBatch {n : ℕ} (i : Fin n) (curR : ℕ)
    (verPrev : Finset (SyncSignedChain n)) (items : List (SyncSigChain n (List Bool)))
    (sigs : List (List Bool)) : Finset (SyncSignedChain n) :=
  ((items.zip sigs).map fun p => extendSignedChain i curR verPrev p.1 p.2).toFinset

/-- Sign every chain in `validSendList` using a monadic message signer `sign` and assemble the
resulting signed-chain set. -/
@[expose] def signRoundBatchM {m : Type → Type} [Monad m] {n : ℕ}
    (S : WordSignatureScheme) (sender i : Fin n) (sign : List Bool → m (List Bool))
    (curR : ℕ) (pks : Fin n → Option (List Bool)) (prevPkts : Finset (SyncSignedChain n))
    (chains : Finset (SyncSigChain n (List Bool))) : m (Finset (SyncSignedChain n)) :=
  let verPrev := verifiedInbox S sender pks curR prevPkts
  let items := validSendList S sender i curR pks prevPkts chains
  assembleSignedBatch i curR verPrev items <$> (items.map SyncSigChain.msg).mapM sign

/-- Sign a round batch locally with secret key `sk` via `S.sign sk`. -/
abbrev signRoundBatch {n : ℕ} (S : WordSignatureScheme) (sender i : Fin n) (sk : List Bool)
    (curR : ℕ) (pks : Fin n → Option (List Bool)) (prevPkts : Finset (SyncSignedChain n))
    (chains : Finset (SyncSigChain n (List Bool))) : ProbComp (Finset (SyncSignedChain n)) :=
  signRoundBatchM S sender i (S.sign sk) curR pks prevPkts chains

/-- Sample independent `S.keyGen κ` key pairs for honest parties `i ∉ C` and dummy `⟨[], []⟩`
placeholders for corrupted parties `i ∈ C` (which choose their own keys via `fSyncNet`). -/
@[expose] def sampleHonestKeys (S : WordSignatureScheme) (n κ : ℕ) (C : Finset (Fin n)) :
    ProbComp (Fin n → SyncSigKeyPair) :=
  OracleComp.pi fun i =>
    if i ∈ C then pure ⟨[], []⟩ else (fun p => (⟨p.1, p.2⟩ : SyncSigKeyPair)) <$> S.keyGen κ

/-! ### The `fSyncNet`-hybrid protocol and composed protocol -/

/-- The `fSyncNet`-hybrid protocol implementing the `SyncSigIn`/`SyncSigOut` interface from a
`WordSignatureScheme` `S`. Honest party `i` reads only `keys i` and queries `fSyncNet` only at `i`;
corrupted parties' outer party-port inputs return `none` without invoking `fSyncNet`. -/
@[expose] def syncSigHybrid (S : WordSignatureScheme) (n : ℕ) (sender : Fin n) (rounds : ℕ) :
    HybridProtocol n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigNetQ n) SyncSigNetR
      (SyncNetIn (SyncSignedChain n)) (SyncNetOut n (SyncSignedChain n)) := fun κ C => {
  State := Fin n → SyncSigKeyPair
  init := sampleHonestKeys S n κ C
  handle
    | .inl (i, x) => fun keys =>
      if i ∈ C then pure (none, keys)
      else match x with
        | .readInbox => do
          let r ← ProbOracleComp.query
            (spec := partySpec n (SyncNetIn (SyncSignedChain n)) (SyncNetOut n (SyncSignedChain n)))
            (i, .readInbox)
          match r with
          | some (.inbox curR _ pks pkts) =>
            let out := (verifiedInbox S sender pks curR pkts).image SyncSignedChain.toChain
            return (some (.inbox curR out), keys)
          | _ => return (none, keys)
        | .sendRound r chains => do
          let resp ← ProbOracleComp.query
            (spec := partySpec n (SyncNetIn (SyncSignedChain n)) (SyncNetOut n (SyncSignedChain n)))
            (i, .readInbox)
          match resp with
          | some (.inbox curR rdy pks pkts) =>
            if r = curR ∧ curR < rounds ∧ rdy = false then do
              let _ ← ProbOracleComp.query
                (spec := partySpec n (SyncNetIn (SyncSignedChain n))
                  (SyncNetOut n (SyncSignedChain n)))
                (i, .registerKey (keys i).pk)
              let signedPkts ← ProbOracleComp.sample
                (signRoundBatch S sender i (keys i).sk curR pks pkts chains)
              let _ ← ProbOracleComp.query
                (spec := partySpec n (SyncNetIn (SyncSignedChain n))
                  (SyncNetOut n (SyncSignedChain n)))
                (i, .sendRound r signedPkts)
              return (some .ack, keys)
            else return (some .ack, keys)
          | _ => return (some .ack, keys)
    | .inr (.publishKey i) => fun keys =>
      if i ∈ C then pure (.ack, keys)
      else do
        let _ ← ProbOracleComp.query
          (spec := partySpec n (SyncNetIn (SyncSignedChain n)) (SyncNetOut n (SyncSignedChain n)))
          (i, .registerKey (keys i).pk)
        return (.ack, keys) }

/-- The concrete signature-based synchronous chain protocol: `syncSigHybrid` composed with the
signature-free synchronous channel and round-`0` PKI `fSyncNet n rounds (SyncSignedChain n)`. -/
@[expose] def syncSigProtocol (S : WordSignatureScheme) (n : ℕ) (sender : Fin n) (rounds : ℕ) :
    Protocol n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) :=
  compose (syncSigHybrid S n sender rounds) (fSyncNet n rounds (SyncSignedChain n)).toProtocol

/-- Joint state of `syncSigProtocol S n sender rounds`. -/
abbrev SyncSigProtoState (n : ℕ) : Type :=
  (Fin n → SyncSigKeyPair) × SyncNetState n (SyncSignedChain n)

/-- Single-activation closed probabilistic step of `syncSigProtocol S n sender rounds`. -/
@[expose] def syncSigProtocolStep {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n))
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigFullNetQ n) (st : SyncSigProtoState n) :
    ProbComp (protocolSpec n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigFullNetQ n) (SyncSigFullNetR n) q × SyncSigProtoState n) :=
  match q with
  | .inl (i, x) =>
    if i ∈ C then pure (none, st)
    else match x with
      | .readInbox =>
        let prev := if st.2.currentRound = 0 then ∅ else st.2.prevInbox i
        let out := (verifiedInbox S sender st.2.pks st.2.currentRound prev).image
          SyncSignedChain.toChain
        pure (some (.inbox st.2.currentRound out), st)
      | .sendRound r chains =>
        if r = st.2.currentRound ∧ st.2.currentRound < rounds ∧ st.2.ready i = false then
          let prev := if st.2.currentRound = 0 then ∅ else st.2.prevInbox i
          let net₁ := st.2.registerKey i (st.1 i).pk
          (fun pkts => (some .ack, (st.1, (net₁.onInput rounds i (.sendRound r pkts)).2))) <$>
            signRoundBatch S sender i (st.1 i).sk st.2.currentRound st.2.pks prev chains
        else pure (some .ack, st)
  | .inr (.inl (.publishKey i)) =>
    if i ∈ C then pure (.inl .ack, st)
    else pure (.inl .ack, (st.1, st.2.registerKey i (st.1 i).pk))
  | .inr (.inr subQ) =>
    let res := routedPure C (SyncNetState.onInput rounds) (SyncNetState.onBackdoor rounds) subQ st.2
    pure (.inr res.1, (st.1, res.2))

/-- Exact initialization equation for `syncSigProtocol`. -/
theorem syncSigProtocol_init_eq {n : ℕ} (S : WordSignatureScheme) (sender : Fin n) (rounds κ : ℕ)
    (C : Finset (Fin n)) :
    (syncSigProtocol S n sender rounds κ C).init =
      (fun keys => ((keys, { corrupt := C }) : SyncSigProtoState n)) <$>
        sampleHonestKeys S n κ C := by
  simp only [syncSigProtocol, compose, Machine.comp, hybridWrap, syncSigHybrid, corruptRouter,
    IdealFunctionality.toProtocol, fSyncNet, pure_bind, bind_pure_comp]

/-- Exact single-activation equation for `syncSigProtocol`, unfolding `compose` over `fSyncNet` into
a single `ProbOracleComp.sample` of `syncSigProtocolStep`. -/
theorem syncSigProtocol_handle_eq {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (rounds κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × SyncSigIn n (List Bool)) ⊕ SyncSigFullNetQ n) (st : SyncSigProtoState n) :
    ((syncSigProtocol S n sender rounds κ C).handle q).run st =
      ProbOracleComp.sample (syncSigProtocolStep S sender rounds C q st) := by
  rcases st with ⟨keys, net⟩
  let M := syncSigHybrid S n sender rounds κ C
  let F := fSyncNet n rounds (SyncSignedChain n)
  let P := corruptRouter C (F.toProtocol κ C)
  let sN : P.State := net
  have hqp {i : Fin n} (hi : i ∉ C) (x : SyncNetIn (SyncSignedChain n)) (s : P.State) :
      P.runFrom (liftParty (ProbOracleComp.query (spec := partySpec n _ _) (i, x))) s =
        pure ((SyncNetState.onInput rounds i x s).1, (SyncNetState.onInput rounds i x s).2) :=
    (congrArg (P.runFrom · s) (liftParty_query i x)).trans
      (runFrom_corruptRouter_toProtocol_queryParty_pure F κ C hi x s _ rfl)
  rcases q with ⟨i, x⟩ | ⟨⟨i⟩⟩ | subQ
  · let step := syncSigProtocolStep S sender rounds C (.inl (i, x)) (keys, net)
    have hrun : P.runFrom (liftParty ((M.handle (.inl (i, x))).run keys)) sN =
        (fun y => ((y.1, y.2.1), y.2.2)) <$> ProbOracleComp.sample step := by
      dsimp only [M, syncSigHybrid, StateT.run, step, syncSigProtocolStep]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        rfl
      · simp only [hi, ↓reduceIte]
        cases x with
        | readInbox => exact (runFrom_liftParty_bind_of_pure P _ (hqp hi .readInbox sN)).trans rfl
        | sendRound r chains =>
          refine (runFrom_liftParty_bind_of_pure P _ (hqp hi .readInbox sN)).trans ?_
          dsimp only [SyncNetState.onInput, sN]
          by_cases hc : r = net.currentRound ∧ net.currentRound < rounds ∧ net.ready i = false
          · simp only [ite_eq_left hc]
            refine (runFrom_liftParty_bind_of_pure P _
              (hqp hi (.registerKey (keys i).pk) sN)).trans ?_
            let s₁ : P.State := net.registerKey i (keys i).pk
            rw [liftParty_bind, liftParty_sample]
            refine (Machine.runFrom_bind P _ _ s₁).trans ?_
            rw [Machine.runFrom_sample, bind_map_left, ProbOracleComp.sample_map, Functor.map_map,
              ← bind_pure_comp]
            refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun pkts => ?_)
            exact (runFrom_liftParty_bind_of_pure P _ (hqp hi (.sendRound r pkts) s₁)).trans rfl
          · simp only [hc, ↓reduceIte]
            rfl
    refine (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
      ((congrArg (P.runFrom · sN) (hybridWrap_handle_inl M (i, x) keys)).trans hrun)).trans ?_
    exact (Functor.map_map _ _ _).trans (id_map _)
  · refine (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
      ((congrArg (P.runFrom · sN) (hybridWrap_handle_inr_inl M (.publishKey i) keys)).trans
        (Machine.runFrom_map P _ _ sN))).trans ?_
    dsimp only [M, syncSigHybrid, StateT.run, syncSigProtocolStep]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      rfl
    · simp only [hi, ↓reduceIte]
      rw [runFrom_liftParty_bind_of_pure P _ (hqp hi (.registerKey (keys i).pk) sN)]
      rfl
  · have hq := (Machine.runFrom_query P (.inr subQ) sN).trans
      (F.corruptRouter_handle_inr_run_pure κ C (onIn := SyncNetState.onInput rounds)
        (onBack := SyncNetState.onBackdoor rounds) (fun _ _ _ => rfl) (fun _ _ => rfl) subQ net)
    have hmap := (congrArg (P.runFrom · sN) (hybridWrap_handle_inr_inr M subQ keys)).trans
      ((Machine.runFrom_map P _ _ sN).trans ((congrArg (Prod.map
        (fun a => ((Sum.inr a : SyncSigFullNetR n), keys)) _root_.id <$> ·) hq).trans
        (map_pure _ _)))
    exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·) hmap).trans
      ((map_pure _ _).trans (ProbOracleComp.sample_pure _).symm)

/-! ### Straight-line lazy-signing simulator -/

/-- Private state of `syncSigSim`: simulated honest key pairs and a shadow `SyncNetState` caching
already-materialized honest signed outboxes, registered keys, and raw adversary injections. -/
structure SyncSigSimState (n : ℕ) : Type where
  /-- Simulated key pairs for honest parties (`⟨[], []⟩` for corrupted parties). -/
  keys : Fin n → SyncSigKeyPair
  /-- Shadow `fSyncNet` state. -/
  net : SyncNetState n (SyncSignedChain n)

/-- Readiness flag and stripped outbox extracted from an `fSyncSigWord` `inspectParty` reply. -/
structure SyncSigPartyView (n : ℕ) : Type where
  /-- Whether the inspected party has submitted its current-round batch. -/
  ready : Bool
  /-- Stripped current-round outbox reported by `fSyncSigWord`. -/
  outbox : Finset (SyncSigChain n (List Bool))
  deriving DecidableEq

/-- Extract a `SyncSigPartyView` from a routed `fSyncSigWord` reply (defaulting to
`⟨false, ∅⟩`). -/
@[expose] def extractSyncSigPartyView {n : ℕ} : SyncSigIdealR n → SyncSigPartyView n
  | .inr (.partyView _ rdy outbox) => ⟨rdy, outbox⟩
  | _ => ⟨false, ∅⟩

/-- Reconstructed public-key directory combining the simulator's shadow `pks` with honest parties
whose round-`0` `sendRound` has already fired in `fSyncSigWord` (or after round `0`). -/
@[expose] def syncSigPksView {n : ℕ} (C : Finset (Fin n)) (keys : Fin n → SyncSigKeyPair)
    (curR : ℕ) (pks : Fin n → Option (List Bool)) (rdy : Fin n → Bool) :
    Fin n → Option (List Bool) :=
  fun j => if j ∉ C ∧ (rdy j = true ∨ 0 < curR) then some (keys j).pk else pks j

/-- Ordered list of `(recipient, chain)` pairs obtained by filtering each recipient's buffered raw
injections by `SyncSignedChain.verify` at round `curR` and stripping signatures. -/
@[expose] def syncSigVerifiedInjections {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (pks : Fin n → Option (List Bool)) (curR : ℕ)
    (injected : Fin n → Finset (SyncSignedChain n)) :
    List (Fin n × SyncSigChain n (List Bool)) :=
  (List.finRange n).flatMap fun j =>
    (sortedFinsetList (encSyncSignedChain n)
      ((injected j).filter fun sc => sc.verify S sender pks curR = true)).map
      fun sc => (j, sc.toChain)

/-- Poll `fSyncSigWord.inspectParty i` for every party `i : Fin n` in index order. -/
@[expose] def pollSyncSigParties (n : ℕ) :
    ProbOracleComp (netSpec (SyncSigIdealQ n) (SyncSigIdealR n)) (Fin n → SyncSigPartyView n) :=
  OracleComp.pi fun i => extractSyncSigPartyView <$> queryNet (.inr (.inspectParty i))

/-- Record a newly materialized honest party outbox `pkts` in the simulator's shadow network state,
also registering `pk` if still in round `0` and unregistered. -/
@[expose] def SyncSigSimState.cacheOutbox {n : ℕ} (st : SyncSigSimState n) (i : Fin n)
    (pkts : Finset (SyncSignedChain n)) : SyncSigSimState n :=
  let net₁ := st.net.registerKey i (st.keys i).pk
  { st with
    net := { net₁ with
      ready := Function.update net₁.ready i true
      outbox := Function.update net₁.outbox i pkts } }

/-- Advance the simulator's shadow network state with completed directory `pksNow` and materialized
honest outboxes `fullOutbox`. -/
@[expose] def SyncSigSimState.advance {n : ℕ} (C : Finset (Fin n)) (st : SyncSigSimState n)
    (pksNow : Fin n → Option (List Bool)) (fullOutbox : Fin n → Finset (SyncSignedChain n)) :
    SyncSigSimState n :=
  { st with
    net := { st.net with
      currentRound := st.net.currentRound + 1
      pks := pksNow
      ready := fun _ => false
      outbox := fun _ => ∅
      injected := fun _ => ∅
      prevHonest := honestOutboxPkts C fullOutbox
      prevInjected := st.net.injected } }

/-- Sample any not-yet-cached honest outboxes for the current round using `views` from
`fSyncSigWord`. -/
@[expose] def sampleMissingOutboxes {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (C : Finset (Fin n)) (st : SyncSigSimState n) (views : Fin n → SyncSigPartyView n) :
    ProbComp (Fin n → Finset (SyncSignedChain n)) :=
  OracleComp.pi fun i =>
    if i ∉ C ∧ (views i).ready = true ∧ st.net.ready i = false then
      signRoundBatch S sender i (st.keys i).sk st.net.currentRound st.net.pks
        (st.net.prevInbox i) (views i).outbox
    else pure (st.net.outbox i)

/-- Straight-line dummy-adversary simulator for `syncSigProtocol S n sender rounds` targeting
`fSyncSigWord n sender rounds` (and `fsyncSig n sender rounds (List Bool)`). -/
@[expose] def syncSigSim (S : WordSignatureScheme) (n : ℕ) (sender : Fin n) (rounds : ℕ) :
    ExecAdversary n (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool))
      (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool))
      (SyncSigRealQ n) (SyncSigRealR n) := fun κ C => {
  State := SyncSigSimState n
  init := (fun keys => { keys := keys, net := { corrupt := C } }) <$> sampleHonestKeys S n κ C
  handle
    | .inl _ => fun st => pure (.inl none, st)
    | .inr (.inl (.publishKey i)) => fun st =>
      if i ∈ C then pure (.inr (.inl .ack), st)
      else pure (.inr (.inl .ack), { st with net := st.net.registerKey i (st.keys i).pk })
    | .inr (.inr (.inl (i, x))) => fun st =>
      if i ∈ C then
        match x with
        | .registerKey pk =>
          pure (.inr (.inr (.inl (some .ack))), { st with net := st.net.registerKey i pk })
        | .sendRound _ _ =>
          pure (.inr (.inr (.inl (some .ack))), st)
        | .readInbox => do
          let views ← pollSyncSigParties n
          let pks := syncSigPksView C st.keys st.net.currentRound st.net.pks
            (fun j => (views j).ready)
          let prev := if st.net.currentRound = 0 then ∅ else st.net.prevInbox i
          return (.inr (.inr (.inl (some (.inbox st.net.currentRound false pks prev)))), st)
      else pure (.inr (.inr (.inl none)), st)
    | .inr (.inr (.inr (.inspectKey i))) => fun st =>
      if i ∈ C then pure (.inr (.inr (.inr (.key (st.net.pks i)))), st)
      else do
        let r ← queryNet (.inr (.inspectParty i))
        let v := extractSyncSigPartyView r
        let pk := if v.ready = true ∨ 0 < st.net.currentRound then some (st.keys i).pk
          else st.net.pks i
        return (.inr (.inr (.inr (.key pk))), st)
    | .inr (.inr (.inr (.inspectParty i))) => fun st =>
      if i ∉ C ∧ st.net.currentRound < rounds ∧ st.net.ready i = false then do
        let r ← queryNet (.inr (.inspectParty i))
        let v := extractSyncSigPartyView r
        if v.ready = true then do
          let pkts ← ProbOracleComp.sample (signRoundBatch S sender i (st.keys i).sk
            st.net.currentRound st.net.pks (st.net.prevInbox i) v.outbox)
          return (.inr (.inr (.inr (.partyView st.net.currentRound true pkts))),
            st.cacheOutbox i pkts)
        else
          return (.inr (.inr (.inr (.partyView st.net.currentRound false ∅))), st)
      else
        pure (.inr (.inr (.inr (.partyView st.net.currentRound (st.net.ready i)
          (st.net.outbox i)))), st)
    | .inr (.inr (.inr (.inject j pkt))) => fun st =>
      let res := st.net.onBackdoor rounds (.inject j pkt)
      pure (.inr (.inr (.inr res.1)), { st with net := res.2 })
    | .inr (.inr (.inr .advanceRound)) => fun st =>
      if st.net.currentRound < rounds then do
        let views ← pollSyncSigParties n
        if ∀ i : Fin n, i ∉ C → (views i).ready = true then do
          let pksNow := fun j => if j ∉ C then some (st.keys j).pk else st.net.pks j
          let injs := syncSigVerifiedInjections S sender pksNow st.net.currentRound st.net.injected
          let _ ← injs.mapM fun p => queryNet (.inr (.inject p.1 p.2))
          let fullOutbox ← ProbOracleComp.sample (sampleMissingOutboxes S sender C st views)
          let _ ← queryNet (.inr .advanceRound)
          return (.inr (.inr (.inr (.advanced true))), st.advance C pksNow fullOutbox)
        else return (.inr (.inr (.inr (.advanced false))), st)
      else pure (.inr (.inr (.inr (.advanced false))), st) }

/-! ### Pure verification and prefix-lookup lemmas -/

/-- Propositional characterization of `SyncSignedChain.verify`. -/
theorem SyncSignedChain.verify_iff {n : ℕ} {S : WordSignatureScheme} {sender : Fin n}
    {pks : Fin n → Option (List Bool)} {r : ℕ} {sc : SyncSignedChain n} :
    sc.verify S sender pks r = true ↔
      sc.toChain.signers.head? = some sender ∧
        sc.toChain.signers.Nodup ∧
        sc.toChain.signers.length = r + 1 ∧
        ∀ e ∈ sc.entries, ∃ pk, pks e.signer = some pk ∧ S.verify pk sc.msg e.sig = true := by
  simp only [SyncSignedChain.verify, SyncSignedChain.toChain, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun e _ => ?_
  cases pks e.signer <;> simp

/-- Verification is monotone as `none` entries in `pks` are filled with keys. -/
theorem SyncSignedChain.verify_mono {n : ℕ} {S : WordSignatureScheme} {sender : Fin n}
    {pks₁ pks₂ : Fin n → Option (List Bool)} {r : ℕ} {sc : SyncSignedChain n}
    (hmono : ∀ j pk, pks₁ j = some pk → pks₂ j = some pk)
    (hv : sc.verify S sender pks₁ r = true) :
    sc.verify S sender pks₂ r = true := by
  rw [SyncSignedChain.verify_iff] at hv ⊢
  refine ⟨hv.1, hv.2.1, hv.2.2.1, fun e he => ?_⟩
  obtain ⟨pk, hpk, hs⟩ := hv.2.2.2 e he
  exact ⟨pk, hmono e.signer pk hpk, hs⟩

/-- In round `0`, `verifiedInbox` is empty regardless of `pks` and `prevPkts`. -/
@[simp] theorem verifiedInbox_zero {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (pks : Fin n → Option (List Bool)) (prevPkts : Finset (SyncSignedChain n)) :
    verifiedInbox S sender pks 0 prevPkts = ∅ := rfl

/-- `verifiedInbox` ignores the round-`0` empty-inbox guard. -/
theorem verifiedInbox_ite_zero {n : ℕ} (S : WordSignatureScheme) (sender : Fin n)
    (pks : Fin n → Option (List Bool)) (curR : ℕ) (prevPkts : Finset (SyncSignedChain n)) :
    verifiedInbox S sender pks curR (if curR = 0 then ∅ else prevPkts) =
      verifiedInbox S sender pks curR prevPkts := by
  by_cases h : curR = 0 <;> simp [verifiedInbox, h]

/-- `signRoundBatchM` ignores `pks` in round `0`, and ignores the round-`0` empty-inbox guard. -/
theorem signRoundBatchM_congr_pks {m : Type → Type} [Monad m] {n : ℕ}
    (S : WordSignatureScheme) (sender i : Fin n) (sign : List Bool → m (List Bool))
    (curR : ℕ) {pks₁ pks₂ : Fin n → Option (List Bool)}
    {prev₁ prev₂ : Finset (SyncSignedChain n)}
    (hp : 0 < curR → pks₁ = pks₂ ∧ prev₁ = prev₂)
    (chains : Finset (SyncSigChain n (List Bool))) :
    signRoundBatchM S sender i sign curR pks₁ prev₁ chains =
      signRoundBatchM S sender i sign curR pks₂ prev₂ chains := by
  by_cases h : curR = 0
  · subst h
    rfl
  · obtain ⟨rfl, rfl⟩ := hp (Nat.pos_of_ne_zero h)
    rfl

/-- `pickPrefixChain?` returns a member of `verPrev` with matching stripped prefix chain whenever
that prefix chain lies in `verPrev.image SyncSignedChain.toChain`. -/
theorem pickPrefixChain?_spec {n : ℕ} {verPrev : Finset (SyncSignedChain n)}
    {ch : SyncSigChain n (List Bool)}
    (hmem : ({ msg := ch.msg, signers := ch.signers.dropLast } : SyncSigChain n (List Bool)) ∈
      verPrev.image SyncSignedChain.toChain) :
    ∃ sc₀ ∈ verPrev, pickPrefixChain? verPrev ch = some sc₀ ∧
      sc₀.toChain = { msg := ch.msg, signers := ch.signers.dropLast } := by
  obtain ⟨sc₁, hsc₁, heq₁⟩ := Finset.mem_image.mp hmem
  cases hf : pickPrefixChain? verPrev ch with
  | none =>
    have hnone := List.find?_eq_none.mp hf sc₁ ((mem_sortedFinsetList _ _ _).mpr hsc₁)
    exact absurd (beq_iff_eq.mpr heq₁) hnone
  | some sc₀ =>
    have hsome := List.find?_some hf
    exact ⟨sc₀, (mem_sortedFinsetList _ _ _).mp (List.mem_of_find?_eq_some hf), rfl,
      beq_iff_eq.mp hsome⟩

/-- Signing an empty chain batch returns `pure ∅` in any round without invoking `S.sign`. -/
theorem signRoundBatch_empty {n : ℕ} (S : WordSignatureScheme) (sender i : Fin n)
    (sk : List Bool) (curR : ℕ) (pks : Fin n → Option (List Bool))
    (prevPkts : Finset (SyncSignedChain n)) :
    signRoundBatch S sender i sk curR pks prevPkts ∅ = pure ∅ := by
  have hs : sortedFinsetList (encSyncSigChain n) ∅ = [] :=
    List.eq_nil_of_length_eq_zero (by rw [length_sortedFinsetList, Finset.card_empty])
  have hf : validSendChains S sender i curR pks prevPkts ∅ = ∅ := Finset.filter_empty _
  simp only [signRoundBatch, signRoundBatchM, validSendList, hf, hs, List.map_nil, List.mapM_nil,
    map_pure, assembleSignedBatch, List.zip_nil_left, List.toFinset_nil]

/-- Exact `(n - C.card) * qK` coin-call bound for `sampleHonestKeys`. -/
theorem isQueryBounded_sampleHonestKeys (S : WordSignatureScheme) (n κ qK : ℕ)
    (C : Finset (Fin n)) (hK : OracleComp.IsQueryBounded (S.keyGen κ) qK) :
    OracleComp.IsQueryBounded (sampleHonestKeys S n κ C) ((n - C.card) * qK) := by
  refine (OracleComp.isCostBounded_pi_sum (c := fun i => if i ∈ C then 0 else qK) fun i => ?_).mono
    ?_
  · split_ifs
    · exact .pure _ _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hK
  · simp [Finset.sum_ite, Finset.filter_notMem_eq_sdiff, Finset.card_sdiff, Fintype.card_fin]

/-- `pollSyncSigParties m` makes `m` external `inspectParty` queries and no private coin samples,
so when each `inspectParty` query costs at most `c`, the poll has cost at most `m * c`. -/
theorem isCostBounded_pollSyncSigParties (m : ℕ) (cost : ℕ ⊕ SyncSigIdealQ m → ℕ) {c : ℕ}
    (hc : ∀ j, cost (.inr (.inr (.inspectParty j))) ≤ c) :
    OracleComp.IsCostBounded cost (pollSyncSigParties m) (m * c) :=
  OracleComp.isCostBounded_pi fun j =>
    (OracleComp.isCostBounded_map_iff extractSyncSigPartyView _ _).mpr
      ((OracleComp.IsCostBounded.query
        (spec := probOracleSpec (netSpec (SyncSigIdealQ m) (SyncSigIdealR m)))
        (cost := cost) (.inr (.inr (.inspectParty j)))).mono (hc j))

end Cslib.Crypto.Protocols.UC

end
