/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordProtocol
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Certificates
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT certificates for `multiSyncSigProtocol` and `multiSyncSigSim`

Certifies the multi-session, shared-key protocol `multiSyncSigProtocol`, its `msgCap`-independent
straight-line lazy-signing simulator `multiSyncSigSim`, and the composed simulator
`compSim (multiSyncSigSim ...) A` for every `SteadyAdversaryAdmissible` adversary `A` as uniform
strict polynomial time for every fixed party count `n ≥ 1` and round count `rounds : ℕ` (`#1212`).

## Uniform-in-session-key certification via key tagging

Rather than duplicating `StateCodec.lean` or `Certificates.lean`, this module constructs a single
internal session-independent `WordSignatureScheme` that packs the session key
`k : MultiBCSid n` into each public and secret key via `tagSyncSigMsg k` and decodes it inside
`sign` and `verify`. Single-session `syncSigProtocolStep` and `syncSigSim` under
`taggedWordSig S k` commute identically with that key-tagged scheme on key-tagged states and
directories (leaving `SyncSignedChain` packets and `fSyncSigWord` oracle queries untouched). Each
active entry `(k, net)` of the session association list is therefore encoded with the single
potential-padded codec `encSyncSigSimPadded` instantiated at the key-tagged scheme's signing
length bound, and `SyncSigBoundedKeys` bounds every first-touch entry insertion by a polynomial in
`κ` and `|encMultiBCSid n k|` without requiring `PolynomiallyBounded cap` (only
`ComputableInPolyTime cap encUnary encNat`, and likewise `msgCap` for `multiSyncSigProtocol`).

## Scope and model boundaries

* **Efficiency only (`#1212`).** This module proves strict-PPT certificates only; it does not prove
  the EUF-CMA forger reduction, `Computational.EmulatesOn`, or `Profile.execCut` hardening (which
  remain outside this module under `#1212`).
* **Fixed `(n, rounds)` and exponential padding constant.** Inheriting `encSyncSigSimPadded`, the
  implicit per-step growth factor `syncSigStepFactor n ^ syncNetMaxSteps n rounds` is exponential
  in `n * rounds` (constant in `κ`, `replyBound`, request length, and state length).
* **Noncomputable off-image state-codec decoders and `of_finite` boundary.** The internal
  `WordCodec`s are `noncomputable` only because their off-image decoders apply `clampWord` at
  `syncSigKeyBound S κ` to recover `SyncSigBoundedKeys`; the protocol and simulator themselves
  perform no clamping, and the resulting `PPTCertificate`s certify uniform multi-tape Turing
  machines. `finite_cases` is used only on `Fin n` and the `Unit ⊕ Unit` channel tag (and
  `computable_syncSig_corrupt_sorted` on `Finset (Fin n)`); never on payloads, keys, signatures, or
  session indices.
* **Adversary class and word-port model.** `isPPT_compSim_multiSyncSigSim` restricts to
  `SteadyAdversaryAdmissible` adversaries (`#5293`) in this library's static-corruption,
  pull-based, reply-bounded word-port UC model (`#10521`). No equivalence with interactive Turing
  machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.keyTaggedWordSig`: session-independent `WordSignatureScheme` decoding a
  `MultiBCSid n` session key packed into each public and secret key via `tagSyncSigMsg` (reused by
  the multi-session forger certificate and cap-independent execution-cap bounds).
* `Cslib.Crypto.Protocols.UC.tagSyncSigKeys`,
  `Cslib.Crypto.Protocols.UC.tagSyncSigNet`,
  `Cslib.Crypto.Protocols.UC.tagSyncSigFullNetQ`,
  `Cslib.Crypto.Protocols.UC.untagSyncSigFullNetR`: key-tagging and reply-untagging maps commuting
  `keyTaggedWordSig` with `taggedWordSig`.

## Main results

* `Cslib.Crypto.Protocols.UC.keyTaggedWordSig_sign_tag`,
  `Cslib.Crypto.Protocols.UC.verify_keyTaggedWordSig`,
  `Cslib.Crypto.Protocols.UC.registerKey_tagSyncSigNet`,
  `Cslib.Crypto.Protocols.UC.syncSigProtocolStep_keyTagged_inl`,
  `Cslib.Crypto.Protocols.UC.syncSigProtocolStep_keyTagged_inr`,
  `Cslib.Crypto.Protocols.UC.syncSigSim_handle_keyTagged`,
  `Cslib.Crypto.Protocols.UC.exists_mem_support_syncSigSim_keyTagged`,
  `Cslib.Crypto.Protocols.UC.length_tagSyncSigFullNetQ_equiv_le`,
  `Cslib.Crypto.Protocols.UC.computable_tagSyncSigFullNetQ`,
  `Cslib.Crypto.Protocols.UC.computable_untagSyncSigFullNetR`: commutation, support-lifting,
  query-length, and polynomial-time lemmas for `keyTaggedWordSig`.
* `Cslib.Crypto.Protocols.UC.computable_multiSyncSigFullNetQEquiv`,
  `Cslib.Crypto.Protocols.UC.computable_multiSyncSigNetQFits`,
  `Cslib.Crypto.Protocols.UC.computable_multiSyncSigNetReject`,
  `Cslib.Crypto.Protocols.UC.computable_filterSyncSigOut`: polynomial-time computability of the
  multi-session network-port splitting, admission guard, rejection reply, and `msgCap` inbox filter.
* `Cslib.Crypto.Protocols.UC.multiSyncSigProtocol_isPPT`: uniform strict-PPT certificate for
  `multiSyncSigProtocol` (requiring `cap` and `msgCap` polynomial-time from `encUnary` to
  `encNat`).
* `Cslib.Crypto.Protocols.UC.multiSyncSigSim_isPPT`: uniform strict-PPT certificate for
  `multiSyncSigSim` (requiring only `cap` polynomial-time from `encUnary` to `encNat`).
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_multiSyncSigSim`: strict-PPT closure of
  `compSim (multiSyncSigSim ...) A` for every `SteadyAdversaryAdmissible` adversary `A`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: UC polynomial-time
  context (the word-model certificates here are original library infrastructure).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability
open Turing.MultiTapeTM.ComputableInPolyTime
  (fst snd sumInl sumInr sumElim sumElimSnd const of_eq listLookup_with upsertAssoc_with)
open Cslib.ForMathlib.List (upsertAssoc lookup_map_pair map_pair_upsertAssoc)
open DolevStrong
  (MultiSyncSigIn multiSyncSigPartyPort multiSyncSigBackPort multiSyncSigIdealNetPort
    syncSigInFits computable_syncSigInFits)

/-! ### Key-tagged `WordSignatureScheme` and exact commutation -/

private abbrev tagDec (n : ℕ) [NeZero n] : Decoder (encProd (encMultiBCSid n) encBits) :=
  (multiBCSidDecoder n).pair Decoder.bits

private def untagWord (n : ℕ) [NeZero n] (w : List Bool) : List Bool :=
  ((tagDec n).decode w).2

private theorem tagDec_tag {n : ℕ} [NeZero n] (k : MultiBCSid n) (w : List Bool) :
    (tagDec n).decode (tagSyncSigMsg k w) = (k, w) :=
  (tagDec n).decode_enc (k, w)

private theorem untagWord_tag {n : ℕ} [NeZero n] (k : MultiBCSid n) (w : List Bool) :
    untagWord n (tagSyncSigMsg k w) = w :=
  congrArg Prod.snd (tagDec_tag k w)

/-- Session-independent `WordSignatureScheme` that decodes a `MultiBCSid n` session key packed into
each public and secret key via `tagSyncSigMsg` and delegates `sign` and `verify` to `S` on the
session-tagged message. Allows single-session `SyncSig` certificates and step-growth bounds to apply
uniformly across arbitrary session keys `k : MultiBCSid n`. -/
def keyTaggedWordSig (S : WordSignatureScheme) (n : ℕ) [NeZero n] :
    WordSignatureScheme where
  keyGen κ :=
    (fun p => (tagSyncSigMsg (⟨0, 0⟩ : MultiBCSid n) p.1,
      tagSyncSigMsg (⟨0, 0⟩ : MultiBCSid n) p.2)) <$> S.keyGen κ
  sign sk msg :=
    let p := (tagDec n).decode sk
    S.sign p.2 (tagSyncSigMsg p.1 msg)
  verify pk msg sig :=
    let p := (tagDec n).decode pk
    S.verify p.2 (tagSyncSigMsg p.1 msg) sig
  keyGen_ppt := by
    let k0 : MultiBCSid n := ⟨0, 0⟩
    have hk0 := const (encIn := encProd encBits encBits) (encOut := encMultiBCSid n) k0
    have h1 : ComputableInPolyTime (fun p : List Bool × List Bool => tagSyncSigMsg k0 p.1)
        (encProd encBits encBits) encBits := (hk0.prod (fst encBits encBits)).encoding_comp
    have h2 : ComputableInPolyTime (fun p : List Bool × List Bool => tagSyncSigMsg k0 p.2)
        (encProd encBits encBits) encBits := (hk0.prod (snd encBits encBits)).encoding_comp
    exact S.keyGen_ppt.map (h1.prod h2)
  sign_ppt := by
    have hd := (tagDec n).computableInPolyTime.comp (fst encBits encBits)
    have htag : ComputableInPolyTime
        (fun p : List Bool × List Bool => tagSyncSigMsg ((tagDec n).decode p.1).1 p.2)
        (encProd encBits encBits) encBits := (hd.fst'.prod (snd encBits encBits)).encoding_comp
    exact S.isPPTOn_sign_comp hd.snd' htag
  verify_polyTime := by
    have hd := (tagDec n).computableInPolyTime.comp (fst encBits (encProd encBits encBits))
    have hs := snd encBits (encProd encBits encBits)
    have htag : ComputableInPolyTime
        (fun p : List Bool × List Bool × List Bool =>
          tagSyncSigMsg ((tagDec n).decode p.1).1 p.2.1)
        (encProd encBits (encProd encBits encBits)) encBits :=
      (hd.fst'.prod hs.fst').encoding_comp
    exact S.computableInPolyTime_verify_comp hd.snd' htag hs.snd'
  verify_sign κ pk sk hk msg sig hs := by
    simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hk
    obtain ⟨⟨pk₀, sk₀⟩, hkp, heq⟩ := hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp only [tagDec_tag] at hs ⊢
    exact S.verify_sign κ pk₀ sk₀ hkp _ sig hs

private def mapPks {n : ℕ} (f : List Bool → List Bool) (pks : Fin n → Option (List Bool)) :
    Fin n → Option (List Bool) :=
  fun i => (pks i).map f

/-- Prefix every party's public and secret key with session key `k` via `tagSyncSigMsg`. -/
@[expose] def tagSyncSigKeys {n : ℕ} (k : MultiBCSid n) (keys : Fin n → SyncSigKeyPair) :
    Fin n → SyncSigKeyPair :=
  fun i => ⟨tagSyncSigMsg k (keys i).pk, tagSyncSigMsg k (keys i).sk⟩

/-- Prefix every registered public key in a `SyncNetState` with session key `k` via
`tagSyncSigMsg`, leaving all other fields untouched. -/
@[expose] def tagSyncSigNet {n : ℕ} (k : MultiBCSid n) (net : SyncNetState n (SyncSignedChain n)) :
    SyncNetState n (SyncSignedChain n) :=
  { net with pks := fun i => (net.pks i).map (tagSyncSigMsg k) }

/-- Prefix any `registerKey` payload inside a `SyncSigFullNetQ n` with session key `k` via
`tagSyncSigMsg`, leaving all other network queries unchanged. -/
@[expose] def tagSyncSigFullNetQ {n : ℕ} (k : MultiBCSid n) :
    SyncSigFullNetQ n → SyncSigFullNetQ n
  | .inl pq => .inl pq
  | .inr (.inl (i, .registerKey pk)) => .inr (.inl (i, .registerKey (tagSyncSigMsg k pk)))
  | .inr (.inl (i, .readInbox)) => .inr (.inl (i, .readInbox))
  | .inr (.inl (i, .sendRound r pkts)) => .inr (.inl (i, .sendRound r pkts))
  | .inr (.inr bq) => .inr (.inr bq)

private abbrev tagKeys {n : ℕ} := @tagSyncSigKeys n

private abbrev tagNet {n : ℕ} := @tagSyncSigNet n

private def untagNet {n : ℕ} [NeZero n] (net : SyncNetState n (SyncSignedChain n)) :
    SyncNetState n (SyncSignedChain n) :=
  { net with pks := mapPks (untagWord n) net.pks }

private def tagSimState {n : ℕ} (k : MultiBCSid n) (st : SyncSigSimState n) : SyncSigSimState n :=
  ⟨tagKeys k st.keys, tagNet k st.net⟩

private def tagNetIn {n : ℕ} (k : MultiBCSid n) :
    SyncNetIn (SyncSignedChain n) → SyncNetIn (SyncSignedChain n)
  | .registerKey pk => .registerKey (tagSyncSigMsg k pk)
  | .readInbox => .readInbox
  | .sendRound r pkts => .sendRound r pkts

private abbrev tagFullNetQ {n : ℕ} := @tagSyncSigFullNetQ n

private def mapNetOut {n : ℕ} (f : List Bool → List Bool) :
    SyncNetOut n (SyncSignedChain n) → SyncNetOut n (SyncSignedChain n)
  | .ack => .ack
  | .inbox r rdy pks pkts => .inbox r rdy (mapPks f pks) pkts

private def mapBackR {n : ℕ} (f : List Bool → List Bool) :
    SyncNetBackR (SyncSignedChain n) → SyncNetBackR (SyncSignedChain n)
  | .key pk => .key (pk.map f)
  | .partyView r rdy ob => .partyView r rdy ob
  | .injected ok => .injected ok
  | .advanced ok => .advanced ok

private def mapFullNetR {n : ℕ} (f : List Bool → List Bool) :
    SyncSigFullNetR n → SyncSigFullNetR n :=
  Sum.map id (Sum.map (Option.map (mapNetOut f)) (mapBackR f))

private theorem mapPks_untag_tag {n : ℕ} [NeZero n] (k : MultiBCSid n)
    (pks : Fin n → Option (List Bool)) :
    mapPks (untagWord n) (mapPks (tagSyncSigMsg k) pks) = pks :=
  funext fun i => by cases h : pks i <;> simp [mapPks, h, untagWord_tag]

private theorem untagNet_tagNet {n : ℕ} [NeZero n] (k : MultiBCSid n)
    (net : SyncNetState n (SyncSignedChain n)) : untagNet (tagNet k net) = net := by
  dsimp only [untagNet]
  exact congrArg (fun p => { net with pks := p }) (mapPks_untag_tag k net.pks)

private theorem untagFullNetR_tag {n : ℕ} [NeZero n] (k : MultiBCSid n) (r : SyncSigFullNetR n) :
    mapFullNetR (untagWord n) (mapFullNetR (tagSyncSigMsg k) r) = r := by
  rcases r with _ | (_ | (_ | _)) | ((_ | _) | _ | _ | _) <;>
    simp [mapFullNetR, mapNetOut, mapBackR, mapPks_untag_tag, untagWord_tag]

private theorem verify_keyTagged {n : ℕ} [NeZero n] (S : WordSignatureScheme) (k : MultiBCSid n)
    (sd : Fin n) (pks : Fin n → Option (List Bool)) (r : ℕ) (sc : SyncSignedChain n) :
    sc.verify (keyTaggedWordSig S n) sd (fun i => (pks i).map (tagSyncSigMsg k)) r =
      sc.verify (taggedWordSig S k) sd pks r := by
  dsimp only [SyncSignedChain.verify]
  congr 1
  exact congrArg sc.entries.all (funext fun e => by
    cases pks e.signer <;> simp [keyTaggedWordSig, taggedWordSig, tagDec_tag])

private theorem verifiedInbox_keyTagged {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (k : MultiBCSid n) (sd : Fin n) (pks : Fin n → Option (List Bool)) (curR : ℕ)
    (prev : Finset (SyncSignedChain n)) :
    verifiedInbox (keyTaggedWordSig S n) sd (fun i => (pks i).map (tagSyncSigMsg k)) curR prev =
      verifiedInbox (taggedWordSig S k) sd pks curR prev := by
  simp only [verifiedInbox, verify_keyTagged]

private theorem signRoundBatch_keyTagged {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (k : MultiBCSid n) (sd i : Fin n) (sk : List Bool) (curR : ℕ)
    (pks : Fin n → Option (List Bool)) (prev : Finset (SyncSignedChain n))
    (chains : Finset (SyncSigChain n (List Bool))) :
    signRoundBatch (keyTaggedWordSig S n) sd i (tagSyncSigMsg k sk) curR
        (fun j => (pks j).map (tagSyncSigMsg k)) prev chains =
      signRoundBatch (taggedWordSig S k) sd i sk curR pks prev chains := by
  simp only [signRoundBatch, signRoundBatchM, validSendList, validSendChains,
    verifiedInbox_keyTagged]
  simp only [keyTaggedWordSig, taggedWordSig, tagDec_tag]

private theorem registerKey_tagNet {n : ℕ} (k : MultiBCSid n)
    (net : SyncNetState n (SyncSignedChain n)) (i : Fin n) (pk : List Bool) :
    (tagNet k net).registerKey i (tagSyncSigMsg k pk) = tagNet k (net.registerKey i pk) := by
  have hnone : mapPks (tagSyncSigMsg k) net.pks i = none ↔ net.pks i = none := by
    cases h : net.pks i <;> simp [mapPks, h]
  dsimp only [SyncNetState.registerKey, tagNet, tagSyncSigNet]
  by_cases hc : net.currentRound = 0 ∧ net.pks i = none
  · rw [ite_eq_left ⟨hc.1, hnone.mpr hc.2⟩, ite_eq_left hc]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | hne <;> simp [*]
  · rw [ite_eq_right (fun h => hc ⟨h.1, hnone.mp h.2⟩), ite_eq_right hc]

private theorem onInput_tagNet {n : ℕ} (k : MultiBCSid n) (rounds : ℕ) (i : Fin n)
    (x : SyncNetIn (SyncSignedChain n)) (net : SyncNetState n (SyncSignedChain n)) :
    (tagNet k net).onInput rounds i (tagNetIn k x) =
      ((net.onInput rounds i x).1.map (mapNetOut (tagSyncSigMsg k)),
        tagNet k (net.onInput rounds i x).2) := by
  cases x with
  | registerKey pk => simp [SyncNetState.onInput, tagNetIn, mapNetOut, registerKey_tagNet]
  | readInbox => rfl
  | sendRound _ _ =>
    dsimp only [SyncNetState.onInput, tagNetIn, tagNet, tagSyncSigNet]
    split_ifs <;> rfl

private theorem onBackdoor_tagNet {n : ℕ} (k : MultiBCSid n) (rounds : ℕ)
    (bq : SyncNetBackQ n (SyncSignedChain n)) (net : SyncNetState n (SyncSignedChain n)) :
    (tagNet k net).onBackdoor rounds bq =
      (mapBackR (tagSyncSigMsg k) (net.onBackdoor rounds bq).1,
        tagNet k (net.onBackdoor rounds bq).2) := by
  cases bq <;> dsimp only [SyncNetState.onBackdoor, tagNet, tagSyncSigNet, mapBackR, mapPks] <;>
    split_ifs <;> rfl

private theorem protoStep_keyTagged_inl {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (k : MultiBCSid n) (sd : Fin n) (rounds : ℕ) (C : Finset (Fin n))
    (pq : Fin n × SyncSigIn n (List Bool)) (keys : Fin n → SyncSigKeyPair)
    (net : SyncNetState n (SyncSignedChain n)) :
    syncSigProtocolStep (keyTaggedWordSig S n) sd rounds C (.inl pq)
        (tagKeys k keys, tagNet k net) =
      (fun r => (r.1, (tagKeys k keys, tagNet k r.2.2))) <$>
        syncSigProtocolStep (taggedWordSig S k) sd rounds C (.inl pq) (keys, net) := by
  rcases pq with ⟨i, x⟩
  dsimp only [syncSigProtocolStep]
  by_cases hi : i ∈ C
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    cases x with
    | readInbox =>
      simp only [tagNet, tagSyncSigNet, SyncNetState.prevInbox, verifiedInbox_keyTagged, map_pure]
      rfl
    | sendRound r chains =>
      dsimp only
      by_cases hc : r = net.currentRound ∧ net.currentRound < rounds ∧ net.ready i = false
      · have hct : r = (tagNet k net).currentRound ∧ (tagNet k net).currentRound < rounds ∧
            (tagNet k net).ready i = false := hc
        rw [ite_eq_left hct, ite_eq_left hc]
        have hsr := signRoundBatch_keyTagged S k sd i (keys i).sk net.currentRound net.pks
          (if net.currentRound = 0 then ∅ else net.prevInbox i) chains
        have hreg := registerKey_tagNet k net i (keys i).pk
        change (fun pkts => (some SyncSigOut.ack, (tagKeys k keys,
            (((tagNet k net).registerKey i (tagSyncSigMsg k (keys i).pk)).onInput rounds i
              (.sendRound r pkts)).2))) <$>
            signRoundBatch (keyTaggedWordSig S n) sd i (tagSyncSigMsg k (keys i).sk)
              net.currentRound (fun j => (net.pks j).map (tagSyncSigMsg k))
              (if net.currentRound = 0 then ∅ else net.prevInbox i) chains = _
        rw [hsr, hreg, Functor.map_map]
        exact congrArg (· <$> _) (funext fun pkts =>
          congrArg (fun t => (some SyncSigOut.ack, (tagKeys k keys, t)))
            (congrArg Prod.snd (onInput_tagNet k rounds i (.sendRound r pkts)
              (net.registerKey i (keys i).pk))))
      · have hct : ¬ (r = (tagNet k net).currentRound ∧ (tagNet k net).currentRound < rounds ∧
            (tagNet k net).ready i = false) := hc
        rw [ite_eq_right hct, ite_eq_right hc, map_pure]

private theorem protoStep_keyTagged_inr {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (k : MultiBCSid n) (sd : Fin n) (rounds : ℕ) (C : Finset (Fin n))
    (nq : SyncSigFullNetQ n) (keys : Fin n → SyncSigKeyPair)
    (net : SyncNetState n (SyncSignedChain n)) :
    syncSigProtocolStep (keyTaggedWordSig S n) sd rounds C (.inr (tagFullNetQ k nq))
        (tagKeys k keys, tagNet k net) =
      (fun r => (mapFullNetR (tagSyncSigMsg k) r.1, (tagKeys k keys, tagNet k r.2.2))) <$>
        syncSigProtocolStep (taggedWordSig S k) sd rounds C (.inr nq) (keys, net) := by
  rcases nq with ⟨⟨i⟩⟩ | ⟨i, x⟩ | bq
  · dsimp only [tagFullNetQ, tagSyncSigFullNetQ, syncSigProtocolStep]
    by_cases hi : i ∈ C <;> simp [hi, tagKeys, tagSyncSigKeys, registerKey_tagNet, mapFullNetR]
  · have hq : tagFullNetQ k (.inr (.inl (i, x))) = .inr (.inl (i, tagNetIn k x)) := by
      cases x <;> rfl
    rw [hq]
    simp only [syncSigProtocolStep, routedPure_inl, map_pure]
    by_cases hi : i ∈ C <;> simp [hi, onInput_tagNet, mapFullNetR]
  · simp [tagFullNetQ, tagSyncSigFullNetQ, syncSigProtocolStep, routedPure_inr, onBackdoor_tagNet,
      mapFullNetR]

/-- Strip the `tagSyncSigMsg` session-key prefix from every public key appearing in a
`SyncSigFullNetR n` reply. -/
def untagSyncSigFullNetR (n : ℕ) [NeZero n] (r : SyncSigFullNetR n) : SyncSigFullNetR n :=
  mapFullNetR (untagWord n) r

/-- Signing under `keyTaggedWordSig S n` with a `k`-tagged secret key equals signing the `k`-tagged
message under `S`. -/
theorem keyTaggedWordSig_sign_tag {n : ℕ} [NeZero n] (S : WordSignatureScheme) (k : MultiBCSid n)
    (sk msg : List Bool) :
    (keyTaggedWordSig S n).sign (tagSyncSigMsg k sk) msg = S.sign sk (tagSyncSigMsg k msg) := by
  simp [keyTaggedWordSig, tagDec_tag]

/-- Chain verification under `keyTaggedWordSig S n` on `tagSyncSigNet k net` equals verification
under `taggedWordSig S k` on `net`. -/
theorem verify_keyTaggedWordSig {n : ℕ} [NeZero n] (S : WordSignatureScheme) (k : MultiBCSid n)
    (sd : Fin n) (net : SyncNetState n (SyncSignedChain n)) (r : ℕ) (sc : SyncSignedChain n) :
    sc.verify (keyTaggedWordSig S n) sd (tagSyncSigNet k net).pks r =
      sc.verify (taggedWordSig S k) sd net.pks r :=
  verify_keyTagged S k sd net.pks r sc

/-- `SyncNetState.registerKey` commutes with `tagSyncSigNet` and `tagSyncSigMsg`. -/
theorem registerKey_tagSyncSigNet {n : ℕ} (k : MultiBCSid n)
    (net : SyncNetState n (SyncSignedChain n)) (i : Fin n) (pk : List Bool) :
    (tagSyncSigNet k net).registerKey i (tagSyncSigMsg k pk) =
      tagSyncSigNet k (net.registerKey i pk) :=
  registerKey_tagNet k net i pk

/-- Party-port commutation of `syncSigProtocolStep` between `keyTaggedWordSig S n` and
`taggedWordSig S k`. -/
theorem syncSigProtocolStep_keyTagged_inl {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (k : MultiBCSid n) (sd : Fin n) (rounds : ℕ) (C : Finset (Fin n))
    (pq : Fin n × SyncSigIn n (List Bool)) (keys : Fin n → SyncSigKeyPair)
    (net : SyncNetState n (SyncSignedChain n)) :
    syncSigProtocolStep (keyTaggedWordSig S n) sd rounds C (.inl pq)
        (tagSyncSigKeys k keys, tagSyncSigNet k net) =
      (fun (rep, _, net') => (rep, (tagSyncSigKeys k keys, tagSyncSigNet k net'))) <$>
        syncSigProtocolStep (taggedWordSig S k) sd rounds C (.inl pq) (keys, net) :=
  protoStep_keyTagged_inl S k sd rounds C pq keys net

/-- Network-port commutation of `syncSigProtocolStep` between `keyTaggedWordSig S n` (after
`untagSyncSigFullNetR`) and `taggedWordSig S k`. -/
theorem syncSigProtocolStep_keyTagged_inr {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (k : MultiBCSid n) (sd : Fin n) (rounds : ℕ) (C : Finset (Fin n))
    (nq : SyncSigFullNetQ n) (keys : Fin n → SyncSigKeyPair)
    (net : SyncNetState n (SyncSignedChain n)) :
    (fun r => (untagSyncSigFullNetR n r.1, r.2)) <$>
        syncSigProtocolStep (keyTaggedWordSig S n) sd rounds C (.inr (tagSyncSigFullNetQ k nq))
          (tagSyncSigKeys k keys, tagSyncSigNet k net) =
      (fun (rep, _, net') => (rep, (tagSyncSigKeys k keys, tagSyncSigNet k net'))) <$>
        syncSigProtocolStep (taggedWordSig S k) sd rounds C (.inr nq) (keys, net) := by
  rw [protoStep_keyTagged_inr, Functor.map_map]
  exact congrArg (· <$> _) (funext fun ⟨rep, _, _⟩ => Prod.ext (untagFullNetR_tag k rep) rfl)

private theorem simHandle_keyTagged {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (k : MultiBCSid n) (sd : Fin n) (rounds κ : ℕ) (C : Finset (Fin n))
    (nq : SyncSigFullNetQ n) (st : SyncSigSimState n) :
    ((syncSigSim (keyTaggedWordSig S n) n sd rounds κ C).handle (.inr (tagFullNetQ k nq))).run
        (tagSimState k st) =
      (fun r => (Sum.map id (mapFullNetR (tagSyncSigMsg k)) r.1,
          tagSimState k ⟨st.keys, r.2.net⟩)) <$>
        ((syncSigSim (taggedWordSig S k) n sd rounds κ C).handle (.inr nq)).run st := by
  have hcr : (tagNet k st.net).currentRound = st.net.currentRound := rfl
  have hrdy : (tagNet k st.net).ready = st.net.ready := rfl
  rcases nq with ⟨⟨i⟩⟩ | ⟨i, pk | _ | ⟨_, _⟩⟩ | (i | i | ⟨j, pkt⟩ | _) <;>
    dsimp only [tagFullNetQ, tagSyncSigFullNetQ, syncSigSim, StateT.run, tagSimState]
  · by_cases hi : i ∈ C <;> simp [hi, tagKeys, tagSyncSigKeys, registerKey_tagNet, mapFullNetR]
  · by_cases hi : i ∈ C <;> simp [hi, registerKey_tagNet, mapFullNetR, mapNetOut]
  · by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, map_bind, map_pure]
      refine congrArg (pollSyncSigParties n >>= ·) (funext fun views => ?_)
      have hpv : syncSigPksView C (tagKeys k st.keys) st.net.currentRound
          (fun j => (st.net.pks j).map (tagSyncSigMsg k)) (fun j => (views j).ready) =
          mapPks (tagSyncSigMsg k) (syncSigPksView C st.keys st.net.currentRound st.net.pks
            fun j => (views j).ready) := funext fun j => by
        dsimp only [syncSigPksView, tagKeys, tagSyncSigKeys, mapPks]
        split_ifs <;> rfl
      simp only [tagNet, tagSyncSigNet, SyncNetState.prevInbox, hpv, mapFullNetR, Sum.map_inr,
        Sum.map_inl, Option.map_some, mapNetOut]
      by_cases h0 : st.net.currentRound = 0 <;> simp [h0]
    · simp [hi, mapFullNetR]
  · by_cases hi : i ∈ C <;> simp [hi, mapFullNetR, mapNetOut]
  · by_cases hi : i ∈ C
    · simp [hi, tagNet, tagSyncSigNet, mapFullNetR, mapBackR]
    · simp only [hi, ↓reduceIte, map_bind, map_pure]
      refine congrArg (queryNet _ >>= ·) (funext fun r => ?_)
      by_cases hv : (extractSyncSigPartyView r).ready = true ∨ 0 < st.net.currentRound <;>
        simp [hv, tagNet, tagSyncSigNet, tagKeys, tagSyncSigKeys, mapFullNetR, mapBackR]
  · simp only [hcr, hrdy]
    by_cases hc : i ∉ C ∧ st.net.currentRound < rounds ∧ st.net.ready i = false
    · rw [ite_eq_left hc, ite_eq_left hc, map_bind]
      refine congrArg (queryNet _ >>= ·) (funext fun r => ?_)
      by_cases hv : (extractSyncSigPartyView r).ready = true
      · have hreg := registerKey_tagNet k st.net i (st.keys i).pk
        dsimp only [tagNet, tagSyncSigNet] at hreg
        simp only [hv, ↓reduceIte, map_bind, map_pure, tagKeys, tagSyncSigKeys, tagNet,
          tagSyncSigNet, SyncNetState.prevInbox, signRoundBatch_keyTagged,
          SyncSigSimState.cacheOutbox, hreg, mapFullNetR, Sum.map_inr, mapBackR]
      · simp [hv, tagNet, tagSyncSigNet, mapFullNetR, mapBackR]
    · simp [ite_eq_right hc, tagNet, tagSyncSigNet, mapFullNetR, mapBackR]
  · simp [onBackdoor_tagNet, mapFullNetR]
  · simp only [hcr]
    by_cases hlt : st.net.currentRound < rounds
    · rw [ite_eq_left hlt, ite_eq_left hlt, map_bind]
      refine congrArg (pollSyncSigParties n >>= ·) (funext fun views => ?_)
      by_cases hall : ∀ i : Fin n, i ∉ C → (views i).ready = true
      · have hpn : (fun j => if j ∉ C then some (tagKeys k st.keys j).pk
            else (tagNet k st.net).pks j) = fun j =>
              ((if j ∉ C then some (st.keys j).pk else st.net.pks j).map (tagSyncSigMsg k)) :=
          funext fun j => by split_ifs <;> simp [tagKeys, tagSyncSigKeys, tagNet, tagSyncSigNet]
        have hsm : sampleMissingOutboxes (keyTaggedWordSig S n) sd C
            ⟨tagKeys k st.keys, tagNet k st.net⟩ views =
            sampleMissingOutboxes (taggedWordSig S k) sd C st views :=
          congrArg OracleComp.pi (funext fun _ => by
            simp only [tagKeys, tagSyncSigKeys, tagNet, tagSyncSigNet, SyncNetState.prevInbox,
              signRoundBatch_keyTagged])
        rw [ite_eq_left hall, ite_eq_left hall]
        simp only [map_bind, map_pure, hpn, hsm]
        simp only [syncSigVerifiedInjections, tagNet, tagSyncSigNet, verify_keyTagged,
          SyncSigSimState.advance, mapFullNetR, Sum.map_inr, mapBackR]
      · simp [ite_eq_right hall, mapFullNetR, mapBackR]
    · simp [ite_eq_right hlt, mapFullNetR, mapBackR]

/-- Network-port commutation of `syncSigSim` between `keyTaggedWordSig S n` (after
`untagSyncSigFullNetR`) and `taggedWordSig S k`. -/
theorem syncSigSim_handle_keyTagged {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (k : MultiBCSid n) (sd : Fin n) (rounds κ : ℕ) (C : Finset (Fin n))
    (nq : SyncSigFullNetQ n) (st : SyncSigSimState n) :
    (fun r => (Sum.map id (untagSyncSigFullNetR n) r.1, r.2)) <$>
        ((syncSigSim (keyTaggedWordSig S n) n sd rounds κ C).handle
          (.inr (tagSyncSigFullNetQ k nq))).run
          ⟨tagSyncSigKeys k st.keys, tagSyncSigNet k st.net⟩ =
      (fun r => (r.1, (⟨tagSyncSigKeys k st.keys, tagSyncSigNet k r.2.net⟩ :
          SyncSigSimState n))) <$>
        ((syncSigSim (taggedWordSig S k) n sd rounds κ C).handle (.inr nq)).run st := by
  change _ <$> ((syncSigSim (keyTaggedWordSig S n) n sd rounds κ C).handle
    (.inr (tagFullNetQ k nq))).run (tagSimState k st) = _
  rw [simHandle_keyTagged]
  refine (Functor.map_map _ _ _).trans
    (congrArg (· <$> _) (funext fun ⟨rep, _⟩ => Prod.ext ?_ rfl))
  cases rep <;> simp [untagSyncSigFullNetR, untagFullNetR_tag]

/-! ### Polynomial-time tagging, routing, guard, and key-clamping helpers -/

private theorem length_tagFullNetQ_le {n : ℕ} [NeZero n] (k : MultiBCSid n)
    (iq : SyncSigFullNetQ n) :
    ((syncSigFullNetPort n).query (tagSyncSigFullNetQ k iq)).length ≤
      ((syncSigFullNetPort n).query iq).length + 2 * (encMultiBCSid n k).length + 1 := by
  rcases iq with _ | ⟨i, pk | _ | ⟨_, _⟩⟩ | _
  · dsimp only [tagSyncSigFullNetQ]
    omega
  · change (encProd (encFinEnum (Fin n))
        (encSilentOption (encSum encBits (encProd encNat (encSignedChainSet n))))
        (i, some (.inl (tagSyncSigMsg k pk)))).length + 2 ≤
      (encProd (encFinEnum (Fin n))
        (encSilentOption (encSum encBits (encProd encNat (encSignedChainSet n))))
        (i, some (.inl pk))).length + 2 + 2 * (encMultiBCSid n k).length + 1
    have ht := length_tagSyncSigMsg k pk
    enc_len
  · dsimp only [tagSyncSigFullNetQ]
    omega
  · dsimp only [tagSyncSigFullNetQ]
    omega
  · dsimp only [tagSyncSigFullNetQ]
    omega

/-- Both the session key and the key-tagged single-session network query extracted from `nq` fit
within the encoded length of `nq`. -/
theorem length_tagSyncSigFullNetQ_equiv_le {n : ℕ} [NeZero n] (nq : MultiSyncSigFullNetQ n) :
    let kp := multiSyncSigFullNetQEquiv n nq
    (encMultiBCSid n kp.1).length ≤ ((multiSyncSigFullNetPort n).query nq).length ∧
      ((syncSigFullNetPort n).query (tagSyncSigFullNetQ kp.1 kp.2)).length ≤
        ((multiSyncSigFullNetPort n).query nq).length := by
  have h1 := length_multiSyncSigFullNetQEquiv_le nq
  have h2 := length_tagFullNetQ_le (multiSyncSigFullNetQEquiv n nq).1
    (multiSyncSigFullNetQEquiv n nq).2
  exact ⟨by omega, by omega⟩

private theorem cpt_untagWord (n : ℕ) [NeZero n] :
    ComputableInPolyTime (untagWord n) encBits encBits :=
  (tagDec n).computableInPolyTime.snd'

private theorem cpt_untagOpt (n : ℕ) [NeZero n] :
    ComputableInPolyTime (Option.map (untagWord n))
      (encSilentOption encBits) (encSilentOption encBits) := by
  have _ := cpt_untagWord n
  realize_ppt

private theorem cpt_untagPks (n : ℕ) [NeZero n] :
    ComputableInPolyTime (mapPks (n := n) (untagWord n)) (encSyncSigPks n) (encSyncSigPks n) :=
  ComputableInPolyTime.finFn fun i =>
    (cpt_untagOpt n).comp (ComputableInPolyTime.finFn_apply (encSilentOption encBits) i)

private theorem cpt_tagOpt (n : ℕ) :
    ComputableInPolyTime
      (fun p : MultiBCSid n × Option (List Bool) => p.2.map (tagSyncSigMsg p.1))
      (encProd (encMultiBCSid n) (encSilentOption encBits)) (encSilentOption encBits) := by
  let E := encProd (encMultiBCSid n) (encSilentOption encBits)
  have hpair : ComputableInPolyTime
      (fun q : (MultiBCSid n × Option (List Bool)) × List Bool => (q.1.1, q.2))
      (encProd E encBits) (encProd (encMultiBCSid n) encBits) := by realize_ppt [E]
  have htw : ComputableInPolyTime
      (fun q : (MultiBCSid n × Option (List Bool)) × List Bool => tagSyncSigMsg q.1.1 q.2)
      (encProd E encBits) encBits := hpair.encoding_comp
  exact (snd (encMultiBCSid n) (encSilentOption encBits)).optionMapWithInput
    (f := fun (p : MultiBCSid n × Option (List Bool)) (w : List Bool) => tagSyncSigMsg p.1 w) htw

private theorem cpt_tagSimState (m : ℕ) :
    ComputableInPolyTime
      (fun x : MultiBCSid (m + 1) × (Fin (m + 1) → SyncSigKeyPair) ×
          SyncNetState (m + 1) (SyncSignedChain (m + 1)) =>
        tagSimState x.1 ⟨x.2.1, x.2.2⟩)
      (encProd (encMultiBCSid (m + 1)) (encProd (encSyncSigKeys (m + 1)) (encSyncNetState m)))
      (encSyncSigSimRaw m) := by
  let eKN := encProd (encSyncSigKeys (m + 1)) (encSyncNetState m)
  let E := encProd (encMultiBCSid (m + 1)) eKN
  have hk := fst (encMultiBCSid (m + 1)) eKN
  have hks := (snd (encMultiBCSid (m + 1)) eKN).fst'
  have hnet := (snd (encMultiBCSid (m + 1)) eKN).snd'
  have _ : ComputableInPolyTime (fun x => tagKeys x.1 x.2.1) E (encSyncSigKeys (m + 1)) :=
    ComputableInPolyTime.finFn fun i => by
      have hi := (ComputableInPolyTime.finFn_apply encSyncSigKeyPair i).comp hks
      have hpk0 : ComputableInPolyTime (fun x => (x.2.1 i).pk) E encBits := by realize_ppt
      have hsk0 : ComputableInPolyTime (fun x => (x.2.1 i).sk) E encBits := by realize_ppt
      have _ : ComputableInPolyTime (fun x => tagSyncSigMsg x.1 (x.2.1 i).pk) E encBits :=
        (hk.prod hpk0).encoding_comp
      have _ : ComputableInPolyTime (fun x => tagSyncSigMsg x.1 (x.2.1 i).sk) E encBits :=
        (hk.prod hsk0).encoding_comp
      realize_ppt [tagKeys, tagSyncSigKeys]
  have hpks : ComputableInPolyTime (fun x => x.2.2.pks) E (encSyncSigPks (m + 1)) := by
    realize_ppt
  have _ : ComputableInPolyTime (fun x => fun i => (x.2.2.pks i).map (tagSyncSigMsg x.1))
      E (encSyncSigPks (m + 1)) :=
    ComputableInPolyTime.finFn fun i => by
      have h1 := (ComputableInPolyTime.finFn_apply (encSilentOption encBits) i).comp hpks
      have h2 := (cpt_tagOpt (m + 1)).comp (hk.prod h1)
      exact h2.of_enc_eq fun _ => rfl
  realize_ppt [tagSimState, tagNet, tagSyncSigNet]

private theorem cpt_untagNet (m : ℕ) :
    ComputableInPolyTime (untagNet (n := m + 1)) (encSyncNetState m) (encSyncNetState m) := by
  have _ := (cpt_untagPks (m + 1)).comp (by realize_ppt : ComputableInPolyTime
    SyncNetState.pks (encSyncNetState m) (encSyncSigPks (m + 1)))
  realize_ppt [untagNet]

private theorem cpt_untagFullNetR (m : ℕ) :
    ComputableInPolyTime (mapFullNetR (n := m + 1) (untagWord (m + 1)))
      (syncSigFullNetPort (m + 1)).reply (syncSigFullNetPort (m + 1)).reply := by
  let eT := encProd encNat (encProd encBool
    (encProd (encSyncSigPks (m + 1)) (encSignedChainSet (m + 1))))
  have hOut : ComputableInPolyTime (mapNetOut (n := m + 1) (untagWord (m + 1)))
      (syncNetInPort (m + 1)).reply (syncNetInPort (m + 1)).reply := by
    have hmap : ComputableInPolyTime (Option.map fun t : ℕ × Bool × _ × _ =>
        (t.1, t.2.1, mapPks (untagWord (m + 1)) t.2.2.1, t.2.2.2))
        (encSilentOption eT) (encSilentOption eT) := by
      have _ := cpt_untagPks (m + 1)
      realize_ppt
    have hto : ComputableInPolyTime (syncNetOutEquiv (m + 1))
        (syncNetInPort (m + 1)).reply (encSilentOption eT) := .of_eq fun _ => rfl
    exact ((computable_syncNetOut_symm m).comp (hmap.comp hto)).of_enc_eq fun r => by
      cases r <;> rfl
  have hOptOut : ComputableInPolyTime (Option.map (mapNetOut (n := m + 1) (untagWord (m + 1))))
      (syncNetPartyPort (m + 1)).reply (syncNetPartyPort (m + 1)).reply := by
    have _ := hOut
    realize_ppt
  let eBRR := encSum (encProd encNat (encProd encBool (encSignedChainSet (m + 1))))
    (encSum encBool encBool)
  let eBR := encSum (encSilentOption encBits) eBRR
  have hBack : ComputableInPolyTime (mapBackR (n := m + 1) (untagWord (m + 1)))
      (syncNetBackPort (m + 1)).reply (syncNetBackPort (m + 1)).reply := by
    have hto : ComputableInPolyTime (syncNetBackREquiv (m + 1))
        (syncNetBackPort (m + 1)).reply eBR := .of_eq fun _ => rfl
    have hsum := sumElim ((sumInl (encSilentOption encBits) eBRR).comp (cpt_untagOpt (m + 1)))
      (sumInr (encSilentOption encBits) eBRR)
    exact ((computable_syncNetBackR_symm m).comp (hsum.comp hto)).of_enc_eq fun r => by
      cases r <;> rfl
  exact (sumElim (sumInl _ _)
    ((sumInr _ _).comp (sumElim ((sumInl _ _).comp hOptOut) ((sumInr _ _).comp hBack)))).of_enc_eq
    fun r => by rcases r with _ | _ | _ <;> rfl

/-- `tagSyncSigFullNetQ` is computable in polynomial time for every `n ≥ 1`. -/
theorem computable_tagSyncSigFullNetQ (n : ℕ) [NeZero n] :
    ComputableInPolyTime (fun p : MultiBCSid n × SyncSigFullNetQ n => tagSyncSigFullNetQ p.1 p.2)
      (encProd (encMultiBCSid n) (syncSigFullNetPort n).query) (syncSigFullNetPort n).query := by
  let eK := encMultiBCSid n
  let RP := ℕ × Finset (SyncSignedChain n)
  let OS := Option (List Bool ⊕ RP)
  let InP := MultiBCSid n × SyncNetIn (SyncSignedChain n)
  let eRP := encProd encNat (encSignedChainSet n)
  let eS := encSum encBits eRP
  let eIn := encProd eK (syncNetInPort n).query
  have htagIn : ComputableInPolyTime (fun p : InP => tagNetIn p.1 p.2)
      eIn (syncNetInPort n).query := by
    have hopt : ComputableInPolyTime (fun p : InP => syncNetInEquiv n p.2)
        eIn (encSilentOption eS) := (snd eK _).of_enc_eq fun _ => rfl
    have hpair : ComputableInPolyTime (fun q : InP × List Bool => (q.1.1, q.2))
        (encProd eIn encBits) (encProd eK encBits) := by realize_ppt [eIn]
    have htw : ComputableInPolyTime (fun q : InP × List Bool => tagSyncSigMsg q.1.1 q.2)
        (encProd eIn encBits) encBits := hpair.encoding_comp
    have hSL : ComputableInPolyTime (fun q : InP × List Bool =>
        (some (.inl (tagSyncSigMsg q.1.1 q.2)) : OS)) (encProd eIn encBits) (encSilentOption eS) :=
      by realize_ppt [eS]
    have hSR : ComputableInPolyTime (fun q : InP × RP => (some (.inr q.2) : OS))
        (encProd eIn eRP) (encSilentOption eS) := by realize_ppt [eS]
    have hsome := sumElimSnd
      (left := fun (p : InP) (pk : List Bool) => (some (.inl (tagSyncSigMsg p.1 pk)) : OS))
      (right := fun (_ : InP) (rp : RP) => (some (.inr rp) : OS)) hSL hSR
    have hsym : ComputableInPolyTime (syncNetInEquiv n).symm (encSilentOption eS)
        (syncNetInPort n).query :=
      .of_eq fun x => congrArg (encSilentOption eS) ((syncNetInEquiv n).apply_symm_apply x)
    exact (hsym.comp (hopt.optionElimWithInput
      (body := fun (p : InP) (s : List Bool ⊕ RP) =>
        s.elim (fun pk => (some (.inl (tagSyncSigMsg p.1 pk)) : OS)) (fun rp => some (.inr rp)))
      (const none) hsome)).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
  let PQ := Fin n × SyncNetIn (SyncSignedChain n)
  let BQ := SyncNetBackQ n (SyncSignedChain n)
  have hP : ComputableInPolyTime (fun p : MultiBCSid n × PQ =>
      (Sum.inr (Sum.inl (p.2.1, tagNetIn p.1 p.2.2)) : SyncSigFullNetQ n))
      (encProd eK (syncNetPartyPort n).query) (syncSigFullNetPort n).query := by
    have _ : ComputableInPolyTime (fun p : MultiBCSid n × PQ => tagNetIn p.1 p.2.2)
        (encProd eK (syncNetPartyPort n).query) (syncNetInPort n).query :=
      htagIn.comp ((fst eK _).prod (snd eK _).snd')
    realize_ppt [syncSigFullNetPort, syncNetPartyPort, WordPort.sum, WordPort.party]
  have hB : ComputableInPolyTime (fun p : MultiBCSid n × BQ =>
      (Sum.inr (Sum.inr p.2) : SyncSigFullNetQ n))
      (encProd eK (syncNetBackPort n).query) (syncSigFullNetPort n).query := by
    realize_ppt [syncSigFullNetPort, WordPort.sum]
  have hL : ComputableInPolyTime (fun p : MultiBCSid n × SyncSigNetQ n =>
      (Sum.inl p.2 : SyncSigFullNetQ n))
      (encProd eK (syncSigProtoNetPort n).query) (syncSigFullNetPort n).query := by
    realize_ppt [syncSigFullNetPort, WordPort.sum]
  have hR := sumElimSnd
    (left := fun (k : MultiBCSid n) (pq : PQ) =>
      (Sum.inr (Sum.inl (pq.1, tagNetIn k pq.2)) : SyncSigFullNetQ n))
    (right := fun (_ : MultiBCSid n) (bq : BQ) => (Sum.inr (Sum.inr bq) : SyncSigFullNetQ n)) hP hB
  exact (sumElimSnd
    (left := fun (_ : MultiBCSid n) (q : SyncSigNetQ n) => (Sum.inl q : SyncSigFullNetQ n))
    (right := fun (k : MultiBCSid n) (q : PQ ⊕ BQ) =>
      q.elim (fun pq => Sum.inr (Sum.inl (pq.1, tagNetIn k pq.2)))
        (fun bq => Sum.inr (Sum.inr bq))) hL hR).of_enc_eq fun ⟨_, q⟩ => by
    rcases q with _ | ⟨_, _ | _ | _⟩ | _ <;> rfl

/-- `untagSyncSigFullNetR` is computable in polynomial time for every `m + 1 ≥ 1`. -/
theorem computable_untagSyncSigFullNetR (m : ℕ) :
    ComputableInPolyTime (untagSyncSigFullNetR (m + 1))
      (syncSigFullNetPort (m + 1)).reply (syncSigFullNetPort (m + 1)).reply :=
  cpt_untagFullNetR m

/-- `multiSyncSigFullNetQEquiv n` is computable in polynomial time for every `n ≥ 1`. -/
theorem computable_multiSyncSigFullNetQEquiv (n : ℕ) [NeZero n] :
    ComputableInPolyTime (multiSyncSigFullNetQEquiv n)
      (multiSyncSigFullNetPort n).query
      (encProd (encMultiBCSid n) (syncSigFullNetPort n).query) := by
  let eOut := encProd (encMultiBCSid n) (syncSigFullNetPort n).query
  have hL : ComputableInPolyTime (fun q : MultiSyncSigNetQ n =>
      (q.1, (Sum.inl q.2 : SyncSigFullNetQ n))) (multiSyncSigProtoNetPort n).query eOut := by
    realize_ppt [eOut, multiSyncSigProtoNetPort, syncSigFullNetPort, multiBCKeyedPort, WordPort.sum]
  have hRL : ComputableInPolyTime (fun q : Fin n × MultiSyncNetIn n (SyncSignedChain n) =>
      (q.2.1, (Sum.inr (Sum.inl (q.1, q.2.2)) : SyncSigFullNetQ n)))
      (multiSyncNetPartyPort n).query eOut := by
    realize_ppt [eOut, multiSyncNetPartyPort, multiSyncNetInPort, syncSigFullNetPort,
      syncNetPartyPort, multiBCKeyedPort, WordPort.sum, WordPort.party]
  have hRR : ComputableInPolyTime (fun q : MultiSyncNetBackQ n (SyncSignedChain n) =>
      (q.1, (Sum.inr (Sum.inr q.2) : SyncSigFullNetQ n)))
      (multiSyncNetBackPort n).query eOut := by
    realize_ppt [eOut, multiSyncNetBackPort, syncSigFullNetPort, multiBCKeyedPort, WordPort.sum]
  exact (sumElim hL (sumElim hRL hRR)).of_enc_eq fun nq => by
    rcases nq with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> rfl

/-- `multiSyncSigNetQFits` is computable in polynomial time for every `n ≥ 1`. -/
theorem computable_multiSyncSigNetQFits (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : (Finset (Fin n) × ℕ) × MultiSyncSigFullNetQ n =>
        multiSyncSigNetQFits p.1.1 p.1.2 p.2)
      (encProd (encProd (encFinite (Finset (Fin n))) encNat) (multiSyncSigFullNetPort n).query)
      encBool := by
  let eC := encProd (encFinite (Finset (Fin n))) encNat
  have hL : ComputableInPolyTime (fun p : (Finset (Fin n) × ℕ) × MultiSyncSigNetQ n =>
      decide (p.2.1.sid < p.1.2) && !decide (syncSigNetQEquiv n p.2.2 ∈ p.1.1))
      (encProd eC (multiSyncSigProtoNetPort n).query) encBool := by
    have hf := fst eC (multiSyncSigProtoNetPort n).query
    have hs := snd eC (multiSyncSigProtoNetPort n).query
    have hi : ComputableInPolyTime (fun p : _ × MultiSyncSigNetQ n => syncSigNetQEquiv n p.2.2)
        _ (encFinEnum (Fin n)) := hs.snd'.of_enc_eq fun _ => rfl
    have _ := ComputableInPolyTime.binary_lt' (computable_multiBCSid_sid hs.fst') hf.snd'
    have _ := computable_finset_mem hf.fst' hi
    realize_ppt
  have hRL : ComputableInPolyTime
      (fun p : (Finset (Fin n) × ℕ) × (Fin n × MultiSyncNetIn n (SyncSignedChain n)) =>
        let inp := p.2.2
        decide (inp.1.sid < p.1.2) && decide (p.2.1 ∈ p.1.1))
      (encProd eC (multiSyncNetPartyPort n).query) encBool := by
    have hf := fst eC (multiSyncNetPartyPort n).query
    have hs := snd eC (multiSyncNetPartyPort n).query
    have _ := ComputableInPolyTime.binary_lt' (computable_multiBCSid_sid hs.snd'.fst') hf.snd'
    have _ := computable_finset_mem hf.fst' hs.fst'
    realize_ppt
  have hRR : ComputableInPolyTime
      (fun p : (Finset (Fin n) × ℕ) × MultiSyncNetBackQ n (SyncSignedChain n) =>
        decide (p.2.1.sid < p.1.2))
      (encProd eC (multiSyncNetBackPort n).query) encBool :=
    ComputableInPolyTime.binary_lt'
      (computable_multiBCSid_sid (snd eC _).fst') (fst eC _).snd'
  have hR := sumElimSnd
    (left := fun (c : Finset (Fin n) × ℕ) (pq : Fin n × MultiSyncNetIn n (SyncSignedChain n)) =>
      decide (pq.2.1.sid < c.2) && decide (pq.1 ∈ c.1))
    (right := fun (c : Finset (Fin n) × ℕ) (bq : MultiSyncNetBackQ n (SyncSignedChain n)) =>
      decide (bq.1.sid < c.2)) hRL hRR
  exact (sumElimSnd
    (left := fun (c : Finset (Fin n) × ℕ) (q : MultiSyncSigNetQ n) =>
      decide (q.1.sid < c.2) && !decide (syncSigNetQEquiv n q.2 ∈ c.1))
    (right := fun (c : Finset (Fin n) × ℕ)
        (q : (Fin n × MultiSyncNetIn n (SyncSignedChain n)) ⊕
          MultiSyncNetBackQ n (SyncSignedChain n)) =>
      q.elim (fun pq => decide (pq.2.1.sid < c.2) && decide (pq.1 ∈ c.1))
        (fun bq => decide (bq.1.sid < c.2)))
    hL hR).of_enc_eq fun ⟨⟨C, _⟩, nq⟩ => by
    rcases nq with ⟨_, ⟨i⟩⟩ | ⟨i, _, _⟩ | ⟨_, _⟩
    · by_cases hi : i ∈ C <;> simp [multiSyncSigNetQFits, syncSigNetQEquiv, hi]
    · by_cases hi : i ∈ C <;> simp [multiSyncSigNetQFits, hi]
    · simp [multiSyncSigNetQFits]

/-- `multiSyncSigNetReject` is computable in polynomial time for every `n ≥ 1`. -/
theorem computable_multiSyncSigNetReject (n : ℕ) [NeZero n] :
    ComputableInPolyTime (multiSyncSigNetReject (n := n))
      (multiSyncSigFullNetPort n).query (multiSyncSigFullNetPort n).reply := by
  let eFin := encFinEnum (Fin n)
  let eSum := encSum eFin (encSum eFin (encProd eFin (encSyncSignedChain n)))
  let eR := (syncNetBackPort n).reply
  have hopt : ComputableInPolyTime (syncNetBackQEquiv n)
      (syncNetBackPort n).query (encSilentOption eSum) := .of_eq fun _ => rfl
  have hsome : ComputableInPolyTime
      (fun s : Fin n ⊕ (Fin n ⊕ (Fin n × SyncSignedChain n)) =>
        s.elim (fun _ => SyncNetBackR.key none)
          (fun t => t.elim (fun _ => SyncNetBackR.partyView 0 false ∅)
            (fun _ => SyncNetBackR.injected false)))
      eSum eR :=
    sumElim (const (SyncNetBackR.key none))
      (sumElim (const (SyncNetBackR.partyView 0 false ∅)) (const (SyncNetBackR.injected false)))
  have hback : ComputableInPolyTime (syncNetBackReject (n := n) (W := SyncSignedChain n))
      (syncNetBackPort n).query eR :=
    (hopt.optionElimWithInput
      (body := fun _ s => s.elim (fun _ => SyncNetBackR.key none)
        (fun t => t.elim (fun _ => SyncNetBackR.partyView 0 false ∅)
          (fun _ => SyncNetBackR.injected false)))
      (const (SyncNetBackR.advanced false)) (hsome.comp (snd _ _))).of_enc_eq fun bq => by
      cases bq <;> rfl
  have hRR : ComputableInPolyTime
      (fun p : MultiSyncNetBackQ n (SyncSignedChain n) =>
        (Sum.inr (Sum.inr (syncNetBackReject p.2)) : SyncSigFullNetR n))
      (multiSyncNetBackPort n).query (multiSyncSigFullNetPort n).reply := by
    have _ := hback.comp (snd (encMultiBCSid n) (syncNetBackPort n).query)
    realize_ppt [multiSyncSigFullNetPort, WordPort.sum]
  exact (sumElim (const (Sum.inl SyncSigNetR.ack : SyncSigFullNetR n))
    (sumElim (const (Sum.inr (Sum.inl none) : SyncSigFullNetR n)) hRR)).of_enc_eq fun nq => by
    rcases nq with _ | _ | ⟨_, _⟩ <;> rfl

/-- `filterSyncSigOut` is computable in polynomial time (with binary `encNat` payload cap) for every
`n ≥ 1`. -/
theorem computable_filterSyncSigOut (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : ℕ × SyncSigOut n (List Bool) => filterSyncSigOut p.1 p.2)
      (encProd encNat (syncSigInPort n).reply) (syncSigInPort n).reply := by
  let eP := encProd encNat (encChainSet n)
  let E := encProd encNat (syncSigInPort n).reply
  have hopt : ComputableInPolyTime (fun p : ℕ × SyncSigOut n (List Bool) =>
      syncSigOutEquiv n p.2) E (encSilentOption eP) := (snd encNat _).of_enc_eq fun _ => rfl
  let E₂ := encProd E eP
  have hch : ComputableInPolyTime (syncSigChainEquiv n) (encSyncSigChain n)
      (encProd encBits (encList (encFinEnum (Fin n)))) := .of_eq fun _ => rfl
  have hmsg : ComputableInPolyTime (fun q : _ × SyncSigChain n (List Bool) => q.2.msg)
      (encProd E₂ (encSyncSigChain n)) encBits :=
    (hch.comp (snd E₂ (encSyncSigChain n))).fst'
  have hpred : ComputableInPolyTime
      (fun q : _ × SyncSigChain n (List Bool) =>
        let p := q.1.1
        decide (q.2.msg.length ≤ p.1))
      (encProd E₂ (encSyncSigChain n)) encBool :=
    ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hmsg))
      (fst E₂ _).fst'.fst'
  have hset := computable_sortedFinset_filter
    (p := fun (x : (ℕ × SyncSigOut n (List Bool)) × (ℕ × Finset (SyncSigChain n (List Bool))))
      (ch : SyncSigChain n (List Bool)) => decide (ch.msg.length ≤ x.1.1))
    (snd E eP).snd' hpred
  have hsome : ComputableInPolyTime
      (fun q : (ℕ × SyncSigOut n (List Bool)) × (ℕ × Finset (SyncSigChain n (List Bool))) =>
        some (q.2.1, q.2.2.filter fun ch => decide (ch.msg.length ≤ q.1.1) = true))
      E₂ (encSilentOption eP) := by realize_ppt [E₂, eP]
  have hsym : ComputableInPolyTime (syncSigOutEquiv n).symm (encSilentOption eP)
      (syncSigInPort n).reply :=
    .of_eq fun x => congrArg (encSilentOption eP) ((syncSigOutEquiv n).apply_symm_apply x)
  exact (hsym.comp (hopt.optionElimWithInput
    (body := fun (p : ℕ × SyncSigOut n (List Bool))
        (rc : ℕ × Finset (SyncSigChain n (List Bool))) =>
      some (rc.1, rc.2.filter fun ch => decide (ch.msg.length ≤ p.1) = true))
    (const none) hsome)).of_enc_eq fun ⟨_, o⟩ => by
    cases o <;> simp [filterSyncSigOut, syncSigOutEquiv]

private theorem cpt_filterSyncSigOutOpt (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : ℕ × Option (SyncSigOut n (List Bool)) => p.2.map (filterSyncSigOut p.1))
      (encProd encNat (syncSigPartyPort n).reply) (syncSigPartyPort n).reply := by
  refine (snd encNat (syncSigPartyPort n).reply).optionMapWithInput
    (f := fun (p : ℕ × Option (SyncSigOut n (List Bool))) o => filterSyncSigOut p.1 o) ?_
  exact (computable_filterSyncSigOut n).comp (by realize_ppt : ComputableInPolyTime
    (fun q : (ℕ × Option (SyncSigOut n (List Bool))) × SyncSigOut n (List Bool) => (q.1.1, q.2))
    (encProd (encProd encNat (syncSigPartyPort n).reply) (syncSigInPort n).reply) _)

private theorem cpt_liftIdealQ (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : MultiBCSid n × SyncSigIdealQ n => multiSyncSigLiftIdealQ p.1 p.2)
      (encProd (encMultiBCSid n) (syncSigIdealNetPort n).query)
      (multiSyncSigIdealNetPort n).query :=
  (sumElimSnd (ed := (multiSyncSigIdealNetPort n).query)
    (left := fun k (pq : Fin n × SyncSigIn n (List Bool)) =>
      (Sum.inl (pq.1, (k, pq.2)) : MultiSyncSigIdealQ n)) (right := fun k bq => Sum.inr (k, bq))
    (by realize_ppt [multiSyncSigIdealNetPort, multiSyncSigPartyPort, syncSigPartyPort,
      DolevStrong.multiSyncSigInPort, multiBCKeyedPort, WordPort.sum, WordPort.party])
    (by realize_ppt [multiSyncSigIdealNetPort, multiSyncSigBackPort, multiBCKeyedPort,
      WordPort.sum])).of_enc_eq fun ⟨_, q⟩ => by rcases q with ⟨_, _⟩ | _ <;> rfl

noncomputable section

private def clampKeys (S : WordSignatureScheme) (n κ : ℕ) (keys : Fin n → SyncSigKeyPair) :
    SyncSigBoundedKeys S n κ where
  keys i := ⟨clampWord (syncSigKeyBound S κ) (keys i).pk,
    clampWord (syncSigKeyBound S κ) (keys i).sk⟩
  bounded _ := ⟨length_clampWord_le _ _, length_clampWord_le _ _⟩

private theorem clampKeys_of_bounded {S : WordSignatureScheme} {n κ : ℕ}
    (bk : SyncSigBoundedKeys S n κ) : clampKeys S n κ bk.keys = bk := by
  ext i
  obtain ⟨h1, h2⟩ := bk.bounded i
  cases h : bk.keys i
  simp [clampKeys, h, clampWord_of_le (h ▸ h1), clampWord_of_le (h ▸ h2)]

private theorem cpt_clampKeys (S : WordSignatureScheme) (n : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × (Fin n → SyncSigKeyPair) => (clampKeys S n p.1 p.2).keys)
      (encProd encUnary (encSyncSigKeys n)) (encSyncSigKeys n) := by
  let E := encProd encUnary (encSyncSigKeys n)
  have hb := (computable_syncSigKeyBound S).comp (fst encUnary (encSyncSigKeys n))
  exact ComputableInPolyTime.finFn fun i => by
    have hi := (ComputableInPolyTime.finFn_apply encSyncSigKeyPair i).comp
      (snd encUnary (encSyncSigKeys n))
    have _ := computableInPolyTime_clampWord hb
      (by realize_ppt : ComputableInPolyTime (fun p => (p.2 i).pk) E encBits)
    have _ := computableInPolyTime_clampWord hb
      (by realize_ppt : ComputableInPolyTime (fun p => (p.2 i).sk) E encBits)
    realize_ppt [clampKeys]

/-! ### Shared keyed potential-padded session-table codec and growth bounds -/

private abbrev NetTbl (m : ℕ) : Type :=
  List (MultiBCSid (m + 1) × SyncNetState (m + 1) (SyncSignedChain (m + 1)))

private abbrev RawTbl (m : ℕ) : Type := List (MultiBCSid (m + 1) × List Bool)

private abbrev rawTblDec (m : ℕ) : Decoder (encMultiBCRawTable (m + 1)) :=
  Decoder.list ((multiBCSidDecoder (m + 1)).pair Decoder.bits)

private def encEntryWord (m rounds cS dS : ℕ) (keys : Fin (m + 1) → SyncSigKeyPair)
    (k : MultiBCSid (m + 1)) (net : SyncNetState (m + 1) (SyncSignedChain (m + 1))) : List Bool :=
  encSyncSigSimPadded m rounds cS dS (tagSimState k ⟨keys, net⟩)

private def decEntryRaw (m : ℕ) (w : List Bool) : SyncSigSimState (m + 1) :=
  (((syncSigSimRawDecoder m).pair Decoder.unary).decode w).1

private theorem decEntryRaw_enc (m rounds cS dS : ℕ) (keys : Fin (m + 1) → SyncSigKeyPair)
    (k : MultiBCSid (m + 1)) (net : SyncNetState (m + 1) (SyncSignedChain (m + 1))) :
    decEntryRaw m (encEntryWord m rounds cS dS keys k net) = tagSimState k ⟨keys, net⟩ :=
  congrArg Prod.fst (((syncSigSimRawDecoder m).pair Decoder.unary).decode_enc
    (tagSimState k ⟨keys, net⟩, _))

private def encNetTblRaw (m rounds cS dS : ℕ) (keys : Fin (m + 1) → SyncSigKeyPair)
    (tbl : NetTbl m) : RawTbl m :=
  tbl.map fun e => (e.1, encEntryWord m rounds cS dS keys e.1 e.2)

private def decNetTbl (m : ℕ) (raw : RawTbl m) : NetTbl m :=
  raw.map fun e => (e.1, untagNet (decEntryRaw m e.2).net)

private theorem decNetTbl_enc (m rounds cS dS : ℕ) (keys : Fin (m + 1) → SyncSigKeyPair)
    (tbl : NetTbl m) :
    decNetTbl m (encNetTblRaw m rounds cS dS keys tbl) = tbl := by
  rw [decNetTbl, encNetTblRaw, List.map_map]
  conv_rhs => rw [← List.map_id tbl]
  exact List.map_congr_left fun ⟨k, net⟩ _ => by
    simp [decEntryRaw_enc, tagSimState, untagNet_tagNet]

private theorem cpt_decEntryRaw (m : ℕ) :
    ComputableInPolyTime (decEntryRaw m) encBits (encSyncSigSimRaw m) :=
  ((syncSigSimRawDecoder m).pair Decoder.unary).computableInPolyTime.fst'

private theorem cpt_encEntryWord {m rounds cS dS : ℕ}
    (hpad : ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
      (encSyncSigSimRaw m) (encSyncSigSimPadded m rounds cS dS)) :
    ComputableInPolyTime
      (fun x : MultiBCSid (m + 1) × (Fin (m + 1) → SyncSigKeyPair) ×
          SyncNetState (m + 1) (SyncSignedChain (m + 1)) =>
        encEntryWord m rounds cS dS x.2.1 x.1 x.2.2)
      (encProd (encMultiBCSid (m + 1)) (encProd (encSyncSigKeys (m + 1)) (encSyncNetState m)))
      encBits :=
  (hpad.comp (cpt_tagSimState m)).encoding_comp

private theorem cpt_normNetTblRaw {m rounds cS dS : ℕ}
    (hpad : ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
      (encSyncSigSimRaw m) (encSyncSigSimPadded m rounds cS dS)) :
    ComputableInPolyTime
      (fun p : (Fin (m + 1) → SyncSigKeyPair) × RawTbl m =>
        encNetTblRaw m rounds cS dS p.1 (decNetTbl m p.2))
      (encProd (encSyncSigKeys (m + 1)) (encMultiBCRawTable (m + 1)))
      (encMultiBCRawTable (m + 1)) := by
  let E := encProd (encSyncSigKeys (m + 1)) (encMultiBCRawTable (m + 1))
  let eEnt := encProd (encMultiBCSid (m + 1)) encBits
  have hnet : ComputableInPolyTime (fun q : _ × (MultiBCSid (m + 1) × List Bool) =>
      untagNet (decEntryRaw m q.2.2).net) (encProd E eEnt) (encSyncNetState m) :=
    (cpt_untagNet m).comp ((by realize_ppt : ComputableInPolyTime SyncSigSimState.net
      (encSyncSigSimRaw m) (encSyncNetState m)).comp ((cpt_decEntryRaw m).comp (snd E eEnt).snd'))
  have hval := (cpt_encEntryWord hpad).comp
    ((snd E eEnt).fst'.prod ((fst E eEnt).fst'.prod hnet))
  exact (ComputableInPolyTime.mapWithInput
    (f := fun (p : (Fin (m + 1) → SyncSigKeyPair) × RawTbl m)
        (e : MultiBCSid (m + 1) × List Bool) =>
      (e.1, encEntryWord m rounds cS dS p.1 e.1 (untagNet (decEntryRaw m e.2).net)))
    (snd (encSyncSigKeys (m + 1)) (encMultiBCRawTable (m + 1)))
    ((snd E eEnt).fst'.prod hval)).of_enc_eq fun _ => by
    simp [encNetTblRaw, decNetTbl, List.map_map, Function.comp_def]

private def netInitConst (m : ℕ) : ℕ :=
  Finset.univ.sup fun C₀ : Finset (Fin (m + 1)) => (encSyncNetState m { corrupt := C₀ }).length

private def initEntryBound (m rounds cS dS kB kLen : ℕ) : ℕ :=
  let keysB := (m + 1) * (12 * kLen + 6 * kB + 9)
  let rawB := 2 * keysB + netInitConst m + 1
  let resB := cS * 2 ^ dS * (2 * keysB + 2) ^ (2 * dS)
  (syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds + 1) * (2 * rawB + 1 + resB)

private theorem length_initEntry_le {S : WordSignatureScheme} {m rounds cS dS κ : ℕ}
    (bk : SyncSigBoundedKeys S (m + 1) κ) (k : MultiBCSid (m + 1)) (C₀ : Finset (Fin (m + 1))) :
    (encEntryWord m rounds cS dS bk.keys k { corrupt := C₀ }).length ≤
      initEntryBound m rounds cS dS (syncSigKeyBound S κ) (encMultiBCSid (m + 1) k).length := by
  set kB := syncSigKeyBound S κ
  set kLen := (encMultiBCSid (m + 1) k).length
  set keysB := (m + 1) * (12 * kLen + 6 * kB + 9)
  have hkeys : (encSyncSigKeys (m + 1) (tagKeys k bk.keys)).length ≤ keysB := by
    rw [encSyncSigKeys, length_encFinFn]
    refine (Finset.sum_le_sum (g := fun _ => 12 * kLen + 6 * kB + 9) fun i _ => ?_).trans_eq
      (by simp [keysB])
    obtain ⟨hpk, hsk⟩ := bk.bounded i
    have h1 := length_tagSyncSigMsg k (bk.keys i).pk
    have h2 := length_tagSyncSigMsg k (bk.keys i).sk
    have hkp : (encSyncSigKeyPair (tagKeys k bk.keys i)).length =
        2 * (tagSyncSigMsg k (bk.keys i).pk).length +
          (tagSyncSigMsg k (bk.keys i).sk).length + 1 := by
      enc_len [tagSyncSigKeys, encSyncSigKeyPair_apply, encSyncSigKeyPairFields]
    omega
  have hnet : (encSyncNetState m { corrupt := C₀ }).length ≤ netInitConst m :=
    Finset.le_sup (f := fun C : Finset (Fin (m + 1)) =>
      (encSyncNetState m { corrupt := C }).length) (Finset.mem_univ C₀)
  let s₀ : SyncSigSimState (m + 1) := ⟨tagKeys k bk.keys, { corrupt := C₀ }⟩
  have hraw : (encSyncSigSimRaw m s₀).length ≤ 2 * keysB + netInitConst m + 1 := by
    have hr : (encSyncSigSimRaw m s₀).length =
        2 * (encSyncSigKeys (m + 1) s₀.keys).length + (encSyncNetState m s₀.net).length + 1 := by
      enc_len [encSyncSigSimRaw_apply, encSyncSigSimRawFields, encSyncSigKeys]
    dsimp only [s₀] at hr ⊢
    omega
  have hst : syncNetStepsLeft rounds s₀.net ≤ syncNetMaxSteps (m + 1) rounds := by
    simp only [s₀, syncNetStepsLeft, syncNetMaxSteps, Nat.sub_zero, Bool.false_eq_true,
      ↓reduceIte, Option.isSome_none, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    split_ifs <;> omega
  have hpow : syncSigStepFactor (m + 1) ^ syncNetStepsLeft rounds s₀.net ≤
      syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds :=
    Nat.pow_le_pow_right (Nat.mul_pos (by decide) (Nat.succ_pos _)) hst
  have hres : syncSigKeyReserve (m + 1) cS dS s₀.keys ≤
      cS * 2 ^ dS * (2 * keysB + 2) ^ (2 * dS) := by
    dsimp only [syncSigKeyReserve, s₀]
    gcongr
  change (encProd (encSyncSigSimRaw m) encUnary
    (s₀, syncSigPadTail (encSyncSigSimRaw m) SyncSigSimState.keys SyncSigSimState.net
      rounds cS dS s₀)).length ≤ _
  rw [length_encProd, encUnary_apply, List.length_replicate, syncSigPadTail]
  set P := syncSigStepFactor (m + 1) ^ syncNetStepsLeft rounds s₀.net
  set PM := syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds
  set rB := 2 * (2 * keysB + netInitConst m + 1) + 1
  set resB := cS * 2 ^ dS * (2 * keysB + 2) ^ (2 * dS)
  have h1 := Nat.mul_le_mul ((Nat.sub_le P 1).trans hpow)
    (by omega : 2 * (encSyncSigSimRaw m s₀).length + 1 ≤ rB)
  have h2 := Nat.mul_le_mul hpow hres
  have h3 : (PM + 1) * (rB + resB) = PM * rB + PM * resB + rB + resB := by ring
  change 2 * (encSyncSigSimRaw m s₀).length + 1 +
      ((P - 1) * (2 * (encSyncSigSimRaw m s₀).length + 1) +
        P * syncSigKeyReserve (m + 1) cS dS s₀.keys) ≤ (PM + 1) * (rB + resB)
  omega

private abbrev encMetaRaw {M : Type} (m : ℕ) (eM : M ↪ List Bool) :=
  encProd (encProd (encSyncSigKeys (m + 1)) eM) (encMultiBCRawTable (m + 1))

private def metaRawDec {M : Type} (m : ℕ) {eM : M ↪ List Bool} (dM : Decoder eM) :
    Decoder (encMetaRaw m eM) :=
  ((Decoder.finFn (m + 1) syncSigKeyPairDecoder).pair dM).pair (rawTblDec m)

private def unpackMetaRaw {M : Type} (S : WordSignatureScheme) (m rounds cS dS : ℕ)
    {eM : M ↪ List Bool} (dM : Decoder eM) (κ : ℕ) (w : List Bool) :
    ((Fin (m + 1) → SyncSigKeyPair) × M) × RawTbl m :=
  let t := (metaRawDec m dM).decode w
  let ks := (clampKeys S (m + 1) κ t.1.1).keys
  ((ks, t.1.2), encNetTblRaw m rounds cS dS ks (decNetTbl m t.2))

private def metaTblCodec {M σ : Type} (S : WordSignatureScheme) (m rounds cS dS κ : ℕ)
    {eM : M ↪ List Bool} (dM : Decoder eM)
    (eqv : σ ≃ SyncSigBoundedKeys S (m + 1) κ × M × NetTbl m) : WordCodec σ :=
  let toW (s : σ) : List Bool :=
    let t := eqv s
    encMetaRaw m eM ((t.1.keys, t.2.1), encNetTblRaw m rounds cS dS t.1.keys t.2.2)
  let ofW (w : List Bool) : σ :=
    let t := (metaRawDec m dM).decode w
    eqv.symm (clampKeys S (m + 1) κ t.1.1, t.1.2, decNetTbl m t.2)
  have hleft : ∀ s, ofW (toW s) = s := fun s => by
    dsimp only [ofW, toW]
    rw [(metaRawDec m dM).decode_enc, clampKeys_of_bounded, decNetTbl_enc, eqv.symm_apply_apply]
  { enc := ⟨toW, Function.LeftInverse.injective hleft⟩
    decode := ofW
    decode_enc := hleft }

private theorem cpt_metaTbl_unpack {M : Type} (S : WordSignatureScheme) {m rounds cS dS : ℕ}
    {eM : M ↪ List Bool} (dM : Decoder eM)
    (hpad : ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
      (encSyncSigSimRaw m) (encSyncSigSimPadded m rounds cS dS)) :
    ComputableInPolyTime
      (fun x : PPTParam (m + 1) × List Bool => unpackMetaRaw S m rounds cS dS dM x.1.secParam x.2)
      (encProd (encPPTParam (m + 1)) encBits) (encMetaRaw m eM) := by
  let E := encProd (encPPTParam (m + 1)) encBits
  have hκ : ComputableInPolyTime (fun x : PPTParam (m + 1) × List Bool => x.1.secParam)
      E encUnary := by realize_ppt
  have hd : ComputableInPolyTime (fun x : PPTParam (m + 1) × List Bool =>
      (metaRawDec m dM).decode x.2) E (encMetaRaw m eM) :=
    (metaRawDec m dM).computableInPolyTime.comp (snd (encPPTParam (m + 1)) encBits)
  have hks : ComputableInPolyTime (fun x : PPTParam (m + 1) × List Bool =>
      (clampKeys S (m + 1) x.1.secParam ((metaRawDec m dM).decode x.2).1.1).keys)
      E (encSyncSigKeys (m + 1)) :=
    (cpt_clampKeys S (m + 1)).comp (hκ.prod hd.fst'.fst')
  have hpair := hks.prod hd.snd'
  have htbl := (cpt_normNetTblRaw hpad).comp hpair
  have hall := (hks.prod hd.fst'.snd').prod htbl
  exact hall.of_enc_eq fun _ => rfl

private theorem encMetaRaw_upsert {M : Type} {m rounds cS dS : ℕ} {eM : M ↪ List Bool}
    (ks : Fin (m + 1) → SyncSigKeyPair) (md : M) (tbl : NetTbl m)
    (k : MultiBCSid (m + 1)) (net' : SyncNetState (m + 1) (SyncSignedChain (m + 1))) :
    encMetaRaw m eM ((ks, md),
        upsertAssoc k (encEntryWord m rounds cS dS ks k net')
          (encNetTblRaw m rounds cS dS ks tbl)) =
      encMetaRaw m eM ((ks, md),
        encNetTblRaw m rounds cS dS ks (upsertAssoc k net' tbl)) :=
  congrArg (fun t => encMetaRaw m eM ((ks, md), t))
    (map_pair_upsertAssoc (encEntryWord m rounds cS dS ks) k net' tbl).symm

private def metaTblGrowth (S : WordSignatureScheme) (m rounds cS dS κ qB g : ℕ) : ℕ :=
  4 * qB + 2 * initEntryBound m rounds cS dS (syncSigKeyBound S κ) qB + 2 * g + 3

private theorem length_metaTbl_upsert_le {M : Type} {S : WordSignatureScheme}
    {m rounds cS dS κ qB g : ℕ} {eM : M ↪ List Bool} (bk : SyncSigBoundedKeys S (m + 1) κ)
    (md : M) (tbl : NetTbl m) (k : MultiBCSid (m + 1)) (C₀ : Finset (Fin (m + 1)))
    (net' : SyncNetState (m + 1) (SyncSignedChain (m + 1)))
    (hk : (encMultiBCSid (m + 1) k).length ≤ qB)
    (hstep : (encEntryWord m rounds cS dS bk.keys k net').length ≤
      (encEntryWord m rounds cS dS bk.keys k ((tbl.lookup k).getD { corrupt := C₀ })).length + g) :
    (encMetaRaw m eM ((bk.keys, md),
        encNetTblRaw m rounds cS dS bk.keys (upsertAssoc k net' tbl))).length ≤
      (encMetaRaw m eM ((bk.keys, md), encNetTblRaw m rounds cS dS bk.keys tbl)).length +
        metaTblGrowth S m rounds cS dS κ qB g := by
  let raw := encNetTblRaw m rounds cS dS bk.keys tbl
  let ew := encEntryWord m rounds cS dS bk.keys k
  have hlk : (raw.lookup k).getD (ew { corrupt := C₀ }) =
      ew ((tbl.lookup k).getD { corrupt := C₀ }) := by
    rw [show raw.lookup k = (tbl.lookup k).map ew from
      lookup_map_pair (encEntryWord m rounds cS dS bk.keys) tbl k]
    cases tbl.lookup k <;> rfl
  have hinit : (ew { corrupt := C₀ }).length ≤
      initEntryBound m rounds cS dS (syncSigKeyBound S κ) qB :=
    (length_initEntry_le bk k C₀).trans (by
      dsimp only [initEntryBound]
      gcongr)
  have htbl := length_encMultiBCTable_upsertAssoc_le (fun _ => encBits) raw k
    (ew { corrupt := C₀ }) (ew net') hinit (by simpa [hlk] using hstep)
  have hraw_eq : ∀ t : RawTbl m,
      encMultiBCTable (fun _ : Fin (m + 1) => encBits) t = encMultiBCRawTable (m + 1) t :=
    fun t => by simp [encMultiBCTable_eq_raw]
  rw [hraw_eq, hraw_eq] at htbl
  change (encMetaRaw m eM ((bk.keys, md),
      encNetTblRaw m rounds cS dS bk.keys (upsertAssoc k net' tbl))).length ≤
    (encMetaRaw m eM ((bk.keys, md), raw)).length + _
  rw [show encNetTblRaw m rounds cS dS bk.keys (upsertAssoc k net' tbl) =
    upsertAssoc k (ew net') raw from
    map_pair_upsertAssoc (encEntryWord m rounds cS dS bk.keys) k net' tbl]
  dsimp only [metaTblGrowth]
  enc_len [encMetaRaw]

private theorem decEntryRaw_lookup_encNetTbl (m rounds cS dS : ℕ)
    (keys : Fin (m + 1) → SyncSigKeyPair) (tbl : NetTbl m) (k : MultiBCSid (m + 1))
    (C₀ : Finset (Fin (m + 1))) :
    decEntryRaw m (((encNetTblRaw m rounds cS dS keys tbl).lookup k).elim
        (encEntryWord m rounds cS dS keys k { corrupt := C₀ }) id) =
      tagSimState k ⟨keys, (tbl.lookup k).getD { corrupt := C₀ }⟩ := by
  rw [encNetTblRaw, lookup_map_pair (encEntryWord m rounds cS dS keys)]
  cases tbl.lookup k <;> exact decEntryRaw_enc m rounds cS dS keys k _

private abbrev TblCtx (m : ℕ) (M Q : Type) : Type :=
  (PPTParam (m + 1) × (((Fin (m + 1) → SyncSigKeyPair) × M) × RawTbl m)) × Q

private abbrev encTblCtx {M Q : Type} (m : ℕ) (eM : M ↪ List Bool) (eQ : Q ↪ List Bool) :=
  encProd (encProd (encPPTParam (m + 1)) (encMetaRaw m eM)) eQ

private theorem cpt_metaTbl_prep {M Ch Q R : Type} [Finite Ch] (S : WordSignatureScheme)
    {m rounds cS dS : ℕ} {eM : M ↪ List Bool} (dM : Decoder eM) (port : WordPort Q R)
    (hpad : ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
      (encSyncSigSimRaw m) (encSyncSigSimPadded m rounds cS dS)) :
    ComputableInPolyTime
      (fun x : PPTParam (m + 1) × (Ch × List Bool) × List Bool =>
        let req := x.2.1
        ((x.1, unpackMetaRaw S m rounds cS dS dM x.1.secParam x.2.2),
          port.queryDecoder.decode req.2))
      (encHandlerCall (encPPTParam (m + 1)) (encFinite Ch) encBits)
      (encTblCtx m eM port.query) := by
  let eIn := encHandlerCall (encPPTParam (m + 1)) (encFinite Ch) encBits
  have hu := (cpt_metaTbl_unpack S dM hpad).comp (by realize_ppt [eIn, encHandlerCall] :
    ComputableInPolyTime (fun x : PPTParam (m + 1) × (Ch × List Bool) × List Bool => (x.1, x.2.2))
      eIn (encProd (encPPTParam (m + 1)) encBits))
  have hq := port.queryDecoder.computableInPolyTime.comp (by realize_ppt [eIn, encHandlerCall] :
    ComputableInPolyTime (fun x : PPTParam (m + 1) × (Ch × List Bool) × List Bool =>
      (Prod.fst x.2).2) eIn encBits)
  exact ((fst (encPPTParam (m + 1)) _).prod hu).prod hq

private theorem oppt_guarded_tbl {Op M Q R : Type} [DecidableEq Op] [Finite Op]
    {m rounds cS dS : ℕ} {eM : M ↪ List Bool} {eQ : Q ↪ List Bool} {eR : R ↪ List Bool}
    (hpad : ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
      (encSyncSigSimRaw m) (encSyncSigSimPadded m rounds cS dS))
    {guard : TblCtx m M Q → Bool} {key : TblCtx m M Q → MultiBCSid (m + 1)}
    {dfltC : TblCtx m M Q → Finset (Fin (m + 1))} {rej : TblCtx m M Q → List Bool}
    {postR : TblCtx m M Q × R → List Bool}
    {run : Fin (m + 1) → TblCtx m M Q × SyncSigSimState (m + 1) →
      FunctionOracleComp Op (R × SyncSigSimState (m + 1))}
    (hguard : ComputableInPolyTime guard (encTblCtx m eM eQ) encBool)
    (hkey : ComputableInPolyTime key (encTblCtx m eM eQ) (encMultiBCSid (m + 1)))
    (hdflt : ComputableInPolyTime dfltC (encTblCtx m eM eQ) (encSyncSigPartySet (m + 1)))
    (hrej : ComputableInPolyTime rej (encTblCtx m eM eQ) encBits)
    (hpostR : ComputableInPolyTime postR (encProd (encTblCtx m eM eQ) eR) encBits)
    (hrun : ∀ sd, IsOraclePPTOn (encProd (encTblCtx m eM eQ) (encSyncSigSimRaw m))
      (encProd eR (encSyncSigSimRaw m)) (run sd)) :
    IsOraclePPTOn (encTblCtx m eM eQ) (encProd encBits encBits) fun x =>
      let mr := x.1.2
      let km := mr.1
      let raw := mr.2
      if guard x = true then
        let k := key x
        let st := decEntryRaw m ((raw.lookup k).elim
          (encEntryWord m rounds cS dS km.1 k { corrupt := dfltC x }) id)
        (fun res => (postR (x, res.1),
          encMetaRaw m eM (km,
            upsertAssoc k (encSyncSigSimPadded m rounds cS dS res.2) raw))) <$>
          run k.sender (x, st)
      else pure (rej x, encMetaRaw m eM (km, raw)) := by
  let E := encTblCtx m eM eQ
  have hst0 := (fst (encProd (encPPTParam (m + 1)) (encMetaRaw m eM)) eQ).snd'
  have hks := hst0.fst'.fst'
  have hraw := hst0.snd'
  have hinitNet : ComputableInPolyTime
      (fun x : TblCtx m M Q => ({ corrupt := dfltC x } :
        SyncNetState (m + 1) (SyncSignedChain (m + 1)))) E (encSyncNetState m) := by
    have _ := hdflt
    realize_ppt
  have hinit := (cpt_encEntryWord hpad).comp (hkey.prod (hks.prod hinitNet))
  have hsw := (listLookup_with hraw hkey).optionElimWithInput
    (body := fun _ w => w) hinit (snd E encBits)
  have hprep := ComputableInPolyTime.id'.prod ((cpt_decEntryRaw m).comp hsw)
  have hstep := IsOraclePPTOn.finite_cases (computable_multiBCSid_sender hkey) fun sd =>
    (hrun sd).preprocess hprep
  let eRes := encProd eR (encSyncSigSimRaw m)
  have hf := fst E eRes
  have hs := snd E eRes
  have hpost := (hpostR.comp (hf.prod hs.fst')).prod
    ((hst0.fst'.comp hf).prod (upsertAssoc_with (hkey.comp hf)
      (hpad.comp hs.snd').encoding_comp (hraw.comp hf))).encoding_comp
  exact IsOraclePPTOn.cond hguard
    (hstep.map_with (f := fun (x : TblCtx m M Q) (res : R × SyncSigSimState (m + 1)) =>
      let mr := x.1.2
      (postR (x, res.1), encMetaRaw m eM (mr.1,
        upsertAssoc (key x) (encSyncSigSimPadded m rounds cS dS res.2) mr.2))) hpost)
    (hrej.prod hst0.encoding_comp).isOraclePPTOn

private abbrev NetRunCtx (m : ℕ) : Type :=
  (PPTParam (m + 1) × SyncSigSimState (m + 1)) × (MultiBCSid (m + 1) × SyncSigFullNetQ (m + 1))

private abbrev encNetRunCtx (m : ℕ) :=
  encProd (encSyncSigSimCtx m)
    (encProd (encMultiBCSid (m + 1)) (syncSigFullNetPort (m + 1)).query)

private theorem oppt_multiNet_tbl {Op M R : Type} [DecidableEq Op] [Finite Op]
    {m rounds cS dS : ℕ} {eM : M ↪ List Bool} {eR : R ↪ List Bool}
    (hpad : ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
      (encSyncSigSimRaw m) (encSyncSigSimPadded m rounds cS dS))
    {capOf : TblCtx m M (MultiSyncSigFullNetQ (m + 1)) → ℕ}
    {dfltC : TblCtx m M (MultiSyncSigFullNetQ (m + 1)) → Finset (Fin (m + 1))}
    {wrapRej : SyncSigFullNetR (m + 1) → List Bool} {postR : R → List Bool}
    {run : Fin (m + 1) → NetRunCtx m → FunctionOracleComp Op (R × SyncSigSimState (m + 1))}
    (hcapOf : ComputableInPolyTime capOf
      (encTblCtx m eM (multiSyncSigFullNetPort (m + 1)).query) encNat)
    (hdflt : ComputableInPolyTime dfltC
      (encTblCtx m eM (multiSyncSigFullNetPort (m + 1)).query) (encSyncSigPartySet (m + 1)))
    (hwrapRej : ComputableInPolyTime wrapRej (multiSyncSigFullNetPort (m + 1)).reply encBits)
    (hpostR : ComputableInPolyTime postR eR encBits)
    (hrun : ∀ sd, IsOraclePPTOn (encNetRunCtx m) (encProd eR (encSyncSigSimRaw m)) (run sd)) :
    IsOraclePPTOn (encTblCtx m eM (multiSyncSigFullNetPort (m + 1)).query)
      (encProd encBits encBits) fun x =>
        let mr := x.1.2
        let km := mr.1
        let raw := mr.2
        if multiSyncSigNetQFits x.1.1.corrupted (capOf x) x.2 = true then
          let kp := multiSyncSigFullNetQEquiv (m + 1) x.2
          let st := decEntryRaw m ((raw.lookup kp.1).elim
            (encEntryWord m rounds cS dS km.1 kp.1 { corrupt := dfltC x }) id)
          (fun res => (postR res.1,
            encMetaRaw m eM (km,
              upsertAssoc kp.1 (encSyncSigSimPadded m rounds cS dS res.2) raw))) <$>
            run kp.1.sender ((x.1.1, st), (kp.1, tagFullNetQ kp.1 kp.2))
        else pure (wrapRej (multiSyncSigNetReject x.2), encMetaRaw m eM (km, raw)) := by
  let netP := multiSyncSigFullNetPort (m + 1)
  let E := encTblCtx m eM netP.query
  have hp := (fst (encProd (encPPTParam (m + 1)) (encMetaRaw m eM)) netP.query).fst'
  have hq := snd (encProd (encPPTParam (m + 1)) (encMetaRaw m eM)) netP.query
  have hC := (by realize_ppt : ComputableInPolyTime PPTParam.corrupted (encPPTParam (m + 1))
    (encFinite (Finset (Fin (m + 1))))).comp hp
  have hkiq := (computable_multiSyncSigFullNetQEquiv (m + 1)).comp hq
  have hguard := (computable_multiSyncSigNetQFits (m + 1)).comp ((hC.prod hcapOf).prod hq)
  have hrej := hwrapRej.comp ((computable_multiSyncSigNetReject (m + 1)).comp hq)
  have hkt := hkiq.fst'.prod ((computable_tagSyncSigFullNetQ (m + 1)).comp hkiq)
  exact oppt_guarded_tbl (Op := Op) (eR := eR) hpad hguard hkiq.fst' hdflt hrej
    (hpostR.comp (snd E eR)) fun sd =>
      (hrun sd).preprocess (((hp.comp (fst E _)).prod (snd E _)).prod (hkt.comp (fst E _)))

private theorem cpt_ppt_secParam (n : ℕ) :
    ComputableInPolyTime PPTParam.secParam (encPPTParam n) encUnary := by realize_ppt

private theorem cpt_ppt_corrupted (n : ℕ) :
    ComputableInPolyTime PPTParam.corrupted (encPPTParam n) (encFinite (Finset (Fin n))) := by
  realize_ppt

private def syncSigMultiStepGrowth (m rounds cS dS cR dR qB b : ℕ) : ℕ :=
  syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds *
    (8 * (m + 1) * syncSigBatchExtra (m + 1) cS dS (qB + cR * (b + 1) ^ dR) +
      16 * qB + 16 * (m + 2) + 16)

private theorem syncSigMultiStepGrowth_ge {m rounds cS dS cR dR qB b mult bl ql rhs : ℕ}
    (hm : mult ≤ m + 1) (hb : bl ≤ qB + cR * (b + 1) ^ dR) (hq : ql ≤ qB)
    (hrhs : rhs ≤ 8 * mult * syncSigBatchExtra (m + 1) cS dS bl + 16 * ql + 16 * (m + 2) + 16) :
    syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds * rhs ≤
      syncSigMultiStepGrowth m rounds cS dS cR dR qB b := by
  refine Nat.mul_le_mul_left _ ?_
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hm) (syncSigBatchExtra_mono (m + 1) cS dS hb)
  omega

private theorem mk_metaTbl_isPPT {M ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (S : WordSignatureScheme) (m rounds cR dR : ℕ)
    {eM : M ↪ List Bool} (dM : Decoder eM)
    (fam : ℕ → Finset (Fin (m + 1)) → Machine I E)
    (iI : WordInterface I) (iE : WordInterface E)
    (eqv : ∀ κ C, (fam κ C).State ≃ SyncSigBoundedKeys S (m + 1) κ × M × NetTbl m)
    {initM : PPTParam (m + 1) → M}
    (hM : ComputableInPolyTime initM (encPPTParam (m + 1)) eM)
    (hinit : ∀ cS dS (p : PPTParam (m + 1)),
      (metaTblCodec S m rounds cS dS p.secParam dM (eqv p.secParam p.corrupted)).enc <$>
          (fam p.secParam p.corrupted).init =
        (fun bk : SyncSigBoundedKeys S (m + 1) p.secParam =>
          encMetaRaw m eM ((bk.keys, initM p), [])) <$>
          sampleHonestKeysBounded S (m + 1) p.secParam p.corrupted)
    {qB : List Bool → ℕ}
    (hqP : PolyBounded (fun w : List Bool => (encBits w).length) qB)
    (hbody : ∀ cS dS,
      (∀ x : List Bool × List Bool,
        ∀ sig ∈ ((keyTaggedWordSig S (m + 1)).sign x.1 x.2).eval.support,
          sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS) →
      ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
        (encSyncSigSimRaw m) (encSyncSigSimPadded m rounds cS dS) →
      IsOraclePPTOn (encHandlerCall (encPPTParam (m + 1)) (encFinite iE.Channel) encBits)
          (encProd encBits encBits) (fun x => wordHandle fam iI iE
            (fun κ C => metaTblCodec S m rounds cS dS κ dM (eqv κ C)) x.1 x.2.1 x.2.2) ∧
        ∀ (p : PPTParam (m + 1)) (req : iE.Channel × List Bool)
          (s : (fam p.secParam p.corrupted).State) (y : E (iE.decodeQuery req.1 req.2) ×
            (fam p.secParam p.corrupted).State),
          y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
            (((fam p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)) →
          let c := metaTblCodec S m rounds cS dS p.secParam dM (eqv p.secParam p.corrupted)
          (c.enc y.2).length ≤ (c.enc s).length +
            metaTblGrowth S m rounds cS dS p.secParam (qB req.2)
              (syncSigMultiStepGrowth m rounds cS dS cR dR (qB req.2) p.replyBound)) :
    Nonempty (PPTCertificate fam iI iE) := by
  obtain ⟨cS, dS, hsign⟩ := (keyTaggedWordSig S (m + 1)).sign_ppt.length_le
  obtain ⟨hpad, _⟩ := computable_syncSigPadded_pad_unpad (encSyncSigSimRaw m)
    SyncSigSimState.keys SyncSigSimState.net rounds cS dS (by realize_ppt) (by realize_ppt)
  obtain ⟨hhandle, hpres⟩ := hbody cS dS hsign hpad
  obtain ⟨cK, dK, hcK⟩ := exists_syncSigKeyBound_eq S
  have hκP : PolyBounded (fun pair : PPTParam (m + 1) × List Bool =>
      (encProd (encPPTParam (m + 1)) encBits pair).length) (fun pair => pair.1.secParam) :=
    (fst (encPPTParam (m + 1)) encBits).polyBounded_length.mono fun _ => by
      enc_len [encPPTParam_apply, encPPTParamFields]
  have hbP : PolyBounded (fun pair : PPTParam (m + 1) × List Bool =>
      (encProd (encPPTParam (m + 1)) encBits pair).length) (fun pair => pair.1.replyBound) :=
    (fst (encPPTParam (m + 1)) encBits).polyBounded_length.mono fun _ => by
      enc_len [encPPTParam_apply, encPPTParamFields]
  have hkP : PolyBounded (fun pair : PPTParam (m + 1) × List Bool =>
      (encProd (encPPTParam (m + 1)) encBits pair).length)
      (fun pair => syncSigKeyBound S pair.1.secParam) :=
    (by growth_poly [hκP] : PolyBounded _ fun pair => cK * (pair.1.secParam + 1) ^ dK).mono
      fun pair => (hcK pair.1.secParam).le
  have hkeys := (isPPTOn_sampleHonestKeys S (m + 1)).preprocess
    (prepare := fun p : PPTParam (m + 1) => (p.secParam, p.corrupted)) (by realize_ppt)
  have hpost : ComputableInPolyTime
      (fun z : PPTParam (m + 1) × (Fin (m + 1) → SyncSigKeyPair) =>
        encMetaRaw m eM ((z.2, initM z.1), []))
      (encProd (encPPTParam (m + 1)) (encSyncSigKeys (m + 1))) encBits :=
    (((snd _ _).prod (hM.comp (fst _ _))).prod (const [])).encoding_comp
  refine ⟨{
    codec := fun κ C => metaTblCodec S m rounds cS dS κ dM (eqv κ C)
    init := (hkeys.map_with (f := fun p ks => encMetaRaw m eM ((ks, initM p), [])) hpost).congr
      fun p => congrArg ProbComp.eval <| by
        rw [hinit cS dS p, ← keys_map_sampleHonestKeysBounded, Functor.map_map]
    handle := hhandle
    normalize := (cpt_metaTbl_unpack S dM hpad).encoding_comp.of_enc_eq fun x => by
      simp [metaTblCodec, unpackMetaRaw]
    growth := fun p w => metaTblGrowth S m rounds cS dS p.secParam (qB w)
      (syncSigMultiStepGrowth m rounds cS dS cR dR (qB w) p.replyBound)
    growth_poly := by
      have hqP' := hqP.comp (g := Prod.snd) (snd (encPPTParam (m + 1)) encBits).polyBounded_length
      dsimp only [metaTblGrowth, initEntryBound, syncSigMultiStepGrowth, syncSigBatchExtra]
      growth_poly [hqP', hkP, hbP]
    preserve := fun p req s _ hres => by
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      rw [(metaTblCodec S m rounds cS dS p.secParam dM
        (eqv p.secParam p.corrupted)).decode_enc] at hy
      exact hpres p req s y hy }⟩

/-! ### Strict-PPT certificate for `multiSyncSigProtocol` -/

private def protoMetaEquiv (S : WordSignatureScheme) (m κ : ℕ) :
    MultiSyncSigProtoState S (m + 1) κ ≃
      SyncSigBoundedKeys S (m + 1) κ × (ℕ × Finset (Fin (m + 1))) × NetTbl m where
  toFun s := (s.1, (s.2.cap, s.2.corrupt), s.2.sessions)
  invFun t :=
    let md := t.2.1
    (t.1, ⟨md.1, md.2, t.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev protoMetaDec (m : ℕ) :=
  Decoder.nat.pair (sortedFinsetDecoder (WordPort.finDecoder (m + 1)))

private abbrev encProtoMeta (m : ℕ) := encProd encNat (encSyncSigPartySet (m + 1))

private theorem wordHandle_multiProto_eq {m rounds cS dS : ℕ} (S : WordSignatureScheme)
    {cap msgCap : ℕ → ℕ} (p : PPTParam (m + 1)) (ch : Unit ⊕ Unit) (qw sw : List Bool) :
    let iE := WordInterface.protocol (multiSyncSigPartyPort (m + 1))
      (multiSyncSigFullNetPort (m + 1))
    let c := metaTblCodec S m rounds cS dS p.secParam (protoMetaDec m)
      (protoMetaEquiv S m p.secParam)
    wordHandle (multiSyncSigProtocol S (m + 1) rounds cap msgCap) WordInterface.empty iE
        (fun κ _ => metaTblCodec S m rounds cS dS κ (protoMetaDec m) (protoMetaEquiv S m κ))
        p (ch, qw) sw =
      (fun y => (iE.reply (iE.decodeQuery ch qw) y.1, c.enc y.2)) <$>
        ProbOracleComp.sample (multiSyncSigProtocolStep S rounds (msgCap p.secParam)
          p.corrupted (iE.decodeQuery ch qw) (c.decode sw)) := by
  intro iE c
  exact congrArg (fun u => (fun y => (iE.reply (iE.decodeQuery ch qw) y.1, c.enc y.2)) <$> u)
    ((congrArg (ProbOracleComp.lowerWith WordInterface.empty p.replyBound)
      (multiSyncSigProtocol_handle_eq S rounds cap msgCap p.corrupted _ _)).trans
      (ProbOracleComp.lowerWith_sample _ _ _))

private theorem proto_sample_branch_eq {m rounds cS dS κ : ℕ} {S : WordSignatureScheme}
    {R₂ : Type} {b : Bool} {P : Prop} [Decidable P] (hiff : b = true ↔ P)
    (C : Finset (Fin (m + 1))) (s : MultiSyncSigProtoState S (m + 1) κ) (k : MultiBCSid (m + 1))
    (qT : (Fin (m + 1) × SyncSigIn (m + 1) (List Bool)) ⊕ SyncSigFullNetQ (m + 1))
    (postL : protocolSpec (m + 1) (SyncSigIn (m + 1) (List Bool)) (SyncSigOut (m + 1) (List Bool))
      (SyncSigFullNetQ (m + 1)) (SyncSigFullNetR (m + 1)) qT → List Bool)
    (encR : R₂ → List Bool)
    (tagR : protocolSpec (m + 1) (SyncSigIn (m + 1) (List Bool)) (SyncSigOut (m + 1) (List Bool))
      (SyncSigFullNetQ (m + 1)) (SyncSigFullNetR (m + 1)) qT →
      protocolSpec (m + 1) (SyncSigIn (m + 1) (List Bool)) (SyncSigOut (m + 1) (List Bool))
      (SyncSigFullNetQ (m + 1)) (SyncSigFullNetR (m + 1)) qT)
    (mapR : protocolSpec (m + 1) (SyncSigIn (m + 1) (List Bool)) (SyncSigOut (m + 1) (List Bool))
      (SyncSigFullNetQ (m + 1)) (SyncSigFullNetR (m + 1)) qT → R₂)
    (rej : R₂)
    {stepU : ProbComp (protocolSpec (m + 1) (SyncSigIn (m + 1) (List Bool))
      (SyncSigOut (m + 1) (List Bool)) (SyncSigFullNetQ (m + 1)) (SyncSigFullNetR (m + 1)) qT ×
      SyncSigProtoState (m + 1))}
    (hstep : syncSigProtocolStep (keyTaggedWordSig S (m + 1)) k.sender rounds C qT
        (tagKeys k s.1.keys, tagNet k (s.2.getSession k)) =
      (fun r => (tagR r.1, (tagKeys k s.1.keys, tagNet k r.2.2))) <$> stepU)
    (hrep : ∀ r, postL (tagR r) = encR (mapR r)) :
    let c := metaTblCodec S m rounds cS dS κ (protoMetaDec m) (protoMetaEquiv S m κ)
    let km := (s.1.keys, (s.2.cap, s.2.corrupt))
    let raw := encNetTblRaw m rounds cS dS s.1.keys s.2.sessions
    (if b = true then
        let st := decEntryRaw m ((raw.lookup k).elim
          (encEntryWord m rounds cS dS s.1.keys k { corrupt := s.2.corrupt }) id)
        (fun res =>
          (postL res.1, encMetaRaw m (encProtoMeta m)
            (km, upsertAssoc k (encSyncSigSimPadded m rounds cS dS res.2) raw))) <$>
          (ProbOracleComp.sample (Prod.map id (syncSigProtoSimEquiv (m + 1)) <$>
            syncSigProtocolStep (keyTaggedWordSig S (m + 1)) k.sender rounds C qT
              (st.keys, st.net)) : FunctionOracleComp Empty _)
      else pure (encR rej, encMetaRaw m (encProtoMeta m) (km, raw))) =
      (fun y : R₂ × MultiSyncSigProtoState S (m + 1) κ => (encR y.1, c.enc y.2)) <$>
        ProbOracleComp.sample (if P then
          (fun (rep, _, net') => (mapR rep,
            (s.1, { s.2 with sessions := upsertAssoc k net' s.2.sessions }))) <$> stepU
        else pure (rej, s)) := by
  intro c km raw
  by_cases hP : P
  · rw [ite_eq_left (hiff.mpr hP), ite_eq_left hP]
    dsimp only [raw]
    rw [decEntryRaw_lookup_encNetTbl]
    dsimp only [tagSimState]
    dsimp only [MultiSyncNetState.getSession] at hstep
    rw [hstep, Functor.map_map, ProbOracleComp.sample_map, ProbOracleComp.sample_map,
      Functor.map_map, Functor.map_map]
    exact congrArg (· <$> _) (funext fun ⟨rep, _, _⟩ =>
      Prod.ext (hrep rep) (encMetaRaw_upsert _ _ _ _ _))
  · rw [ite_eq_right (mt hiff.mp hP), ite_eq_right hP, ProbOracleComp.sample_pure, map_pure]
    rfl

private theorem oppt_multiProto_party {m rounds cS dS : ℕ} (S : WordSignatureScheme)
    {cap msgCap : ℕ → ℕ} (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (hpad : ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
      (encSyncSigSimRaw m) (encSyncSigSimPadded m rounds cS dS)) :
    let iE := WordInterface.protocol (multiSyncSigPartyPort (m + 1))
      (multiSyncSigFullNetPort (m + 1))
    let codec := fun κ _ =>
      metaTblCodec S m rounds cS dS κ (protoMetaDec m) (protoMetaEquiv S m κ)
    IsOraclePPTOn (Operation := Empty)
      (encHandlerCall (encPPTParam (m + 1)) (encFinite iE.Channel) encBits)
      (encProd encBits encBits) fun x =>
        let req := x.2.1
        wordHandle (multiSyncSigProtocol S (m + 1) rounds cap msgCap) WordInterface.empty iE codec
          x.1 (.inl (), req.2) x.2.2 := by
  intro iE codec
  let party := multiSyncSigPartyPort (m + 1)
  let E := encTblCtx m (encProtoMeta m) party.query
  have hf0 := fst (encProd (encPPTParam (m + 1)) (encMetaRaw m (encProtoMeta m))) party.query
  have hmd := hf0.snd'.fst'.snd'
  have hq := snd (encProd (encPPTParam (m + 1)) (encMetaRaw m (encProtoMeta m))) party.query
  have hmc := hmsgCap.comp ((cpt_ppt_secParam (m + 1)).comp hf0.fst')
  have hmem := computable_finset_mem ((cpt_ppt_corrupted (m + 1)).comp hf0.fst') hq.fst'
  have hlt := ComputableInPolyTime.binary_lt' (computable_multiBCSid_sid hq.snd'.fst') hmd.fst'
  have hfit := (computable_syncSigInFits (m + 1)).comp (hmc.prod hq.snd'.snd')
  have hguard := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp hmem)
    (ComputableInPolyTime.bool_and' hlt hfit)
  have hpostR := ((cpt_filterSyncSigOutOpt (m + 1)).comp
    ((hmc.comp (fst E _)).prod (snd E _))).encoding_comp
  have htbl := oppt_guarded_tbl (Op := Empty) (eR := (syncSigPartyPort (m + 1)).reply) hpad
    hguard hq.snd'.fst' hmd.snd' (const (party.reply none)) hpostR fun sd =>
      (isOraclePPTOn_syncSigProtocolStep_party (keyTaggedWordSig S (m + 1)) sd rounds).preprocess
        (prepare := fun z => ((z.1.1.1, z.2), (z.1.2.1, z.1.2.2.2))) (by
          realize_ppt [encTblCtx, encSyncSigSimCtx, party, multiSyncSigPartyPort,
            DolevStrong.multiSyncSigInPort, syncSigPartyPort, multiBCKeyedPort, WordPort.party])
  refine (htbl.preprocess (cpt_metaTbl_prep S (protoMetaDec m) party hpad)).of_eq
    fun ⟨p, ⟨_, qw⟩, sw⟩ => Eq.trans ?_ (wordHandle_multiProto_eq S p (.inl ()) qw sw).symm
  let q := party.queryDecoder.decode qw
  let s := (codec p.secParam p.corrupted).decode sw
  let mc := msgCap p.secParam
  exact proto_sample_branch_eq
    (b := !decide (q.1 ∈ p.corrupted) && (decide (q.2.1.sid < s.2.cap) && syncSigInFits mc q.2.2))
    (P := q.1 ∉ p.corrupted ∧ q.2.1.sid < s.2.cap ∧ syncSigInFits mc q.2.2 = true)
    (by simp [Bool.and_eq_true]) p.corrupted s q.2.1 (.inl (q.1, q.2.2))
    (fun r => party.reply (r.map (filterSyncSigOut mc))) party.reply id
    (Option.map (filterSyncSigOut mc)) none
    (protoStep_keyTagged_inl S q.2.1 q.2.1.sender rounds p.corrupted (q.1, q.2.2) _ _) fun _ => rfl

private theorem oppt_multiProto_net {m rounds cS dS : ℕ} (S : WordSignatureScheme)
    {cap msgCap : ℕ → ℕ}
    (hpad : ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
      (encSyncSigSimRaw m) (encSyncSigSimPadded m rounds cS dS)) :
    let iE := WordInterface.protocol (multiSyncSigPartyPort (m + 1))
      (multiSyncSigFullNetPort (m + 1))
    let codec := fun κ _ =>
      metaTblCodec S m rounds cS dS κ (protoMetaDec m) (protoMetaEquiv S m κ)
    IsOraclePPTOn (Operation := Empty)
      (encHandlerCall (encPPTParam (m + 1)) (encFinite iE.Channel) encBits)
      (encProd encBits encBits) fun x =>
        let req := x.2.1
        wordHandle (multiSyncSigProtocol S (m + 1) rounds cap msgCap) WordInterface.empty iE codec
          x.1 (.inr (), req.2) x.2.2 := by
  intro iE codec
  let netP := multiSyncSigFullNetPort (m + 1)
  have hmd := (fst (encProd (encPPTParam (m + 1)) (encMetaRaw m (encProtoMeta m)))
    netP.query).snd'.fst'.snd'
  have htbl := oppt_multiNet_tbl (Op := Empty) (eR := (syncSigFullNetPort (m + 1)).reply) hpad
    hmd.fst' hmd.snd' ComputableInPolyTime.id'.encoding_comp (cpt_untagFullNetR m).encoding_comp
    fun sd => (isOraclePPTOn_syncSigProtocolStep_net (keyTaggedWordSig S (m + 1)) sd
      rounds).preprocess (prepare := fun z : NetRunCtx m => (z.1, z.2.2))
      (by realize_ppt [encNetRunCtx])
  refine (htbl.preprocess (cpt_metaTbl_prep S (protoMetaDec m) netP hpad)).of_eq
    fun ⟨p, ⟨_, qw⟩, sw⟩ => Eq.trans ?_ (wordHandle_multiProto_eq S p (.inr ()) qw sw).symm
  let nq := netP.queryDecoder.decode qw
  let kp := multiSyncSigFullNetQEquiv (m + 1) nq
  exact proto_sample_branch_eq Iff.rfl p.corrupted
    ((codec p.secParam p.corrupted).decode sw) kp.1
    (.inr (tagFullNetQ kp.1 kp.2)) (fun r => netP.reply (mapFullNetR (untagWord (m + 1)) r))
    netP.reply (mapFullNetR (tagSyncSigMsg kp.1)) id (multiSyncSigNetReject nq)
    (protoStep_keyTagged_inr S kp.1 kp.1.sender rounds p.corrupted kp.2 _ _)
    (fun r => congrArg netP.reply (untagFullNetR_tag kp.1 r))

private theorem preserve_proto_step {m rounds cS dS qB : ℕ} {S : WordSignatureScheme}
    (hsign : ∀ x : List Bool × List Bool,
      ∀ sig ∈ ((keyTaggedWordSig S (m + 1)).sign x.1 x.2).eval.support,
        sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS)
    (p : PPTParam (m + 1)) (s : MultiSyncSigProtoState S (m + 1) p.secParam)
    (k : MultiBCSid (m + 1))
    (qT : (Fin (m + 1) × SyncSigIn (m + 1) (List Bool)) ⊕ SyncSigFullNetQ (m + 1))
    {R : Type} {tagR : R → protocolSpec (m + 1) (SyncSigIn (m + 1) (List Bool))
      (SyncSigOut (m + 1) (List Bool)) (SyncSigFullNetQ (m + 1)) (SyncSigFullNetR (m + 1)) qT}
    {stepU : ProbComp (R × SyncSigProtoState (m + 1))}
    (hstep : syncSigProtocolStep (keyTaggedWordSig S (m + 1)) k.sender rounds p.corrupted qT
        (tagKeys k s.1.keys, tagNet k (s.2.getSession k)) =
      (fun r => (tagR r.1, (tagKeys k s.1.keys, tagNet k r.2.2))) <$> stepU)
    {r} (hr : r ∈ OracleComp.support stepU)
    (hk : (encMultiBCSid (m + 1) k).length ≤ qB)
    (hql : (match qT with
      | .inl pq => ((syncSigPartyPort (m + 1)).query pq).length
      | .inr nq => ((syncSigFullNetPort (m + 1)).query nq).length) ≤ qB) :
    let c := metaTblCodec S m rounds cS dS p.secParam (protoMetaDec m)
      (protoMetaEquiv S m p.secParam)
    (c.enc (s.1, { s.2 with sessions := upsertAssoc k r.2.2 s.2.sessions })).length ≤
      (c.enc s).length + metaTblGrowth S m rounds cS dS p.secParam qB
        (syncSigMultiStepGrowth m rounds cS dS 0 0 qB p.replyBound) := by
  have hrt := Eq.mp (congrArg (fun u => _ ∈ OracleComp.support u) hstep.symm)
    ((OracleComp.mem_supportWith_map_iff
      (f := fun r => (tagR r.1, (tagKeys k s.1.keys, tagNet k r.2.2)))).mpr ⟨r, hr, rfl⟩)
  exact length_metaTbl_upsert_le (eM := encProtoMeta m) s.1 (s.2.cap, s.2.corrupt) s.2.sessions
    k s.2.corrupt r.2.2 hk
    ((length_syncSigProtocolStep_le hsign k.sender p.corrupted qT
        (tagKeys k s.1.keys, tagNet k (s.2.getSession k)) hrt).trans
      (Nat.add_le_add_left (syncSigMultiStepGrowth_ge (mult := 1) (Nat.succ_pos m)
        (hql.trans (Nat.le_add_right _ _)) hql (by cases qT <;> dsimp only <;> omega)) _))

private theorem preserve_multiProto {m rounds cS dS : ℕ} (S : WordSignatureScheme)
    (hsign : ∀ x : List Bool × List Bool,
      ∀ sig ∈ ((keyTaggedWordSig S (m + 1)).sign x.1 x.2).eval.support,
        sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS)
    (msgCap : ℕ) (p : PPTParam (m + 1))
    (q : (Fin (m + 1) × MultiSyncSigIn (m + 1)) ⊕ MultiSyncSigFullNetQ (m + 1))
    (s : MultiSyncSigProtoState S (m + 1) p.secParam) {qB : ℕ}
    (hqB : (match q with
      | .inl pq => ((multiSyncSigPartyPort (m + 1)).query pq).length
      | .inr nq => ((multiSyncSigFullNetPort (m + 1)).query nq).length) ≤ qB)
    {y} (hy : y ∈ OracleComp.support
      (multiSyncSigProtocolStep S rounds msgCap p.corrupted q s)) :
    let c := metaTblCodec S m rounds cS dS p.secParam (protoMetaDec m)
      (protoMetaEquiv S m p.secParam)
    (c.enc y.2).length ≤ (c.enc s).length +
      metaTblGrowth S m rounds cS dS p.secParam qB
        (syncSigMultiStepGrowth m rounds cS dS 0 0 qB p.replyBound) := by
  rcases q with ⟨i, k, x⟩ | nq <;> dsimp only [multiSyncSigProtocolStep] at hy hqB <;>
    split_ifs at hy <;>
    try exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ Nat.le_add_right _ _
  · obtain ⟨⟨rep, ks, net'⟩, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    have hlen := (length_multiBCKeyedParty_query_le (syncSigInPort (m + 1)) i k x).trans hqB
    exact preserve_proto_step (r := (rep, ks, net')) hsign p s k (.inl (i, x)) (tagR := id)
      (protoStep_keyTagged_inl S k k.sender rounds p.corrupted (i, x) _ _) hr
      (by omega) ((Nat.le_add_left _ _).trans hlen)
  · obtain ⟨⟨rep, ks, net'⟩, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨hk, hql⟩ := length_tagSyncSigFullNetQ_equiv_le nq
    let kp := multiSyncSigFullNetQEquiv (m + 1) nq
    exact preserve_proto_step (r := (rep, ks, net')) hsign p s kp.1 (.inr (tagFullNetQ kp.1 kp.2))
      (protoStep_keyTagged_inr S kp.1 kp.1.sender rounds p.corrupted kp.2 _ _)
      hr (hk.trans hqB) (hql.trans hqB)

/-- **Efficiency certificate only (`#1212`, `#10521`; no security or `EmulatesOn` claim, and no
equivalence with ITM UC).** For every fixed `n ≥ 1`, `rounds : ℕ`, and polynomial-time computable
`cap, msgCap : ℕ → ℕ` (from unary `κ` to binary `encNat`; neither needs `PolynomiallyBounded`),
`multiSyncSigProtocol S n rounds cap msgCap` is uniform strict PPT over
`(DolevStrong.multiSyncSigPartyPort n, multiSyncSigFullNetPort n)`. The implicit potential-padding
growth factor is exponential in `n * rounds` (constant in `κ` and request length). -/
theorem multiSyncSigProtocol_isPPT (S : WordSignatureScheme) (n rounds : ℕ) [NeZero n]
    {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    (multiSyncSigProtocol S n rounds cap msgCap).IsPPT
      (multiSyncSigPartyPort n) (multiSyncSigFullNetPort n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let party := multiSyncSigPartyPort (m + 1)
  let netP := multiSyncSigFullNetPort (m + 1)
  let iE := WordInterface.protocol party netP
  refine mk_metaTbl_isPPT S m rounds 0 0 (protoMetaDec m) _ WordInterface.empty iE
    (fun κ _ => protoMetaEquiv S m κ)
    ((hcap.comp (cpt_ppt_secParam (m + 1))).prod
      ((computable_syncSig_corrupt_sorted (m + 1)).comp (cpt_ppt_corrupted (m + 1))))
    (fun _ _ p => (congrArg (_ <$> ·) (multiSyncSigProtocol_init_eq S rounds cap msgCap p.secParam
      p.corrupted)).trans (Functor.map_map _ _ _))
    (party.queryDecoder.computableInPolyTime.polyBounded_length.add
      netP.queryDecoder.computableInPolyTime.polyBounded_length)
    fun cS dS hsign hpad => ⟨?_, fun p req s _ hy => ?_⟩
  · let X := PPTParam (m + 1) × (iE.Channel × List Bool) × List Bool
    exact IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
      (tag := fun x : X => (Prod.fst x.2).1)
      (branch := fun c (x : X) => wordHandle (multiSyncSigProtocol S (m + 1) rounds cap msgCap)
        WordInterface.empty iE (fun κ _ => metaTblCodec S m rounds cS dS κ (protoMetaDec m)
          (protoMetaEquiv S m κ)) x.1 (c, (Prod.fst x.2).2) x.2.2)
      (by realize_ppt [encHandlerCall])
      (fun | .inl () => oppt_multiProto_party S hmsgCap hpad
           | .inr () => oppt_multiProto_net S hpad)
  · have hlow := (congrArg OracleComp.support ((congrArg (ProbOracleComp.lowerWith
      WordInterface.empty p.replyBound) (multiSyncSigProtocol_handle_eq S rounds cap msgCap
        p.corrupted (iE.decodeQuery req.1 req.2) s)).trans (ProbOracleComp.lowerWith_sample _ _ _))
      ).trans ((ProbOracleComp.support_sample _).trans (ProbComp.support_eval _))
    exact preserve_multiProto S hsign (msgCap p.secParam) p (iE.decodeQuery req.1 req.2) s
      (match req.1 with | .inl _ => Nat.le_add_right _ _ | .inr _ => Nat.le_add_left _ _)
      (Eq.mp (congrArg (fun t => _ ∈ t) hlow) hy)

/-! ### Strict-PPT certificate for `multiSyncSigSim` and `compSim` closure -/

private def wordLiftHandler (n : ℕ) [NeZero n] (b : ℕ) (k : MultiBCSid n)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  List.take b <$> ProbOracleComp.query
    ((), (multiSyncSigIdealNetPort n).query
      (multiSyncSigLiftIdealQ k ((syncSigIdealNetPort n).queryDecoder.decode req.2)))

private theorem simulate_wordLiftHandler_eq {n : ℕ} [NeZero n] {α : Type} (b : ℕ)
    (k : MultiBCSid n)
    (P : ProbOracleComp (netSpec (SyncSigIdealQ n) (SyncSigIdealR n)) α) :
    ProbOracleComp.simulate (wordLiftHandler n b k)
        (ProbOracleComp.lowerWith (WordInterface.net (syncSigIdealNetPort n)) b P) =
      ProbOracleComp.lowerWith (WordInterface.net (multiSyncSigIdealNetPort n)) b
        (ProbOracleComp.simulate (multiSyncSigLiftQuery k) P) := by
  refine (ProbOracleComp.simulate_simulate
    ((WordInterface.net (syncSigIdealNetPort n)).lowerQuery b) (wordLiftHandler n b k) P).trans
    (Eq.trans ?_ (ProbOracleComp.simulate_simulate (multiSyncSigLiftQuery k)
      ((WordInterface.net (multiSyncSigIdealNetPort n)).lowerQuery b) P).symm)
  refine congrArg (ProbOracleComp.simulate · P) (funext fun q => ?_)
  let h := wordLiftHandler n b k
  let dec := (syncSigIdealNetPort n).replyDecoder.decode
  let qry : FunctionOracleComp Unit (List Bool) :=
    ProbOracleComp.query ((), (syncSigIdealNetPort n).query q)
  have hl : ProbOracleComp.simulate h (dec <$> (List.take b <$> qry)) =
      dec <$> (List.take b <$> h ((), (syncSigIdealNetPort n).query q)) := by
    rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  refine hl.trans (Eq.trans ?_ (ProbOracleComp.simulate_query
    ((WordInterface.net (multiSyncSigIdealNetPort n)).lowerQuery b)
    (multiSyncSigLiftIdealQ k q)).symm)
  simp only [h, wordLiftHandler, (syncSigIdealNetPort n).queryDecoder.decode_enc, Functor.map_map,
    List.take_take, Nat.min_self]
  exact (Functor.map_map _ _ _).symm

private theorem sim_lower_keyTagged {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (k : MultiBCSid n) (rounds κ b : ℕ) (C : Finset (Fin n)) (iq : SyncSigFullNetQ n)
    (st : SyncSigSimState n) :
    ProbOracleComp.simulate (wordLiftHandler n b k)
        (ProbOracleComp.lowerWith (WordInterface.net (syncSigIdealNetPort n)) b
          (((syncSigSim (keyTaggedWordSig S n) n k.sender rounds κ C).handle
            (.inr (tagFullNetQ k iq))).run (tagSimState k st))) =
      (fun r => (Sum.map id (mapFullNetR (tagSyncSigMsg k)) r.1,
          tagSimState k ⟨st.keys, r.2.net⟩)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (multiSyncSigIdealNetPort n)) b
          (ProbOracleComp.simulate (multiSyncSigLiftQuery k)
            (((syncSigSim (taggedWordSig S k) n k.sender rounds κ C).handle (.inr iq)).run st)) :=
  (congrArg (ProbOracleComp.simulate (wordLiftHandler n b k))
    ((congrArg (ProbOracleComp.lowerWith (WordInterface.net (syncSigIdealNetPort n)) b)
      (simHandle_keyTagged S k k.sender rounds κ C iq st)).trans
      (ProbOracleComp.lowerWith_map _ _ _ _))).trans
    ((ProbOracleComp.simulate_map _ _ _).trans
      (congrArg (_ <$> ·) (simulate_wordLiftHandler_eq b k _)))

/-- Every supported outcome of a lifted, lowered `syncSigSim (taggedWordSig S k)` activation arises
from a supported outcome of the lowered `syncSigSim (keyTaggedWordSig S n)` activation on the
key-tagged query and state, with reply recovered by `untagSyncSigFullNetR`. -/
theorem exists_mem_support_syncSigSim_keyTagged {n : ℕ} [NeZero n] (S : WordSignatureScheme)
    (k : MultiBCSid n) (rounds κ b : ℕ) (C : Finset (Fin n)) (iq : SyncSigFullNetQ n)
    (st : SyncSigSimState n) {r : SyncSigRealR n × SyncSigSimState n}
    (hr : r ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (multiSyncSigIdealNetPort n)) b
        (ProbOracleComp.simulate (multiSyncSigLiftQuery k)
          (((syncSigSim (taggedWordSig S k) n k.sender rounds κ C).handle (.inr iq)).run st)))) :
    ∃ rT : SyncSigRealR n, Sum.map id (untagSyncSigFullNetR n) rT = r.1 ∧
      (rT, (⟨tagSyncSigKeys k st.keys, tagSyncSigNet k r.2.net⟩ : SyncSigSimState n)) ∈
        OracleComp.support
          (ProbOracleComp.lowerWith (WordInterface.net (syncSigIdealNetPort n)) b
            (((syncSigSim (keyTaggedWordSig S n) n k.sender rounds κ C).handle
              (.inr (tagSyncSigFullNetQ k iq))).run
              ⟨tagSyncSigKeys k st.keys, tagSyncSigNet k st.net⟩)) := by
  refine ⟨Sum.map id (mapFullNetR (tagSyncSigMsg k)) r.1, ?_, ?_⟩
  · cases r.1 <;> simp [untagSyncSigFullNetR, untagFullNetR_tag]
  · have hm := (OracleComp.mem_supportWith_map_iff
      (f := fun x : SyncSigRealR n × SyncSigSimState n =>
        (Sum.map id (mapFullNetR (tagSyncSigMsg k)) x.1,
          tagSimState k ⟨st.keys, x.2.net⟩))).mpr ⟨r, hr, rfl⟩
    exact ProbOracleComp.support_simulate_subset _ _
      (Eq.mp (congrArg (fun u => _ ∈ OracleComp.support u)
        (sim_lower_keyTagged S k rounds κ b C iq st).symm) hm)

private def simMetaEquiv (S : WordSignatureScheme) (m κ : ℕ) :
    MultiSyncSigSimState S (m + 1) κ ≃
      SyncSigBoundedKeys S (m + 1) κ × Unit × NetTbl m where
  toFun s := (s.keys, (), s.sessions)
  invFun t := ⟨t.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem oppt_multiSim_handle {m rounds cS dS : ℕ} (S : WordSignatureScheme)
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpad : ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
      (encSyncSigSimRaw m) (encSyncSigSimPadded m rounds cS dS)) :
    let iI := WordInterface.net (multiSyncSigIdealNetPort (m + 1))
    let iE := WordInterface.net (multiSyncSigRealNetPort (m + 1))
    let codec := fun κ _ => metaTblCodec S m rounds cS dS κ Decoder.unit (simMetaEquiv S m κ)
    IsOraclePPTOn (encHandlerCall (encPPTParam (m + 1)) (encFinite iE.Channel) encBits)
      (encProd encBits encBits) fun x =>
        wordHandle (multiSyncSigSim S (m + 1) rounds cap) iI iE codec x.1 x.2.1 x.2.2 := by
  intro iI iE codec
  let realP := multiSyncSigRealNetPort (m + 1)
  let netP := multiSyncSigFullNetPort (m + 1)
  let eBase := encProd (encPPTParam (m + 1)) (encMetaRaw m encUnit)
  have hp := (fst eBase netP.query).fst'
  have huntagR : ComputableInPolyTime (Sum.map id (mapFullNetR (untagWord (m + 1))))
      (syncSigRealNetPort (m + 1)).reply realP.reply :=
    (sumElim (sumInl _ _) ((sumInr _ _).comp (cpt_untagFullNetR m))).of_enc_eq
      fun | .inl _ => rfl | .inr _ => rfl
  let eReq := encProd (encFinite Unit) encBits
  have hnr := fst (encNetRunCtx m) eReq
  have hhand : IsOraclePPTOn (encStatelessHandlerCall (encNetRunCtx m) (encFinite Unit)) encBits
      (fun (ctx, req) => wordLiftHandler (m + 1) ctx.1.1.replyBound ctx.2.1 req) :=
    IsOraclePPTOn.query_take (Operation := Unit) ()
      ((cpt_liftIdealQ (m + 1)).comp (hnr.snd'.fst'.prod
        ((syncSigIdealNetPort (m + 1)).queryDecoder.computableInPolyTime.comp
          (snd (encNetRunCtx m) eReq).snd'))).encoding_comp
      ((by realize_ppt : ComputableInPolyTime PPTParam.replyBound (encPPTParam (m + 1))
        encUnary).comp hnr.fst'.fst')
  have hR := oppt_multiNet_tbl (Op := Unit) (eR := (syncSigRealNetPort (m + 1)).reply) hpad
    (hcap.comp ((cpt_ppt_secParam (m + 1)).comp hp))
    ((computable_syncSig_corrupt_sorted (m + 1)).comp ((cpt_ppt_corrupted (m + 1)).comp hp))
    (sumInr (multiSyncSigPartyPort (m + 1)).reply netP.reply).encoding_comp
    huntagR.encoding_comp fun sd =>
      (isOraclePPTOn_syncSigSim_handle (keyTaggedWordSig S (m + 1)) sd
        rounds).isOraclePPTOn_simulate (operationEncoding := encFinite Unit)
        (handler := fun ctx req => wordLiftHandler (m + 1) ctx.1.1.replyBound ctx.2.1 req)
        ((fst _ _).prod ((sumInr (syncSigPartyPort (m + 1)).query
          (syncSigFullNetPort (m + 1)).query).comp (snd _ _).snd')) hhand
  have hL : IsOraclePPTOn (Operation := Unit)
      (encProd eBase (multiSyncSigPartyPort (m + 1)).query) (encProd encBits encBits) _ :=
    ((const (realP.reply (.inl none))).prod (fst eBase _).snd'.encoding_comp).isOraclePPTOn
  refine ((IsOraclePPTOn.sumElimSnd hL hR).preprocess
    (cpt_metaTbl_prep S Decoder.unit realP hpad)).of_eq fun ⟨p, ⟨_, qw⟩, sw⟩ => ?_
  dsimp only [Function.comp_apply, wordHandle, iE, WordInterface.net, unpackMetaRaw]
  rcases realP.queryDecoder.decode qw with _ | nq
  · rfl
  · dsimp only [Sum.elim, multiSyncSigSim, StateT.run]
    by_cases hg : multiSyncSigNetQFits p.corrupted (cap p.secParam) nq = true
    · rw [ite_eq_left hg, ite_eq_left hg, decEntryRaw_lookup_encNetTbl]
      let kp := multiSyncSigFullNetQEquiv (m + 1) nq
      let s := (codec p.secParam p.corrupted).decode sw
      have hsim := sim_lower_keyTagged S kp.1 rounds p.secParam p.replyBound p.corrupted kp.2
        ⟨s.keys.keys, s.getSession p.corrupted kp.1⟩
      refine ((congrArg (_ <$> ·) hsim).trans (Functor.map_map _ _ _)).trans
        (Eq.trans ?_ ((congrArg (_ <$> ·) (ProbOracleComp.lowerWith_map iI p.replyBound _ _)).trans
          (Functor.map_map _ _ _)).symm)
      refine congrArg (· <$> _) (funext fun r => Prod.ext (congrArg realP.reply ?_)
        (encMetaRaw_upsert _ _ _ _ _))
      cases r.1 <;> simp [untagFullNetR_tag]
    · rw [ite_eq_right hg, ite_eq_right hg]
      rfl

/-- **Efficiency certificate only (`#1212`, `#10521`; no security or `EmulatesOn` claim, and no
equivalence with ITM UC).** For every fixed `n ≥ 1`, `rounds : ℕ`, and polynomial-time computable
`cap : ℕ → ℕ` (from unary `κ` to binary `encNat`; `PolynomiallyBounded cap` is not required),
`multiSyncSigSim S n rounds cap` is uniform strict PPT over
`(DolevStrong.multiSyncSigIdealNetPort n, multiSyncSigRealNetPort n)`. The implicit
potential-padding growth factor is exponential in `n * rounds`. -/
theorem multiSyncSigSim_isPPT (S : WordSignatureScheme) (n rounds : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    (multiSyncSigSim S n rounds cap).IsPPT
      (multiSyncSigIdealNetPort n) (multiSyncSigRealNetPort n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨cR, dR, hrep⟩ := (syncSigIdealNetPort (m + 1)).exists_decodeReply_length_bound
  let iI := WordInterface.net (multiSyncSigIdealNetPort (m + 1))
  let realP := multiSyncSigRealNetPort (m + 1)
  let qB (w : List Bool) := (realP.query (realP.queryDecoder.decode w)).length
  refine mk_metaTbl_isPPT S m rounds cR dR Decoder.unit _ iI (WordInterface.net realP)
    (fun κ _ => simMetaEquiv S m κ) (const ()) (fun _ _ _ => Functor.map_map _ _ _)
    (qB := qB) realP.queryDecoder.computableInPolyTime.polyBounded_length fun cS dS hsign hpad =>
      ⟨oppt_multiSim_handle S hcap hpad, fun p req s y hy => ?_⟩
  let s' : MultiSyncSigSimState S (m + 1) p.secParam := s
  change y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
    (((multiSyncSigSim S (m + 1) rounds cap p.secParam p.corrupted).handle
      (realP.queryDecoder.decode req.2)).run s')) at hy
  rcases hq : realP.queryDecoder.decode req.2 with _ | nq <;> rw [hq] at hy
  · exact (WordInterface.eq_of_mem_lowerWith_pure hy) ▸ Nat.le_add_right _ _
  · dsimp only [multiSyncSigSim, StateT.run] at hy
    split_ifs at hy
    · rw [ProbOracleComp.lowerWith_map] at hy
      obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      let kp := multiSyncSigFullNetQEquiv (m + 1) nq
      obtain ⟨rT, -, hrt⟩ := exists_mem_support_syncSigSim_keyTagged S kp.1 rounds p.secParam
        p.replyBound p.corrupted kp.2 ⟨s'.keys.keys, s'.getSession p.corrupted kp.1⟩ hr
      obtain ⟨hk, hql⟩ := length_tagSyncSigFullNetQ_equiv_le nq
      have hqeq : qB req.2 = ((multiSyncSigFullNetPort (m + 1)).query nq).length + 1 :=
        congrArg (fun q => (realP.query q).length) hq
      exact length_metaTbl_upsert_le (eM := encUnit) s'.keys () s'.sessions kp.1
        p.corrupted r.2.net (hk.trans (by omega))
        ((length_syncSigSim_handle_le hsign hrep kp.1.sender p
          (.inr (tagSyncSigFullNetQ kp.1 kp.2)) _ hrt).trans
          (Nat.add_le_add_left (syncSigMultiStepGrowth_ge le_rfl (Nat.le_add_left _ _)
            ((Nat.succ_le_succ hql).trans_eq hqeq.symm) (Nat.le_add_right _ 16)) _))
    · exact (WordInterface.eq_of_mem_lowerWith_pure hy) ▸ Nat.le_add_right _ _

/-- **Efficiency closure only (`#1212`, `#5293`, `#10521`; no security or `EmulatesOn` claim, and no
equivalence with ITM UC).** Composing `multiSyncSigSim S n rounds cap` with any
`SteadyAdversaryAdmissible` adversary `A` yields a uniform strict-PPT ideal-world adversary over
`(DolevStrong.multiSyncSigIdealNetPort n, control)` whenever `cap` is polynomial-time computable
from unary `κ` to binary `encNat`. -/
theorem isPPT_compSim_multiSyncSigSim (S : WordSignatureScheme) (n rounds : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (multiSyncSigRealNetPort n) control A) :
    (compSim (multiSyncSigSim S n rounds cap) A).IsPPT (multiSyncSigIdealNetPort n) control :=
  hA.isPPT_compSim (multiSyncSigSim_isPPT S n rounds hcap)

end

end Cslib.Crypto.Protocols.UC

end
