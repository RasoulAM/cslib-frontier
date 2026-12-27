/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.StateCodec

/-!
# Word Ports and State Codec of the Explicit-Broadcast Authenticated-GMW Protocol

Certified binary word ports for the wire types of `authGMWWordProtocolOfBC n cap`, and the binary
codec of its state `AuthGMWBCWordState n` (#1212). Existing codecs are reused without duplication:
`encAuthGMWSyncKey`, `authGMWSyncKeyDecoder`, `encAuthGMWNetQ`, `authGMWNetQDecoder`,
`authGMWNetRDecoder`, `authGMWSubPartyPort`, and `authGMWSubBackPort` from
`AuthGMWWordState.Ports`; `AuthGMWWordState.encPartyState`, `AuthGMWWordState.partyStateDecoder`,
`AuthGMWWordState.encPubState`, and `AuthGMWWordState.pubStateDecoder` from
`AuthGMWWordState.StateCodec`; and `multiBCPartyPort` and `multiBCBackPort` from
`Broadcast.MultiWordState`.

The composed port is `WordPort.hetMultiNet` over `Fin (pairCount n + 2)` per-slot ports with
`singleSlotPort` placing `multiBCBackPort n` at slot `0` and `authGMWSubBackPort n` on the tail, so
slot `0` can be exchanged via `UC.PPT.HetSingleSlot`. All decoders and ports require `[NeZero n]`:
at `n = 0`, `AuthGMWBCKey 0` and `AuthGMWBCSubBackQ 0 0` are empty and have no total decoder.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encAuthGMWOpenReady`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCKeyPayload`,
  `Cslib.Crypto.Protocols.UC.authGMWBCKeyEquiv`,
  `Cslib.Crypto.Protocols.UC.encAuthGMWBCKeyPayload`,
  `Cslib.Crypto.Protocols.UC.encAuthGMWBCKey`,
  `Cslib.Crypto.Protocols.UC.authGMWBCKeyDecoder`: codec of broadcast keys.
* `Cslib.Crypto.Protocols.UC.authGMWBCNetQEquiv`,
  `Cslib.Crypto.Protocols.UC.encAuthGMWBCNetQPayload`,
  `Cslib.Crypto.Protocols.UC.encAuthGMWBCNetQ`,
  `Cslib.Crypto.Protocols.UC.authGMWBCNetQDecoder`: codec of scheduling queries.
* `Cslib.Crypto.Protocols.UC.authGMWBCNetPort`, `Cslib.Crypto.Protocols.UC.authGMWBCSubPartyPort`,
  `Cslib.Crypto.Protocols.UC.authGMWBCSubBackPort`,
  `Cslib.Crypto.Protocols.UC.authGMWBCSubNetPort`,
  `Cslib.Crypto.Protocols.UC.authGMWBCCompNetPort`,
  `Cslib.Crypto.Protocols.UC.authGMWBCRealNetPort`: word ports of the hybrid protocol, its slots,
  and the composed protocol.
* `Cslib.Crypto.Protocols.UC.encAuthGMWBCWordState`,
  `Cslib.Crypto.Protocols.UC.authGMWBCWordStateDecoder`: codec of the hybrid state.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM AuthGMWWordState

/-! ### Broadcast keys and scheduling queries -/

/-- Binary encoding of an opening-readiness triple `(party, wire, recipient)`: unary `Fin n` party
indices and binary `encNat` wire index, matching `AuthGMWWordState.encPubState`. -/
abbrev encAuthGMWOpenReady (n : ℕ) : (Fin n × ℕ × Fin n) ↪ List Bool :=
  encProd (encFinEnum (Fin n)) (encProd encNat (encFinEnum (Fin n)))

/-- Constructor-payload sum equivalent to `AuthGMWBCKey n`. -/
abbrev AuthGMWBCKeyPayload (n : ℕ) : Type :=
  AuthGMWSyncKey n ⊕ (AuthGMWSyncKey n ⊕ (Fin n × ℕ × Fin n))

/-- Sum equivalence for `AuthGMWBCKey n`, in constructor order. -/
@[expose] def authGMWBCKeyEquiv (n : ℕ) : AuthGMWBCKey n ≃ AuthGMWBCKeyPayload n :=
  port_equiv% (AuthGMWBCKey n ≃ AuthGMWBCKeyPayload n)
    | .syncChallenge sk <=> .inl sk
    | .syncResponse sk <=> .inr (.inl sk)
    | .openReady i w r <=> .inr (.inr (i, w, r))

/-- Encoding of the constructor payloads of `AuthGMWBCKey n`. -/
abbrev encAuthGMWBCKeyPayload (n : ℕ) : AuthGMWBCKeyPayload n ↪ List Bool :=
  encSum (encAuthGMWSyncKey n) (encSum (encAuthGMWSyncKey n) (encAuthGMWOpenReady n))

/-- Binary encoding of `AuthGMWBCKey n`. -/
@[expose] def encAuthGMWBCKey (n : ℕ) : AuthGMWBCKey n ↪ List Bool :=
  (authGMWBCKeyEquiv n).toEmbedding.trans (encAuthGMWBCKeyPayload n)

/-- Total decoder for `encAuthGMWBCKey n` (`n ≥ 1`). -/
@[expose] def authGMWBCKeyDecoder (n : ℕ) [NeZero n] : Decoder (encAuthGMWBCKey n) :=
  let dF := WordPort.finDecoder n
  let dSK := authGMWSyncKeyDecoder n
  (dSK.sum (dSK.sum (dF.pair (Decoder.nat.pair dF)))).mapEquiv (authGMWBCKeyEquiv n)

/-- Sum equivalence for `AuthGMWBCNetQ n`, in constructor order. -/
@[expose] def authGMWBCNetQEquiv (n : ℕ) :
    AuthGMWBCNetQ n ≃ AuthGMWNetQ n ⊕ (Fin n × AuthGMWBCKey n) :=
  port_equiv% (AuthGMWBCNetQ n ≃ AuthGMWNetQ n ⊕ (Fin n × AuthGMWBCKey n))
    | .step q <=> .inl q
    | .recv i key <=> .inr (i, key)

/-- Encoding of the constructor payloads of `AuthGMWBCNetQ n`. -/
abbrev encAuthGMWBCNetQPayload (n : ℕ) :
    (AuthGMWNetQ n ⊕ (Fin n × AuthGMWBCKey n)) ↪ List Bool :=
  encSum (encAuthGMWNetQ n) (encProd (encFinEnum (Fin n)) (encAuthGMWBCKey n))

/-- Binary encoding of `AuthGMWBCNetQ n`. -/
@[expose] def encAuthGMWBCNetQ (n : ℕ) : AuthGMWBCNetQ n ↪ List Bool :=
  (authGMWBCNetQEquiv n).toEmbedding.trans (encAuthGMWBCNetQPayload n)

/-- Total decoder for `encAuthGMWBCNetQ n` (`n ≥ 1`). -/
@[expose] def authGMWBCNetQDecoder (n : ℕ) [NeZero n] : Decoder (encAuthGMWBCNetQ n) :=
  ((authGMWNetQDecoder n).sum
    ((WordPort.finDecoder n).pair (authGMWBCKeyDecoder n))).mapEquiv (authGMWBCNetQEquiv n)

/-- Word port of the outer scheduling network of `authGMWHybridWordOfBC n cap`, reusing
`AuthGMWNetR` and `authGMWNetRDecoder`. -/
@[expose] def authGMWBCNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWBCNetQ n) AuthGMWNetR :=
  .ofDecoder (authGMWBCNetQDecoder n) authGMWNetRDecoder

/-! ### Subroutine slots and the composed network -/

/-- Party ports of the subroutine slots: `multiBCPartyPort n` at `0`, `authGMWSubPartyPort n`
(`multiHComPartyPort n` at `1` and `authGMWPairPartyPort n` at `e.succ.succ`) after it. -/
@[expose] def authGMWBCSubPartyPort (n : ℕ) [NeZero n] : (j : Fin (pairCount n + 2)) →
    WordPort (Fin n × AuthGMWBCSubIn n j) (Option (AuthGMWBCSubOut n j)) :=
  Fin.cases (multiBCPartyPort n) (authGMWSubPartyPort n)

/-- Backdoor ports of the subroutine slots: `multiBCBackPort n` at `0`, `authGMWSubBackPort n`
after it, built with `singleSlotPort`. -/
@[expose] def authGMWBCSubBackPort (n : ℕ) [NeZero n] : (j : Fin (pairCount n + 2)) →
    WordPort (AuthGMWBCSubBackQ n j) (AuthGMWBCSubBackR n j) :=
  singleSlotPort (multiBCBackPort n) (authGMWSubBackPort n)

/-- Statically routed network ports of the subroutine slots. -/
abbrev authGMWBCSubNetPort (n : ℕ) [NeZero n] (j : Fin (pairCount n + 2)) :
    WordPort (RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWBCSubBackQ n j))
      (RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWBCSubBackR n j)) :=
  WordPort.sum (authGMWBCSubPartyPort n j) (authGMWBCSubBackPort n j)

/-- Word port of the unrouted composed network of `authGMWWordProtocolOfBC n cap`. -/
@[expose] noncomputable def authGMWBCCompNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) :=
  (authGMWBCNetPort n).hetMultiNet (authGMWBCSubNetPort n)

/-- Word port of the statically routed real network of `authGMWWordProtocolOfBC n cap`. -/
noncomputable abbrev authGMWBCRealNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWBCRealQ n) (AuthGMWBCRealR n) :=
  WordPort.sum (authGMWPartyPort n) (authGMWBCCompNetPort n)

/-! ### State codec -/

/-- Framed binary encoding of `AuthGMWBCWordState n`. -/
enc_structure encAuthGMWBCWordState (n : ℕ) : AuthGMWBCWordState n where
  party : (encFinFn n (encPartyState n)),
  view : (encFinFn n (encPubState n))

/-- Total decoder for `encAuthGMWBCWordState n` (`n ≥ 1`). -/
@[expose] def authGMWBCWordStateDecoder (n : ℕ) [NeZero n] :
    Decoder (encAuthGMWBCWordState n) :=
  ((Decoder.finFn n (partyStateDecoder n)).pair
    (Decoder.finFn n (pubStateDecoder n))).map
    (fun ⟨pt, vw⟩ => ⟨pt, vw⟩) (fun st => (st.party, st.view))
    (fun _ => rfl) (fun _ => rfl)

/- Boundary `n = 0`: `AuthGMWBCSubBackQ 0 0 = MultiBCBackQ 0` is empty, so no total backdoor port
exists for slot `0`. -/
private example (R : Type) : IsEmpty (WordPort (AuthGMWBCSubBackQ 0 0) R) :=
  ⟨fun p => (p.queryDecoder.decode []).1.sender.elim0⟩

/- Boundary `n = 1` (`pairCount 1 = 0`): slot `0` (broadcast) and slot `1` (`fMultiHComWord`) are
both present, and outer, `recv`, slot-`0`, and slot-`1` queries round-trip. -/
private example :
    (authGMWBCRealNetPort 1).queryDecoder.decode
        ((authGMWBCRealNetPort 1).query (.inr (.outer (.step .abort)))) =
        .inr (.outer (.step .abort)) ∧
      (authGMWBCRealNetPort 1).queryDecoder.decode
        ((authGMWBCRealNetPort 1).query (.inr (.outer (.recv 0 (.openReady 0 2 0))))) =
        .inr (.outer (.recv 0 (.openReady 0 2 0))) ∧
      (authGMWBCRealNetPort 1).queryDecoder.decode
        ((authGMWBCRealNetPort 1).query
          (.inr (.sub 0 (.inl (0, (⟨3, 0⟩, .broadcast [true])))))) =
        .inr (.sub 0 (.inl (0, (⟨3, 0⟩, .broadcast [true])))) ∧
      (authGMWBCRealNetPort 1).queryDecoder.decode
        ((authGMWBCRealNetPort 1).query
          (.inr (.sub (0 : Fin (pairCount 1 + 1)).succ (.inl (0, .queryCommit 0 2))))) =
        .inr (.sub (0 : Fin (pairCount 1 + 1)).succ (.inl (0, .queryCommit 0 2))) :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _⟩

end Cslib.Crypto.Protocols.UC

end
