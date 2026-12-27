/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord.NetPPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.MultiWordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetSingleSlot

/-!
# Word Ports and State Codec of the Explicit-Broadcast Commitment Protocol

Certified word ports for the wire types of `multiHComWordProtocolOfBC n cap`, and the binary codec
of its state (#1212). The composed port is `WordPort.hetMultiNet` over per-slot ports, so slot `0`
(the `fMultiBCWord` slot) can be exchanged by the single-slot lemmas of `UC.PPT.HetSingleSlot`.

All ports need `n ≥ 1`: for `n = 0` the scheduling queries carry a party index and have no total
decoder.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiHComBCKeyEquiv`, `encMultiHComBCKey`, `multiHComBCKeyDecoder`,
  `multiHComBCNetQEquiv`, `encMultiHComBCNetQ`, `multiHComBCNetQDecoder`: codecs of broadcast keys
  and scheduling queries.
* `Cslib.Crypto.Protocols.UC.multiHComBCNetPort`, `multiHComBCSubPartyPort`,
  `multiHComBCSubBackPort`, `multiHComBCSubNetPort`, `multiHComBCCompNetPort`,
  `multiHComBCRealNetPort`: word ports of the hybrid protocol, its slots, and the composed protocol.
* `Cslib.Crypto.Protocols.UC.encMultiHComBCWordState`, `multiHComBCWordStateDecoder`: codec of the
  hybrid state.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM MultiHComProtocolWord

/-! ### Broadcast keys and scheduling queries -/

/-- Sum equivalence for `MultiHComBCKey n`, in constructor order. -/
@[expose] def multiHComBCKeyEquiv (n : ℕ) :
    MultiHComBCKey n ≃ VerKey n ⊕ (CheckKey n ⊕ (CheckKey n ⊕ VerKey n)) :=
  port_equiv% (MultiHComBCKey n ≃ VerKey n ⊕ (CheckKey n ⊕ (CheckKey n ⊕ VerKey n)))
    | .ackMask vk <=> .inl vk
    | .challenge ck <=> .inr (.inl ck)
    | .response ck <=> .inr (.inr (.inl ck))
    | .pubVer vk <=> .inr (.inr (.inr vk))

/-- Encoding of the constructor payloads of `MultiHComBCKey n`. -/
abbrev encMultiHComBCKeyPayload (n : ℕ) :=
  encSum (encVerKey n) (encSum (encCheckKey n) (encSum (encCheckKey n) (encVerKey n)))

/-- Binary encoding of `MultiHComBCKey n`. -/
@[expose] def encMultiHComBCKey (n : ℕ) : MultiHComBCKey n ↪ List Bool :=
  (multiHComBCKeyEquiv n).toEmbedding.trans (encMultiHComBCKeyPayload n)

/-- Total decoder for `encMultiHComBCKey n` (`n ≥ 1`). -/
@[expose] def multiHComBCKeyDecoder (n : ℕ) [NeZero n] : Decoder (encMultiHComBCKey n) :=
  ((verKeyDecoder n).sum ((checkKeyDecoder n).sum
    ((checkKeyDecoder n).sum (verKeyDecoder n)))).mapEquiv (multiHComBCKeyEquiv n)

/-- Sum equivalence for `MultiHComBCNetQ n`, in constructor order. -/
@[expose] def multiHComBCNetQEquiv (n : ℕ) :
    MultiHComBCNetQ n ≃ MultiHComNetQ n ⊕ (Fin n × MultiHComBCKey n) :=
  port_equiv% (MultiHComBCNetQ n ≃ MultiHComNetQ n ⊕ (Fin n × MultiHComBCKey n))
    | .step q <=> .inl q
    | .recv i key <=> .inr (i, key)

/-- Encoding of the constructor payloads of `MultiHComBCNetQ n`. -/
abbrev encMultiHComBCNetQPayload (n : ℕ) :=
  encSum (encMultiHComNetQ n) (encProd (encFinEnum (Fin n)) (encMultiHComBCKey n))

/-- Binary encoding of `MultiHComBCNetQ n`. -/
@[expose] def encMultiHComBCNetQ (n : ℕ) : MultiHComBCNetQ n ↪ List Bool :=
  (multiHComBCNetQEquiv n).toEmbedding.trans (encMultiHComBCNetQPayload n)

/-- Total decoder for `encMultiHComBCNetQ n` (`n ≥ 1`). -/
@[expose] def multiHComBCNetQDecoder (n : ℕ) [NeZero n] : Decoder (encMultiHComBCNetQ n) :=
  ((multiHComNetQDecoder n).sum
    ((WordPort.finDecoder n).pair (multiHComBCKeyDecoder n))).mapEquiv (multiHComBCNetQEquiv n)

/-- Word port of the scheduling network of `multiHComHybridWordOfBC n cap`. -/
@[expose] def multiHComBCNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComBCNetQ n) MultiHComNetR :=
  .ofDecoder (multiHComBCNetQDecoder n) multiHComNetRDecoder

/-! ### Subroutine slots and the composed network -/

/-- Party ports of the subroutine slots: `multiBCPartyPort n` at `0`, `hcomIn` parties after it. -/
@[expose] def multiHComBCSubPartyPort (n : ℕ) [NeZero n] : (j : Fin (pairCount n + 1)) →
    WordPort (Fin n × MultiHComBCSubIn n j) (Option (MultiHComBCSubOut n j)) :=
  Fin.cases (multiBCPartyPort n) fun _ => WordPort.party hcomIn

/-- Backdoor ports of the subroutine slots: `multiBCBackPort n` at `0`, `hcom2BackPort` after it. -/
@[expose] def multiHComBCSubBackPort (n : ℕ) [NeZero n] : (j : Fin (pairCount n + 1)) →
    WordPort (MultiHComBCSubBackQ n j) (MultiHComBCSubBackR n j) :=
  singleSlotPort (multiBCBackPort n) fun _ => hcom2BackPort

/-- Statically routed network ports of the subroutine slots. -/
abbrev multiHComBCSubNetPort (n : ℕ) [NeZero n] (j : Fin (pairCount n + 1)) :
    WordPort (RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComBCSubBackQ n j))
      (RoutedNetR (MultiHComBCSubOut n j) (MultiHComBCSubBackR n j)) :=
  WordPort.sum (multiHComBCSubPartyPort n j) (multiHComBCSubBackPort n j)

/-- Word port of the unrouted composed network of `multiHComWordProtocolOfBC n cap`. -/
@[expose] noncomputable def multiHComBCCompNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) :=
  (multiHComBCNetPort n).hetMultiNet (multiHComBCSubNetPort n)

/-- Word port of the statically routed real network of `multiHComWordProtocolOfBC n cap`. -/
noncomputable abbrev multiHComBCRealNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComBCRealQ n) (MultiHComBCRealR n) :=
  WordPort.sum (multiHComPartyPort n) (multiHComBCCompNetPort n)

/-! ### State codec -/

/-- Framed binary encoding of `MultiHComBCWordState n`. -/
enc_structure encMultiHComBCWordState (n : ℕ) : MultiHComBCWordState n where
  party : (encFinFn n (encMultiHComPartyWordState n)),
  view : (encFinFn n (encMultiHComPubWordState n))

/-- Total decoder for `encMultiHComBCWordState n` (`n ≥ 1`). -/
@[expose] def multiHComBCWordStateDecoder (n : ℕ) [NeZero n] :
    Decoder (encMultiHComBCWordState n) :=
  ((Decoder.finFn n (multiHComPartyWordStateDecoder n)).pair
    (Decoder.finFn n (multiHComPubWordStateDecoder n))).map
    (fun ⟨pt, vw⟩ => ⟨pt, vw⟩) (fun st => (st.party, st.view))
    (fun _ => rfl) (fun _ => rfl)

/- Boundary `n = 1` (`pairCount 1 = 0`): the broadcast slot is still present, and queries of both
kinds round-trip through the composed port. -/
private example :
    (multiHComBCRealNetPort 1).queryDecoder.decode
        ((multiHComBCRealNetPort 1).query (.inr (.outer (.step (.abort 0))))) =
        .inr (.outer (.step (.abort 0))) ∧
      (multiHComBCRealNetPort 1).queryDecoder.decode
        ((multiHComBCRealNetPort 1).query
          (.inr (.sub 0 (.inl (0, (⟨3, 0⟩, .broadcast [true])))))) =
        .inr (.sub 0 (.inl (0, (⟨3, 0⟩, .broadcast [true])))) :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _⟩

end Cslib.Crypto.Protocols.UC

end
