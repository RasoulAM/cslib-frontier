/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.Ports

/-!
# Certified Binary Word Ports for Feldman VSS (`UCVSS`) and `fvss`

Total, polynomial-time-decodable `WordPort` presentations of the party, backdoor, hybrid-network,
and statically routed network interfaces of `fvss`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean`), `fvssNet`, and `vssProtocol`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/Protocol.lean`), parameterized over total
payload decoders (decS / decF and decL / decG; `#10521`, `#8377`).

The `fvssNet` backdoor port reuses `broadcastBackPort` and `smtBack`, party indices use
`WordPort.finDecoder n` (requiring `[NeZero n]`), and party sets use `broadcastPartySetDecoder n`.
`vssSubInEquiv` and `vssSubOutEquiv` isolate the only variable-length `List Bool` payloads
(`VSSSubIn.sendShare` and `VSSSubOut.shareOut`) on the left branch of a sum.

## Model boundary

Library infrastructure for this library's static-corruption, fixed-`n`, single-session, pull-based
word-port UC model (`#6043`, `#11047`, `#5293`). No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCVSS.vssInputPort`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssPartyPort`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssBackPort`: per-party, `n`-party, and backdoor word ports for
  `fvss` (covering `fvssCommitted` and `fvssHiding`).
* `Cslib.Crypto.Protocols.UC.UCVSS.vssSubInEquiv`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssSubOutEquiv`: equivalences separating `sendShare` and
  `shareOut` from the remaining constructors of `VSSSubIn` and `VSSSubOut`.
* `Cslib.Crypto.Protocols.UC.UCVSS.vssSubInputPort`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssNetBackPort`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssHybridNetPort`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssProtocolNetPort`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssRealNetPort`,
  `Cslib.Crypto.Protocols.UC.UCVSS.vssIdealNetPort`: subroutine, scheduling, unrouted, and
  statically routed word ports for `fvssNet`, `vssHybrid`, `vssProtocol`, and `fvss`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.UCVSS

open Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

/-- Per-party word port for `VSSInput S` and `VSSOutput S` over a secret decoder `decS`. -/
def vssInputPort {S : Type} {encS : S ↪ List Bool} (decS : Decoder encS) :
    WordPort (VSSInput S) (VSSOutput S) :=
  .ofEquiv
    (port_equiv% (VSSInput S ≃ S ⊕ Bool)
      | .deal s <=> .inl s
      | .openReq <=> .inr false
      | .poll <=> .inr true)
    (decS.sum .bool)
    (port_equiv% (VSSOutput S ≃ S ⊕ Bool)
      | .reconstructed s <=> .inl s
      | .dealt <=> .inr true
      | .aborted <=> .inr false)
    (decS.sum .bool)

/-- `n`-party word port for `fvss` and `vssProtocol`. -/
def vssPartyPort (n : ℕ) [NeZero n] {S : Type} {encS : S ↪ List Bool}
    (decS : Decoder encS) : WordPort (Fin n × VSSInput S) (Option (VSSOutput S)) :=
  WordPort.party (vssInputPort decS)

/-- Backdoor word port for `fvss n dealer S L leak` over decoders `decS` and `decL`. -/
def vssBackPort (n : ℕ) [NeZero n] {S L : Type} {encS : S ↪ List Bool}
    {encL : L ↪ List Bool} (decS : Decoder encS) (decL : Decoder encL) :
    WordPort (VSSBackQ n S) (VSSBackR n S L) :=
  let dSet := broadcastPartySetDecoder n
  .ofEquiv
    (port_equiv% (VSSBackQ n S ≃ Bool ⊕ Option S ⊕ (Bool × Fin n))
      | .poll <=> .inl false
      | .finalizeDeal <=> .inl true
      | .corruptDeal v <=> .inr (.inl v)
      | .deliverDeal i <=> .inr (.inr (false, i))
      | .deliverOpen i <=> .inr (.inr (true, i)))
    (Decoder.bool.sum ((Decoder.option decS).sum (Decoder.bool.pair (WordPort.finDecoder n))))
    (port_equiv% (VSSBackR n S L ≃ Option (Option L × Option Bool × Option S ×
        Finset (Fin n) × Finset (Fin n) × Finset (Fin n)))
      | .ack <=> none
      | .status ⟨sl, d, os, oq, dd, od⟩ <=> some (sl, d, os, oq, dd, od))
    (Decoder.option ((Decoder.option decL).pair ((Decoder.option .bool).pair
      ((Decoder.option decS).pair (dSet.pair (dSet.pair dSet))))))

/-- Equivalence separating the variable-length `sendShare` payload of `VSSSubIn` from its ten
remaining constructors. -/
def vssSubInEquiv (n : ℕ) (F G : Type) (t : ℕ) :
    VSSSubIn n F G t ≃ (Fin n × List Bool) ⊕
      (Option (Fin (t + 1) → G) ⊕ Option (Fin n) ⊕ (Bool ⊕ Fin n) ⊕
        Option (Fin n → Option F) ⊕ (F ⊕ Fin n)) :=
  port_equiv% (VSSSubIn n F G t ≃ (Fin n × List Bool) ⊕
      (Option (Fin (t + 1) → G) ⊕ Option (Fin n) ⊕ (Bool ⊕ Fin n) ⊕
        Option (Fin n → Option F) ⊕ (F ⊕ Fin n)))
    | .sendShare j w <=> .inl (j, w)
    | .pollCommit <=> .inr (.inl none)
    | .sendCommit c <=> .inr (.inl (some c))
    | .recvShare <=> .inr (.inr (.inl none))
    | .flushShare j <=> .inr (.inr (.inl (some j)))
    | .sendComplain b <=> .inr (.inr (.inr (.inl (.inl b))))
    | .pollComplain j <=> .inr (.inr (.inr (.inl (.inr j))))
    | .pollResolve <=> .inr (.inr (.inr (.inr (.inl none))))
    | .sendResolve m <=> .inr (.inr (.inr (.inr (.inl (some m)))))
    | .sendOpen s <=> .inr (.inr (.inr (.inr (.inr (.inl s)))))
    | .pollOpen j <=> .inr (.inr (.inr (.inr (.inr (.inr j)))))

/-- Equivalence separating the variable-length `shareOut` payload of `VSSSubOut` from its four
broadcast-output constructors. -/
def vssSubOutEquiv (n : ℕ) (F G : Type) (t : ℕ) :
    VSSSubOut n F G t ≃ List Bool ⊕
      (Option (Fin (t + 1) → G) ⊕ Option Bool ⊕ Option (Fin n → Option F) ⊕ Option F) :=
  port_equiv% (VSSSubOut n F G t ≃ List Bool ⊕
      (Option (Fin (t + 1) → G) ⊕ Option Bool ⊕ Option (Fin n → Option F) ⊕ Option F))
    | .shareOut w <=> .inl w
    | .commitOut (.delivered m) <=> .inr (.inl m)
    | .complainOut (.delivered m) <=> .inr (.inr (.inl m))
    | .resolveOut (.delivered m) <=> .inr (.inr (.inr (.inl m)))
    | .openOut (.delivered m) <=> .inr (.inr (.inr (.inr m)))

/-- Per-party word port for the `(fsmt, fbc)` subroutine network `fvssNet`. -/
def vssSubInputPort (n : ℕ) [NeZero n] (t : ℕ) {F G : Type}
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG) :
    WordPort (VSSSubIn n F G t) (VSSSubOut n F G t) :=
  let dFin := WordPort.finDecoder n
  let dCom := Decoder.finFn (t + 1) decG
  let dRes := Decoder.finFn n (Decoder.option decF)
  .ofEquiv (vssSubInEquiv n F G t)
    ((dFin.pair .bits).sum ((Decoder.option dCom).sum ((Decoder.option dFin).sum
      ((Decoder.bool.sum dFin).sum ((Decoder.option dRes).sum (decF.sum dFin))))))
    (vssSubOutEquiv n F G t)
    (Decoder.bits.sum ((Decoder.option dCom).sum ((Decoder.option .bool).sum
      ((Decoder.option dRes).sum (Decoder.option decF)))))

/-- Backdoor word port for `fvssNet`, reusing `broadcastBackPort` and `smtBack`. -/
def vssNetBackPort (n : ℕ) [NeZero n] (t : ℕ) {F G : Type}
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG) :
    WordPort (VSSNetBackQ n F G t) (VSSNetBackR n F G t) :=
  let dFin := WordPort.finDecoder n
  let pCom := broadcastBackPort n (Decoder.finFn (t + 1) decG)
  let pCmp := broadcastBackPort n Decoder.bool
  let pRes := broadcastBackPort n (Decoder.finFn n (Decoder.option decF))
  let pOpn := broadcastBackPort n decF
  .ofEquiv
    (port_equiv% (VSSNetBackQ n F G t ≃
        BroadcastBackQ n (Fin (t + 1) → G) ⊕ (Fin n × SmtBackdoor) ⊕
          (Fin n × BroadcastBackQ n Bool) ⊕ BroadcastBackQ n (Fin n → Option F) ⊕
          (Fin n × BroadcastBackQ n F))
      | .commitB q <=> .inl q
      | .shareB j q <=> .inr (.inl (j, q))
      | .complainB j q <=> .inr (.inr (.inl (j, q)))
      | .resolveB q <=> .inr (.inr (.inr (.inl q)))
      | .openB j q <=> .inr (.inr (.inr (.inr (j, q)))))
    (pCom.queryDecoder.sum ((dFin.pair smtBack.queryDecoder).sum
      ((dFin.pair pCmp.queryDecoder).sum (pRes.queryDecoder.sum (dFin.pair pOpn.queryDecoder)))))
    (port_equiv% (VSSNetBackR n F G t ≃
        BroadcastBackR n (Fin (t + 1) → G) ⊕ SmtStatus ⊕
          BroadcastBackR n Bool ⊕ BroadcastBackR n (Fin n → Option F) ⊕ BroadcastBackR n F)
      | .commitR r <=> .inl r
      | .shareR r <=> .inr (.inl r)
      | .complainR r <=> .inr (.inr (.inl r))
      | .resolveR r <=> .inr (.inr (.inr (.inl r)))
      | .openR r <=> .inr (.inr (.inr (.inr r))))
    (pCom.replyDecoder.sum (smtBack.replyDecoder.sum
      (pCmp.replyDecoder.sum (pRes.replyDecoder.sum pOpn.replyDecoder))))

/-- Scheduling network word port for `vssHybrid`. -/
def vssHybridNetPort (n : ℕ) [NeZero n] : WordPort (VSSHybridNetQ n) VSSHybridNetR :=
  .ofEquiv
    (port_equiv% (VSSHybridNetQ n ≃ Bool ⊕ ((Bool × Bool) × Fin n))
      | .stepDealer <=> .inl false
      | .stepDealerResolve <=> .inl true
      | .stepPartyCheck i <=> .inr ((false, false), i)
      | .stepFinishDeal i <=> .inr ((false, true), i)
      | .stepOpen i <=> .inr ((true, false), i)
      | .stepFinishOpen i <=> .inr ((true, true), i))
    (Decoder.bool.sum ((Decoder.bool.pair .bool).pair (WordPort.finDecoder n)))
    (port_equiv% (VSSHybridNetR ≃ Unit) | .ack <=> ()) .unit

/-- Unrouted network word port of `vssProtocol`. -/
def vssProtocolNetPort (n : ℕ) [NeZero n] (t : ℕ) {F G : Type}
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG) :
    WordPort (VSSFullNetQ n F G t) (VSSFullNetR n F G t) :=
  WordPort.sum (vssHybridNetPort n)
    (WordPort.sum (WordPort.party (vssSubInputPort n t decF decG)) (vssNetBackPort n t decF decG))

/-- Statically routed real network word port of `vssProtocol`. -/
def vssRealNetPort (n : ℕ) [NeZero n] (t : ℕ) {F G : Type}
    {encF : F ↪ List Bool} {encG : G ↪ List Bool} (decF : Decoder encF) (decG : Decoder encG) :
    WordPort (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t)) :=
  WordPort.sum (vssPartyPort n decF) (vssProtocolNetPort n t decF decG)

/-- Statically routed ideal network word port of `fvss n dealer S L leak`. -/
def vssIdealNetPort (n : ℕ) [NeZero n] {S L : Type}
    {encS : S ↪ List Bool} {encL : L ↪ List Bool} (decS : Decoder encS) (decL : Decoder encL) :
    WordPort (RoutedNetQ n (VSSInput S) (VSSBackQ n S))
      (RoutedNetR (VSSOutput S) (VSSBackR n S L)) :=
  WordPort.sum (vssPartyPort n decS) (vssBackPort n decS decL)

end Cslib.Crypto.Protocols.UC.UCVSS

end
