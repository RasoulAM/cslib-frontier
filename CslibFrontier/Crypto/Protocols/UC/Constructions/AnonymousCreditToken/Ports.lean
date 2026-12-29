/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.PPT
public import CslibFrontier.Crypto.Protocols.UC.PortCodec

/-!
# Binary `WordPort` Codecs for VOLE-ACT Anonymous Credit Tokens

This module equips the `(n + 1)`-party VOLE-ACT hybrid protocol `voleACTHybrid`, its
`fnizk`-composed protocol `voleACTProtocol`, and the routed network interfaces of `fanon`, `fnizk`,
and `fact` with computable, total binary `WordPort` presentations (original library infrastructure
for `#8377` and `#10521`; no equivalence to the interactive Turing machine model of [Canetti2020] is
claimed).

## Encoding layout

Every numeric handle (`reqId`, `sid`, and issuer-side issuance/spend indices) and credit amount
(`amt`) uses **binary `encNat`** (never `encUnary`), matching `actInputPort`, `anonInputPort`,
`nizkInputPort`, and `encSpendReqWire`, so exponential credit ranges such as `maxCredit κ = 2 ^ κ`
remain polynomial-length in `κ`.

* `encIssueReqWire n` / `issueReqWireDecoder n`: framed tuple `(client, ctx, amt, com, proof)`
  using `WordPort.finDecoder (n + 1)`, `encBits`, binary `encNat`, `encBits`, and trailing unframed
  `encBits`. Reused for both `ACTNetQ.corruptIssueReq` and `ACTNetR.issueWire`.
* `anonRoutedNetPort n`, `nizkRoutedNetPort n`: `WordPort.sum` of the subroutine's party port and
  backdoor port, reusing `anonPartyPort`, `anonBackPort`, `nizkPartyPort`, and `nizkBackPort`
  without duplicating their codecs.
* `actNetPort n`: encodes `ACTNetQ n` via `actNetQEquiv n` as a three-leg sum
  `ACTNetQSetupSum ⊕ ACTNetQIssueSum n ⊕ ACTNetQSpendSum n` (setup, named issuance, and anonymous
  spend scheduling, with `ACTNetQ.anon` reusing `anonRoutedNetPort n`), and encodes `ACTNetR n` via
  `actNetREquiv n` as a right-nested five-way sum `ACTNetRSum n`.
* `actFullNetPort n`: `WordPort.sum (actNetPort n) (nizkRoutedNetPort n)` for `ACTFullNetQ n` /
  `ACTFullNetR n`.
* `actRealNetPort n`, `actIdealNetPort n`: statically routed network ports
  `WordPort.sum (actPartyPort n) (actFullNetPort n)` (definitionally equal to
  `Computational.outerNetPort (actPartyPort n) (actNetPort n) (nizkPartyPort n) nizkBackPort`) and
  `WordPort.sum (actPartyPort n) (actBackPort n)`.

All decoders are computable and total, and round-trip on every canonically encoded value.
Non-canonical bitstrings follow the underlying `Decoder` conventions (total fallback rather than a
reject-all rule; in particular `WordPort.finDecoder (n + 1)` reduces arbitrary unary-decoded words
modulo `n + 1`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOLEACT.encIssueReqWire`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.issueReqWireDecoder`: binary codec for `IssueReqWire n`.
* `Cslib.Crypto.Protocols.UC.VOLEACT.anonRoutedNetPort`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.nizkRoutedNetPort`: routed subroutine network word ports.
* `Cslib.Crypto.Protocols.UC.VOLEACT.ACTNetQSetupSum`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.ACTNetQIssueSum`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.ACTNetQSpendSum`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.ACTNetQSum`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.ACTNetRSum`: sum payload representations of `ACTNetQ n` and
  `ACTNetR n`.
* `Cslib.Crypto.Protocols.UC.VOLEACT.actNetQEquiv`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actNetREquiv`: exposed bijective payload equivalences.
* `Cslib.Crypto.Protocols.UC.VOLEACT.encACTNetQSum`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.encACTNetRSum`: binary wire encodings of `ACTNetQSum n` and
  `ACTNetRSum n`.
* `Cslib.Crypto.Protocols.UC.VOLEACT.actNetPort`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actFullNetPort`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actRealNetPort`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actIdealNetPort`: total binary network word ports for
  `voleACTHybrid`, `voleACTProtocol`, and `fact`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid-protocol
  interface context.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit token issuance and spending context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT

open Cslib.Crypto.Protocols.UC
open Turing.MultiTapeTM

/-! ### Named issuance wire codec and routed subroutine ports -/

/-- Binary wire encoding of `IssueReqWire n` as a framed tuple `(client, ctx, amt, com, proof)`
using `encFinEnum (Fin (n + 1))`, `encBits`, binary `encNat`, `encBits`, and trailing unframed
`encBits`, paired with its total decoder `issueReqWireDecoder n`. -/
dec_structure encIssueReqWire issueReqWireDecoder (n : ℕ) : IssueReqWire n where
  client : (WordPort.finDecoder (n + 1)), ctx : Decoder.bits, amt : Decoder.nat,
  com : Decoder.bits, proof : Decoder.bits

/-- Total binary routed network port for the embedded `(n + 1)`-party `fanon` channel. -/
abbrev anonRoutedNetPort (n : ℕ) :
    WordPort (RoutedNetQ (n + 1) AnonInput AnonBackQ) (RoutedNetR AnonOutput AnonBackR) :=
  WordPort.sum (anonPartyPort n) anonBackPort

/-- Total binary routed network port for the composed `(n + 1)`-party `fnizk` subroutine. -/
abbrev nizkRoutedNetPort (n : ℕ) :
    WordPort (RoutedNetQ (n + 1) NIZKInput NIZKBackQ) (RoutedNetR NIZKOutput NIZKBackR) :=
  WordPort.sum (nizkPartyPort n) nizkBackPort

/-! ### Sum payload representations for `ACTNetQ` and `ACTNetR` -/

/-- Setup-leg sum payload of `ACTNetQ n` (`getParams`, `setCorruptPK`). -/
abbrev ACTNetQSetupSum : Type :=
  Unit ⊕ List Bool

/-- Named-issuance-leg sum payload of `ACTNetQ n` (`clientSendIssue`, `deliverIssueReq`,
`corruptIssueReq`, `issuerFinishVerifyIssue`, `readIssueReply`, `deliverIssueReply`). -/
abbrev ACTNetQIssueSum (n : ℕ) : Type :=
  ℕ ⊕ ℕ ⊕ IssueReqWire n ⊕ ℕ ⊕ ℕ ⊕ (ℕ × ℕ × Option (List Bool))

/-- Anonymous-spend-leg sum payload of `ACTNetQ n` (`clientSendSpend`, `anon`, `issuerPollSpend`,
`issuerFinishVerifySpend`, `clientFinishSpend`). -/
abbrev ACTNetQSpendSum (n : ℕ) : Type :=
  ℕ ⊕ RoutedNetQ (n + 1) AnonInput AnonBackQ ⊕ Unit ⊕ ℕ ⊕ ℕ

/-- Three-leg sum payload representation of `ACTNetQ n` (setup, issuance, and spend). -/
abbrev ACTNetQSum (n : ℕ) : Type :=
  ACTNetQSetupSum ⊕ ACTNetQIssueSum n ⊕ ACTNetQSpendSum n

/-- Right-nested sum payload representation of `ACTNetR n`. -/
abbrev ACTNetRSum (n : ℕ) : Type :=
  (List Bool × Option (List Bool)) ⊕ Option (IssueReqWire n) ⊕ Option (Option (List Bool)) ⊕
    RoutedNetR AnonOutput AnonBackR ⊕ Unit

/-- Bijective payload representation of `ACTNetQ n` as `ACTNetQSum n`, reusing `IssueReqWire n` for
`ACTNetQ.corruptIssueReq`. -/
@[expose] def actNetQEquiv (n : ℕ) : ACTNetQ n ≃ ACTNetQSum n where
  toFun
    | .getParams => .inl (.inl ())
    | .setCorruptPK pk => .inl (.inr pk)
    | .clientSendIssue reqId => .inr (.inl (.inl reqId))
    | .deliverIssueReq reqId => .inr (.inl (.inr (.inl reqId)))
    | .corruptIssueReq cl ctx amt com pf => .inr (.inl (.inr (.inr (.inl ⟨cl, ctx, amt, com, pf⟩))))
    | .issuerFinishVerifyIssue idx => .inr (.inl (.inr (.inr (.inr (.inl idx)))))
    | .readIssueReply idx => .inr (.inl (.inr (.inr (.inr (.inr (.inl idx))))))
    | .deliverIssueReply reqId idx sig? => .inr (.inl (.inr (.inr (.inr (.inr (.inr
        (reqId, idx, sig?)))))))
    | .clientSendSpend sid => .inr (.inr (.inl sid))
    | .anon q => .inr (.inr (.inr (.inl q)))
    | .issuerPollSpend => .inr (.inr (.inr (.inr (.inl ()))))
    | .issuerFinishVerifySpend sid => .inr (.inr (.inr (.inr (.inr (.inl sid)))))
    | .clientFinishSpend sid => .inr (.inr (.inr (.inr (.inr (.inr sid)))))
  invFun
    | .inl (.inl ()) => .getParams
    | .inl (.inr pk) => .setCorruptPK pk
    | .inr (.inl (.inl reqId)) => .clientSendIssue reqId
    | .inr (.inl (.inr (.inl reqId))) => .deliverIssueReq reqId
    | .inr (.inl (.inr (.inr (.inl ⟨cl, ctx, amt, com, pf⟩)))) =>
      .corruptIssueReq cl ctx amt com pf
    | .inr (.inl (.inr (.inr (.inr (.inl idx))))) => .issuerFinishVerifyIssue idx
    | .inr (.inl (.inr (.inr (.inr (.inr (.inl idx)))))) => .readIssueReply idx
    | .inr (.inl (.inr (.inr (.inr (.inr (.inr (reqId, idx, sig?))))))) =>
      .deliverIssueReply reqId idx sig?
    | .inr (.inr (.inl sid)) => .clientSendSpend sid
    | .inr (.inr (.inr (.inl q))) => .anon q
    | .inr (.inr (.inr (.inr (.inl ())))) => .issuerPollSpend
    | .inr (.inr (.inr (.inr (.inr (.inl sid))))) => .issuerFinishVerifySpend sid
    | .inr (.inr (.inr (.inr (.inr (.inr sid))))) => .clientFinishSpend sid
  left_inv q := by cases q <;> rfl
  right_inv x := by
    rcases x with (⟨⟩ | _) | (_ | _ | ⟨_, _, _, _, _⟩ | _ | _ | ⟨_, _, _⟩) |
      (_ | _ | ⟨⟩ | _ | _) <;> rfl

/-- Bijective payload representation of `ACTNetR n` as `ACTNetRSum n`. -/
@[expose] def actNetREquiv (n : ℕ) : ACTNetR n ≃ ACTNetRSum n where
  toFun
    | .params ck pk? => .inl (ck, pk?)
    | .issueWire msg? => .inr (.inl msg?)
    | .issueReply sig? => .inr (.inr (.inl sig?))
    | .anonReply r => .inr (.inr (.inr (.inl r)))
    | .ack => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl (ck, pk?) => .params ck pk?
    | .inr (.inl msg?) => .issueWire msg?
    | .inr (.inr (.inl sig?)) => .issueReply sig?
    | .inr (.inr (.inr (.inl r))) => .anonReply r
    | .inr (.inr (.inr (.inr ()))) => .ack
  left_inv r := by cases r <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | _ | _ | _ | ⟨⟩ <;> rfl

/-! ### Total binary network word ports -/

/-- Binary wire encoding of `ACTNetQSum n`, using binary `encNat` for all handles and amounts and
reusing `encIssueReqWire n` and `(anonRoutedNetPort n).query`. -/
abbrev encACTNetQSum (n : ℕ) : ACTNetQSum n ↪ List Bool :=
  encSum (encSum encUnit encBits)
    (encSum
      (encSum encNat (encSum encNat (encSum (encIssueReqWire n) (encSum encNat (encSum encNat
        (encProd encNat (encProd encNat (encSilentOption encBits))))))))
      (encSum encNat (encSum (anonRoutedNetPort n).query
        (encSum encUnit (encSum encNat encNat)))))

/-- Binary wire encoding of `ACTNetRSum n`, reusing `encIssueReqWire n` and
`(anonRoutedNetPort n).reply`. -/
abbrev encACTNetRSum (n : ℕ) : ACTNetRSum n ↪ List Bool :=
  encSum (encProd encBits (encSilentOption encBits))
    (encSum (encSilentOption (encIssueReqWire n))
      (encSum (encSilentOption (encSilentOption encBits))
        (encSum (anonRoutedNetPort n).reply encUnit)))

/-- Total computable binary word port for `voleACTHybrid`'s outer network interface
`ACTNetQ n` / `ACTNetR n`. -/
@[expose] def actNetPort (n : ℕ) : WordPort (ACTNetQ n) (ACTNetR n) :=
  let decSetup : Decoder (encSum encUnit encBits) := Decoder.sum Decoder.unit Decoder.bits
  let decIssue :=
    Decoder.sum Decoder.nat (Decoder.sum Decoder.nat (Decoder.sum (issueReqWireDecoder n)
      (Decoder.sum Decoder.nat (Decoder.sum Decoder.nat
        (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat (Decoder.option Decoder.bits)))))))
  let decSpend :=
    Decoder.sum Decoder.nat (Decoder.sum (anonRoutedNetPort n).queryDecoder
      (Decoder.sum Decoder.unit (Decoder.sum Decoder.nat Decoder.nat)))
  let decQ : Decoder (encACTNetQSum n) := Decoder.sum decSetup (Decoder.sum decIssue decSpend)
  let decR : Decoder (encACTNetRSum n) :=
    Decoder.sum (Decoder.pair Decoder.bits (Decoder.option Decoder.bits))
      (Decoder.sum (Decoder.option (issueReqWireDecoder n))
        (Decoder.sum (Decoder.option (Decoder.option Decoder.bits))
          (Decoder.sum (anonRoutedNetPort n).replyDecoder Decoder.unit)))
  WordPort.ofEquiv (actNetQEquiv n) decQ (actNetREquiv n) decR

/-- Total computable binary word port for `voleACTProtocol`'s composed network interface
`ACTFullNetQ n` / `ACTFullNetR n`. -/
abbrev actFullNetPort (n : ℕ) : WordPort (ACTFullNetQ n) (ACTFullNetR n) :=
  WordPort.sum (actNetPort n) (nizkRoutedNetPort n)

/-- Total computable binary word port for the statically routed real network interface of
`voleACTProtocol cfg n`. -/
abbrev actRealNetPort (n : ℕ) :
    WordPort (RoutedNetQ (n + 1) ACTInput (ACTFullNetQ n))
      (RoutedNetR (ACTOutput n) (ACTFullNetR n)) :=
  WordPort.sum (actPartyPort n) (actFullNetPort n)

/-- Total computable binary word port for the statically routed ideal network interface of
`fact n maxCredit ctxBound`. -/
abbrev actIdealNetPort (n : ℕ) :
    WordPort (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n)) :=
  WordPort.sum (actPartyPort n) (actBackPort n)

end Cslib.Crypto.Protocols.UC.VOLEACT
