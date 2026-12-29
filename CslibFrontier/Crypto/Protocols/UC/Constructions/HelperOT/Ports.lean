/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.HelperOT
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer.Ports
import CslibFrontier.Tactic.EncLen

/-!
# Certified Binary Word Ports for Three-Party Helper-Assisted OT

Defines total, polynomial-time-decodable binary `WordPort` presentations, explicit linear encoded
reply-length bounds, and finiteness witnesses for the three-party helper-assisted 1-out-of-2
oblivious transfer protocol `helperOTProtocol M` and its three-party ideal functionality
`HelperOT.fot M`, parameterized by an arbitrary message type `M` and total binary decoder
`decM : Decoder encM` (part of `#1212` and `#10521`; both issues remain open). All declarations are
original library constructions.

Existing ideal-OT port infrastructure from
`CslibFrontier/Crypto/Protocols/UC/ObliviousTransfer/Ports.lean` is reused directly without
duplication: `otInputEquiv`, `otOutputEquiv`, and the message-independent backdoor port
`fotBoolBackPort` (so no separate `HelperOT` backdoor port is introduced). Because
`helperOTPartyPort` is built with `WordPort.party`, it exposes the decoded `Fin 3` party index in
polynomial time via `WordPort.computable_partyIndex`.

## Model boundary

These ports belong to this library's fixed-three-party (`Fin 3`), single-session, static-corruption,
pull-based word-port UC model. Port definitions and explicit reply-length bounds require neither
`[AddCommGroup M]` nor `[Finite M]`; the finiteness witnesses require only `[Finite M]`. Whenever
the message decoder is computable, every port below is computable. No equivalence with interactive
Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HelperOT.HelperOTNetQ.equivSum`,
  `Cslib.Crypto.Protocols.UC.HelperOT.HelperOTNetR.equivOption`: bijective payload representations
  of `HelperOTNetQ M` and `HelperOTNetR M` over `Bool`, `Option`, `Sum`, `Prod`, and `M`.
* `Cslib.Crypto.Protocols.UC.HelperOT.helperOTInputPort`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOTPartyPort`: inner `OTInput M` / `OTOutput M` port and
  three-party `WordPort.party` presentation.
* `Cslib.Crypto.Protocols.UC.HelperOT.helperOTNetPort`: unrouted network `WordPort` for
  `(HelperOTNetQ M, HelperOTNetR M)`.
* `Cslib.Crypto.Protocols.UC.HelperOT.helperOTRealNetPort`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOTIdealNetPort`: statically routed real and ideal
  network `WordPort` abbreviations combining `helperOTPartyPort` with `helperOTNetPort` and
  `fotBoolBackPort`, respectively.

## Main results

* `Cslib.Crypto.Protocols.UC.HelperOT.length_helperOTPartyPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.HelperOT.length_helperOTNetPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.HelperOT.length_helperOTRealNetPort_reply_le`: explicit linear encoded
  reply-length bounds (`B + 2`, `max (3 * B + 5) (B + 7)`, and `max (3 * B + 5) (B + 7) + 1`)
  whenever every message word `encM m` has length at most `B`.
* `Cslib.Crypto.Protocols.UC.HelperOT.finite_helperOTNetQ`,
  `Cslib.Crypto.Protocols.UC.HelperOT.finite_helperOTNetR`,
  `Cslib.Crypto.Protocols.UC.HelperOT.finite_helperOTState`,
  `Cslib.Crypto.Protocols.UC.HelperOT.finite_helperOTRealNetR`: finiteness witnesses for finite `M`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HelperOT

open Turing.MultiTapeTM

/-! ### Payload equivalences -/

/-- Bijective payload representation of the nine `HelperOTNetQ M` constructors: the five
payload-free scheduling/abort commands live on the left (`Option (Bool × Bool)`), and the four
corrupt-party injections live on the right over `M × M`, `Bool × M`, and `Bool`. -/
@[expose] def HelperOTNetQ.equivSum (M : Type) :
    HelperOTNetQ M ≃ Option (Bool × Bool) ⊕ (((M × M) ⊕ (Bool × M)) ⊕ (Bool ⊕ (M × M))) :=
  port_equiv% (HelperOTNetQ M ≃
      Option (Bool × Bool) ⊕ (((M × M) ⊕ (Bool × M)) ⊕ (Bool ⊕ (M × M))))
    | .abort <=> .inl none
    | .deliverH2S <=> .inl (some (false, false))
    | .deliverH2R <=> .inl (some (false, true))
    | .deliverR2S <=> .inl (some (true, false))
    | .deliverS2R <=> .inl (some (true, true))
    | .corruptH2S ⟨m₀, m₁⟩ <=> .inr (.inl (.inl (m₀, m₁)))
    | .corruptH2R ⟨tau, mask⟩ <=> .inr (.inl (.inr (tau, mask)))
    | .corruptR2S d <=> .inr (.inr (.inl d))
    | .corruptS2R ⟨m₀, m₁⟩ <=> .inr (.inr (.inr (m₀, m₁)))

/-- Bijective payload representation of the five `HelperOTNetR M` constructors: `.ack` maps to
`none`, and the four optional-payload replies fill a balanced four-way sum over `Option (M × M)`,
`Option (Bool × M)`, and `Option Bool`. -/
@[expose] def HelperOTNetR.equivOption (M : Type) :
    HelperOTNetR M ≃
      Option ((Option (M × M) ⊕ Option (Bool × M)) ⊕ (Option Bool ⊕ Option (M × M))) :=
  port_equiv% (HelperOTNetR M ≃
      Option ((Option (M × M) ⊕ Option (Bool × M)) ⊕ (Option Bool ⊕ Option (M × M))))
    | .ack <=> none
    | .helperPair none <=> some (.inl (.inl none))
    | .helperPair (some ⟨m₀, m₁⟩) <=> some (.inl (.inl (some (m₀, m₁))))
    | .helperToken none <=> some (.inl (.inr none))
    | .helperToken (some ⟨tau, mask⟩) <=> some (.inl (.inr (some (tau, mask))))
    | .bitMsg d <=> some (.inr (.inl d))
    | .pairMsg none <=> some (.inr (.inr none))
    | .pairMsg (some ⟨m₀, m₁⟩) <=> some (.inr (.inr (some (m₀, m₁))))

/-! ### Total binary word ports -/

/-- Total binary `WordPort` for a single party's `(OTInput M, OTOutput M)` payloads induced by a
message decoder `decM`, reusing `otInputEquiv M` and `otOutputEquiv M` from
`ObliviousTransfer.Ports`. -/
@[expose] def helperOTInputPort {M : Type} {encM : M ↪ List Bool} (decM : Decoder encM) :
    WordPort (OTInput M) (OTOutput M) :=
  let decMsgs := (decM.pair decM).mapEquiv
    ⟨fun m : OTMessages M => (m.m₀, m.m₁), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  WordPort.ofEquiv (otInputEquiv M) (Decoder.sum decMsgs (Decoder.option Decoder.bool))
    (otOutputEquiv M) (Decoder.option decM)

/-- Total binary `WordPort` for the three-party interface `Fin 3 × OTInput M → Option (OTOutput M)`
shared by `helperOTProtocol M` and `HelperOT.fot M`, built via `WordPort.party` over
`helperOTInputPort decM`. -/
@[expose] def helperOTPartyPort {M : Type} {encM : M ↪ List Bool} (decM : Decoder encM) :
    WordPort (Fin 3 × OTInput M) (Option (OTOutput M)) :=
  WordPort.party (helperOTInputPort decM)

/-- Total binary `WordPort` for the unrouted network interface `(HelperOTNetQ M, HelperOTNetR M)`
of `helperOTProtocol M`, induced by `decM` through `HelperOTNetQ.equivSum` and
`HelperOTNetR.equivOption`. -/
@[expose] def helperOTNetPort {M : Type} {encM : M ↪ List Bool} (decM : Decoder encM) :
    WordPort (HelperOTNetQ M) (HelperOTNetR M) :=
  let decPair := decM.pair decM
  let decTok := Decoder.bool.pair decM
  WordPort.ofEquiv (HelperOTNetQ.equivSum M)
    (Decoder.sum (Decoder.option (Decoder.bool.pair Decoder.bool))
      (Decoder.sum (Decoder.sum decPair decTok) (Decoder.sum Decoder.bool decPair)))
    (HelperOTNetR.equivOption M)
    (Decoder.option (Decoder.sum (Decoder.sum (Decoder.option decPair) (Decoder.option decTok))
      (Decoder.sum (Decoder.option Decoder.bool) (Decoder.option decPair))))

/-- Statically routed real network `WordPort` for `helperOTProtocol M`, combining
`helperOTPartyPort decM` with `helperOTNetPort decM` via `WordPort.sum`. -/
abbrev helperOTRealNetPort {M : Type} {encM : M ↪ List Bool} (decM : Decoder encM) :
    WordPort (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)) :=
  WordPort.sum (helperOTPartyPort decM) (helperOTNetPort decM)

/-- Statically routed ideal network `WordPort` for `HelperOT.fot M`, combining
`helperOTPartyPort decM` with the shared `fotBoolBackPort` via `WordPort.sum`. -/
abbrev helperOTIdealNetPort {M : Type} {encM : M ↪ List Bool} (decM : Decoder encM) :
    WordPort (RoutedNetQ 3 (OTInput M) OTBackdoor)
      (RoutedNetR (OTOutput M) OTBackdoorReply) :=
  WordPort.sum (helperOTPartyPort decM) fotBoolBackPort

/-! ### Explicit linear encoded reply-length bounds -/

/-- When every message word `encM m` has length at most `B`, every encoded reply of
`helperOTPartyPort decM` has length at most `B + 2` bits. -/
theorem length_helperOTPartyPort_reply_le {M : Type} {encM : M ↪ List Bool}
    (decM : Decoder encM) {B : ℕ} (hB : ∀ m : M, (encM m).length ≤ B)
    (r : Option (OTOutput M)) :
    ((helperOTPartyPort decM).reply r).length ≤ B + 2 := by
  rcases r with _ | (m | _) <;>
    simp only [helperOTPartyPort, helperOTInputPort, WordPort.party, WordPort.ofEquiv,
      WordPort.ofDecoder, otOutputEquiv]
  · simp
  · have hm := hB m
    enc_len [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  · simp

/-- When every message word `encM m` has length at most `B`, every encoded reply of
`helperOTNetPort decM` has length at most `max (3 * B + 5) (B + 7)` bits (attained by
`helperToken (some _)` at `B ≤ 1` and by `helperPair (some _)` / `pairMsg (some _)` at `B ≥ 1`). -/
theorem length_helperOTNetPort_reply_le {M : Type} {encM : M ↪ List Bool}
    (decM : Decoder encM) {B : ℕ} (hB : ∀ m : M, (encM m).length ≤ B)
    (r : HelperOTNetR M) :
    ((helperOTNetPort decM).reply r).length ≤ max (3 * B + 5) (B + 7) := by
  rcases r with _ | (_ | ⟨m₀, m₁⟩) | (_ | ⟨tau, mask⟩) | (_ | d) | (_ | ⟨m₀, m₁⟩) <;>
    simp only [helperOTNetPort, WordPort.ofEquiv, WordPort.ofDecoder, HelperOTNetR.equivOption,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  · simp
  · simp
  · have h0 := hB m₀
    have h1 := hB m₁
    enc_len
  · simp
  · have hm := hB mask
    enc_len
  · simp
  · enc_len
  · simp
  · have h0 := hB m₀
    have h1 := hB m₁
    enc_len

/-- When every message word `encM m` has length at most `B`, every encoded reply of
`helperOTRealNetPort decM` has length at most `max (3 * B + 5) (B + 7) + 1` bits. -/
theorem length_helperOTRealNetPort_reply_le {M : Type} {encM : M ↪ List Bool}
    (decM : Decoder encM) {B : ℕ} (hB : ∀ m : M, (encM m).length ≤ B)
    (r : RoutedNetR (OTOutput M) (HelperOTNetR M)) :
    ((helperOTRealNetPort decM).reply r).length ≤ max (3 * B + 5) (B + 7) + 1 := by
  rcases r with rP | rN
  · have h := length_helperOTPartyPort_reply_le decM hB rP
    change ((helperOTPartyPort decM).reply rP).length + 1 ≤ _
    omega
  · have h := length_helperOTNetPort_reply_le decM hB rN
    change ((helperOTNetPort decM).reply rN).length + 1 ≤ _
    omega

/-! ### Finiteness witnesses for finite `M` -/

/-- `HelperOTNetQ M` is finite whenever `M` is finite. -/
theorem finite_helperOTNetQ (M : Type) [Finite M] : Finite (HelperOTNetQ M) :=
  Finite.of_equiv _ (HelperOTNetQ.equivSum M).symm

/-- `HelperOTNetR M` is finite whenever `M` is finite. -/
theorem finite_helperOTNetR (M : Type) [Finite M] : Finite (HelperOTNetR M) :=
  Finite.of_equiv _ (HelperOTNetR.equivOption M).symm

/-- `HelperOTState M` is finite whenever `M` is finite. -/
theorem finite_helperOTState (M : Type) [Finite M] : Finite (HelperOTState M) := by
  let _ : Finite (OTMessages M) :=
    Finite.of_injective (fun p : OTMessages M => (p.m₀, p.m₁)) fun ⟨_, _⟩ ⟨_, _⟩ h => by
      cases h
      rfl
  let _ : Finite (HelperToken M) :=
    Finite.of_injective (fun t : HelperToken M => (t.tau, t.mask)) fun ⟨_, _⟩ ⟨_, _⟩ h => by
      cases h
      rfl
  exact Finite.of_injective
    (fun s : HelperOTState M =>
      ((s.helperPair, s.helperTau, s.senderMsgs, s.receiverChoice),
        (s.h2sDelivered, s.h2rDelivered, s.r2sDelivered, s.s2rDelivered, s.aborted),
        (s.corruptPairH2S, s.corruptTokH2R, s.sentD, s.sentCipher)))
    fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ h => by
      cases h
      rfl

/-- The statically routed real network reply type of `helperOTProtocol M` is finite whenever `M` is
finite. -/
theorem finite_helperOTRealNetR (M : Type) [Finite M] :
    Finite (RoutedNetR (OTOutput M) (HelperOTNetR M)) := by
  let _ : Finite (OTOutput M) := Finite.of_equiv _ (otOutputEquiv M).symm
  let _ : Finite (HelperOTNetR M) := finite_helperOTNetR M
  infer_instance

end Cslib.Crypto.Protocols.UC.HelperOT

end
