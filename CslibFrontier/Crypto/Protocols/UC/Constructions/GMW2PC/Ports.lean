/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.PassiveDefs
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Ports
public import CslibFrontier.Crypto.Protocols.UC.MultiSessionPorts
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.BitString
import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT.WordState
import CslibFrontier.Tactic.EncLen

/-!
# Certified Binary Word Ports for Two-Party GMW

Defines total computable binary `WordPort` presentations, explicit linear `O(n + k + gCount)`
encoded reply-length bounds, and fixed-parameter finiteness witnesses for the network ports of
`gmwHybrid`, `gmwPassiveProtocol`, and `gmwFotProtocol` (part of `#1212` and `#10521`; both issues
remain open). All declarations are original library constructions.

Existing SFE and bit-OT ports are reused directly without duplication: `sfePartyPort 2 n k` (and
`sfeBackPort 2` for the ideal side) from `MaliciousGMW.Ports`, `otBoolMsgsDecoder` and
`fotBoolIdealNetPort` from `ObliviousTransfer.Ports`, and `WordPort.multiNet` from
`MultiSessionPorts` (valid for every `gCount : ℕ`, including `gCount = 0`).

## Model boundary

These ports belong to this library's fixed-two-party (`Fin 2`), static-corruption, pull-based
word-port UC model for fixed `(n, k, gCount)`. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMW2PC.GMWPassiveCompNetQ`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.GMWPassiveCompNetR`: unrouted composed network query and reply
  types of `gmwPassiveProtocol` (and `gmwFotProtocol`).
* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwOuterNetPort`: total computable binary `WordPort` for
  `(GMWNetQ, GMWNetR n k gCount)`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveCompNetPort`: total computable binary `WordPort` for
  the unrouted composed network via `WordPort.multiNet` (including `gCount = 0`).
* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveRealNetPort`: total computable binary `WordPort` for
  the statically routed real network combining `sfePartyPort 2 n k` and `gmwPassiveCompNetPort`.

## Main results

* `Cslib.Crypto.Protocols.UC.GMW2PC.length_gmwOuterNetPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.length_gmwPassiveCompNetPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.length_gmwPassiveRealNetPort_reply_le`: explicit linear
  `O(n + k + gCount)` encoded reply-length bounds.
* `Cslib.Crypto.Protocols.UC.GMW2PC.finite_bitPair`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.finite_otPair`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.finite_gmwNetQ`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.finite_gmwPassiveCompNetQ`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.finite_gmwPassiveNetR`: finiteness witnesses for fixed
  `(n, k, gCount)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.GMW2PC

open Cslib Turing.MultiTapeTM

/-! ### Total computable binary word ports -/

/-- Unrouted composed network query type of `gmwPassiveProtocol` (and `gmwFotProtocol`) for a
circuit with `gCount` gates. -/
abbrev GMWPassiveCompNetQ (gCount : ℕ) : Type :=
  MultiNetQ (2 * gCount) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)

/-- Unrouted composed network reply type of `gmwPassiveProtocol` (and `gmwFotProtocol`) for
`n`-bit inputs, `k`-bit outputs, and `gCount` gates. -/
abbrev GMWPassiveCompNetR (n k gCount : ℕ) : Type :=
  GMWNetR n k gCount ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply

private dec_structure encBitPair bitPairDecoder : BitPair where
  fstBit : Decoder.bool, sndBit : Decoder.bool

private dec_structure encOTPair otPairDecoder : OTPair where
  first : otBoolMsgsDecoder, second : otBoolMsgsDecoder

private dec_structure encParty0View party0ViewDecoder (n : ℕ) (k : ℕ) (gCount : ℕ) :
    Party0View n k gCount where
  input : (Decoder.option (Decoder.bitString n)),
  ownMask : (Decoder.option (Decoder.bitString n)),
  peerInShare : (Decoder.option (Decoder.bitString n)),
  gateMasks : (Decoder.finFn gCount (Decoder.option bitPairDecoder)),
  wireShares : (Decoder.finFn gCount (Decoder.option Decoder.bool)),
  otSent : (Decoder.finFn gCount (Decoder.option otPairDecoder)),
  peerOutShare : (Decoder.option (Decoder.bitString k))

private dec_structure encParty1View party1ViewDecoder (n : ℕ) (k : ℕ) (gCount : ℕ) :
    Party1View n k gCount where
  input : (Decoder.option (Decoder.bitString n)),
  ownMask : (Decoder.option (Decoder.bitString n)),
  peerInShare : (Decoder.option (Decoder.bitString n)),
  wireShares : (Decoder.finFn gCount (Decoder.option Decoder.bool)),
  otChoices : (Decoder.finFn gCount (Decoder.option bitPairDecoder)),
  otReceived : (Decoder.finFn gCount (Decoder.option bitPairDecoder)),
  peerOutShare : (Decoder.option (Decoder.bitString k))

private def gmwPartyViewEquiv (n k gCount : ℕ) :
    GMWPartyView n k gCount ≃ Party0View n k gCount ⊕ Party1View n k gCount :=
  port_equiv% (GMWPartyView n k gCount ≃ Party0View n k gCount ⊕ Party1View n k gCount)
    | .party0 v <=> .inl v
    | .party1 v <=> .inr v

private def gmwNetQEquiv : GMWNetQ ≃ (Option Bool × Fin 2) ⊕ (Bool × Bool) :=
  port_equiv% (GMWNetQ ≃ (Option Bool × Fin 2) ⊕ (Bool × Bool))
    | .shareInput i <=> .inl (none, i)
    | .deliverOutput i <=> .inl (some false, i)
    | .readView i <=> .inl (some true, i)
    | .evalLocalGate <=> .inr (false, false)
    | .prepMulGate <=> .inr (false, true)
    | .finishMulGate <=> .inr (true, false)
    | .abort <=> .inr (true, true)

private def gmwNetREquiv (n k gCount : ℕ) :
    GMWNetR n k gCount ≃ Option (Option (GMWPartyView n k gCount)) :=
  port_equiv% (GMWNetR n k gCount ≃ Option (Option (GMWPartyView n k gCount)))
    | .ack <=> none
    | .view v <=> some v

/-- Total computable binary `WordPort` for the outer network `(GMWNetQ, GMWNetR n k gCount)` of
`gmwHybrid`. Queries encode as `(Option Bool × Fin 2) ⊕ (Bool × Bool)` (party-indexed commands
`shareInput`, `deliverOutput`, `readView` on the left with unary `WordPort.finDecoder 2`;
`evalLocalGate`, `prepMulGate`, `finishMulGate`, `abort` on the right). Replies encode `.ack` as
`none` and `.view v` as `some v` over right-nested framed fields of `Party0View` / `Party1View`
using `Decoder.bitString`, `Decoder.finFn`, and `otBoolMsgsDecoder`, with total length at most
`6 * n + k + 90 * gCount + 16` bits (`length_gmwOuterNetPort_reply_le`). -/
def gmwOuterNetPort (n k gCount : ℕ) : WordPort GMWNetQ (GMWNetR n k gCount) :=
  WordPort.ofEquiv gmwNetQEquiv
    (Decoder.sum ((Decoder.option Decoder.bool).pair (WordPort.finDecoder 2))
      (Decoder.bool.pair Decoder.bool))
    (gmwNetREquiv n k gCount)
    (Decoder.option (Decoder.option
      ((Decoder.sum (party0ViewDecoder n k gCount) (party1ViewDecoder n k gCount)).mapEquiv
        (gmwPartyViewEquiv n k gCount))))

/-- Total computable binary `WordPort` for the unrouted composed network of `gmwPassiveProtocol`
(and `gmwFotProtocol`), built via `WordPort.multiNet` over `gmwOuterNetPort` and
`fotBoolIdealNetPort`. Valid for every `gCount : ℕ`, including `gCount = 0` (where `.sub` is
empty and every word's tail decodes as `.outer`). -/
abbrev gmwPassiveCompNetPort (n k gCount : ℕ) :
    WordPort (GMWPassiveCompNetQ gCount) (GMWPassiveCompNetR n k gCount) :=
  WordPort.multiNet (2 * gCount) (gmwOuterNetPort n k gCount) fotBoolIdealNetPort

/-- Total computable binary `WordPort` for the statically routed real network of
`gmwPassiveProtocol` (and `gmwFotProtocol`), combining `sfePartyPort 2 n k` with
`gmwPassiveCompNetPort n k gCount` via `WordPort.sum`. -/
abbrev gmwPassiveRealNetPort (n k gCount : ℕ) :
    WordPort (GMWPassiveNetQ n gCount) (GMWPassiveNetR n k gCount) :=
  WordPort.sum (sfePartyPort 2 n k) (gmwPassiveCompNetPort n k gCount)

/-! ### Explicit linear reply-length bounds -/

private theorem length_encOptBitString_le (m : ℕ) (o : Option (BitString m)) :
    (encSilentOption (encBitString m) o).length ≤ m + 1 := by
  cases o <;> simp [encBitString_apply]

private theorem length_encFinFn_opt_le {α : Type} (g : ℕ) (enc : α ↪ List Bool) (B : ℕ)
    (hB : ∀ x, (enc x).length ≤ B) (f : Fin g → Option α) :
    (encFinFn g (encSilentOption enc) f).length ≤ g * (2 * (B + 1) + 1) :=
  length_encFinFn_le g _ f fun i => by
    cases f i with
    | none => simp
    | some x =>
      have := hB x
      simp only [encSilentOption_some, List.length_cons]
      omega

private theorem length_encBitPair_le (p : BitPair) : (encBitPair p).length ≤ 4 := by
  enc_len [encBitPair_apply, encBitPairFields]

private theorem length_encOTPair_le (p : OTPair) : (encOTPair p).length ≤ 13 := by
  enc_len [encOTPair_apply, encOTPairFields, encOTBoolMsgs_apply, encOTBoolMsgsFields]

/-- Every encoded reply of `gmwOuterNetPort n k gCount` has length at most
`6 * n + k + 90 * gCount + 16` bits. -/
theorem length_gmwOuterNetPort_reply_le (n k gCount : ℕ) (r : GMWNetR n k gCount) :
    ((gmwOuterNetPort n k gCount).reply r).length ≤ 6 * n + k + 90 * gCount + 16 := by
  rcases r with _ | (_ | (v | v))
  · dsimp only [gmwOuterNetPort, WordPort.ofEquiv, WordPort.ofDecoder, gmwNetREquiv]
    simp
  · dsimp only [gmwOuterNetPort, WordPort.ofEquiv, WordPort.ofDecoder, gmwNetREquiv]
    simp
  · have h1 := length_encOptBitString_le n v.input
    have h2 := length_encOptBitString_le n v.ownMask
    have h3 := length_encOptBitString_le n v.peerInShare
    have h4 := length_encFinFn_opt_le gCount encBitPair 4 length_encBitPair_le v.gateMasks
    have h5 := length_encFinFn_opt_le gCount encBool 1 (fun _ => by simp) v.wireShares
    have h6 := length_encFinFn_opt_le gCount encOTPair 13 length_encOTPair_le v.otSent
    have h7 := length_encOptBitString_le k v.peerOutShare
    change (encParty0View n k gCount v).length + 1 + 1 + 1 ≤ _
    enc_len [encParty0View_apply, encParty0ViewFields]
  · have h1 := length_encOptBitString_le n v.input
    have h2 := length_encOptBitString_le n v.ownMask
    have h3 := length_encOptBitString_le n v.peerInShare
    have h4 := length_encFinFn_opt_le gCount encBool 1 (fun _ => by simp) v.wireShares
    have h5 := length_encFinFn_opt_le gCount encBitPair 4 length_encBitPair_le v.otChoices
    have h6 := length_encFinFn_opt_le gCount encBitPair 4 length_encBitPair_le v.otReceived
    have h7 := length_encOptBitString_le k v.peerOutShare
    change (encParty1View n k gCount v).length + 1 + 1 + 1 ≤ _
    enc_len [encParty1View_apply, encParty1ViewFields]

/-- Every encoded reply of `gmwPassiveCompNetPort n k gCount` has length at most
`6 * n + k + 90 * gCount + 17` bits. -/
theorem length_gmwPassiveCompNetPort_reply_le (n k gCount : ℕ)
    (r : GMWPassiveCompNetR n k gCount) :
    ((gmwPassiveCompNetPort n k gCount).reply r).length ≤ 6 * n + k + 90 * gCount + 17 := by
  rcases r with rO | (rP | rB)
  · have h := length_gmwOuterNetPort_reply_le n k gCount rO
    change ((gmwOuterNetPort n k gCount).reply rO).length + 1 ≤ _
    omega
  · have h := length_fotBoolPartyPort_reply_le rP
    change (fotBoolPartyPort.reply rP).length + 1 + 1 ≤ _
    omega
  · have h := length_fotBoolBackPort_reply_le rB
    change (fotBoolBackPort.reply rB).length + 1 + 1 ≤ _
    omega

/-- Every encoded reply of `gmwPassiveRealNetPort n k gCount` has length at most
`6 * n + k + 90 * gCount + 18` bits. -/
theorem length_gmwPassiveRealNetPort_reply_le (n k gCount : ℕ)
    (r : GMWPassiveNetR n k gCount) :
    ((gmwPassiveRealNetPort n k gCount).reply r).length ≤ 6 * n + k + 90 * gCount + 18 := by
  rcases r with rP | rC
  · have h := length_sfePartyPort_reply_le 2 n k rP
    change ((sfePartyPort 2 n k).reply rP).length + 1 ≤ _
    omega
  · have h := length_gmwPassiveCompNetPort_reply_le n k gCount rC
    change ((gmwPassiveCompNetPort n k gCount).reply rC).length + 1 ≤ _
    omega

-- Executable layout and `gCount = 0` decoding sanity check for `gmwOuterNetPort`.
private example :
    (gmwOuterNetPort 1 1 0).query (.shareInput 0) = [false, false] ∧
      (gmwOuterNetPort 1 1 0).query .abort = [true, true, true, false, true] ∧
      (gmwOuterNetPort 1 1 0).reply .ack = [] ∧
      (gmwOuterNetPort 1 1 0).reply (.view none) = [true] ∧
      (gmwPassiveCompNetPort 1 1 0).queryDecoder.decode [true, true, true, true, false, true] =
        .outer .abort := by
  have habort : (gmwOuterNetPort 1 1 0).query .abort = [true, true, true, false, true] := by decide
  refine ⟨by decide, habort, by decide, by decide, ?_⟩
  rw [WordPort.multiNet_decode]
  simp only [List.headD_cons, ↓reduceIte, Nat.mul_zero, Nat.lt_irrefl, ↓reduceDIte, List.tail_cons,
    ← habort, (gmwOuterNetPort 1 1 0).queryDecoder.decode_enc]

/-! ### Finiteness witnesses for fixed `(n, k, gCount)` -/

/-- Finiteness witness for `BitPair`. -/
theorem finite_bitPair : Finite BitPair :=
  Finite.of_injective (fun p : BitPair => (p.fstBit, p.sndBit)) fun ⟨_, _⟩ ⟨_, _⟩ h => by
    cases h
    rfl

/-- Finiteness witness for `OTPair`. -/
theorem finite_otPair : Finite OTPair :=
  Finite.of_injective (fun p : OTPair => (p.first.m₀, p.first.m₁, p.second.m₀, p.second.m₁))
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h => by
      cases h
      rfl

/-- Finiteness witness for `GMWNetQ`. -/
theorem finite_gmwNetQ : Finite GMWNetQ :=
  Finite.of_equiv _ gmwNetQEquiv.symm

/-- `GMWPassiveCompNetQ gCount` is finite for every fixed `gCount`. -/
theorem finite_gmwPassiveCompNetQ (gCount : ℕ) : Finite (GMWPassiveCompNetQ gCount) := by
  let _ := finite_gmwNetQ
  let _ := finite_otInputBool
  let _ := finite_otBackdoor
  exact Finite.of_equiv _ (multiNetQEquiv (2 * gCount) GMWNetQ _).symm

/-- `GMWPassiveNetR n k gCount` is finite for every fixed `(n, k, gCount)`. -/
theorem finite_gmwPassiveNetR (n k gCount : ℕ) : Finite (GMWPassiveNetR n k gCount) := by
  let _ := finite_bitPair
  let _ := finite_otPair
  let _ : Finite (Party0View n k gCount) := Finite.of_injective
    (fun v : Party0View n k gCount =>
      (v.input, v.ownMask, v.peerInShare, v.gateMasks, v.wireShares, v.otSent, v.peerOutShare))
    fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h => by
      cases h
      rfl
  let _ : Finite (Party1View n k gCount) := Finite.of_injective
    (fun v : Party1View n k gCount =>
      (v.input, v.ownMask, v.peerInShare, v.wireShares, v.otChoices, v.otReceived, v.peerOutShare))
    fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h => by
      cases h
      rfl
  let _ : Finite (GMWPartyView n k gCount) := Finite.of_equiv _ (gmwPartyViewEquiv n k gCount).symm
  let _ : Finite (GMWNetR n k gCount) := Finite.of_equiv _ (gmwNetREquiv n k gCount).symm
  let _ := finite_sfeOutput k
  let _ := finite_otOutputBool
  let _ := finite_otBackdoorReply
  infer_instance

end Cslib.Crypto.Protocols.UC.GMW2PC

end
