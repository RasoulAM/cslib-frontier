/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast
public import CslibFrontier.Crypto.Protocols.UC.PortCodec

/-!
# Certified Binary Word Ports for `n`-Party Broadcast

Total, polynomial-time-decodable `WordPort` presentations of the party and backdoor interfaces of
the ideal single-sender broadcast functionality `fbc n sender M`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/Broadcast.lean`), for every payload type `M`
with a total polynomial-time decoder `d : Decoder enc`. Arbitrary-length bit-string payloads are
the instance `d = Decoder.bits`.

Payloads are always encoded by `enc` itself. Party indices `i : Fin n` use the unary
`WordPort.finDecoder n`, and the set of served parties is a table of `n` framed membership bits
(`3 * n` bits), so no codec here ranks a finite type by an arbitrary enumeration.

## Model boundary

The ports live in this library's static-corruption, fixed-`n`, pull-based word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`). No equivalence with interactive Turing
machine UC [Canetti2020] is claimed. A total party decoder needs an inhabited index type, hence
`[NeZero n]`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.BroadcastInput.equivOption`,
  `Cslib.Crypto.Protocols.UC.BroadcastOutput.equivOption`,
  `Cslib.Crypto.Protocols.UC.BroadcastBackQ.equivSum`,
  `Cslib.Crypto.Protocols.UC.BroadcastBackR.equivOption`: payload equivalences of the four wire
  types.
* `Cslib.Crypto.Protocols.UC.broadcastPartySetEquiv`,
  `Cslib.Crypto.Protocols.UC.encBroadcastPartySet`,
  `Cslib.Crypto.Protocols.UC.broadcastPartySetDecoder`: membership table of a set of parties, its
  binary encoding, and its total decoder.
* `Cslib.Crypto.Protocols.UC.broadcastInputPort`, `Cslib.Crypto.Protocols.UC.broadcastPartyPort`,
  `Cslib.Crypto.Protocols.UC.broadcastBackPort`: per-party, `n`-party and backdoor word ports.

## Main results

* `Cslib.Crypto.Protocols.UC.length_broadcastPartySetDecoder`: a party set encodes in exactly
  `3 * n` bits.
* `Cslib.Crypto.Protocols.UC.length_broadcastBackPort_decode_status_le`: a bit-string
  `BroadcastBackR.status (some m)` reply decoded from `u` satisfies `m.length ≤ u.length`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Payload equivalences -/

/-- Equivalence between `BroadcastInput M` and `Option M` (`poll ↦ none`,
`broadcast m ↦ some m`). -/
def BroadcastInput.equivOption (M : Type) : BroadcastInput M ≃ Option M :=
  port_equiv% (BroadcastInput M ≃ Option M)
    | .poll <=> none
    | .broadcast m <=> some m

/-- Equivalence between `BroadcastOutput M` and `Option M` (`delivered m ↦ m`). -/
def BroadcastOutput.equivOption (M : Type) : BroadcastOutput M ≃ Option M :=
  port_equiv% (BroadcastOutput M ≃ Option M)
    | .delivered m <=> m

/-- Equivalence between `BroadcastBackQ n M` and a sum of latching queries (`finalize ↦ .inl none`,
`corruptBroadcast m ↦ .inl (some m)`) and delivery queries (`poll ↦ .inr none`,
`deliver i ↦ .inr (some i)`). -/
def BroadcastBackQ.equivSum (n : ℕ) (M : Type) :
    BroadcastBackQ n M ≃ Option (Option M) ⊕ Option (Fin n) :=
  port_equiv% (BroadcastBackQ n M ≃ Option (Option M) ⊕ Option (Fin n))
    | .finalize <=> .inl none
    | .corruptBroadcast m <=> .inl (some m)
    | .poll <=> .inr none
    | .deliver i <=> .inr (some i)

/-- Equivalence between `BroadcastBackR n M` and an optional status triple (`ack ↦ none`,
`status a b c ↦ some (a, b, c)`). -/
def BroadcastBackR.equivOption (n : ℕ) (M : Type) :
    BroadcastBackR n M ≃ Option (Option M × Option (Option M) × Finset (Fin n)) :=
  port_equiv% (BroadcastBackR n M ≃ Option (Option M × Option (Option M) × Finset (Fin n)))
    | .ack <=> none
    | .status a b c <=> some (a, b, c)

/-- Equivalence between a set of parties and its membership table. -/
def broadcastPartySetEquiv (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun C i := decide (i ∈ C)
  invFun f := {i | f i}
  left_inv C := by simp
  right_inv f := by simp

/-! ### Decoders and word ports -/

/-- Encoding of `Finset (Fin n)` as a table of `n` framed membership bits (`3 * n` bits). -/
abbrev encBroadcastPartySet (n : ℕ) : Finset (Fin n) ↪ List Bool :=
  (broadcastPartySetEquiv n).toEmbedding.trans (encFinFn n encBool)

/-- Total polynomial-time decoder for `Finset (Fin n)` as a table of `n` framed membership bits. -/
def broadcastPartySetDecoder (n : ℕ) : Decoder (encBroadcastPartySet n) :=
  (Decoder.finFn n .bool).mapEquiv (broadcastPartySetEquiv n)

variable {M : Type} {enc : M ↪ List Bool}

/-- Per-party word port of `fbc n sender M` over a payload decoder `d`. -/
def broadcastInputPort (d : Decoder enc) : WordPort (BroadcastInput M) (BroadcastOutput M) :=
  .ofDecoder ((Decoder.option d).mapEquiv (BroadcastInput.equivOption M))
    ((Decoder.option d).mapEquiv (BroadcastOutput.equivOption M))

/-- `n`-party word port of `fbc n sender M` over a payload decoder `d`. -/
def broadcastPartyPort (n : ℕ) [NeZero n] (d : Decoder enc) :
    WordPort (Fin n × BroadcastInput M) (Option (BroadcastOutput M)) :=
  WordPort.party (broadcastInputPort d)

/-- Backdoor word port of `fbc n sender M` over a payload decoder `d`. -/
def broadcastBackPort (n : ℕ) [NeZero n] (d : Decoder enc) :
    WordPort (BroadcastBackQ n M) (BroadcastBackR n M) :=
  .ofDecoder
    (((Decoder.option (Decoder.option d)).sum (Decoder.option (WordPort.finDecoder n))).mapEquiv
      (BroadcastBackQ.equivSum n M))
    ((Decoder.option ((Decoder.option d).pair
      ((Decoder.option (Decoder.option d)).pair (broadcastPartySetDecoder n)))).mapEquiv
        (BroadcastBackR.equivOption n M))

/-- The membership table of a party set has exactly `3 * n` bits. -/
theorem length_broadcastPartySetDecoder {n : ℕ} (C : Finset (Fin n)) :
    (encBroadcastPartySet n C).length = 3 * n := by
  change (encFinFn n encBool _).length = 3 * n
  rw [length_encFinFn]
  simp [encBool_apply, Nat.mul_comm]

/-- Decoding a bit-string `BroadcastBackR.status (some m) out del` reply from `u` bounds
`m.length ≤ u.length`. -/
theorem length_broadcastBackPort_decode_status_le {n : ℕ} [NeZero n] {u : List Bool}
    {m : List Bool} {out : Option (Option (List Bool))} {del : Finset (Fin n)}
    (h : (broadcastBackPort n .bits).replyDecoder.decode u = .status (some m) out del) :
    m.length ≤ u.length := by
  have heq := congrArg (BroadcastBackR.equivOption n (List Bool)) h
  dsimp only [broadcastBackPort, WordPort.ofDecoder, Decoder.mapEquiv, Decoder.map] at heq
  rw [Equiv.apply_symm_apply] at heq
  change (if u.isEmpty then none else some _) = some (some m, out, del) at heq
  split_ifs at heq with he
  have hfst := congrArg Prod.fst (Option.some.inj heq)
  change (if (undelimit u.tail).isEmpty then none else some (undelimit u.tail).tail) =
    some m at hfst
  split_ifs at hfst
  have hm : (undelimit u.tail).tail = m := Option.some.inj hfst
  have hlen := Cslib.Encoding.length_undelimit_le u.tail
  rw [← hm, List.length_tail]
  rw [List.length_tail] at hlen
  omega

end Cslib.Crypto.Protocols.UC

end
