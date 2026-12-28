/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
public import CslibFrontier.Foundations.Data.BitString.List

/-!
# Ideal UC Fixed-Length String 1-out-of-2 Oblivious Transfer (`fotFixedLen`)

This module defines the two-party ideal fixed-length string 1-out-of-2 oblivious transfer
functionality `fotFixedLen len` for any length schedule `len : ℕ → ℕ`, matching the `κ`-independent
`List Bool` carrier convention of `faeFixedLen`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AuthenticatedEncryption.lean`) and
the request/reply/backdoor interface of `fot` (`ObliviousTransfer.lean`), so that `fotFixedLen len`
plugs directly into `UC.composeDyn` and `UC.composeHetFamily`.

## Functionality box (textbook style)

```text
+---------------------------------------------------------------------------------+
| Ideal Functionality fotFixedLen (len : N -> N)                                  |
| Parties: 0 (sender), 1 (receiver). Static C routed externally (corruptRouter).  |
| Init:    msgLen := len kappa, ot := {} (senderMsgs := none,                     |
|          receiverChoice := none, delivered := false, aborted := false).         |
+---------------------------------------------------------------------------------+
| Party 0 -- OTInput.send msgs / choose _ / query:                                |
|   send msgs: if ot.senderMsgs = none and m0.length = msgLen and               |
|              m1.length = msgLen, set ot.senderMsgs := some msgs; else no-op.  |
|              All party-0 inputs -> none.                                      |
| Party 1 -- OTInput.choose b / query / send _:                                   |
|   choose b:  if ot.receiverChoice = none, set ot.receiverChoice := some b.      |
|   query:     return ot.receiverOutput (non-consuming poll).                     |
| Backdoor -- OTBackdoor.query / deliver / abort:                                 |
|   query:     return .status ot.status (never leaks m0, m1, or b).               |
|   deliver:   if senderReady && receiverReady && !aborted, set delivered := true.|
|   abort:     if !delivered, set aborted := true.                                |
+---------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Main definitions

* `Cslib.Crypto.Protocols.UC.fitOTMessages`: normalize both strings of an `OTMessages (List Bool)`
  pair to fixed width `l` (truncating longer lists and right-padding shorter lists with `false`).
* `Cslib.Crypto.Protocols.UC.FixedLenOTState`, `Cslib.Crypto.Protocols.UC.fotFixedLenInput`,
  `Cslib.Crypto.Protocols.UC.fotFixedLenBackdoor`, `Cslib.Crypto.Protocols.UC.fotFixedLen`: the
  ideal fixed-length string OT functionality.

## Main results

* `Cslib.Crypto.Protocols.UC.fitOTMessages_eq`: width-normalization specification.
* `Cslib.Crypto.Protocols.UC.fotFixedLen_polyBounded`: zero oracle-call budget for `fotFixedLen`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  (printed pp. 1056-1061; ideal functionality F_ot defined on p. 1056): ideal 1-out-of-2 oblivious
  transfer (with explicit abort following `UC.fot`).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC ideal functionalities.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-- Normalize both messages of an `OTMessages (List Bool)` pair to exact width `l`: bits beyond `l`
are truncated and missing positions below `l` are padded with `false`. -/
@[expose] def fitOTMessages (l : ℕ) (msgs : OTMessages (List Bool)) : OTMessages (List Bool) where
  m₀ := List.ofFn (BitString.ofList l msgs.m₀)
  m₁ := List.ofFn (BitString.ofList l msgs.m₁)

@[simp] theorem length_fitOTMessages_m₀ (l : ℕ) (msgs : OTMessages (List Bool)) :
    (fitOTMessages l msgs).m₀.length = l :=
  List.length_ofFn

@[simp] theorem length_fitOTMessages_m₁ (l : ℕ) (msgs : OTMessages (List Bool)) :
    (fitOTMessages l msgs).m₁.length = l :=
  List.length_ofFn

theorem fitOTMessages_select (l : ℕ) (msgs : OTMessages (List Bool)) (b : Bool) :
    (fitOTMessages l msgs).select b = List.ofFn (BitString.ofList l (msgs.select b)) := by
  cases b <;> rfl

theorem fitOTMessages_eq {l : ℕ} {msgs : OTMessages (List Bool)}
    (h₀ : msgs.m₀.length = l) (h₁ : msgs.m₁.length = l) :
    fitOTMessages l msgs = msgs := by
  rcases msgs with ⟨m₀, m₁⟩
  simp only [fitOTMessages, BitString.ofFn_ofList h₀, BitString.ofFn_ofList h₁]

/-- Private state of `fotFixedLen len`, recording `msgLen := len κ` at initialization alongside the
underlying `OTState (List Bool)`. -/
structure FixedLenOTState : Type where
  /-- Fixed string length `len κ` captured at `init κ C`. -/
  msgLen : ℕ := 0
  /-- Underlying `fot (List Bool)` state storing exact-width sender messages. -/
  ot : OTState (List Bool) := {}
  deriving DecidableEq, Repr

/-- Pure party-port transition of `fotFixedLen`: accepts sender `0`'s write-once message pair only
when both strings have exact length `s.msgLen` (rejecting off-length sends as no-ops), records
receiver `1`'s write-once choice bit, and answers receiver `1`'s polls. -/
@[expose] def fotFixedLenInput (i : Fin 2) (x : OTInput (List Bool)) (s : FixedLenOTState) :
    Option (OTOutput (List Bool)) × FixedLenOTState :=
  if i = 0 then
    match x with
    | .send msgs =>
      if s.ot.senderMsgs.isNone && msgs.m₀.length == s.msgLen && msgs.m₁.length == s.msgLen then
        (none, { s with ot := { s.ot with senderMsgs := some msgs } })
      else (none, s)
    | _ => (none, s)
  else
    match x with
    | .choose b =>
      if s.ot.receiverChoice.isNone then
        (none, { s with ot := { s.ot with receiverChoice := some b } })
      else (none, s)
    | .query => (s.ot.receiverOutput, s)
    | _ => (none, s)

/-- Pure backdoor transition of `fotFixedLen`, matching `fot` (`ObliviousTransfer.lean`). -/
@[expose] def fotFixedLenBackdoor (q : OTBackdoor) (s : FixedLenOTState) :
    OTBackdoorReply × FixedLenOTState :=
  match q with
  | .query => (.status s.ot.status, s)
  | .deliver =>
    if s.ot.senderMsgs.isSome && s.ot.receiverChoice.isSome && !s.ot.aborted then
      (.ack, { s with ot := { s.ot with delivered := true } })
    else (.ack, s)
  | .abort =>
    if !s.ot.delivered then (.ack, { s with ot := { s.ot with aborted := true } })
    else (.ack, s)

/-- Ideal two-party fixed-length string 1-out-of-2 oblivious transfer functionality for length
schedule `len : ℕ → ℕ`. Submitted `OTInput.send ⟨m₀, m₁⟩` messages are accepted only when
`m₀.length = len κ ∧ m₁.length = len κ` (off-length sends are ignored as no-ops), keeping party
input/output types `κ`-independent for `UC.composeDyn` and `UC.composeHetFamily`. -/
@[expose] def fotFixedLen (len : ℕ → ℕ) :
    IdealFunctionality 2 (OTInput (List Bool)) (OTOutput (List Bool)) OTBackdoor OTBackdoorReply
  where
  State := FixedLenOTState
  init κ _ := pure { msgLen := len κ }
  onInput i x s := pure (fotFixedLenInput i x s)
  onBackdoor q s := pure (fotFixedLenBackdoor q s)

/-- `fotFixedLen len` is deterministic and makes zero oracle calls per activation. -/
theorem fotFixedLen_isBounded (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fotFixedLen len).toProtocol κ C).IsBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => by
    cases q <;> exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)⟩

/-- `fotFixedLen len` has polynomial call budget `0`. -/
theorem fotFixedLen_polyBounded (len : ℕ → ℕ) : (fotFixedLen len).toProtocol.PolyBounded 0 :=
  fun κ C => by
    rw [Polynomial.eval_zero]
    exact fotFixedLen_isBounded len κ C

/-! ### Checked boundary witnesses (off-length rejection, exact delivery, duplicate send, abort) -/

private example :
    let s0 : FixedLenOTState := { msgLen := 3 }
    -- Off-length sends (overlong or short) are rejected without poisoning the write-once slot.
    let sLong := (fotFixedLenInput 0 (.send ⟨[true, false, true, true], [true, false, true]⟩) s0).2
    let sShort := (fotFixedLenInput 0 (.send ⟨[], []⟩) sLong).2
    let s1 := (fotFixedLenInput 0 (.send ⟨[true, false, true], [true, false, false]⟩) sShort).2
    -- Duplicate valid-length send is ignored (write-once).
    let s2 := (fotFixedLenInput 0 (.send ⟨[false, false, false], [false, false, false]⟩) s1).2
    let s3 := (fotFixedLenInput 1 (.choose false) s2).2
    let s4 := (fotFixedLenBackdoor .deliver s3).2
    let s3b := (fotFixedLenInput 1 (.choose true) s2).2
    let s4b := (fotFixedLenBackdoor .deliver s3b).2
    let sAb := (fotFixedLenBackdoor .abort s3).2
    sLong.ot.senderMsgs = none ∧ sShort.ot.senderMsgs = none ∧
    (fotFixedLenInput 1 .query s4).1 = some (.delivered [true, false, true]) ∧
    (fotFixedLenInput 1 .query s4b).1 = some (.delivered [true, false, false]) ∧
    (fotFixedLenInput 1 .query sAb).1 = some .aborted := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Cslib.Crypto.Protocols.UC
