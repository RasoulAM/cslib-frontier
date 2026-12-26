/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.JointState
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap

/-!
# Ideal UC 1-out-of-2 Oblivious Transfer

This module defines the two-party ideal 1-out-of-2 oblivious transfer functionality `fot` in this
library's call-bounded, static-corruption, pull-only UC execution model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, based on the UC execution and emulation
framework of [Canetti2020], Section 4). The functionality adapts $\mathcal{F}_{\mathrm{ot}}$ of
[BonehShoup2023] (v0.6, §23.5.7, printed p. 1056, defined there as the two-party special case of
$\mathcal{F}_{\mathrm{sfe}}$ in §23.5.3, printed pp. 1043–1044) to `UC.IdealFunctionality`.

## Functionality box (textbook style)

```text
+--------------------------------------------------------------------------------+
| Ideal Functionality fot (M : Type)                                             |
| Parties: 0 (sender), 1 (receiver). Static C routed externally (corruptRouter). |
| State:   senderMsgs := none, receiverChoice := none,                           |
|          delivered := false, aborted := false.                                 |
+--------------------------------------------------------------------------------+
| Party 0 -- OTInput.send msgs / choose _ / query:                               |
|   send msgs: if senderMsgs = none, set senderMsgs := some msgs; else no-op.    |
|   All inputs at party 0 return none.                                           |
| Party 1 -- OTInput.choose b / query / send _:                                  |
|   choose b: if receiverChoice = none, set receiverChoice := some b.            |
|             Return none.                                                       |
|   query:    if aborted, return some .aborted;                                  |
|             else if delivered and senderMsgs = some msgs and                   |
|                  receiverChoice = some b, return some (.delivered              |
|                  (msgs.select b)); else return none.  (Non-consuming poll.)    |
|   send _:   no-op returning none.                                              |
| Backdoor -- OTBackdoor.query / deliver / abort:                                |
|   query:    return .status { senderReady, receiverReady, delivered, aborted }. |
|   deliver:  if senderMsgs.isSome && receiverChoice.isSome && !aborted,         |
|             set delivered := true; return .ack.                                |
|   abort:    if !delivered, set aborted := true; return .ack.  (May precede     |
|             inputs; from initial state, delivered/aborted never both hold.)    |
+--------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics (pull vs. textbook push)

* *Queried backdoor and non-consuming polling.* Activations are pull-based: sender `0` submits
  `OTInput.send msgs` once, receiver `1` submits `OTInput.choose b` once and polls non-consumingly
  via `OTInput.query`, and the adversary polls `OTBackdoor.query` instead of receiving push alerts.
* *Static corruption via `corruptRouter`.* `fot` ignores `C` at `init`; a corrupted party's input
  is submitted directly by the adversary through `corruptRouter C`.
* *Minimal status leakage.* Polling `OTBackdoor.query` returns `OTBackdoorReply.status st` where
  `st : OTStatus` exposes only four Boolean flags (`senderReady`, `receiverReady`, `delivered`,
  `aborted`) and never leaks `m₀`, `m₁`, or `b`.
* *Explicit abort vs. textbook silent abort.* Receiver `1` sees `none` on `OTInput.query` until the
  adversary either releases output via `OTBackdoor.deliver` (requiring both inputs present and
  `!aborted`, yielding `some (.delivered (msgs.select b))`) or aborts via `OTBackdoor.abort`
  (requiring `!delivered`, which may happen even before either input is submitted, yielding
  `some .aborted`). In `OTState.receiverOutput`, `aborted` is checked before `delivered`, though
  from the initial state `delivered` and `aborted` cannot both become `true`. This departs from
  [BonehShoup2023] (v0.6, §23.5.3, pp. 1043–1044, and §23.5.7, p. 1056), where abort is silent via
  withheld output delivery (`none`, with no `.abort` backdoor command or `.aborted` token); explicit
  abort tokens follow the synchronous SFE-with-abort convention needed for #1212.
* *No built-in liveness & call-bounded model.* Delivery is adversary-scheduled, and `PolyBounded` /
  `IsBounded` count oracle calls and private coins only, not PPT ITM running time. Look for a
  companion completeness witness alongside any realization theorem.

## How to audit this file

See `manual/workflows/uc-tcb-audit.md` for the full UC TCB checklist. The security meaning of any
theorem mentioning `fot` depends on `OTMessages`, `OTMessages.select`, `OTInput`, `OTOutput`,
`OTStatus`, `OTBackdoor`, `OTBackdoorReply`, `OTState`, `OTState.receiverOutput`, and `fot` below,
together with any realizing theorem's `Profile` and companion completeness guarantee.

## Main definitions

* `Cslib.Crypto.Protocols.UC.OTMessages`, `Cslib.Crypto.Protocols.UC.OTInput`,
  `Cslib.Crypto.Protocols.UC.OTOutput`, `Cslib.Crypto.Protocols.UC.OTStatus`,
  `Cslib.Crypto.Protocols.UC.OTBackdoor`, `Cslib.Crypto.Protocols.UC.OTBackdoorReply`,
  `Cslib.Crypto.Protocols.UC.OTState`: named request, reply, status, backdoor, and state records for
  1-out-of-2 oblivious transfer.
* `Cslib.Crypto.Protocols.UC.fot`: the two-party ideal 1-out-of-2 oblivious transfer functionality
  $\mathcal{F}_{\mathrm{OT}}$.
* `Cslib.Crypto.Protocols.UC.fotSelectedView`, `Cslib.Crypto.Protocols.UC.fotSenderView`:
  state-abstraction machines capturing sender privacy (`C = {1}`) and receiver privacy (`C = {0}`).
* `Cslib.Crypto.Protocols.UC.PlainSenderOT`, `Cslib.Crypto.Protocols.UC.corruptOTReceiverEnv`:
  one-message sender-to-receiver plain-model OT schemes and their corrupted-receiver extraction
  environment.

## Main results

* `Cslib.Crypto.Protocols.UC.fot_isBounded`, `Cslib.Crypto.Protocols.UC.fot_polyBounded`,
  `Cslib.Crypto.Protocols.UC.fot_multiSession_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PlainSenderOT.toProtocol_polyBounded`: call-budget bounds for `fot`,
  its multi-session extension `(fot M).multiSession SSID`, and compiled `PlainSenderOT` protocols.
* `Cslib.Crypto.Protocols.UC.OTState.monotone_of_mem_support_runFrom`: write-once input lock and
  delivery/abort monotonicity across arbitrary multi-step interactions.
* `Cslib.Crypto.Protocols.UC.eval_exec_honestOTEnv`,
  `Cslib.Crypto.Protocols.UC.eval_exec_abortOTEnv`: honest delivery of `msgs.select b` and abort
  semantics.
* `Cslib.Crypto.Protocols.UC.runFrom_fot_corruptReceiver`,
  `Cslib.Crypto.Protocols.UC.eval_runFrom_fot_corruptReceiver_eq_of_select_eq`: **sender privacy**
  for `C = {1}` and fixed `b` (unselected-message independence across all party and backdoor ports).
* `Cslib.Crypto.Protocols.UC.runFrom_fot_corruptSender`,
  `Cslib.Crypto.Protocols.UC.eval_runFrom_fot_corruptSender_flip`: **receiver privacy** for
  `C = {0}` (choice-bit invariance across all party-`0` and backdoor queries).
* `Cslib.Crypto.Protocols.UC.not_realizesWithin_fot_of_plainSenderOT`,
  `Cslib.Crypto.Protocols.UC.not_realizes_fot_of_plainSenderOT`: no one-message sender-to-receiver
  plain-model OT scheme with polynomial-call-bounded `recv` realizes `fot Bool` within `(g, ε)`
  once `scheme.acceptProb κ false + scheme.acceptProb κ true > ε 1 (2 * pR + 4) κ + 3 / 2` at some
  `κ`, nor UC-realizes it if that sum is eventually `≥ 3 / 2 + c` for some `c > 0`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  (printed pp. 1056-1061; ideal functionality F_ot defined on p. 1056) and §23.5.3 (printed
  pp. 1043-1044): ideal 1-out-of-2 oblivious transfer
  $\mathcal{F}_{\mathrm{ot}}$ as the two-party special case of $\mathcal{F}_{\mathrm{sfe}}$ (with
  silent abort via withheld delivery `none`, whereas `fot` adds explicit `abort` / `.aborted`).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: the UC execution and
  emulation framework (not the definition of `fot` itself).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open scoped NNReal ENNReal

/-! ### Request, reply, status, backdoor, and state types -/

/-- The sender's pair of messages `(m₀, m₁)` submitted to 1-out-of-2 oblivious transfer. -/
structure OTMessages (M : Type) : Type where
  /-- Message delivered when receiver chooses `false`. -/
  m₀ : M
  /-- Message delivered when receiver chooses `true`. -/
  m₁ : M
  deriving DecidableEq, Repr

/-- Select `m₀` on `false` and `m₁` on `true`. -/
@[expose] def OTMessages.select {M : Type} (msgs : OTMessages M) (b : Bool) : M :=
  if b then msgs.m₁ else msgs.m₀

/-- Party-port inputs for `fot`: sender `0` submits `send msgs`, while receiver `1` submits
`choose b` and polls `query`. -/
inductive OTInput (M : Type) : Type
  | send (msgs : OTMessages M)
  | choose (b : Bool)
  | query
  deriving DecidableEq, Repr

/-- Party-port outputs for `fot`: receiver `1` receives either `delivered msg` or `aborted`. -/
inductive OTOutput (M : Type) : Type
  | delivered (msg : M)
  | aborted
  deriving DecidableEq, Repr

/-- Non-leaking status flags exposed on the backdoor of `fot`: readiness of each party, delivery
status, and abort status, without revealing `m₀`, `m₁`, or `b`. -/
structure OTStatus : Type where
  /-- Whether sender `0` has submitted its message pair. -/
  senderReady : Bool
  /-- Whether receiver `1` has submitted its choice bit. -/
  receiverReady : Bool
  /-- Whether output has been released to receiver `1`. -/
  delivered : Bool
  /-- Whether the transfer has been aborted. -/
  aborted : Bool
  deriving DecidableEq, Repr

/-- Backdoor queries of `fot`: `query` reads `OTStatus`, `deliver` releases the selected message
to receiver `1` once both inputs are present and no abort occurred, and `abort` aborts before
delivery. -/
inductive OTBackdoor : Type
  | query
  | deliver
  | abort
  deriving DecidableEq, Repr

/-- Backdoor replies of `fot`: either status flags or an acknowledgement. -/
inductive OTBackdoorReply : Type
  | status (st : OTStatus)
  | ack
  deriving DecidableEq, Repr

/-- Internal state of `fot`. -/
structure OTState (M : Type) : Type where
  /-- Sender `0`'s submitted message pair, write-once. -/
  senderMsgs : Option (OTMessages M) := none
  /-- Receiver `1`'s submitted choice bit, write-once. -/
  receiverChoice : Option Bool := none
  /-- Whether the adversary has released the chosen message to receiver `1`. -/
  delivered : Bool := false
  /-- Whether the adversary has aborted the transfer. -/
  aborted : Bool := false
  deriving DecidableEq, Repr

/-- Extract the public `OTStatus` flags from `OTState`. -/
@[expose] def OTState.status {M : Type} (s : OTState M) : OTStatus where
  senderReady := s.senderMsgs.isSome
  receiverReady := s.receiverChoice.isSome
  delivered := s.delivered
  aborted := s.aborted

/-- Receiver `1`'s observable output in state `s` on `OTInput.query`. -/
@[expose] def OTState.receiverOutput {M : Type} (s : OTState M) : Option (OTOutput M) :=
  if s.aborted then
    some .aborted
  else if s.delivered then
    match s.senderMsgs, s.receiverChoice with
    | some msgs, some b => some (.delivered (msgs.select b))
    | _, _ => none
  else
    none

/-- Monotonicity relation between states `s` and `s'` across activations of `fot`: inputs are
write-once immutable, and `delivered` and `aborted` are sticky. -/
structure OTState.Monotone {M : Type} (s s' : OTState M) : Prop where
  /-- Once set, sender messages cannot change. -/
  senderMsgs_lock : ∀ msgs, s.senderMsgs = some msgs → s'.senderMsgs = some msgs
  /-- Once set, receiver choice bit cannot change. -/
  receiverChoice_lock : ∀ b, s.receiverChoice = some b → s'.receiverChoice = some b
  /-- Once delivered, the transfer stays delivered. -/
  delivered_mono : s.delivered = true → s'.delivered = true
  /-- Once aborted, the transfer stays aborted. -/
  aborted_mono : s.aborted = true → s'.aborted = true

/-! ### Ideal 1-out-of-2 oblivious transfer functionality `fot` -/

/-- The ideal two-party 1-out-of-2 oblivious transfer functionality $\mathcal{F}_{\mathrm{OT}}$
adapting [BonehShoup2023] (v0.6, §23.5.7, printed p. 1056, as the two-party special case of
$\mathcal{F}_{\mathrm{sfe}}$ in §23.5.3, printed pp. 1043–1044) for sender `0 : Fin 2` and
receiver `1 : Fin 2`, generic over message type `M`:
- Sender `0` submits `send msgs` once (subsequent sends and queries return `none` without changing
  `senderMsgs`).
- Receiver `1` submits `choose b` once (subsequent choices are ignored) and polls `query` to read
  `none` before release/abort, `some (.delivered (msgs.select b))` after `deliver`, or
  `some .aborted` after `abort`.
- Backdoor `query` returns `OTStatus` (without `m₀`, `m₁`, or `b`); `deliver` releases the output
  if both parties have submitted and no abort occurred; `abort` sets `aborted := true` if not yet
  delivered.

Unlike [BonehShoup2023] (§23.5.3, §23.5.7), which models abort silently via withheld output
delivery (`none`), `fot` provides an explicit `OTBackdoor.abort` command yielding `some .aborted`
(following the synchronous SFE-with-abort convention needed for #1212). -/
@[expose] def fot (M : Type) :
    IdealFunctionality 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply where
  State := OTState M
  init _ _ := pure {}
  onInput i x s :=
    if i = 0 then
      match x with
      | .send msgs =>
        if s.senderMsgs.isNone then
          pure (none, { s with senderMsgs := some msgs })
        else
          pure (none, s)
      | _ => pure (none, s)
    else
      match x with
      | .choose b =>
        if s.receiverChoice.isNone then
          pure (none, { s with receiverChoice := some b })
        else
          pure (none, s)
      | .query => pure (s.receiverOutput, s)
      | _ => pure (none, s)
  onBackdoor q s :=
    match q with
    | .query => pure (.status s.status, s)
    | .deliver =>
      if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
        pure (.ack, { s with delivered := true })
      else
        pure (.ack, s)
    | .abort =>
      if !s.delivered then
        pure (.ack, { s with aborted := true })
      else
        pure (.ack, s)

/-! ### Call-budget bounds and multi-session compatibility -/

/-- `fot` is deterministic and makes zero oracle calls per activation. -/
theorem fot_isBounded (M : Type) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fot M).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · fin_cases i <;> cases x <;> dsimp only [IdealFunctionality.toProtocol, fot, StateT.run] <;>
      split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0
  · cases q <;> dsimp only [IdealFunctionality.toProtocol, fot, StateT.run] <;>
      (try split_ifs) <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `fot` has polynomial call budget `0`. -/
theorem fot_polyBounded (M : Type) : (fot M).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  exact fot_isBounded M κ C

/-- The lazy multi-session extension `(fot M).multiSession SSID` has polynomial call budget `0`. -/
theorem fot_multiSession_polyBounded (M SSID : Type) [DecidableEq SSID] :
    ((fot M).multiSession SSID).toProtocol.PolyBounded 0 :=
  IdealFunctionality.multiSession_polyBounded_of_zero SSID (fot_polyBounded M)

/-! ### State invariants and write-once immutability -/

theorem OTState.Monotone.refl {M : Type} (s : OTState M) : OTState.Monotone s s :=
  ⟨fun _ h => h, fun _ h => h, fun h => h, fun h => h⟩

theorem OTState.Monotone.trans {M : Type} {a b c : OTState M}
    (hab : OTState.Monotone a b) (hbc : OTState.Monotone b c) : OTState.Monotone a c where
  senderMsgs_lock msgs h := hbc.senderMsgs_lock msgs (hab.senderMsgs_lock msgs h)
  receiverChoice_lock b' h := hbc.receiverChoice_lock b' (hab.receiverChoice_lock b' h)
  delivered_mono h := hbc.delivered_mono (hab.delivered_mono h)
  aborted_mono h := hbc.aborted_mono (hab.aborted_mono h)

private theorem fot_single_step_monotone {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    (q₀ : (Fin 2 × OTInput M) ⊕ OTBackdoor) (s : OTState M)
    (r : protocolSpec 2 (OTInput M) (OTOutput M) OTBackdoor OTBackdoorReply q₀ × OTState M)
    (hr : r ∈ (Machine.closeEval (((fot M).toProtocol κ C).handle q₀ |>.run s)).support) :
    OTState.Monotone s r.2 := by
  have hpure : ∀ {α : Type} {x y : α},
      y ∈ (Machine.closeEval (ProbOracleComp.sample (pure x))).support → y = x := fun h => by
    rwa [ProbOracleComp.sample_pure, Machine.mem_support_closeEval_pure] at h
  rcases q₀ with ⟨i, x⟩ | bq
  · have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have h1 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
    fin_cases i <;> cases x <;>
      simp only [IdealFunctionality.toProtocol, fot, StateT.run, h0, h1, ↓reduceIte] at hr <;>
      (try split_ifs at hr with h) <;>
      obtain rfl := hpure hr <;>
      try exact OTState.Monotone.refl s
    · exact ⟨fun _ hm => (by rw [hm] at h; cases h), fun _ h => h, id, id⟩
    · exact ⟨fun _ h => h, fun _ hb => (by rw [hb] at h; cases h), id, id⟩
  · cases bq <;> dsimp only [IdealFunctionality.toProtocol, fot, StateT.run] at hr <;>
      (try split_ifs at hr) <;>
      obtain rfl := hpure hr <;>
      try exact OTState.Monotone.refl s
    · exact ⟨fun _ h => h, fun _ h => h, fun _ => rfl, id⟩
    · exact ⟨fun _ h => h, fun _ h => h, id, fun _ => rfl⟩

/-- **Write-once input lock and delivery/abort monotonicity:** across any program run against
`corruptRouter C ((fot M).toProtocol κ C)`, every reachable final state satisfies `OTState.Monotone`
relative to the starting state `s`. -/
theorem OTState.monotone_of_mem_support_runFrom {M α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp
      (protocolSpec 2 (OTInput M) (OTOutput M) (RoutedNetQ 2 (OTInput M) OTBackdoor)
        (RoutedNetR (OTOutput M) OTBackdoorReply)) α)
    (s : OTState M) {x : α × OTState M}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fot M).toProtocol κ C)).runFrom prog s)).support) :
    OTState.Monotone s x.2 :=
  corruptRouter_invariant_of_mem_support_runFrom C ((fot M).toProtocol κ C)
    OTState.Monotone OTState.Monotone.refl (fun hab hbc => hab.trans hbc)
    (fot_single_step_monotone κ C) prog s hx

/-! ### Honest delivery and abort correctness -/

/-- Honest-execution environment (`C = ∅`) for `fot M`: sender `0` submits `msgs`, receiver `1`
submits `b`, the backdoor delivers, and receiver `1` polls for `some (.delivered (msgs.select b))`.
-/
@[expose] def honestOTEnv {M : Type} [DecidableEq M] (msgs : OTMessages M) (b : Bool) :
    Environment 2 (OTInput M) (OTOutput M)
      (RoutedNetQ 2 (OTInput M) OTBackdoor)
      (RoutedNetR (OTOutput M) OTBackdoorReply) := fun _ _ => do
  let _ ← ProbOracleComp.query
    (spec := execSpec 2 (OTInput M) (OTOutput M) _ _) (Sum.inl (0, .send msgs))
  let _ ← ProbOracleComp.query
    (spec := execSpec 2 (OTInput M) (OTOutput M) _ _) (Sum.inl (1, .choose b))
  let _ ← ProbOracleComp.query
    (spec := execSpec 2 (OTInput M) (OTOutput M) _ _) (Sum.inr (.inr .deliver))
  let out ← ProbOracleComp.query
    (spec := execSpec 2 (OTInput M) (OTOutput M) _ _) (Sum.inl (1, .query))
  return decide (out = some (.delivered (msgs.select b)))

/-- Abort-test environment (`C = ∅`) for `fot M`: sender `0` submits `msgs`, receiver `1` submits
`b`, the backdoor aborts, and receiver `1` polls for `some .aborted`. -/
@[expose] def abortOTEnv {M : Type} (msgs : OTMessages M) (b : Bool) :
    Environment 2 (OTInput M) (OTOutput M)
      (RoutedNetQ 2 (OTInput M) OTBackdoor)
      (RoutedNetR (OTOutput M) OTBackdoorReply) := fun _ _ => do
  let _ ← ProbOracleComp.query
    (spec := execSpec 2 (OTInput M) (OTOutput M) _ _) (Sum.inl (0, .send msgs))
  let _ ← ProbOracleComp.query
    (spec := execSpec 2 (OTInput M) (OTOutput M) _ _) (Sum.inl (1, .choose b))
  let _ ← ProbOracleComp.query
    (spec := execSpec 2 (OTInput M) (OTOutput M) _ _) (Sum.inr (.inr .abort))
  let out ← ProbOracleComp.query
    (spec := execSpec 2 (OTInput M) (OTOutput M) _ _) (Sum.inl (1, .query))
  return match out with | some .aborted => true | _ => false

private theorem eval_exec_fot_backdoorEnv {M : Type} (msgs : OTMessages M) (b : Bool)
    (cmd : OTBackdoor) (post : Option (OTOutput M) → Bool) (κ : ℕ) (z : List Bool)
    {s₁ : (corruptRouter (∅ : Finset (Fin 2)) ((fot M).toProtocol κ ∅)).State}
    {out : Option (OTOutput M)}
    (hcmd : ((corruptRouter (∅ : Finset (Fin 2)) ((fot M).toProtocol κ ∅)).handle
        (.inr (.inr cmd))).run
        ({ senderMsgs := some msgs, receiverChoice := some b } :
          (corruptRouter (∅ : Finset (Fin 2)) ((fot M).toProtocol κ ∅)).State) =
      pure (.inr .ack, s₁))
    (hq : ((corruptRouter (∅ : Finset (Fin 2)) ((fot M).toProtocol κ ∅)).handle
        (.inl (1, .query))).run s₁ = pure (out, s₁))
    (hpost : post out = true) :
    (exec (fot M).toProtocol (dummyAdversary 2 _ _) ∅ (fun _ _ => do
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 (OTInput M) (OTOutput M) _ _) (.inl (0, .send msgs))
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 (OTInput M) (OTOutput M) _ _) (.inl (1, .choose b))
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 (OTInput M) (OTOutput M) _ _) (.inr (.inr cmd))
      let o ← ProbOracleComp.query
        (spec := execSpec 2 (OTInput M) (OTOutput M) _ _) (.inl (1, .query))
      return post o) κ z).eval = PMF.pure true := by
  let F := corruptRouter (∅ : Finset (Fin 2)) ((fot M).toProtocol κ ∅)
  have hinit : F.init = pure ({} : OTState M) := rfl
  have h1 : (F.handle (.inl (0, .send msgs))).run ({} : OTState M) =
      pure (none, ({ senderMsgs := some msgs } : OTState M)) := rfl
  have h2 : (F.handle (.inl (1, .choose b))).run ({ senderMsgs := some msgs } : OTState M) =
      pure (none, ({ senderMsgs := some msgs, receiverChoice := some b } : OTState M)) := rfl
  dsimp only [F] at hinit h1 h2
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  uc_norm [hinit, h1, h2, hcmd, hq, hpost]

/-- **Correctness / honest delivery of `fot`:** with no corruptions and the dummy adversary,
`honestOTEnv msgs b` observes `some (.delivered (msgs.select b))` with probability `1`. -/
theorem eval_exec_honestOTEnv {M : Type} [DecidableEq M] (msgs : OTMessages M) (b : Bool)
    (κ : ℕ) (z : List Bool) :
    (exec (fot M).toProtocol (dummyAdversary 2 _ _) ∅ (honestOTEnv msgs b) κ z).eval =
      PMF.pure true :=
  eval_exec_fot_backdoorEnv msgs b .deliver
    (fun out => decide (out = some (.delivered (msgs.select b)))) κ z
    (s₁ := { senderMsgs := some msgs, receiverChoice := some b, delivered := true })
    rfl rfl (decide_eq_true rfl)

/-- **Abort correctness of `fot`:** when the backdoor issues `.abort` before delivery, receiver `1`
observes `some .aborted` with probability `1`. -/
theorem eval_exec_abortOTEnv {M : Type} (msgs : OTMessages M) (b : Bool)
    (κ : ℕ) (z : List Bool) :
    (exec (fot M).toProtocol (dummyAdversary 2 _ _) ∅ (abortOTEnv msgs b) κ z).eval =
      PMF.pure true :=
  eval_exec_fot_backdoorEnv msgs b .abort
    (fun out => match out with | some .aborted => true | _ => false) κ z
    (s₁ := { senderMsgs := some msgs, receiverChoice := some b, aborted := true })
    rfl rfl rfl

/-! ### Sender privacy (`C = {1}`, unselected-message independence) -/

/-- State of the unselected-message-independent machine `fotSelectedView`. -/
structure OTSelectedViewState : Type where
  /-- Whether output has been delivered to receiver `1`. -/
  delivered : Bool
  /-- Whether the transfer has been aborted. -/
  aborted : Bool
  deriving DecidableEq, Repr

/-- Machine capturing the entire port and backdoor behavior of
`corruptRouter {1} ((fot M).toProtocol κ {1})` once both `senderMsgs` and `receiverChoice = some b`
are fixed, depending only on the selected message `mSelected`. -/
@[expose] def fotSelectedView {M : Type} (mSelected : M) :
    Machine OracleSpec.empty
      (protocolSpec 2 (OTInput M) (OTOutput M) (RoutedNetQ 2 (OTInput M) OTBackdoor)
        (RoutedNetR (OTOutput M) OTBackdoorReply)) where
  State := OTSelectedViewState
  init := pure ⟨false, false⟩
  handle q st :=
    pure <| match q with
      | .inl _ => (none, st)
      | .inr (.inl (i, x)) =>
        if i = 1 then
          match x with
          | .query =>
            let out :=
              if st.aborted then some .aborted
              else if st.delivered then some (.delivered mSelected)
              else none
            (.inl out, st)
          | _ => (.inl none, st)
        else
          (.inl none, st)
      | .inr (.inr .query) =>
        (.inr (.status ⟨true, true, st.delivered, st.aborted⟩), st)
      | .inr (.inr .deliver) =>
        if !st.aborted then (.inr .ack, { st with delivered := true })
        else (.inr .ack, st)
      | .inr (.inr .abort) =>
        if !st.delivered then (.inr .ack, { st with aborted := true })
        else (.inr .ack, st)

private theorem handle_corruptRouter_fot_corruptReceiver {M : Type} (κ : ℕ)
    (msgs : OTMessages M) (b : Bool)
    (q : (Fin 2 × OTInput M) ⊕ RoutedNetQ 2 (OTInput M) OTBackdoor)
    (st : OTSelectedViewState) :
    ((corruptRouter ({1} : Finset (Fin 2)) ((fot M).toProtocol κ {1})).handle q).run
        { senderMsgs := some msgs, receiverChoice := some b,
          delivered := st.delivered, aborted := st.aborted } =
      Prod.map _root_.id (fun st' : OTSelectedViewState =>
        ({ senderMsgs := some msgs, receiverChoice := some b,
           delivered := st'.delivered, aborted := st'.aborted } : OTState M)) <$>
        ((fotSelectedView (msgs.select b)).handle q).run st := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | bq⟩
  · fin_cases i <;> cases x <;> rcases st with ⟨_ | _, _ | _⟩ <;> rfl
  · fin_cases i <;> cases x <;> rcases st with ⟨_ | _, _ | _⟩ <;> rfl
  · cases bq <;> rcases st with ⟨_ | _, _ | _⟩ <;> rfl

/-- **Sender privacy (factoring through `fotSelectedView`):** when receiver `1` is corrupted
(`C = {1}`) and choice bit `b` is fixed (`receiverChoice = some b`), running any program over ALL
party and backdoor ports against `corruptRouter {1} ((fot M).toProtocol κ {1})` from
`senderMsgs = some msgs` factors through `fotSelectedView (msgs.select b)`, which has no access to
`msgs.select (!b)`. -/
theorem runFrom_fot_corruptReceiver {M α : Type} (κ : ℕ) (msgs : OTMessages M) (b : Bool)
    (program : ProbOracleComp
      (protocolSpec 2 (OTInput M) (OTOutput M) (RoutedNetQ 2 (OTInput M) OTBackdoor)
        (RoutedNetR (OTOutput M) OTBackdoorReply)) α)
    (st : OTSelectedViewState) :
    (corruptRouter ({1} : Finset (Fin 2)) ((fot M).toProtocol κ {1})).runFrom program
        { senderMsgs := some msgs, receiverChoice := some b,
          delivered := st.delivered, aborted := st.aborted } =
      Prod.map _root_.id (fun st' : OTSelectedViewState =>
        ({ senderMsgs := some msgs, receiverChoice := some b,
           delivered := st'.delivered, aborted := st'.aborted } : OTState M)) <$>
        (fotSelectedView (msgs.select b)).runFrom program st := by
  exact Machine.runFrom_map_state
    (corruptRouter ({1} : Finset (Fin 2)) ((fot M).toProtocol κ {1}))
    (fotSelectedView (msgs.select b))
    (fun st' => { senderMsgs := some msgs, receiverChoice := some b,
                  delivered := st'.delivered, aborted := st'.aborted })
    (handle_corruptRouter_fot_corruptReceiver κ msgs b) program st

/-- **Sender privacy (unselected-message independence):** for `C = {1}` and fixed `b`, any two
sender message pairs `msgs, msgs'` agreeing on the selected branch
(`msgs.select b = msgs'.select b`) produce identical output distributions across every port/backdoor
program `program`. -/
theorem eval_runFrom_fot_corruptReceiver_eq_of_select_eq {M α : Type} (κ : ℕ)
    {msgs msgs' : OTMessages M} {b : Bool} (hsel : msgs.select b = msgs'.select b)
    (program : ProbOracleComp
      (protocolSpec 2 (OTInput M) (OTOutput M) (RoutedNetQ 2 (OTInput M) OTBackdoor)
        (RoutedNetR (OTOutput M) OTBackdoorReply)) α)
    (delivered aborted : Bool) :
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2)) ((fot M).toProtocol κ {1})).runFrom program
        { senderMsgs := some msgs, receiverChoice := some b,
          delivered := delivered, aborted := aborted })).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({1} : Finset (Fin 2)) ((fot M).toProtocol κ {1})).runFrom program
          { senderMsgs := some msgs', receiverChoice := some b,
            delivered := delivered, aborted := aborted })).eval := by
  rw [runFrom_fot_corruptReceiver κ msgs b program ⟨delivered, aborted⟩,
    runFrom_fot_corruptReceiver κ msgs' b program ⟨delivered, aborted⟩, hsel]
  uc_norm

/-! ### Receiver privacy (`C = {0}`, choice-bit hiding) -/

/-- State of the choice-bit-independent machine `fotSenderView` seen on the network port when
sender `0` is corrupted (`C = {0}`) and receiver `1` has submitted its choice bit. -/
structure OTSenderViewState (M : Type) : Type where
  /-- Sender `0`'s submitted message pair, if any. -/
  senderMsgs : Option (OTMessages M)
  /-- Whether output has been delivered to receiver `1`. -/
  delivered : Bool
  /-- Whether the transfer has been aborted. -/
  aborted : Bool
  deriving DecidableEq, Repr

/-- Choice-bit-independent machine capturing the party-`0` and backdoor behavior of
`corruptRouter {0} ((fot M).toProtocol κ {0})` once `receiverChoice = some b` is set. -/
@[expose] def fotSenderView (M : Type) :
    Machine OracleSpec.empty
      (netSpec (RoutedNetQ 2 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply))
    where
  State := OTSenderViewState M
  init := pure ⟨none, false, false⟩
  handle q st :=
    pure <| match q with
      | .inl (i, x) =>
        if i = 0 then
          match x with
          | .send msgs =>
            if st.senderMsgs.isNone then (.inl none, { st with senderMsgs := some msgs })
            else (.inl none, st)
          | _ => (.inl none, st)
        else
          (.inl none, st)
      | .inr .query =>
        (.inr (.status ⟨st.senderMsgs.isSome, true, st.delivered, st.aborted⟩), st)
      | .inr .deliver =>
        if st.senderMsgs.isSome && !st.aborted then
          (.inr .ack, { st with delivered := true })
        else
          (.inr .ack, st)
      | .inr .abort =>
        if !st.delivered then (.inr .ack, { st with aborted := true })
        else (.inr .ack, st)

private theorem handle_corruptRouter_fot_corruptSender {M : Type} (κ : ℕ) (b : Bool)
    (q : RoutedNetQ 2 (OTInput M) OTBackdoor) (st : OTSenderViewState M) :
    ((corruptRouter ({0} : Finset (Fin 2)) ((fot M).toProtocol κ {0})).handle (.inr q)).run
        { senderMsgs := st.senderMsgs, receiverChoice := some b,
          delivered := st.delivered, aborted := st.aborted } =
      Prod.map _root_.id (fun st' : OTSenderViewState M =>
        ({ senderMsgs := st'.senderMsgs, receiverChoice := some b,
           delivered := st'.delivered, aborted := st'.aborted } : OTState M)) <$>
        ((fotSenderView M).handle q).run st := by
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i <;> cases x <;> rcases st with ⟨_ | msgs, _ | _, _ | _⟩ <;> rfl
  · cases bq <;> rcases st with ⟨_ | msgs, _ | _, _ | _⟩ <;> rfl

/-- **Receiver privacy (factoring through `fotSenderView`):** when sender `0` is corrupted
(`C = {0}`) and receiver `1` has submitted `b`, every network-port program `liftNet program`
(covering party-`0` queries and backdoor queries) factors through `fotSenderView M`, which is
independent of `b`. -/
theorem runFrom_fot_corruptSender {M α : Type} (κ : ℕ) (b : Bool)
    (program : ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply)) α)
    (st : OTSenderViewState M) :
    (corruptRouter ({0} : Finset (Fin 2)) ((fot M).toProtocol κ {0})).runFrom (liftNet program)
        { senderMsgs := st.senderMsgs, receiverChoice := some b,
          delivered := st.delivered, aborted := st.aborted } =
      Prod.map _root_.id (fun st' : OTSenderViewState M =>
        ({ senderMsgs := st'.senderMsgs, receiverChoice := some b,
           delivered := st'.delivered, aborted := st'.aborted } : OTState M)) <$>
        (fotSenderView M).runFrom program st :=
  runFrom_liftNet_map_state (corruptRouter ({0} : Finset (Fin 2)) ((fot M).toProtocol κ {0}))
    (fotSenderView M)
    (fun st' => { senderMsgs := st'.senderMsgs, receiverChoice := some b,
                  delivered := st'.delivered, aborted := st'.aborted })
    (handle_corruptRouter_fot_corruptSender κ b) program st

/-- **Receiver privacy (choice-bit hiding):** for `C = {0}`, flipping receiver `1`'s choice bit `b`
to `!b` leaves the entire party-`0` and backdoor behavior (`liftNet program`) identically
distributed. -/
theorem eval_runFrom_fot_corruptSender_flip {M α : Type} (κ : ℕ) (b : Bool)
    (program : ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply)) α)
    (st : OTSenderViewState M) :
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({0} : Finset (Fin 2)) ((fot M).toProtocol κ {0})).runFrom (liftNet program)
        { senderMsgs := st.senderMsgs, receiverChoice := some b,
          delivered := st.delivered, aborted := st.aborted })).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({0} : Finset (Fin 2)) ((fot M).toProtocol κ {0})).runFrom
          (liftNet program)
          { senderMsgs := st.senderMsgs, receiverChoice := some (!b),
            delivered := st.delivered, aborted := st.aborted })).eval := by
  rw [runFrom_fot_corruptSender κ b program st, runFrom_fot_corruptSender κ (!b) program st]
  uc_norm

/-! ### Impossibility of one-message sender-to-receiver plain-model OT -/

/-- Network queries for a one-message (sender-to-receiver) plain-model OT protocol: the adversary
can read the sender's message (`readMsg`) and deliver a message to the receiver (`deliverMsg`). -/
inductive PlainOTNetQ (Msg : Type) : Type
  | readMsg
  | deliverMsg (msg : Msg)
  deriving DecidableEq, Repr

/-- Network replies for a one-message plain-model OT protocol. -/
inductive PlainOTNetR (Msg : Type) : Type
  | msg (c : Option Msg)
  | ack
  deriving DecidableEq, Repr

/-- A one-message (sender-to-receiver) plain-model 1-out-of-2 OT scheme over `Bool`: sender `0` runs
`send κ m₀ m₁` to produce a single message `c : Msg`, and receiver `1` runs `recv κ c b` locally to
recover `m_b`. -/
structure PlainSenderOT (Msg : Type) : Type where
  /-- Sender algorithm producing a single message from `(m₀, m₁)`. -/
  send : ℕ → Bool → Bool → ProbComp Msg
  /-- Receiver recovery algorithm computing `m_b` from the sender's message and choice bit `b`. -/
  recv : ℕ → Msg → Bool → ProbComp Bool

namespace PlainSenderOT

variable {Msg : Type}

/-- State of a compiled `PlainSenderOT` protocol. -/
structure State (Msg : Type) : Type where
  /-- Message posted by sender `0`, if any. -/
  senderMsg : Option Msg := none
  /-- Choice bit submitted by receiver `1`, if any. -/
  receiverChoice : Option Bool := none
  /-- Output recovered by receiver `1`, if delivered. -/
  receiverOut : Option Bool := none
  deriving DecidableEq, Repr

/-- Honest completeness probability of `scheme` for choice bit `b` over uniform `(m₀, m₁)` at
security parameter `κ`. -/
@[expose] noncomputable def acceptGame (scheme : PlainSenderOT Msg) (κ : ℕ) (b : Bool) : Game :=
  ProbComp.eval do
    let r₀ ← ProbComp.unifFin 1
    let r₁ ← ProbComp.unifFin 1
    let m₀ := decide (r₀.val = 1)
    let m₁ := decide (r₁.val = 1)
    let c ← scheme.send κ m₀ m₁
    let res ← scheme.recv κ c b
    return decide (res = if b then m₁ else m₀)

/-- Probability that an honest receiver recovers `m_b` on uniform `(m₀, m₁)`. -/
@[expose] noncomputable def acceptProb (scheme : PlainSenderOT Msg) (κ : ℕ) (b : Bool) : ℝ≥0 :=
  Game.succProbability (scheme.acceptGame κ b)

/-- Polynomial call budgets `pS` and `pR` for `scheme.send` and `scheme.recv`. -/
structure IsPolyBounded (scheme : PlainSenderOT Msg) (pS pR : Polynomial ℕ) : Prop where
  /-- Every sender call at security parameter `κ` makes at most `pS.eval κ` calls. -/
  send : ∀ κ m₀ m₁, (scheme.send κ m₀ m₁).IsQueryBounded (pS.eval κ)
  /-- Every receiver recovery at security parameter `κ` makes at most `pR.eval κ` calls. -/
  recv : ∀ κ c b, (scheme.recv κ c b).IsQueryBounded (pR.eval κ)

/-- Compile a `PlainSenderOT` scheme into a two-party UC `Protocol` in the plain model (matching
`OTInput Bool` / `OTOutput Bool`): sender `0` computes `c ← scheme.send κ m₀ m₁` once; receiver `1`
records `b` once; `deliverMsg c` forwards `c` to receiver `1` (matching `senderMsg` when `0 ∉ C`, or
any `c` when `0 ∈ C`) and runs `scheme.recv κ c b`. -/
@[expose] def toProtocol [DecidableEq Msg] (scheme : PlainSenderOT Msg) :
    Protocol 2 (OTInput Bool) (OTOutput Bool) (PlainOTNetQ Msg) (PlainOTNetR Msg) := fun κ C => {
  State := PlainSenderOT.State Msg
  init := pure {}
  handle q s :=
    match q with
    | .inl (i, x) =>
      if i = 0 then
        if (0 : Fin 2) ∈ C then pure (none, s)
        else match x, s.senderMsg with
          | .send msgs, none =>
            ProbOracleComp.sample (scheme.send κ msgs.m₀ msgs.m₁) >>= fun c =>
              pure (none, { s with senderMsg := some c })
          | _, _ => pure (none, s)
      else
        if (1 : Fin 2) ∈ C then pure (none, s)
        else match x with
          | .choose b =>
            if s.receiverChoice.isNone then pure (none, { s with receiverChoice := some b })
            else pure (none, s)
          | .query => pure (s.receiverOut.map .delivered, s)
          | _ => pure (none, s)
    | .inr .readMsg => pure (.msg s.senderMsg, s)
    | .inr (.deliverMsg c) =>
      match s.receiverChoice, s.receiverOut with
      | some b, none =>
        if (0 : Fin 2) ∈ C || s.senderMsg = some c then
          ProbOracleComp.sample (scheme.recv κ c b) >>= fun res =>
            pure (.ack, { s with receiverOut := some res })
        else
          pure (.ack, s)
      | _, _ => pure (.ack, s) }

/-- If `scheme` has polynomial call budgets `pS` and `pR`, then `scheme.toProtocol` has polynomial
call budget `pS + pR`. -/
theorem toProtocol_polyBounded [DecidableEq Msg] {scheme : PlainSenderOT Msg}
    {pS pR : Polynomial ℕ} (h : scheme.IsPolyBounded pS pR) :
    scheme.toProtocol.PolyBounded (pS + pR) := fun κ C => by
  rw [Polynomial.eval_add]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | netQ
  · have h00 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
    fin_cases i
    · by_cases h0 : (0 : Fin 2) ∈ C <;> [skip; cases x <;> rcases s with ⟨_ | c, rCh, rOut⟩] <;>
        simp only [toProtocol, StateT.run, h00, h0, ↓reduceIte] <;>
        first
        | exact (Machine.isQueryBounded_sample (h.send κ _ _)).bind_pure.mono (by omega)
        | exact OracleComp.IsCostBounded.pure _ _
    · by_cases h1 : (1 : Fin 2) ∈ C <;> [skip; cases x] <;>
        simp only [toProtocol, StateT.run, h10, h1, ↓reduceIte] <;>
        (try split_ifs) <;> exact OracleComp.IsCostBounded.pure _ _
  · cases netQ with
    | readMsg => exact OracleComp.IsCostBounded.pure _ _
    | deliverMsg c =>
      rcases s with ⟨sMsg, _ | b, _ | out⟩ <;>
        simp only [toProtocol, StateT.run] <;>
        (try split_ifs) <;>
        first
        | exact (Machine.isQueryBounded_sample (h.recv κ c b)).bind_pure.mono (by omega)
        | exact OracleComp.IsCostBounded.pure _ _

end PlainSenderOT

/-- Corrupted-receiver extraction environment (`C = {1}`) for a one-message plain-model OT scheme:
samples uniform `(m₀, m₁)`, sends `⟨m₀, m₁⟩` to honest sender `0`, reads the network message `c`,
runs `scheme.recv` locally on both `false` and `true`, and checks whether both bits were recovered.
-/
@[expose] def corruptOTReceiverEnv {Msg : Type} (scheme : PlainSenderOT Msg) :
    Environment 2 (OTInput Bool) (OTOutput Bool)
      (RoutedNetQ 2 (OTInput Bool) (PlainOTNetQ Msg))
      (RoutedNetR (OTOutput Bool) (PlainOTNetR Msg)) := fun κ _ => do
  let r₀ ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let r₁ ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let m₀ := decide (r₀.val = 1)
  let m₁ := decide (r₁.val = 1)
  let _ ← ProbOracleComp.query
    (spec := execSpec 2 (OTInput Bool) (OTOutput Bool) _ _) (Sum.inl (0, .send ⟨m₀, m₁⟩))
  let netR ← ProbOracleComp.query
    (spec := execSpec 2 (OTInput Bool) (OTOutput Bool) _ _) (Sum.inr (.inr .readMsg))
  match netR with
  | .inr (.msg (some c)) =>
    let g₀ ← ProbOracleComp.sample (scheme.recv κ c false)
    let g₁ ← ProbOracleComp.sample (scheme.recv κ c true)
    return decide (g₀ = m₀ ∧ g₁ = m₁)
  | _ => return false

/-- If `scheme.recv` has polynomial call budget `pR`, then `corruptOTReceiverEnv scheme` has
polynomial call budget `2 * pR + 4`. -/
theorem corruptOTReceiverEnv_polyBounded {Msg : Type} {scheme : PlainSenderOT Msg}
    {pR : Polynomial ℕ} (hR : ∀ κ c b, (scheme.recv κ c b).IsQueryBounded (pR.eval κ)) :
    (corruptOTReceiverEnv scheme).PolyBounded (2 * pR + 4) := fun κ _ => by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, corruptOTReceiverEnv]
  rw [show 2 * pR.eval κ + 4 = 1 + (1 + (1 + (1 + (pR.eval κ + pR.eval κ)))) by omega]
  refine (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun netR => ?_
  rcases netR with _ | ⟨(_ | c) | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ _
  refine (Machine.isQueryBounded_sample (hR κ c false)).bind fun _ => ?_
  exact (Machine.isQueryBounded_sample (hR κ c true)).bind_pure

/-- In the real execution with `C = {1}` and `dummyAdversary`, `corruptOTReceiverEnv scheme`
recovers both `m₀` and `m₁` with probability at least `acceptProb false + acceptProb true - 1`. -/
theorem acceptProb_add_sub_one_le_exec_real_corruptOTReceiverEnv {Msg : Type} [DecidableEq Msg]
    (scheme : PlainSenderOT Msg) (κ : ℕ) (z : List Bool) :
    (scheme.acceptProb κ false : ℝ) + scheme.acceptProb κ true - 1 ≤
      Game.succProbability (exec scheme.toProtocol (dummyAdversary 2 _ _) {1}
        (corruptOTReceiverEnv scheme) κ z).eval := by
  let P : PMF (Bool × Bool × Bool × Bool) :=
    (do
      let r₀ ← ProbComp.unifFin 1
      let r₁ ← ProbComp.unifFin 1
      let m₀ := decide (r₀.val = 1)
      let m₁ := decide (r₁.val = 1)
      let c ← scheme.send κ m₀ m₁
      let g₀ ← scheme.recv κ c false
      let g₁ ← scheme.recv κ c true
      return (m₀, m₁, g₀, g₁)).eval
  have hreal :
      (exec scheme.toProtocol (dummyAdversary 2 _ _) {1}
        (corruptOTReceiverEnv scheme) κ z).eval =
      P.map (fun (m₀, m₁, g₀, g₁) => decide (g₀ = m₀ ∧ g₁ = m₁)) := by
    let F := corruptRouter ({1} : Finset (Fin 2)) (scheme.toProtocol κ {1})
    have hinit : F.init = pure ({} : PlainSenderOT.State Msg) := rfl
    have hsend (m₀ m₁ : Bool) : (F.handle (.inl (0, .send ⟨m₀, m₁⟩))).run
        ({} : PlainSenderOT.State Msg) =
        (fun c => (none, ({ senderMsg := some c } : PlainSenderOT.State Msg))) <$>
          ProbOracleComp.sample (scheme.send κ m₀ m₁) := by
      simp [F, corruptRouter, PlainSenderOT.toProtocol, StateT.run, bind_pure_comp]
    have hread (c : Msg) : (F.handle (.inr (.inr .readMsg))).run
        ({ senderMsg := some c } : PlainSenderOT.State Msg) =
        pure (.inr (.msg (some c)), ({ senderMsg := some c } : PlainSenderOT.State Msg)) := rfl
    dsimp only [F] at hinit hsend hread
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    uc_norm [corruptOTReceiverEnv, P, hinit, hsend, hread]
  have hacc : ∀ b : Bool, scheme.acceptGame κ b =
      P.map (fun (m₀, m₁, g₀, g₁) => if b then decide (g₁ = m₁) else decide (g₀ = m₀)) := by
    intro b
    simp only [PlainSenderOT.acceptGame, P, pmf_norm]
    cases b <;> pmf_swap
  have hsucc (h : Bool × Bool × Bool × Bool → Bool) :
      (Game.succProbability (P.map h) : ℝ) = ∑ x, if h x then (P x).toReal else 0 := by
    rw [Game.coe_succProbability, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ => by split_ifs <;> simp [P.apply_ne_top]]
    exact Finset.sum_congr rfl fun x _ => by cases h x <;> simp
  rw [hreal, PlainSenderOT.acceptProb, PlainSenderOT.acceptProb, hacc false, hacc true,
    hsucc, hsucc, hsucc, ← Probability.PMF.sum_toReal P,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ⟨m₀, m₁, g₀, g₁⟩ _ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.decide_and]
  cases decide (g₀ = m₀) <;> cases decide (g₁ = m₁) <;> simp [ENNReal.toReal_nonneg]

private noncomputable def coinBoolPMF : PMF Bool :=
  (ProbComp.unifFin 1).eval.map (fun r => decide (r.val = 1))

private theorem coinBoolPMF_apply (b : Bool) : coinBoolPMF b = (1 / 2 : ℝ≥0∞) := by
  simp only [coinBoolPMF, ProbComp.eval_unifFin, PMF.map_apply,
    Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [tsum_fintype, Fin.sum_univ_two]
  cases b <;> norm_num

private theorem coinBoolPMF_eq_uniform : coinBoolPMF = Probability.PMF.uniformOfFintype Bool := by
  ext b
  simp [coinBoolPMF_apply, Probability.PMF.uniformOfFintype_apply]

/-- Match an OT guess `(g₀, g₁)` against the uniform bit pair `(m₀, m₁)`. -/
@[expose] def otGuessMatch (m₀ m₁ : Bool) : Option (Bool × Bool) → Bool
  | some (g₀, g₁) => decide (g₀ = m₀ ∧ g₁ = m₁)
  | none => false

/-- Guessing game for two uniform secret bits `(m₀, m₁)` passed to `run` and post-processed by
`evalRes`. -/
@[expose] noncomputable def otGuessGame {α : Type}
    (run : Bool → Bool → PMF α) (evalRes : α → ProbComp (Option (Bool × Bool))) : Game :=
  (Probability.PMF.uniformOfFintype Bool).bind fun m₀ =>
    (Probability.PMF.uniformOfFintype Bool).bind fun m₁ =>
      (run m₀ m₁).bind fun a =>
        (evalRes a).eval.bind fun res =>
          PMF.pure (otGuessMatch m₀ m₁ res)

/-- Guarded `≤ (1 / 2) * Pr[gd = true]` bound when a view depends only on the selected branch
`if b then m₁ else m₀` of two uniform secret bits `(m₀, m₁)`. -/
theorem succProb_otGuessGame_guard_of_select {α : Type} (b : Bool) (view : Bool → PMF α)
    (gd : α → Bool) (evalRes : α → ProbComp (Option (Bool × Bool))) :
    ((Probability.PMF.uniformOfFintype Bool).bind fun m₀ =>
      (Probability.PMF.uniformOfFintype Bool).bind fun m₁ =>
        (view (if b then m₁ else m₀)).bind fun a =>
          (evalRes a).eval.bind fun res =>
            PMF.pure (gd a && otGuessMatch m₀ m₁ res)) true ≤
      (1 / 2 : ℝ≥0∞) *
        ((Probability.PMF.uniformOfFintype Bool).bind fun m₀ =>
          (Probability.PMF.uniformOfFintype Bool).bind fun m₁ =>
            (view (if b then m₁ else m₀)).map gd) true := by
  have hstep (matchFn : Bool → Bool → Option (Bool × Bool) → Bool)
      (hbound : ∀ s res,
        ((Probability.PMF.uniformOfFintype Bool).bind fun u => PMF.pure (matchFn s u res)) true ≤
          (1 / 2 : ℝ≥0∞)) :
      ((Probability.PMF.uniformOfFintype Bool).bind fun s =>
        (Probability.PMF.uniformOfFintype Bool).bind fun u =>
          (view s).bind fun a =>
            (evalRes a).eval.bind fun res =>
              PMF.pure (gd a && matchFn s u res)) true ≤
        (1 / 2 : ℝ≥0∞) *
          ((Probability.PMF.uniformOfFintype Bool).bind fun s =>
            (Probability.PMF.uniformOfFintype Bool).bind fun u => (view s).map gd) true := by
    have hinner (s : Bool) (a : α) :
        ((Probability.PMF.uniformOfFintype Bool).bind fun u =>
          (evalRes a).eval.bind fun res => PMF.pure (gd a && matchFn s u res)) true ≤
          (1 / 2 : ℝ≥0∞) * (if gd a then 1 else 0) := by
      cases hgd : gd a
      · simp
      · rw [PMF.bind_comm (Probability.PMF.uniformOfFintype Bool), PMF.bind_apply]
        refine (tsum_le_tsum fun res => mul_le_mul_of_nonneg_left (hbound s res) bot_le).trans_eq
          ?_
        simp only [↓reduceIte, mul_one, ENNReal.tsum_mul_right, (evalRes a).eval.tsum_coe,
          one_mul]
    have hview (s : Bool) :
        ((Probability.PMF.uniformOfFintype Bool).bind fun u =>
          (view s).bind fun a =>
            (evalRes a).eval.bind fun res => PMF.pure (gd a && matchFn s u res)) true ≤
          (1 / 2 : ℝ≥0∞) * ((view s).map gd) true := by
      rw [PMF.bind_comm (Probability.PMF.uniformOfFintype Bool) (view s), PMF.bind_apply, PMF.map,
        PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun a => ?_
      rw [← mul_assoc, mul_comm (1 / 2 : ℝ≥0∞) ((view s) a), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hinner s a).trans_eq ?_) bot_le
      cases hgd : gd a <;> simp [hgd, PMF.pure_apply]
    have hrhs :
        ((Probability.PMF.uniformOfFintype Bool).bind fun s =>
          (Probability.PMF.uniformOfFintype Bool).bind fun u => (view s).map gd) =
        ((Probability.PMF.uniformOfFintype Bool).bind fun s => (view s).map gd) := by
      simp only [PMF.bind_const]
    rw [hrhs, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun s => ?_
    rw [← mul_assoc, mul_comm (1 / 2 : ℝ≥0∞), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hview s) bot_le
  cases b
  · refine hstep otGuessMatch fun s res => ?_
    rw [PMF.bind_apply, tsum_bool]
    rcases res with _ | ⟨g₀, g₁⟩
    · simp [otGuessMatch]
    · cases h1 : decide (g₀ = s) <;> cases g₁ <;>
        simp [otGuessMatch, Probability.PMF.uniformOfFintype_apply, PMF.pure_apply, h1]
  · rw [PMF.bind_comm (Probability.PMF.uniformOfFintype Bool)
      (Probability.PMF.uniformOfFintype Bool)]
    conv_rhs => rw [PMF.bind_comm (Probability.PMF.uniformOfFintype Bool)
      (Probability.PMF.uniformOfFintype Bool)]
    refine hstep (fun s u => otGuessMatch u s) fun s res => ?_
    rw [PMF.bind_apply, tsum_bool]
    rcases res with _ | ⟨g₀, g₁⟩
    · simp [otGuessMatch]
    · cases g₀ <;> cases h2 : decide (g₁ = s) <;>
        simp [otGuessMatch, Probability.PMF.uniformOfFintype_apply, PMF.pure_apply, h2]

private theorem succProb_otGuessGame_of_select {α : Type} (b : Bool) (view : Bool → PMF α)
    (evalRes : α → ProbComp (Option (Bool × Bool))) :
    Game.succProbability (otGuessGame (fun m₀ m₁ => view (if b then m₁ else m₀)) evalRes) ≤
      (1 / 2 : ℝ≥0) := by
  have hle := succProb_otGuessGame_guard_of_select b view (fun _ => true) evalRes
  have hmap (x : Bool) : ((view x).map fun _ => true) true = 1 := by
    simp [PMF.map_apply, (view x).tsum_coe]
  have hone :
      ((Probability.PMF.uniformOfFintype Bool).bind fun m₀ =>
        (Probability.PMF.uniformOfFintype Bool).bind fun m₁ =>
          (view (if b then m₁ else m₀)).map fun _ => true) true = 1 := by
    simp only [PMF.bind_apply, tsum_bool, hmap, Probability.PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, mul_one]
    rw [ENNReal.inv_two_add_inv_two, mul_one, ENNReal.inv_two_add_inv_two]
  rw [hone, mul_one] at hle
  ennreal_to_nnreal [Game.succProbability, otGuessGame] using hle

/-- Every pre-choice network query against `corruptRouter {1} ((fot M).toProtocol κ {1})`
either steps identically across all pairs `(encode m₀, encode m₁)` or chooses receiver bit `b`.
-/
theorem fot_preChoice_step {M : Type} (κ : ℕ) (encode : Bool → M) (ab : Bool)
    (q : RoutedNetQ 2 (OTInput M) OTBackdoor) :
    (∃ (rep : RoutedNetR (OTOutput M) OTBackdoorReply) (ab' : Bool),
      ∀ m₀ m₁ : Bool,
        ((corruptRouter ({1} : Finset (Fin 2)) ((fot M).toProtocol κ {1})).handle (.inr q)).run
            (⟨some ⟨encode m₀, encode m₁⟩, none, false, ab⟩ : OTState M) =
          pure (rep, (⟨some ⟨encode m₀, encode m₁⟩, none, false, ab'⟩ : OTState M))) ∨
    ∃ b : Bool, q = .inl (1, .choose b) := by
  rcases q with ⟨i, x⟩ | bq
  · rcases i with ⟨_ | _ | _, hi⟩
    · exact Or.inl ⟨.inl none, ab, fun _ _ => rfl⟩
    · cases x with
      | send _ => exact Or.inl ⟨.inl none, ab, fun _ _ => rfl⟩
      | query =>
        exact Or.inl ⟨.inl (if ab then some .aborted else none), ab,
          fun _ _ => by cases ab <;> rfl⟩
      | choose b => exact Or.inr ⟨b, rfl⟩
    · omega
  · cases bq
    · exact Or.inl ⟨.inr (.status ⟨true, false, false, ab⟩), ab, fun _ _ => rfl⟩
    · exact Or.inl ⟨.inr .ack, ab, fun _ _ => rfl⟩
    · exact Or.inl ⟨.inr .ack, true, fun _ _ => rfl⟩

/-- **Pre-choice OT guessing bound:** starting from `senderMsgs = some ⟨encode m₀, encode m₁⟩`
with `receiverChoice = none` and `delivered = false`, any `netSpec` program followed by
post-processing `evalRes` guesses `(m₀, m₁)` with probability at most `1 / 2`. -/
theorem succProb_preChoice_fot {M α : Type} (κ : ℕ) (encode : Bool → M) (ab : Bool)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput M) OTBackdoor)
        (RoutedNetR (OTOutput M) OTBackdoorReply)) α)
    (evalRes : α → ProbComp (Option (Bool × Bool))) :
    Game.succProbability (otGuessGame
      (fun m₀ m₁ => (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({1} : Finset (Fin 2)) ((fot M).toProtocol κ {1})).runFrom
          (liftNet prog)
          ({ senderMsgs := some ⟨encode m₀, encode m₁⟩, receiverChoice := none,
             delivered := false, aborted := ab } : OTState M))).eval)
      evalRes) ≤ (1 / 2 : ℝ≥0) := by
  let R := netSpec (RoutedNetQ 2 (OTInput M) OTBackdoor) (RoutedNetR (OTOutput M) OTBackdoorReply)
  let F := corruptRouter ({1} : Finset (Fin 2)) ((fot M).toProtocol κ {1})
  let mkS (m₀ m₁ ab : Bool) : F.State :=
    (⟨some ⟨encode m₀, encode m₁⟩, none, false, ab⟩ : OTState M)
  change Game.succProbability (otGuessGame (fun m₀ m₁ => (Prod.fst <$>
    Machine.closeProgram (F.runFrom (liftNet prog) (mkS m₀ m₁ ab))).eval) evalRes) ≤ _
  induction prog using OracleComp.induction generalizing ab with
  | pure a =>
    simpa only [show ∀ m₀ m₁ : Bool,
        (Prod.fst <$> Machine.closeProgram (F.runFrom (liftNet (pure a)) (mkS m₀ m₁ ab))).eval =
          PMF.pure a from fun _ _ => by uc_norm [liftNet]] using
      succProb_otGuessGame_of_select false (fun _ => PMF.pure a) evalRes
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | q
    · have hcoin : ∀ m₀ m₁ : Bool,
          (Prod.fst <$> Machine.closeProgram
            (F.runFrom (liftNet (OracleComp.query (spec := probOracleSpec R) (Sum.inl k) >>= cont))
              (mkS m₀ m₁ ab))).eval =
          (ProbComp.unifFin k).eval.bind fun c =>
            (Prod.fst <$> Machine.closeProgram
              (F.runFrom (liftNet (cont c)) (mkS m₀ m₁ ab))).eval := fun m₀ m₁ => by
        change (Prod.fst <$> Machine.closeProgram
          (F.runFrom (liftNet (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont))
            (mkS m₀ m₁ ab))).eval = _
        uc_norm [liftNet]
      simp_rw [hcoin]
      rw [show otGuessGame (fun m₀ m₁ => (ProbComp.unifFin k).eval.bind fun c =>
            (Prod.fst <$> Machine.closeProgram
              (F.runFrom (liftNet (cont c)) (mkS m₀ m₁ ab))).eval) evalRes =
          (ProbComp.unifFin k).eval.bind fun c => otGuessGame
            (fun m₀ m₁ => (Prod.fst <$> Machine.closeProgram
              (F.runFrom (liftNet (cont c)) (mkS m₀ m₁ ab))).eval) evalRes from by
        simp only [otGuessGame]
        pmf_swap]
      exact Game.succProbability_bind_le_of_support _ _ fun c _ => ih c ab
    · rcases fot_preChoice_step κ encode ab q with ⟨rep, ab', hstep⟩ | ⟨b, hq⟩
      · have hr (m₀ m₁ : Bool) :
            F.runFrom (liftNet (OracleComp.query (spec := probOracleSpec R) (Sum.inr q)))
              (mkS m₀ m₁ ab) = pure (rep, mkS m₀ m₁ ab') := by
          erw [liftNet, Machine.liftRightProgram_query]
          exact (Machine.runFrom_query F (.inr q) (mkS m₀ m₁ ab)).trans (hstep m₀ m₁)
        simpa only [fun m₀ m₁ => runFrom_liftNet_bind_of_pure F cont (hr m₀ m₁)] using ih rep ab'
      · subst hq
        refine le_trans (le_of_eq (congrArg (fun r => Game.succProbability (otGuessGame r evalRes))
          (funext fun m₀ => funext fun m₁ => ?_))) (succProb_otGuessGame_of_select b
            (fun s => (Prod.fst <$> Machine.closeProgram
              ((fotSelectedView (encode s)).runFrom (liftNet (cont (.inl none))) ⟨false, ab⟩)).eval)
            evalRes)
        have hstep : (F.handle (.inr (.inl (1, .choose b)))).run (mkS m₀ m₁ ab) =
            pure (.inl none, (⟨some ⟨encode m₀, encode m₁⟩, some b, false, ab⟩ : OTState M)) := rfl
        change (Prod.fst <$> Machine.closeProgram
          (F.runFrom (liftNet (ProbOracleComp.query (.inl (1, .choose b)) >>= cont))
            (mkS m₀ m₁ ab))).eval = _
        uc_norm [liftNet, hstep]
        dsimp only [F]
        erw [runFrom_fot_corruptReceiver κ ⟨encode m₀, encode m₁⟩ b
          (liftNet (cont (.inl none))) ⟨false, ab⟩]
        uc_norm
        cases b <;> rfl

/-- **Ideal-world corrupted-receiver extraction bound:** against `fot Bool`, every simulator `S₁`
for `C = {1}` succeeds on `corruptOTReceiverEnv scheme` with probability at most `1 / 2`. -/
theorem succProbability_exec_fot_corruptOTReceiverEnv_le_half {Msg : Type}
    (scheme : PlainSenderOT Msg)
    (S₁ : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput Bool) (PlainOTNetQ Msg))
      (RoutedNetR (OTOutput Bool) (PlainOTNetR Msg)))
    (κ : ℕ) (z : List Bool) :
    Game.succProbability (exec (fot Bool).toProtocol S₁ {1}
      (corruptOTReceiverEnv scheme) κ z).eval ≤ (1 / 2 : ℝ≥0) := by
  let F := corruptRouter ({1} : Finset (Fin 2)) ((fot Bool).toProtocol κ {1})
  let sP0 : F.State := ({} : OTState Bool)
  let M := execMachine (fot Bool).toProtocol S₁ κ {1}
  let mkPair (sA : (S₁ κ {1}).State) : M.State := (sA, sP0)
  have hcomp_init : M.init.eval =
      ((S₁ κ {1}).init).eval.bind fun sA => PMF.pure (mkPair sA) := by
    change (do let sP ← F.init; let sA ← (S₁ κ {1}).init; return (sA, sP)).eval = _
    rw [show F.init = pure sP0 from rfl, pure_bind, ProbComp.eval_bind]
    rfl
  rw [exec, Machine.eval_run_eq_bind_closeEval, hcomp_init, PMF.bind_bind]
  simp only [PMF.pure_bind, Machine.closeEval, ← ProbComp.eval_map]
  refine Game.succProbability_bind_le_of_support _ _ fun st₀ _ => ?_
  let evalRes :
      (RoutedNetR (OTOutput Bool) (PlainOTNetR Msg) × (S₁ κ {1}).State) →
        ProbComp (Option (Bool × Bool))
    | (.inr (.msg (some c)), _) => do
      let g₀ ← scheme.recv κ c false
      let g₁ ← scheme.recv κ c true
      return some (g₀, g₁)
    | _ => pure none
  refine le_trans (le_of_eq (congrArg Game.succProbability ?_))
    (succProb_preChoice_fot κ _root_.id false (((S₁ κ {1}).handle (.inr .readMsg)).run st₀)
      evalRes)
  let mkS (m₀ m₁ : Bool) : F.State := (⟨some ⟨m₀, m₁⟩, none, false, false⟩ : OTState Bool)
  have hsend (m₀ m₁ : Bool) : (M.handle (.inl (0, .send ⟨m₀, m₁⟩))).run (mkPair st₀) =
      pure (none, (st₀, mkS m₀ m₁)) := rfl
  change (Prod.fst <$> Machine.closeProgram
    (M.runFrom (corruptOTReceiverEnv scheme κ z) (mkPair st₀))).eval =
    otGuessGame (fun m₀ m₁ => (Prod.fst <$> Machine.closeProgram
      (F.runFrom (liftNet (((S₁ κ {1}).handle (.inr .readMsg)).run st₀))
        (mkS m₀ m₁))).eval) evalRes
  uc_norm [corruptOTReceiverEnv, otGuessGame, coinBoolPMF_eq_uniform.symm, coinBoolPMF, hsend]
  refine congrArg (PMF.bind _) (funext fun r₀ => congrArg (PMF.bind _) (funext fun r₁ => ?_))
  dsimp only [M]
  erw [execMachine_handle_inr (fot Bool).toProtocol S₁ κ {1} (.inr .readMsg)
    (st₀, mkS (decide (r₀.val = 1)) (decide (r₁.val = 1)))]
  uc_norm
  refine congrArg (PMF.bind _) (funext fun ⟨⟨netR, stA'⟩, sP'⟩ => ?_)
  rcases netR with _ | ⟨(_ | c) | _⟩ <;> uc_norm [evalRes, otGuessMatch]

private theorem acceptProb_sub_three_halves_le_advantage_corruptOTReceiverEnv {Msg : Type}
    [DecidableEq Msg] (scheme : PlainSenderOT Msg)
    (S : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput Bool) (PlainOTNetQ Msg))
      (RoutedNetR (OTOutput Bool) (PlainOTNetR Msg)))
    (κ : ℕ) (z : List Bool) :
    (scheme.acceptProb κ false : ℝ) + scheme.acceptProb κ true - 3 / 2 ≤
      advantage scheme.toProtocol (fot Bool).toProtocol (dummyAdversary 2 _ _) S {1}
        (corruptOTReceiverEnv scheme) κ z := by
  have hideal_ub : (Game.succProbability (exec (fot Bool).toProtocol S {1}
      (corruptOTReceiverEnv scheme) κ z).eval : ℝ) ≤ 1 / 2 := by
    simpa using NNReal.coe_le_coe.mpr
      (succProbability_exec_fot_corruptOTReceiverEnv_le_half scheme S κ z)
  rw [advantage]
  linarith [Game.sub_le_coe_advantage_of_le
    (acceptProb_add_sub_one_le_exec_real_corruptOTReceiverEnv scheme κ z) hideal_ub]

/-- **Concrete Impossibility of One-Message Plain-Model OT:** if `scheme.recv` has polynomial call
budget `pR` and at security parameter `κ` the error bound `ε` satisfies
`ε 1 (2 * pR + 4) κ + 3 / 2 < scheme.acceptProb κ false + scheme.acceptProb κ true`, then
`scheme.toProtocol` does not UC-realize `fot Bool` within `(g, ε)`. -/
theorem not_realizesWithin_fot_of_plainSenderOT {Msg : Type} [DecidableEq Msg]
    {scheme : PlainSenderOT Msg}
    {pR : Polynomial ℕ} (hR : ∀ κ c b, (scheme.recv κ c b).IsQueryBounded (pR.eval κ))
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : (ε 1 (2 * pR + 4) κ : ℝ) + 3 / 2 <
      scheme.acceptProb κ false + scheme.acceptProb κ true) :
    ¬ RealizesWithin scheme.toProtocol (fot Bool) g ε := by
  intro hreal
  obtain ⟨S, _, _, _, hadv⟩ := hreal _ _ (dummyAdversary 2 _ _) 1 (dummyAdversary_polyBounded 2 _ _)
  have h1 := NNReal.coe_le_coe.mpr
    (hadv {1} (corruptOTReceiverEnv scheme) (2 * pR + 4) (corruptOTReceiverEnv_polyBounded hR) κ [])
  have hlb := acceptProb_sub_three_halves_le_advantage_corruptOTReceiverEnv scheme S κ []
  linarith

/-- **Impossibility of One-Message Plain-Model OT (`UC.Realizes`):** no one-message
sender-to-receiver plain-model OT scheme with polynomial-call-bounded recovery whose honest
acceptance probabilities eventually sum to at least `3 / 2 + c` (for `c > 0`) UC-realizes
`fot Bool`. -/
theorem not_realizes_fot_of_plainSenderOT {Msg : Type} [DecidableEq Msg]
    {scheme : PlainSenderOT Msg}
    {pR : Polynomial ℕ} (hR : ∀ κ c b, (scheme.recv κ c b).IsQueryBounded (pR.eval κ))
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      (3 / 2 : ℝ) + c ≤ scheme.acceptProb κ false + scheme.acceptProb κ true) :
    ¬ Realizes scheme.toProtocol (fot Bool) := by
  intro hreal
  obtain ⟨S, _, _, hν⟩ := hreal _ _ (dummyAdversary 2 _ _) 1 (dummyAdversary_polyBounded 2 _ _)
  obtain ⟨ν, hν_neg, hadv⟩ := hν (2 * pR + 4)
  have hbound : ∀ᶠ κ in Filter.atTop, c ≤ ν κ := by
    filter_upwards [hcomplete] with κ hcomp
    have h1 := NNReal.coe_le_coe.mpr
      (hadv {1} (corruptOTReceiverEnv scheme) (corruptOTReceiverEnv_polyBounded hR) κ [])
    have hlb := acceptProb_sub_three_halves_le_advantage_corruptOTReceiverEnv scheme S κ []
    exact NNReal.coe_le_coe.mp (by linarith)
  exact not_negligible_const (ne_of_gt hc) (negligible_of_eventually_le hν_neg hbound)

end Cslib.Crypto.Protocols.UC
