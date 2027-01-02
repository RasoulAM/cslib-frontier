/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwineConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal Multi-Round Reactive Secure Function Evaluation with Abort

Original library construction (no cited external theorem; intermediate step toward `#1212`, `#5285`,
and `#10521`) defining the `n`-party ideal functionality `fReactiveSFE n cfg F` for multi-round
reactive stateful deterministic secure function evaluation with malicious abort, together with its
Boolean circuit-family specialization `fReactiveSFECircuitFamily`, `κ`-independent binary word
ports, exact execution agreement when a circuit family computes `F`, uniform strict-PPT
certificates, and reachable reply-length caps.

At security parameter `κ`, `cfg : ReactiveSFEParams` fixes `R := cfg.maxRounds κ` rounds, hidden
state width `cfg.wState κ` (initialized to `0^{wState κ}`), per-party input width `cfg.wIn κ`, and
per-party output width `cfg.wOut κ`. In round `r < R`, the transition `F (κ, st_r ‖ x₀ ‖ ⋯ ‖ xₙ₋₁)`
yields `st_{r+1}` in its first `wState κ` bits (kept hidden inside the functionality) and party
`i`'s output in bits `[wState κ + i * wOut κ, wState κ + (i + 1) * wOut κ)`, padded with `false`
past the end of `F`'s output (matching `fsfePolyTime`).

## Functionality box (textbook style)

```text
+----------------------------------------------------------------------------------+
| Ideal Functionality fReactiveSFE n cfg F                                         |
| Parties: i : Fin n. Static Cset routed externally via corruptRouter Cset.        |
| Init:    secParam := kappa, inputs := [], delivered := [], aborted := false,     |
|          canAbort := decide Cset.Nonempty.                                       |
+----------------------------------------------------------------------------------+
| Party i -- ReactiveSFEInput:                                                     |
|   input r val: if r < maxRounds kappa && val.length = wIn kappa &&               |
|                  inputs.lookup (r, i) = none, prepend ((r, i), val). Return none.|
|   query r:     if r >= maxRounds kappa, return none.                             |
|                else if (r, i) in delivered:                                      |
|                  if all t <= r and all j submitted, return some (.output y_{r,i})|
|                  else return none;                                               |
|                else if aborted, return some .aborted; else return none.          |
| Backdoor -- ReactiveSFEBackdoor n:                                               |
|   query r:     return .status (submitted, delivered, aborted) for round r        |
|                (all-false submitted/delivered if r >= maxRounds kappa).          |
|   deliver r i: if r < maxRounds kappa && !aborted && all t <= r, all j submitted,|
|                  prepend (r, i) to delivered. Return .ack.                       |
|   abort:       if canAbort, set aborted := true. Return .ack.                    |
+----------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model boundary and design notes

* **Corruption-gated abort (stronger than `fsfe`).** Matching `fAuthGMW`, backdoor `.abort` is
  enabled only when `Cset` is nonempty; when `Cset = ∅`, `.abort` is a no-op (unlike `fsfe`, where
  `.abort` is unconditional). Already-delivered round outputs persist after a later abort.
* **Round-prefix gating and pipelined submission.** Inputs are write-once per `(round, party)` with
  non-locking rejection of wrong-length inputs and out-of-range rounds `r ≥ maxRounds κ`. A party
  may wait for round `r - 1`'s output before adaptively submitting round `r` (or submit ahead of
  delivery); `deliver r i` requires every party to have submitted in every round `t ≤ r`, so no
  round-`r` output is released before all earlier and current inputs are locked. Out-of-range
  `query r` (`r ≥ maxRounds κ`) returns `none` even after abort.
* **Recomputation on `query`, binary `maxRounds`, and additive state growth.** `ReactiveSFEState`
  stores only the association lists `inputs` and `delivered` (never cached hidden states or
  outputs), so `IdealFunctionality.PPTCertificate`'s additive growth depends solely on the request
  word (not on `s.secParam`). For `n ≥ 1`, `s.prefixSubmitted r = true` forces `r < s.inputs.length`
  because party `0` has a distinct recorded entry in every round `t ≤ r`. Hence both
  `prefixSubmitted` and the delivered-`query` fold of `F` (via
  `ComputableInPolyTime.foldlWith_inv` with constant accumulator length `wState s.secParam`) run in
  time polynomial in `|enc s|` and `|enc q|` even when `cfg.maxRounds` is only binary-output
  polynomial-time computable (`encUnary → encNat`, matching `cfg.wIn` and admitting e.g.
  `maxRounds κ = 2 ^ κ`).
* **Scope.** Deterministic transitions, fixed constant party count `n` (`[NeZero n]` for word ports,
  strict PPT, and reply caps; all `n : ℕ` for definitions and execution equivalence), single
  session, static corruption, pull-based word-port UC model; no equivalence with interactive Turing
  machine UC [Canetti2020] is claimed. `fReactiveSFE` does not include randomized transitions or
  growing `n(κ)`. Only the ideal functionality is defined and certified here; the round-strided
  layout and `fAuthGMWWord`-hybrid protocol live in `ReactiveSFE.Layout` and `ReactiveSFE.Hybrid`,
  while simulation, UC realization, and OT-hybrid composition remain separate steps under `#1212`,
  `#5285`, and `#10521`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ReactiveSFEParams`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFECircuitFamily`: round/width schedules and transition-circuit
  family type.
* `Cslib.Crypto.Protocols.UC.ReactiveSFEInput`, `Cslib.Crypto.Protocols.UC.ReactiveSFEBackdoor`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEState`: party-port, backdoor, and state types.
* `Cslib.Crypto.Protocols.UC.reactiveSFENextState`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEStateAt`, `Cslib.Crypto.Protocols.UC.reactiveSFEEvalAt`:
  single-step hidden-state update, iterated hidden state, and per-party round output.
* `Cslib.Crypto.Protocols.UC.ReactiveSFEState.roundInputs`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEState.roundSubmitted`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEState.prefixSubmitted`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEState.roundStatus`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEState.onInput`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEState.onBackdoor`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEState.Valid`: state helpers, transitions, and reachable
  validity invariant.
* `Cslib.Crypto.Protocols.UC.encReactiveSFEState`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEStateDecoder`: framed binary codec for
  `ReactiveSFEState (m + 1)`.
* `Cslib.Crypto.Protocols.UC.fReactiveSFE`,
  `Cslib.Crypto.Protocols.UC.fReactiveSFECircuitFamily`: ideal reactive SFE functionality and its
  circuit-family specialization.
* `Cslib.Crypto.Protocols.UC.reactiveSFEInputEquiv`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEBackdoorEquiv`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEInputPort`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEPartyPort`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEBackPort`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEIdealQ`, `Cslib.Crypto.Protocols.UC.ReactiveSFEIdealR`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEIdealNetPort`: `κ`-independent binary word ports reusing
  `SFEOutput`, `SFEBackdoorReply`, and `sfeBackPort`'s reply codec.

## Main results

* `Cslib.Crypto.Protocols.UC.reactiveSFEEvalAt_congr`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEState.Valid.onInput`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEState.Valid.onBackdoor`: prefix-congruence and
  validity-preservation theorems (paired with interface lemmas `length_reactiveSFEStateAt`,
  `length_reactiveSFEEvalAt`, and `ReactiveSFEState.prefixSubmitted_eq_true`).
* `Cslib.Crypto.Protocols.UC.fReactiveSFE_polyBounded`: zero oracle-call budget.
* `Cslib.Crypto.Protocols.UC.eval_exec_fReactiveSFECircuitFamily_eq_fReactiveSFE`: exact execution
  equality when `C κ` computes the padded output bits of `F (κ, ·)`.
* `Cslib.Crypto.Protocols.UC.computable_reactiveSFE_wOut_of_code`,
  `Cslib.Crypto.Protocols.UC.fReactiveSFE_isPPT`,
  `Cslib.Crypto.Protocols.UC.fReactiveSFECircuitFamily_isPPT`,
  `Cslib.Crypto.Protocols.UC.fReactiveSFE_replyCap`: derived output-width computability, uniform
  strict-PPT certificates (with binary-output `maxRounds` and `wIn`), and reachable
  `Computational.ReplyCap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC execution and
  emulation framework context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): single-shot ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.5 (pp. 708-740; specifically Sections 7.5.3-7.5.4,
  pp. 708-728, for the malicious model with abort via the GMW zero-knowledge compiler) treat
  malicious multi-party security (this ideal reactive SFE target supports committed
  authenticated-share evaluation rather than the zero-knowledge compiler).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

/-! ### Parameters, message types, and stateful transition semantics -/

/-- Round-count and bit-width schedules of a reactive `n`-party SFE instance, indexed by the
security parameter `κ`. -/
structure ReactiveSFEParams : Type where
  /-- Number of reactive rounds `R(κ)` (valid round indices are `r < maxRounds κ`). -/
  maxRounds : ℕ → ℕ
  /-- Bit width of the hidden state carried between consecutive rounds. -/
  wState : ℕ → ℕ
  /-- Per-party, per-round input bit width. -/
  wIn : ℕ → ℕ
  /-- Per-party, per-round output bit width. -/
  wOut : ℕ → ℕ

/-- A `κ`-indexed family of De Morgan Boolean transition circuits mapping
`(state, x₀, …, xₙ₋₁)` to `(nextState, y₀, …, yₙ₋₁)`. -/
abbrev ReactiveSFECircuitFamily (n : ℕ) (cfg : ReactiveSFEParams) : Type :=
  (κ : ℕ) →
    Circuit Boolean.signature (cfg.wState κ + n * cfg.wIn κ) (cfg.wState κ + n * cfg.wOut κ)

/-- Party-port inputs of `fReactiveSFE`: submit a round-`round` input or poll a round-`round`
output. -/
inductive ReactiveSFEInput : Type
  | input (round : ℕ) (val : List Bool)
  | query (round : ℕ)
  deriving DecidableEq, Repr

/-- Backdoor queries of `fReactiveSFE`: poll non-leaking status flags for `round`, selectively
deliver `round`'s output to `party`, or trigger a corruption-gated global abort. -/
inductive ReactiveSFEBackdoor (n : ℕ) : Type
  | query (round : ℕ)
  | deliver (round : ℕ) (party : Fin n)
  | abort
  deriving DecidableEq, Repr

/-- Association-list state of `fReactiveSFE`. Hidden transition states are never stored or exposed;
they are deterministically folded from `inputs` on delivered `query` activations. -/
structure ReactiveSFEState (n : ℕ) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ := 0
  /-- Write-once recorded party inputs keyed by `(round, party)`. -/
  inputs : List ((ℕ × Fin n) × List Bool) := []
  /-- Monotone list of released `(round, party)` output pairs. -/
  delivered : List (ℕ × Fin n) := []
  /-- Sticky global abort flag. -/
  aborted : Bool := false
  /-- Whether backdoor `.abort` is enabled (`decide Cset.Nonempty` captured at initialization). -/
  canAbort : Bool := false
  deriving DecidableEq, Repr

/-- Next `wState`-bit hidden state of one transition step `F` on `st ‖ x₀ ‖ ⋯ ‖ xₙ₋₁`, padded with
`false` past the end of `F`'s output. -/
@[expose] def reactiveSFENextState {n : ℕ} (wState : ℕ) (F : List Bool → List Bool)
    (st : List Bool) (x : Fin n → List Bool) : List Bool :=
  let raw := F (st ++ (List.ofFn x).flatten)
  List.ofFn fun j : Fin wState => raw.getD j.val false

/-- Hidden state entering round `r`, starting from `List.replicate wState false` at round `0` and
applying `reactiveSFENextState` on `xs 0, …, xs (r - 1)`. -/
@[expose] def reactiveSFEStateAt {n : ℕ} (wState : ℕ) (F : List Bool → List Bool)
    (xs : ℕ → Fin n → List Bool) : ℕ → List Bool
  | 0 => List.replicate wState false
  | r + 1 => reactiveSFENextState wState F (reactiveSFEStateAt wState F xs r) (xs r)

/-- Party `i`'s `wOut`-bit output in round `r` under transition `F` and input schedule `xs`, taking
bits `wState + i * wOut + j` (`j < wOut`) of `F (st_r ‖ xs r 0 ‖ ⋯ ‖ xs r (n - 1))`, padded with
`false` past the end of `F`'s output. -/
@[expose] def reactiveSFEEvalAt {n : ℕ} (wState wOut : ℕ) (F : List Bool → List Bool)
    (xs : ℕ → Fin n → List Bool) (r : ℕ) (i : Fin n) : List Bool :=
  let raw := F (reactiveSFEStateAt wState F xs r ++ (List.ofFn (xs r)).flatten)
  List.ofFn fun j : Fin wOut => raw.getD (wState + (i.val * wOut + j.val)) false

/-- Every hidden state produced by `reactiveSFEStateAt` has exact length `wState`. -/
@[simp] theorem length_reactiveSFEStateAt {n : ℕ} (wState : ℕ) (F : List Bool → List Bool)
    (xs : ℕ → Fin n → List Bool) (r : ℕ) :
    (reactiveSFEStateAt wState F xs r).length = wState := by
  cases r <;> simp [reactiveSFEStateAt, reactiveSFENextState]

/-- Every party output produced by `reactiveSFEEvalAt` has exact length `wOut`. -/
@[simp] theorem length_reactiveSFEEvalAt {n : ℕ} (wState wOut : ℕ) (F : List Bool → List Bool)
    (xs : ℕ → Fin n → List Bool) (r : ℕ) (i : Fin n) :
    (reactiveSFEEvalAt wState wOut F xs r i).length = wOut := by
  simp [reactiveSFEEvalAt]

/-- `reactiveSFEEvalAt` at round `r` depends only on `xs t` for `t ≤ r` and on the first
`wState + n * wOut` padded bits of `F` on words of length `wState + n * wIn` when those inputs have
length `wIn`. -/
theorem reactiveSFEEvalAt_congr {n wState wIn wOut : ℕ} {F₁ F₂ : List Bool → List Bool}
    {xs₁ xs₂ : ℕ → Fin n → List Bool} {r : ℕ}
    (hF : ∀ u, u.length = wState + n * wIn → ∀ k < wState + n * wOut,
      (F₁ u).getD k false = (F₂ u).getD k false)
    (hx : ∀ t ≤ r, xs₁ t = xs₂ t) (hlen : ∀ t ≤ r, ∀ i, (xs₁ t i).length = wIn) (i : Fin n) :
    reactiveSFEEvalAt wState wOut F₁ xs₁ r i = reactiveSFEEvalAt wState wOut F₂ xs₂ r i := by
  have hflat : ∀ t ≤ r, (List.ofFn (xs₁ t)).flatten.length = n * wIn := fun t ht => by
    rw [List.length_flatten, List.map_ofFn,
      show List.length ∘ xs₁ t = fun _ => wIn from funext (hlen t ht),
      List.ofFn_const, List.sum_replicate, smul_eq_mul]
  have hst : ∀ t ≤ r, reactiveSFEStateAt wState F₁ xs₁ t = reactiveSFEStateAt wState F₂ xs₂ t := by
    intro t
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro ht
      have hlt : t ≤ r := Nat.le_of_succ_le ht
      simp only [reactiveSFEStateAt, reactiveSFENextState, ← ih hlt, ← hx t hlt]
      refine congrArg List.ofFn (funext fun j => hF _ ?_ j.val (by omega))
      simp [hflat t hlt]
  simp only [reactiveSFEEvalAt, ← hst r le_rfl, ← hx r le_rfl]
  refine congrArg List.ofFn (funext fun j => hF _ (by simp [hflat r le_rfl]) _ ?_)
  have hi : i.val * wOut + j.val < n * wOut := by
    have := Nat.mul_le_mul_right wOut i.isLt
    rw [Nat.succ_mul] at this
    omega
  omega

/-! ### Ideal functionality transitions and definitions -/

namespace ReactiveSFEState

/-- Total view of recorded inputs in round `r`, defaulting missing slots to `[]`. -/
@[expose] def roundInputs {n : ℕ} (s : ReactiveSFEState n) (r : ℕ) (i : Fin n) : List Bool :=
  (s.inputs.lookup (r, i)).getD []

/-- Decidable check that every party `j : Fin n` has submitted an input for round `r`. -/
@[expose] def roundSubmitted {n : ℕ} (s : ReactiveSFEState n) (r : ℕ) : Bool :=
  (List.finRange n).all fun j => (s.inputs.lookup (r, j)).isSome

/-- `s.roundSubmitted r = true` iff every party `j : Fin n` has a recorded input in round `r`. -/
theorem roundSubmitted_eq_true {n : ℕ} (s : ReactiveSFEState n) (r : ℕ) :
    s.roundSubmitted r = true ↔ ∀ j : Fin n, (s.inputs.lookup (r, j)).isSome = true := by
  simp only [roundSubmitted, List.all_eq_true, List.mem_finRange, forall_true_left]

/-- Whether every party has submitted an input in every round `t ≤ r`. -/
@[expose] def prefixSubmitted {n : ℕ} (s : ReactiveSFEState n) (r : ℕ) : Bool :=
  (List.range (r + 1)).all fun t =>
    (List.finRange n).all fun j => (s.inputs.lookup (t, j)).isSome

/-- `s.prefixSubmitted r = true` iff every party has a recorded input in every round `t ≤ r`. -/
theorem prefixSubmitted_eq_true {n : ℕ} (s : ReactiveSFEState n) (r : ℕ) :
    s.prefixSubmitted r = true ↔ ∀ t ≤ r, ∀ j : Fin n, (s.inputs.lookup (t, j)).isSome = true := by
  simp only [prefixSubmitted, List.all_eq_true, List.mem_range, List.mem_finRange,
    forall_true_left, Nat.lt_succ_iff]

/-- Non-leaking status flags for round `r` (all-false arrival/delivery flags when `r ≥ R`). -/
@[expose] def roundStatus {n : ℕ} (s : ReactiveSFEState n) (R r : ℕ) : SFEStatus n :=
  if decide (r < R) then
    { submitted := fun i => (s.inputs.lookup (r, i)).isSome
      delivered := fun i => s.delivered.contains (r, i)
      aborted := s.aborted }
  else
    { submitted := fun _ => false, delivered := fun _ => false, aborted := s.aborted }

/-- Pure party-port step of `fReactiveSFE n cfg F`. -/
@[expose] def onInput {n : ℕ} (cfg : ReactiveSFEParams) (F : ℕ × List Bool → List Bool)
    (i : Fin n) (x : ReactiveSFEInput) (s : ReactiveSFEState n) :
    Option (SFEOutput (List Bool)) × ReactiveSFEState n :=
  match x with
  | .input r val =>
    if decide (r < cfg.maxRounds s.secParam) && decide (val.length = cfg.wIn s.secParam) &&
        (s.inputs.lookup (r, i)).isNone then
      (none, { s with inputs := ((r, i), val) :: s.inputs })
    else (none, s)
  | .query r =>
    if decide (r < cfg.maxRounds s.secParam) then
      if s.delivered.contains (r, i) then
        if s.prefixSubmitted r then
          (some (.output (reactiveSFEEvalAt (cfg.wState s.secParam) (cfg.wOut s.secParam)
            (fun u => F (s.secParam, u)) s.roundInputs r i)), s)
        else (none, s)
      else if s.aborted then (some .aborted, s)
      else (none, s)
    else (none, s)

/-- Pure backdoor step of `fReactiveSFE n cfg F`. -/
@[expose] def onBackdoor {n : ℕ} (cfg : ReactiveSFEParams) (q : ReactiveSFEBackdoor n)
    (s : ReactiveSFEState n) : SFEBackdoorReply n × ReactiveSFEState n :=
  match q with
  | .query r => (.status (s.roundStatus (cfg.maxRounds s.secParam) r), s)
  | .deliver r i =>
    if decide (r < cfg.maxRounds s.secParam) && !s.aborted && s.prefixSubmitted r then
      (.ack, { s with delivered := (r, i) :: s.delivered })
    else (.ack, s)
  | .abort => if s.canAbort then (.ack, { s with aborted := true }) else (.ack, s)

/-- Reachable validity invariant for `ReactiveSFEState n` at `(cfg, κ, Cset)`. -/
structure Valid {n : ℕ} (cfg : ReactiveSFEParams) (κ : ℕ) (Cset : Finset (Fin n))
    (s : ReactiveSFEState n) : Prop where
  /-- Stored security parameter equals `κ`. -/
  secParam_eq : s.secParam = κ
  /-- Stored abort-enable flag equals `decide Cset.Nonempty`. -/
  canAbort_eq : s.canAbort = decide Cset.Nonempty
  /-- Every recorded input has exact length `cfg.wIn κ`. -/
  inputs_length : ∀ r i v, s.inputs.lookup (r, i) = some v → v.length = cfg.wIn κ

/-- `onInput` preserves `ReactiveSFEState.Valid`. -/
theorem Valid.onInput {n : ℕ} {cfg : ReactiveSFEParams} {κ : ℕ} {Cset : Finset (Fin n)}
    {s : ReactiveSFEState n} (hs : s.Valid cfg κ Cset) (F : ℕ × List Bool → List Bool)
    (i : Fin n) (x : ReactiveSFEInput) : (s.onInput cfg F i x).2.Valid cfg κ Cset := by
  cases x with
  | query _ =>
    dsimp only [ReactiveSFEState.onInput]
    split_ifs <;> exact hs
  | input r val =>
    dsimp only [ReactiveSFEState.onInput]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨hs.secParam_eq, hs.canAbort_eq, fun r' j v hv => ?_⟩
      rw [List.lookup_cons_eq_ite] at hv
      split_ifs at hv with heq
      · exact (Option.some.inj hv).symm ▸ (hs.secParam_eq ▸ h.1.2)
      · exact hs.inputs_length r' j v hv
    · exact hs

/-- `onBackdoor` preserves `ReactiveSFEState.Valid`. -/
theorem Valid.onBackdoor {n : ℕ} {cfg : ReactiveSFEParams} {κ : ℕ} {Cset : Finset (Fin n)}
    {s : ReactiveSFEState n} (hs : s.Valid cfg κ Cset) (q : ReactiveSFEBackdoor n) :
    (s.onBackdoor cfg q).2.Valid cfg κ Cset := by
  cases q <;> dsimp only [ReactiveSFEState.onBackdoor] <;>
    (try split_ifs) <;> exact ⟨hs.secParam_eq, hs.canAbort_eq, hs.inputs_length⟩

end ReactiveSFEState

/-- Ideal `n`-party multi-round reactive stateful SFE with corruption-gated malicious abort for a
deterministic transition function `F : ℕ × List Bool → List Bool`. Mentions no circuit and no
computability assumption. -/
@[expose] def fReactiveSFE (n : ℕ) (cfg : ReactiveSFEParams) (F : ℕ × List Bool → List Bool) :
    IdealFunctionality n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor n) (SFEBackdoorReply n) where
  State := ReactiveSFEState n
  init κ Cset := pure { secParam := κ, canAbort := decide Cset.Nonempty }
  onInput i x s := pure (s.onInput cfg F i x)
  onBackdoor q s := pure (s.onBackdoor cfg q)

/-- Circuit-family specialization of `fReactiveSFE`, evaluating the transition circuit `C κ` via
`Cslib.Complexity.evalCircuitOutputs`. -/
@[expose] def fReactiveSFECircuitFamily (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    IdealFunctionality n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor n) (SFEBackdoorReply n) :=
  fReactiveSFE n cfg fun p => Cslib.Complexity.evalCircuitOutputs (C p.1).code p.2

/-- `fReactiveSFE` is deterministic and has polynomial oracle-call budget `0`. -/
theorem fReactiveSFE_polyBounded (n : ℕ) (cfg : ReactiveSFEParams)
    (F : ℕ × List Bool → List Bool) :
    (fReactiveSFE n cfg F).toProtocol.PolyBounded 0 := fun _ _ => by
  rw [Polynomial.eval_zero]
  refine ⟨.pure _ 0, fun q _ => ?_⟩
  rcases q with _ | _ <;> exact .pure _ 0

/-- If `C κ` computes the padded output bits of `F (κ, ·)`, then `fReactiveSFECircuitFamily` and
`fReactiveSFE` have identical execution output laws at `κ` for every `n : ℕ` (including `n = 0`),
adversary, corruption set, environment, and auxiliary word. -/
theorem eval_exec_fReactiveSFECircuitFamily_eq_fReactiveSFE {n : ℕ} {cfg : ReactiveSFEParams}
    {C : ReactiveSFECircuitFamily n cfg} {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (exec (fReactiveSFECircuitFamily n cfg C).toProtocol A Cset Z κ z).eval =
      (exec (fReactiveSFE n cfg F).toProtocol A Cset Z κ z).eval := by
  let FC : ℕ × List Bool → List Bool :=
    fun p => Cslib.Complexity.evalCircuitOutputs (C p.1).code p.2
  have hFC : ∀ u : List Bool, u.length = cfg.wState κ + n * cfg.wIn κ →
      ∀ k < cfg.wState κ + n * cfg.wOut κ,
        (FC (κ, u)).getD k false = (F (κ, u)).getD k false := fun u hu k hk => by
    let x : Fin (cfg.wState κ + n * cfg.wIn κ) → Bool := fun j => u[j.val]'(by omega)
    have hx : List.ofFn x = u := List.ext_getElem (by simp [hu]) fun _ _ _ => by simp [x]
    dsimp only [FC]
    rw [← hx, Cslib.Complexity.evalCircuitOutputs_code, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, dite_eq_left hk, Option.getD_some, hC x ⟨k, hk⟩]
  have hstep (i x) {s : ReactiveSFEState n} (hs : s.Valid cfg κ Cset) :
      s.onInput cfg FC i x = s.onInput cfg F i x := by
    cases x with
    | input _ _ => rfl
    | query r =>
      dsimp only [ReactiveSFEState.onInput]
      split_ifs with _ _ hpre <;> try rfl
      rw [hs.secParam_eq]
      congr 3
      refine reactiveSFEEvalAt_congr hFC (fun _ _ => rfl) (fun t ht j => ?_) i
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
        ((s.prefixSubmitted_eq_true r).mp hpre t ht j)
      simpa [ReactiveSFEState.roundInputs, hv] using hs.inputs_length t j v hv
  refine eval_exec_eq_of_kernel (π₁ := (fReactiveSFE n cfg FC).toProtocol)
    (π₂ := (fReactiveSFE n cfg F).toProtocol) A Cset Z κ z
    (fun s : ReactiveSFEState n => s.Valid cfg κ Cset)
    (fun s : ReactiveSFEState n => (PMF.pure s : PMF (ReactiveSFEState n)))
    (PMF.pure_bind _ _) (fun s hs => ?_) ?_ ?_
  · obtain rfl : s = { secParam := κ, canAbort := decide Cset.Nonempty } :=
      (PMF.mem_support_pure_iff _ _).mp hs
    exact ⟨rfl, rfl, fun _ _ _ h => nomatch h⟩
  · rintro (⟨i, x⟩ | q) (s : ReactiveSFEState n) hs
    · change (PMF.pure (s.onInput cfg FC i x)).bind (fun y => (PMF.pure y.2).map (y.1, ·)) =
        (PMF.pure s).bind fun s₂ => PMF.pure (s₂.onInput cfg F i x)
      rw [PMF.pure_bind, PMF.pure_bind, PMF.pure_map, hstep i x hs]
    · change (PMF.pure (s.onBackdoor cfg q)).bind (fun y => (PMF.pure y.2).map (y.1, ·)) =
        (PMF.pure s).bind fun s₂ => PMF.pure (s₂.onBackdoor cfg q)
      rw [PMF.pure_bind, PMF.pure_bind, PMF.pure_map]
  · rintro (⟨i, x⟩ | q) (s : ReactiveSFEState n) hs y hy
    · obtain rfl : y = s.onInput cfg FC i x := (PMF.mem_support_pure_iff _ _).mp hy
      exact hs.onInput FC i x
    · obtain rfl : y = s.onBackdoor cfg q := (PMF.mem_support_pure_iff _ _).mp hy
      exact hs.onBackdoor q

/-! ### Binary word ports -/

/-- Equivalence presenting `ReactiveSFEInput` as `ℕ × Option (List Bool)` (`query r ↦ (r, none)`,
`input r v ↦ (r, some v)`). -/
@[expose] def reactiveSFEInputEquiv : ReactiveSFEInput ≃ ℕ × Option (List Bool) :=
  port_equiv% (ReactiveSFEInput ≃ ℕ × Option (List Bool))
    | .input r v <=> (r, some v)
    | .query r <=> (r, none)

/-- Equivalence presenting `ReactiveSFEBackdoor n` as `Option (ℕ × Option (Fin n))`
(`abort ↦ none`, `query r ↦ some (r, none)`, `deliver r i ↦ some (r, some i)`). -/
@[expose] def reactiveSFEBackdoorEquiv (n : ℕ) :
    ReactiveSFEBackdoor n ≃ Option (ℕ × Option (Fin n)) :=
  port_equiv% (ReactiveSFEBackdoor n ≃ Option (ℕ × Option (Fin n)))
    | .abort <=> none
    | .query r <=> some (r, none)
    | .deliver r i <=> some (r, some i)

/-- Total binary word port for single-party `ReactiveSFEInput` / `SFEOutput (List Bool)` messages:
framed little-endian binary `encNat` round index paired with `encSilentOption encBits` payload;
replies match `sfeFamilyInputPort` definitionally. -/
@[expose] def reactiveSFEInputPort : WordPort ReactiveSFEInput (SFEOutput (List Bool)) :=
  WordPort.ofEquiv reactiveSFEInputEquiv (Decoder.nat.pair (Decoder.option Decoder.bits))
    (sfeOutputEquiv (List Bool)) (Decoder.option Decoder.bits)

/-- Total binary party word port for `fReactiveSFE` over `n ≥ 1` parties (`[NeZero n]`), using
unary `Fin n` party indices via `WordPort.party`. -/
abbrev reactiveSFEPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × ReactiveSFEInput) (Option (SFEOutput (List Bool))) :=
  WordPort.party reactiveSFEInputPort

/-- Total binary backdoor word port for `fReactiveSFE` over `n ≥ 1` parties (`[NeZero n]`):
queries encode via `reactiveSFEBackdoorEquiv` (binary `encNat` round, unary `Fin n` party); replies
reuse `(sfeBackPort n).reply` and `(sfeBackPort n).replyDecoder` directly. -/
@[expose] def reactiveSFEBackPort (n : ℕ) [NeZero n] :
    WordPort (ReactiveSFEBackdoor n) (SFEBackdoorReply n) :=
  let qd := (Decoder.option (Decoder.nat.pair (Decoder.option (WordPort.finDecoder n)))).mapEquiv
    (reactiveSFEBackdoorEquiv n)
  { query := _
    queryDecoder := qd
    reply := (sfeBackPort n).reply
    replyDecoder := (sfeBackPort n).replyDecoder }

/-- Routed ideal-network query type of `fReactiveSFE`. -/
abbrev ReactiveSFEIdealQ (n : ℕ) : Type :=
  RoutedNetQ n ReactiveSFEInput (ReactiveSFEBackdoor n)

/-- Routed ideal-network reply type of `fReactiveSFE`. -/
abbrev ReactiveSFEIdealR (n : ℕ) : Type :=
  RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)

/-- Total binary routed ideal-network word port for `fReactiveSFE` (`[NeZero n]`). -/
abbrev reactiveSFEIdealNetPort (n : ℕ) [NeZero n] :
    WordPort (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  WordPort.sum (reactiveSFEPartyPort n) (reactiveSFEBackPort n)

/-! ### Uniform strict-PPT certificates -/

/-- For fixed `n ≥ 1`, `cfg.wOut` is unary-to-unary polynomial-time computable whenever `cfg.wState`
is unary-to-unary and `κ ↦ (C κ).code` is polynomial-time computable into `Boolean.encCode`. -/
theorem computable_reactiveSFE_wOut_of_code (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    {C : ReactiveSFECircuitFamily n cfg}
    (hwState : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime cfg.wOut encUnary encUnary :=
  ((ComputableInPolyTime.unary_div_const n).comp
    (ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.length_list' hC.snd') hwState)).of_enc_eq fun κ => by
    simp [Circuit.code, Nat.mul_div_right _ (NeZero.pos n)]

/-- Framed binary encoding and total decoder for `ReactiveSFEState (m + 1)`. -/
dec_structure encReactiveSFEState reactiveSFEStateDecoder (m : ℕ) :
    ReactiveSFEState (m + 1) where
  secParam : Decoder.unary,
  inputs : (Decoder.list ((Decoder.nat.pair (WordPort.finDecoder (m + 1))).pair Decoder.bits)),
  delivered : (Decoder.list (Decoder.nat.pair (WordPort.finDecoder (m + 1)))),
  aborted : Decoder.bool,
  canAbort : Decoder.bool

section PolyTime

open ComputableInPolyTime

private abbrev encStateRound (m : ℕ) : (ReactiveSFEState (m + 1) × ℕ) ↪ List Bool :=
  encProd (encReactiveSFEState m) encNat

/-- Polynomial-time extraction of a `len`-bit slice of `l` starting at offset `off`, padded with
`false` past the end of `l`. -/
theorem computable_padSlice {γ : Type} {e : γ ↪ List Bool}
    {l : γ → List Bool} {off len : γ → ℕ}
    (hl : ComputableInPolyTime l e encBits)
    (hoff : ComputableInPolyTime off e encUnary)
    (hlen : ComputableInPolyTime len e encUnary) :
    ComputableInPolyTime
      (fun a => List.ofFn fun j : Fin (len a) => (l a).getD (off a + j.val) false) e encBits :=
  (bitsTakeWithInput (bitsAppend (bitsDropWithInput hl hoff)
    ((bitsReplicate false).comp hlen)) hlen).of_enc_eq fun a =>
    congrArg encBits <| List.ext_getElem (by simp) fun j hj _ => by
      rw [List.length_ofFn] at hj
      by_cases h : off a + j < (l a).length <;>
        simp [List.getElem_append, h, Nat.lt_sub_iff_add_lt, Nat.add_comm j (off a)]

private theorem computable_stepRaw {m : ℕ} {γ : Type} {e : γ ↪ List Bool}
    {F : ℕ × List Bool → List Bool}
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    {s : γ → ReactiveSFEState (m + 1)} {st : γ → List Bool} {t : γ → ℕ}
    (hs : ComputableInPolyTime s e (encReactiveSFEState m))
    (hst : ComputableInPolyTime st e encBits) (ht : ComputableInPolyTime t e encNat) :
    ComputableInPolyTime
      (fun a => F ((s a).secParam, st a ++ (List.ofFn ((s a).roundInputs (t a))).flatten))
      e encBits := by
  have hri : ComputableInPolyTime (fun a => (s a).roundInputs (t a)) e (encFinFn (m + 1) encBits) :=
    finFn fun j => by
      have _ : ComputableInPolyTime (fun _ : γ => j) e (encFinEnum (Fin (m + 1))) := const j
      exact optionGetDWithInput (by realize_ppt :
        ComputableInPolyTime (fun a => (s a).inputs.lookup (t a, j)) e (encSilentOption encBits))
        (const [])
  exact hF.comp ((encReactiveSFEState_secParam_polyTime m hs).prod
    (bitsAppend hst (bitsFlatten (ofFn_finFn hri))))

/-- Output evaluation `reactiveSFEEvalAt` on an encoded `ReactiveSFEState (m + 1)` and unary round
index `r` is polynomial-time computable for each party `i`, folding `F` across `r` steps with
constant hidden-state width `wState s.secParam`. -/
private theorem ReactiveSFEState.computable_evalAt {m : ℕ} {wState wOut : ℕ → ℕ}
    {F : ℕ × List Bool → List Bool}
    (hwState : ComputableInPolyTime wState encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) (i : Fin (m + 1)) :
    ComputableInPolyTime
      (fun p : ReactiveSFEState (m + 1) × ℕ =>
        reactiveSFEEvalAt (wState p.1.secParam) (wOut p.1.secParam)
          (fun u => F (p.1.secParam, u)) p.1.roundInputs p.2 i)
      (encProd (encReactiveSFEState m) encUnary) encBits := by
  let eU := encProd (encReactiveSFEState m) encUnary
  have hs := fst (encReactiveSFEState m) encUnary
  have hr := snd (encReactiveSFEState m) encUnary
  have hκ := encReactiveSFEState_secParam_polyTime m hs
  have hwS := hwState.comp hκ
  let step (p : ReactiveSFEState (m + 1) × ℕ) (acc : List Bool) (t : ℕ) : List Bool :=
    reactiveSFENextState (wState p.1.secParam) (fun u => F (p.1.secParam, u))
      acc (p.1.roundInputs t)
  have hstep : ComputableInPolyTime (fun ((p, acc), t) => step p acc t)
      (encProd (encProd eU encBits) encUnary) encBits := by
    have hp := (fst (encProd eU encBits) encUnary).fst'
    have hacc := (fst (encProd eU encBits) encUnary).snd'
    have htB := unary_to_binary.comp (snd (encProd eU encBits) encUnary)
    exact (computable_padSlice (computable_stepRaw hF (hs.comp hp) hacc htB) (const 0)
      (hwS.comp hp)).of_enc_eq fun _ => by simp [step, reactiveSFENextState]
  have hfold := foldlWith_inv (encA := encUnary) (encB := encBits) (encL := encList encUnary)
    (step := step) id' (ComputableInPolyTime.range.comp hr) ((bitsReplicate false).comp hwS) hstep
    (fun p acc => acc.length = wState p.1.secParam) (fun _ => List.length_replicate)
    (fun _ _ _ _ _ => by simp [step, reactiveSFENextState])
    hwS.polyBounded (fun _ _ hinv => hinv.le)
  have hst : ComputableInPolyTime (fun p : ReactiveSFEState (m + 1) × ℕ =>
      reactiveSFEStateAt (wState p.1.secParam) (fun u => F (p.1.secParam, u)) p.1.roundInputs p.2)
      eU encBits := hfold.of_enc_eq fun ⟨s, r⟩ => congrArg encBits <| by
    dsimp only [step, Function.comp_apply]
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
      rfl
  have hwO := hwOut.comp hκ
  exact (computable_padSlice (computable_stepRaw hF hs hst (unary_to_binary.comp hr))
    (unary_add' hwS (unary_mul' (const i.val) hwO)) hwO).of_enc_eq fun _ =>
    congrArg (fun l => encBits (List.ofFn l)) (funext fun _ => by
      simp only [Function.comp_apply, Nat.add_assoc])

/-- If every party has submitted in rounds `0, …, r` (with `n = m + 1 ≥ 1`), then
`r < s.inputs.length`. -/
theorem lt_length_inputs_of_prefixSubmitted {m : ℕ} {s : ReactiveSFEState (m + 1)} {r : ℕ}
    (h : s.prefixSubmitted r = true) : r < s.inputs.length := by
  have hsub : Finset.range (r + 1) ⊆ (s.inputs.map fun p => p.1.1).toFinset := fun t ht => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      ((s.prefixSubmitted_eq_true r).mp h t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) 0)
    rw [List.lookup_eq_map_find?, Option.map_eq_some_iff] at hv
    obtain ⟨e, he, _⟩ := hv
    have hk := List.find?_some he
    simp only [beq_iff_eq] at hk
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some he,
      (congrArg Prod.fst hk).symm⟩)
  simpa [Finset.card_range] using (Finset.card_le_card hsub).trans (List.toFinset_card_le _)

/-- `ReactiveSFEState.roundSubmitted` is polynomial-time computable on an encoded state and binary
round index. -/
theorem computable_roundSubmitted (m : ℕ) :
    ComputableInPolyTime (fun p : ReactiveSFEState (m + 1) × ℕ => p.1.roundSubmitted p.2)
      (encProd (encReactiveSFEState m) encNat) encBool :=
  allWithInput (encA := encFinEnum (Fin (m + 1))) (const (List.finRange (m + 1))) <| by
    let eQ := encProd (encStateRound m) (encFinEnum (Fin (m + 1)))
    have hp := fst (encStateRound m) (encFinEnum (Fin (m + 1)))
    have _ := snd (encStateRound m) (encFinEnum (Fin (m + 1)))
    have _ := (fst (encReactiveSFEState m) encNat).comp hp
    have _ := (snd (encReactiveSFEState m) encNat).comp hp
    exact (by realize_ppt [eQ] : ComputableInPolyTime
      (fun (p, j) => p.1.inputs.lookup (p.2, j)) eQ (encSilentOption encBits)).optionIsSome

/-- `ReactiveSFEState.prefixSubmitted` is polynomial-time computable on an encoded state and binary
round index. -/
theorem computable_prefixSubmitted (m : ℕ) :
    ComputableInPolyTime (fun p : ReactiveSFEState (m + 1) × ℕ => p.1.prefixSubmitted p.2)
      (encProd (encReactiveSFEState m) encNat) encBool := by
  have hs := fst (encReactiveSFEState m) encNat
  have hr := snd (encReactiveSFEState m) encNat
  have hLU := length_list' (encReactiveSFEState_inputs_polyTime m hs)
  have hlt := binary_lt' hr (unary_to_binary.comp hLU)
  have hall : ComputableInPolyTime
      (fun p : ReactiveSFEState (m + 1) × ℕ =>
        (List.range p.1.inputs.length).all fun t => decide (p.2 < t) || p.1.roundSubmitted t)
      (encStateRound m) encBool :=
    allWithInput (ComputableInPolyTime.range.comp hLU) <| by
      have hp := fst (encStateRound m) encUnary
      have htB := unary_to_binary.comp (snd (encStateRound m) encUnary)
      exact bool_or' (binary_lt' (hr.comp hp) htB)
        ((computable_roundSubmitted m).comp ((hs.comp hp).prod htB))
  refine (bool_and' hlt hall).of_enc_eq fun ⟨s, r⟩ => congrArg encBool (Bool.eq_iff_iff.mpr ?_)
  dsimp only [Function.comp_apply]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, ReactiveSFEState.roundSubmitted_eq_true]
  exact ⟨fun hp => ⟨lt_length_inputs_of_prefixSubmitted hp, fun t _ =>
      if hrt : r < t then .inl hrt
      else .inr ((s.prefixSubmitted_eq_true r).mp hp t (by omega))⟩,
    fun ⟨h1, h2⟩ => (s.prefixSubmitted_eq_true r).mpr fun t ht =>
      (h2 t (by omega)).resolve_left (by omega)⟩

private theorem computable_onInput_party {m : ℕ} {cfg : ReactiveSFEParams}
    {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwState : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwIn : ComputableInPolyTime cfg.wIn encUnary encNat)
    (hwOut : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) (i : Fin (m + 1)) :
    ComputableInPolyTime
      (fun p : (ReactiveSFEState (m + 1) × ℕ) × Option (List Bool) =>
        p.1.1.onInput cfg F i (reactiveSFEInputEquiv.symm (p.1.2, p.2)))
      (encProd (encStateRound m) (encSilentOption encBits))
      (encProd (reactiveSFEPartyPort (m + 1)).reply (encReactiveSFEState m)) := by
  let eOut := encProd (reactiveSFEPartyPort (m + 1)).reply (encReactiveSFEState m)
  have hs := fst (encReactiveSFEState m) encNat
  have hr := snd (encReactiveSFEState m) encNat
  have hκ := encReactiveSFEState_secParam_polyTime m hs
  have hlt := binary_lt' hr (hR.comp hκ)
  have hLU := length_list' (encReactiveSFEState_inputs_polyTime m hs)
  have hLB := unary_to_binary.comp hLU
  have hrU : ComputableInPolyTime
      (fun p : ReactiveSFEState (m + 1) × ℕ => min p.2 p.1.inputs.length)
      (encStateRound m) encUnary :=
    binary_to_unary_bounded (((binary_le' hr hLB).ite' hr hLB).of_enc_eq fun _ =>
      congrArg encNat (by simp [Nat.min_def])) hLU fun _ => Nat.min_le_right _ _
  have hdel : ComputableInPolyTime
      (fun p : ReactiveSFEState (m + 1) × ℕ => p.1.delivered.contains (p.2, i))
      (encStateRound m) encBool :=
    contains (encReactiveSFEState_delivered_polyTime m hs) (hr.prod (const i))
  have hout := (optionSome (encSilentOption encBits)).comp ((optionSome encBits).comp
    ((ReactiveSFEState.computable_evalAt hwState hwOut hF i).comp (hs.prod hrU)))
  have hqRep : ComputableInPolyTime
      (fun p : ReactiveSFEState (m + 1) × ℕ => (p.1.onInput cfg F i (.query p.2)).1)
      (encStateRound m) (reactiveSFEPartyPort (m + 1)).reply :=
    (hlt.ite' (hdel.ite' ((computable_prefixSubmitted m).ite' hout (const none))
      ((encReactiveSFEState_aborted_polyTime m hs).ite' (const (some none)) (const none)))
      (const none)).of_enc_eq fun ⟨s, r⟩ => by
      dsimp only [ReactiveSFEState.onInput, Function.comp_apply]
      split_ifs with _ _ hpre <;> try rfl
      rw [Nat.min_eq_left (lt_length_inputs_of_prefixSubmitted hpre).le]
      rfl
  have hq : ComputableInPolyTime (fun (sr, _) => sr.1.onInput cfg F i (.query sr.2))
      (encProd (encStateRound m) (encSilentOption encBits)) eOut :=
    ((hqRep.prod hs).comp (fst _ _)).of_enc_eq fun _ => by
      dsimp only [Function.comp_apply, ReactiveSFEState.onInput]
      split_ifs <;> rfl
  let eSub := encProd (encProd (encStateRound m) (encSilentOption encBits)) encBits
  have hsub : ComputableInPolyTime
      (fun ((sr, _), v) => sr.1.onInput cfg F i (.input sr.2 v)) eSub eOut := by
    have hsr := (fst (encProd (encStateRound m) (encSilentOption encBits)) encBits).fst'
    have _ := snd (encProd (encStateRound m) (encSilentOption encBits)) encBits
    have _ := hs.comp hsr
    have _ := hr.comp hsr
    have _ := hlt.comp hsr
    have _ := (hwIn.comp hκ).comp hsr
    have _ : ComputableInPolyTime (fun _ => i) eSub (encFinEnum (Fin (m + 1))) := const i
    have hst : ComputableInPolyTime (fun ((sr, _), v) =>
        if decide (sr.2 < cfg.maxRounds sr.1.secParam) &&
            decide (v.length = cfg.wIn sr.1.secParam) && (sr.1.inputs.lookup (sr.2, i)).isNone then
          { sr.1 with inputs := ((sr.2, i), v) :: sr.1.inputs } else sr.1)
        eSub (encReactiveSFEState m) := by realize_ppt [eSub]
    exact ((const (encOut := (reactiveSFEPartyPort (m + 1)).reply) none).prod hst).of_enc_eq
      fun _ => by
        dsimp only [ReactiveSFEState.onInput, Function.comp_apply]
        split_ifs <;> rfl
  exact (optionElimWithInput (body := fun p v => p.1.1.onInput cfg F i (.input p.1.2 v))
    (snd _ _) hq hsub).of_enc_eq fun ⟨_, o⟩ => by cases o <;> rfl

/-- The pure party-port step `ReactiveSFEState.onInput` is polynomial-time computable over
`reactiveSFEPartyPort (m + 1)` and `encReactiveSFEState m` (mirroring
`SFEFamilyState.computable_inputWith`), requiring only binary-output `cfg.maxRounds` and `cfg.wIn`.
-/
private theorem ReactiveSFEState.computable_onInput (m : ℕ) {cfg : ReactiveSFEParams}
    {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwState : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwIn : ComputableInPolyTime cfg.wIn encUnary encNat)
    (hwOut : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ComputableInPolyTime
      (fun p : (Fin (m + 1) × ReactiveSFEInput) × ReactiveSFEState (m + 1) =>
        p.2.onInput cfg F p.1.1 p.1.2)
      (encProd (reactiveSFEPartyPort (m + 1)).query (encReactiveSFEState m))
      (encProd (reactiveSFEPartyPort (m + 1)).reply (encReactiveSFEState m)) := by
  have hq : ComputableInPolyTime
      (fun p : (Fin (m + 1) × ReactiveSFEInput) × ReactiveSFEState (m + 1) =>
        (p.1.1, reactiveSFEInputEquiv p.1.2))
      (encProd (reactiveSFEPartyPort (m + 1)).query (encReactiveSFEState m))
      (encProd (encFinEnum (Fin (m + 1))) (encProd encNat (encSilentOption encBits))) :=
    (fst _ _).of_enc_eq fun _ => rfl
  exact hq.fst'.finite_cases (branch := fun i p => p.2.onInput cfg F i p.1.2) fun i =>
    ((computable_onInput_party hR hwState hwIn hwOut hF i).comp
      (((snd _ _).prod hq.snd'.fst').prod hq.snd'.snd')).of_enc_eq
      fun ⟨⟨_, x⟩, _⟩ => by cases x <;> rfl

/-- `ReactiveSFEState.roundStatus` reply encoding is polynomial-time computable whenever
`cfg.maxRounds` is unary-to-binary polynomial-time computable. -/
theorem computable_roundStatus (m : ℕ) {cfg : ReactiveSFEParams}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat) :
    ComputableInPolyTime
      (fun p : ReactiveSFEState (m + 1) × ℕ =>
        SFEBackdoorReply.status (p.1.roundStatus (cfg.maxRounds p.1.secParam) p.2))
      (encProd (encReactiveSFEState m) encNat) (sfeBackPort (m + 1)).reply := by
  have hs := fst (encReactiveSFEState m) encNat
  have hr := snd (encReactiveSFEState m) encNat
  have hlt := binary_lt' hr (hR.comp (encReactiveSFEState_secParam_polyTime m hs))
  have hvec {f : ReactiveSFEState (m + 1) × ℕ → Fin (m + 1) → Bool}
      (hf : ∀ j, ComputableInPolyTime (fun p => f p j) (encStateRound m) encBool) :
      ComputableInPolyTime
        (fun p => if decide (p.2 < cfg.maxRounds p.1.secParam) then f p else fun _ => false)
        (encStateRound m) (encBitString (m + 1)) :=
    hlt.ite' ((listToBits.comp (ofFn hf)).of_enc_eq fun _ => rfl) (const fun _ => false)
  have hsub := hvec (f := fun p j => (p.1.inputs.lookup (p.2, j)).isSome) fun j => by
    have _ : ComputableInPolyTime (fun _ => j) (encStateRound m) (encFinEnum (Fin (m + 1))) :=
      const j
    realize_ppt
  have hdel := hvec (f := fun p j => p.1.delivered.contains (p.2, j)) fun j => by
    have _ : ComputableInPolyTime (fun _ => j) (encStateRound m) (encFinEnum (Fin (m + 1))) :=
      const j
    realize_ppt
  exact ((optionSome _).comp
    (hsub.prod (hdel.prod (encReactiveSFEState_aborted_polyTime m hs)))).of_enc_eq fun ⟨s, r⟩ => by
    rw [sfeBackPort_reply_status]
    dsimp only [ReactiveSFEState.roundStatus, Function.comp_apply]
    split_ifs <;> rfl

/-- The pure backdoor step `ReactiveSFEState.onBackdoor` is polynomial-time computable over
`reactiveSFEBackPort (m + 1)` and `encReactiveSFEState m` whenever `cfg.maxRounds` is
unary-to-binary polynomial-time computable. -/
theorem ReactiveSFEState.computable_onBackdoor (m : ℕ) {cfg : ReactiveSFEParams}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat) :
    ComputableInPolyTime
      (fun p : ReactiveSFEBackdoor (m + 1) × ReactiveSFEState (m + 1) => p.2.onBackdoor cfg p.1)
      (encProd (reactiveSFEBackPort (m + 1)).query (encReactiveSFEState m))
      (encProd (reactiveSFEBackPort (m + 1)).reply (encReactiveSFEState m)) := by
  let eIn := encProd (reactiveSFEBackPort (m + 1)).query (encReactiveSFEState m)
  let eRO := encProd encNat (encSilentOption (encFinEnum (Fin (m + 1))))
  let eRep := (reactiveSFEBackPort (m + 1)).reply
  let eOut := encProd eRep (encReactiveSFEState m)
  have hs0 := snd (reactiveSFEBackPort (m + 1)).query (encReactiveSFEState m)
  have hab : ComputableInPolyTime (fun p => p.2.onBackdoor cfg .abort) eIn eOut :=
    ((const (encOut := eRep) SFEBackdoorReply.ack).prod
      ((encReactiveSFEState_canAbort_polyTime m hs0).ite'
        (by realize_ppt [eIn] :
          ComputableInPolyTime (fun p => { p.2 with aborted := true }) eIn (encReactiveSFEState m))
        hs0)).of_enc_eq fun _ => by
      dsimp only [ReactiveSFEState.onBackdoor, Function.comp_apply]
      split_ifs <;> rfl
  have hsr : ComputableInPolyTime (fun z => (z.1.2, z.2.1))
      (encProd eIn eRO) (encStateRound m) :=
    (hs0.comp (fst eIn eRO)).prod (snd eIn eRO).fst'
  let eD := encProd (encProd eIn eRO) (encFinEnum (Fin (m + 1)))
  have hdelStep : ComputableInPolyTime
      (fun ((p, ro), i) => p.2.onBackdoor cfg (.deliver ro.1 i)) eD eOut := by
    have hsr' := hsr.comp (fst _ (encFinEnum (Fin (m + 1))))
    have hs' := hsr'.fst'
    have hr' := hsr'.snd'
    have hi' := snd (encProd eIn eRO) (encFinEnum (Fin (m + 1)))
    have hcond := bool_and'
      (bool_and' (binary_lt' hr' (hR.comp (encReactiveSFEState_secParam_polyTime m hs')))
        (bool_not.comp (encReactiveSFEState_aborted_polyTime m hs')))
      ((computable_prefixSubmitted m).comp hsr')
    have hupd : ComputableInPolyTime
        (fun ((p, ro), i) => { p.2 with delivered := (ro.1, i) :: p.2.delivered })
        eD (encReactiveSFEState m) := by realize_ppt [eD, eIn, eRO]
    exact ((const (encOut := eRep) SFEBackdoorReply.ack).prod (hcond.ite' hupd hs')).of_enc_eq
      fun _ => by
        dsimp only [ReactiveSFEState.onBackdoor, Function.comp_apply]
        split_ifs <;> rfl
  have hsome := optionElimWithInput (body := fun z i => z.1.2.onBackdoor cfg (.deliver z.2.1 i))
    (snd eIn eRO).snd' (((computable_roundStatus m hR).prod (fst _ _)).comp hsr) hdelStep
  have hq : ComputableInPolyTime (fun p => reactiveSFEBackdoorEquiv (m + 1) p.1)
      eIn (encSilentOption eRO) := (fst _ _).of_enc_eq fun _ => rfl
  exact (optionElimWithInput
    (body := fun p ro => ro.2.elim (p.2.onBackdoor cfg (.query ro.1))
      fun i => p.2.onBackdoor cfg (.deliver ro.1 i))
    hq hab hsome).of_enc_eq fun ⟨q, _⟩ => by cases q <;> rfl

end PolyTime

/-- Exact encoded length of `encReactiveSFEState m s`. -/
theorem length_encReactiveSFEState {m : ℕ} (s : ReactiveSFEState (m + 1)) :
    (encReactiveSFEState m s).length = 2 * (encUnary s.secParam).length +
      2 * (encList (encProd (encProd encNat (encFinEnum (Fin (m + 1)))) encBits) s.inputs).length +
      2 * (encList (encProd encNat (encFinEnum (Fin (m + 1)))) s.delivered).length +
      2 * (encBool s.aborted).length + (encBool s.canAbort).length + 4 := by
  enc_len [encReactiveSFEState_apply, encReactiveSFEStateFields]

/-- Additive encoded state-growth bound for `ReactiveSFEState.onInput`. -/
theorem length_reactiveSFE_onInput_le {m : ℕ} (cfg : ReactiveSFEParams)
    (F : ℕ × List Bool → List Bool) (q : Fin (m + 1) × ReactiveSFEInput)
    (s : ReactiveSFEState (m + 1)) :
    (encReactiveSFEState m (s.onInput cfg F q.1 q.2).2).length ≤
      (encReactiveSFEState m s).length +
        16 * ((reactiveSFEPartyPort (m + 1)).query q).length + (16 * (m + 1) + 32) := by
  rcases q with ⟨i, ⟨r, val⟩ | ⟨r⟩⟩ <;> dsimp only [ReactiveSFEState.onInput] <;>
    split_ifs <;> dsimp only <;> try omega
  have hi := ((length_encFinEnum_lt i).trans_eq (Nat.card_fin (m + 1))).le
  have hq : (encNat r).length + val.length ≤
      ((reactiveSFEPartyPort (m + 1)).query (i, .input r val)).length := by
    change _ ≤ (encProd (encFinEnum (Fin (m + 1)))
      (encProd encNat (encSilentOption encBits)) (i, (r, some val))).length
    enc_len [encSilentOption_some]
  rw [length_encReactiveSFEState, length_encReactiveSFEState]
  dsimp only
  enc_len [encList_cons]

/-- Additive encoded state-growth bound for `ReactiveSFEState.onBackdoor`. -/
theorem length_reactiveSFE_onBackdoor_le {m : ℕ} (cfg : ReactiveSFEParams)
    (q : ReactiveSFEBackdoor (m + 1)) (s : ReactiveSFEState (m + 1)) :
    (encReactiveSFEState m (s.onBackdoor cfg q).2).length ≤
      (encReactiveSFEState m s).length +
        16 * ((reactiveSFEBackPort (m + 1)).query q).length + (16 * (m + 1) + 32) := by
  cases q with
  | query _ => exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
  | deliver r i =>
    dsimp only [ReactiveSFEState.onBackdoor]
    split_ifs <;> dsimp only <;> try omega
    have hi := ((length_encFinEnum_lt i).trans_eq (Nat.card_fin (m + 1))).le
    have hq : (encNat r).length ≤
        ((reactiveSFEBackPort (m + 1)).query (.deliver r i)).length := by
      change _ ≤ (encSilentOption (encProd encNat (encSilentOption (encFinEnum (Fin (m + 1)))))
        (some (r, some i))).length
      enc_len [encSilentOption_some]
    rw [length_encReactiveSFEState, length_encReactiveSFEState]
    dsimp only
    enc_len [encList_cons]
  | abort =>
    dsimp only [ReactiveSFEState.onBackdoor]
    split_ifs <;> dsimp only <;> try omega
    rw [length_encReactiveSFEState, length_encReactiveSFEState]
    dsimp only
    enc_len

/-- For every fixed `n ≥ 1`, `fReactiveSFE n cfg F` is uniform strict PPT over
`(reactiveSFEPartyPort n, reactiveSFEBackPort n)` whenever `maxRounds` and `wIn` are
unary-to-binary, `wState` and `wOut` are unary-to-unary, and `F` is polynomial-time computable from
`(1^κ, u)` (static-corruption, pull-based word-port UC model; not ITM UC [Canetti2020]). -/
theorem fReactiveSFE_isPPT (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwState : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwIn : ComputableInPolyTime cfg.wIn encUnary encNat)
    (hwOut : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    (fReactiveSFE n cfg F).IsPPT (reactiveSFEPartyPort n) (reactiveSFEBackPort n) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    let dec := reactiveSFEStateDecoder m
    let pp := reactiveSFEPartyPort (m + 1)
    let bp := reactiveSFEBackPort (m + 1)
    have hca : ComputableInPolyTime
        (fun p : ℕ × Finset (Fin (m + 1)) => decide p.2.Nonempty)
        (encProd encUnary (encFinite (Finset (Fin (m + 1))))) encBool :=
      (ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.snd _ _).decide_eq' (.const ∅))).of_enc_eq fun ⟨_, C⟩ =>
        congrArg encBool (by by_cases h : C = ∅ <;> simp [h, ← Finset.ne_empty_iff_nonempty])
    refine ⟨{
      stateCodec := WordCodec.ofDecoder dec
      init := isPPTOn_iff_encoded.mp (encReactiveSFEState_mk_polyTime m
        (.fst _ _) (.const []) (.const []) (.const false) hca).isPPTOn
      onInput := IdealFunctionality.wordStep_isPPTOn dec _ _ (fun _ _ => rfl)
        (ReactiveSFEState.computable_onInput m hR hwState hwIn hwOut hF)
      onBackdoor := IdealFunctionality.wordStep_isPPTOn dec _ _ (fun _ _ => rfl)
        (ReactiveSFEState.computable_onBackdoor m hR)
      normalize := dec.computableInPolyTime.encoding_comp
      growth := fun req => 16 * ((pp.query (pp.queryDecoder.decode req)).length +
        (bp.query (bp.queryDecoder.decode req)).length) + (16 * (m + 1) + 32)
      growth_poly := ((PolyBounded.const 16).mul
        (pp.queryDecoder.computableInPolyTime.polyBounded_length.add
          bp.queryDecoder.computableInPolyTime.polyBounded_length)).add (.const _)
      preserve_onInput := fun _ s res hres => by
        dsimp only [fReactiveSFE, StateT.run, pp, bp] at hres ⊢
        supp_cases hres
        exact (length_reactiveSFE_onInput_le cfg F _ s).trans (by omega)
      preserve_onBackdoor := fun _ s res hres => by
        dsimp only [fReactiveSFE, StateT.run, pp, bp] at hres ⊢
        supp_cases hres
        exact (length_reactiveSFE_onBackdoor_le cfg _ s).trans (by omega) }⟩

/-- For every fixed `n ≥ 1`, `fReactiveSFECircuitFamily n cfg C` is uniform strict PPT with
binary-output `cfg.maxRounds` and `cfg.wIn` and without a separate `cfg.wOut` hypothesis (derived
from `hwState` and `hC`). -/
theorem fReactiveSFECircuitFamily_isPPT (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwState : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwIn : ComputableInPolyTime cfg.wIn encUnary encNat)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (fReactiveSFECircuitFamily n cfg C).IsPPT (reactiveSFEPartyPort n) (reactiveSFEBackPort n) :=
  fReactiveSFE_isPPT n hR hwState hwIn (computable_reactiveSFE_wOut_of_code n hwState hC)
    (Cslib.Complexity.computableInPolyTime_evalCircuitOutputs
      (hC.comp (.fst encUnary encBits)) (.snd encUnary encBits))

/-! ### Reachable reply-length cap -/

private theorem reactiveSFE_onInput_reply_and_sec {n : ℕ} [NeZero n] (cfg : ReactiveSFEParams)
    (F : ℕ × List Bool → List Bool) (i : Fin n) (x : ReactiveSFEInput) (s : ReactiveSFEState n) :
    ((reactiveSFEPartyPort n).reply (s.onInput cfg F i x).1).length ≤ cfg.wOut s.secParam + 2 ∧
      (s.onInput cfg F i x).2.secParam = s.secParam := by
  change ((sfeFamilyPartyPort n).reply _).length ≤ _ ∧ _
  rw [length_sfeFamilyPartyPort_reply]
  cases x <;> dsimp only [ReactiveSFEState.onInput] <;> split_ifs <;> simp

/-- Uniform reachable `Computational.ReplyCap` for statically routed `fReactiveSFE n cfg F`
whenever `cfg.wOut` is `PolynomiallyBounded` (no assumption on `maxRounds`, `wState`, `wIn`, or
`F`), for every corruption set and environment. -/
theorem fReactiveSFE_replyCap (n : ℕ) [NeZero n] (cfg : ReactiveSFEParams)
    (F : ℕ × List Bool → List Bool) (hwOut : PolynomiallyBounded cfg.wOut)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) :
    Computational.ReplyCap
      (fun κ set => corruptRouter set ((fReactiveSFE n cfg F).toProtocol κ set))
      WordInterface.empty (reactiveSFEPartyPort n) (reactiveSFEIdealNetPort n) Cset Z := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hwOut
  let cap : EnvParam → ℕ := fun e => max (c * (e.secParam + 1) ^ d + 2) (4 * n + 8) + 1
  refine ⟨cap, by realize_ppt [cap], fun e _ oracle sO s0 hs0 => ?_⟩
  have hs0' : s0 = ({ secParam := e.secParam, canAbort := decide Cset.Nonempty } :
      ReactiveSFEState n) := (PMF.mem_support_pure_iff _ _).mp hs0
  subst hs0'
  refine RepliesFitOn.of_inv _ WordInterface.empty
    (WordInterface.protocol (reactiveSFEPartyPort n) (reactiveSFEIdealNetPort n))
    e.replyBound (cap e) (fun s : ReactiveSFEState n => s.secParam = e.secParam)
    (fun q (s : ReactiveSFEState n) y hs hy => ?_) oracle (Z e.secParam e.aux) _ rfl sO
  have hle := hcd e.secParam
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · by_cases hi : i ∈ Cset
    · rw [corruptRouter_handle_inl_of_mem Cset _ hi] at hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact ⟨Nat.zero_le _, hs⟩
    · rw [corruptRouter_handle_inl_of_notMem Cset _ hi] at hy
      change y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty e.replyBound
        (ProbOracleComp.sample (pure (s.onInput cfg F i x)))) at hy
      rw [ProbOracleComp.sample_pure] at hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      obtain ⟨hr, hsec⟩ := reactiveSFE_onInput_reply_and_sec cfg F i x s
      rw [hs] at hr
      exact ⟨by
        dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net, cap]
        omega, hsec.trans hs⟩
  · by_cases hi : i ∈ Cset
    · rw [corruptRouter_handle_inr_inl_of_mem Cset _ hi] at hy
      change y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty e.replyBound
        (pure (Sum.inl (s.onInput cfg F i x).1, (s.onInput cfg F i x).2))) at hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      obtain ⟨hr, hsec⟩ := reactiveSFE_onInput_reply_and_sec cfg F i x s
      rw [hs] at hr
      refine ⟨?_, hsec.trans hs⟩
      change (encSum (reactiveSFEPartyPort n).reply (reactiveSFEBackPort n).reply
        (Sum.inl _)).length ≤ cap e
      enc_len [cap]
    · rw [corruptRouter_handle_inr_inl_of_notMem Cset _ hi] at hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      refine ⟨?_, hs⟩
      change (encSum (sfeFamilyPartyPort n).reply (reactiveSFEBackPort n).reply
        (Sum.inl none)).length ≤ cap e
      enc_len [length_sfeFamilyPartyPort_reply, cap]
  · rw [corruptRouter_handle_inr_inr] at hy
    change y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty e.replyBound
      (pure (Sum.inr (s.onBackdoor cfg bq).1, (s.onBackdoor cfg bq).2))) at hy
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    have hr := length_sfeBackPort_reply_le n (s.onBackdoor cfg bq).1
    have hsec : (s.onBackdoor cfg bq).2.secParam = s.secParam := by
      cases bq <;> dsimp only [ReactiveSFEState.onBackdoor] <;> split_ifs <;> rfl
    refine ⟨?_, hsec.trans hs⟩
    change (encSum (reactiveSFEPartyPort n).reply (sfeBackPort n).reply (Sum.inr _)).length ≤ cap e
    enc_len [cap]

end Cslib.Crypto.Protocols.UC

end
