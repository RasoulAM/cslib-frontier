/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncNet
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Zero-Error Bounds and Separations for `fSyncNet`

This module gives **original library characterizations** (no cited theorem) for the `n`-party
synchronous authenticated-round and round-`0` public-key-registration hybrid functionality
`fSyncNet` (`CslibFrontier.Crypto.Protocols.UC.Functionality.SyncNet`), in the static-corruption,
call-bounded, pull-port UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean` (`#6043`, `#11047`). Per-activation and full
execution call budgets follow directly from `fSyncNet_polyBounded` together with
`isBounded_execMachine` and `isQueryBounded_exec`.

* **Non-interfering monitor and faithfulness (`fSyncNetMonitor`, `exec_fSyncNetMonitor_eq`).**
  `fSyncNetMonitor n rounds W` tracks four sticky failure events:
  `SyncNetSecurityEvent.pkiViolation`
  (first-write-wins overwrite, post-round-`0` key mutation, or cross-party/cross-round directory
  disagreement for `r > 0`), `SyncNetSecurityEvent.unauthDelivery` (delivering a packet absent from
  the recorded round-`(r - 1)` honest outbox union), `SyncNetSecurityEvent.roundInconsistency`
  (round bounds, empty round-`0` inbox, same-round inbox stability, and honest-outbox delivery),
  and `SyncNetSecurityEvent.stateViolation` (corruption-set drift, round-step monotonicity,
  within-round `ready`/`outbox`/`injected` monotonicity, and empty round-`0` previous buffers).
* **Lifted PKI/state invariants and `0`-error `Game.SuccWithin` bounds.** Pure transition lemmas
  lift along arbitrary `execMachine` executions (`execMachine_fSyncNet_corrupt_eq`,
  `execMachine_fSyncNet_pks_mono`, `execMachine_fSyncNet_pks_frozen_of_pos`,
  `execMachine_fSyncNet_round_mono`). Over arbitrary `{Resource : Type*}` and `Within`,
  `fSyncNet_pkiConsistency_succWithin`, `fSyncNet_roundConsistent_succWithin`, and
  `fSyncNet_stateMonotone_succWithin` prove unconditional `0`-error security for all `C`, while
  `fSyncNet_honestOrigin_succWithin` proves `0`-error honest-sender authenticity whenever `C = ∅`.
* **Sharp spoofing separation (`q = 3` vs. `q = 4`).** For any `rounds : ℕ` and any `C` with an
  honest party `i₀ ∉ C`, every dummy-adversary environment making at most `3` external queries (even
  with arbitrary private coins) hits `.unauthDelivery` with probability `0`
  (`fSyncNet_unauthDelivery_within_three_succWithin`). Conversely, the `4`-call environment
  `syncNetSpoofAttackEnv` injects a spoofed packet to honest party `0` against `fSyncNet 2 1 Bool`
  at `C = {1}`, winning `.unauthDelivery` with probability `1`
  (`not_fSyncNet_unauthDelivery_corrupt_succWithin_lt`), and fails `IsQueryBounded 3`
  (`syncNetSpoofAttackEnv_not_isQueryBounded_three`).
* **Inline boundary and non-vacuity checks.** Concise inline `private example`s at the bottom of
  this file check the `q = 3` vs. `q = 4` `ucWithinCalls` boundary, unready barrier blocking, honest
  union delivery with round-`2` previous-buffer eviction and terminal barrier rejection, round-`0`
  first-write-wins overwrite rejection, rogue-key copying under `C = {1}`, post-round-`0`
  registration freeze on an unset `none` slot, and `true`-returning inputs for `pkiStepBad` and
  `syncNetStepBad`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncNetSecurityEvent`, `Cslib.Crypto.Protocols.UC.pkiStepBad`,
  `Cslib.Crypto.Protocols.UC.syncNetStepBad`, `Cslib.Crypto.Protocols.UC.SyncNetMonitorState`,
  `Cslib.Crypto.Protocols.UC.SyncNetMonitorState.event`,
  `Cslib.Crypto.Protocols.UC.SyncNetMonitorState.input`,
  `Cslib.Crypto.Protocols.UC.SyncNetMonitorState.backdoor`,
  `Cslib.Crypto.Protocols.UC.fSyncNetMonitor`: monitor predicates and ghost-instrumented wrapper.
* `Cslib.Crypto.Protocols.UC.syncNetEventGame`: concrete game running `execMachine` on
  `fSyncNetMonitor` and reading the selected `SyncNetSecurityEvent` flag.
* `Cslib.Crypto.Protocols.UC.syncNetSpoofAttackEnv`: `4`-call spoofing attack environment against
  `fSyncNet 2 1 Bool` at `C = {1}`.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fSyncNetMonitor_eq`,
  `Cslib.Crypto.Protocols.UC.syncNetEventGame_dummyAdversary`: faithfulness and dummy collapse.
* `Cslib.Crypto.Protocols.UC.execMachine_fSyncNet_corrupt_eq`,
  `Cslib.Crypto.Protocols.UC.execMachine_fSyncNet_pks_mono`,
  `Cslib.Crypto.Protocols.UC.execMachine_fSyncNet_pks_frozen_of_pos`,
  `Cslib.Crypto.Protocols.UC.execMachine_fSyncNet_round_mono`: lifted state/PKI invariants.
* `Cslib.Crypto.Protocols.UC.pkiStepBad_onInput_false`,
  `Cslib.Crypto.Protocols.UC.pkiStepBad_onBackdoor_false`,
  `Cslib.Crypto.Protocols.UC.syncNetStepBad_onInput_false`,
  `Cslib.Crypto.Protocols.UC.syncNetStepBad_onBackdoor_false`: step-monitor soundness.
* `Cslib.Crypto.Protocols.UC.syncNetEventGame_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fSyncNet_pkiConsistency_succWithin`,
  `Cslib.Crypto.Protocols.UC.fSyncNet_honestOrigin_succWithin`,
  `Cslib.Crypto.Protocols.UC.fSyncNet_roundConsistent_succWithin`,
  `Cslib.Crypto.Protocols.UC.fSyncNet_stateMonotone_succWithin`: `0`-error concrete guarantees.
* `Cslib.Crypto.Protocols.UC.fSyncNet_unauthDelivery_within_three_succWithin`,
  `Cslib.Crypto.Protocols.UC.syncNetSpoofAttackEnv_ucWithinCalls`,
  `Cslib.Crypto.Protocols.UC.syncNetSpoofAttackEnv_not_isQueryBounded_three`,
  `Cslib.Crypto.Protocols.UC.syncNetEventGame_spoofAttackEnv_eq_pure_true`,
  `Cslib.Crypto.Protocols.UC.not_fSyncNet_unauthDelivery_corrupt_succWithin_lt`: `q = 3` vs. `q = 4`
  spoofing separation.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4 (pp. 661–663): synchronous authenticated-round communication context.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC hybrid
  functionalities and static corruptions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. Pure state and PKI monotonicity lemmas -/

/-- `SyncNetState.onInput` preserves `corrupt`. -/
@[simp] theorem SyncNetState.onInput_corrupt {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (i : Fin n) (x : SyncNetIn W) (s : SyncNetState n W) :
    (s.onInput rounds i x).2.corrupt = s.corrupt := by
  cases x with
  | registerKey pk => exact s.registerKey_corrupt i pk
  | readInbox => rfl
  | sendRound r pkts =>
    dsimp only [SyncNetState.onInput]
    split_ifs <;> rfl

/-- `SyncNetState.onBackdoor` preserves `corrupt`. -/
@[simp] theorem SyncNetState.onBackdoor_corrupt {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (q : SyncNetBackQ n W) (s : SyncNetState n W) :
    (s.onBackdoor rounds q).2.corrupt = s.corrupt := by
  cases q <;> dsimp only [SyncNetState.onBackdoor] <;> split_ifs <;> rfl

/-- `SyncNetState.onInput` preserves `currentRound`. -/
@[simp] theorem SyncNetState.onInput_currentRound {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (i : Fin n) (x : SyncNetIn W) (s : SyncNetState n W) :
    (s.onInput rounds i x).2.currentRound = s.currentRound := by
  cases x with
  | registerKey pk => exact s.registerKey_currentRound i pk
  | readInbox => rfl
  | sendRound r pkts =>
    dsimp only [SyncNetState.onInput]
    split_ifs <;> rfl

/-- `SyncNetState.onInput` never overwrites an already-registered public key. -/
theorem SyncNetState.onInput_pks_mono {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (i j : Fin n) (x : SyncNetIn W) {s : SyncNetState n W}
    {pk₀ : List Bool} (h : s.pks j = some pk₀) :
    (s.onInput rounds i x).2.pks j = some pk₀ := by
  cases x with
  | registerKey pk => exact s.registerKey_pks_mono i j pk pk₀ h
  | readInbox => exact h
  | sendRound r pkts =>
    dsimp only [SyncNetState.onInput]
    split_ifs <;> exact h

/-- `SyncNetState.onBackdoor` leaves `currentRound` either unchanged or incremented by `1`, and
preserves `currentRound ≤ rounds`. -/
theorem SyncNetState.onBackdoor_currentRound_step {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (q : SyncNetBackQ n W) (s : SyncNetState n W) :
    s.currentRound ≤ (s.onBackdoor rounds q).2.currentRound ∧
      (s.onBackdoor rounds q).2.currentRound ≤ s.currentRound + 1 ∧
      (s.currentRound ≤ rounds → (s.onBackdoor rounds q).2.currentRound ≤ rounds) := by
  cases q <;> dsimp only [SyncNetState.onBackdoor] <;>
    first | (split_ifs <;> dsimp only <;> omega) | omega

/-! ### 2. Ghost-instrumented monitor `fSyncNetMonitor` and faithfulness -/

/-- Security, PKI, delivery, and state-consistency events monitored on `fSyncNetMonitor`:
* `pkiViolation`: first-write-wins key overwrite, post-round-`0` key mutation, or `readInbox`
  directory disagreement across observations with `r > 0`.
* `unauthDelivery`: `readInbox` at `r > 0` delivering a packet absent from `honestSent (r - 1)`.
* `roundInconsistency`: round index exceeding `rounds`, non-empty round-`0` inbox, differing
  repeated `readInbox` replies for the same `(r, i)`, or missing `honestSent (r - 1)` packets.
* `stateViolation`: corruption-set mutation, invalid round step, within-round `ready`/`outbox`/
  `injected` regression, or non-empty previous-round buffers at round `0`. -/
inductive SyncNetSecurityEvent : Type
  | pkiViolation
  | unauthDelivery
  | roundInconsistency
  | stateViolation
  deriving DecidableEq, Repr

/-- Decidable single-step check for PKI first-write-wins overwrite or post-round-`0` mutation. -/
@[expose] def pkiStepBad {n : ℕ} {W : Type} (s net' : SyncNetState n W) : Bool :=
  (List.finRange n).any (fun i =>
    match s.pks i with
    | some pk => decide (net'.pks i ≠ some pk)
    | none => false) ||
  (decide (0 < s.currentRound) && (List.finRange n).any fun i => decide (net'.pks i ≠ s.pks i))

/-- Decidable single-step check for `corrupt` stability, round monotonicity and bound `rounds`,
within-round `ready`/`outbox`/`injected` monotonicity, and empty round-`0` previous buffers. -/
@[expose] def syncNetStepBad {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (s net' : SyncNetState n W) : Bool :=
  decide (net'.corrupt ≠ s.corrupt) ||
  !decide (s.currentRound ≤ net'.currentRound ∧ net'.currentRound ≤ s.currentRound + 1 ∧
    net'.currentRound ≤ rounds) ||
  (net'.currentRound == s.currentRound &&
    decide (∃ i : Fin n,
      (s.ready i = true ∧ (net'.ready i = false ∨ net'.outbox i ≠ s.outbox i)) ∨
      ¬ s.injected i ⊆ net'.injected i)) ||
  (net'.currentRound == 0 &&
    (decide (net'.prevHonest ≠ ∅) || decide (∃ i : Fin n, net'.prevInjected i ≠ ∅)))

/-- State of `fSyncNetMonitor`: the underlying `SyncNetState`, observed `readInbox` snapshots,
first frozen PKI directory observed at `r > 0`, recorded honest outbox batches per round, and
sticky failure flags. -/
structure SyncNetMonitorState (n : ℕ) (W : Type) : Type where
  /-- The underlying `fSyncNet` state. -/
  net : SyncNetState n W
  /-- Previous `(round, party, prev)` replies observed via `readInbox`. -/
  seenInboxes : List (ℕ × Fin n × Finset W) := []
  /-- First public-key directory observed via `readInbox` at any round `r > 0`. -/
  frozenPks : Option (Fin n → Option (List Bool)) := none
  /-- Union of packet batches submitted by honest parties during each round. -/
  honestSent : ℕ → Finset W := fun _ => ∅
  /-- Sticky flag for PKI monotonicity, freeze, or post-round-`0` agreement failure. -/
  pkiViolation : Bool := false
  /-- Sticky flag for delivering a packet absent from `honestSent (r - 1)` at `r > 0`. -/
  unauthDelivery : Bool := false
  /-- Sticky flag for round-bound, empty-round-`0`, stability, or honest-delivery failure. -/
  roundInconsistency : Bool := false
  /-- Sticky flag for step-level corruption, round, monotonicity, or buffer-init failure. -/
  stateViolation : Bool := false

/-- Read the Boolean failure flag selected by `ev` from `SyncNetMonitorState`. -/
@[expose] def SyncNetMonitorState.event {n : ℕ} {W : Type} (s : SyncNetMonitorState n W) :
    SyncNetSecurityEvent → Bool
  | .pkiViolation => s.pkiViolation
  | .unauthDelivery => s.unauthDelivery
  | .roundInconsistency => s.roundInconsistency
  | .stateViolation => s.stateViolation

/-- Party-port transition of `fSyncNetMonitor`: outputs and `net` transitions match
`SyncNetState.onInput`, while updating all monitor snapshots and sticky flags. -/
@[expose] def SyncNetMonitorState.input {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (i : Fin n) (x : SyncNetIn W) (s : SyncNetMonitorState n W) :
    Option (SyncNetOut n W) × SyncNetMonitorState n W :=
  let (out, net') := s.net.onInput rounds i x
  let pkiS := s.pkiViolation || pkiStepBad s.net net'
  let stS := s.stateViolation || syncNetStepBad rounds s.net net'
  match x with
  | .registerKey _ => (out, { s with net := net', pkiViolation := pkiS, stateViolation := stS })
  | .readInbox =>
    match out with
    | some (.inbox r _ pks prev) =>
      let pkiR := pkiS ||
        match s.frozenPks with
        | none => false
        | some pks₀ => decide (0 < r ∧ ∃ j : Fin n, pks j ≠ pks₀ j)
      let unauthR := s.unauthDelivery ||
        decide (0 < r ∧ ∃ pkt ∈ prev, pkt ∉ s.honestSent (r - 1))
      let roundR := s.roundInconsistency || !decide (r ≤ rounds) ||
        (r == 0 && decide (prev ≠ ∅)) ||
        (s.seenInboxes.any fun (r₀, i₀, prev₀) => r₀ == r && i₀ == i && decide (prev₀ ≠ prev)) ||
        (0 < r && !decide (s.honestSent (r - 1) ⊆ prev))
      let frozen' := if 0 < r then s.frozenPks.or (some pks) else s.frozenPks
      (out, { s with
        net := net'
        seenInboxes := (r, i, prev) :: s.seenInboxes
        frozenPks := frozen'
        pkiViolation := pkiR
        unauthDelivery := unauthR
        roundInconsistency := roundR
        stateViolation := stS })
    | _ => (out, { s with net := net', pkiViolation := pkiS, stateViolation := stS })
  | .sendRound r pkts =>
    let sent' :=
      if i ∉ s.net.corrupt ∧ r = s.net.currentRound ∧ s.net.currentRound < rounds ∧
          s.net.ready i = false then
        Function.update s.honestSent s.net.currentRound (pkts ∪ s.honestSent s.net.currentRound)
      else s.honestSent
    (out, { s with net := net', honestSent := sent', pkiViolation := pkiS, stateViolation := stS })

/-- Backdoor transition of `fSyncNetMonitor`, delegating directly to `SyncNetState.onBackdoor`
and updating the step-level PKI and state flags. -/
@[expose] def SyncNetMonitorState.backdoor {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (q : SyncNetBackQ n W) (s : SyncNetMonitorState n W) :
    SyncNetBackR W × SyncNetMonitorState n W :=
  let (r, net') := s.net.onBackdoor rounds q
  (r, { s with
    net := net'
    pkiViolation := s.pkiViolation || pkiStepBad s.net net'
    stateViolation := s.stateViolation || syncNetStepBad rounds s.net net' })

/-- Ghost-instrumented version of `fSyncNet`: outputs and `net` transitions match `fSyncNet`
verbatim while recording the four sticky failure flags. -/
@[expose] def fSyncNetMonitor (n rounds : ℕ) (W : Type) [DecidableEq W] :
    IdealFunctionality n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W) where
  State := SyncNetMonitorState n W
  init _ C := pure { net := { corrupt := C } }
  onInput i x s := pure (SyncNetMonitorState.input rounds i x s)
  onBackdoor q s := pure (SyncNetMonitorState.backdoor rounds q s)

/-- Concrete security game running `execMachine (fSyncNetMonitor n rounds W).toProtocol A κ C` on
environment `Z` and reading the Boolean failure flag `ev`. -/
@[expose] noncomputable def syncNetEventGame {n : ℕ} {W AdvQ AdvR : Type} [DecidableEq W]
    (rounds : ℕ) (ev : SyncNetSecurityEvent)
    (A : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W) AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n (SyncNetIn W) (SyncNetOut n W) AdvQ AdvR) (κ : ℕ) : Game :=
  let F := fSyncNetMonitor n rounds W
  ((ProbComp.eval (execMachine F.toProtocol A κ C).init).bind fun st₀ =>
    (Machine.closeEval ((execMachine F.toProtocol A κ C).runFrom (Z κ z) st₀)).map
      fun (_, (_, s)) => s.event ev)

/-- `fSyncNetMonitor` has the exact same `exec` distribution as `fSyncNet` for every adversary `A`,
corruption set `C`, environment `Z`, security parameter `κ`, and auxiliary input `z`. -/
theorem exec_fSyncNetMonitor_eq {n rounds : ℕ} {W AdvQ AdvR : Type} [DecidableEq W]
    (A : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (SyncNetIn W) (SyncNetOut n W) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fSyncNetMonitor n rounds W).toProtocol A C Z κ z =
      exec (fSyncNet n rounds W).toProtocol A C Z κ z := by
  refine exec_eq_of_protocol_map_state _ _ A C Z κ z SyncNetMonitorState.net
    (by simp [IdealFunctionality.toProtocol, fSyncNet, fSyncNetMonitor]) fun q s => ?_
  rcases q with ⟨i, x⟩ | bq <;>
    simp only [IdealFunctionality.toProtocol, fSyncNet, fSyncNetMonitor, StateT.run,
      ProbOracleComp.sample_pure, map_pure]
  · cases x <;> rfl
  · rfl

/-- Simplifying `syncNetEventGame` against `dummyAdversary` collapses `execMachine` directly to
running `Z` against `corruptRouter C ((fSyncNetMonitor n rounds W).toProtocol κ C)`. -/
theorem syncNetEventGame_dummyAdversary {n rounds : ℕ} {W : Type} [DecidableEq W]
    (ev : SyncNetSecurityEvent) (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n (SyncNetIn W) (SyncNetOut n W)
      (RoutedNetQ n (SyncNetIn W) (SyncNetBackQ n W))
      (RoutedNetR (SyncNetOut n W) (SyncNetBackR W))) (κ : ℕ) :
    syncNetEventGame rounds ev (dummyAdversary n _ _) C z Z κ =
      (Machine.closeEval
        ((corruptRouter C ((fSyncNetMonitor n rounds W).toProtocol κ C)).runFrom
          (Z κ z) { net := { corrupt := C } })).map
        fun res => res.2.event ev := by
  refine (eval_execMachine_dummyAdversary_runFrom (fSyncNetMonitor n rounds W).toProtocol κ C
    (Z κ z) (fun res => res.2.event ev)).trans ?_
  simp only [IdealFunctionality.toProtocol, fSyncNetMonitor, ProbComp.eval_pure, PMF.pure_bind]
  rfl

/-! ### 3. Lifted `execMachine` PKI and state invariants -/

/-- `corrupt` is invariant across arbitrary `execMachine` executions over `fSyncNet`. -/
theorem execMachine_fSyncNet_corrupt_eq {n rounds κ : ℕ} {W AdvQ AdvR α : Type} [DecidableEq W]
    (A : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W) AdvQ AdvR)
    (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n (SyncNetIn W) (SyncNetOut n W) AdvQ AdvR) α)
    (st₀ : (execMachine (fSyncNet n rounds W).toProtocol A κ C).State)
    {a : α} {st₁ : (execMachine (fSyncNet n rounds W).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fSyncNet n rounds W).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.corrupt = st₀.2.corrupt :=
  (execMachine_ideal_rel_of_pure (fSyncNet n rounds W) A κ C
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun s₀ s₁ => s₁.corrupt = s₀.corrupt)
    (fun _ => rfl) (fun h12 h23 => h23.trans h12)
    (fun i x s => s.onInput_corrupt rounds i x)
    (fun q s => s.onBackdoor_corrupt rounds q) prog st₀ hx)

/-- First-write-wins PKI monotonicity lifted across arbitrary `execMachine` executions over
`fSyncNet`. -/
theorem execMachine_fSyncNet_pks_mono {n rounds κ : ℕ} {W AdvQ AdvR α : Type} [DecidableEq W]
    (A : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W) AdvQ AdvR)
    (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n (SyncNetIn W) (SyncNetOut n W) AdvQ AdvR) α)
    (st₀ : (execMachine (fSyncNet n rounds W).toProtocol A κ C).State)
    {a : α} {st₁ : (execMachine (fSyncNet n rounds W).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fSyncNet n rounds W).toProtocol A κ C).runFrom prog st₀)).support)
    {j : Fin n} {pk₀ : List Bool} (hp : st₀.2.pks j = some pk₀) :
    st₁.2.pks j = some pk₀ :=
  execMachine_ideal_rel_of_pure (fSyncNet n rounds W) A κ C
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun s₀ s₁ => ∀ j pk₀, s₀.pks j = some pk₀ → s₁.pks j = some pk₀)
    (fun _ _ _ h => h) (fun h12 h23 j pk₀ h => h23 j pk₀ (h12 j pk₀ h))
    (fun i x s j _ h => s.onInput_pks_mono rounds i j x h)
    (fun q s j _ h => by simpa [s.onBackdoor_pks rounds q] using h)
    prog st₀ hx j pk₀ hp

/-- Round monotonicity and upper bound `rounds` lifted across arbitrary `execMachine` executions
over `fSyncNet`. -/
theorem execMachine_fSyncNet_round_mono {n rounds κ : ℕ} {W AdvQ AdvR α : Type} [DecidableEq W]
    (A : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W) AdvQ AdvR)
    (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n (SyncNetIn W) (SyncNetOut n W) AdvQ AdvR) α)
    {st₀ : (execMachine (fSyncNet n rounds W).toProtocol A κ C).State}
    (hr₀ : st₀.2.currentRound ≤ rounds)
    {a : α} {st₁ : (execMachine (fSyncNet n rounds W).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fSyncNet n rounds W).toProtocol A κ C).runFrom prog st₀)).support) :
    st₀.2.currentRound ≤ st₁.2.currentRound ∧ st₁.2.currentRound ≤ rounds :=
  execMachine_ideal_rel_of_pure (fSyncNet n rounds W) A κ C
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun s₀ s₁ => s₀.currentRound ≤ rounds → s₀.currentRound ≤ s₁.currentRound ∧
      s₁.currentRound ≤ rounds)
    (fun _ h => ⟨le_rfl, h⟩)
    (fun h12 h23 h =>
      let ⟨l1, u1⟩ := h12 h
      let ⟨l2, u2⟩ := h23 u1
      ⟨l1.trans l2, u2⟩)
    (fun i x s h => by
      simp only [s.onInput_currentRound rounds i x]
      exact ⟨le_rfl, h⟩)
    (fun q s h =>
      let ⟨l, _, u⟩ := s.onBackdoor_currentRound_step rounds q
      ⟨l, u h⟩)
    prog st₀ hx hr₀

/-- Once `0 < st₀.2.currentRound`, the public-key directory `pks` is completely frozen across
arbitrary `execMachine` executions over `fSyncNet`. -/
theorem execMachine_fSyncNet_pks_frozen_of_pos {n rounds κ : ℕ} {W AdvQ AdvR α : Type}
    [DecidableEq W]
    (A : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W) AdvQ AdvR)
    (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n (SyncNetIn W) (SyncNetOut n W) AdvQ AdvR) α)
    {st₀ : (execMachine (fSyncNet n rounds W).toProtocol A κ C).State}
    (hr₀ : 0 < st₀.2.currentRound)
    {a : α} {st₁ : (execMachine (fSyncNet n rounds W).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fSyncNet n rounds W).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.pks = st₀.2.pks :=
  execMachine_ideal_rel_of_pure (fSyncNet n rounds W) A κ C
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun s₀ s₁ => 0 < s₀.currentRound → s₀.currentRound ≤ s₁.currentRound ∧ s₁.pks = s₀.pks)
    (fun _ _ => ⟨le_rfl, rfl⟩)
    (fun h12 h23 h =>
      let ⟨l1, p1⟩ := h12 h
      let ⟨l2, p2⟩ := h23 (Nat.lt_of_lt_of_le h l1)
      ⟨l1.trans l2, p2.trans p1⟩)
    (fun i x s h => ⟨by simp [s.onInput_currentRound rounds i x],
      s.onInput_pks_of_pos rounds i x h⟩)
    (fun q s _ => ⟨(s.onBackdoor_currentRound_step rounds q).1, s.onBackdoor_pks rounds q⟩)
    prog st₀ hx hr₀ |>.2

/-! ### 4. Invariant lifting and unconditional zero-error `Game.SuccWithin` bounds -/

private structure SyncNetMonitorInv {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (checkEmpty : Bool) (s : SyncNetMonitorState n W) : Prop where
  rounds_le : s.net.currentRound ≤ rounds
  empty_corrupt : checkEmpty = true → s.net.corrupt = ∅
  round0_prev : s.net.currentRound = 0 →
    s.net.prevHonest = ∅ ∧ ∀ i, s.net.prevInjected i = ∅
  empty_prevInjected : s.net.corrupt = ∅ →
    (∀ i, s.net.injected i = ∅) ∧ (∀ i, s.net.prevInjected i = ∅)
  ready_false_outbox : ∀ p, s.net.ready p = false → s.net.outbox p = ∅
  frozen_eq : ∀ pks₀, s.frozenPks = some pks₀ → 0 < s.net.currentRound ∧ s.net.pks = pks₀
  seen_eq : ∀ ⦃r i prev⦄, (r, i, prev) ∈ s.seenInboxes →
    r ≤ s.net.currentRound ∧
    (r = s.net.currentRound → prev = if r = 0 then ∅ else s.net.prevInbox i)
  honestSent_cur :
    s.honestSent s.net.currentRound = honestOutboxPkts s.net.corrupt s.net.outbox
  honestSent_prev : 0 < s.net.currentRound →
    s.honestSent (s.net.currentRound - 1) = s.net.prevHonest
  honestSent_above : ∀ ⦃r⦄, s.net.currentRound < r → s.honestSent r = ∅
  pki_false : s.pkiViolation = false
  unauth_false : checkEmpty = true → s.unauthDelivery = false
  round_false : s.roundInconsistency = false
  state_false : s.stateViolation = false

private theorem syncNetMonitorInv_init {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) {checkEmpty : Bool} {C : Finset (Fin n)} (hC : checkEmpty = true → C = ∅) :
    SyncNetMonitorInv rounds checkEmpty ({ net := { corrupt := C } } : SyncNetMonitorState n W) :=
  ⟨Nat.zero_le _, hC, fun _ => ⟨rfl, fun _ => rfl⟩, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h),
    Finset.ext fun _ => by simp [mem_honestOutboxPkts_iff], fun h => absurd h (Nat.not_lt_zero _),
    fun _ _ => rfl, rfl, fun _ => rfl, rfl, rfl⟩

/-- Every party-input step of `SyncNetState.onInput` preserves `pkiStepBad = false`. -/
theorem pkiStepBad_onInput_false {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (i : Fin n) (x : SyncNetIn W) {s : SyncNetState n W} :
    pkiStepBad s (s.onInput rounds i x).2 = false := by
  dsimp only [pkiStepBad]
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro j _
    cases hp : s.pks j with
    | none => simp
    | some pk => simp [s.onInput_pks_mono rounds i j x hp]
  · rw [Bool.and_eq_false_iff]
    by_cases hr : 0 < s.currentRound
    · refine Or.inr ?_
      rw [List.any_eq_false]
      intro j _
      simp [congrFun (s.onInput_pks_of_pos rounds i x hr) j]
    · exact Or.inl (decide_eq_false hr)

/-- Every backdoor step of `SyncNetState.onBackdoor` preserves `pkiStepBad = false`. -/
theorem pkiStepBad_onBackdoor_false {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (q : SyncNetBackQ n W) (s : SyncNetState n W) :
    pkiStepBad s (s.onBackdoor rounds q).2 = false := by
  have hp := s.onBackdoor_pks rounds q
  dsimp only [pkiStepBad]
  rw [hp, Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro j _
    cases s.pks j <;> simp
  · rw [Bool.and_eq_false_iff]
    refine Or.inr ?_
    rw [List.any_eq_false]
    intro j _
    simp

/-- Every party-input step of `SyncNetState.onInput` preserves `syncNetStepBad = false` whenever
`s.currentRound ≤ rounds` and round-`0` previous buffers are empty. -/
theorem syncNetStepBad_onInput_false {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (i : Fin n) (x : SyncNetIn W) {s : SyncNetState n W}
    (hr : s.currentRound ≤ rounds) (h0 : s.currentRound = 0 →
      s.prevHonest = ∅ ∧ ∀ j, s.prevInjected j = ∅) :
    syncNetStepBad rounds s (s.onInput rounds i x).2 = false := by
  dsimp only [syncNetStepBad]
  cases x with
  | registerKey pk =>
    simpa [SyncNetState.onInput, hr] using h0
  | readInbox => simpa [SyncNetState.onInput, hr] using h0
  | sendRound r pkts =>
    dsimp only [SyncNetState.onInput]
    split_ifs with hc
    · obtain ⟨_, _, _, hready⟩ := hc
      simp only [ne_eq, not_true_eq_false, decide_false, le_refl, Nat.le_add_right, hr, and_self,
        decide_true, Bool.not_true, Bool.false_or, beq_self_eq_true, Bool.true_and,
        Bool.or_eq_false_iff]
      refine ⟨decide_eq_false ?_, ?_⟩
      · rintro ⟨j, (⟨hrj, h1 | h2⟩ | hns)⟩
        · rcases eq_or_ne j i with rfl | hne
          · simp [hready] at hrj
          · rw [Function.update_of_ne hne] at h1
            exact Bool.false_ne_true (h1.symm.trans hrj)
        · rcases eq_or_ne j i with rfl | hne
          · simp [hready] at hrj
          · exact h2 (Function.update_of_ne hne pkts s.outbox)
        · exact hns
      · by_cases hcr : s.currentRound = 0
        · simp [hcr, (h0 hcr).1, (h0 hcr).2]
        · simp [hcr]
    · simpa [hr] using h0

/-- Every backdoor step of `SyncNetState.onBackdoor` preserves `syncNetStepBad = false` whenever
`s.currentRound ≤ rounds` and round-`0` previous buffers are empty. -/
theorem syncNetStepBad_onBackdoor_false {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (q : SyncNetBackQ n W) {s : SyncNetState n W}
    (hr : s.currentRound ≤ rounds) (h0 : s.currentRound = 0 →
      s.prevHonest = ∅ ∧ ∀ j, s.prevInjected j = ∅) :
    syncNetStepBad rounds s (s.onBackdoor rounds q).2 = false := by
  cases q with
  | inspectKey _ | inspectParty _ => simpa [SyncNetState.onBackdoor, syncNetStepBad, hr] using h0
  | inject recipient pkt =>
    dsimp only [SyncNetState.onBackdoor, syncNetStepBad]
    split_ifs
    · simp only [ne_eq, not_true_eq_false, decide_false, le_refl, Nat.le_add_right, hr, and_self,
        decide_true, Bool.not_true, Bool.false_or, beq_self_eq_true, Bool.true_and,
        Bool.or_eq_false_iff]
      refine ⟨decide_eq_false ?_, ?_⟩
      · rintro ⟨j, (⟨hrj, h1 | h2⟩ | hns)⟩
        · simp [hrj] at h1
        · exact h2
        · rcases eq_or_ne j recipient with rfl | hne
          · exact hns (by simp [Finset.subset_insert])
          · exact hns (by simp [hne])
      · by_cases hcr : s.currentRound = 0
        · simp [hcr, (h0 hcr).1, (h0 hcr).2]
        · simp [hcr]
    · simpa [hr] using h0
  | advanceRound =>
    dsimp only [SyncNetState.onBackdoor, syncNetStepBad]
    split_ifs with hc
    · simp [hc.1]
    · simpa [hr] using h0

private theorem syncNetMonitorInv_onInput {n rounds : ℕ} {W : Type} [DecidableEq W]
    {checkEmpty : Bool} (i : Fin n) (x : SyncNetIn W)
    {s : SyncNetMonitorState n W} (hs : SyncNetMonitorInv rounds checkEmpty s) :
    SyncNetMonitorInv rounds checkEmpty (SyncNetMonitorState.input rounds i x s).2 := by
  have hpk := Bool.or_eq_false_iff.mpr
    ⟨hs.pki_false, pkiStepBad_onInput_false rounds i x (s := s.net)⟩
  have hst := Bool.or_eq_false_iff.mpr
    ⟨hs.state_false, syncNetStepBad_onInput_false rounds i x hs.rounds_le hs.round0_prev⟩
  cases x <;> simp only [SyncNetMonitorState.input, SyncNetState.onInput] at hpk hst ⊢
  · simp only [SyncNetState.registerKey] at hpk hst ⊢
    split_ifs at hpk hst ⊢ with hc
    · exact { hs with
        frozen_eq := fun pks₀ hf => absurd (hc.1 ▸ (hs.frozen_eq pks₀ hf).1) (Nat.lt_irrefl 0)
        pki_false := hpk, state_false := hst }
    · exact { hs with pki_false := hpk, state_false := hst }
  · refine { hs with
      frozen_eq := fun pks₀ h => by
        have hfe := hs.frozen_eq
        split_ifs at h <;> cases hfr : s.frozenPks <;> grind
      seen_eq := fun _ _ _ hm => (List.mem_cons.1 hm).elim
        (fun heq => by
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨le_rfl, fun _ => rfl⟩) (hs.seen_eq ·)
      pki_false := by
        cases hf : s.frozenPks with
        | none => simp [hpk]
        | some pks₀ => simp [hpk, (hs.frozen_eq pks₀ hf).2]
      unauth_false := fun hc => by
        simp only [hs.unauth_false hc, Bool.false_or, decide_eq_false_iff_not, not_and, not_exists]
        intro hr pkt
        simp [hr.ne', SyncNetState.prevInbox, (hs.empty_prevInjected (hs.empty_corrupt hc)).2 i,
          hs.honestSent_prev hr]
      round_false := by
        simp only [hs.round_false, hs.rounds_le, decide_true, Bool.not_true, Bool.false_or,
          Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
          decide_eq_true_eq, List.any_eq_false, Prod.forall, Bool.and_eq_true, beq_iff_eq,
          not_and, ne_eq, not_not]
        refine ⟨⟨by by_cases h0 : s.net.currentRound = 0 <;> simp [h0],
          fun _ _ _ hm ⟨hr, hi⟩ => hr ▸ hi ▸ (hs.seen_eq hm).2 hr⟩, ?_⟩
        exact (lt_or_ge 0 s.net.currentRound).elim
          (fun hr => Or.inr (by simp [hr.ne', SyncNetState.prevInbox, hs.honestSent_prev hr]))
          (fun hr => Or.inl (Nat.not_lt.mpr hr))
      state_false := hst }
  · split_ifs at hpk hst ⊢ with hc
    · obtain ⟨hiC, _, _, hready⟩ := hc
      refine { hs with
        ready_false_outbox := fun p hp => by
          rcases eq_or_ne p i with rfl | hpi <;> simp_all [hs.ready_false_outbox]
        honestSent_cur := Finset.ext fun pkt => by
          have hi0 := hs.ready_false_outbox i hready
          simp only [Function.update_self, Finset.mem_union, hs.honestSent_cur,
            mem_honestOutboxPkts_iff, Function.update_apply]
          grind
        honestSent_prev := fun hr => by
          simpa [Nat.ne_of_lt (Nat.sub_lt hr Nat.zero_lt_one)] using hs.honestSent_prev hr
        honestSent_above := fun _ hr' => by simpa [Nat.ne_of_gt hr'] using hs.honestSent_above hr'
        pki_false := hpk, state_false := hst }
    · exact { hs with pki_false := hpk, state_false := hst }

private theorem syncNetMonitorInv_onBackdoor {n rounds : ℕ} {W : Type} [DecidableEq W]
    {checkEmpty : Bool} (q : SyncNetBackQ n W)
    {s : SyncNetMonitorState n W} (hs : SyncNetMonitorInv rounds checkEmpty s) :
    SyncNetMonitorInv rounds checkEmpty (SyncNetMonitorState.backdoor rounds q s).2 := by
  have hpk := Bool.or_eq_false_iff.mpr ⟨hs.pki_false, pkiStepBad_onBackdoor_false rounds q s.net⟩
  have hst := Bool.or_eq_false_iff.mpr
    ⟨hs.state_false, syncNetStepBad_onBackdoor_false rounds q hs.rounds_le hs.round0_prev⟩
  cases q with
  | inspectKey _ | inspectParty _ => exact { hs with pki_false := hpk, state_false := hst }
  | inject _ _ =>
    simp only [SyncNetMonitorState.backdoor, SyncNetState.onBackdoor] at hpk hst ⊢
    split_ifs at hpk hst ⊢ with hc
    · exact { hs with
        empty_prevInjected := fun hC => absurd hC hc.1.ne_empty
        pki_false := hpk, state_false := hst }
    · exact { hs with pki_false := hpk, state_false := hst }
  | advanceRound =>
    simp only [SyncNetMonitorState.backdoor, SyncNetState.onBackdoor] at hpk hst ⊢
    split_ifs at hpk hst ⊢ with hc
    · exact { hs with
        rounds_le := hc.1
        round0_prev := fun h => absurd h (Nat.succ_ne_zero _)
        empty_prevInjected := fun hC => ⟨fun _ => rfl, (hs.empty_prevInjected hC).1⟩
        ready_false_outbox := fun _ _ => rfl
        frozen_eq := fun pks₀ hf => ⟨Nat.succ_pos _, (hs.frozen_eq pks₀ hf).2⟩
        seen_eq := fun _ _ _ hm => ⟨Nat.le_succ_of_le (hs.seen_eq hm).1,
          fun heq => absurd (heq ▸ (hs.seen_eq hm).1) (Nat.not_succ_le_self _)⟩
        honestSent_cur := (hs.honestSent_above (Nat.lt_succ_self _)).trans
          (Finset.ext fun _ => by simp [mem_honestOutboxPkts_iff])
        honestSent_prev := fun _ => hs.honestSent_cur
        honestSent_above := fun _ hr => hs.honestSent_above (Nat.lt_trans (Nat.lt_succ_self _) hr)
        pki_false := hpk, state_false := hst }
    · exact { hs with pki_false := hpk, state_false := hst }

/-- Every monitored failure event under `fSyncNetMonitor` has exact distribution `PMF.pure false`
(assuming `C = ∅` for `.unauthDelivery`). -/
theorem syncNetEventGame_eq_pure_false {n rounds : ℕ} {W AdvQ AdvR : Type} [DecidableEq W]
    (ev : SyncNetSecurityEvent)
    (A : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W) AdvQ AdvR)
    {C : Finset (Fin n)} (hev : ev = .unauthDelivery → C = ∅)
    (z : List Bool) (Z : Environment n (SyncNetIn W) (SyncNetOut n W) AdvQ AdvR) (κ : ℕ) :
    syncNetEventGame rounds ev A C z Z κ = PMF.pure false :=
  execMachine_ideal_obs_eq_pure_false_of_inv (fSyncNetMonitor n rounds W) A κ C (Z κ z)
    (fun s => s.event ev) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (SyncNetMonitorInv rounds (decide (ev = .unauthDelivery)))
    (fun st₀ hst₀ => mem_support_execMachine_ideal_init_of_pure rfl hst₀ ▸
      syncNetMonitorInv_init rounds fun hc => hev (of_decide_eq_true hc))
    (fun i x _ => syncNetMonitorInv_onInput i x) (fun q _ => syncNetMonitorInv_onBackdoor q)
    fun _ hFinInv => by
      cases ev <;> first | exact hFinInv.pki_false | exact hFinInv.unauth_false rfl |
        exact hFinInv.round_false | exact hFinInv.state_false

/-- **Unconditional `0`-error PKI consistency of `fSyncNet`:** first-write-wins monotonicity,
post-round-`0` immutability, and cross-party/cross-round directory agreement at `r > 0`, across
arbitrary `A`, `C`, `z`, `Z`, `Resource`, and `Within`. -/
theorem fSyncNet_pkiConsistency_succWithin {n rounds : ℕ} {W AdvQ AdvR : Type}
    {Resource : Type*} [DecidableEq W]
    (A : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W) AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Within : ℕ → Resource → Environment n (SyncNetIn W) (SyncNetOut n W) AdvQ AdvR → Prop) :
    Game.SuccWithin (syncNetEventGame rounds .pkiViolation A C z) Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun κ _ Z _ =>
    syncNetEventGame_eq_pure_false .pkiViolation A (fun h => by cases h) z Z κ

/-- **Unconditional `0`-error honest-sender authenticity of `fSyncNet` when `C = ∅`:** every packet
delivered at round `r > 0` belongs to the recorded round-`(r - 1)` honest outbox union, across
arbitrary `A`, `z`, `Z`, `Resource`, and `Within`. -/
theorem fSyncNet_honestOrigin_succWithin {n rounds : ℕ} {W AdvQ AdvR : Type}
    {Resource : Type*} [DecidableEq W]
    (A : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W) AdvQ AdvR)
    (z : List Bool)
    (Within : ℕ → Resource → Environment n (SyncNetIn W) (SyncNetOut n W) AdvQ AdvR → Prop) :
    Game.SuccWithin (syncNetEventGame rounds .unauthDelivery A ∅ z) Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun κ _ Z _ =>
    syncNetEventGame_eq_pure_false .unauthDelivery A (fun _ => rfl) z Z κ

/-- **Unconditional `0`-error round and inbox consistency of `fSyncNet`:** round indices stay within
`rounds`, round-`0` inboxes stay empty, repeated `readInbox` calls in the same round agree, and
every packet sent by an honest party in round `r` is delivered in `readInbox` at round `r + 1`,
across arbitrary `A`, `C`, `z`, `Z`, `Resource`, and `Within`. -/
theorem fSyncNet_roundConsistent_succWithin {n rounds : ℕ} {W AdvQ AdvR : Type}
    {Resource : Type*} [DecidableEq W]
    (A : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W) AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Within : ℕ → Resource → Environment n (SyncNetIn W) (SyncNetOut n W) AdvQ AdvR → Prop) :
    Game.SuccWithin (syncNetEventGame rounds .roundInconsistency A C z) Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun κ _ Z _ =>
    syncNetEventGame_eq_pure_false .roundInconsistency A (fun h => by cases h) z Z κ

/-- **Unconditional `0`-error state monotonicity of `fSyncNet`:** `corrupt` stays fixed,
`currentRound` advances by `0` or `1` within `rounds`, within-round `ready`/`outbox`/`injected`
only grow monotonically, and round-`0` previous buffers remain empty, across arbitrary `A`, `C`,
`z`, `Z`, `Resource`, and `Within`. -/
theorem fSyncNet_stateMonotone_succWithin {n rounds : ℕ} {W AdvQ AdvR : Type}
    {Resource : Type*} [DecidableEq W]
    (A : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W) AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Within : ℕ → Resource → Environment n (SyncNetIn W) (SyncNetOut n W) AdvQ AdvR → Prop) :
    Game.SuccWithin (syncNetEventGame rounds .stateViolation A C z) Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun κ _ Z _ =>
    syncNetEventGame_eq_pure_false .stateViolation A (fun h => by cases h) z Z κ

/-! ### 5. Sharp spoofing separation (`q = 3` vs. `q = 4`) -/

private def unauthPotential {n : ℕ} {W : Type} [DecidableEq W]
    (i₀ : Fin n) (s : SyncNetMonitorState n W) : ℕ :=
  if s.unauthDelivery then 0
  else if ∃ i, s.net.prevInjected i ≠ ∅ then 1
  else (if s.net.ready i₀ then 0 else 1) + (if ∃ i, s.net.injected i ≠ ∅ then 0 else 1) + 2

private theorem unauthPotential_onInput {n rounds : ℕ} {W : Type} [DecidableEq W]
    {i₀ : Fin n} (i : Fin n) (x : SyncNetIn W) {s : SyncNetMonitorState n W}
    (hs : SyncNetMonitorInv rounds false s) :
    unauthPotential i₀ s ≤ unauthPotential i₀ (SyncNetMonitorState.input rounds i x s).2 + 1 := by
  cases x with
  | registerKey _ => simp [unauthPotential, SyncNetMonitorState.input, SyncNetState.onInput]
  | readInbox =>
    dsimp only [unauthPotential, SyncNetMonitorState.input, SyncNetState.onInput]
    by_cases hp : s.unauthDelivery = true ∨ ∃ j, s.net.prevInjected j ≠ ∅
    · rcases hp with h | h <;> simp only [h, ↓reduceIte] <;> split_ifs <;> omega
    · push Not at hp
      have hno : ¬ (0 < s.net.currentRound ∧ ∃ pkt ∈ (if s.net.currentRound = 0 then ∅ else
          s.net.prevInbox i), pkt ∉ s.honestSent (s.net.currentRound - 1)) := fun ⟨hr, _, hm, hn⟩ =>
        hn (by simpa [hr.ne', SyncNetState.prevInbox, hp.2 i, hs.honestSent_prev hr] using hm)
      rw [decide_eq_false hno]
      simp [hp.1, hp.2]
  | sendRound _ _ =>
    dsimp only [SyncNetMonitorState.input, SyncNetState.onInput]
    split_ifs <;> dsimp only [unauthPotential] <;> split_ifs <;> omega

private theorem unauthPotential_onBackdoor {n rounds : ℕ} {W : Type} [DecidableEq W]
    {i₀ : Fin n} {s : SyncNetMonitorState n W} (hi₀ : i₀ ∉ s.net.corrupt) (bq : SyncNetBackQ n W) :
    unauthPotential i₀ s ≤
      unauthPotential i₀ (SyncNetMonitorState.backdoor rounds bq s).2 + 1 := by
  cases bq with
  | inspectKey _ | inspectParty _ => exact Nat.le_succ _
  | inject _ _ =>
    dsimp only [SyncNetMonitorState.backdoor, SyncNetState.onBackdoor]
    split_ifs <;> dsimp only [unauthPotential] <;> split_ifs <;> omega
  | advanceRound =>
    dsimp only [SyncNetMonitorState.backdoor, SyncNetState.onBackdoor]
    split_ifs with hc
    · simp only [unauthPotential, hc.2 i₀ hi₀, ↓reduceIte, Bool.false_eq_true, ne_eq,
        not_true_eq_false, exists_false]
      split_ifs <;> omega
    · exact Nat.le_succ _

private theorem unauthPotential_runFrom_le {n rounds : ℕ} {W α : Type} [DecidableEq W]
    (C : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∉ C) (κ : ℕ)
    {prog : ProbOracleComp (protocolSpec n (SyncNetIn W) (SyncNetOut n W)
      (RoutedNetQ n (SyncNetIn W) (SyncNetBackQ n W))
      (RoutedNetR (SyncNetOut n W) (SyncNetBackR W))) α}
    {q : ℕ} (hq : ProbOracleComp.IsQueryBounded prog q)
    {s s' : (corruptRouter C ((fSyncNetMonitor n rounds W).toProtocol κ C)).State} {a : α}
    (hs : SyncNetMonitorInv rounds false s) (hC : s.net.corrupt = C)
    (hx : (a, s') ∈ (Machine.closeEval
      ((corruptRouter C ((fSyncNetMonitor n rounds W).toProtocol κ C)).runFrom prog s)).support) :
    unauthPotential i₀ s ≤ unauthPotential i₀ s' + q := by
  induction hq generalizing s with
  | pure _ _ =>
    rw [Machine.runFrom_pure, Machine.mem_support_closeEval_pure] at hx
    exact (Prod.mk.inj hx).2 ▸ Nat.le_add_right _ _
  | liftBind qr cont m _ ih =>
    rcases qr with k | qext
    · rw [Machine.runFrom_bind, Machine.runFrom_query_inl, bind_map_left, Machine.closeEval_bind,
        PMF.mem_support_bind_iff] at hx
      obtain ⟨r, _, hrest⟩ := hx
      simpa only [Sum.elim_inl, add_zero] using ih r hs hC hrest
    · let F := fSyncNetMonitor n rounds W
      let Good (t : F.State) := SyncNetMonitorInv rounds false t ∧
        t.net.corrupt = C ∧ unauthPotential i₀ s ≤ unauthPotential i₀ t + 1
      have hId : Good s := ⟨hs, hC, Nat.le_succ _⟩
      have hIn (i : Fin n) (x : SyncNetIn W) : Good (SyncNetMonitorState.input rounds i x s).2 :=
        ⟨syncNetMonitorInv_onInput i x hs, by
          rw [show (SyncNetMonitorState.input rounds i x s).2.net = (s.net.onInput rounds i x).2
            by cases x <;> rfl, s.net.onInput_corrupt, hC], unauthPotential_onInput i x hs⟩
      have hstep : ∃ v, ((corruptRouter C (F.toProtocol κ C)).handle qext).run s = pure v ∧
          Good v.2 := by
        rcases qext with ⟨i, x⟩ | (⟨i, x⟩ | bq)
        · exact ⟨_, F.corruptRouter_handle_inl_run_pure κ C (fun _ _ _ => rfl) i x s,
            if hi : i ∈ C then (ite_eq_left hi).symm ▸ hId else (ite_eq_right hi).symm ▸ hIn i x⟩
        · exact ⟨_, F.corruptRouter_handle_inr_run_pure κ C
            (fun _ _ _ => rfl) (fun _ _ => rfl) (.inl (i, x)) s,
            if hi : i ∈ C then (routedPure_inl_of_mem _ _ hi x s).symm ▸ hIn i x
            else (routedPure_inl_of_notMem _ _ hi x s).symm ▸ hId⟩
        · exact ⟨_, F.corruptRouter_handle_inr_run_pure κ C
            (fun _ _ _ => rfl) (fun _ _ => rfl) (.inr bq) s, syncNetMonitorInv_onBackdoor bq hs,
            (s.net.onBackdoor_corrupt rounds bq).trans hC, unauthPotential_onBackdoor (hC ▸ hi₀) bq⟩
      obtain ⟨v, hv, hs1, hC1, hp1⟩ := hstep
      have hrun := (corruptRouter C (F.toProtocol κ C)).runFrom_query_bind_of_pure hv cont
      have hp2 := ih v.1 hs1 hC1 (hrun ▸ hx)
      exact Nat.add_assoc _ _ _ ▸ hp1.trans (Nat.add_le_add_right hp2 1)

/-- **Sharp `q ≤ 3` unforgeability / spoofing barrier for `fSyncNet`:** for any `rounds : ℕ`,
whenever at least one party `i₀ ∉ C` is honest, no dummy-adversary environment making at most `3`
external queries (even with arbitrary private coins) triggers `.unauthDelivery`. -/
theorem fSyncNet_unauthDelivery_within_three_succWithin {n rounds : ℕ} {W : Type}
    {Resource : Type*} [DecidableEq W] {C : Finset (Fin n)} (hHon : ∃ i₀ : Fin n, i₀ ∉ C)
    (z : List Bool) (Within : ℕ → Resource → Environment n (SyncNetIn W) (SyncNetOut n W)
      (RoutedNetQ n (SyncNetIn W) (SyncNetBackQ n W))
      (RoutedNetR (SyncNetOut n W) (SyncNetBackR W)) → Prop)
    (hWithin : ∀ κ r Z, Within κ r Z → ProbOracleComp.IsQueryBounded (Z κ z) 3) :
    Game.SuccWithin (syncNetEventGame rounds .unauthDelivery (dummyAdversary n _ _) C z)
      Within (fun _ _ => 0) := by
  obtain ⟨i₀, hi₀⟩ := hHon
  refine Game.succWithin_zero_of_eq_pure_false fun κ r Z hW => ?_
  rw [syncNetEventGame_dummyAdversary]
  refine PMF.map_eq_pure_iff.mpr fun ⟨_, s'⟩ hs' => ?_
  have hpot := unauthPotential_runFrom_le C hi₀ κ (hWithin κ r Z hW)
    (syncNetMonitorInv_init rounds (by simp)) rfl hs'
  by_contra hne
  have ht : s'.unauthDelivery = true := Bool.eq_true_of_not_eq_false hne
  simp [unauthPotential, ht] at hpot

/-- Concrete `4`-call spoofing attack environment against `fSyncNet 2 1 Bool` at `C = {1}`:
honest party `0` sends `∅`, adversary injects `true` to honest party `0`, advances round `0 → 1`,
and honest party `0` reads its inbox containing the unsubmitted packet `true`. -/
@[expose] def syncNetSpoofAttackEnv :
    Environment 2 (SyncNetIn Bool) (SyncNetOut 2 Bool)
      (RoutedNetQ 2 (SyncNetIn Bool) (SyncNetBackQ 2 Bool))
      (RoutedNetR (SyncNetOut 2 Bool) (SyncNetBackR Bool)) :=
  fun _ _ => do
    let _ ← queryParty 0 (.sendRound 0 ∅)
    let _ ← queryAdv (Sum.inr (.inject 0 true))
    let _ ← queryAdv (Sum.inr .advanceRound)
    let _ ← queryParty 0 .readInbox
    return false

/-- `syncNetSpoofAttackEnv` makes at most `4` total calls (`ucWithinCalls κ 4`). -/
theorem syncNetSpoofAttackEnv_ucWithinCalls (κ : ℕ) (C : Finset (Fin 2)) (aux : List Bool) :
    ucWithinCalls κ 4 ⟨C, syncNetSpoofAttackEnv, aux⟩ :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0

/-- `syncNetSpoofAttackEnv` genuinely requires `4` external queries (fails `IsQueryBounded 3`). -/
theorem syncNetSpoofAttackEnv_not_isQueryBounded_three (κ : ℕ) (z : List Bool) :
    ¬ ProbOracleComp.IsQueryBounded (syncNetSpoofAttackEnv κ z) 3 := by
  intro h
  dsimp only [syncNetSpoofAttackEnv, queryParty, queryAdv, ProbOracleComp.query] at h
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h).2 none
  have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp h1).2 (.inr (.injected true))
  have h3 := (OracleComp.IsCostBounded.liftBind_iff.mp h2).2 (.inr (.advanced true))
  have h4 := (OracleComp.IsCostBounded.liftBind_iff.mp h3).1
  simp only [Sum.elim_inr] at h4
  omega

/-- Against `fSyncNet 2 1 Bool` at `C = {1}`, `syncNetSpoofAttackEnv` triggers `.unauthDelivery`
with exact distribution `PMF.pure true`. -/
theorem syncNetEventGame_spoofAttackEnv_eq_pure_true (κ : ℕ) :
    syncNetEventGame (W := Bool) 1 .unauthDelivery (dummyAdversary 2 _ _)
      ({1} : Finset (Fin 2)) [] syncNetSpoofAttackEnv κ = PMF.pure true := by
  let C : Finset (Fin 2) := {1}
  let F := fSyncNetMonitor 2 1 Bool
  let M := corruptRouter C (F.toProtocol κ C)
  let s0 : SyncNetMonitorState 2 Bool := { net := { corrupt := C } }
  let s1 : SyncNetMonitorState 2 Bool := (SyncNetMonitorState.input 1 0 (.sendRound 0 ∅) s0).2
  let s2 : SyncNetMonitorState 2 Bool := (SyncNetMonitorState.backdoor 1 (.inject 0 true) s1).2
  let s3 : SyncNetMonitorState 2 Bool := (SyncNetMonitorState.backdoor 1 .advanceRound s2).2
  let s4 : SyncNetMonitorState 2 Bool := (SyncNetMonitorState.input 1 0 .readInbox s3).2
  have hIn (x : SyncNetIn Bool) (s : SyncNetMonitorState 2 Bool) :
      (M.handle (.inl (0, x))).run s = pure (SyncNetMonitorState.input 1 0 x s) :=
    (F.corruptRouter_handle_inl_run_pure κ C (fun _ _ _ => rfl) 0 x s).trans
      (congrArg pure (ite_eq_right (by decide : (0 : Fin 2) ∉ C)))
  have hBk (q : SyncNetBackQ 2 Bool) (s : SyncNetMonitorState 2 Bool) :
      (M.handle (.inr (.inr q))).run s =
        pure (.inr (SyncNetMonitorState.backdoor 1 q s).1,
          (SyncNetMonitorState.backdoor 1 q s).2) :=
    F.corruptRouter_handle_inr_run_pure κ C (fun _ _ _ => rfl) (fun _ _ => rfl) (.inr q) s
  have hrun : M.runFrom (syncNetSpoofAttackEnv κ []) s0 = pure (false, s4) :=
    (M.runFrom_query_bind_of_pure (hIn _ s0) _).trans <|
      (M.runFrom_query_bind_of_pure (hBk _ s1) _).trans <|
        (M.runFrom_query_bind_of_pure (hBk _ s2) _).trans <|
          (M.runFrom_query_bind_of_pure (hIn _ s3) _).trans (M.runFrom_pure _ _)
  have h1 : s1.net.ready 0 = true ∧ s1.net.currentRound = 0 ∧ s1.net.corrupt = C ∧
      s1.honestSent 0 = ∅ := by
    simp [s1, s0, C, SyncNetMonitorState.input, SyncNetState.onInput]
  have h2 : s2.net.ready 0 = true ∧ s2.net.currentRound = 0 ∧ s2.net.corrupt = C ∧
      true ∈ s2.net.injected 0 ∧ s2.honestSent 0 = ∅ := by
    simp [s2, h1, C, SyncNetMonitorState.backdoor, SyncNetState.onBackdoor]
  have h3 : s3.net.currentRound = 1 ∧ true ∈ s3.net.prevInbox 0 ∧ s3.honestSent 0 = ∅ := by
    simp [s3, C, SyncNetMonitorState.backdoor, SyncNetState.onBackdoor, h2,
      SyncNetState.prevInbox]
  have hflag : s4.event .unauthDelivery = true := by
    simp [s4, SyncNetMonitorState.input, SyncNetState.onInput, SyncNetMonitorState.event, h3]
  rw [syncNetEventGame_dummyAdversary]
  exact (congrArg (PMF.map fun res : Bool × SyncNetMonitorState 2 Bool =>
    res.2.event .unauthDelivery) ((congrArg Machine.closeEval hrun).trans
      (Machine.closeEval_pure (false, s4)))).trans (by rw [PMF.pure_map, hflag])

/-- Against `fSyncNet 2 1 Bool` at `C = {1}`, `syncNetSpoofAttackEnv` triggers `.unauthDelivery`
with probability `1`, refuting any `Game.SuccWithin` bound `< 1` at `4` calls under
`ucWithinCalls` (contrasting with `fSyncNet_honestOrigin_succWithin` at `C = ∅` and
`fSyncNet_unauthDelivery_within_three_succWithin` at `≤ 3` queries). -/
theorem not_fSyncNet_unauthDelivery_corrupt_succWithin_lt (κ : ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hε : ε κ 4 < 1) :
    ¬ Game.SuccWithin
        (syncNetEventGame (W := Bool) 1 .unauthDelivery (dummyAdversary 2 _ _)
          ({1} : Finset (Fin 2)) [])
        (fun κ' qZ Z => ucWithinCalls κ' qZ ⟨{1}, Z, []⟩) ε := by
  refine Game.SuccWithin.not_of_lt κ 4 syncNetSpoofAttackEnv
    (syncNetSpoofAttackEnv_ucWithinCalls κ {1} []) ?_
  rw [syncNetEventGame_spoofAttackEnv_eq_pure_true κ]
  simpa [Game.succProbability] using hε

/-! ### 6. Inline boundary and non-vacuity checks -/

-- Matching `q = 3` vs. `q = 4` boundary under `ucWithinCalls` on `fSyncNet 2 1 Bool` at `C = {1}`:
-- `3` calls give error `0`, while `4` calls refute error `1 / 2`.
private example :
    Game.SuccWithin
        (syncNetEventGame (W := Bool) 1 .unauthDelivery (dummyAdversary 2 _ _)
          ({1} : Finset (Fin 2)) [])
        (fun κ (_ : Unit) Z => ucWithinCalls κ 3 ⟨{1}, Z, []⟩) (fun _ _ => 0) ∧
      ¬ Game.SuccWithin
        (syncNetEventGame (W := Bool) 1 .unauthDelivery (dummyAdversary 2 _ _)
          ({1} : Finset (Fin 2)) [])
        (fun κ qZ Z => ucWithinCalls κ qZ ⟨{1}, Z, []⟩) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨fSyncNet_unauthDelivery_within_three_succWithin ⟨0, by decide⟩ [] _
      (fun _ _ _ h => OracleComp.IsCostBounded.of_le h fun q => by cases q <;> simp),
    not_fSyncNet_unauthDelivery_corrupt_succWithin_lt 0 (by norm_num)⟩

-- Unready barrier blocking: `advanceRound` rejects while honest party `1` has not sent.
private example :
    let s₀ : SyncNetState 2 Bool := { corrupt := ∅ }
    let s₁ := (s₀.onInput 1 0 (.sendRound 0 {true})).2
    s₁.onBackdoor 1 .advanceRound = (.advanced false, s₁) := by
  intro s₀ s₁
  simp [s₀, s₁, SyncNetState.onInput, SyncNetState.onBackdoor]

-- Honest union delivery in round `1`, previous-buffer eviction in round `2`, and terminal barrier
-- rejection on a third `advanceRound`.
private example :
    let s0 : SyncNetState 2 Bool := { corrupt := ∅ }
    let s1 := (s0.onInput 2 0 (.sendRound 0 {true})).2
    let s2 := (s1.onInput 2 1 (.sendRound 0 {false})).2
    let r1 := s2.onBackdoor 2 .advanceRound
    let s3 := r1.2
    let s4 := (s3.onInput 2 0 (.sendRound 1 ∅)).2
    let s5 := (s4.onInput 2 1 (.sendRound 1 ∅)).2
    let r2 := s5.onBackdoor 2 .advanceRound
    let s6 := r2.2
    r1.1 = .advanced true ∧
      s3.currentRound = 1 ∧
      s3.prevInbox 0 = {true, false} ∧
      r2.1 = .advanced true ∧
      s6.currentRound = 2 ∧
      s6.prevInbox 0 = ∅ ∧
      s6.onBackdoor 2 .advanceRound = (.advanced false, s6) := by
  intro s0 s1 s2 r1 s3 s4 s5 r2 s6
  refine ⟨by simp [r1, s2, s1, s0, SyncNetState.onBackdoor, SyncNetState.onInput],
    by decide, by decide,
    by simp [r2, s5, s4, s3, r1, s2, s1, s0, SyncNetState.onBackdoor, SyncNetState.onInput],
    by decide, by decide, ?_⟩
  simp [s6, r2, s5, s4, s3, r1, s2, s1, s0, SyncNetState.onBackdoor, SyncNetState.onInput]

-- PKI first-write-wins overwrite rejection, `inspectKey`, rogue-key copying by corrupt party `1`,
-- and post-round-`0` registration freeze on honest party `2`'s unset `none` slot.
private example :
    let s0 : SyncNetState 3 Bool := { corrupt := {1} }
    let s1 := (s0.onInput 1 0 (.registerKey [true])).2
    let s2 := (s1.onInput 1 0 (.registerKey [false])).2
    let k0 := (s2.onBackdoor 1 (.inspectKey 0)).1
    let s3 := (s2.onInput 1 1 (.registerKey [true])).2
    let s4 := ((s3.onInput 1 0 (.sendRound 0 ∅)).2.onInput 1 2 (.sendRound 0 ∅)).2
    let s5 := (s4.onBackdoor 1 .advanceRound).2
    let s6 := (s5.onInput 1 2 (.registerKey [false])).2
    s1.pks 0 = some [true] ∧
      s2.pks 0 = some [true] ∧
      k0 = .key (some [true]) ∧
      s3.pks 1 = some [true] ∧
      s5.currentRound = 1 ∧
      s5.pks 2 = none ∧
      s6.pks 2 = none ∧
      s6.pks = s5.pks := by
  intro s0 s1 s2 k0 s3 s4 s5 s6
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide,
    s5.onInput_pks_of_pos 1 2 (.registerKey [false]) (by decide : 0 < s5.currentRound)⟩
  simp [k0, s2, s1, s0, SyncNetState.onBackdoor, SyncNetState.onInput, SyncNetState.registerKey]

-- Non-vacuity of `pkiStepBad`: overwriting an already-registered key triggers `true`.
private example :
    pkiStepBad ({ corrupt := ∅, pks := fun _ => some [true] } : SyncNetState 1 Bool)
      { corrupt := ∅, pks := fun _ => some [false] } = true := by
  decide

-- Non-vacuity of `pkiStepBad`: setting a previously unset key at `currentRound > 0` triggers
-- `true`.
private example :
    pkiStepBad ({ corrupt := ∅, currentRound := 1, pks := fun _ => none } : SyncNetState 1 Bool)
      { corrupt := ∅, currentRound := 1, pks := fun _ => some [true] } = true := by
  decide

-- Non-vacuity of `syncNetStepBad`: mutating `corrupt` triggers `true`.
private example :
    syncNetStepBad 1 ({ corrupt := ∅ } : SyncNetState 1 Bool) { corrupt := {0} } = true := by
  decide

end Cslib.Crypto.Protocols.UC

end
