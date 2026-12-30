/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
public import CslibFrontier.Crypto.Protocols.UC.JointState
import CslibFrontier.Languages.Probabilistic.Oracle.Vector

/-!
# Adaptive Joint-State UC: Definitions and Call Budgets

Definitions, budget preservation, and query-routing bijections for adaptive joint-state universal
composition in this library's **snapshot, call-bounded, fixed-`n`-party, fixed-`m`-session,
pull-only adaptive-corruption UC model**. Re-exported publicly by
`CslibFrontier.Crypto.Protocols.UC.AdaptiveJointState`.

## Adaptive sub-session corruption semantics

1. **`AdaptiveIdealFunctionality` and lazy `multiSession`.** `AdaptiveIdealFunctionality` packages
   `κ`-indexed `ProbComp` initialization/input/backdoor handlers with corruption view `reveal` and
   state hook `onCorrupt`, embedding into `AdaptiveProtocol` with `memory := .erasing`.
   `AdaptiveIdealFunctionality.multiSession SSID F` reuses `SubSessionInput`, `SubSessionBackdoor`,
   and `lazySessionStep` from `JointState.lean`, storing `AdaptiveMultiSessionState`
   (`corruptLog : List (Fin n)` and `sessions : SSID → Option F.State`). Passing `κ` directly to
   handlers omits `secParam` from state so polynomial call budgets (`2 * pF`) are preserved directly
   via `lazySessionStep_isQueryBounded`, and recording the chronological `corruptLog` replays
   `AdaptiveIdealFunctionality.onCorrupt` in exact corruption order on first touch without assuming
   it commutes.
2. **Corruption propagation and active-session views.** Corrupting party `i` propagates
   `AdaptiveIdealFunctionality.onCorrupt` to all initialized sub-sessions and appends `i` to
   `corruptLog` for future sub-sessions, exposing `some (F.reveal κ st i)` for initialized
   sub-sessions and `none` for uninitialized ones. Eager `composeMultiAdaptive ρ F` initializes all
   `m` copies via `OracleComp.pi (fun _ => F.init κ)`, tracks `active : Finset (Fin m)` of invoked
   sessions, propagates `AdaptiveIdealFunctionality.onCorrupt` to all `m` copies on `.corrupt i`,
   and exposes views only for `j ∈ active`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AdaptiveIdealFunctionality`,
  `Cslib.Crypto.Protocols.UC.AdaptiveIdealFunctionality.toProtocol`: adaptive ideal functionalities.
* `Cslib.Crypto.Protocols.UC.AdaptiveMultiSessionState`,
  `Cslib.Crypto.Protocols.UC.AdaptiveIdealFunctionality.initWithLog`,
  `Cslib.Crypto.Protocols.UC.AdaptiveIdealFunctionality.multiSession`: lazy adaptive multi-session
  extension `F̂` with chronological corruption replay.
* `Cslib.Crypto.Protocols.UC.AdaptiveMultiHybridProtocol`,
  `Cslib.Crypto.Protocols.UC.AdaptiveMultiHybridProtocol.toJoint`,
  `Cslib.Crypto.Protocols.UC.AdaptiveMultiSubState`,
  `Cslib.Crypto.Protocols.UC.AdaptiveMultiComposeState`,
  `Cslib.Crypto.Protocols.UC.multiSubPartyMachine`,
  `Cslib.Crypto.Protocols.UC.composeMultiAdaptive`: adaptive `m`-session hybrid protocols, joint
  relabelling, and eager multi-session `F`-hybrid composition.
* `Cslib.Crypto.Protocols.UC.adaptiveDemuxNetQ`, `Cslib.Crypto.Protocols.UC.adaptiveMuxNetQ`,
  `Cslib.Crypto.Protocols.UC.adaptiveJointDemux`, `Cslib.Crypto.Protocols.UC.adaptiveJointMux`:
  bijective adaptive network-query routing and demux/mux adaptive adversaries (built on
  `mapNetMachine`; protocol-port routing uses `mapRightHandler` directly).

## Budget and routing lemmas

* `Cslib.Crypto.Protocols.UC.AdaptiveIdealFunctionality.multiSession_isBounded`,
  `Cslib.Crypto.Protocols.UC.AdaptiveIdealFunctionality.multiSession_polyBounded`:
  `2 * t` / `2 * pF` call-budget preservation for `AdaptiveIdealFunctionality.multiSession`
  (independent of session count).
* `Cslib.Crypto.Protocols.UC.composeMultiAdaptive_isBounded`,
  `Cslib.Crypto.Protocols.UC.composeMultiAdaptive_polyBounded`: call-budget preservation for
  `composeMultiAdaptive`.
* `Cslib.Crypto.Protocols.UC.adaptiveDemuxNetQ_adaptiveMuxNetQ`,
  `Cslib.Crypto.Protocols.UC.adaptiveMuxNetQ_adaptiveDemuxNetQ`,
  `Cslib.Crypto.Protocols.UC.adaptiveJointDemux_isBounded_at`,
  `Cslib.Crypto.Protocols.UC.adaptiveJointMux_isBounded_at`,
  `Cslib.Crypto.Protocols.UC.adaptiveJointDemux_polyBounded`,
  `Cslib.Crypto.Protocols.UC.adaptiveJointMux_polyBounded`,
  `Cslib.Crypto.Protocols.UC.adaptiveJointDemux_adaptiveJointMux`,
  `Cslib.Crypto.Protocols.UC.adaptiveJointMux_adaptiveJointDemux`: mutual inverse and call-budget
  laws for adaptive demux/mux routing and adversaries.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020
  (ePrint 2000/067 of Feb 11, 2020): Section 7.1–7.2 (adaptive corruptions, model context).
* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729: §3 ("The Composition Operation", "The Multi-session Extension of an Ideal
  Functionality") and Theorem 1.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Adaptive ideal functionalities and lazy multi-session lifting -/

section AdaptiveFunctionalityDefs

variable {n : ℕ} {In Out BackQ BackR View : Type}

/-- An `n`-party ideal functionality in the snapshot adaptive-corruption model, with `κ`-indexed
`ProbComp` initialization and transition handlers, per-party corruption view `reveal`, and
corruption-notification hook `onCorrupt`. Embeds into `AdaptiveProtocol` with `memory := .erasing`
(matching `IdealFunctionality.toAdaptive`). -/
structure AdaptiveIdealFunctionality (n : ℕ) (In Out BackQ BackR View : Type) : Type 1 where
  /-- Internal state type of the ideal functionality. -/
  State : Type
  /-- Initial state sampler at security parameter `κ` (before initial corruptions). -/
  init : ℕ → ProbComp State
  /-- Party input handler at security parameter `κ`. -/
  onInput : ℕ → Fin n → In → StateT State ProbComp (Option Out)
  /-- Adversary backdoor handler at security parameter `κ`. -/
  onBackdoor : ℕ → BackQ → StateT State ProbComp BackR
  /-- View exposed to the adversary upon corrupting party `i`. -/
  reveal : (κ : ℕ) → State → Fin n → View
  /-- State update applied when party `i` is corrupted. -/
  onCorrupt : (κ : ℕ) → Fin n → State → State := fun _ _ s => s

/-- Embed an `AdaptiveIdealFunctionality` as an `.erasing` `AdaptiveProtocol`. -/
@[expose] def AdaptiveIdealFunctionality.toProtocol
    (F : AdaptiveIdealFunctionality n In Out BackQ BackR View) :
    AdaptiveProtocol n In Out BackQ BackR View where
  machine κ := {
    State := F.State
    init := F.init κ
    handle
      | .inl (i, x) => fun s => ProbOracleComp.sample ((F.onInput κ i x).run s)
      | .inr q => fun s => ProbOracleComp.sample ((F.onBackdoor κ q).run s) }
  view κ i s := F.reveal κ s i
  onCorrupt := F.onCorrupt
  memory := .erasing

/-- Every `AdaptiveIdealFunctionality.toProtocol` satisfies `ViewStableOnCorrupt` vacuously because
its `memory` is `.erasing`. -/
theorem AdaptiveIdealFunctionality.toProtocol_viewStable
    (F : AdaptiveIdealFunctionality n In Out BackQ BackR View) :
    F.toProtocol.ViewStableOnCorrupt :=
  AdaptiveProtocol.ViewStableOnCorrupt.of_erasing rfl

/-- State of `AdaptiveIdealFunctionality.multiSession`: the oldest-first chronological corruption
log `corruptLog` (replayed onto lazily initialized sub-sessions) and the lazy session table
`sessions`. -/
structure AdaptiveMultiSessionState (n : ℕ) (SSID FState : Type) : Type where
  /-- Oldest-first list of parties corrupted so far. -/
  corruptLog : List (Fin n)
  /-- Lazily initialized per-session states (`none` until first activation). -/
  sessions : SSID → Option FState

/-- Replay a chronological list of corruptions onto an initial state sampled from `F.init κ`. -/
@[expose] def AdaptiveIdealFunctionality.initWithLog
    (F : AdaptiveIdealFunctionality n In Out BackQ BackR View)
    (κ : ℕ) (log : List (Fin n)) : ProbComp F.State :=
  log.foldl (fun acc i => F.onCorrupt κ i acc) <$> F.init κ

/-- Lazy multi-session extension `F̂` of an `AdaptiveIdealFunctionality` over any `[DecidableEq
SSID]` (adapting [CanettiRabin2003], §3, "The Multi-session Extension of an Ideal Functionality", to
the pull-based snapshot adaptive model). Each sub-session starts uninitialized (`none`), samples
`F.initWithLog κ s.corruptLog` on its first party input or backdoor query, propagates mid-run
`F.onCorrupt κ i` both to all initialized sub-sessions and to `corruptLog`, and reveals
`some (F.reveal κ st i)` for initialized sub-sessions and `none` for uninitialized ones. -/
@[expose] def AdaptiveIdealFunctionality.multiSession (SSID : Type) [DecidableEq SSID]
    (F : AdaptiveIdealFunctionality n In Out BackQ BackR View) :
    AdaptiveIdealFunctionality n (SubSessionInput SSID In) Out
      (SubSessionBackdoor SSID BackQ) BackR (SSID → Option View) where
  State := AdaptiveMultiSessionState n SSID F.State
  init _ := pure { corruptLog := [], sessions := fun _ => none }
  onInput κ i req s :=
    lazySessionStep (F.initWithLog κ s.corruptLog) (F.onInput κ i req.input)
      req.ssid s.sessions fun sessions' => { s with sessions := sessions' }
  onBackdoor κ req s :=
    lazySessionStep (F.initWithLog κ s.corruptLog) (F.onBackdoor κ req.query)
      req.ssid s.sessions fun sessions' => { s with sessions := sessions' }
  reveal κ s i := fun ssid => (s.sessions ssid).map (F.reveal κ · i)
  onCorrupt κ i s :=
    { corruptLog := s.corruptLog ++ [i]
      sessions := fun ssid => (s.sessions ssid).map (F.onCorrupt κ i) }

private theorem isQueryBounded_adaptiveFunctionality_steps
    {F : AdaptiveIdealFunctionality n In Out BackQ BackR View} {κ t : ℕ}
    (hF : (F.toProtocol.machine κ).IsBounded t) :
    (∀ i x s, ((F.onInput κ i x).run s).IsQueryBounded t) ∧
    (∀ b s, ((F.onBackdoor κ b).run s).IsQueryBounded t) :=
  ⟨fun i x s => by
    simpa only [AdaptiveIdealFunctionality.toProtocol, StateT.run, Machine.closeProgram_sample]
      using Machine.isQueryBounded_closeProgram (hF.2 (.inl (i, x)) s),
   fun b s => by
    simpa only [AdaptiveIdealFunctionality.toProtocol, StateT.run, Machine.closeProgram_sample]
      using Machine.isQueryBounded_closeProgram (hF.2 (.inr b) s)⟩

/-- Pointwise call-budget preservation for `F.multiSession SSID`: at most `2 * t` calls per
activation whenever `(F.toProtocol.machine κ).IsBounded t` (at most `t` for lazy initialization
plus at most `t` for the delegated handler). -/
theorem AdaptiveIdealFunctionality.multiSession_isBounded (SSID : Type) [DecidableEq SSID]
    {F : AdaptiveIdealFunctionality n In Out BackQ BackR View} {κ t : ℕ}
    (hF : (F.toProtocol.machine κ).IsBounded t) :
    ((F.multiSession SSID).toProtocol.machine κ).IsBounded (2 * t) :=
  ⟨.pure _ (2 * t), fun q s => by
    obtain ⟨hin, hback⟩ := isQueryBounded_adaptiveFunctionality_steps hF
    have hinit : (F.initWithLog κ s.corruptLog).IsQueryBounded t :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr hF.1
    rcases q with ⟨i, req⟩ | req <;> exact Machine.isQueryBounded_sample
      (lazySessionStep_isQueryBounded hinit
        (by first | exact hin i req.input | exact hback req.query) req.ssid s.sessions _)⟩

/-- Polynomial call-budget preservation for `F.multiSession SSID`: if `F.toProtocol` has budget
`pF`, then `(F.multiSession SSID).toProtocol` has budget `2 * pF` (independent of session count).
-/
theorem AdaptiveIdealFunctionality.multiSession_polyBounded (SSID : Type) [DecidableEq SSID]
    {F : AdaptiveIdealFunctionality n In Out BackQ BackR View} {pF : Polynomial ℕ}
    (hF : F.toProtocol.PolyBounded pF) :
    (F.multiSession SSID).toProtocol.PolyBounded (2 * pF) := fun κ => by
  simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat] using
    AdaptiveIdealFunctionality.multiSession_isBounded SSID (hF κ)

end AdaptiveFunctionalityDefs

/-! ### Adaptive multi-session hybrids, eager composition, and query routing -/

section AdaptiveMultiHybridDefs

variable {m n : ℕ} {In Out NetQ NetR SubIn SubOut BackQ BackR Viewρ View AdvQ AdvR : Type}

/-- An `n`-party calling protocol in the snapshot adaptive-corruption model, invoking `m`
subroutine sessions through `multiPartySpec m n SubIn SubOut`. -/
structure AdaptiveMultiHybridProtocol
    (m n : ℕ) (In Out NetQ NetR SubIn SubOut View : Type) : Type 1 where
  /-- The multi-session hybrid protocol machine at security parameter `κ`. -/
  machine : ℕ → Machine (multiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR)
  /-- Caller-supplied projection from inner hybrid state to party `i`'s reported view. -/
  view : (κ : ℕ) → Fin n → (machine κ).State → View
  /-- The hybrid protocol's reaction when party `i` is corrupted. -/
  onCorrupt : (κ : ℕ) → Fin n → (machine κ).State → (machine κ).State
  /-- Router trace-exposure flag for outer corruption reports. -/
  memory : PartyMemory

/-- Every activation and initialization of `ρ.machine κ` makes at most `p.eval κ` calls. -/
@[expose] def AdaptiveMultiHybridProtocol.PolyBounded
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ, (ρ.machine κ).IsBounded (p.eval κ)

/-- Snapshot stability under `onCorrupt` for `.nonErasing` `AdaptiveMultiHybridProtocol`s
(vacuous when `ρ.memory = .erasing`). -/
@[expose] def AdaptiveMultiHybridProtocol.ViewStableOnCorrupt
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ) : Prop :=
  ρ.memory = .nonErasing → ∀ κ i j s, ρ.view κ i (ρ.onCorrupt κ j s) = ρ.view κ i s

/-- Every `.erasing` `AdaptiveMultiHybridProtocol` satisfies `ViewStableOnCorrupt` vacuously. -/
theorem AdaptiveMultiHybridProtocol.ViewStableOnCorrupt.of_erasing
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
    (h : ρ.memory = .erasing) : ρ.ViewStableOnCorrupt :=
  fun hne => absurd (h.symm.trans hne) (by decide)

/-- Build the corruption report for party `i` from `ρ`'s outer router state. -/
@[expose] def AdaptiveMultiHybridProtocol.corruptionReport
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (i : Fin n) (s : AdaptiveRouterState (ρ.machine κ).State Viewρ n) :
    CorruptionReport Viewρ :=
  { current := ρ.view κ i s.inner
    history := if ρ.memory = .nonErasing then some (s.trace i) else none }

/-- Append every party's `ρ.view` snapshot after an outer activation. -/
@[expose] def AdaptiveMultiHybridProtocol.recordSnapshot
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (s' : (ρ.machine κ).State) (corrupted : Finset (Fin n))
    (trace : Fin n → List Viewρ) :
    AdaptiveRouterState (ρ.machine κ).State Viewρ n :=
  { inner := s'
    corrupted := corrupted
    trace := fun j => trace j ++ [ρ.view κ j s'] }

/-- Relabel an adaptive multi-session hybrid protocol `ρ` into a single-subroutine
`AdaptiveHybridProtocol` targeting `F.multiSession (Fin m)`, reusing `MultiHybridProtocol.toJoint`
([CanettiRabin2003], §3, "The Composition Operation", and the proof of Theorem 1, `π̃`). -/
@[expose] def AdaptiveMultiHybridProtocol.toJoint
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ) :
    AdaptiveHybridProtocol n In Out NetQ NetR (SubSessionInput (Fin m) SubIn) SubOut Viewρ where
  machine κ := MultiHybridProtocol.toJoint (fun κ' _ => ρ.machine κ') κ ∅
  view := ρ.view
  onCorrupt := ρ.onCorrupt
  memory := ρ.memory

/-- Pointwise-at-`κ` call-budget preservation for `ρ.toJoint`. -/
theorem AdaptiveMultiHybridProtocol.toJoint_isBounded_at
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ} {κ qρ : ℕ}
    (hρ : (ρ.machine κ).IsBounded qρ) : (ρ.toJoint.machine κ).IsBounded qρ :=
  UC.toJoint_isBounded_at (ρ := fun κ' _ => ρ.machine κ') (fun _ => hρ) ∅

/-- Relabelling `ρ` via `toJoint` preserves its polynomial call budget `pρ` unchanged. -/
theorem AdaptiveMultiHybridProtocol.PolyBounded.toJoint
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ} {pρ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) : ρ.toJoint.PolyBounded pρ :=
  fun κ => AdaptiveMultiHybridProtocol.toJoint_isBounded_at (hρ κ)

/-- Relabelling `ρ` via `toJoint` preserves `ViewStableOnCorrupt`. -/
theorem AdaptiveMultiHybridProtocol.ViewStableOnCorrupt.toJoint
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
    (hρ : ρ.ViewStableOnCorrupt) : ρ.toJoint.ViewStableOnCorrupt :=
  hρ

/-- Subroutine state inside `composeMultiAdaptive ρ F`: `m` eagerly initialized independent copies
of `F`, the set `active` of invoked sub-sessions, and the currently corrupted parties. -/
structure AdaptiveMultiSubState (m n : ℕ) (Sσ : Type) : Type where
  /-- Private state of each independent session `j : Fin m`. -/
  sessions : Fin m → Sσ
  /-- Sub-sessions that have received at least one party or backdoor activation. -/
  active : Finset (Fin m)
  /-- Currently corrupted parties as seen by the subroutine sessions. -/
  corrupted : Finset (Fin n)

/-- Composed internal state of `composeMultiAdaptive ρ F`. -/
structure AdaptiveMultiComposeState (m n : ℕ) (Sρ Viewρ Sσ : Type) : Type where
  /-- Router state of the outer multi-session hybrid protocol `ρ`. -/
  outer : AdaptiveRouterState Sρ Viewρ n
  /-- Eagerly initialized `m`-session subroutine state. -/
  sub : AdaptiveMultiSubState m n Sσ

/-- Closed machine answering `m`-session subroutine party calls for `m` independent eagerly
initialized copies of `F`, guarding corrupted parties and recording activated sessions in
`active`. -/
@[expose] def multiSubPartyMachine (m : ℕ)
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) (κ : ℕ) :
    Machine OracleSpec.empty (multiPartySpec m n SubIn SubOut) where
  State := AdaptiveMultiSubState m n F.State
  init := do
    let ts ← OracleComp.pi (fun _ : Fin m => F.init κ)
    return { sessions := ts, active := ∅, corrupted := ∅ }
  handle
    | c => fun sSub =>
        if c.party ∈ sSub.corrupted then
          pure (none, sSub)
        else do
          let (out, s') ←
            ProbOracleComp.sample ((F.onInput κ c.party c.input).run (sSub.sessions c.session))
          pure (out,
            { sessions := Function.update sSub.sessions c.session s'
              active := insert c.session sSub.active
              corrupted := sSub.corrupted })

/-- Eager `m`-session adaptive composition `ρ^{F^m}` in the snapshot adaptive-corruption model:
initializes `m` independent copies of `F` eagerly via `OracleComp.pi`, propagates every `.corrupt
i` to `ρ` and to all `m` copies via `onCorrupt`, and exposes `some (F.reveal κ (sessions j) i)`
only for invoked sessions `j ∈ active` (and `none` for uninvoked sessions `j ∉ active`). -/
@[expose] def composeMultiAdaptive
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) :
    AdaptiveProtocol n In Out
      (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR)
      (AdaptiveHybridView Viewρ (Fin m → Option View)) where
  machine κ := {
    State := AdaptiveMultiComposeState m n (ρ.machine κ).State Viewρ F.State
    init := do
      let ts ← OracleComp.pi (fun _ : Fin m => F.init κ)
      let sρ ← (ρ.machine κ).init
      return {
        outer := { inner := sρ, corrupted := ∅, trace := fun i => [ρ.view κ i sρ] }
        sub := { sessions := ts, active := ∅, corrupted := ∅ } }
    handle
      | .inl (i, x) => fun s => do
          let ((out, sρ'), sSub') ←
            (multiSubPartyMachine m F κ).runFrom
              (((ρ.machine κ).handle (.inl (i, x))).run s.outer.inner) s.sub
          pure (out,
            { outer := ρ.recordSnapshot κ sρ' s.outer.corrupted s.outer.trace, sub := sSub' })
      | .inr (.outer q) => fun s => do
          let ((r, sρ'), sSub') ←
            (multiSubPartyMachine m F κ).runFrom
              (((ρ.machine κ).handle (.inr q)).run s.outer.inner) s.sub
          pure (.inl r,
            { outer := ρ.recordSnapshot κ sρ' s.outer.corrupted s.outer.trace, sub := sSub' })
      | .inr (.sub j (.inl (i, subX))) => fun s =>
          if i ∈ s.sub.corrupted then do
            let (out, s') ← ProbOracleComp.sample ((F.onInput κ i subX).run (s.sub.sessions j))
            pure (.inr (.inl out),
              { outer := s.outer
                sub := { sessions := Function.update s.sub.sessions j s'
                         active := insert j s.sub.active
                         corrupted := s.sub.corrupted } })
          else
            pure (.inr (.inl none), s)
      | .inr (.sub j (.inr bq)) => fun s => do
          let (r, s') ← ProbOracleComp.sample ((F.onBackdoor κ bq).run (s.sub.sessions j))
          pure (.inr (.inr r),
            { outer := s.outer
              sub := { sessions := Function.update s.sub.sessions j s'
                       active := insert j s.sub.active
                       corrupted := s.sub.corrupted } }) }
  view κ i s :=
    { outer := ρ.corruptionReport κ i s.outer
      sub :=
        { current := fun j => if j ∈ s.sub.active then some (F.reveal κ (s.sub.sessions j) i)
                              else none
          history := none } }
  onCorrupt κ i s :=
    { outer :=
        if i ∈ s.outer.corrupted then s.outer
        else
          { inner := ρ.onCorrupt κ i s.outer.inner
            corrupted := insert i s.outer.corrupted
            trace := s.outer.trace }
      sub :=
        if i ∈ s.sub.corrupted then s.sub
        else
          { sessions := fun j => F.onCorrupt κ i (s.sub.sessions j)
            active := s.sub.active
            corrupted := insert i s.sub.corrupted } }
  memory := .erasing

/-- Pointwise call-budget preservation for `composeMultiAdaptive`: initialization costs at most
`m * qF + qρ`, outer activations cost at most `qρ * max qF 1`, and subroutine activations cost at
most `qF`. -/
theorem composeMultiAdaptive_isBounded
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
    {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View} {κ qρ qF : ℕ}
    (hρ : (ρ.machine κ).IsBounded qρ) (hF : (F.toProtocol.machine κ).IsBounded qF) :
    ((composeMultiAdaptive ρ F).machine κ).IsBounded
      (max (m * qF + qρ) (max (qρ * max qF 1) qF)) := by
  obtain ⟨hin, hback⟩ := isQueryBounded_adaptiveFunctionality_steps hF
  have hsub : ∀ c sSub,
      OracleComp.IsQueryBounded (((multiSubPartyMachine m F κ).handle c).run sSub) qF := by
    intro c sSub
    dsimp only [multiSubPartyMachine, StateT.run]
    split_ifs
    · exact .pure _ _
    · exact ((Machine.isQueryBounded_sample (hin c.party c.input _)).bind fun _ =>
        .pure _ 0).mono (Nat.add_zero qF).le
  have houter (qρ') (s : AdaptiveMultiComposeState m n (ρ.machine κ).State Viewρ F.State) :
      OracleComp.IsQueryBounded
        ((multiSubPartyMachine m F κ).runFrom (((ρ.machine κ).handle qρ').run s.outer.inner) s.sub)
        (qρ * max qF 1) :=
    isQueryBounded_runFrom_max hsub (hρ.2 qρ' s.outer.inner) s.sub
  refine ⟨((OracleComp.isCostBounded_pi fun _ : Fin m => hF.1).bind fun _ =>
      hρ.1.bind fun _ => .pure _ 0).mono (by omega), fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | (q | ⟨j, ⟨i, subX⟩ | bq⟩)
  · exact ((houter (.inl (i, x)) s).bind fun _ => .pure _ 0).mono (by omega)
  · exact ((houter (.inr q) s).bind fun _ => .pure _ 0).mono (by omega)
  · dsimp only [composeMultiAdaptive, StateT.run]
    split_ifs
    · exact ((Machine.isQueryBounded_sample (hin i subX _)).bind fun _ => .pure _ 0).mono (by omega)
    · exact .pure _ _
  · exact ((Machine.isQueryBounded_sample (hback bq _)).bind fun _ => .pure _ 0).mono (by omega)

/-- Polynomial call-budget preservation for `composeMultiAdaptive`. -/
theorem composeMultiAdaptive_polyBounded
    {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
    {F : AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View} {pρ pF : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hF : F.toProtocol.PolyBounded pF) :
    (composeMultiAdaptive ρ F).PolyBounded
      ((pρ + 1) * (pF + 1) + Polynomial.C m * pF) := fun κ => by
  have h := composeMultiAdaptive_isBounded (hρ κ) (hF κ)
  refine h.mono ?_
  have hmul : pρ.eval κ * max (pF.eval κ) 1 ≤ pρ.eval κ * (pF.eval κ + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hle : pρ.eval κ ≤ pρ.eval κ * (pF.eval κ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hexp : (pρ.eval κ + 1) * (pF.eval κ + 1) =
      pρ.eval κ * (pF.eval κ + 1) + pF.eval κ + 1 := by ring
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C,
    max_le_iff]
  rw [hexp]
  omega

/-- Translate a network query of `composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol`
to `composeMultiAdaptive ρ F`, reusing `routedToAdaptiveNetQ` and `demuxNetQuery`. -/
@[expose] def adaptiveDemuxNetQ :
    AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn)
      (SubSessionBackdoor (Fin m) BackQ)) →
      AdaptiveNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
  | .party i x => .party i x
  | .corrupt i => .corrupt i
  | .net q => routedToAdaptiveNetQ (demuxNetQuery (.inr q))

/-- Inverse network query translation from `composeMultiAdaptive ρ F` to
`composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol`, reusing `routedToAdaptiveNetQ`
and `muxNetQuery`. -/
@[expose] def adaptiveMuxNetQ :
    AdaptiveNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ)) →
      AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn)
        (SubSessionBackdoor (Fin m) BackQ))
  | .party i x => .party i x
  | .corrupt i => .corrupt i
  | .net q => routedToAdaptiveNetQ (muxNetQuery (.inr q))

/-- Round-trip identity: `adaptiveDemuxNetQ` is a left inverse to `adaptiveMuxNetQ`, directly
lifting `demuxNetQuery_muxNetQuery`. -/
@[simp] theorem adaptiveDemuxNetQ_adaptiveMuxNetQ
    (q : AdaptiveNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))) :
    adaptiveDemuxNetQ (adaptiveMuxNetQ q) = q := by
  rcases q with ⟨i, x⟩ | i | q
  · rfl
  · rfl
  · have h := congrArg (routedToAdaptiveNetQ (n := n) (SubIn := In))
      (demuxNetQuery_muxNetQuery (n := n) (In := In) (NetQ := NetQ) (SubIn := SubIn)
        (BackQ := BackQ) (.inr q))
    rcases q with q | ⟨j, ⟨i, x⟩ | bq⟩ <;> exact h

/-- Reverse round-trip identity: `adaptiveMuxNetQ` is a left inverse to `adaptiveDemuxNetQ`. -/
@[simp] theorem adaptiveMuxNetQ_adaptiveDemuxNetQ
    (q : AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn)
      (SubSessionBackdoor (Fin m) BackQ))) :
    adaptiveMuxNetQ (adaptiveDemuxNetQ q) = q := by
  rcases q with _ | _ | (q | ⟨i, req⟩ | req) <;> rfl

/-- Demultiplexing adaptive adversary translating `composeAdaptive ρ.toJoint (F.multiSession (Fin
m)).toProtocol` queries to `composeMultiAdaptive ρ F` while preserving `A.initial`, replies, and
corruption reports. -/
@[expose] def adaptiveJointDemux
    (A : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR) :
    AdaptiveAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR where
  initial := A.initial
  machine κ := mapNetMachine adaptiveDemuxNetQ (A.machine κ)

/-- Multiplexing adaptive adversary in the reverse direction, mapping `composeMultiAdaptive ρ F`
queries to `composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol`. -/
@[expose] def adaptiveJointMux
    (A : AdaptiveAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR) :
    AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR where
  initial := A.initial
  machine κ := mapNetMachine adaptiveMuxNetQ (A.machine κ)

/-- `adaptiveJointDemux A` preserves `A`'s pointwise-at-`κ` call budget `qA`. -/
theorem adaptiveJointDemux_isBounded_at {κ qA : ℕ}
    {A : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR}
    (hA : (A.machine κ).IsBounded qA) :
    ((adaptiveJointDemux A).machine κ).IsBounded qA :=
  isBounded_mapNetMachine adaptiveDemuxNetQ hA

/-- `adaptiveJointMux A` preserves `A`'s pointwise-at-`κ` call budget `qA`. -/
theorem adaptiveJointMux_isBounded_at {κ qA : ℕ}
    {A : AdaptiveAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR}
    (hA : (A.machine κ).IsBounded qA) :
    ((adaptiveJointMux A).machine κ).IsBounded qA :=
  isBounded_mapNetMachine adaptiveMuxNetQ hA

/-- `adaptiveJointDemux A` preserves `A`'s polynomial call budget `pA`. -/
theorem adaptiveJointDemux_polyBounded {pA : Polynomial ℕ}
    {A : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR}
    (hA : A.PolyBounded pA) : (adaptiveJointDemux A).PolyBounded pA :=
  fun κ => adaptiveJointDemux_isBounded_at (hA κ)

/-- `adaptiveJointMux A` preserves `A`'s polynomial call budget `pA`. -/
theorem adaptiveJointMux_polyBounded {pA : Polynomial ℕ}
    {A : AdaptiveAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR}
    (hA : A.PolyBounded pA) : (adaptiveJointMux A).PolyBounded pA :=
  fun κ => adaptiveJointMux_isBounded_at (hA κ)

/-- Round-trip identity: `adaptiveJointDemux (adaptiveJointMux A) = A`. -/
@[simp] theorem adaptiveJointDemux_adaptiveJointMux
    (A : AdaptiveAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR) :
    adaptiveJointDemux (adaptiveJointMux A) = A := by
  cases A
  simp only [adaptiveJointDemux, adaptiveJointMux,
    mapNetMachine_left_inv adaptiveDemuxNetQ_adaptiveMuxNetQ]

/-- Reverse round-trip identity: `adaptiveJointMux (adaptiveJointDemux A) = A`. -/
@[simp] theorem adaptiveJointMux_adaptiveJointDemux
    (A : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View))
      AdvQ AdvR) :
    adaptiveJointMux (adaptiveJointDemux A) = A := by
  cases A
  simp only [adaptiveJointDemux, adaptiveJointMux,
    mapNetMachine_left_inv adaptiveMuxNetQ_adaptiveDemuxNetQ]

end AdaptiveMultiHybridDefs

end Cslib.Crypto.Protocols.UC
