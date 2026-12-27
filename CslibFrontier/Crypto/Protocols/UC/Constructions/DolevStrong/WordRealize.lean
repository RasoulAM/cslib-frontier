/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Word-State Simulator and Computational UC Emulation for Dolev–Strong Broadcast

Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: general
adversaries are restricted to `SteadyAdversaryAdmissible`, `#5293`, and `dsWordTarget` is uncapped
without `ExecCap`, `#10521`; see the model boundary below).

Defines the computable word-state straight-line dummy-adversary simulator `dsWordSim n sender t`
for the `n`-party uncapped `fSyncSigWord`-hybrid Dolev–Strong broadcast protocol
`dsWordProtocol n sender t`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/WordState.lean`, adapted from
[DolevStrong1983], §4, Theorem 3, pp. 662–663) targeting the ideal single-sender broadcast
functionality `fbc n sender (List Bool)` over arbitrary-length `List Bool` payloads, certifies
`dsWordSim` as uniform strict PPT for each fixed `(n, t)`, and proves exact `0`-error concrete
(`Computational.ConcreteWitness`, `Computational.ConcreteEmulates` over
`Computational.RuntimeBudget`) and asymptotic (`Computational.Witness`, `Computational.EmulatesOn`)
UC emulation for both arbitrary corruption thresholds `t` (`C.card ≤ t ∨ C = Finset.univ`) and
unrestricted dishonest majority (`t = n - 1`, all `C : Finset (Fin n)`).

## Why `dsWordSim` is needed, and why `fbc` needs no separate word-state wrapper

* `dsSim n sender t (List Bool)` embeds `SyncSigState n (List Bool)`, which is uncountable when
  `n ≥ 1` (`isEmpty_wordCodec_syncSigState`). Hence `DSSimState n (List Bool)` admits no
  `WordCodec` (`isEmpty_wordCodec_dsSimState`), and `dsSim` admits no `Adversary.IsPPT` certificate
  over any pair of word ports (`not_dsSim_isPPT`).
* `dsWordSim n sender t` mirrors `dsSim` verbatim while storing `SyncSigWordState n` in
  `DSWordSimState n`. A relational bisimulation over `SyncSigWordState` and `SyncSigState` lifts
  through `liftAdversary` to exact program-level UC execution equality `exec_dsWordSim_eq` (and
  PMF-level `eval_exec_dsWordSim_eq`) with no query bound. Composing with
  `eval_exec_dsWordProtocol_eq` and `eval_exec_dolevStrong_eq_ideal` yields unconditional `0`-error
  simulation for `dummyAdversary` (`eval_exec_dsWordProtocol_eq_ideal`) and, via `compSim`, for
  every adversary `A` (`eval_exec_dsWordProtocol_eq_ideal_adv`), without re-proving `DSInv`.
* Unlike `fsyncSig`, the ideal broadcast functionality `fbc n sender (List Bool)` is already
  directly word-encodable and certified uniform strict PPT in
  `CslibFrontier/Crypto/Protocols/UC/Functionality/Broadcast/WordState.lean` (`fbc_isPPT`,
  `fbc_exists_stepPolyBounded`, `fbc_replyCapOn`), so all emulation theorems target
  `(fbc n sender (List Bool)).toProtocol` directly with no separate word-state functionality or
  transfer step.

## Shared state codec and sharp step-bound / reply-bound picture

`DSWordSimState n` is equivalent to `DSWordState n` (`DSWordSimState.equivWordState`, total and
computable for all `n`). Rather than duplicating `SyncSigWordState`'s private codec and the
potential-padding machinery of `WordState.lean`, the private simulator certificate transports
`encDSWordState n t sender` and `dsWordStateDecoder n t sender` along
`DSWordSimState.equivWordState` via `Decoder.mapEquiv`, reusing the length and
`ComputableInPolyTime` interface of `WordState.lean` directly. Because `encDSWordState` and
`dsWordStateDecoder` are `noncomputable` (extracted from
`fSyncSigWord_exists_stepPolyBounded`), the internal state codec is not an executable Lean function;
its `Decoder.computable` and `IsOraclePPTOn` proofs certify uniform multi-tape Turing machines.
`DSWordSimState`, `DSWordSimState.equivWordState`, `broadcastRoutedNetPort`, `dsWordSim`, and all
profile definitions are computable. No `ComputableInPolyTime.of_finite` or `Decoder.finite` is used
on `List Bool` payloads, chains, message/chain sets, or broadcast wire types; directly, `of_finite`
is called only on the fixed finite corruption-set type `Finset (Fin n)` during initialization
(alongside `computable_finset_mem` on `Finset (Fin n)` and `Fin n`).

* **Positive linear step and cost bounds:** `dsWordSim_exists_stepBound` certifies a
  `PPTCertificate` whose exported reply exceeds the current encoded state by at most
  `(n + 8) * (|request| + 1)` bits and whose next encoded state exceeds the current encoded state by
  at most `dsGrowthConst n t * (|request| + p.replyBound + 1)` bits (decoding a `p.replyBound`-bit
  truncated `BroadcastBackR.status (some m) _ _` reply yields `m.length ≤ p.replyBound`).
  `isCostBounded_dsWordSim` bounds each activation's outgoing `WordInterface.requestCost` to `fbc`
  by `(encDSWordState n t sender (DSWordSimState.equivWordState n s)).length + n + 6`.
* **Sharp negatives (`StepPolyBounded` and `Machine.IsReplyBounded` both fail):**
  `StepPolyBounded` omits `PPTParam.replyBound`, whereas a single constant-size round-`0`
  `DSNetQ.stepParty sender` activation stores the arbitrary-length payload returned by
  `BroadcastBackQ.poll`; hence `¬ StepPolyBounded cert c d` for every certificate `cert` and all
  `c, d : ℕ` (`not_stepPolyBounded_dsWordSim`). Likewise `Machine.IsReplyBounded` fails for
  `dsWordSim` (`not_isReplyBounded_dsWordSim`), witnessed even at `replyBound = 0` with zero oracle
  calls from a two-step reachable state at `C = Finset.univ` (`dsWordSim_reachable_reply_gt`).
* **Composition:** Because `dsWordSim`'s reply excess `(n + 8) * (|req| + 1)` is linear in request
  cost and its state growth is polynomial in `(p, req)`, `isPPT_compSim_dsWordSim` composes
  `dsWordSim` with any `SteadyAdversaryAdmissible` adversary via
  `PPTCertificate.isPPT_comp_of_steady_of_reply_le`.

## Scope and model boundary

Every result lives in this library's fixed-party, single-session, static-corruption, pull-based,
monolithic-state, uniform strict-PPT word-port UC model over the library-specific `fSyncSigWord`
hybrid, with zero computational hardness assumptions. No equivalence with interactive Turing
machine UC [Canetti2020] is claimed.

* **Fixed `(n, t)` and non-polynomial padding constant:** `n ≥ 1` and `t : ℕ` are fixed constants,
  not functions of `κ`. Because `dsHybrid` omits the two-value relay cap and per-round message
  deduplication of [DolevStrong1983] (§4, Theorem 3), `dsGrowthConst n t` is exponential in
  `n * (t + 2)`. Strict PPT holds in `κ`, `replyBound`, request length, and state length for each
  fixed `(n, t)`, not uniformly or polynomially in `n` or `t`, and Theorem 3's `O(n²)`
  communication bound is not claimed.
* **Adversary restriction and dummy-adversary witnesses:** `dsWordSource` and
  `dsWordThresholdSource` restrict general adversaries to `SteadyAdversaryAdmissible` (excluding
  adversaries whose additive state growth depends on `PPTParam.replyBound` or whose per-activation
  request cost depends on stored state or untruncated replies; lifting this to
  `Computational.Profile.all` and `Computational.Realizes` is tracked in `#5293`). Against
  `dummyAdversary`, `dsWordDummyWitness_of_card_le` and `dsWordDummyWitness` pair `dummyAdversary`
  directly with `dsWordSim` with no `SteadyAdversaryAdmissible` premise.
* **Uncapped target and `RuntimeBudget` floor:** `dsWordTarget` is
  `Computational.Profile.all (broadcastRoutedNetPort n)` without an `ExecCap` bound (`#10521`), and
  a joint padded `Machine.IsPPTFamily` certificate for `execMachine` of `fbc` with `dsWordSim` is
  not proved here (`#1212`). Because the distinguishing error is identically `0` (independent of
  `A`, `Z`, `κ`, and `z`), `dsWordRuntimeSource`, `dsWordThresholdRuntimeSource`, and
  `dsWordRuntimeTarget` use `Computational.ConcreteProfile.ofRuntime` with reply-cap floor `0` and
  identity budget map `fun _ b => b` (`#11047`).
* **Advice and endpoints:** `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice, though
  `eval_exec_dsWordProtocol_eq_ideal` and `eval_exec_dsWordProtocol_eq_ideal_adv` hold pointwise for
  every (possibly unbounded) `A`,
  `Z`, `κ`, and `z : List Bool`. Both endpoints are separately certified uniform strict PPT
  (`dsWordProtocol_isPPT`, `fbc_isPPT`), and honest completeness is
  `eval_exec_dsWordProtocol_honest_complete`. Realizing `fSyncSigWord` from cryptographic
  signatures/PKI is outside this module (`#1212`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.broadcastRoutedNetPort`: statically routed network word
  port of `fbc n sender (List Bool)`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.DSWordSimState`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.DSWordSimState.equivWordState`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.pollSubmitted`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordSim`: word-encodable simulator state, equivalence
  with `DSWordState n`, poll-payload projector, and computable straight-line simulator.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordThresholdSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordTarget`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordThresholdRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordRuntimeTarget`: asymptotic and
  `Computational.RuntimeBudget`-indexed computational UC profiles (unrestricted and threshold-`t`).

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordSim_polyBounded`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.isCostBounded_dsWordSim`: call budget `2` and outgoing
  `WordInterface.requestCost` bound for `dsWordSim`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.exec_dsWordSim_eq`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_dsWordSim_eq`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_dsWordProtocol_eq_ideal`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_dsWordProtocol_eq_ideal_adv`: exact unconditional
  simulator equivalence and `0`-error real/ideal UC simulation for `C.card ≤ t ∨ C = Finset.univ`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.computable_pollSubmitted`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordSim_isPPT`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordSim_exists_stepBound`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_compSim_dsWordSim`: uniform strict-PPT certificate,
  linear reply-length and `(|request| + replyBound + 1)` state-growth bound, and `compSim` closure
  for `SteadyAdversaryAdmissible` adversaries.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordSource_eligible_dummy`: `dummyAdversary` eligibility
  under `dsWordSource` (and definitionally `dsWordThresholdSource`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_concreteWitness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_concreteEmulates_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordDummyWitness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordWitness_of_card_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_emulatesOn_admissible_of_card_le`:
  arbitrary-threshold `t` concrete and asymptotic `0`-error strict-PPT UC emulation steps.
* `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordDummyWitness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordWitness`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWord_emulatesOn_admissible`: dishonest-majority
  (`t = n - 1`) concrete and asymptotic `0`-error strict-PPT UC emulation steps across all static
  corruption sets.
* `Cslib.Crypto.Protocols.UC.DolevStrong.isEmpty_wordCodec_dsSimState`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.not_dsSim_isPPT`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.dsWordSim_reachable_reply_gt`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.not_isReplyBounded_dsWordSim`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.not_stepPolyBounded_dsWordSim`: uncountability obstruction
  for `dsSim`, reachable failure of `Machine.IsReplyBounded` at `replyBound = 0`, and failure of
  `StepPolyBounded` for every certificate of `dsWordSim`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ideal routed word port and computable word-state simulator -/

/-- Statically routed network word port of `fbc n sender (List Bool)` over `List Bool` payloads
(`broadcastPartyPort n .bits` beside `broadcastBackPort n .bits`). -/
abbrev broadcastRoutedNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (BroadcastInput (List Bool)) (BroadcastBackQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool))) :=
  WordPort.sum (broadcastPartyPort n .bits) (broadcastBackPort n .bits)

/-- Private state of `dsWordSim`: an internal copy of `DSHybridState n (List Bool)` and the
word-encodable `SyncSigWordState n`, mirroring `DSSimState n (List Bool)`. -/
structure DSWordSimState (n : ℕ) : Type where
  /-- Simulated Dolev–Strong hybrid protocol state over `List Bool` payloads. -/
  hybrid : DSHybridState n (List Bool) := {}
  /-- Simulated `fSyncSigWord` state. -/
  syncSig : SyncSigWordState n

/-- Computable equivalence between `DSWordSimState n` and `DSWordState n`, total for all `n : ℕ`. -/
@[expose] def DSWordSimState.equivWordState (n : ℕ) : DSWordSimState n ≃ DSWordState n where
  toFun st := (st.hybrid, st.syncSig)
  invFun p := { hybrid := p.1, syncSig := p.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable straight-line dummy-adversary simulator for `dsWordProtocol n sender t` against
`fbc n sender (List Bool)`, mirroring `dsSim n sender t (List Bool)` verbatim with
`SyncSigWordState n`, `stepHonestPartyWord`, and `dsSyncSigStepRouted` in place of `SyncSigState`,
`stepHonestParty`, and `SyncSigState.stepRouted`. -/
@[expose] def dsWordSim (n : ℕ) (sender : Fin n) (t : ℕ) :
    Adversary n
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)))
      (RoutedNetQ n (BroadcastInput (List Bool)) (BroadcastBackQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool))) := fun _ C => {
  State := DSWordSimState n
  init := pure { syncSig := { corrupt := C } }
  handle
    | .inl _ => fun st => pure (.inl none, st)
    | .inr (.inl (.stepParty i)) => fun st =>
      if i ∈ C then pure (.inr (.inl .ack), st)
      else if st.syncSig.currentRound = 0 ∧ st.hybrid.nextRound i = 0 ∧ i = sender then do
        let rPoll ← queryNet (.inr .poll)
        match rPoll with
        | .inr (.status (some m) _ _) =>
          let _ ← queryNet (.inr .finalize)
          let stH₀ : DSHybridState n (List Bool) := { st.hybrid with senderInput := some m }
          let res := stepHonestPartyWord sender t i stH₀ st.syncSig
          return (.inr (.inl .ack), { hybrid := res.1, syncSig := res.2 })
        | _ => return (.inr (.inl .ack), st)
      else if st.syncSig.currentRound = t + 1 ∧ st.hybrid.nextRound i = t + 1 then do
        let res := stepHonestPartyWord sender t i st.hybrid st.syncSig
        let out : Option (List Bool) := (res.1.decided t i).getD none
        let _ ← queryNet (.inr (.corruptBroadcast out))
        let _ ← queryNet (.inr (.deliver i))
        return (.inr (.inl .ack), { hybrid := res.1, syncSig := res.2 })
      else
        let res := stepHonestPartyWord sender t i st.hybrid st.syncSig
        pure (.inr (.inl .ack), { hybrid := res.1, syncSig := res.2 })
    | .inr (.inr subQ) => fun st =>
      let res := dsSyncSigStepRouted sender (t + 1) C subQ st.syncSig
      pure (.inr (.inr res.1), { st with syncSig := res.2 }) }

/-- Every activation of `dsWordSim` makes at most `2` calls to `fbc`'s routed network port (and
`0` private coin samples). -/
theorem dsWordSim_polyBounded (n : ℕ) (sender : Fin n) (t : ℕ) :
    (dsWordSim n sender t).PolyBounded 2 := fun _ _ => by
  rw [Polynomial.eval_ofNat]
  refine ⟨.pure _ 2, fun q st => ?_⟩
  rcases q with _ | ⟨⟨i⟩⟩ | _
  · exact .pure _ 2
  · dsimp only [dsWordSim, StateT.run]
    split_ifs
    · exact .pure _ 2
    · refine .liftBind (cost := fun _ => 1) _ _ 1 fun rPoll => ?_
      match rPoll with
      | .inr (.status (some _) _ _) =>
        exact .liftBind (cost := fun _ => 1) _ _ 0 fun _ => .pure _ 0
      | .inl _ | .inr (.status none _ _) | .inr .ack => exact .pure _ 1
    · exact .liftBind (cost := fun _ => 1) _ _ 1 fun _ =>
        .liftBind (cost := fun _ => 1) _ _ 0 fun _ => .pure _ 0
    · exact .pure _ 2
  · exact .pure _ 2

/-! ### Exact execution equivalence with `dsSim` and `0`-error simulation -/

private structure SyncSigWordRel {n : ℕ}
    (w : SyncSigWordState n) (s : SyncSigState n (List Bool)) : Prop where
  corrupt : w.corrupt = s.corrupt
  currentRound : w.currentRound = s.currentRound
  signed : w.signed = s.signed
  ready : w.ready = s.ready
  outbox : w.outbox = s.outbox
  injected : w.injected = s.injected
  prevInbox : s.currentRound ≠ 0 → ∀ i, w.prevInbox i = s.delivered (s.currentRound - 1) i

private theorem SyncSigWordRel.onInput {n : ℕ} {w : SyncSigWordState n}
    {s : SyncSigState n (List Bool)} (h : SyncSigWordRel w s) (sender i : Fin n) (rounds : ℕ)
    (x : SyncSigIn n (List Bool)) :
    (w.onInput sender rounds i x).1 = (s.onInput sender rounds i x).1 ∧
      SyncSigWordRel (w.onInput sender rounds i x).2 (s.onInput sender rounds i x).2 := by
  cases x with
  | readInbox =>
    refine ⟨?_, h⟩
    dsimp only [SyncSigWordState.onInput, SyncSigState.onInput]
    rw [h.currentRound]
    by_cases hr : s.currentRound = 0 <;> simp [hr, h.prevInbox]
  | sendRound r chains =>
    have hcan : ∀ ch, w.canSendChain sender i ch = s.canSendChain sender i ch := fun ch => by
      dsimp only [SyncSigWordState.canSendChain, SyncSigState.canSendChain]
      rw [h.currentRound]
      by_cases hr : s.currentRound = 0 <;> simp [hr, h.prevInbox]
    dsimp only [SyncSigWordState.onInput, SyncSigState.onInput]
    simp only [h.corrupt, h.currentRound, h.ready, hcan]
    split_ifs
    · exact ⟨rfl, ⟨rfl, rfl, by simp [h.signed], rfl,
        by simp [h.outbox], h.injected, h.prevInbox⟩⟩
    · exact ⟨rfl, h⟩

private theorem SyncSigWordRel.onBackdoor {n : ℕ} {w : SyncSigWordState n}
    {s : SyncSigState n (List Bool)} (h : SyncSigWordRel w s) (sender : Fin n) (rounds : ℕ)
    (bq : SyncSigBackQ n (List Bool)) :
    (w.onBackdoor sender rounds bq).1 = (s.onBackdoor sender rounds bq).1 ∧
      SyncSigWordRel (w.onBackdoor sender rounds bq).2 (s.onBackdoor sender rounds bq).2 := by
  cases bq with
  | inspectParty i =>
    exact ⟨by simp [SyncSigWordState.onBackdoor, SyncSigState.onBackdoor, h.currentRound, h.ready,
      h.outbox], h⟩
  | inject recipient ch =>
    dsimp only [SyncSigWordState.onBackdoor, SyncSigState.onBackdoor]
    simp only [h.corrupt, h.currentRound, h.signed]
    split_ifs
    · exact ⟨rfl, ⟨rfl, rfl, rfl, h.ready, h.outbox,
        by simp [h.injected], h.prevInbox⟩⟩
    · exact ⟨rfl, h⟩
  | advanceRound =>
    dsimp only [SyncSigWordState.onBackdoor, SyncSigState.onBackdoor]
    simp only [h.corrupt, h.currentRound, h.ready]
    split_ifs
    · refine ⟨rfl, ⟨rfl, rfl, h.signed, rfl, rfl, rfl, fun _ j => ?_⟩⟩
      simp [SyncSigWordState.prevInbox, h.outbox, h.injected]
    · exact ⟨rfl, h⟩

private theorem SyncSigWordRel.stepHonestParty {n : ℕ} {w : SyncSigWordState n}
    {s : SyncSigState n (List Bool)} (h : SyncSigWordRel w s) (sender i : Fin n) (t : ℕ)
    (stH : DSHybridState n (List Bool)) :
    (stepHonestPartyWord sender t i stH w).1 =
        (DolevStrong.stepHonestParty sender t i stH s).1 ∧
      SyncSigWordRel (stepHonestPartyWord sender t i stH w).2
        (DolevStrong.stepHonestParty sender t i stH s).2 := by
  have hinb : (if w.currentRound = 0 then ∅ else w.prevInbox i) =
      if s.currentRound = 0 then ∅ else s.delivered (s.currentRound - 1) i := by
    rw [h.currentRound]
    by_cases hr : s.currentRound = 0 <;> simp [hr, h.prevInbox]
  dsimp only [stepHonestPartyWord, DolevStrong.stepHonestParty]
  rw [hinb, h.currentRound]
  cases (dsRoundCompute sender t i s.currentRound
      (if s.currentRound = 0 then ∅ else s.delivered (s.currentRound - 1) i) stH).2 with
  | none => exact ⟨rfl, h⟩
  | some chains => exact ⟨rfl, (h.onInput sender i (t + 1) (.sendRound s.currentRound chains)).2⟩

private theorem SyncSigWordRel.stepRouted {n : ℕ} {w : SyncSigWordState n}
    {s : SyncSigState n (List Bool)} (h : SyncSigWordRel w s) (sender : Fin n) (rounds : ℕ)
    (C : Finset (Fin n))
    (subQ : RoutedNetQ n (SyncSigIn n (List Bool)) (SyncSigBackQ n (List Bool))) :
    (dsSyncSigStepRouted sender rounds C subQ w).1 = (s.stepRouted sender rounds C subQ).1 ∧
      SyncSigWordRel (dsSyncSigStepRouted sender rounds C subQ w).2
        (s.stepRouted sender rounds C subQ).2 := by
  rcases subQ with ⟨i, x⟩ | bq
  · dsimp only [dsSyncSigStepRouted, SyncSigState.stepRouted]
    rw [routedPure_inl, routedPure_inl]
    by_cases hi : i ∈ C
    · obtain ⟨hr, hs⟩ := h.onInput sender i rounds x
      exact ⟨by simp [hi, hr], by simpa [hi] using hs⟩
    · simp [hi, h]
  · obtain ⟨hr, hs⟩ := h.onBackdoor sender rounds bq
    simp [dsSyncSigStepRouted, SyncSigState.stepRouted, routedPure_inr, hr, hs]

private theorem dsWordSim_runFrom_eq {n : ℕ} {α : Type} (sender : Fin n) (t κ : ℕ)
    (C : Finset (Fin n)) (prog : ProbOracleComp (DSExecSpec n (List Bool)) α)
    (stH : DSHybridState n (List Bool)) {w : SyncSigWordState n} {s : SyncSigState n (List Bool)}
    (h : SyncSigWordRel w s) :
    Prod.fst <$> (liftAdversary (dsWordSim n sender t κ C)).runFrom prog ⟨stH, w⟩ =
      Prod.fst <$> (liftAdversary (dsSim n sender t (List Bool) κ C)).runFrom prog ⟨stH, s⟩ := by
  let AW := liftAdversary (n := n) (In := BroadcastInput (List Bool))
    (Out := BroadcastOutput (List Bool)) (dsWordSim n sender t κ C)
  let AS := liftAdversary (n := n) (In := BroadcastInput (List Bool))
    (Out := BroadcastOutput (List Bool)) (dsSim n sender t (List Bool) κ C)
  let mkW (st : DSHybridState n (List Bool)) (w : SyncSigWordState n) : AW.State := ⟨st, w⟩
  let mkS (st : DSHybridState n (List Bool)) (s : SyncSigState n (List Bool)) : AS.State := ⟨st, s⟩
  change Prod.fst <$> AW.runFrom prog (mkW stH w) = Prod.fst <$> AS.runFrom prog (mkS stH s)
  induction prog using ProbOracleComp.induction generalizing stH w s with
  | pure a => simp only [Machine.runFrom_pure, map_pure]
  | sample_bind k cont ih =>
    simp only [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind]
    exact bind_congr fun u => ih u stH h
  | query_bind q cont ih =>
    simp only [Machine.runFrom_bind, Machine.runFrom_query, map_bind]
    rcases q with pq | rq
    · have hW : (AW.handle (.inl pq)).run (mkW stH w) =
          (fun a => (a, mkW stH w)) <$> ProbOracleComp.query (Sum.inl pq) :=
        liftAdversary_handle_inl (dsWordSim n sender t κ C) pq (mkW stH w)
      have hS : (AS.handle (.inl pq)).run (mkS stH s) =
          (fun a => (a, mkS stH s)) <$> ProbOracleComp.query (Sum.inl pq) :=
        liftAdversary_handle_inl (dsSim n sender t (List Bool) κ C) pq (mkS stH s)
      rw [hW, hS]
      simp only [bind_map_left]
      exact bind_congr fun r => ih r stH h
    · let R := RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))
      let kW : R × DSWordSimState n → _ :=
        fun p => Prod.fst <$> AW.runFrom (cont p.1) (mkW p.2.hybrid p.2.syncSig)
      let kS : R × DSSimState n (List Bool) → _ :=
        fun p => Prod.fst <$> AS.runFrom (cont p.1) (mkS p.2.hybrid p.2.syncSig)
      let ps := partySpec n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      change Machine.liftRightProgram ps (((dsWordSim n sender t κ C).handle rq).run ⟨stH, w⟩) >>=
          kW = Machine.liftRightProgram ps
            (((dsSim n sender t (List Bool) κ C).handle rq).run ⟨stH, s⟩) >>= kS
      rcases rq with _ | ⟨⟨i⟩⟩ | subQ
      · dsimp only [dsWordSim, dsSim, StateT.run]
        simpa only [Machine.liftRightProgram_pure, pure_bind] using ih _ stH h
      · dsimp only [dsWordSim, dsSim, StateT.run]
        rw [h.currentRound]
        split_ifs
        · simpa only [Machine.liftRightProgram_pure, pure_bind] using ih _ stH h
        · simp only [Machine.liftRightProgram_bind, bind_assoc]
          refine bind_congr fun rPoll => ?_
          match rPoll with
          | .inr (.status (some m) _ _) =>
            obtain ⟨hH, hS⟩ := h.stepHonestParty sender i t { stH with senderInput := some m }
            simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_pure, bind_assoc,
              pure_bind, hH]
            exact bind_congr fun _ => ih _ _ hS
          | .inl _ | .inr (.status none _ _) | .inr .ack =>
            simpa only [Machine.liftRightProgram_pure, pure_bind] using ih _ stH h
        · obtain ⟨hH, hS⟩ := h.stepHonestParty sender i t stH
          simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_pure, bind_assoc,
            pure_bind, hH]
          exact bind_congr fun _ => bind_congr fun _ => ih _ _ hS
        · obtain ⟨hH, hS⟩ := h.stepHonestParty sender i t stH
          simpa only [Machine.liftRightProgram_pure, pure_bind, hH] using ih _ _ hS
      · obtain ⟨hr, hS⟩ := h.stepRouted sender (t + 1) C subQ
        dsimp only [dsWordSim, dsSim, StateT.run]
        simpa only [Machine.liftRightProgram_pure, pure_bind, hr] using ih _ stH hS

/-- Exact program-level UC execution equivalence between `dsWordSim n sender t` and
`dsSim n sender t (List Bool)` against `(fbc n sender (List Bool)).toProtocol`, for every static
corruption set, environment, security parameter, and auxiliary word (no query bound). -/
theorem exec_dsWordSim_eq {n : ℕ} (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (κ : ℕ) (z : List Bool) :
    exec (fbc n sender (List Bool)).toProtocol (dsWordSim n sender t) C Z κ z =
      exec (fbc n sender (List Bool)).toProtocol (dsSim n sender t (List Bool)) C Z κ z := by
  rw [exec_eq_exec_dummy _ (dsWordSim n sender t),
    exec_eq_exec_dummy _ (dsSim n sender t (List Bool)),
    exec_dummyAdversary, exec_dummyAdversary]
  refine congrArg _ ?_
  dsimp only [absorbAdversary, Machine.link, liftAdversary, Machine.liftRight, dsWordSim, dsSim]
  simp only [ProbOracleComp.sample_pure, pure_bind]
  exact dsWordSim_runFrom_eq sender t κ C (Z κ z) {}
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h0 => absurd rfl h0⟩

/-- Exact PMF-level UC execution equivalence between `dsWordSim n sender t` and
`dsSim n sender t (List Bool)` against `(fbc n sender (List Bool)).toProtocol`. -/
theorem eval_exec_dsWordSim_eq {n : ℕ} (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (κ : ℕ) (z : List Bool) :
    (exec (fbc n sender (List Bool)).toProtocol (dsWordSim n sender t) C Z κ z).eval =
      (exec (fbc n sender (List Bool)).toProtocol (dsSim n sender t (List Bool)) C Z κ z).eval :=
  congrArg ProbComp.eval (exec_dsWordSim_eq sender t C Z κ z)

/-- Exact `0`-error dummy-adversary UC simulation of `dsWordProtocol n sender t` against
`fbc n sender (List Bool)` using `dsWordSim n sender t`, for every static corruption set `C` with
`C.card ≤ t ∨ C = Finset.univ` and every (possibly unbounded) environment `Z`, `κ`, and `z`. -/
theorem eval_exec_dsWordProtocol_eq_ideal {n : ℕ} (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
    (κ : ℕ) (z : List Bool) :
    (exec (dsWordProtocol n sender t) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (fbc n sender (List Bool)).toProtocol (dsWordSim n sender t) C Z κ z).eval :=
  (eval_exec_dsWordProtocol_eq sender t (dummyAdversary n _ _) C Z κ z).trans
    ((eval_exec_dolevStrong_eq_ideal sender t C hC Z κ z).trans
      (eval_exec_dsWordSim_eq sender t C Z κ z).symm)

/-- Exact `0`-error general-adversary UC simulation of `dsWordProtocol n sender t` against
`fbc n sender (List Bool)` using `compSim (dsWordSim n sender t) A`, for every static corruption set
`C` with `C.card ≤ t ∨ C = Finset.univ` and every (possibly unbounded) adversary `A`, environment
`Z`, `κ`, and `z`. -/
theorem eval_exec_dsWordProtocol_eq_ideal_adv {n : ℕ} {AdvQ AdvR : Type}
    (sender : Fin n) (t : ℕ)
    (A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) AdvQ AdvR)
    (C : Finset (Fin n)) (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (dsWordProtocol n sender t) A C Z κ z).eval =
      (exec (fbc n sender (List Bool)).toProtocol (compSim (dsWordSim n sender t) A)
        C Z κ z).eval := by
  rw [exec_eq_exec_dummy (dsWordProtocol n sender t) A, exec_compSim]
  exact eval_exec_dsWordProtocol_eq_ideal sender t C hC (absorbAdversary C A Z) κ z

/-! ### Shared state codec, reply-length, state-growth, and request-cost bounds -/

private abbrev DSRealQ (n : ℕ) : Type :=
  RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool))

private abbrev DSRealR (n : ℕ) : Type :=
  RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))

private abbrev DSIdealQ (n : ℕ) : Type :=
  RoutedNetQ n (BroadcastInput (List Bool)) (BroadcastBackQ n (List Bool))

private abbrev DSIdealR (n : ℕ) : Type :=
  RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool))

private abbrev idealIface (n : ℕ) [NeZero n] : WordInterface (netSpec (DSIdealQ n) (DSIdealR n)) :=
  WordInterface.net (broadcastRoutedNetPort n)

/-- Potential-padded simulator state encoding transported from `encDSWordState` along
`DSWordSimState.equivWordState` (noncomputable, matching `encDSWordState`). -/
private noncomputable abbrev encDSWordSimState (n t : ℕ) (sender : Fin n) :
    DSWordSimState n ↪ List Bool :=
  (DSWordSimState.equivWordState n).toEmbedding.trans (encDSWordState n t sender)

private noncomputable def dsWordSimStateDecoder (n t : ℕ) (sender : Fin n) :
    Decoder (encDSWordSimState n t sender) :=
  (dsWordStateDecoder n t sender).mapEquiv (DSWordSimState.equivWordState n)

private theorem length_pollSubmitted_le {n : ℕ} [NeZero n] {b : ℕ}
    {m : List Bool} {out : Option (Option (List Bool))} {del : Finset (Fin n)}
    (hr : (Sum.inr (BroadcastBackR.status (some m) out del) : DSIdealR n) ∈
      OracleComp.support (ProbOracleComp.lowerWith (idealIface n) b (queryNet (.inr .poll)))) :
    m.length ≤ b := by
  simp only [queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, idealIface, WordInterface.net, Functor.map_map] at hr
  obtain ⟨w, -, hdec⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  obtain ⟨u₁, hu₁, hback⟩ := Decoder.decode_sum_eq_inr hdec
  have hlen := length_broadcastBackPort_decode_status_le hback
  have htake : (true :: u₁).length ≤ b := hu₁ ▸ List.length_take_le b w
  rw [List.length_cons] at htake
  omega

private theorem length_dsWordSim_handle_le {n : ℕ} [NeZero n] (sender : Fin n) (t : ℕ)
    (p : PPTParam n) (q : DSRealQ n) (s : DSWordSimState n) (y : DSRealR n × DSWordSimState n)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (idealIface n) p.replyBound
      (((dsWordSim n sender t p.secParam p.corrupted).handle q).run s))) :
    ((dsRoutedNetPort n).reply y.1).length ≤
        (encDSWordSimState n t sender s).length +
          (n + 8) * (((dsRoutedNetPort n).query q).length + 1) ∧
      (encDSWordSimState n t sender y.2).length ≤
        (encDSWordSimState n t sender s).length +
          dsGrowthConst n t * (((dsRoutedNetPort n).query q).length + p.replyBound + 1) := by
  have htwo : 2 ≤ (n + 8) * (((dsRoutedNetPort n).query q).length + 1) :=
    (show 2 ≤ n + 8 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hackLe : ((dsRoutedNetPort n).reply (.inr (.inl .ack))).length ≤
      (encDSWordSimState n t sender s).length +
        (n + 8) * (((dsRoutedNetPort n).query q).length + 1) := by
    change 2 ≤ _
    omega
  rcases q with _ | ⟨⟨i⟩⟩ | subQ
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    refine ⟨?_, Nat.le_add_right _ _⟩
    change 1 ≤ _
    omega
  · dsimp only [dsWordSim, StateT.run] at hy
    split_ifs at hy
    · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact ⟨hackLe, Nat.le_add_right _ _⟩
    · obtain ⟨rPoll, hrPoll, hcont⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      match rPoll with
      | .inr (.status (some m) _ _) =>
        obtain ⟨_, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hcont
        obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hret
        have hm := length_pollSubmitted_le hrPoll
        have hs1 := length_stepHonestPartyWord_le (t := t) sender i
          ({ s.hybrid with senderInput := some m }, s.syncSig)
        have hs2 := length_dsWordState_setSenderInput_le (t := t) sender (s.hybrid, s.syncSig) m
        exact ⟨hackLe, (hs1.trans hs2).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)⟩
      | .inl _ | .inr (.status none _ _) | .inr .ack =>
        obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hcont
        exact ⟨hackLe, Nat.le_add_right _ _⟩
    · obtain ⟨_, -, h1⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      obtain ⟨_, -, h2⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure h2
      exact ⟨hackLe, (length_stepHonestPartyWord_le (t := t) sender i
        (s.hybrid, s.syncSig)).trans (Nat.le_add_right _ _)⟩
    · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact ⟨hackLe, (length_stepHonestPartyWord_le (t := t) sender i
        (s.hybrid, s.syncSig)).trans (Nat.le_add_right _ _)⟩
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    obtain ⟨hr, hs⟩ := length_dsSyncSigStepRouted_le (t := t) sender p.corrupted subQ
      (s.hybrid, s.syncSig)
    have hq : ((syncSigIdealNetPort n).query subQ).length + 2 =
        ((dsRoutedNetPort n).query (.inr (.inr subQ))).length := rfl
    have hrep : ((dsRoutedNetPort n).reply
        (.inr (.inr (dsSyncSigStepRouted sender (t + 1) p.corrupted subQ s.syncSig).1))).length =
        ((syncSigIdealNetPort n).reply
          (dsSyncSigStepRouted sender (t + 1) p.corrupted subQ s.syncSig).1).length + 2 := rfl
    exact ⟨hrep ▸ hr.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _),
      hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)⟩

/-- Outgoing `WordInterface.requestCost` bound for `dsWordSim`: every activation from state `s`
sends at most `(encDSWordState n t sender (DSWordSimState.equivWordState n s)).length + n + 6`
request-cost units (encoded query length plus `1` per call) to `fbc`'s routed network port. -/
theorem isCostBounded_dsWordSim (n : ℕ) [NeZero n] (sender : Fin n) (t κ : ℕ)
    (C : Finset (Fin n))
    (q : RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
    (s : DSWordSimState n) :
    OracleComp.IsCostBounded (WordInterface.net (broadcastRoutedNetPort n)).requestCost
      (((dsWordSim n sender t κ C).handle q).run s)
      ((encDSWordState n t sender (DSWordSimState.equivWordState n s)).length + n + 6) := by
  let cost := (WordInterface.net (broadcastRoutedNetPort n)).requestCost
  rcases q with _ | ⟨⟨i⟩⟩ | _
  · exact .pure _ _
  · dsimp only [dsWordSim, StateT.run]
    split_ifs
    · exact .pure _ _
    · have hp : cost (Sum.inr (.inr .poll)) = 3 := rfl
      have hf : cost (Sum.inr (.inr .finalize)) = 3 := rfl
      refine ((OracleComp.IsCostBounded.query (cost := cost) (Sum.inr (.inr .poll))).bind
        (m := 3) fun rPoll => ?_).mono (by omega)
      match rPoll with
      | .inr (.status (some _) _ _) =>
        exact ((OracleComp.IsCostBounded.query (cost := cost) (Sum.inr (.inr .finalize))).bind
          fun _ => .pure _ 0).mono (by omega)
      | .inl _ | .inr (.status none _ _) | .inr .ack => exact .pure _ 3
    · set res := stepHonestPartyWord sender t i s.hybrid s.syncSig
      set out := (res.1.decided t i).getD none
      have hdec := (length_dsWordState_decided_le (t := t) sender res i).trans
        (length_stepHonestPartyWord_le (t := t) sender i (s.hybrid, s.syncSig))
      have hcb : cost (Sum.inr (.inr (.corruptBroadcast out))) =
          (encSilentOption encBits out).length + 4 := rfl
      have hdl : cost (Sum.inr (.inr (.deliver i))) = i.val + 4 := by
        change (encFinEnum (Fin n) i).length + 3 + 1 = i.val + 4
        rw [encFinEnum_fin_apply, encUnary_apply, List.length_replicate]
      have hi : i.val < n := i.isLt
      refine ((OracleComp.IsCostBounded.query (cost := cost)
          (Sum.inr (.inr (.corruptBroadcast out)))).bind (m := n + 3) fun _ =>
        ((OracleComp.IsCostBounded.query (cost := cost)
          (Sum.inr (.inr (.deliver i)))).bind fun _ => .pure _ 0).mono (by omega)).mono ?_
      change (encSilentOption encBits out).length + 1 ≤ _ at hdec
      dsimp only [DSWordSimState.equivWordState, Equiv.coe_fn_mk]
      omega
    · exact .pure _ _
  · exact .pure _ _

/-! ### Uniform strict-PPT simulator certificate and `compSim` closure -/

private abbrev SimCtx (n : ℕ) : Type := PPTParam n × DSWordSimState n

private abbrev SimStepArg (n : ℕ) : Type := SimCtx n × Fin n

private abbrev SimOut (n : ℕ) : Type := DSRealR n × DSWordSimState n

/-- Encoding of `(PPTParam n, DSWordSimState n)` for `dsWordSim` handler proofs. -/
private noncomputable abbrev encSimCtx (n t : ℕ) (sender : Fin n) : SimCtx n ↪ List Bool :=
  encProd (encPPTParam n) (encDSWordSimState n t sender)

/-- Encoding of `((PPTParam n, DSWordSimState n), Fin n)` for `stepParty` handler proofs. -/
private noncomputable abbrev encSimStepArg (n t : ℕ) (sender : Fin n) : SimStepArg n ↪ List Bool :=
  encProd (encSimCtx n t sender) (encFinEnum (Fin n))

/-- Encoding of `(DSRealR n, DSWordSimState n)` for `dsWordSim` handler outputs. -/
private noncomputable abbrev encSimOut (n t : ℕ) [NeZero n] (sender : Fin n) :
    SimOut n ↪ List Bool :=
  encProd (dsRoutedNetPort n).reply (encDSWordSimState n t sender)

/-- Project the submitted payload from a routed `fbc` reply when it is
`BroadcastBackR.status (some m) _ _`, and return `none` otherwise. -/
@[expose] def pollSubmitted {n : ℕ} :
    RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool)) → Option (List Bool)
  | .inr (.status (some m) _ _) => some m
  | _ => none

/-- Projecting `pollSubmitted` from a `(broadcastRoutedNetPort n).reply`-encoded reply is
polynomial time. -/
theorem computable_pollSubmitted (n : ℕ) [NeZero n] :
    ComputableInPolyTime (pollSubmitted (n := n)) (broadcastRoutedNetPort n).reply
      (encSilentOption encBits) := by
  let eT := encProd (encSilentOption encBits)
    (encProd (encSilentOption (encSilentOption encBits))
      ((broadcastPartySetEquiv n).toEmbedding.trans (encFinFn n encBool)))
  have hback : ComputableInPolyTime
      (fun r : BroadcastBackR n (List Bool) =>
        (BroadcastBackR.equivOption n (List Bool) r).elim none Prod.fst)
      (broadcastBackPort n .bits).reply (encSilentOption encBits) :=
    (show ComputableInPolyTime (fun o => o.elim none Prod.fst)
      (encSilentOption eT) (encSilentOption encBits) by realize_ppt).comp (.of_eq fun _ => rfl)
  exact (ComputableInPolyTime.sumElim (.const none) hback).of_enc_eq fun r => by
    rcases r with _ | (⟨_ | _, _, _⟩ | _) <;> rfl

private theorem computable_sim_toWord {n t : ℕ} (sender : Fin n) :
    ComputableInPolyTime (DSWordSimState.equivWordState n)
      (encDSWordSimState n t sender) (encDSWordState n t sender) :=
  .of_eq fun _ => rfl

private theorem computable_sim_ofWord {n t : ℕ} (sender : Fin n) :
    ComputableInPolyTime (DSWordSimState.equivWordState n).symm
      (encDSWordState n t sender) (encDSWordSimState n t sender) :=
  .of_eq fun _ => rfl

private theorem oppt_dsWordSim_round0 {n t : ℕ} [NeZero n] (sender : Fin n) :
    IsOraclePPTOn (encSimStepArg n t sender) (encSimOut n t sender) fun x =>
      ProbOracleComp.lowerWith (idealIface n) x.1.1.replyBound do
        let rPoll ← queryNet (.inr .poll)
        match rPoll with
        | .inr (.status (some m) _ _) =>
          let _ ← queryNet (.inr .finalize)
          let res := stepHonestPartyWord sender t x.2
            { x.1.2.hybrid with senderInput := some m } x.1.2.syncSig
          return (.inr (.inl .ack), { hybrid := res.1, syncSig := res.2 })
        | _ => return (.inr (.inl .ack), x.1.2) := by
  let port := broadcastRoutedNetPort n
  let ack : DSRealR n := .inr (.inl .ack)
  let ER := encProd (encSimStepArg n t sender) port.reply
  have hlim : ComputableInPolyTime (fun x : SimStepArg n => x.1.1.replyBound)
      (encSimStepArg n t sender) encUnary := by realize_ppt
  refine port.lowerWith_bind
    (port.isOraclePPTOn_netCall (.const (.inr .poll : DSIdealQ n)) hlim) ?_
  have hf := ComputableInPolyTime.fst (encSimStepArg n t sender) port.reply
  have hq := hf.comp (ComputableInPolyTime.fst ER encBits)
  have hset := (computable_dsWordState_setSenderInput (t := t) sender).comp
    (((computable_sim_toWord sender).comp hq.fst'.snd').prod (.snd ER encBits))
  have hstep := (computable_sim_ofWord sender).comp
    ((computable_stepHonestPartyWord sender).comp (hset.prod hq.snd'))
  refine ((idealIface n).isOraclePPTOn_lowerWith_optionCases encBits
    (lim := fun ⟨⟨⟨p, _⟩, _⟩, _⟩ => p.replyBound)
    (hs := fun z m => queryNet (.inr .finalize) >>= fun _ =>
      let ⟨⟨⟨_, st⟩, i⟩, _⟩ := z
      let res := stepHonestPartyWord sender t i
        { st.hybrid with senderInput := some m } st.syncSig
      pure (ack, { hybrid := res.1, syncSig := res.2 }))
    (hn := fun ⟨⟨⟨_, st⟩, _⟩, _⟩ => pure (ack, st))
    ((computable_pollSubmitted n).comp (.snd _ _))
    ((idealIface n).isOraclePPTOn_lowerWith_queryIgnore (fun _ => (.inr .finalize : DSIdealQ n))
      (.const ()) (.const _) (hlim.comp hq)
      (port.lowerWith_pure ((ComputableInPolyTime.const ack).prod hstep)))
    (port.lowerWith_pure ((ComputableInPolyTime.const ack).prod hf.fst'.snd'))).of_eq ?_
  rintro ⟨⟨⟨_, _⟩, _⟩, _ | (⟨_ | _, _, _⟩ | _)⟩ <;> rfl

private theorem oppt_dsWordSim_final {n t : ℕ} [NeZero n] (sender : Fin n) :
    IsOraclePPTOn (encSimStepArg n t sender) (encSimOut n t sender) fun x =>
      ProbOracleComp.lowerWith (idealIface n) x.1.1.replyBound do
        let res := stepHonestPartyWord sender t x.2 x.1.2.hybrid x.1.2.syncSig
        let out : Option (List Bool) := (res.1.decided t x.2).getD none
        let _ ← queryNet (.inr (.corruptBroadcast out))
        let _ ← queryNet (.inr (.deliver x.2))
        return (.inr (.inl .ack), { hybrid := res.1, syncSig := res.2 }) := by
  let eQ := encSum (broadcastPartyPort n .bits).query
    (encSum (encSilentOption (encSilentOption encBits)) (encSilentOption (encFinEnum (Fin n))))
  have hlim : ComputableInPolyTime (fun x : SimStepArg n => x.1.1.replyBound)
      (encSimStepArg n t sender) encUnary := by realize_ppt
  have hi := ComputableInPolyTime.snd (encSimCtx n t sender) (encFinEnum (Fin n))
  have hres := (computable_stepHonestPartyWord (t := t) sender).comp
    (((computable_sim_toWord sender).comp (ComputableInPolyTime.fst _ _).snd').prod hi)
  have hout := (show ComputableInPolyTime (fun o : Option (Option (List Bool)) => o.getD none)
    (encSilentOption (encSilentOption encBits)) (encSilentOption encBits) by realize_ppt).comp
    ((computable_dsWordState_decided (t := t) sender).comp (hres.prod hi))
  have hcb : ComputableInPolyTime (fun o => Sum.inr (Sum.inl (some o)))
      (encSilentOption encBits) eQ := by realize_ppt
  have hdl : ComputableInPolyTime (fun i => Sum.inr (Sum.inr (some i)))
      (encFinEnum (Fin n)) eQ := by realize_ppt
  exact (idealIface n).isOraclePPTOn_lowerWith_queryIgnore _ (.const ())
    (hcb.comp hout).encoding_comp hlim <|
    (idealIface n).isOraclePPTOn_lowerWith_queryIgnore _ (.const ())
      (hdl.comp hi).encoding_comp hlim <|
      (broadcastRoutedNetPort n).lowerWith_pure
        ((ComputableInPolyTime.const (.inr (.inl .ack) : DSRealR n)).prod
          ((computable_sim_ofWord sender).comp hres))

private theorem oppt_dsWordSim_stepParty {n t : ℕ} [NeZero n] (sender : Fin n) :
    IsOraclePPTOn (encSimStepArg n t sender) (encSimOut n t sender) fun x =>
      ProbOracleComp.lowerWith (idealIface n) x.1.1.replyBound
        (((dsWordSim n sender t x.1.1.secParam x.1.1.corrupted).handle
          (.inr (.inl (.stepParty x.2)))).run x.1.2) := by
  let port := broadcastRoutedNetPort n
  let ack : DSRealR n := .inr (.inl .ack)
  have hf := ComputableInPolyTime.fst (encSimCtx n t sender) (encFinEnum (Fin n))
  have hi := ComputableInPolyTime.snd (encSimCtx n t sender) (encFinEnum (Fin n))
  have hw := (computable_sim_toWord (t := t) sender).comp hf.snd'
  have _ : ComputableInPolyTime (fun x : SimStepArg n => x.1.2.syncSig.currentRound)
      (encSimStepArg n t sender) encNat := (computable_dsWordState_currentRound sender).comp hw
  have _ : ComputableInPolyTime (fun x : SimStepArg n => x.1.2.hybrid.nextRound x.2)
      (encSimStepArg n t sender) encNat :=
    (computable_dsWordState_nextRound sender).comp (hw.prod hi)
  have hstep := (computable_sim_ofWord sender).comp
    ((computable_stepHonestPartyWord sender).comp (hw.prod hi))
  exact port.lowerWith_ite (computable_finset_mem (by realize_ppt) hi)
    (port.lowerWith_pure ((ComputableInPolyTime.const ack).prod hf.snd')) <|
    port.lowerWith_ite (by realize_ppt) (oppt_dsWordSim_round0 sender) <|
      port.lowerWith_ite (by realize_ppt) (oppt_dsWordSim_final sender)
        (port.lowerWith_pure ((ComputableInPolyTime.const ack).prod hstep))

private noncomputable abbrev dsWordSimCodec (n t : ℕ) (sender : Fin n) :
    StateCodec (dsWordSim n sender t) :=
  fun _ _ => WordCodec.ofDecoder (dsWordSimStateDecoder n t sender)

private theorem dsWordSimCert_handle (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n) (encFinite (WordInterface.net (dsRoutedNetPort n)).Channel)
        encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (dsWordSim n sender t) (idealIface n)
        (WordInterface.net (dsRoutedNetPort n)) (dsWordSimCodec n t sender) x.1 x.2.1 x.2.2) := by
  let port := broadcastRoutedNetPort n
  let eCtx := encSimCtx n t sender
  have hbody : IsOraclePPTOn (encProd eCtx (dsRoutedNetPort n).query) (encSimOut n t sender)
      (fun x => ProbOracleComp.lowerWith (idealIface n) x.1.1.replyBound
        (((dsWordSim n sender t x.1.1.secParam x.1.1.corrupted).handle x.2).run x.1.2)) := by
    refine IsOraclePPTOn.of_sum_snd ?_ (IsOraclePPTOn.of_sum_snd ?_ ?_)
    · exact port.lowerWith_pure ((ComputableInPolyTime.const (.inl none : DSRealR n)).prod
        (ComputableInPolyTime.fst eCtx (broadcastPartyPort n .bits).query).snd')
    · exact IsOraclePPTOn.transport_snd (DSNetQ.equivFin n) (.of_eq fun _ => rfl)
        (oppt_dsWordSim_stepParty sender)
    · have hf := ComputableInPolyTime.fst eCtx (syncSigIdealNetPort n).query
      have hrun := (computable_dsSyncSigStepRouted (t := t) sender).comp
        (((by realize_ppt : ComputableInPolyTime (fun x : SimCtx n × _ => x.1.1.corrupted)
            (encProd eCtx (syncSigIdealNetPort n).query) (encFinite (Finset (Fin n)))).prod
          ((computable_sim_toWord sender).comp hf.snd')).prod (.snd _ _))
      have hinr : ComputableInPolyTime (fun r => (Sum.inr (Sum.inr r) : DSRealR n))
          (syncSigIdealNetPort n).reply (dsRoutedNetPort n).reply := by
        realize_ppt [dsRoutedNetPort, dsFullNetPort, WordPort.sum]
      exact port.lowerWith_pure ((hinr.comp hrun.fst').prod
        ((computable_sim_ofWord sender).comp hrun.snd'))
  exact (PPTCertificate.ofDecoder_branch (iI := idealIface n)
    (dsWordSimStateDecoder n t sender) (dsRoutedNetPort n) hbody).of_eq fun _ => rfl

private theorem dsWordSimCert_init (n : ℕ) (sender : Fin n) (t : ℕ) :
    IsPPTOn (encPPTParam n) encBits (fun p =>
      (dsWordSimCodec n t sender p.secParam p.corrupted).enc <$>
        (dsWordSim n sender t p.secParam p.corrupted).init) := by
  have hC : ComputableInPolyTime
      (fun C : Finset (Fin n) => ({ syncSig := { corrupt := C } } : DSWordSimState n))
      (encFinite (Finset (Fin n))) (encDSWordSimState n t sender) := .of_finite _
  have hp : ComputableInPolyTime (fun p : PPTParam n => p.corrupted)
      (encPPTParam n) (encFinite (Finset (Fin n))) := by realize_ppt
  exact (isPPTOn_iff_encoded.mp (hC.comp hp).isPPTOn).congr fun _ => rfl

private theorem dsWordSimCert_growth_poly (n : ℕ) [NeZero n] (t : ℕ) :
    PolyBounded (fun pair : PPTParam n × List Bool => (encProd (encPPTParam n) encBits pair).length)
      (fun pair => dsGrowthConst n t *
        (((dsRoutedNetPort n).query ((dsRoutedNetPort n).queryDecoder.decode pair.2)).length +
          pair.1.replyBound + 1)) := by
  have hq := (dsRoutedNetPort n).queryDecoder.computableInPolyTime.polyBounded_length.comp
    (g := Prod.snd) (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length
  have hb : PolyBounded
      (fun pair : PPTParam n × List Bool => (encProd (encPPTParam n) encBits pair).length)
      (fun pair => pair.1.replyBound) :=
    (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length.mono fun _ => by
      enc_len [encPPTParam_apply, encPPTParamFields]
  exact (PolyBounded.const (dsGrowthConst n t)).mul ((hq.add hb).add (.const 1))

private theorem dsWordSimCert_preserve (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    (p : PPTParam n) (req : (WordInterface.net (dsRoutedNetPort n)).Channel × List Bool)
    (s : (dsWordSim n sender t p.secParam p.corrupted).State) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (dsWordSim n sender t) (idealIface n)
      (WordInterface.net (dsRoutedNetPort n)) (dsWordSimCodec n t sender) p req
      ((dsWordSimCodec n t sender p.secParam p.corrupted).enc s))) :
    res.2.length ≤ ((dsWordSimCodec n t sender p.secParam p.corrupted).enc s).length +
      dsGrowthConst n t *
        (((dsRoutedNetPort n).query ((dsRoutedNetPort n).queryDecoder.decode req.2)).length +
          p.replyBound + 1) := by
  rw [wordHandle, (dsWordSimCodec n t sender p.secParam p.corrupted).decode_enc] at hres
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  exact (length_dsWordSim_handle_le sender t p _ s y hy).2

private noncomputable def dsWordSimCert (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    PPTCertificate (dsWordSim n sender t) (idealIface n) (WordInterface.net (dsRoutedNetPort n)) :=
  { codec := dsWordSimCodec n t sender
    init := dsWordSimCert_init n sender t
    handle := dsWordSimCert_handle n sender t
    normalize := WordCodec.computable_normalize_ofDecoder (dsWordSimStateDecoder n t sender)
    growth := fun p w => dsGrowthConst n t *
      (((dsRoutedNetPort n).query ((dsRoutedNetPort n).queryDecoder.decode w)).length +
        p.replyBound + 1)
    growth_poly := dsWordSimCert_growth_poly n t
    preserve := dsWordSimCert_preserve n sender t }

/-- For every fixed `n ≥ 1`, `sender : Fin n`, and `t : ℕ`, `dsWordSim n sender t` is uniform strict
PPT over `(broadcastRoutedNetPort n, dsRoutedNetPort n)` in this library's static-corruption
word-port UC model. (The implicit state-growth constant `dsGrowthConst n t` is exponential in
`n * (t + 2)`.) -/
theorem dsWordSim_isPPT (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    (dsWordSim n sender t).IsPPT (broadcastRoutedNetPort n) (dsRoutedNetPort n) :=
  ⟨dsWordSimCert n sender t⟩

/-- `dsWordSim n sender t` admits a `PPTCertificate` with linear per-step reply-length and
state-growth bounds: every exported reply exceeds the current encoded state by at most
`(n + 8) * (|request| + 1)` bits, and every next encoded state exceeds the current encoded state by
at most `dsGrowthConst n t * (|request| + p.replyBound + 1)` bits. The `p.replyBound` term cannot be
dropped; see `not_stepPolyBounded_dsWordSim`. -/
theorem dsWordSim_exists_stepBound (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    ∃ cert : PPTCertificate (dsWordSim n sender t)
        (WordInterface.net (broadcastRoutedNetPort n)) (WordInterface.net (dsRoutedNetPort n)),
      ∀ (p : PPTParam n)
        (q : RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
        (s : DSWordSimState n)
        (y : RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)) ×
          DSWordSimState n),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith
          (WordInterface.net (broadcastRoutedNetPort n)) p.replyBound
          (((dsWordSim n sender t p.secParam p.corrupted).handle q).run s)) →
        ((dsRoutedNetPort n).reply y.1).length ≤
            ((cert.codec p.secParam p.corrupted).enc s).length +
              (n + 8) * (((dsRoutedNetPort n).query q).length + 1) ∧
          ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
            ((cert.codec p.secParam p.corrupted).enc s).length +
              dsGrowthConst n t *
                (((dsRoutedNetPort n).query q).length + p.replyBound + 1) :=
  ⟨dsWordSimCert n sender t, length_dsWordSim_handle_le sender t⟩

/-- Composing `dsWordSim n sender t` with any `SteadyAdversaryAdmissible` real-world adversary `A`
yields a uniform strict-PPT ideal-world adversary `compSim (dsWordSim n sender t) A` over
`(broadcastRoutedNetPort n, control)` (`#5293`). -/
theorem isPPT_compSim_dsWordSim (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (dsRoutedNetPort n) control A) :
    (compSim (dsWordSim n sender t) A).IsPPT (broadcastRoutedNetPort n) control := by
  obtain ⟨⟨certA, hsteady⟩, budget, hbudget, hsends⟩ := hA
  exact certA.isPPT_comp_of_steady_of_reply_le (dsWordSimCert n sender t) hsteady budget hbudget
    (fun p req s => hsends p req.2 s) (fun _ => n + 8) (.const (n + 8))
    fun p q s y hy => (length_dsWordSim_handle_le sender t p q s y hy).1

/-! ### Computational UC profiles -/

/-- Library construction (no cited definition): real-world computational UC profile for
`dsWordProtocol n sender (n - 1)` over control port `control` (`#1212`, `#5293`). Uses
`dsRoutedNetPort n`, restricts adversaries to `SteadyAdversaryAdmissible`, and imposes no extra
condition on static corruption sets or strict-PPT environments. -/
@[expose] def dsWordSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R where
  network := dsRoutedNetPort n
  adversary A := SteadyAdversaryAdmissible (dsRoutedNetPort n) control A
  tester _ _ _ := True

/-- Library construction (no cited definition): threshold-`t` real-world computational UC profile
for `dsWordProtocol n sender t` over control port `control` (`#1212`, `#5293`). Shares the network
port and `SteadyAdversaryAdmissible` adversary condition of `dsWordSource n control`, and restricts
static corruption sets to `C.card ≤ t ∨ C = Finset.univ`. -/
@[expose] def dsWordThresholdSource (n t : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R :=
  { dsWordSource n control with tester := fun _ C _ => C.card ≤ t ∨ C = Finset.univ }

/-- Library construction (no cited definition): ideal-world computational UC profile for
`(fbc n sender (List Bool)).toProtocol` at `broadcastRoutedNetPort n`, imposing no condition beyond
strict PPT and carrying no `ExecCap` bound (`#1212`, `#10521`). -/
@[expose] def dsWordTarget (n : ℕ) [NeZero n] (Q R : Type) :
    Computational.Profile n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (BroadcastBackQ n (List Bool)) (BroadcastBackR n (List Bool)) Q R :=
  Computational.Profile.all (broadcastRoutedNetPort n)

/-- Concrete `Computational.RuntimeBudget`-indexed form of `dsWordSource n control` with reply-cap
floor `0` (`#11047`, `#1212`). -/
@[expose] def dsWordRuntimeSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (broadcastPartyPort n .bits) control
    (dsWordSource n control) (fun _ => 0)

/-- Concrete `Computational.RuntimeBudget`-indexed form of `dsWordThresholdSource n t control` with
reply-cap floor `0` (`#11047`, `#1212`). -/
@[expose] def dsWordThresholdRuntimeSource (n t : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (broadcastPartyPort n .bits) control
    (dsWordThresholdSource n t control) (fun _ => 0)

/-- Concrete `Computational.RuntimeBudget`-indexed form of `dsWordTarget n Q R` over control port
`control` with reply-cap floor `0` (`#11047`, `#1212`). -/
@[expose] def dsWordRuntimeTarget (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (BroadcastBackQ n (List Bool)) (BroadcastBackR n (List Bool)) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (broadcastPartyPort n .bits) control
    (dsWordTarget n Q R) (fun _ => 0)

/-- `dummyAdversary` satisfies `dsWordSource` (and definitionally `dsWordThresholdSource`)
eligibility over `dsRoutedNetPort n`. -/
theorem dsWordSource_eligible_dummy (n : ℕ) [NeZero n] :
    (dsWordSource n (dsRoutedNetPort n)).Eligible (dsRoutedNetPort n)
      (dummyAdversary n
        (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)))) :=
  ⟨Adversary.isPPT_dummyAdversary n (dsRoutedNetPort n),
    steadyAdversaryAdmissible_dummy n (dsRoutedNetPort n)⟩

/-! ### Arbitrary-threshold `t` concrete and asymptotic strict-PPT UC emulation steps -/

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`(n, t)` over `fSyncSigWord` without the two-value relay cap or `O(n²)` communication bound of
[DolevStrong1983] Theorem 3; restricts general adversaries to `SteadyAdversaryAdmissible`, `#5293`,
and leaves `dsWordTarget` uncapped without `ExecCap`, `#10521`; static-corruption pull-based
word-port model, not ITM UC [Canetti2020]): `Computational.ConcreteWitness` pairing any
`dsWordThresholdSource`-eligible adversary `A` with `compSim (dsWordSim n sender t) A` for
`dsWordProtocol n sender t` targeting `(fbc n sender (List Bool)).toProtocol` on all corruption sets
with `C.card ≤ t ∨ C = Finset.univ`, with identity budget map and exact error `0`. -/
theorem dsWord_concreteWitness_of_card_le (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordThresholdSource n t control).Eligible control A) :
    Computational.ConcreteWitness
      (dsWordThresholdRuntimeSource n t control) (dsWordRuntimeTarget n control)
      (dsWordProtocol n sender t) (fbc n sender (List Bool)).toProtocol
      A (compSim (dsWordSim n sender t) A) (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨isPPT_compSim_dsWordSim n sender t hA.2, trivial⟩
  carry _ _ _ _ _ h := ⟨trivial, h.2⟩
  bound κ _ C Z draw h := by
    have hs : Computational.sampled (exec (dsWordProtocol n sender t) A C Z) draw κ =
        Computational.sampled
          (exec (fbc n sender (List Bool)).toProtocol (compSim (dsWordSim n sender t) A) C Z)
          draw κ :=
      congrArg (PMF.bind (draw κ).eval)
        (funext fun z => eval_exec_dsWordProtocol_eq_ideal_adv sender t A C h.1 Z κ z)
    rw [hs, Game.advantage_self]

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`(n, t)` over `fSyncSigWord`; `SteadyAdversaryAdmissible`, `#5293`; uncapped `dsWordTarget` without
`ExecCap`, `#10521`; not ITM UC [Canetti2020]): `Computational.ConcreteEmulates` of
`(fbc n sender (List Bool)).toProtocol` by `dsWordProtocol n sender t` for arbitrary threshold `t`
(`C.card ≤ t ∨ C = Finset.univ`) over any control port `control`, with identity budget map and exact
error `0`. -/
theorem dsWord_concreteEmulates_of_card_le (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (dsWordThresholdRuntimeSource n t control) (dsWordRuntimeTarget n control)
      (dsWordProtocol n sender t) (fbc n sender (List Bool)).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨compSim (dsWordSim n sender t) _,
    dsWord_concreteWitness_of_card_le n sender t control hA⟩

/-- Intermediate step toward `#1212` (fixed `(n, t)` over `fSyncSigWord`; `dummyAdversary` only;
uncapped `dsWordTarget` without `ExecCap`, `#10521`; not ITM UC [Canetti2020]): designated uniform
strict-PPT `Computational.Witness` pairing `dummyAdversary` directly with `dsWordSim n sender t`
for arbitrary threshold `t` (`C.card ≤ t ∨ C = Finset.univ`), with no `SteadyAdversaryAdmissible`
premise. -/
theorem dsWordDummyWitness_of_card_le (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    Computational.Witness (broadcastPartyPort n .bits) (dsRoutedNetPort n)
      (dsWordThresholdSource n t (dsRoutedNetPort n))
      (dsWordTarget n
        (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
      (dsWordProtocol n sender t) (fbc n sender (List Bool)).toProtocol
      (dummyAdversary n _ _) (dsWordSim n sender t) where
  eligible := ⟨dsWordSim_isPPT n sender t, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z h := Computational.Close.of_eval_eq
    (eval_exec_dsWordProtocol_eq_ideal sender t C h.2 Z)

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`(n, t)` over `fSyncSigWord`; `SteadyAdversaryAdmissible`, `#5293`; uncapped `dsWordTarget` without
`ExecCap`, `#10521`; not ITM UC [Canetti2020]): designated uniform strict-PPT
`Computational.Witness` pairing any `dsWordThresholdSource`-eligible adversary `A` with
`compSim (dsWordSim n sender t) A` for arbitrary threshold `t`, derived from
`dsWord_concreteWitness_of_card_le` via `Computational.ConcreteWitness.toWitness_runtime`. -/
theorem dsWordWitness_of_card_le (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordThresholdSource n t control).Eligible control A) :
    Computational.Witness (broadcastPartyPort n .bits) control
      (dsWordThresholdSource n t control) (dsWordTarget n Q R)
      (dsWordProtocol n sender t) (fbc n sender (List Bool)).toProtocol
      A (compSim (dsWordSim n sender t) A) :=
  (dsWord_concreteWitness_of_card_le n sender t control hA).toWitness_runtime (.const 0)
    fun _ _ => negligible_zero

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`(n, t)` over `fSyncSigWord` without the two-value relay cap or `O(n²)` communication bound of
[DolevStrong1983] Theorem 3; `SteadyAdversaryAdmissible`, `#5293`; uncapped `dsWordTarget` without
`ExecCap`, `#10521`; not ITM UC [Canetti2020]): uniform strict-PPT `Computational.EmulatesOn` of
`(fbc n sender (List Bool)).toProtocol` by `dsWordProtocol n sender t` for arbitrary threshold `t`
(`C.card ≤ t ∨ C = Finset.univ`) over any control port `control`, derived from
`dsWord_concreteEmulates_of_card_le` via `Computational.ConcreteEmulates.toEmulatesOn_runtime`. -/
theorem dsWord_emulatesOn_admissible_of_card_le (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (broadcastPartyPort n .bits) control
      (dsWordThresholdSource n t control) (dsWordTarget n Q R)
      (dsWordProtocol n sender t) (fbc n sender (List Bool)).toProtocol :=
  (dsWord_concreteEmulates_of_card_le n sender t control).toEmulatesOn_runtime (.const 0)
    fun _ _ => negligible_zero

/-! ### Dishonest-majority (`t = n - 1`) concrete and asymptotic strict-PPT UC emulation steps -/

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`n ≥ 1` over `fSyncSigWord` without the two-value relay cap or `O(n²)` communication bound of
[DolevStrong1983] Theorem 3; `SteadyAdversaryAdmissible`, `#5293`; uncapped `dsWordTarget` without
`ExecCap`, `#10521`; not ITM UC [Canetti2020]): dishonest-majority (`t = n - 1`)
`Computational.ConcreteWitness` pairing any `dsWordSource`-eligible adversary `A` with
`compSim (dsWordSim n sender (n - 1)) A` across **all** static corruption sets `C : Finset (Fin n)`,
with identity budget map and exact error `0`. -/
theorem dsWord_concreteWitness (n : ℕ) [NeZero n] (sender : Fin n)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordSource n control).Eligible control A) :
    Computational.ConcreteWitness
      (dsWordRuntimeSource n control) (dsWordRuntimeTarget n control)
      (dsWordProtocol n sender (n - 1)) (fbc n sender (List Bool)).toProtocol
      A (compSim (dsWordSim n sender (n - 1)) A) (fun _ b => b) (fun _ _ => 0) :=
  (dsWord_concreteWitness_of_card_le n sender (n - 1) control hA).mono
    (fun _ b => b) (fun _ b => b) (fun _ _ => 0) id
    (fun _ _ C _ _ h => ⟨card_le_pred_or_eq_univ C, h.2⟩)
    (fun _ _ _ _ _ _ h => h) (fun _ _ => le_rfl)

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`n ≥ 1` over `fSyncSigWord`; `SteadyAdversaryAdmissible`, `#5293`; uncapped `dsWordTarget` without
`ExecCap`, `#10521`; not ITM UC [Canetti2020]): dishonest-majority (`t = n - 1`)
`Computational.ConcreteEmulates` of `(fbc n sender (List Bool)).toProtocol` by
`dsWordProtocol n sender (n - 1)` across all static corruption sets `C : Finset (Fin n)`, with
identity budget map and exact error `0`. -/
theorem dsWord_concreteEmulates (n : ℕ) [NeZero n] (sender : Fin n)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (dsWordRuntimeSource n control) (dsWordRuntimeTarget n control)
      (dsWordProtocol n sender (n - 1)) (fbc n sender (List Bool)).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨compSim (dsWordSim n sender (n - 1)) _,
    dsWord_concreteWitness n sender control hA⟩

/-- Intermediate step toward `#1212` (fixed `n ≥ 1` over `fSyncSigWord`; `dummyAdversary` only;
uncapped `dsWordTarget` without `ExecCap`, `#10521`; not ITM UC [Canetti2020]): dishonest-majority
(`t = n - 1`) designated uniform strict-PPT `Computational.Witness` pairing `dummyAdversary`
directly with `dsWordSim n sender (n - 1)` across all static corruption sets `C : Finset (Fin n)`,
with no `SteadyAdversaryAdmissible` premise. -/
theorem dsWordDummyWitness (n : ℕ) [NeZero n] (sender : Fin n) :
    Computational.Witness (broadcastPartyPort n .bits) (dsRoutedNetPort n)
      (dsWordSource n (dsRoutedNetPort n))
      (dsWordTarget n
        (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))))
      (dsWordProtocol n sender (n - 1)) (fbc n sender (List Bool)).toProtocol
      (dummyAdversary n _ _) (dsWordSim n sender (n - 1)) :=
  (dsWordDummyWitness_of_card_le n sender (n - 1)).mono id
    (fun C _ h => ⟨h.1, card_le_pred_or_eq_univ C⟩) (fun _ _ _ h => h)

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`n ≥ 1` over `fSyncSigWord`; `SteadyAdversaryAdmissible`, `#5293`; uncapped `dsWordTarget` without
`ExecCap`, `#10521`; not ITM UC [Canetti2020]): dishonest-majority (`t = n - 1`) designated uniform
strict-PPT `Computational.Witness` pairing any `dsWordSource`-eligible adversary `A` with
`compSim (dsWordSim n sender (n - 1)) A` across all static corruption sets `C : Finset (Fin n)`,
derived from `dsWord_concreteWitness` via `Computational.ConcreteWitness.toWitness_runtime`. -/
theorem dsWordWitness (n : ℕ) [NeZero n] (sender : Fin n)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (DSFullNetQ n (List Bool)) (DSFullNetR n (List Bool)) Q R}
    (hA : (dsWordSource n control).Eligible control A) :
    Computational.Witness (broadcastPartyPort n .bits) control
      (dsWordSource n control) (dsWordTarget n Q R)
      (dsWordProtocol n sender (n - 1)) (fbc n sender (List Bool)).toProtocol
      A (compSim (dsWordSim n sender (n - 1)) A) :=
  (dsWord_concreteWitness n sender control hA).toWitness_runtime (.const 0)
    fun _ _ => negligible_zero

/-- Intermediate step toward `#1212` (falls short of unrestricted `Computational.Realizes`: fixed
`n ≥ 1` over `fSyncSigWord` without the two-value relay cap or `O(n²)` communication bound of
[DolevStrong1983] Theorem 3; `SteadyAdversaryAdmissible`, `#5293`; uncapped `dsWordTarget` without
`ExecCap`, `#10521`; not ITM UC [Canetti2020]): dishonest-majority (`t = n - 1`) uniform strict-PPT
`Computational.EmulatesOn` of `(fbc n sender (List Bool)).toProtocol` by
`dsWordProtocol n sender (n - 1)` across all static corruption sets `C : Finset (Fin n)` over any
control port `control`, with zero computational hardness assumptions. Derived from
`dsWord_concreteEmulates` via `Computational.ConcreteEmulates.toEmulatesOn_runtime`. -/
theorem dsWord_emulatesOn_admissible (n : ℕ) [NeZero n] (sender : Fin n)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (broadcastPartyPort n .bits) control
      (dsWordSource n control) (dsWordTarget n Q R)
      (dsWordProtocol n sender (n - 1)) (fbc n sender (List Bool)).toProtocol :=
  (dsWord_concreteEmulates n sender control).toEmulatesOn_runtime (.const 0)
    fun _ _ => negligible_zero

/-! ### Sharp negative witnesses -/

/-- `DSSimState n (List Bool)` cannot carry a `WordCodec` when `n ≥ 1`, because it embeds
`SyncSigState n (List Bool)` (`isEmpty_wordCodec_syncSigState`). -/
theorem isEmpty_wordCodec_dsSimState (n : ℕ) [NeZero n] :
    IsEmpty (WordCodec (DSSimState n (List Bool))) :=
  ⟨fun c => (isEmpty_wordCodec_syncSigState n).false
    { enc := ⟨fun s => c.enc { syncSig := s },
        fun _ _ h => congrArg DSSimState.syncSig (c.enc.injective h)⟩
      decode := fun w => (c.decode w).syncSig
      decode_enc := fun s => congrArg DSSimState.syncSig (c.decode_enc { syncSig := s }) }⟩

/-- Consequently, `dsSim n sender t (List Bool)` admits no direct `Adversary.IsPPT` certificate over
any pair of word ports. -/
theorem not_dsSim_isPPT (n : ℕ) (sender : Fin n) (t : ℕ)
    (net : WordPort (RoutedNetQ n (BroadcastInput (List Bool)) (BroadcastBackQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool))))
    (control : WordPort (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)))) :
    ¬ (dsSim n sender t (List Bool)).IsPPT net control := by
  have _ : NeZero n := ⟨Nat.ne_of_gt sender.pos⟩
  exact fun ⟨cert⟩ => (isEmpty_wordCodec_dsSimState n).false (cert.codec 0 ∅)

/-- Replies of `dsWordSim n sender t` are unbounded even on states reachable with zero oracle calls
(hence at `replyBound = 0`): for `C = Finset.univ` and every `B : ℕ`, injecting a `B`-bit
sender-signed chain and advancing round `0` reaches a state from which corrupted `sender`'s
`readInbox` returns an encoded reply strictly longer than `B` bits. -/
theorem dsWordSim_reachable_reply_gt (n : ℕ) [NeZero n] (sender : Fin n) (t B : ℕ) :
    let ch : SyncSigChain n (List Bool) := ⟨List.replicate B false, [sender]⟩
    let s₁ := (dsSyncSigStepRouted sender (t + 1) Finset.univ (.inr (.inject sender ch))
      { corrupt := Finset.univ }).2
    let s₂ := (dsSyncSigStepRouted sender (t + 1) Finset.univ (.inr .advanceRound) s₁).2
    B < ((dsRoutedNetPort n).reply
      (.inr (.inr (dsSyncSigStepRouted sender (t + 1) Finset.univ
        (.inl (sender, .readInbox)) s₂).1))).length := by
  dsimp only [dsSyncSigStepRouted]
  have hrep : ∀ r : Option (SyncSigOut n (List Bool)),
      ((dsRoutedNetPort n).reply (.inr (.inr (.inl r)))).length =
        ((syncSigPartyPort n).reply r).length + 3 := fun _ => rfl
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨sender, Finset.mem_univ sender⟩
  simp only [routedPure_inr, routedPure_inl, SyncSigWordState.onBackdoor, SyncSigWordState.onInput,
    SyncSigChain.isValid, hne, Nat.zero_lt_succ, List.head?_cons, List.nodup_singleton,
    List.length_singleton, List.all_cons, List.all_nil, Finset.mem_univ, decide_true,
    Bool.true_or, Bool.and_self, and_self, ↓reduceIte, not_true_eq_false, IsEmpty.forall_iff,
    implies_true, Function.update_self, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    SyncSigWordState.prevInbox, honestOutboxChains, Finset.filter_false, Finset.biUnion_empty,
    Finset.empty_union, Finset.insert_empty, hrep, length_syncSigPartyPort_reply, encChainSet,
    length_encSortedFinset, Finset.sum_singleton, length_encSyncSigChain, List.length_replicate]
  omega

/-- `dsWordSim n sender t` is not `Machine.IsReplyBounded` for any `n ≥ 1`, `sender`, or `t`,
witnessed at `replyBound = 0` by the two-step zero-oracle-call reachable state of
`dsWordSim_reachable_reply_gt`. -/
theorem not_isReplyBounded_dsWordSim (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    ¬ Machine.IsReplyBounded (dsWordSim n sender t)
        (WordInterface.net (broadcastRoutedNetPort n)) (WordInterface.net (dsRoutedNetPort n)) := by
  rintro ⟨bound, -, hle⟩
  let p : PPTParam n := ⟨0, 0, Finset.univ⟩
  let ch : SyncSigChain n (List Bool) := ⟨List.replicate (bound p) false, [sender]⟩
  let s₁ := (dsSyncSigStepRouted sender (t + 1) Finset.univ (.inr (.inject sender ch))
    { corrupt := Finset.univ }).2
  let s₂ := (dsSyncSigStepRouted sender (t + 1) Finset.univ (.inr .advanceRound) s₁).2
  let st : DSWordSimState n := { syncSig := s₂ }
  let q : DSRealQ n := .inr (.inr (.inl (sender, .readInbox)))
  let res := dsSyncSigStepRouted sender (t + 1) Finset.univ (.inl (sender, .readInbox)) s₂
  let y : DSRealR n × DSWordSimState n := (.inr (.inr res.1), { st with syncSig := res.2 })
  have hmem : y ∈ OracleComp.support (ProbOracleComp.lowerWith (idealIface n) 0 (pure y)) := by
    rw [ProbOracleComp.lowerWith_pure]
    exact Set.mem_singleton y
  exact Nat.not_lt_of_ge (hle p q st y hmem)
    (dsWordSim_reachable_reply_gt n sender t (bound p))

/-- No `PPTCertificate` for `dsWordSim n sender t` satisfies `StepPolyBounded cert c d` for any
`c, d : ℕ`, because `StepPolyBounded` omits `PPTParam.replyBound` while a single constant-size
round-`0` `DSNetQ.stepParty sender` activation stores the arbitrary-length payload returned by
`BroadcastBackQ.poll` in `DSHybridState.senderInput`. -/
theorem not_stepPolyBounded_dsWordSim (n : ℕ) [NeZero n] (sender : Fin n) (t c d : ℕ)
    (cert : PPTCertificate (dsWordSim n sender t)
      (WordInterface.net (broadcastRoutedNetPort n)) (WordInterface.net (dsRoutedNetPort n))) :
    ¬ StepPolyBounded cert c d := by
  intro hspb
  let s₀ : DSWordSimState n := { syncSig := { corrupt := ∅ } }
  let q : DSRealQ n := .inr (.inl (.stepParty sender))
  let B := ((cert.codec 0 ∅).enc s₀).length +
    c * (((dsRoutedNetPort n).query q).length + 1) ^ d
  let nextSt (k : ℕ) : DSWordSimState n :=
    let res := stepHonestPartyWord sender t sender
      { senderInput := some (List.replicate k false) } { corrupt := ∅ }
    { hybrid := res.1, syncSig := res.2 }
  have hlen (k : ℕ) : ((cert.codec 0 ∅).enc (nextSt k)).length ≤ B := by
    let rPoll : DSIdealR n := .inr (.status (some (List.replicate k false)) none ∅)
    let rFin : DSIdealR n := .inr .ack
    let b := max ((broadcastRoutedNetPort n).reply rPoll).length
      ((broadcastRoutedNetPort n).reply rFin).length
    have hmem : ((Sum.inr (Sum.inl .ack) : DSRealR n), nextSt k) ∈
        OracleComp.support (ProbOracleComp.lowerWith (idealIface n) b
          (((dsWordSim n sender t 0 ∅).handle q).run s₀)) := by
      simp only [dsWordSim, StateT.run, q, s₀, Finset.notMem_empty, ↓reduceIte, and_self]
      refine WordInterface.mem_lowerWith_bind_iff.mpr ⟨rPoll,
        (idealIface n).mem_support_lowerWith_query (.inr .poll) rPoll b (le_max_left _ _), ?_⟩
      refine WordInterface.mem_lowerWith_bind_iff.mpr ⟨rFin,
        (idealIface n).mem_support_lowerWith_query (.inr .finalize) rFin b (le_max_right _ _), ?_⟩
      rw [ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton _
    exact (hspb ⟨0, b, ∅⟩ q s₀ _ hmem).2
  let f : ℕ → Fin (B + 1) → Option Bool := fun k i => ((cert.codec 0 ∅).enc (nextSt k))[i.val]?
  have hinj : Function.Injective f := by
    intro k₁ k₂ hfk
    have hw : (cert.codec 0 ∅).enc (nextSt k₁) = (cert.codec 0 ∅).enc (nextSt k₂) := by
      refine List.ext_getElem? fun j => ?_
      by_cases hj : j ≤ B
      · exact congrFun hfk ⟨j, Nat.lt_succ_of_le hj⟩
      · rw [List.getElem?_eq_none ((hlen k₁).trans (Nat.le_of_not_ge hj)),
          List.getElem?_eq_none ((hlen k₂).trans (Nat.le_of_not_ge hj))]
    have hst : nextSt k₁ = nextSt k₂ := (cert.codec 0 ∅).enc.injective hw
    have hinp := congrArg (fun st : DSWordSimState n => st.hybrid.senderInput) hst
    simp only [nextSt, stepHonestPartyWord, dsRoundCompute, ne_eq, not_true_eq_false,
      Nat.not_lt_zero, or_self, ↓reduceIte, Option.some.injEq] at hinp
    simpa only [List.length_replicate] using congrArg List.length hinp
  have _ : Finite ℕ := Finite.of_injective f hinj
  exact not_finite ℕ

end Cslib.Crypto.Protocols.UC.DolevStrong

end
