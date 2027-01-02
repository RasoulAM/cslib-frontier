/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMAExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMARealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.OfEUFCMAExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.OfEUFCMARealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordCertificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordExecCut
import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.WordState
import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSigConcrete
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.NormNum

/-!
# UC Dolev-Strong broadcast protocol and realization tests
-/

set_option linter.privateModule false

/-!
## Concrete Executable Tests for `fbc`, `fsyncSig`, and the Dolev–Strong UC Protocol

Seven kernel-checked concrete traces exercising `fbc`, `fsyncSig`, and `dsHybrid`/`dsProtocol`:

1. **3-party dishonest majority (`n = 3, t = 2, C = {1, 2}`, honest `sender = 0`)**: honest sender
   broadcasts `42`; forged injections of unsigned `99` are rejected; party `0` finishes with
   `extracted 0 = {42}` and `decided 2 0 = some (some 42)`.
2. **3-party corrupt-sender equivocation (`n = 3, t = 2, C = {0}`, honest `{1, 2}`)**: corrupted
   sender `0` sends `10` to party `1` and `20` to party `2`; honest parties relay in round `1`,
   both extract `{10, 20}`, and both decide `some none`.
3. **4-party late-chain pigeonhole witness (`n = 4, t = 2, C = {0, 1}`, honest `{2, 3}`)**:
   corrupted `{0, 1}` deliver `⟨77, [0, 1]⟩` only to party `3` in round `1`; party `3` broadcasts
   the length-3 chain `⟨77, [0, 1, 3]⟩` in round `2` while a forged length-3 chain `⟨88, [0, 1, 3]⟩`
   is rejected; both honest parties decide `some (some 77)`.
4. **Tightness boundary (`C.card > t`: `n = 4, t = 1, C = {0, 1}`, honest `{2, 3}`)**: corrupted
   `{0, 1}` inject `⟨77, [0, 1]⟩` only to party `2` in round `1`; party `2` decides `some (some 77)`
   while party `3` decides `some none`, confirming `fsyncSig` does not bake in agreement.
5. **No pre-emption of an honest sender**: stepping honest sender `0` before `recordSenderInput`
   leaves `ready 0 = false` and blocks `advanceRound` (and `fbc.finalize` before `broadcast` is a
   no-op); once `0` submits `42`, the protocol completes with `some (some 42)`.
6. **Direct forgery rejection (differential witness)**: `decide` check at `currentRound = 1` on a
   length-matching (`signers.length = 2`), `Nodup`, sender-rooted chain `[0, 1]` that
   `fsyncSig.onBackdoor (.inject …)` rejects the chain when honest party `0` has not signed `99`
   and accepts the exact same chain once `0` has signed `99`.
7. **Honest `sendRound` provenance (relay + corrupt-forge / unreceived-prefix rejection)**:
   honest sender `0` broadcasts `42` in round `0` and honest party `1` relays `[0, 1]` in round
   `1`, whereas under `C = {0}` honest party `1` cannot forge a round-0 chain rooted at `0` or
   relay an unreceived `[0, 1]` chain in round `1` (both `outbox 1` and `signed 1` stay empty).
-/

namespace CslibFrontierTests.Crypto.UCDolevStrongProtocol

open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.DolevStrong

private def runStep {n : ℕ} (sender : Fin n) (t : ℕ)
    (st : DSHybridState n ℕ × SyncSigState n ℕ)
    (act : Fin n ⊕ SyncSigBackQ n ℕ) : DSHybridState n ℕ × SyncSigState n ℕ :=
  match act with
  | .inl i => stepHonestParty sender t i st.1 st.2
  | .inr q => (st.1, (st.2.onBackdoor sender (t + 1) q).2)

private def runTrace {n : ℕ} (sender : Fin n) (t : ℕ)
    (init : DSHybridState n ℕ × SyncSigState n ℕ)
    (acts : List (Fin n ⊕ SyncSigBackQ n ℕ)) : DSHybridState n ℕ × SyncSigState n ℕ :=
  acts.foldl (runStep sender t) init

/-! ### 1. 3-party dishonest majority (`n = 3, t = 2, C = {1, 2}`, honest `sender = 0`) -/

private def dishonestMajEnd : DSHybridState 3 ℕ × SyncSigState 3 ℕ :=
  runTrace (0 : Fin 3) 2
    (({} : DSHybridState 3 ℕ).recordSenderInput 0 0 42, { corrupt := ({1, 2} : Finset (Fin 3)) })
    [ .inl 0,
      .inr (.inject 0 { msg := 99, signers := [0] }),
      .inr .advanceRound,
      .inl 0,
      .inr (.inject 0 { msg := 42, signers := [0, 1] }),
      .inr (.inject 0 { msg := 99, signers := [0, 1] }),
      .inr .advanceRound,
      .inl 0,
      .inr (.inject 0 { msg := 42, signers := [0, 1, 2] }),
      .inr .advanceRound,
      .inl 0 ]

theorem dishonestMaj_validity_witness :
    dishonestMajEnd.2.currentRound = 3 ∧
      dishonestMajEnd.1.extracted 0 = {42} ∧
      dishonestMajEnd.1.decided 2 0 = some (some 42) := by
  decide

/-! ### 2. 3-party corrupt-sender equivocation (`n = 3, t = 2, C = {0}`, honest `{1, 2}`) -/

private def equivocationEnd : DSHybridState 3 ℕ × SyncSigState 3 ℕ :=
  runTrace (0 : Fin 3) 2 ({}, { corrupt := ({0} : Finset (Fin 3)) })
    [ .inl 1, .inl 2,
      .inr (.inject 1 { msg := 10, signers := [0] }),
      .inr (.inject 2 { msg := 20, signers := [0] }),
      .inr .advanceRound,
      .inl 1, .inl 2,
      .inr .advanceRound,
      .inl 1, .inl 2,
      .inr .advanceRound,
      .inl 1, .inl 2 ]

theorem corruptSender_equivocation_agreement :
    equivocationEnd.2.currentRound = 3 ∧
      10 ∈ equivocationEnd.1.extracted 1 ∧ 20 ∈ equivocationEnd.1.extracted 1 ∧
      10 ∈ equivocationEnd.1.extracted 2 ∧ 20 ∈ equivocationEnd.1.extracted 2 ∧
      equivocationEnd.1.decided 2 1 = some none ∧
      equivocationEnd.1.decided 2 2 = some none := by
  decide

/-! ### 3. 4-party late-chain pigeonhole witness (`n = 4, t = 2, C = {0, 1}`, honest `{2, 3}`) -/

private def lateChainMid : DSHybridState 4 ℕ × SyncSigState 4 ℕ :=
  runTrace (0 : Fin 4) 2 ({}, { corrupt := ({0, 1} : Finset (Fin 4)) })
    [ .inl 2, .inl 3,
      .inr .advanceRound,
      .inl 2, .inl 3,
      .inr (.inject 3 { msg := 77, signers := [0, 1] }),
      .inr .advanceRound,
      .inl 2, .inl 3 ]

private def lateChainEnd : DSHybridState 4 ℕ × SyncSigState 4 ℕ :=
  runTrace (0 : Fin 4) 2 lateChainMid
    [ .inr (.inject 2 { msg := 88, signers := [0, 1, 3] }),
      .inr .advanceRound,
      .inl 2, .inl 3 ]

theorem lateChain_pigeonhole_witness :
    let forgeRes :=
      lateChainMid.2.onBackdoor (0 : Fin 4) 3 (.inject 2 { msg := 88, signers := [0, 1, 3] })
    forgeRes.1 = .injected false ∧
      forgeRes.2.injected 2 = ∅ ∧
      lateChainEnd.2.currentRound = 3 ∧
      lateChainEnd.1.decided 2 2 = some (some 77) ∧
      lateChainEnd.1.decided 2 3 = some (some 77) := by
  decide

/-! ### 4. Tightness boundary: agreement fails when `C.card > t` (`n = 4, t = 1, C = {0, 1}`) -/

private def exceedThresholdEnd : DSHybridState 4 ℕ × SyncSigState 4 ℕ :=
  runTrace (0 : Fin 4) 1 ({}, { corrupt := ({0, 1} : Finset (Fin 4)) })
    [ .inl 2, .inl 3,
      .inr .advanceRound,
      .inl 2, .inl 3,
      .inr (.inject 2 { msg := 77, signers := [0, 1] }),
      .inr .advanceRound,
      .inl 2, .inl 3 ]

theorem exceedThreshold_disagreement_witness :
    exceedThresholdEnd.2.currentRound = 2 ∧
      exceedThresholdEnd.1.decided 1 2 = some (some 77) ∧
      exceedThresholdEnd.1.decided 1 3 = some none := by
  decide

/-! ### 5. Honest sender cannot be pre-empted (`dsHybrid` and `fbc`) -/

private def preemptAttempt : DSHybridState 3 ℕ × SyncSigState 3 ℕ :=
  runTrace (0 : Fin 3) 2 ({}, { corrupt := ({1, 2} : Finset (Fin 3)) })
    [ .inl 0, .inr .advanceRound ]

private def postSubmitComplete : DSHybridState 3 ℕ × SyncSigState 3 ℕ :=
  runTrace (0 : Fin 3) 2
    (preemptAttempt.1.recordSenderInput 0 0 42, preemptAttempt.2)
    [ .inl 0, .inr .advanceRound, .inl 0, .inr .advanceRound,
      .inl 0, .inr .advanceRound, .inl 0 ]

theorem honestSender_noPreemption_witness :
    preemptAttempt.2.currentRound = 0 ∧
      preemptAttempt.2.ready 0 = false ∧
      postSubmitComplete.2.currentRound = 3 ∧
      postSubmitComplete.1.decided 2 0 = some (some 42) ∧
      (({ senderCorrupt := false } : BroadcastState 3 ℕ).onBackdoor .finalize).2.outcome =
        none := by
  decide

/-! ### 6. Direct kernel forgery rejection (length-matching differential witness) -/

theorem forgery_rejected_witness :
    let ch : SyncSigChain 3 ℕ := { msg := 99, signers := [0, 1] }
    let stUnsigned : SyncSigState 3 ℕ :=
      { currentRound := 1, corrupt := ({1, 2} : Finset (Fin 3)) }
    let stSigned : SyncSigState 3 ℕ :=
      { currentRound := 1, corrupt := ({1, 2} : Finset (Fin 3)),
        signed := fun p => if p = 0 then {99} else ∅ }
    let resReject := stUnsigned.onBackdoor (0 : Fin 3) 3 (.inject 0 ch)
    let resAccept := stSigned.onBackdoor (0 : Fin 3) 3 (.inject 0 ch)
    ch.signers.head? = some 0 ∧ ch.signers.Nodup ∧
      ch.signers.length = stUnsigned.currentRound + 1 ∧
      resReject.1 = .injected false ∧ resReject.2.injected 0 = ∅ ∧
      resAccept.1 = .injected true ∧ resAccept.2.injected 0 = {ch} := by
  decide

/-! ### 7. Honest `sendRound` provenance (relay + corrupt-forge / unreceived-prefix rejection) -/

theorem honest_sendRound_provenance_witness :
    let st0Hon : SyncSigState 2 ℕ := { corrupt := ∅ }
    let st0After0 :=
      (st0Hon.onInput (0 : Fin 2) 2 0 (.sendRound 0 {{ msg := 42, signers := [0] }})).2
    let st0After1 := (st0After0.onInput (0 : Fin 2) 2 1 (.sendRound 0 ∅)).2
    let st1Hon := (st0After1.onBackdoor (0 : Fin 2) 2 .advanceRound).2
    let st1Relay :=
      (st1Hon.onInput (0 : Fin 2) 2 1 (.sendRound 1 {{ msg := 42, signers := [0, 1] }})).2
    let st0Cor : SyncSigState 2 ℕ := { corrupt := ({0} : Finset (Fin 2)) }
    let stCorForge :=
      (st0Cor.onInput (0 : Fin 2) 2 1 (.sendRound 0 {{ msg := 99, signers := [0] }})).2
    let stCorR1 := (stCorForge.onBackdoor (0 : Fin 2) 2 .advanceRound).2
    let stCorInbox := (stCorR1.onInput (0 : Fin 2) 2 1 .readInbox).1
    let stCorUnrec :=
      (stCorR1.onInput (0 : Fin 2) 2 1 (.sendRound 1 {{ msg := 99, signers := [0, 1] }})).2
    st0After0.outbox 0 = {{ msg := 42, signers := [0] }} ∧
      st1Relay.outbox 1 = {{ msg := 42, signers := [0, 1] }} ∧
      st1Relay.signed 1 = {42} ∧
      stCorForge.outbox 1 = ∅ ∧
      stCorForge.signed 1 = ∅ ∧
      stCorInbox = some (.inbox 1 ∅) ∧
      stCorUnrec.outbox 1 = ∅ ∧
      stCorUnrec.signed 1 = ∅ := by
  decide

/-! ### 8. Dropped-chain non-signing and `C = ∅` injection rejection witnesses -/

/-- Positive self-signed batch versus negative dropped-chain non-signing (`{{ msg := 42,
signers := [] }}` leaves `signed 0 = ∅` so `.inject 1 { msg := 42, signers := [0] }` is rejected
even when `C = {2}` is nonempty) and negative `C = ∅` splicing rejection (`inject` rejects a valid
all-honest chain at `C = ∅`, contrasted with acceptance when `C = {2}` is nonempty). -/
example :
    let stDrop0 : SyncSigState 3 ℕ := { corrupt := ({2} : Finset (Fin 3)) }
    let stDrop1 := (stDrop0.onInput (0 : Fin 3) 2 0 (.sendRound 0 {{ msg := 42, signers := [] }})).2
    let stPos1 := (stDrop0.onInput (0 : Fin 3) 2 0 (.sendRound 0 {{ msg := 42, signers := [0] }})).2
    let stEmpty : SyncSigState 4 ℕ :=
      { corrupt := ∅, currentRound := 2,
        signed := fun p => if p = 0 ∨ p = 1 ∨ p = 2 then {42} else ∅ }
    let stNonempty : SyncSigState 4 ℕ := { stEmpty with corrupt := ({2} : Finset (Fin 4)) }
    let chSplice : SyncSigChain 4 ℕ := { msg := 42, signers := [0, 1, 2] }
    stDrop1.outbox 0 = ∅ ∧
      stDrop1.signed 0 = ∅ ∧
      (stDrop1.onBackdoor (0 : Fin 3) 2 (.inject 1 { msg := 42, signers := [0] })).1 =
        .injected false ∧
      stPos1.outbox 0 = {{ msg := 42, signers := [0] }} ∧
      stPos1.signed 0 = {42} ∧
      (stPos1.onBackdoor (0 : Fin 3) 2 (.inject 1 { msg := 42, signers := [0] })).1 =
        .injected true ∧
      (stEmpty.onBackdoor (0 : Fin 4) 3 (.inject 3 chSplice)).1 = .injected false ∧
      (stNonempty.onBackdoor (0 : Fin 4) 3 (.inject 3 chSplice)).1 = .injected true := by
  decide

end CslibFrontierTests.Crypto.UCDolevStrongProtocol

/-!
## Behavioral UC Realization and Tightness-Separation Tests for Dolev–Strong

Tests `dsSim` and the exact 0-error UC realization of `fbc` (`Realize.lean`) with two behavioral
checks:

1. **Corrupt-sender equivocation in both real and ideal UC executions**: explicit 3-party
   environment `equivocationEnv` (`C = {0}`) injects conflicting round-0 values `10` and `20`,
   runs all rounds, polls both honest parties, and verifies both return `some (.delivered none)`
   with probability `1` in BOTH `(dsProtocol, dummyAdversary)` and `(fbc.toProtocol, dsSim)`.
2. **Threshold tightness separation (`C.card > t` gives UC advantage `1`)**: for `n = 4, t = 1`,
   `C = {0, 1}`, explicit environment `disagreeEnv` outputs `true` with probability `1` against
   `(dsProtocol 4 0 1 ℕ, dummyAdversary)` (party `2` outputs `some 77`, party `3` outputs `none`),
   yet outputs `false` with probability `1` against `(fbc 4 0 ℕ, S)` for **every** simulator `S`
   (by `fbc_agreement`), proving distinguishing advantage `= 1`.
-/

namespace CslibFrontierTests.Crypto.UCDolevStrongRealize

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.DolevStrong
open scoped NNReal

/-! ### 1. Behavioral helper evaluating a list of network actions + two party polls -/

private def runAdvActions {n : ℕ} :
    List (Fin n ⊕ SyncSigBackQ n ℕ) → ProbOracleComp (DSExecSpec n ℕ) Unit
  | [] => pure ()
  | .inl i :: rest => do
    let _ ← queryAdv (.inr (.inl (.stepParty i)))
    runAdvActions rest
  | .inr q :: rest => do
    let _ ← queryAdv (.inr (.inr (.inr q)))
    runAdvActions rest

private def pureStep {n : ℕ} (sender : Fin n) (t : ℕ) (C : Finset (Fin n))
    (st : DSHybridState n ℕ × SyncSigState n ℕ) (act : Fin n ⊕ SyncSigBackQ n ℕ) :
    DSHybridState n ℕ × SyncSigState n ℕ :=
  match act with
  | .inl i => if i ∈ C then st else stepHonestParty sender t i st.1 st.2
  | .inr q => (st.1, (st.2.onBackdoor sender (t + 1) q).2)

private theorem closeEval_runAdvActions {n : ℕ} (sender : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (acts : List (Fin n ⊕ SyncSigBackQ n ℕ)) (st : DSHybridState n ℕ × SyncSigState n ℕ) :
    Machine.closeEval ((corruptRouter C (dsProtocol n sender t ℕ κ C)).runFrom
      (runAdvActions acts) st) = PMF.pure ((), acts.foldl (pureStep sender t C) st) := by
  induction acts generalizing st with
  | nil => rw [runAdvActions]; erw [Machine.runFrom_pure, Machine.closeEval_pure]; rfl
  | cons a rest ih =>
    cases a with
    | inl i =>
      dsimp only [runAdvActions, List.foldl, pureStep]
      erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
        closeEval_real_stepParty sender t κ C i, PMF.pure_bind]
      exact ih _
    | inr q =>
      dsimp only [runAdvActions, List.foldl, pureStep]
      erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
        closeEval_real_syncSig sender t κ C (.inr q), PMF.pure_bind]
      exact ih _

private def pollTwoEnv {n : ℕ} (acts : List (Fin n ⊕ SyncSigBackQ n ℕ)) (i j : Fin n)
    (v₁ v₂ : Option ℕ) :
    Environment n (BroadcastInput ℕ) (BroadcastOutput ℕ)
      (RoutedNetQ n (BroadcastInput ℕ) (DSFullNetQ n ℕ))
      (RoutedNetR (BroadcastOutput ℕ) (DSFullNetR n ℕ)) := fun _ _ => do
  runAdvActions acts
  let o₁ ← queryParty i .poll
  let o₂ ← queryParty j .poll
  return decide (o₁ = some (.delivered v₁) ∧ o₂ = some (.delivered v₂))

private theorem eval_exec_pollTwoEnv {n : ℕ} (sender i j : Fin n) (t κ : ℕ) (C : Finset (Fin n))
    (acts : List (Fin n ⊕ SyncSigBackQ n ℕ)) (v₁ v₂ : Option ℕ) (z : List Bool)
    (hi : i ∉ C) (hj : j ∉ C)
    (hd₁ : (acts.foldl (pureStep sender t C) ({}, { corrupt := C })).1.decided t i = some v₁)
    (hd₂ : (acts.foldl (pureStep sender t C) ({}, { corrupt := C })).1.decided t j = some v₂) :
    (exec (dsProtocol n sender t ℕ) (dummyAdversary n _ _) C
      (pollTwoEnv acts i j v₁ v₂) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  set M₀ := corruptRouter C (dsProtocol n sender t ℕ κ C)
  change Machine.closeEval (M₀.link (pollTwoEnv acts i j v₁ v₂ κ z)) = PMF.pure true
  simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_map]
  have hinit : M₀.init.eval = PMF.pure ({}, { corrupt := C }) := by
    simp only [M₀, corruptRouter, dsProtocol, compose, Machine.comp, hybridWrap, dsHybrid,
      fsyncSig, IdealFunctionality.toProtocol, pure_bind, ProbComp.eval_pure]
  erw [hinit, PMF.pure_bind]
  dsimp only [pollTwoEnv]
  erw [Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_runAdvActions sender t κ C acts, PMF.pure_bind]
  set stF := acts.foldl (pureStep sender t C) ({}, { corrupt := C })
  have hp1 : Machine.closeEval ((M₀.handle (.inl (i, .poll))).run stF) =
      PMF.pure (some (.delivered v₁), stF) := by
    erw [closeEval_real_party sender t κ C i .poll]; simp only [hi, ↓reduceIte]; erw [hd₁]; rfl
  have hp2 : Machine.closeEval ((M₀.handle (.inl (j, .poll))).run stF) =
      PMF.pure (some (.delivered v₂), stF) := by
    erw [closeEval_real_party sender t κ C j .poll]; simp only [hj, ↓reduceIte]; erw [hd₂]; rfl
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hp1, PMF.pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hp2, PMF.pure_bind,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp

/-! ### 2. Corrupt-sender equivocation in real and ideal UC executions -/

private def equivocationActs : List (Fin 3 ⊕ SyncSigBackQ 3 ℕ) :=
  [ .inl 1, .inl 2,
    .inr (.inject 1 { msg := 10, signers := [0] }),
    .inr (.inject 2 { msg := 20, signers := [0] }),
    .inr .advanceRound,
    .inl 1, .inl 2, .inr .advanceRound,
    .inl 1, .inl 2, .inr .advanceRound,
    .inl 1, .inl 2 ]

/-- In the 3-party corrupt-sender equivocation execution (`C = {0}`), both the real protocol and
the ideal execution with `dsSim` deliver `some (.delivered none)` to parties `1` and `2` with
probability `1`. -/
theorem equivocationEnv_real_and_ideal_true (κ : ℕ) (z : List Bool) :
    let Z := pollTwoEnv equivocationActs 1 2 none none
    (exec (dsProtocol 3 (0 : Fin 3) 2 ℕ) (dummyAdversary 3 _ _) ({0} : Finset (Fin 3)) Z κ z).eval =
        PMF.pure true ∧
      (exec (fbc 3 (0 : Fin 3) ℕ).toProtocol (dsSim 3 (0 : Fin 3) 2 ℕ) ({0} : Finset (Fin 3))
        Z κ z).eval = PMF.pure true := by
  have hreal := eval_exec_pollTwoEnv (0 : Fin 3) 1 2 2 κ {0} equivocationActs none none z
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨hreal, (eval_exec_dolevStrong_eq_ideal (0 : Fin 3) 2 {0} (Or.inl (by decide))
    (pollTwoEnv equivocationActs 1 2 none none) κ z).symm.trans hreal⟩

/-! ### 3. Tightness separation: `C.card > t` (`n = 4, t = 1, C = {0, 1}`) has UC advantage `1` -/

private def disagreeActs : List (Fin 4 ⊕ SyncSigBackQ 4 ℕ) :=
  [ .inl 2, .inl 3, .inr .advanceRound,
    .inl 2, .inl 3, .inr (.inject 2 { msg := 77, signers := [0, 1] }),
    .inr .advanceRound, .inl 2, .inl 3 ]

/-- When `C.card = 2 > t = 1` (`n = 4, C = {0, 1}`), `pollTwoEnv disagreeActs 2 3 (some 77) none`
outputs `true` with probability `1` in `dsProtocol 4 0 1 ℕ` and `false` with probability `1`
against `fbc 4 0 ℕ` for **every** simulator `S`, witnessing distinguishing advantage `1`. -/
theorem exceedThreshold_uc_separation
    (S : ExecAdversary 4 (BroadcastInput ℕ) (BroadcastOutput ℕ)
      (BroadcastBackQ 4 ℕ) (BroadcastBackR 4 ℕ)
      (RoutedNetQ 4 (BroadcastInput ℕ) (DSFullNetQ 4 ℕ))
      (RoutedNetR (BroadcastOutput ℕ) (DSFullNetR 4 ℕ)))
    (κ : ℕ) (z : List Bool) :
    advantage (dsProtocol 4 (0 : Fin 4) 1 ℕ) (fbc 4 (0 : Fin 4) ℕ).toProtocol
      (dummyAdversary 4 _ _) S ({0, 1} : Finset (Fin 4))
      (pollTwoEnv disagreeActs 2 3 (some 77) none) κ z = 1 := by
  set C : Finset (Fin 4) := {0, 1}
  have h2 : (2 : Fin 4) ∉ C := by decide
  have h3 : (3 : Fin 4) ∉ C := by decide
  have hreal := eval_exec_pollTwoEnv (0 : Fin 4) 2 3 1 κ C disagreeActs (some 77) none z
    h2 h3 (by decide) (by decide)
  have hideal : (exec (fbc 4 (0 : Fin 4) ℕ).toProtocol S C
      (pollTwoEnv disagreeActs 2 3 (some 77) none) κ z).eval = PMF.pure false := by
    set M₁ := execMachine (fbc 4 (0 : Fin 4) ℕ).toProtocol S κ C
    change Machine.closeEval (M₁.link (pollTwoEnv disagreeActs 2 3 (some 77) none κ z)) =
      PMF.pure false
    simp only [Machine.link, Machine.closeEval_bind, Machine.closeEval_sample,
      Machine.closeEval_map]
    refine (PMF.bind_const M₁.init.eval (PMF.pure false)).symm.trans ?_ |>.symm
    refine congrArg (PMF.bind M₁.init.eval) (funext fun s => ?_)
    dsimp only [pollTwoEnv]
    erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
    set μ := Machine.closeEval (M₁.runFrom (runAdvActions disagreeActs) s)
    refine (PMF.bind_const μ (PMF.pure false)).symm.trans ?_
    refine congrArg (PMF.bind μ) (funext fun ⟨_, sA, sF⟩ => ?_)
    have hp : ∀ {i : Fin 4}, i ∉ C → Machine.closeEval ((M₁.handle (.inl (i, .poll))).run
        (sA, sF)) = PMF.pure ((sF.onInput 0 i .poll).1, (sA, sF)) := fun hi => by
      erw [execMachine_handle_inl_of_notMem _ _ _ _ hi]
      simp only [fbc, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
        map_pure, BroadcastState.onInput]; split_ifs <;> rfl
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hp h2, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, hp h3, PMF.pure_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    have hneq : ¬ ((sF.onInput 0 2 .poll).1 = some (.delivered (some 77)) ∧
        (sF.onInput 0 3 .poll).1 = some (.delivered none)) := by
      rintro ⟨ho2, ho3⟩
      have heq := fbc_agreement (0 : Fin 4) κ C (pure ()) (s₁ := sF) (x := ((), sF))
        (by
          erw [Machine.runFrom_pure, Machine.closeEval_pure]
          exact (PMF.mem_support_pure_iff _ _).mpr rfl)
        ho2 ho3
      cases heq
    simp [hneq]
  rw [advantage, hreal, hideal]
  simp [Game.advantage, Game.succProbability]

end CslibFrontierTests.Crypto.UCDolevStrongRealize

/-!
## Concrete Security Bounds and Separations for `fsyncSig`

Non-vacuous concrete checks for
`CslibFrontier/Crypto/Protocols/UC/Functionality/SyncSigConcrete.lean`:
* observational equality `exec_fsyncSigMonitor_eq` and `PMF.pure true` evaluation on a
  four-query honest two-party round trace;
* `Game.SuccWithin.not_of_lt` refutations at query budget `4` against a `private` broken variant
  whose `.inject` skips `SyncSigChain.isValid`;
* a three-query `sender ∈ C` trace scoring `.senderForgery` probability `1` against honest
  `fsyncSigMonitor`, showing `sender ∉ C` in `fsyncSig_unforgeable_succWithin` cannot be dropped.
-/

section ConcreteUcSyncSig

namespace CslibFrontierTests.Crypto.ConcreteUcSyncSig

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

private def syncSigBrokenBackdoor {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (q : SyncSigBackQ n M) (s : SyncSigMonitorState n M) :
    SyncSigBackR n M × SyncSigMonitorState n M :=
  match q with
  | .inject recipient ch =>
    if s.sig.currentRound < rounds then
      (.injected true, { s with
        sig := { s.sig with
          injected := Function.update s.sig.injected recipient
            (insert ch (s.sig.injected recipient)) } })
    else (.injected false, s)
  | q => SyncSigMonitorState.backdoor sender rounds q s

private def fsyncSigBroken (n : ℕ) (sender : Fin n) (rounds : ℕ) (M : Type) [DecidableEq M] :
    IdealFunctionality n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) :=
  { fsyncSigMonitor n sender rounds M with
    onBackdoor := fun q s => pure (syncSigBrokenBackdoor sender rounds q s) }

private noncomputable def brokenSyncSigEventGame {n : ℕ} {M : Type} [DecidableEq M]
    {AdvQ AdvR : Type} (sender : Fin n) (rounds : ℕ) (ev : SyncSigSecurityEvent)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR) (κ : ℕ) : Game :=
  let F := fsyncSigBroken n sender rounds M
  ((ProbComp.eval (execMachine F.toProtocol A κ C).init).bind fun st₀ =>
    (Machine.closeEval ((execMachine F.toProtocol A κ C).runFrom (Z κ z) st₀)).map
      fun (_, (_, s)) => s.event ev)

private def syncSigForgeAttack {n : ℕ} {M : Type} (sender : Fin n) (m₀ : M) :
    Environment n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) :=
  fun _ _ => do
    let _ ← queryParty sender (.sendRound 0 ∅)
    let _ ← queryAdv (.inr (.inject sender ⟨m₀, [sender, sender]⟩))
    let _ ← queryAdv (.inr .advanceRound)
    let _ ← queryParty sender .readInbox
    pure true

private theorem syncSigForgeAttack_isQueryBounded {n : ℕ} {M : Type} (sender : Fin n) (m₀ : M)
    (κ : ℕ) (z : List Bool) :
    (syncSigForgeAttack sender m₀ κ z).IsQueryBounded 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem closeEval_corruptRouter_step {n : ℕ} {In Out BackQ BackR α : Type}
    {C : Finset (Fin n)} (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ)
    {q : (Fin n × In) ⊕ RoutedNetQ n In BackQ}
    {s : F.State}
    {v : protocolSpec n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR) q × F.State}
    (h : ((corruptRouter C (F.toProtocol κ C)).handle q).run s = pure v)
    (cont : protocolSpec n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR) q →
      ProbOracleComp (protocolSpec n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR)) α) :
    Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom
        (ProbOracleComp.query q >>= cont) s) =
      Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (cont v.1) v.2) :=
  Machine.closeEval_runFrom_query_pure _ _ _ _ _ cont (congrArg Machine.closeEval h)

private theorem brokenSyncSigEventGame_dummyAdversary {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (ev : SyncSigSecurityEvent)
    (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M))) (κ : ℕ) :
    brokenSyncSigEventGame sender rounds ev (dummyAdversary n _ _) C z Z κ =
      (Machine.closeEval
        ((corruptRouter C ((fsyncSigBroken n sender rounds M).toProtocol κ C)).runFrom
          (Z κ z) { sig := { corrupt := C } })).map
        fun res => res.2.event ev := by
  dsimp only [brokenSyncSigEventGame]
  let F := fsyncSigBroken n sender rounds M
  let A₁ := liftAdversary (n := n) (In := SyncSigIn n M) (Out := SyncSigOut n M)
    (dummyAdversary n (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M)) κ C)
  let s₀ : (corruptRouter C (F.toProtocol κ C)).State :=
    ({ sig := { corrupt := C } } : SyncSigMonitorState n M)
  have hinit : ProbComp.eval (execMachine F.toProtocol (dummyAdversary n _ _) κ C).init =
      PMF.pure ((PUnit.unit, s₀) :
        (execMachine F.toProtocol (dummyAdversary n _ _) κ C).State) := by
    simp [execMachine, Machine.comp, dummyAdversary, liftAdversary, Machine.liftRight,
      Machine.id, corruptRouter, IdealFunctionality.toProtocol, F, fsyncSigBroken,
      fsyncSigMonitor, s₀]
  have hrun : (execMachine F.toProtocol (dummyAdversary n _ _) κ C).runFrom (Z κ z)
      (PUnit.unit, s₀) = (fun x => (x.1, PUnit.unit, x.2)) <$>
        (corruptRouter C (F.toProtocol κ C)).runFrom (Z κ z) s₀ := by
    refine (Machine.runFrom_comp A₁ (corruptRouter C (F.toProtocol κ C)) (Z κ z)
      (PUnit.unit : A₁.State) s₀).trans ?_
    have hlid : A₁.runFrom (Z κ z) (PUnit.unit : A₁.State) =
        (fun a => (a, PUnit.unit)) <$> Z κ z := by
      refine (Machine.runFrom_map_state A₁ (Machine.id _) _root_.id (fun q s => ?_) (Z κ z)
        (PUnit.unit : A₁.State)).trans ?_
      · rcases q with _ | q <;> simp only [A₁, liftAdversary, dummyAdversary, Machine.liftRight,
          Machine.id, StateT.run_lift, bind_pure_comp, Machine.liftRightProgram_map,
          Machine.liftRightProgram_query, Prod.map_id, id_map] <;> rfl
      · erw [Machine.runFrom_id, Functor.map_map]
        rfl
    erw [hlid, Machine.runFrom_map, Functor.map_map]
    rfl
  erw [hinit, PMF.pure_bind, hrun, Machine.closeEval_map, PMF.map_comp]
  rfl

private theorem succProbability_syncSigForgeAttack_broken {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (hrounds : 1 ≤ rounds) (m₀ : M)
    (ev : SyncSigSecurityEvent)
    (hev : ev = .invalidChain ∨ ev = .senderForgery ∨ (ev = .missingHonestSigner ∧ n ≤ 2))
    (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (brokenSyncSigEventGame sender rounds ev (dummyAdversary n _ _)
        (Finset.univ.erase sender) z (syncSigForgeAttack sender m₀) κ) = 1 := by
  let F := fsyncSigBroken n sender rounds M
  let C : Finset (Fin n) := Finset.univ.erase sender
  have hnotC : sender ∉ C := Finset.notMem_erase sender Finset.univ
  have h0 : 0 < rounds := hrounds
  have hallReady : ∀ i, i ∉ C → Function.update (fun _ => false) sender true i = true :=
    fun i hi => by
      simp [show i = sender from
        not_not.mp fun h => hi (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)]
  have hl := F.corruptRouter_handle_inl_run_pure κ C
    (onIn := SyncSigMonitorState.input sender rounds) fun _ _ _ => rfl
  have hr := F.corruptRouter_handle_inr_run_pure κ C
    (onIn := SyncSigMonitorState.input sender rounds)
    (onBack := syncSigBrokenBackdoor sender rounds) (fun _ _ _ => rfl) fun _ _ => rfl
  let s₀ : SyncSigMonitorState n M := { sig := { corrupt := C } }
  let ch : SyncSigChain n M := ⟨m₀, [sender, sender]⟩
  let s₁ := (SyncSigMonitorState.input sender rounds sender (.sendRound 0 ∅) s₀).2
  let s₂ := (syncSigBrokenBackdoor sender rounds (.inject sender ch) s₁).2
  let s₃ := (syncSigBrokenBackdoor sender rounds .advanceRound s₂).2
  have h1 : ((corruptRouter C (F.toProtocol κ C)).handle
      (.inl (sender, .sendRound 0 ∅))).run s₀ = pure (some .ack, s₁) := by
    rw [hl sender (.sendRound 0 ∅) s₀]
    exact congrArg pure (Prod.ext
      (by simp [s₀, SyncSigMonitorState.input, SyncSigState.onInput, hnotC, h0])
      (by simp [s₁, hnotC]))
  have h2 : ((corruptRouter C (F.toProtocol κ C)).handle (.inr (.inr (.inject sender ch)))).run
      s₁ = pure (.inr (.injected true), s₂) := by
    rw [hr (.inr (.inject sender ch)) s₁]
    erw [routedPure_inr]
    exact congrArg pure (Prod.ext (congrArg Sum.inr (by simp [syncSigBrokenBackdoor,
      SyncSigMonitorState.input, SyncSigState.onInput, s₁, s₀, hnotC, h0])) rfl)
  have h3 : ((corruptRouter C (F.toProtocol κ C)).handle (.inr (.inr .advanceRound))).run s₂ =
      pure (.inr (.advanced true), s₃) := by
    rw [hr (.inr .advanceRound) s₂]
    erw [routedPure_inr]
    exact congrArg pure (Prod.ext (congrArg Sum.inr (by simp [syncSigBrokenBackdoor,
      SyncSigMonitorState.backdoor, SyncSigState.onBackdoor, SyncSigMonitorState.input,
      SyncSigState.onInput, s₂, s₁, s₀, hnotC, h0, eq_true hallReady])) rfl)
  suffices hgame : brokenSyncSigEventGame sender rounds ev (dummyAdversary n _ _) C z
      (syncSigForgeAttack sender m₀) κ = PMF.pure true by
    rw [Game.succProbability, hgame]
    simp
  rw [brokenSyncSigEventGame_dummyAdversary]
  dsimp only [syncSigForgeAttack]
  erw [closeEval_corruptRouter_step F κ h1 _, closeEval_corruptRouter_step F κ h2 _,
    closeEval_corruptRouter_step F κ h3 _,
    closeEval_corruptRouter_step F κ (hl sender .readInbox s₃) _,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp only [s₃, s₂, s₁, s₀, ch, syncSigBrokenBackdoor, SyncSigMonitorState.backdoor,
    SyncSigState.onBackdoor, SyncSigMonitorState.input, SyncSigState.onInput, hnotC,
    not_false_eq_true, h0, ↓reduceIte, and_self, Function.update_self, eq_true hallReady,
    honestOutboxChains]
  rcases hev with rfl | rfl | ⟨rfl, hn⟩
  · simp [SyncSigMonitorState.event, SyncSigChain.isValid]
  · simp [SyncSigMonitorState.event]
  · have hcard : C.card < 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    simp [SyncSigMonitorState.event, hcard]

/-- On a four-query honest two-party round trace, both `fsyncSigMonitor` and `fsyncSig` evaluate
to `PMF.pure true` and agree by `exec_fsyncSigMonitor_eq`. -/
example (κ : ℕ) (z : List Bool) :
    let honestEnv :
        Environment 2 (SyncSigIn 2 Bool) (SyncSigOut 2 Bool)
          (RoutedNetQ 2 (SyncSigIn 2 Bool) (SyncSigBackQ 2 Bool))
          (RoutedNetR (SyncSigOut 2 Bool) (SyncSigBackR 2 Bool)) := fun _ _ => do
      let _ ← queryParty 0 (.sendRound 0 {⟨true, [0]⟩})
      let _ ← queryParty 1 (.sendRound 0 ∅)
      let _ ← queryAdv (.inr .advanceRound)
      let r ← queryParty 1 .readInbox
      pure (r == some (.inbox 1 {⟨true, [0]⟩}))
    (exec (fsyncSigMonitor 2 0 1 Bool).toProtocol
        (dummyAdversary 2 _ _) ∅ honestEnv κ z).eval = PMF.pure true ∧
      (exec (fsyncSig 2 0 1 Bool).toProtocol
        (dummyAdversary 2 _ _) ∅ honestEnv κ z).eval = PMF.pure true := by
  intro honestEnv
  let F := fsyncSig 2 0 1 Bool
  let C : Finset (Fin 2) := ∅
  have hl := F.corruptRouter_handle_inl_run_pure κ C
    (onIn := SyncSigState.onInput 0 1) fun _ _ _ => rfl
  have hr := F.corruptRouter_handle_inr_run_pure κ C
    (onIn := SyncSigState.onInput 0 1) (onBack := SyncSigState.onBackdoor 0 1)
    (fun _ _ _ => rfl) fun _ _ => rfl
  have heval :
      (exec F.toProtocol (dummyAdversary 2 _ _) C honestEnv κ z).eval = PMF.pure true := by
    rw [exec_dummyAdversary]
    change Machine.closeEval (ProbOracleComp.sample
        (pure ({ corrupt := C } : SyncSigState 2 Bool)) >>= fun s =>
      Prod.fst <$> (corruptRouter C (F.toProtocol κ C)).runFrom (honestEnv κ z) s) = PMF.pure true
    rw [ProbOracleComp.sample_pure, pure_bind, Machine.closeEval_map]
    dsimp only [honestEnv, queryParty, queryAdv]
    erw [closeEval_corruptRouter_step F κ (hl 0 (.sendRound 0 {⟨true, [0]⟩}) _) _,
      closeEval_corruptRouter_step F κ (hl 1 (.sendRound 0 ∅) _) _,
      closeEval_corruptRouter_step F κ (hr (.inr .advanceRound) _) _,
      closeEval_corruptRouter_step F κ (hl 1 .readInbox _) _,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp [F, C, fsyncSig, SyncSigState.onInput, SyncSigState.onBackdoor, SyncSigState.canSendChain,
      SyncSigChain.isValid, honestOutboxChains, routedPure_inr, Fin.univ_succ,
      Finset.filter_singleton]
  exact ⟨congrArg ProbComp.eval
    (exec_fsyncSigMonitor_eq 0 1 (dummyAdversary 2 _ _) C honestEnv κ z) |>.trans heval, heval⟩

/-- Against `fsyncSigBroken` at `C = Finset.univ.erase 0`, no `.invalidChain`, `.senderForgery`,
or `.missingHonestSigner` bound below `1` holds at query budget `4`. -/
example :
    ¬ Game.SuccWithin
        (brokenSyncSigEventGame (M := Bool) (0 : Fin 2) 1 .invalidChain (dummyAdversary 2 _ _)
          (Finset.univ.erase 0) [])
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (brokenSyncSigEventGame (M := Bool) (0 : Fin 2) 1 .senderForgery (dummyAdversary 2 _ _)
          (Finset.univ.erase 0) [])
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (brokenSyncSigEventGame (M := Bool) (0 : Fin 2) 1 .missingHonestSigner
          (dummyAdversary 2 _ _) (Finset.univ.erase 0) [])
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨Game.SuccWithin.not_of_lt 0 4 (syncSigForgeAttack 0 true)
      (syncSigForgeAttack_isQueryBounded 0 true 0 [])
      (lt_of_lt_of_eq (by norm_num)
        (succProbability_syncSigForgeAttack_broken (0 : Fin 2) 1 le_rfl true
          .invalidChain (Or.inl rfl) 0 []).symm),
    Game.SuccWithin.not_of_lt 0 4 (syncSigForgeAttack 0 true)
      (syncSigForgeAttack_isQueryBounded 0 true 0 [])
      (lt_of_lt_of_eq (by norm_num)
        (succProbability_syncSigForgeAttack_broken (0 : Fin 2) 1 le_rfl true
          .senderForgery (Or.inr (Or.inl rfl)) 0 []).symm),
    Game.SuccWithin.not_of_lt 0 4 (syncSigForgeAttack 0 true)
      (syncSigForgeAttack_isQueryBounded 0 true 0 [])
      (lt_of_lt_of_eq (by norm_num)
        (succProbability_syncSigForgeAttack_broken (0 : Fin 2) 1 le_rfl true
          .missingHonestSigner (Or.inr (Or.inr ⟨rfl, by decide⟩)) 0 []).symm)⟩

/-- When `sender ∈ C` (`C = {0}` for `n = 1`), injecting a sender-signed chain without `sendRound`
triggers `.senderForgery` with probability `1` against `fsyncSigMonitor`, so `sender ∉ C` in
`fsyncSig_unforgeable_succWithin` cannot be dropped. -/
example (κ : ℕ) :
    Game.succProbability
      (syncSigEventGame (0 : Fin 1) 1 .senderForgery (dummyAdversary 1 _ _) {0} []
        (fun _ _ => do
          let _ ← queryAdv (.inr (.inject 0 ⟨true, [0]⟩))
          let _ ← queryAdv (.inr .advanceRound)
          let _ ← queryAdv (.inl (0, .readInbox))
          pure true) κ) = 1 := by
  let F := fsyncSigMonitor 1 (0 : Fin 1) 1 Bool
  let C : Finset (Fin 1) := {0}
  have hr := F.corruptRouter_handle_inr_run_pure κ C
    (onIn := SyncSigMonitorState.input 0 1)
    (onBack := SyncSigMonitorState.backdoor 0 1) (fun _ _ _ => rfl) (fun _ _ => rfl)
  suffices hgame : syncSigEventGame (0 : Fin 1) 1 .senderForgery (dummyAdversary 1 _ _) C []
      _ κ = PMF.pure true by
    rw [Game.succProbability, hgame]
    simp
  rw [syncSigEventGame_dummyAdversary]
  erw [closeEval_corruptRouter_step F κ (hr (.inr (.inject 0 ⟨true, [0]⟩)) _) _,
    closeEval_corruptRouter_step F κ (hr (.inr .advanceRound) _) _,
    closeEval_corruptRouter_step F κ (hr (.inl (0, .readInbox)) _) _,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp [F, C, fsyncSigMonitor, SyncSigMonitorState.input, SyncSigMonitorState.backdoor,
    SyncSigMonitorState.event, SyncSigState.onInput, SyncSigState.onBackdoor,
    SyncSigChain.isValid, routedPure_inl, routedPure_inr]

end CslibFrontierTests.Crypto.ConcreteUcSyncSig

end ConcreteUcSyncSig

/-!
## Word-State `fSyncSigWord` Execution, Codec, Strict-PPT, and Reply-Bound Tests
-/

section SyncSigWordPPTTests

namespace CslibFrontierTests.Crypto.SyncSigWordPPT

open Cslib Cslib.Crypto.Protocols.UC

/-- Multi-round `n = 3, C = {1}` trace on `SyncSigWordState` over `List Bool` payloads: exercises
round-0 signing, forgery rejection, round-1 honest relay, valid corrupt injection, round-2 inbox
delivery (matching unordered `Finset` semantics), and `inspectParty`. -/
theorem syncSigWord_multiRound_relay_and_forgery :
    let m₁ : List Bool := [true, false, true, true, false]
    let m₂ : List Bool := [false, false, true]
    let ch0 : SyncSigChain 3 (List Bool) := ⟨m₁, [0]⟩
    let ch01 : SyncSigChain 3 (List Bool) := ⟨m₁, [0, 1]⟩
    let ch02 : SyncSigChain 3 (List Bool) := ⟨m₁, [0, 2]⟩
    let chForge0 : SyncSigChain 3 (List Bool) := ⟨m₂, [0]⟩
    let chForge01 : SyncSigChain 3 (List Bool) := ⟨m₂, [0, 1]⟩
    let s0 : SyncSigWordState 3 := { corrupt := ({1} : Finset (Fin 3)) }
    let s1 := (s0.onInput 0 3 0 (.sendRound 0 {ch0})).2
    let s2 := (s1.onInput 0 3 2 (.sendRound 0 ∅)).2
    let forgeR0 := s2.onBackdoor 0 3 (.inject 2 chForge0)
    let adv0 := forgeR0.2.onBackdoor 0 3 .advanceRound
    let inbox1 := adv0.2.onInput 0 3 2 .readInbox
    let r1a := (adv0.2.onInput 0 3 0 (.sendRound 1 ∅)).2
    let r1b := (r1a.onInput 0 3 2 (.sendRound 1 {ch02})).2
    let view2 := r1b.onBackdoor 0 3 (.inspectParty 2)
    let injOk := r1b.onBackdoor 0 3 (.inject 0 ch01)
    let injBad := injOk.2.onBackdoor 0 3 (.inject 0 chForge01)
    let adv1 := injBad.2.onBackdoor 0 3 .advanceRound
    let inbox2 := adv1.2.onInput 0 3 0 .readInbox
    forgeR0.1 = .injected false ∧ adv0.1 = .advanced true ∧
      inbox1.1 = some (.inbox 1 {ch0}) ∧ view2.1 = .partyView 1 true {ch02} ∧
      injOk.1 = .injected true ∧ injBad.1 = .injected false ∧ adv1.1 = .advanced true ∧
      inbox2.1 = some (.inbox 2 {ch01, ch02}) := by
  intro m₁ m₂ ch0 ch01 ch02 chForge0 chForge01 s0 s1 s2 forgeR0 adv0 inbox1 r1a r1b view2 injOk
    injBad adv1 inbox2
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [Finset.pair_comm]
  decide

/-- Codec round-trip, order-independence of `encChainSet`, and length bounds on a 19-bit payload
(larger than any fixed small-domain encoding). -/
theorem syncSigWord_codec_roundTrip_and_len :
    let w : List Bool := List.replicate 17 true ++ [false, true]
    let chA : SyncSigChain 3 (List Bool) := ⟨w, [0]⟩
    let chB : SyncSigChain 3 (List Bool) := ⟨[false], [0, 2]⟩
    let qIn : Fin 3 × SyncSigIn 3 (List Bool) := (0, .sendRound 12 {chA, chB})
    let qBk : SyncSigBackQ 3 (List Bool) := .inject 2 chA
    (syncSigPartyPort 3).queryDecoder.decode ((syncSigPartyPort 3).query qIn) = qIn ∧
      (syncSigBackPort 3).queryDecoder.decode ((syncSigBackPort 3).query qBk) = qBk ∧
      (syncSigIdealNetPort 3).queryDecoder.decode ((syncSigIdealNetPort 3).query (.inl qIn)) =
        .inl qIn ∧
      encChainSet 3 {chA, chB} = encChainSet 3 {chB, chA} ∧
      39 ≤ (encSyncSigChain 3 chA).length ∧
      (encChainSet 3 {chA, chB}).length ≤ ((syncSigPartyPort 3).query qIn).length ∧
      (encSyncSigChain 3 chA).length ≤ ((syncSigBackPort 3).query qBk).length := by
  intro w chA chB qIn qBk
  refine ⟨(syncSigPartyPort 3).queryDecoder.decode_enc _,
    (syncSigBackPort 3).queryDecoder.decode_enc _,
    (syncSigIdealNetPort 3).queryDecoder.decode_enc _,
    congrArg (encChainSet 3) (Finset.pair_comm chA chB),
    ?_, length_syncSigPartyPort_query_sendRound_le 0 12 {chA, chB},
    length_syncSigBackPort_query_inject_le 2 chA⟩
  rw [length_encSyncSigChain]
  have hw : chA.msg.length = 19 := rfl
  omega

/-- Non-vacuity witness instantiating `fSyncSigWord_isPPT`, `fSyncSigWord_exists_stepPolyBounded`,
`not_fsyncSig_isPPT`, `not_isReplyBounded_fSyncSigWord`, `not_isReplyBounded_fsyncSig`,
`fSyncSigWord_replyCap_zero`, `fSyncSigWord_exists_reachable_reply_gt`, and
`eval_exec_fSyncSigWord_eq`. -/
theorem syncSigWord_ppt_and_replyBounds {AdvQ AdvR : Type}
    (A : ExecAdversary 3 (SyncSigIn 3 (List Bool)) (SyncSigOut 3 (List Bool))
      (SyncSigBackQ 3 (List Bool)) (SyncSigBackR 3 (List Bool)) AdvQ AdvR)
    (Z : Environment 3 (SyncSigIn 3 (List Bool)) (SyncSigOut 3 (List Bool)) AdvQ AdvR)
    (Z₀ : ℕ → List Bool →
      ProbOracleComp (protocolSpec 3 (SyncSigIn 3 (List Bool)) (SyncSigOut 3 (List Bool))
        (SyncSigBackQ 3 (List Bool)) (SyncSigBackR 3 (List Bool))) Bool) :
    (fSyncSigWord 3 0 2).IsPPT (syncSigPartyPort 3) (syncSigBackPort 3) ∧
      (fSyncSigWord 3 0 2).toProtocol.IsPPT (syncSigPartyPort 3) (syncSigBackPort 3) ∧
      (∃ cert : PPTCertificate (fSyncSigWord 3 0 2).toProtocol WordInterface.empty
        (WordInterface.protocol (syncSigPartyPort 3) (syncSigBackPort 3)),
        StepPolyBounded cert 11 1) ∧
      ¬ (fsyncSig 3 0 2 (List Bool)).IsPPT (syncSigPartyPort 3) (syncSigBackPort 3) ∧
      ¬ Machine.IsReplyBounded (fSyncSigWord 3 0 0).toProtocol WordInterface.empty
        (WordInterface.protocol (syncSigPartyPort 3) (syncSigBackPort 3)) ∧
      ¬ Machine.IsReplyBounded (fSyncSigWord 3 0 2).toProtocol WordInterface.empty
        (WordInterface.protocol (syncSigPartyPort 3) (syncSigBackPort 3)) ∧
      ¬ Machine.IsReplyBounded (fsyncSig 3 0 2 (List Bool)).toProtocol WordInterface.empty
        (WordInterface.protocol (syncSigPartyPort 3) (syncSigBackPort 3)) ∧
      Computational.ReplyCapOn (fSyncSigWord 3 0 0).toProtocol WordInterface.empty
        (WordInterface.protocol (syncSigPartyPort 3) (syncSigBackPort 3)) ({1} : Finset (Fin 3))
        Z₀ ∧
      (exec (fSyncSigWord 3 0 2).toProtocol A ({1} : Finset (Fin 3)) Z 4 []).eval =
        (exec (fsyncSig 3 0 2 (List Bool)).toProtocol A ({1} : Finset (Fin 3)) Z 4 []).eval ∧
      (∃ (trace : List ((Fin 3 × SyncSigIn 3 (List Bool)) ⊕ SyncSigBackQ 3 (List Bool)))
          (q : (Fin 3 × SyncSigIn 3 (List Bool)) ⊕ SyncSigBackQ 3 (List Bool)),
        let s := trace.foldl (SyncSigWordState.step 0 2) { corrupt := ∅ }
        10 < match q with
          | .inl (i, x) => ((syncSigPartyPort 3).reply (s.onInput 0 2 i x).1).length
          | .inr bq => ((syncSigBackPort 3).reply (s.onBackdoor 0 2 bq).1).length) :=
  ⟨fSyncSigWord_isPPT 3 0 2, (fSyncSigWord_isPPT 3 0 2).toProtocol,
    fSyncSigWord_exists_stepPolyBounded 3 0 2,
    not_fsyncSig_isPPT 3 0 2 _ _, not_isReplyBounded_fSyncSigWord 3 0 0,
    not_isReplyBounded_fSyncSigWord 3 0 2, not_isReplyBounded_fsyncSig 3 0 2,
    fSyncSigWord_replyCap_zero 3 0 {1} Z₀, eval_exec_fSyncSigWord_eq 0 2 A {1} Z 4 [],
    by
      obtain ⟨tr, q, hq⟩ := fSyncSigWord_exists_reachable_reply_gt 3 0 Nat.zero_lt_two ∅ 10
      refine ⟨tr, q, ?_⟩
      rcases q with ⟨i, x⟩ | bq
      · exact hq
      · exact hq⟩

end CslibFrontierTests.Crypto.SyncSigWordPPT

end SyncSigWordPPTTests

/-!
## Word-State `dsWordProtocol` Codec, Completeness, Strict-PPT, and Boundary Tests
-/

section DolevStrongWordStateTests

namespace CslibFrontierTests.Crypto.DolevStrongWordState

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.DolevStrong

/-- Word-port and state-codec round-trips on `n = 3` across empty, 3-bit, and 40-bit payloads,
plus executable `dsWordStep` round-0 sender extraction and positive encoded-state length. -/
theorem dsWordProtocol_ports_and_codec_roundTrip :
    let m0 : List Bool := []
    let m1 : List Bool := [true, false, true]
    let m2 : List Bool := List.replicate 40 true
    let qP : Fin 3 × BroadcastInput (List Bool) := (0, .broadcast m2)
    let qN : DSFullNetQ 3 (List Bool) :=
      .inr (.inr (.inject 2 { msg := m1, signers := [0, 1] }))
    let qR : RoutedNetQ 3 (BroadcastInput (List Bool)) (DSFullNetQ 3 (List Bool)) :=
      .inr (.inl (.stepParty 1))
    let st0 : DSWordState 3 := ({}, { corrupt := ∅ })
    (broadcastPartyPort 3 .bits).queryDecoder.decode
        ((broadcastPartyPort 3 .bits).query (0, .broadcast m0)) = (0, .broadcast m0) ∧
      (broadcastPartyPort 3 .bits).queryDecoder.decode
        ((broadcastPartyPort 3 .bits).query qP) = qP ∧
      (dsFullNetPort 3).queryDecoder.decode ((dsFullNetPort 3).query qN) = qN ∧
      (dsRoutedNetPort 3).queryDecoder.decode ((dsRoutedNetPort 3).query qR) = qR ∧
      (dsWordStateDecoder 3 2 0).decode (encDSWordState 3 2 0 st0) = st0 ∧
      0 < (encDSWordState 3 2 0 st0).length ∧
      (dsWordStep (0 : Fin 3) 2 ∅ (.inr (.inl (.stepParty 0)))
        (dsWordStep (0 : Fin 3) 2 ∅ (.inl (0, .broadcast m1)) st0).2).2.1.extracted 0 = {m1} := by
  intro m0 m1 m2 qP qN qR st0
  exact ⟨(broadcastPartyPort 3 .bits).queryDecoder.decode_enc _,
    (broadcastPartyPort 3 .bits).queryDecoder.decode_enc _,
    (dsFullNetPort 3).queryDecoder.decode_enc _,
    (dsRoutedNetPort 3).queryDecoder.decode_enc _,
    (dsWordStateDecoder 3 2 0).decode_enc _,
    length_encDSWordState_pos 0 st0,
    by decide⟩

/-- Closed non-vacuity and sharp negative witnesses for `dsWordProtocol` at `n = 1, 2, 3`
(including dishonest-majority `t = n - 1` and threshold `n = 3, t = 1`), arbitrary `List Bool`
honest completeness, `not_dsProtocol_isPPT`, `not_isReplyBounded_dsWordProtocol`, and the
two-step reachable reply-length witness. -/
theorem dsWordProtocol_ppt_and_boundaries (m : List Bool) (κ : ℕ) (z : List Bool) :
    (dsWordProtocol 1 0 0).IsPPT (broadcastPartyPort 1 .bits) (dsFullNetPort 1) ∧
      (dsWordProtocol 2 0 1).IsPPT (broadcastPartyPort 2 .bits) (dsFullNetPort 2) ∧
      (dsWordProtocol 3 0 1).IsPPT (broadcastPartyPort 3 .bits) (dsFullNetPort 3) ∧
      (dsWordProtocol 3 0 2).IsPPT (broadcastPartyPort 3 .bits) (dsFullNetPort 3) ∧
      (∃ cert : PPTCertificate (dsWordProtocol 3 0 2) WordInterface.empty
        (WordInterface.protocol (broadcastPartyPort 3 .bits) (dsFullNetPort 3)),
        StepPolyBounded cert (dsGrowthConst 3 2) 1) ∧
      (exec (dsWordProtocol 1 0 0) (dummyAdversary 1 _ _) ∅
        (honestBroadcastEnv 1 0 0 (List Bool) m) κ z).eval = PMF.pure true ∧
      (exec (dsWordProtocol 2 0 1) (dummyAdversary 2 _ _) ∅
        (honestBroadcastEnv 2 0 1 (List Bool) m) κ z).eval = PMF.pure true ∧
      (exec (dsWordProtocol 3 0 2) (dummyAdversary 3 _ _) ∅
        (honestBroadcastEnv 3 0 2 (List Bool) m) κ z).eval = PMF.pure true ∧
      ¬ (dsProtocol 1 0 0 (List Bool)).IsPPT (broadcastPartyPort 1 .bits) (dsFullNetPort 1) ∧
      ¬ (dsProtocol 2 0 1 (List Bool)).IsPPT (broadcastPartyPort 2 .bits) (dsFullNetPort 2) ∧
      ¬ (dsProtocol 3 0 2 (List Bool)).IsPPT (broadcastPartyPort 3 .bits) (dsFullNetPort 3) ∧
      ¬ Machine.IsReplyBounded (dsWordProtocol 2 0 1) WordInterface.empty
        (WordInterface.protocol (broadcastPartyPort 2 .bits) (dsFullNetPort 2)) ∧
      ¬ Machine.IsReplyBounded (dsWordProtocol 3 0 2) WordInterface.empty
        (WordInterface.protocol (broadcastPartyPort 3 .bits) (dsFullNetPort 3)) ∧
      40 < ((dsFullNetPort 3).reply
        (dsWordStep (0 : Fin 3) 2 ∅ (.inr (.inr (.inr (.inspectParty 0))))
          (dsWordStep (0 : Fin 3) 2 ∅ (.inr (.inl (.stepParty 0)))
            (dsWordStep (0 : Fin 3) 2 ∅
              (.inl (0, .broadcast (List.replicate 40 false)))
              ({}, { corrupt := ∅ })).2).2).1).length :=
  ⟨dsWordProtocol_isPPT 1 0 0, dsWordProtocol_isPPT 2 0 1,
    dsWordProtocol_isPPT 3 0 1, dsWordProtocol_isPPT 3 0 2,
    dsWordProtocol_exists_stepPolyBounded 3 0 2,
    eval_exec_dsWordProtocol_honest_complete 0 0 m κ z,
    eval_exec_dsWordProtocol_honest_complete 0 1 m κ z,
    eval_exec_dsWordProtocol_honest_complete 0 2 m κ z,
    not_dsProtocol_isPPT 1 0 0 _ _, not_dsProtocol_isPPT 2 0 1 _ _,
    not_dsProtocol_isPPT 3 0 2 _ _,
    not_isReplyBounded_dsWordProtocol 2 0 1, not_isReplyBounded_dsWordProtocol 3 0 2,
    dsWordProtocol_reachable_reply_gt 3 0 2 40⟩

end CslibFrontierTests.Crypto.DolevStrongWordState

end DolevStrongWordStateTests

/-!
## Word-State `dsWordSim` Strict-PPT, UC Emulation, `RuntimeBudget`, and `ReplyCapOn` Tests
-/

section DolevStrongWordRealizeTests

namespace CslibFrontierTests.Crypto.DolevStrongWordRealize

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.DolevStrong
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Confirms `dsWordSim` compiles as a computable Lean definition (not `noncomputable`). -/
private def computableSim3 := dsWordSim 3 0 2

/-- Concrete `n = 1, 2, 3` instantiations of `dsWordSim` and `dsWordProtocol` strict-PPT UC
emulation of `fbc` (including dishonest-majority `t = n - 1` and threshold `n = 3, t = 1`),
computable-simulator initialization, `broadcastRoutedNetPort` and transported state-decoder
round-trips, arbitrary-payload ideal-world honest completeness, and sharp negative witnesses
(`not_dsSim_isPPT`, `not_isReplyBounded_dsWordSim`, `not_stepPolyBounded_dsWordSim`, and
`dsWordSim_reachable_reply_gt`). -/
theorem dsWordRealize_ppt_emulation_and_boundaries {Q R : Type} (control : WordPort Q R)
    (m : List Bool) (κ : ℕ) (z : List Bool) :
    let qI : RoutedNetQ 3 (BroadcastInput (List Bool)) (BroadcastBackQ 3 (List Bool)) :=
      .inr (.corruptBroadcast (some m))
    let st0 : DSWordSimState 3 := { syncSig := { corrupt := ∅ } }
    let dSim := (dsWordStateDecoder 3 2 0).mapEquiv (DSWordSimState.equivWordState 3)
    (computableSim3 0 ∅).init = pure st0 ∧
      (broadcastRoutedNetPort 3).queryDecoder.decode ((broadcastRoutedNetPort 3).query qI) = qI ∧
      dSim.decode (encDSWordState 3 2 0 (DSWordSimState.equivWordState 3 st0)) = st0 ∧
      (fbc 3 (0 : Fin 3) (List Bool)).IsPPT (broadcastPartyPort 3 .bits)
        (broadcastBackPort 3 .bits) ∧
      (dsWordSim 1 0 0).IsPPT (broadcastRoutedNetPort 1) (dsRoutedNetPort 1) ∧
      (dsWordSim 2 0 1).IsPPT (broadcastRoutedNetPort 2) (dsRoutedNetPort 2) ∧
      (dsWordSim 3 0 1).IsPPT (broadcastRoutedNetPort 3) (dsRoutedNetPort 3) ∧
      (dsWordSim 3 0 2).IsPPT (broadcastRoutedNetPort 3) (dsRoutedNetPort 3) ∧
      (dsWordSim 3 0 2).PolyBounded 2 ∧
      OracleComp.IsCostBounded (WordInterface.net (broadcastRoutedNetPort 3)).requestCost
        (((dsWordSim 3 0 2 0 ∅).handle (.inr (.inl (.stepParty 0)))).run st0)
        ((encDSWordState 3 2 0 (DSWordSimState.equivWordState 3 st0)).length + 3 + 6) ∧
      (∃ cert : PPTCertificate (dsWordSim 3 0 2)
          (WordInterface.net (broadcastRoutedNetPort 3)) (WordInterface.net (dsRoutedNetPort 3)),
        ∀ (p : PPTParam 3)
          (q : RoutedNetQ 3 (BroadcastInput (List Bool)) (DSFullNetQ 3 (List Bool)))
          (s : DSWordSimState 3)
          (y : RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 3 (List Bool)) ×
            DSWordSimState 3),
          y ∈ OracleComp.support (ProbOracleComp.lowerWith
            (WordInterface.net (broadcastRoutedNetPort 3)) p.replyBound
            (((dsWordSim 3 0 2 p.secParam p.corrupted).handle q).run s)) →
          ((dsRoutedNetPort 3).reply y.1).length ≤
              ((cert.codec p.secParam p.corrupted).enc s).length +
                (3 + 8) * (((dsRoutedNetPort 3).query q).length + 1) ∧
            ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
              ((cert.codec p.secParam p.corrupted).enc s).length +
                dsGrowthConst 3 2 *
                  (((dsRoutedNetPort 3).query q).length + p.replyBound + 1)) ∧
      (compSim (dsWordSim 3 0 2) (dummyAdversary 3 _ _)).IsPPT
        (broadcastRoutedNetPort 3) (dsRoutedNetPort 3) ∧
      Computational.ConcreteEmulates (dsWordRuntimeSource 1 control) (dsWordRuntimeTarget 1 control)
        (dsWordProtocol 1 0 0) (fbc 1 0 (List Bool)).toProtocol (fun _ b => b) (fun _ _ => 0) ∧
      Computational.ConcreteEmulates (dsWordRuntimeSource 2 control) (dsWordRuntimeTarget 2 control)
        (dsWordProtocol 2 0 1) (fbc 2 0 (List Bool)).toProtocol (fun _ b => b) (fun _ _ => 0) ∧
      Computational.ConcreteEmulates (dsWordRuntimeSource 3 control) (dsWordRuntimeTarget 3 control)
        (dsWordProtocol 3 0 2) (fbc 3 0 (List Bool)).toProtocol (fun _ b => b) (fun _ _ => 0) ∧
      Computational.ConcreteEmulates (dsWordThresholdRuntimeSource 3 1 control)
        (dsWordRuntimeTarget 3 control) (dsWordProtocol 3 0 1) (fbc 3 0 (List Bool)).toProtocol
        (fun _ b => b) (fun _ _ => 0) ∧
      Computational.EmulatesOn (broadcastPartyPort 1 .bits) control
        (dsWordSource 1 control) (dsWordTarget 1 Q R)
        (dsWordProtocol 1 0 0) (fbc 1 0 (List Bool)).toProtocol ∧
      Computational.EmulatesOn (broadcastPartyPort 2 .bits) control
        (dsWordSource 2 control) (dsWordTarget 2 Q R)
        (dsWordProtocol 2 0 1) (fbc 2 0 (List Bool)).toProtocol ∧
      Computational.EmulatesOn (broadcastPartyPort 3 .bits) control
        (dsWordSource 3 control) (dsWordTarget 3 Q R)
        (dsWordProtocol 3 0 2) (fbc 3 0 (List Bool)).toProtocol ∧
      Computational.EmulatesOn (broadcastPartyPort 3 .bits) control
        (dsWordThresholdSource 3 1 control) (dsWordTarget 3 Q R)
        (dsWordProtocol 3 0 1) (fbc 3 0 (List Bool)).toProtocol ∧
      (exec (fbc 2 (0 : Fin 2) (List Bool)).toProtocol (dsWordSim 2 0 1) ∅
        (honestBroadcastEnv 2 0 1 (List Bool) m) κ z).eval = PMF.pure true ∧
      (exec (fbc 3 (0 : Fin 3) (List Bool)).toProtocol (dsWordSim 3 0 2) ∅
        (honestBroadcastEnv 3 0 2 (List Bool) m) κ z).eval = PMF.pure true ∧
      ¬ (dsSim 1 0 0 (List Bool)).IsPPT (broadcastRoutedNetPort 1) (dsRoutedNetPort 1) ∧
      ¬ (dsSim 2 0 1 (List Bool)).IsPPT (broadcastRoutedNetPort 2) (dsRoutedNetPort 2) ∧
      ¬ (dsSim 3 0 2 (List Bool)).IsPPT (broadcastRoutedNetPort 3) (dsRoutedNetPort 3) ∧
      ¬ Machine.IsReplyBounded (dsWordSim 2 0 1)
        (WordInterface.net (broadcastRoutedNetPort 2)) (WordInterface.net (dsRoutedNetPort 2)) ∧
      ¬ Machine.IsReplyBounded (dsWordSim 3 0 2)
        (WordInterface.net (broadcastRoutedNetPort 3)) (WordInterface.net (dsRoutedNetPort 3)) ∧
      (∀ (c d : ℕ) (cert : PPTCertificate (dsWordSim 3 0 2)
        (WordInterface.net (broadcastRoutedNetPort 3)) (WordInterface.net (dsRoutedNetPort 3))),
        ¬ StepPolyBounded cert c d) ∧
      40 < ((dsRoutedNetPort 3).reply
        (.inr (.inr (dsSyncSigStepRouted (0 : Fin 3) 3 Finset.univ (.inl (0, .readInbox))
          (dsSyncSigStepRouted (0 : Fin 3) 3 Finset.univ (.inr .advanceRound)
            (dsSyncSigStepRouted (0 : Fin 3) 3 Finset.univ
              (.inr (.inject 0 ⟨List.replicate 40 false, [0]⟩))
              { corrupt := Finset.univ }).2).2).1))).length := by
  intro qI st0 dSim
  exact ⟨rfl, (broadcastRoutedNetPort 3).queryDecoder.decode_enc qI, dSim.decode_enc st0,
    fbc_isPPT 0 .bits, dsWordSim_isPPT 1 0 0, dsWordSim_isPPT 2 0 1,
    dsWordSim_isPPT 3 0 1, dsWordSim_isPPT 3 0 2, dsWordSim_polyBounded 3 0 2,
    isCostBounded_dsWordSim 3 0 2 0 ∅ (.inr (.inl (.stepParty 0))) st0,
    dsWordSim_exists_stepBound 3 0 2,
    isPPT_compSim_dsWordSim 3 0 2 (steadyAdversaryAdmissible_dummy 3 (dsRoutedNetPort 3)),
    dsWord_concreteEmulates 1 0 control, dsWord_concreteEmulates 2 0 control,
    dsWord_concreteEmulates 3 0 control, dsWord_concreteEmulates_of_card_le 3 0 1 control,
    dsWord_emulatesOn_admissible 1 0 control, dsWord_emulatesOn_admissible 2 0 control,
    dsWord_emulatesOn_admissible 3 0 control,
    dsWord_emulatesOn_admissible_of_card_le 3 0 1 control,
    (eval_exec_dsWordProtocol_eq_ideal (0 : Fin 2) 1 ∅ (Or.inl (by simp)) _ κ z).symm.trans
      (eval_exec_dsWordProtocol_honest_complete 0 1 m κ z),
    (eval_exec_dsWordProtocol_eq_ideal (0 : Fin 3) 2 ∅ (Or.inl (by simp)) _ κ z).symm.trans
      (eval_exec_dsWordProtocol_honest_complete 0 2 m κ z),
    not_dsSim_isPPT 1 0 0 _ _, not_dsSim_isPPT 2 0 1 _ _, not_dsSim_isPPT 3 0 2 _ _,
    not_isReplyBounded_dsWordSim 2 0 1, not_isReplyBounded_dsWordSim 3 0 2,
    not_stepPolyBounded_dsWordSim 3 0 2, dsWordSim_reachable_reply_gt 3 0 2 40⟩

private def runNetList {n : ℕ} :
    List (DSFullNetQ n (List Bool)) → ProbOracleComp (DSExecSpec n (List Bool)) Unit
  | [] => pure ()
  | a :: rest => do
    let _ ← queryAdv (.inr a)
    runNetList rest

/-- Active environment submitting its auxiliary word `z` to `sender`, driving a fixed schedule of
network activations `acts`, and checking whether party `target` outputs `.delivered (some z)`. -/
private def activeBroadcastEnv (n : ℕ) (sender target : Fin n)
    (acts : List (DSFullNetQ n (List Bool))) :
    Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (RoutedNetQ n (BroadcastInput (List Bool)) (DSFullNetQ n (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))) :=
  fun _ z => do
    let _ ← queryParty sender (.broadcast z)
    runNetList acts
    let out ← queryParty target .poll
    pure (decide (out = some (.delivered (some z))))

private theorem activeBroadcastEnv_isPPT (n : ℕ) [NeZero n] (sender target : Fin n)
    (acts : List (DSFullNetQ n (List Bool))) :
    (activeBroadcastEnv n sender target acts).IsPPT
      (broadcastPartyPort n .bits) (dsRoutedNetPort n) := by
  let iface := WordInterface.exec (broadcastPartyPort n .bits) (dsRoutedNetPort n)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hbc : ComputableInPolyTime
      (fun e : EnvParam => (broadcastPartyPort n .bits).query (sender, .broadcast e.aux))
      encEnvParam encBits :=
    (show ComputableInPolyTime (fun e : EnvParam => (sender, some e.aux))
      encEnvParam (encProd (encFinEnum (Fin n)) (encSilentOption encBits)) by
        realize_ppt).encoding_comp
  have hacts : ∀ l : List (DSFullNetQ n (List Bool)),
      IsOraclePPTOn encEnvParam encUnit fun e =>
        ProbOracleComp.lowerWith iface e.replyBound (runNetList l) := by
    intro l
    induction l with
    | nil => exact iface.isOraclePPTOn_lowerWith_pure (.const ())
    | cons a rest ih =>
      exact iface.isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inr (.inr a))
        (.const _) (.const _) hlim ih
  have hpoll : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith iface e.replyBound
        (ProbOracleComp.query (Sum.inl (target, BroadcastInput.poll)) >>= fun out =>
          pure (decide ((broadcastPartyPort n .bits).reply out =
            (broadcastPartyPort n .bits).reply (some (.delivered (some e.aux)))))) := by
    refine iface.isOraclePPTOn_lowerWith_queryBind (q := fun _ => Sum.inl (target, .poll))
      (k := fun e w => pure (decide (w =
        (broadcastPartyPort n .bits).reply (some (.delivered (some e.aux))))))
      (.const _) (.const _) hlim (iface.isOraclePPTOn_lowerWith_pure ?_)
    have hexp : ComputableInPolyTime
        (fun p : EnvParam × List Bool =>
          (broadcastPartyPort n .bits).reply (some (.delivered (some p.1.aux))))
        (encProd encEnvParam encBits) encBits :=
      (show ComputableInPolyTime (fun p : EnvParam × List Bool => some (some p.1.aux))
        (encProd encEnvParam encBits) (encSilentOption (encSilentOption encBits)) by
          realize_ppt).encoding_comp
    have _ := hexp
    realize_ppt
  have hpoll' : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith iface e.replyBound
        (queryParty target .poll >>= fun out =>
          pure (decide (out = some (.delivered (some e.aux))))) :=
    hpoll.congr fun e _ o s => congrArg (fun m => ProbOracleComp.runWith o m s) <|
      congrArg (ProbOracleComp.lowerWith iface e.replyBound) <| bind_congr fun out =>
        congrArg pure (decide_eq_decide.mpr (broadcastPartyPort n .bits).reply.injective.eq_iff)
  exact iface.isOraclePPTOn_lowerWith_queryIgnore (fun e => .inl (sender, .broadcast e.aux))
    (.const (Sum.inl () : iface.Channel)) hbc hlim <|
    iface.isOraclePPTOn_lowerWith_bind
      (k := fun e _ => queryParty target .poll >>= fun out =>
        pure (decide (out = some (.delivered (some e.aux)))))
      (hacts acts)
      (hpoll'.preprocess (ComputableInPolyTime.fst encEnvParam encUnit))

private theorem closeEval_runNetList_dsWord {n : ℕ} (sender : Fin n) (t κ : ℕ)
    (C : Finset (Fin n)) (acts : List (DSFullNetQ n (List Bool))) (st : DSWordState n) :
    Machine.closeEval ((corruptRouter C (dsWordProtocol n sender t κ C)).runFrom
        (runNetList acts) st) =
      PMF.pure ((), acts.foldl (fun s a => (dsWordStep sender t C (.inr a) s).2) st) := by
  let M := corruptRouter C (dsWordProtocol n sender t κ C)
  induction acts generalizing st with
  | nil =>
    exact (congrArg Machine.closeEval (Machine.runFrom_pure M () st)).trans
      (Machine.closeEval_pure _)
  | cons a rest ih =>
    have hstep : Machine.closeEval ((M.handle (.inr (.inr a))).run st) =
        PMF.pure (.inr (dsWordStep sender t C (.inr a) st).1,
          (dsWordStep sender t C (.inr a) st).2) := by
      let P := dsWordProtocol n sender t κ C
      let stP : P.State := st
      let f : DSFullNetR n (List Bool) →
          RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool)) := Sum.inr
      have hp : (P.handle (.inr a)).run stP = pure (dsWordStep sender t C (.inr a) st) :=
        dsWordProtocol_handle_eq_pure sender t κ C (.inr a) st
      have hm : (f <$> P.handle (.inr a)).run stP =
          pure (.inr (dsWordStep sender t C (.inr a) st).1,
            (dsWordStep sender t C (.inr a) st).2) := by
        rw [StateT.run_map, hp]
        exact map_pure _ _
      exact (congrArg Machine.closeEval hm).trans (Machine.closeEval_pure _)
    exact (Machine.closeEval_runFrom_query_pure M (.inr (.inr a)) st _ _ _ hstep).trans (ih _)

private def honestActs2 : List (DSFullNetQ 2 (List Bool)) :=
  [ .inl (.stepParty 0), .inl (.stepParty 1), .inr (.inr .advanceRound),
    .inl (.stepParty 0), .inl (.stepParty 1), .inr (.inr .advanceRound),
    .inl (.stepParty 0), .inl (.stepParty 1) ]

private theorem honestActs2_decided :
    (honestActs2.foldl (fun s a => (dsWordStep (0 : Fin 2) 1 ∅ (.inr a) s).2)
      (dsWordStep (0 : Fin 2) 1 ∅ (.inl (0, .broadcast [true, false, true]))
        ({}, { corrupt := ∅ })).2).1.decided 1 1 = some (some [true, false, true]) := by
  decide

private theorem activeBroadcastEnv_eval_of_decided (m : List Bool)
    (acts : List (DSFullNetQ 2 (List Bool)))
    (hdec : (acts.foldl (fun s a => (dsWordStep (0 : Fin 2) 1 ∅ (.inr a) s).2)
      (dsWordStep (0 : Fin 2) 1 ∅ (.inl (0, .broadcast m))
        ({}, { corrupt := ∅ })).2).1.decided 1 1 = some (some m)) :
    (exec (dsWordProtocol 2 0 1) (dummyAdversary 2 _ _) ∅
      (activeBroadcastEnv 2 0 1 acts) 0 m).eval = PMF.pure true := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  let P := dsWordProtocol 2 0 1 0 ∅
  let M := corruptRouter (∅ : Finset (Fin 2)) P
  let w₀ : DSWordState 2 := ({}, { corrupt := ∅ })
  let w₁ : DSWordState 2 := (dsWordStep (0 : Fin 2) 1 ∅ (.inl (0, .broadcast m)) w₀).2
  let w₂ : DSWordState 2 :=
    acts.foldl (fun s a => (dsWordStep (0 : Fin 2) 1 ∅ (.inr a) s).2) w₁
  let s₀ : M.State := w₀
  let s₁ : M.State := w₁
  let s₂ : M.State := w₂
  have hinit : M.init.eval = PMF.pure s₀ := by
    simp only [M, P, s₀, w₀, corruptRouter, dsWordProtocol, compose, Machine.comp, hybridWrap,
      dsHybrid, IdealFunctionality.toProtocol, fSyncSigWord, pure_bind, ProbComp.eval_pure]
  have hparty : ∀ (i : Fin 2) (x : BroadcastInput (List Bool)) (w : DSWordState 2),
      Machine.closeEval ((M.handle (.inl (i, x))).run w) =
        PMF.pure (dsWordStep (0 : Fin 2) 1 ∅ (.inl (i, x)) w) := fun i x w =>
    (congrArg Machine.closeEval
      ((congrFun (congrArg StateT.run
        (corruptRouter_handle_inl_of_notMem ∅ P (Finset.notMem_empty i) x)) w).trans
        (dsWordProtocol_handle_eq_pure (0 : Fin 2) 1 0 ∅ (.inl (i, x)) w))).trans
      (Machine.closeEval_pure _)
  have hbc_step : dsWordStep (0 : Fin 2) 1 ∅ (.inl (0, .broadcast m)) w₀ = (none, w₁) := by
    simp [dsWordStep, w₁]
  have hbc : Machine.closeEval ((M.handle (.inl (0, .broadcast m))).run s₀) =
      PMF.pure (none, s₁) :=
    (hparty 0 (.broadcast m) w₀).trans (congrArg PMF.pure hbc_step)
  have hpoll_step : dsWordStep (0 : Fin 2) 1 ∅ (.inl (1, .poll)) w₂ =
      (some (.delivered (some m)), w₂) := by
    have hdec' : w₂.1.decided 1 1 = some (some m) := hdec
    simp [dsWordStep, hdec']
  have hpoll : Machine.closeEval ((M.handle (.inl (1, .poll))).run s₂) =
      PMF.pure (some (.delivered (some m)), s₂) :=
    (hparty 1 .poll w₂).trans (congrArg PMF.pure hpoll_step)
  have hacts : Machine.closeEval (M.runFrom (runNetList acts) s₁) = PMF.pure ((), s₂) :=
    closeEval_runNetList_dsWord (0 : Fin 2) 1 0 ∅ acts w₁
  have hrun : Machine.closeEval (M.runFrom (activeBroadcastEnv 2 0 1 acts 0 m) s₀) =
      PMF.pure (true, s₂) := by
    refine (Machine.closeEval_runFrom_query_pure M (.inl (0, .broadcast m)) s₀ _ _ _ hbc).trans ?_
    rw [Machine.runFrom_bind, Machine.closeEval_bind, hacts, PMF.pure_bind]
    refine (Machine.closeEval_runFrom_query_pure M (.inl (1, .poll)) s₂ _ _ _ hpoll).trans ?_
    rw [Machine.runFrom_pure, Machine.closeEval_pure, decide_eq_true rfl]
  change M.init.eval.bind (fun s =>
    (Machine.closeEval (M.runFrom (activeBroadcastEnv 2 0 1 acts 0 m) s)).map Prod.fst) = _
  rw [hinit, PMF.pure_bind, hrun, PMF.pure_map]

/-- Non-vacuity of `RuntimeBudget` schedules (extracted via `exists_polyRuntimeSchedule` with zero
assumed `hZ` on an active, scaling-payload environment `activeBroadcastEnv` and scaling sampler
`draw κ = pure (encUnary κ)`), exact `PMF.pure true` honest evaluation on both real and ideal
worlds at `n = 2, t = 1`, threshold-`1` acceptance and rejection at `n = 3`, and zero-state
`RuntimeBudget` rejection witnesses. -/
theorem dsWordRealize_runtimeBudget_nonvacuity (C₂ : Finset (Fin 2)) (C₃ : Finset (Fin 3))
    (tapes steps : ℕ) :
    let D₂ := dummyAdversary 2
      (RoutedNetQ 2 (BroadcastInput (List Bool)) (DSFullNetQ 2 (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 2 (List Bool)))
    let D₃ := dummyAdversary 3
      (RoutedNetQ 3 (BroadcastInput (List Bool)) (DSFullNetQ 3 (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 3 (List Bool)))
    let Z₂ := activeBroadcastEnv 2 0 1 honestActs2
    let Z₃ := activeBroadcastEnv 3 0 2 [.inl (.stepParty 0)]
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let m : List Bool := [true, false, true]
    (exec (dsWordProtocol 2 0 1) D₂ ∅ Z₂ 0 m).eval = PMF.pure true ∧
      (exec (fbc 2 (0 : Fin 2) (List Bool)).toProtocol (dsWordSim 2 0 1) ∅ Z₂ 0 m).eval =
        PMF.pure true ∧
      Computational.Close (exec (dsWordProtocol 2 0 1) D₂ C₂ Z₂)
        (exec (fbc 2 (0 : Fin 2) (List Bool)).toProtocol (dsWordSim 2 0 1) C₂ Z₂) ∧
      Computational.Close (exec (dsWordProtocol 2 0 1) D₂ C₂ Z₂)
        (exec (fbc 2 (0 : Fin 2) (List Bool)).toProtocol (compSim (dsWordSim 2 0 1) D₂) C₂ Z₂) ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (dsWordRuntimeSource 2 (dsRoutedNetPort 2)).tester κ (budget κ) D₂ C₂ Z₂ draw ∧
          Game.advantage
            (Computational.sampled (exec (dsWordProtocol 2 0 1) D₂ C₂ Z₂) draw κ)
            (Computational.sampled (exec (fbc 2 (0 : Fin 2) (List Bool)).toProtocol
              (compSim (dsWordSim 2 0 1) D₂) C₂ Z₂) draw κ) = 0) ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (dsWordRuntimeSource 3 (dsRoutedNetPort 3)).tester κ (budget κ) D₃ C₃ Z₃ draw ∧
          (dsWordThresholdRuntimeSource 3 1 (dsRoutedNetPort 3)).tester κ (budget κ)
            D₃ {0} Z₃ draw ∧
          (dsWordThresholdRuntimeSource 3 1 (dsRoutedNetPort 3)).tester κ (budget κ)
            D₃ Finset.univ Z₃ draw ∧
          ¬ (dsWordThresholdRuntimeSource 3 1 (dsRoutedNetPort 3)).tester κ (budget κ)
            D₃ {0, 1} Z₃ draw) ∧
      ¬ (dsWordRuntimeSource 2 (dsRoutedNetPort 2)).tester 0
        ⟨⟨tapes, 0, steps⟩, ⟨1, 1, 1⟩, 0, 0⟩ D₂ C₂ Z₂ draw ∧
      ¬ (dsWordRuntimeSource 3 (dsRoutedNetPort 3)).tester 0
        ⟨⟨1, 1, 1⟩, ⟨tapes, 0, steps⟩, 0, 0⟩ D₃ C₃ Z₃ draw := by
  intro D₂ D₃ Z₂ Z₃ draw m
  have hZ₂ := activeBroadcastEnv_isPPT 2 0 1 honestActs2
  have hZ₃ := activeBroadcastEnv_isPPT 3 0 2 [.inl (.stepParty 0)]
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨b₂, hb₂, -, hrun₂⟩ :=
    Computational.exists_polyRuntimeSchedule hZ₂ hdraw (fun _ => 0) (.const 0)
  obtain ⟨b₃, hb₃, -, hrun₃⟩ :=
    Computational.exists_polyRuntimeSchedule hZ₃ hdraw (fun _ => 0) (.const 0)
  have hreal : (exec (dsWordProtocol 2 0 1) D₂ ∅ Z₂ 0 m).eval = PMF.pure true :=
    activeBroadcastEnv_eval_of_decided m honestActs2 honestActs2_decided
  have wC₂ := dsWord_concreteWitness 2 0 (dsRoutedNetPort 2) (dsWordSource_eligible_dummy 2)
  exact ⟨hreal,
    (eval_exec_dsWordProtocol_eq_ideal (0 : Fin 2) 1 ∅ (Or.inl (by simp)) Z₂ 0 m).symm.trans hreal,
    (dsWordDummyWitness 2 0).close C₂ Z₂ ⟨hZ₂, trivial⟩,
    (dsWordWitness 2 0 (dsRoutedNetPort 2) (dsWordSource_eligible_dummy 2)).close C₂ Z₂
      ⟨hZ₂, trivial⟩,
    ⟨b₂, hb₂, fun κ =>
      let ht := ⟨trivial, Nat.zero_le _, hrun₂ κ⟩
      ⟨ht, le_antisymm (wC₂.bound κ (b₂ κ) C₂ Z₂ draw ht) zero_le⟩⟩,
    ⟨b₃, hb₃, fun κ =>
      ⟨⟨trivial, Nat.zero_le _, hrun₃ κ⟩,
        ⟨Or.inl (by decide), Nat.zero_le _, hrun₃ κ⟩,
        ⟨Or.inr rfl, Nat.zero_le _, hrun₃ κ⟩,
        fun ⟨hC, _⟩ => (by decide : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨
          ({0, 1} : Finset (Fin 3)) = Finset.univ)) hC⟩⟩,
    fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun,
    fun ⟨_, _, _, hsamp, _⟩ => Computational.not_withinSamplerControlTime_zero_states hsamp⟩

/-- Non-vacuity of `Machine.IsPPTFamily.replyCapOn_of_cost` (for `dsWordProtocol_isPPT` and
`dsWordSim_isPPT`) and `fbc_replyCapOn` on active callers submitting arbitrary scaling
auxiliary-word payloads `z : List Bool` at `n = 3`. -/
theorem dsWordRealize_replyCapOn_nonvacuity :
    let Zp : ℕ → List Bool → ProbOracleComp
        (protocolSpec 3 (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
          (DSFullNetQ 3 (List Bool)) (DSFullNetR 3 (List Bool))) Bool := fun _ z => do
      let _ ← ProbOracleComp.query (.inl (0, .broadcast z))
      let _ ← ProbOracleComp.query (.inr (.inl (.stepParty 0)))
      let _ ← ProbOracleComp.query (.inr (.inr (.inr (.inspectParty 0))))
      pure true
    let Zs : ℕ → List Bool → ProbOracleComp
        (netSpec (RoutedNetQ 3 (BroadcastInput (List Bool)) (DSFullNetQ 3 (List Bool)))
          (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 3 (List Bool)))) Bool :=
      fun _ z => do
        let _ ← queryNet (.inr (.inr (.inr (.inject 0 ⟨z, [0]⟩))))
        let _ ← queryNet (.inr (.inr (.inr .advanceRound)))
        let _ ← queryNet (.inr (.inr (.inl (0, .readInbox))))
        pure true
    let Zf : ℕ → List Bool → ProbOracleComp
        (protocolSpec 3 (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
          (BroadcastBackQ 3 (List Bool)) (BroadcastBackR 3 (List Bool))) Bool := fun _ z => do
      let _ ← ProbOracleComp.query (.inl (0, .broadcast z))
      let _ ← ProbOracleComp.query (.inr .poll)
      pure true
    Computational.ReplyCapOn (dsWordProtocol 3 0 2) WordInterface.empty
        (WordInterface.protocol (broadcastPartyPort 3 .bits) (dsFullNetPort 3)) ∅ Zp ∧
      Computational.ReplyCapOn (dsWordSim 3 0 2)
        (WordInterface.net (broadcastRoutedNetPort 3))
        (WordInterface.net (dsRoutedNetPort 3)) Finset.univ Zs ∧
      Computational.ReplyCapOn (fbc 3 (0 : Fin 3) (List Bool)).toProtocol WordInterface.empty
        (WordInterface.protocol (broadcastPartyPort 3 .bits) (broadcastBackPort 3 .bits)) ∅ Zf := by
  intro Zp Zs Zf
  have hbcLen (z : List Bool) :
      ((broadcastPartyPort 3 .bits).query (0, .broadcast z)).length = z.length + 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · refine (dsWordProtocol_isPPT 3 0 2).replyCapOn_of_cost ∅ Zp
      ⟨fun p => p.2.length + 10, by realize_ppt, fun _ z => ?_⟩
    let c := (WordInterface.protocol (broadcastPartyPort 3 .bits) (dsFullNetPort 3)).requestCost
    refine ((OracleComp.IsCostBounded.query (cost := c)
        (Sum.inr (.inl (0, .broadcast z)))).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := c)
        (Sum.inr (.inr (.inl (.stepParty 0))))).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := c)
        (Sum.inr (.inr (.inr (.inr (.inspectParty 0)))))).bind fun _ => .pure _ 0).mono ?_
    have h1 : c (Sum.inr (.inl (0, .broadcast z))) = z.length + 3 := congrArg (· + 1) (hbcLen z)
    have h2 : c (Sum.inr (.inr (.inl (.stepParty 0)))) = 2 := rfl
    have h3 : c (Sum.inr (.inr (.inr (.inr (.inspectParty 0))))) = 5 := rfl
    dsimp only
    omega
  · refine (dsWordSim_isPPT 3 0 2).replyCapOn_of_cost Finset.univ Zs
      ⟨fun p => 2 * p.2.length + 20, by realize_ppt, fun _ z => ?_⟩
    let c := (WordInterface.net (dsRoutedNetPort 3)).requestCost
    refine ((OracleComp.IsCostBounded.query (cost := c)
        (Sum.inr (.inr (.inr (.inr (.inject 0 ⟨z, [0]⟩)))))).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := c)
        (Sum.inr (.inr (.inr (.inr .advanceRound))))).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := c)
        (Sum.inr (.inr (.inr (.inl (0, .readInbox)))))).bind fun _ => .pure _ 0).mono ?_
    have h1 : c (Sum.inr (.inr (.inr (.inr (.inject 0 ⟨z, [0]⟩))))) =
        (encSyncSigChain 3 ⟨z, [0]⟩).length + 7 := rfl
    have hch : (encSyncSigChain 3 ⟨z, [0]⟩).length = 2 * z.length + 2 := by
      rw [length_encSyncSigChain]
      rfl
    have h2 : c (Sum.inr (.inr (.inr (.inr .advanceRound)))) = 4 := rfl
    have h3 : c (Sum.inr (.inr (.inr (.inl (0, .readInbox))))) = 5 := rfl
    dsimp only
    omega
  · refine fbc_replyCapOn 0 .bits ∅ (B := fun e => e.aux.length + 2)
      (by realize_ppt) fun e => ?_
    refine OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨?_, fun _ =>
      OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨?_, fun _ => .pure _⟩⟩
    · exact (hbcLen e.aux).le
    · change ((broadcastBackPort 3 .bits).query .poll).length ≤ e.aux.length + 2
      exact Nat.le_add_left 1 _ |>.trans (Nat.le_succ _)

end CslibFrontierTests.Crypto.DolevStrongWordRealize

end DolevStrongWordRealizeTests

/-!
## Execution-Capped `Profile.execCut` Hardening and Separation Tests (`#1212`, `#10521`)
-/

section DolevStrongExecCutTests

namespace CslibFrontierTests.Crypto.DolevStrongExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.DolevStrong
open Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib (eventually_mul_add_one_pow_lt_pow)

private def netListCost {n : ℕ} [NeZero n] : List (DSFullNetQ n (List Bool)) → ℕ
  | [] => 0
  | a :: rest => ((dsRoutedNetPort n).query (.inr a)).length + 1 + netListCost rest

private theorem runNetList_isCostBounded {n : ℕ} [NeZero n]
    (acts : List (DSFullNetQ n (List Bool))) :
    OracleComp.IsCostBounded
      (WordInterface.exec (broadcastPartyPort n .bits) (dsRoutedNetPort n)).requestCost
      (DolevStrongWordRealize.runNetList acts) (netListCost acts) := by
  induction acts with
  | nil => exact .pure () 0
  | cons a rest ih =>
    exact (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inr a)))).bind fun _ => ih

private theorem activeBroadcastEnv_cost (n : ℕ) [NeZero n] (sender target : Fin n)
    (acts : List (DSFullNetQ n (List Bool))) :
    ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (broadcastPartyPort n .bits) (dsRoutedNetPort n)).requestCost
        (DolevStrongWordRealize.activeBroadcastEnv n sender target acts κ z) (B (κ, z)) := by
  let K := 2 * sender.val + 2 * target.val + netListCost acts + 5
  refine ⟨fun p => p.2.length + K, by realize_ppt, fun _ z => ?_⟩
  let c := (WordInterface.exec (broadcastPartyPort n .bits) (dsRoutedNetPort n)).requestCost
  have hbc : c (Sum.inr (.inl (sender, .broadcast z))) = 2 * sender.val + z.length + 3 := by
    change (encProd (encFinEnum (Fin n)) (encSilentOption encBits) (sender, some z)).length + 1 = _
    have hs : (encSilentOption encBits (some z)).length = z.length + 1 := rfl
    rw [length_encProd, encFinEnum_fin_apply, encUnary_apply, List.length_replicate, hs]
    dsimp only
    omega
  have hpoll : c (Sum.inr (.inl (target, .poll))) = 2 * target.val + 2 := by
    change (encProd (encFinEnum (Fin n)) (encSilentOption encBits) (target, none)).length + 1 = _
    have hn : (encSilentOption encBits none).length = 0 := rfl
    rw [length_encProd, encFinEnum_fin_apply, encUnary_apply, List.length_replicate, hn]
  refine ((OracleComp.IsCostBounded.query (cost := c)
      (Sum.inr (.inl (sender, .broadcast z)))).bind fun _ =>
    (runNetList_isCostBounded acts).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := c)
      (Sum.inr (.inl (target, .poll)))).bind fun _ => .pure _ 0).mono ?_
  dsimp only [K]
  omega

/-- Full 3-round corrupt-sender schedule at `n = 3, t = 2, C = {0, 1}` injecting `[true, false]`
from corrupted sender `0` to honest party `2` and stepping party `2` through decision round `3`. -/
private def corruptActs3 : List (DSFullNetQ 3 (List Bool)) :=
  [ .inl (.stepParty 2),
    .inr (.inr (.inject 2 { msg := [true, false], signers := [0] })),
    .inr (.inr .advanceRound),
    .inl (.stepParty 2), .inr (.inr .advanceRound),
    .inl (.stepParty 2), .inr (.inr .advanceRound),
    .inl (.stepParty 2) ]

/-- Full 3-round honest-sender schedule at `n = 3, t = 2, C = {1, 2}` stepping honest sender `0`
through round `0` (triggering `dsWordSim`'s `BroadcastBackQ.poll` and `finalize`) to round `3`. -/
private def honestSenderActs3 : List (DSFullNetQ 3 (List Bool)) :=
  [ .inl (.stepParty 0), .inr (.inr .advanceRound),
    .inl (.stepParty 0), .inr (.inr .advanceRound),
    .inl (.stepParty 0), .inr (.inr .advanceRound),
    .inl (.stepParty 0) ]

private theorem corruptActs3_decided :
    (corruptActs3.foldl
      (fun s a => (dsWordStep (0 : Fin 3) 2 ({0, 1} : Finset (Fin 3)) (.inr a) s).2)
      ({}, { corrupt := ({0, 1} : Finset (Fin 3)) })).1.decided 2 2 =
      some (some [true, false]) := by
  decide

/-- Concrete non-vacuity instantiation at `n = 3, t = 2` with dishonest-majority `C = {0, 1}`
(corrupted sender `0`), explicit strict-PPT `activeBroadcastEnv`, explicit request-cost bound, and
growing `encUnary` sampler, exercising `dsWord_execCut_dummy_witness`,
`dsWord_execCut_admissible_witness`, `dsWord_emulatesOn_execCut_admissible`,
`isPPT_ideal_exec_dsWord_execCut`, and `isPPT_real_exec_dsWord_execCut`. -/
example :
    let D₃ := dummyAdversary 3
      (RoutedNetQ 3 (BroadcastInput (List Bool)) (DSFullNetQ 3 (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 3 (List Bool)))
    let C : Finset (Fin 3) := {0, 1}
    let Z := DolevStrongWordRealize.activeBroadcastEnv 3 0 2 corruptActs3
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (corruptActs3.foldl (fun s a => (dsWordStep (0 : Fin 3) 2 C (.inr a) s).2)
        ({}, { corrupt := C })).1.decided 2 2 = some (some [true, false]) ∧
      (dsWordExecCutSource 3 (dsRoutedNetPort 3)).Eligible (dsRoutedNetPort 3) D₃ ∧
      (dsWordExecCutTarget 3 0 (dsRoutedNetPort 3)).Tests (broadcastPartyPort 3 .bits)
        (dsRoutedNetPort 3) (dsWordSim 3 0 2) C Z ∧
      (dsWordExecCutTarget 3 0 (dsRoutedNetPort 3)).Tests (broadcastPartyPort 3 .bits)
        (dsRoutedNetPort 3) (compSim (dsWordSim 3 0 2) D₃) C Z ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (dsWordProtocol 3 0 2) D₃ C Z) draw κ)
        (Computational.sampled
          (exec (fbc 3 0 (List Bool)).toProtocol (dsWordSim 3 0 2) C Z) draw κ)) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (dsWordProtocol 3 0 2) D₃ C Z) draw κ)
        (Computational.sampled
          (exec (fbc 3 0 (List Bool)).toProtocol (compSim (dsWordSim 3 0 2) D₃) C Z) draw κ)) ∧
      IsPPT encBool (fun κ z => exec (fbc 3 0 (List Bool)).toProtocol
        (compSim (dsWordSim 3 0 2) D₃) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (dsWordProtocol 3 0 2) D₃ C Z κ z) ∧
      Computational.EmulatesOn (broadcastPartyPort 3 .bits) (dsRoutedNetPort 3)
        (dsWordExecCutSource 3 (dsRoutedNetPort 3)) (dsWordExecCutTarget 3 0 (dsRoutedNetPort 3))
        (dsWordProtocol 3 0 2) (fbc 3 0 (List Bool)).toProtocol := by
  intro D₃ C Z draw
  have hD : (dsWordExecCutSource 3 (dsRoutedNetPort 3)).Eligible (dsRoutedNetPort 3) D₃ :=
    dsWordSource_eligible_dummy 3
  have hZ : (dsWordExecCutSource 3 (dsRoutedNetPort 3)).Tests
      (broadcastPartyPort 3 .bits) (dsRoutedNetPort 3) D₃ C Z :=
    ⟨DolevStrongWordRealize.activeBroadcastEnv_isPPT 3 0 2 corruptActs3,
      activeBroadcastEnv_cost 3 0 2 corruptActs3⟩
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  have wDum : Computational.Witness (broadcastPartyPort 3 .bits) (dsRoutedNetPort 3)
      (dsWordExecCutSource 3 (dsRoutedNetPort 3)) (dsWordExecCutTarget 3 0 (dsRoutedNetPort 3))
      (dsWordProtocol 3 0 2) (fbc 3 0 (List Bool)).toProtocol D₃ (dsWordSim 3 0 2) :=
    dsWord_execCut_dummy_witness 3 0
  have wAdm : Computational.Witness (broadcastPartyPort 3 .bits) (dsRoutedNetPort 3)
      (dsWordExecCutSource 3 (dsRoutedNetPort 3)) (dsWordExecCutTarget 3 0 (dsRoutedNetPort 3))
      (dsWordProtocol 3 0 2) (fbc 3 0 (List Bool)).toProtocol D₃
      (compSim (dsWordSim 3 0 2) D₃) :=
    dsWord_execCut_admissible_witness 3 0 (dsRoutedNetPort 3) hD
  have hIdeal := isPPT_ideal_exec_dsWord_execCut 3 0 (dsRoutedNetPort 3) hD C hZ
  have hReal := isPPT_real_exec_dsWord_execCut 3 0 (dsRoutedNetPort 3) hD C hZ
  rw [show (3 : ℕ) - 1 = 2 from rfl] at hIdeal hReal
  exact ⟨corruptActs3_decided, hD, wDum.carry C Z hZ, wAdm.carry C Z hZ,
    wDum.close C Z hZ draw hdraw, wAdm.close C Z hZ draw hdraw,
    hIdeal, hReal, dsWord_emulatesOn_execCut_admissible 3 0 (dsRoutedNetPort 3)⟩

/-- Companion `n = 3` instantiations covering the honest-sender dishonest-majority branch
(`C = {1, 2}`, `sender = 0 ∉ C`, `t = 2`) and the threshold-`1` (`_of_card_le`) variants, including
acceptance at `{0}` and `Finset.univ` and rejection at `{0, 1}`. -/
example :
    let D₃ := dummyAdversary 3
      (RoutedNetQ 3 (BroadcastInput (List Bool)) (DSFullNetQ 3 (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 3 (List Bool)))
    let Z := DolevStrongWordRealize.activeBroadcastEnv 3 0 2 corruptActs3
    let ZH := DolevStrongWordRealize.activeBroadcastEnv 3 0 0 honestSenderActs3
    IsPPT encBool (fun κ z => exec (fbc 3 0 (List Bool)).toProtocol
        (compSim (dsWordSim 3 0 2) D₃) ({1, 2} : Finset (Fin 3)) ZH κ z) ∧
      IsPPT encBool (fun κ z => exec (dsWordProtocol 3 0 2) D₃ ({1, 2} : Finset (Fin 3)) ZH κ z) ∧
      Computational.EmulatesOn (broadcastPartyPort 3 .bits) (dsRoutedNetPort 3)
        (dsWordExecCutThresholdSource 3 1 (dsRoutedNetPort 3))
        (dsWordExecCutTarget 3 0 (dsRoutedNetPort 3))
        (dsWordProtocol 3 0 1) (fbc 3 0 (List Bool)).toProtocol ∧
      IsPPT encBool (fun κ z => exec (fbc 3 0 (List Bool)).toProtocol
        (compSim (dsWordSim 3 0 1) D₃) ({0} : Finset (Fin 3)) Z κ z) ∧
      IsPPT encBool (fun κ z => exec (dsWordProtocol 3 0 1) D₃ ({0} : Finset (Fin 3)) Z κ z) ∧
      (dsWordExecCutThresholdSource 3 1 (dsRoutedNetPort 3)).Tests (broadcastPartyPort 3 .bits)
        (dsRoutedNetPort 3) D₃ Finset.univ Z ∧
      ¬ (dsWordExecCutThresholdSource 3 1 (dsRoutedNetPort 3)).Tests (broadcastPartyPort 3 .bits)
        (dsRoutedNetPort 3) D₃ ({0, 1} : Finset (Fin 3)) Z := by
  intro D₃ Z ZH
  have hD : (dsWordExecCutSource 3 (dsRoutedNetPort 3)).Eligible (dsRoutedNetPort 3) D₃ :=
    dsWordSource_eligible_dummy 3
  have hD1 : (dsWordExecCutThresholdSource 3 1 (dsRoutedNetPort 3)).Eligible
      (dsRoutedNetPort 3) D₃ := dsWordSource_eligible_dummy 3
  have hZppt := DolevStrongWordRealize.activeBroadcastEnv_isPPT 3 0 2 corruptActs3
  have hZcost := activeBroadcastEnv_cost 3 0 2 corruptActs3
  have hZH : (dsWordExecCutSource 3 (dsRoutedNetPort 3)).Tests
      (broadcastPartyPort 3 .bits) (dsRoutedNetPort 3) D₃ {1, 2} ZH :=
    ⟨DolevStrongWordRealize.activeBroadcastEnv_isPPT 3 0 0 honestSenderActs3,
      activeBroadcastEnv_cost 3 0 0 honestSenderActs3⟩
  have hZ1 : (dsWordExecCutThresholdSource 3 1 (dsRoutedNetPort 3)).Tests
      (broadcastPartyPort 3 .bits) (dsRoutedNetPort 3) D₃ {0} Z :=
    ⟨hZppt, hZcost, Or.inl (by decide)⟩
  exact ⟨isPPT_ideal_exec_dsWord_execCut 3 0 (dsRoutedNetPort 3) hD {1, 2} hZH,
    isPPT_real_exec_dsWord_execCut 3 0 (dsRoutedNetPort 3) hD {1, 2} hZH,
    dsWord_emulatesOn_execCut_admissible_of_card_le 3 0 1 (dsRoutedNetPort 3),
    isPPT_ideal_exec_dsWord_execCut_of_card_le 3 0 1 (dsRoutedNetPort 3) hD1 {0} hZ1,
    isPPT_real_exec_dsWord_execCut_of_card_le 3 0 1 (dsRoutedNetPort 3) hD1 {0} hZ1,
    ⟨hZppt, hZcost, Or.inr rfl⟩,
    fun h => (by decide : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨
      ({0, 1} : Finset (Fin 3)) = Finset.univ)) h.2.2⟩

/-! ### Negative echo-doubling separation: `dsWordTarget` vs `dsWordExecCutTarget` -/

private abbrev bitsPort : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder .bits .bits

/-- Stateless, zero-network-query adversary that doubles every incoming bit string `w ↦ w ++ w`. -/
private def doubleAdv (NQ NR : Type) : Adversary 3 (List Bool) (List Bool) NQ NR :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun w _ => pure (w ++ w, ()) }

private theorem doubleAdv_isPPT {NQ NR : Type} (net : WordPort NQ NR) :
    (doubleAdv NQ NR).IsPPT net bitsPort := by
  let codec : WordCodec Unit := WordCodec.ofDecoder Decoder.unit
  have hbody : IsOraclePPTOn
      (encProd (encProd (encPPTParam 3) encUnit) bitsPort.query)
      (encProd bitsPort.reply encUnit)
      (fun x => ProbOracleComp.lowerWith (WordInterface.net net) x.1.1.replyBound
        (((doubleAdv NQ NR x.1.1.secParam x.1.1.corrupted).handle x.2).run x.1.2)) :=
    net.lowerWith_pure (by
      change ComputableInPolyTime (fun x : (PPTParam 3 × Unit) × List Bool => (x.2 ++ x.2, ()))
        (encProd (encProd (encPPTParam 3) encUnit) encBits) (encProd encBits encUnit)
      realize_ppt)
  refine ⟨{
    codec := fun _ _ => codec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 3) (encOut := encBits)
      (codec.enc ())).isPPTOn
    handle := (PPTCertificate.ofDecoder_branch (iI := WordInterface.net net)
      Decoder.unit bitsPort hbody).of_eq fun _ => rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.unit
    growth := fun _ _ => 0
    growth_poly := .const 0
    preserve := fun _ _ _ res hres => by
      dsimp only [wordHandle] at hres
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact Nat.le_add_right _ _ }⟩

private theorem doubleAdv_steady {NQ NR : Type} (net : WordPort NQ NR) :
    SteadyAdversaryAdmissible net bitsPort (doubleAdv NQ NR) where
  steady := by
    obtain ⟨c⟩ := doubleAdv_isPPT net
    exact c.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton Unit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => .pure _ 0⟩

/-- Strict-PPT environment iterating `κ + 1` sequential `queryAdv` calls starting from `[true]`. -/
private def iterEchoEnv :
    Environment 3 (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (List Bool) (List Bool) :=
  fun κ _ => (fun _ => true) <$>
    OracleComp.iterate (κ + 1) (fun w => ProbOracleComp.query
      (spec := execSpec 3 (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
        (List Bool) (List Bool)) (Sum.inr w)) [true]

private theorem iterEchoEnv_isPPT :
    iterEchoEnv.IsPPT (broadcastPartyPort 3 .bits) bitsPort := by
  let iE := WordInterface.exec (broadcastPartyPort 3 .bits) bitsPort
  have hrc : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hcnt : ComputableInPolyTime (fun e : EnvParam => e.secParam + 1) encEnvParam encUnary := by
    realize_ppt
  have hq0 := iE.isOraclePPTOn_lowerWith_query
    (query := fun pair : EnvParam × List Bool => Sum.inr pair.2)
    (limit := fun pair => pair.1.replyBound)
    (.const (Sum.inr () : iE.Channel))
    (.snd encEnvParam encBits)
    (hrc.comp (.fst encEnvParam encBits))
  have hloop : IsOraclePPTOn encEnvParam encBits fun e : EnvParam =>
      OracleComp.iterate (e.secParam + 1)
        (fun w => ProbOracleComp.lowerWith iE e.replyBound
          (ProbOracleComp.query (spec := execSpec 3 (BroadcastInput (List Bool))
            (BroadcastOutput (List Bool)) (List Bool) (List Bool)) (Sum.inr w))) [true] := by
    refine IsOraclePPTOn.iterateWith_of_bounded_growth hcnt (.const [true])
      (hq0.of_eq fun _ => rfl)
      (by simpa only [encUnary_apply, List.length_replicate] using hrc.polyBounded_length)
      fun e _ next hnext => ?_
    obtain ⟨u, hu, rfl⟩ := iE.exists_word_of_mem_support_lowerWith_query e.replyBound _ hnext
    exact hu.trans (Nat.le_add_left _ _)
  refine (hloop.map (.const true)).of_eq fun e => ?_
  rw [iterEchoEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  rfl

private theorem repliesFitOn_query_inv {ιI ιE α State : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {q : ιE} {cont : E q → ProbOracleComp E α} {s0 : m.State} {s : State}
    (h : RepliesFitOn m iI iE b L oracle (ProbOracleComp.query q >>= cont) s0 s) :
    ∀ x ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b ((m.handle q).run s0)) s).support,
      (iE.reply q x.1.1).length ≤ L ∧
        RepliesFitOn m iI iE b L oracle (cont x.1.1) x.1.2 x.2 := by
  generalize hp : (ProbOracleComp.query q >>= cont) = prog at h
  cases h with
  | pure _ _ _ => cases hp
  | coin _ => cases hp
  | query fits next =>
    cases hp
    exact fun x hx => ⟨fits x hx, next x hx⟩

private theorem repliesFitOn_double_iter {NQ NR α : Type}
    (net : WordPort NQ NR) (M : Machine (netSpec NQ NR) (netSpec (List Bool) (List Bool)))
    (s : M.State) (hstep : ∀ w, (M.handle w).run s = pure (w ++ w, s))
    (L k : ℕ) (w : List Bool)
    (cont : List Bool → ProbOracleComp (execSpec 3 (BroadcastInput (List Bool))
      (BroadcastOutput (List Bool)) (List Bool) (List Bool)) α)
    (hfit : RepliesFitOn (liftAdversary M)
      (WordInterface.exec (broadcastPartyPort 3 .bits) net)
      (WordInterface.exec (broadcastPartyPort 3 .bits) bitsPort) 0 L
      (fun _ _ => PMF.pure ([], ()))
      (OracleComp.iterate k (fun u => ProbOracleComp.query (Sum.inr u)) w >>= cont) s ()) :
    (0 < k → 2 ^ k * w.length ≤ L) ∧
      RepliesFitOn (liftAdversary M)
        (WordInterface.exec (broadcastPartyPort 3 .bits) net)
        (WordInterface.exec (broadcastPartyPort 3 .bits) bitsPort) 0 L
        (fun _ _ => PMF.pure ([], ()))
        (cont (Nat.iterate (fun u => u ++ u) k w)) s () := by
  induction k generalizing cont with
  | zero =>
    rw [OracleComp.iterate_zero, pure_bind] at hfit
    exact ⟨fun h => absurd h (Nat.lt_irrefl 0), hfit⟩
  | succ k ih =>
    rw [OracleComp.iterate_succ, bind_assoc] at hfit
    have hnext := (ih (fun u => ProbOracleComp.query (Sum.inr u) >>= cont) hfit).2
    let wₖ := Nat.iterate (fun u => u ++ u) k w
    have hinv := repliesFitOn_query_inv hnext
    let iI := WordInterface.exec (broadcastPartyPort 3 .bits) net
    let o : iI.Channel × List Bool → StateT Unit PMF (List Bool) := fun _ _ => PMF.pure ([], ())
    have hrun : (((liftAdversary (n := 3) (In := BroadcastInput (List Bool))
        (Out := BroadcastOutput (List Bool)) M).handle (Sum.inr wₖ)).run s) =
        pure (wₖ ++ wₖ, s) := by
      rw [liftAdversary_handle_inr, hstep, Machine.liftRightProgram_pure]
    have hpure : ProbOracleComp.runWith o
        (ProbOracleComp.lowerWith iI 0 (pure (wₖ ++ wₖ, s))) () =
        PMF.pure ((wₖ ++ wₖ, s), ()) := by
      rw [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
    have heval : ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI 0
        (((liftAdversary (n := 3) (In := BroadcastInput (List Bool))
          (Out := BroadcastOutput (List Bool)) M).handle (Sum.inr wₖ)).run s)) () =
        PMF.pure ((wₖ ++ wₖ, s), ()) :=
      (congrArg (fun p => ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI 0 p) ())
        hrun).trans hpure
    have hmem : ((wₖ ++ wₖ, s), ()) ∈ (ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI 0
        (((liftAdversary (n := 3) (In := BroadcastInput (List Bool))
          (Out := BroadcastOutput (List Bool)) M).handle (Sum.inr wₖ)).run s)) ()).support :=
      heval.symm ▸ (PMF.mem_support_pure_iff _ _).mpr rfl
    obtain ⟨hlen, hrest⟩ := hinv _ hmem
    have hlen' : (wₖ ++ wₖ).length ≤ L := hlen
    have hwk : ∀ j (u : List Bool),
        (Nat.iterate (fun v => v ++ v) j u).length = 2 ^ j * u.length := by
      intro j
      induction j with
      | zero =>
        intro u
        simp
      | succ j ihj =>
        intro u
        rw [Function.iterate_succ_apply, ihj, List.length_append, pow_succ]
        ring
    refine ⟨fun _ => ?_, ?_⟩
    · rw [List.length_append, hwk k w] at hlen'
      have hpow : 2 ^ (k + 1) * w.length = 2 ^ k * w.length + 2 ^ k * w.length := by ring
      omega
    · simpa only [wₖ, Function.iterate_succ_apply'] using hrest

private theorem not_adversaryCap_of_double
    (S : ExecAdversary 3 (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (BroadcastBackQ 3 (List Bool)) (BroadcastBackR 3 (List Bool)) (List Bool) (List Bool))
    (C : Finset (Fin 3))
    (hS : ∀ κ, ∃ s : (S κ C).State, s ∈ (S κ C).init.eval.support ∧
      ∀ w, ((S κ C).handle w).run s = pure (w ++ w, s)) :
    ¬ Computational.AdversaryCap (broadcastPartyPort 3 .bits) (broadcastRoutedNetPort 3)
        bitsPort S C iterEchoEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    realize_ppt
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hcapLe : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s, hs, hstep⟩ := hS κ
  have hfit := hreach ⟨κ, 0, []⟩ Unit (fun _ _ => PMF.pure ([], ())) () s hs
  rw [iterEchoEnv, map_eq_bind_pure_comp] at hfit
  have hge := (repliesFitOn_double_iter (broadcastRoutedNetPort 3) (S κ C) s hstep
    (cap ⟨κ, 0, []⟩) (κ + 1) [true] _ hfit).1 (Nat.succ_pos κ)
  simp only [List.length_singleton, mul_one, pow_succ] at hge
  omega

/-- Separation witness at `n = 3, t = 2, C = {0, 1}` (`#10521`): `doubleAdv` is a non-dummy
`SteadyAdversaryAdmissible` strict-PPT adversary (accepted with a 1-query bounded-cost environment),
and `iterEchoEnv` is strict PPT, so uncapped `dsWordSource` and `dsWordTarget` accept
`(doubleSim, {0, 1}, iterEchoEnv)` and `(compSim (dsWordSim 3 0 2) doubleReal, {0, 1},
iterEchoEnv)`. Yet `dsWordExecCutTarget` rejects both (failing `Computational.AdversaryCap`),
`dsWordExecCutSource` rejects `iterEchoEnv`, and `compSim (dsWordSim 3 0 2) doubleReal` cannot
witness emulation from uncapped `dsWordSource` into `dsWordExecCutTarget`. -/
example :
    let C : Finset (Fin 3) := {0, 1}
    let party := broadcastPartyPort 3 .bits
    let doubleReal := doubleAdv
      (RoutedNetQ 3 (BroadcastInput (List Bool)) (DSFullNetQ 3 (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR 3 (List Bool)))
    let doubleSim := doubleAdv
      (RoutedNetQ 3 (BroadcastInput (List Bool)) (BroadcastBackQ 3 (List Bool)))
      (RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR 3 (List Bool)))
    let onePingEnv : Environment 3 (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
        (List Bool) (List Bool) := fun _ z => (fun _ => true) <$> queryAdv z
    (dsWordExecCutSource 3 bitsPort).Eligible bitsPort doubleReal ∧
      IsPPT encBool (fun κ z => exec (fbc 3 0 (List Bool)).toProtocol
        (compSim (dsWordSim 3 0 2) doubleReal) C onePingEnv κ z) ∧
      IsPPT encBool (fun κ z => exec (dsWordProtocol 3 0 2) doubleReal C onePingEnv κ z) ∧
      (dsWordTarget 3 (List Bool) (List Bool)).Eligible bitsPort doubleSim ∧
      (dsWordTarget 3 (List Bool) (List Bool)).Tests party bitsPort doubleSim C iterEchoEnv ∧
      ¬ (dsWordExecCutTarget 3 0 bitsPort).Tests party bitsPort doubleSim C iterEchoEnv ∧
      (dsWordSource 3 bitsPort).Tests party bitsPort doubleReal C iterEchoEnv ∧
      ¬ (dsWordExecCutSource 3 bitsPort).Tests party bitsPort doubleReal C iterEchoEnv ∧
      ¬ (dsWordExecCutTarget 3 0 bitsPort).Tests party bitsPort
        (compSim (dsWordSim 3 0 2) doubleReal) C iterEchoEnv ∧
      ¬ Computational.Witness party bitsPort (dsWordSource 3 bitsPort)
        (dsWordExecCutTarget 3 0 bitsPort) (dsWordProtocol 3 0 2)
        (fbc 3 0 (List Bool)).toProtocol doubleReal (compSim (dsWordSim 3 0 2) doubleReal) := by
  intro C party doubleReal doubleSim onePingEnv
  have hReal : (dsWordExecCutSource 3 bitsPort).Eligible bitsPort doubleReal :=
    ⟨doubleAdv_isPPT _, doubleAdv_steady _⟩
  let iE := WordInterface.exec party bitsPort
  have hOnePPT : onePingEnv.IsPPT party bitsPort := by
    have hreq : ComputableInPolyTime (fun e : EnvParam => iE.request (Sum.inr e.aux))
        encEnvParam encBits := by
      change ComputableInPolyTime (fun e : EnvParam => e.aux) encEnvParam encBits
      realize_ppt
    have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound)
        encEnvParam encUnary := by
      realize_ppt
    have hq := iE.isOraclePPTOn_lowerWith_queryIgnore
      (fun e : EnvParam => (Sum.inr e.aux : (Fin 3 × BroadcastInput (List Bool)) ⊕ List Bool))
      (.const (Sum.inr () : iE.Channel)) hreq hlim
      (iE.isOraclePPTOn_lowerWith_pure (.const (encOut := encBool) true))
    exact hq.of_eq fun _ => by
      simp only [iE, onePingEnv, queryAdv, map_eq_bind_pure_comp, Function.comp_def]
  have hOne : (dsWordExecCutSource 3 bitsPort).Tests party bitsPort doubleReal C onePingEnv :=
    ⟨hOnePPT, fun p => p.2.length + 1, by realize_ppt, fun _ z =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := iE.requestCost) (Sum.inr (Sum.inr z)))⟩
  have hNotSim : ¬ (dsWordExecCutTarget 3 0 bitsPort).Tests party bitsPort
      doubleSim C iterEchoEnv := fun h =>
    not_adversaryCap_of_double doubleSim C
      (fun _ => ⟨(), (PMF.mem_support_pure_iff () ()).mpr rfl, fun _ => rfl⟩) h.2.1
  have hNotComp : ¬ (dsWordExecCutTarget 3 0 bitsPort).Tests party bitsPort
      (compSim (dsWordSim 3 0 2) doubleReal) C iterEchoEnv := fun h =>
    not_adversaryCap_of_double (compSim (dsWordSim 3 0 2) doubleReal) C
      (fun _ => ⟨((), { syncSig := { corrupt := C } }), by
        simp only [compSim, Machine.comp, doubleReal, doubleAdv, dsWordSim, pure_bind,
          ProbComp.eval_pure]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl,
        fun _ => rfl⟩) h.2.1
  exact ⟨hReal,
    isPPT_ideal_exec_dsWord_execCut 3 0 bitsPort hReal C hOne,
    isPPT_real_exec_dsWord_execCut 3 0 bitsPort hReal C hOne,
    ⟨doubleAdv_isPPT _, trivial⟩,
    ⟨iterEchoEnv_isPPT, trivial⟩,
    hNotSim,
    ⟨iterEchoEnv_isPPT, trivial⟩,
    fun h => hNotComp ((dsWord_execCut_admissible_witness 3 0 bitsPort hReal).carry C _ h),
    hNotComp,
    fun w => hNotComp (w.carry C iterEchoEnv ⟨iterEchoEnv_isPPT, trivial⟩)⟩

end CslibFrontierTests.Crypto.DolevStrongExecCut

end DolevStrongExecCutTests

/-!
## EUF-CMA Dolev–Strong Simulator PPT, `Profile.execCut`, and Separation Tests (`#1212`, `#10521`)

Covers `OfEUFCMARealize.lean`, `OfEUFCMAExecCut.lean`, and the promoted
`protocolCap_fbc_dsWordSim_of_cost` from `ExecCut.lean` in strict `module` mode (ordinary imports
only). Note that `WordPKEScheme.OutputBounded` is a PKE-only predicate and does not apply to UC
broadcast; separation instead covers: (1) a `(κ, z)`-scaling environment unbounded by any `κ`-only
function (or constant in `κ`), (2) a reply-forwarding environment admitted by `dsWordExecCutTarget`
that fails `HasPolyRequestCost`, (3) the `#10521` echo-doubling separation between `dsWordTarget`
and `dsWordExecCutTarget`, (4) a concrete non-steady `sigStashAdv` accepted by ideal `ExecCap` and
`isPPT_ideal_exec_dsWordOfEUFCMA`, and (5) `¬ Machine.IsReplyBounded` for `dsWordSimOfEUFCMA`.
-/

section DolevStrongOfEUFCMATests

namespace CslibFrontierTests.Crypto.DolevStrongOfEUFCMA

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.DolevStrong
open Cslib.Probability Turing.MultiTapeTM

private abbrev bitsPort := DolevStrongExecCut.bitsPort

private abbrev SigQ (n : ℕ) : Type :=
  RoutedNetQ n (BroadcastInput (List Bool)) (DSSigFullNetQ n)

private abbrev SigR (n : ℕ) : Type :=
  RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)

/-- Trivial (insecure) `WordSignatureScheme` witnessing unconditional non-vacuity of the simulator
PPT, ideal `ExecCap`, and closed ideal `IsPPT` theorems without assuming `S.EUFCMA`. -/
private def echoSig : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ msg := pure msg
  verify _ msg sig := decide (msg = sig)
  keyGen_ppt := (ComputableInPolyTime.const (([], []) : List Bool × List Bool)).isPPTOn
  sign_ppt := (ComputableInPolyTime.snd encBits encBits).isPPTOn
  verify_polyTime := by realize_ppt
  verify_sign _ _ _ _ _ _ hsig := by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hsig
    simp

private def runSigActs {n : ℕ} :
    List (DSSigFullNetQ n) →
      ProbOracleComp (execSpec n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
        (SigQ n) (SigR n)) Unit
  | [] => pure ()
  | a :: rest => do
    let _ ← queryAdv (.inr a)
    runSigActs rest

private def sigActsCost {n : ℕ} [NeZero n] : List (DSSigFullNetQ n) → ℕ
  | [] => 0
  | a :: rest => ((dsSigRoutedNetPort n).query (.inr a)).length + 1 + sigActsCost rest

private theorem runSigActs_isCostBounded {n : ℕ} [NeZero n] (acts : List (DSSigFullNetQ n)) :
    OracleComp.IsCostBounded
      (WordInterface.exec (broadcastPartyPort n .bits) (dsSigRoutedNetPort n)).requestCost
      (runSigActs acts) (sigActsCost acts) := by
  induction acts with
  | nil => exact .pure () 0
  | cons a _ ih =>
    exact (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inr a)))).bind fun _ => ih

/-- Active environment scaling in both `κ` and `z`: broadcasts `encUnary κ ++ z` to `sender`, runs
`acts` on `dsSigRoutedNetPort n`, and checks whether `target` delivers `some (encUnary κ ++ z)`. -/
private def scalingSigEnv (n : ℕ) (sender target : Fin n) (acts : List (DSSigFullNetQ n)) :
    Environment n (BroadcastInput (List Bool)) (BroadcastOutput (List Bool)) (SigQ n) (SigR n) :=
  fun κ z => do
    let msg := encUnary κ ++ z
    let _ ← queryParty sender (.broadcast msg)
    runSigActs acts
    let out ← queryParty target .poll
    pure (decide (out = some (.delivered (some msg))))

private theorem scalingSigEnv_isPPT (n : ℕ) [NeZero n] (sender target : Fin n)
    (acts : List (DSSigFullNetQ n)) :
    (scalingSigEnv n sender target acts).IsPPT
      (broadcastPartyPort n .bits) (dsSigRoutedNetPort n) := by
  generalize dsSigRoutedNetPort n = control
  let iface := WordInterface.exec (broadcastPartyPort n .bits) control
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hmsg : ComputableInPolyTime (fun e : EnvParam => encUnary e.secParam ++ e.aux)
      encEnvParam encBits := by
    have _ : ComputableInPolyTime (fun e : EnvParam => encUnary e.secParam) encEnvParam encBits :=
      (show ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary by
        realize_ppt).encoding_comp
    realize_ppt
  have hbc : ComputableInPolyTime
      (fun e : EnvParam =>
        (broadcastPartyPort n .bits).query (sender, .broadcast (encUnary e.secParam ++ e.aux)))
      encEnvParam encBits :=
    (show ComputableInPolyTime (fun e : EnvParam => (sender, some (encUnary e.secParam ++ e.aux)))
      encEnvParam (encProd (encFinEnum (Fin n)) (encSilentOption encBits)) by
        realize_ppt).encoding_comp
  have hacts : ∀ l : List (DSSigFullNetQ n),
      IsOraclePPTOn encEnvParam encUnit fun e =>
        ProbOracleComp.lowerWith iface e.replyBound (runSigActs l) := by
    intro l
    induction l with
    | nil => exact iface.isOraclePPTOn_lowerWith_pure (.const ())
    | cons a _ ih =>
      exact iface.isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inr (.inr a))
        (.const _) (.const _) hlim ih
  have hdec : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      decide (p.2 = (broadcastPartyPort n .bits).reply
        (some (.delivered (some (encUnary p.1.secParam ++ p.1.aux))))))
      (encProd encEnvParam encBits) encBool := by
    have _ := hmsg.comp (ComputableInPolyTime.fst encEnvParam encBits)
    have _ : ComputableInPolyTime (fun p : EnvParam × List Bool =>
        (broadcastPartyPort n .bits).reply
          (some (.delivered (some (encUnary p.1.secParam ++ p.1.aux)))))
        (encProd encEnvParam encBits) encBits :=
      (show ComputableInPolyTime (fun p : EnvParam × List Bool =>
          some (some (encUnary p.1.secParam ++ p.1.aux)))
        (encProd encEnvParam encBits) (encSilentOption (encSilentOption encBits)) by
          realize_ppt).encoding_comp
    realize_ppt
  have hpoll := iface.isOraclePPTOn_lowerWith_queryBind (q := fun _ : EnvParam =>
      Sum.inl (target, BroadcastInput.poll))
    (k := fun e w => pure (decide (w = (broadcastPartyPort n .bits).reply
      (some (.delivered (some (encUnary e.secParam ++ e.aux)))))))
    (.const (Sum.inl () : iface.Channel)) (.const _) hlim
    (iface.isOraclePPTOn_lowerWith_pure hdec)
  have hpoll' : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith iface e.replyBound
        (queryParty target .poll >>= fun out =>
          pure (decide (out = some (.delivered (some (encUnary e.secParam ++ e.aux)))))) :=
    hpoll.congr fun e _ o s => congrArg (fun m => ProbOracleComp.runWith o m s) <|
      congrArg (ProbOracleComp.lowerWith iface e.replyBound) <| bind_congr fun _ =>
        congrArg pure (decide_eq_decide.mpr (broadcastPartyPort n .bits).reply.injective.eq_iff)
  exact iface.isOraclePPTOn_lowerWith_queryIgnore
    (fun e => .inl (sender, .broadcast (encUnary e.secParam ++ e.aux)))
    (.const (Sum.inl () : iface.Channel)) hbc hlim <|
    iface.isOraclePPTOn_lowerWith_bind
      (k := fun e _ => queryParty target .poll >>= fun out =>
        pure (decide (out = some (.delivered (some (encUnary e.secParam ++ e.aux))))))
      (hacts acts) (hpoll'.preprocess (ComputableInPolyTime.fst encEnvParam encUnit))

private theorem broadcast_req_cost_eq {n : ℕ} [NeZero n] {Q R : Type} (control : WordPort Q R)
    (sender : Fin n) (msg : List Bool) :
    (WordInterface.exec (broadcastPartyPort n .bits) control).requestCost
        (Sum.inr (.inl (sender, .broadcast msg))) = 2 * sender.val + msg.length + 3 := by
  change (encProd (encFinEnum (Fin n)) (encSilentOption encBits) (sender, some msg)).length + 1 = _
  have hs : (encSilentOption encBits (some msg)).length = msg.length + 1 := rfl
  rw [length_encProd, encFinEnum_fin_apply, encUnary_apply, List.length_replicate, hs]
  dsimp only
  omega

private theorem scalingSigEnv_cost (n : ℕ) [NeZero n] (sender target : Fin n)
    (acts : List (DSSigFullNetQ n)) :
    HasPolyRequestCost (broadcastPartyPort n .bits) (dsSigRoutedNetPort n)
      (scalingSigEnv n sender target acts) := by
  let K := 2 * sender.val + 2 * target.val + sigActsCost acts + 5
  refine ⟨fun p => p.1 + p.2.length + K, by realize_ppt, fun κ z => ?_⟩
  let c := (WordInterface.exec (broadcastPartyPort n .bits) (dsSigRoutedNetPort n)).requestCost
  have hbc := broadcast_req_cost_eq (dsSigRoutedNetPort n) sender (encUnary κ ++ z)
  have hpoll : c (Sum.inr (.inl (target, .poll))) = 2 * target.val + 2 := by
    change (encProd (encFinEnum (Fin n)) (encSilentOption encBits) (target, none)).length + 1 = _
    have hn : (encSilentOption encBits none).length = 0 := rfl
    rw [length_encProd, encFinEnum_fin_apply, encUnary_apply, List.length_replicate, hn]
  refine ((OracleComp.IsCostBounded.query (cost := c)
      (Sum.inr (.inl (sender, .broadcast (encUnary κ ++ z))))).bind fun _ =>
    (runSigActs_isCostBounded acts).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := c)
      (Sum.inr (.inl (target, .poll)))).bind fun _ => .pure _ 0).mono ?_
  rw [show (encUnary κ ++ z).length = κ + z.length by simp [encUnary_apply]] at hbc
  dsimp only [K, c] at hbc hpoll ⊢
  omega

/-- `scalingSigEnv` genuinely scales in both `κ` and `z`: its first query alone exceeds `κ + |z|`,
so no `κ`-only function (and no constant at `z = []`) bounds its `requestCost`. -/
private theorem scalingSigEnv_cost_gt (n : ℕ) [NeZero n] (sender target : Fin n)
    (acts : List (DSSigFullNetQ n)) (κ : ℕ) (z : List Bool) {B : ℕ}
    (h : OracleComp.IsCostBounded
      (WordInterface.exec (broadcastPartyPort n .bits) (dsSigRoutedNetPort n)).requestCost
      (scalingSigEnv n sender target acts κ z) B) :
    κ + z.length < B := by
  have hbc := broadcast_req_cost_eq (dsSigRoutedNetPort n) sender (encUnary κ ++ z)
  rw [show (encUnary κ ++ z).length = κ + z.length by simp [encUnary_apply]] at hbc
  have hle := (OracleComp.IsCostBounded.liftBind_iff.mp h).1
  change (WordInterface.exec (broadcastPartyPort n .bits) (dsSigRoutedNetPort n)).requestCost
    (Sum.inr (.inl (sender, .broadcast (encUnary κ ++ z)))) ≤ B at hle
  omega

/-- Full 3-round `DSSigFullNetQ 3` schedule exercising key publication, party stepping, lazy
`inspectParty`, raw `inject`, and `advanceRound` across `t = 2`. -/
private def sigActs3 : List (DSSigFullNetQ 3) :=
  [ .inr (.inr (.inl (.publishKey 0))),
    .inl (.stepParty 0), .inl (.stepParty 1), .inl (.stepParty 2),
    .inr (.inr (.inr (.inr (.inspectParty 0)))),
    .inr (.inr (.inr (.inr (.inject 2 { msg := [true], entries := [⟨0, [true]⟩] })))),
    .inr (.inr (.inr (.inr .advanceRound))),
    .inl (.stepParty 0), .inl (.stepParty 1), .inl (.stepParty 2),
    .inr (.inr (.inr (.inr .advanceRound))),
    .inl (.stepParty 0), .inl (.stepParty 1), .inl (.stepParty 2),
    .inr (.inr (.inr (.inr .advanceRound))),
    .inl (.stepParty 2) ]

/-- Single-party `n = 1, t = 0` schedule exercising `publishKey`, `stepParty`, and
`advanceRound`. -/
private def sigActs1 : List (DSSigFullNetQ 1) :=
  [ .inr (.inr (.inl (.publishKey 0))), .inl (.stepParty 0),
    .inr (.inr (.inr (.inr .advanceRound))), .inl (.stepParty 0) ]

/-- Direct test of the promoted `protocolCap_fbc_dsWordSim_of_cost` for arbitrary `t` and `C`
(including `C.card > t` with `C ≠ Finset.univ`, without passing `Z.IsPPT`). -/
example (t : ℕ) (C : Finset (Fin 3)) :
    Computational.ProtocolCap (broadcastPartyPort 3 .bits) (broadcastBackPort 3 .bits)
      (fbc 3 0 (List Bool)).toProtocol (dsWordSim 3 0 t) C
      (DolevStrongWordRealize.activeBroadcastEnv 3 0 2 DolevStrongExecCut.corruptActs3) :=
  protocolCap_fbc_dsWordSim_of_cost 3 0 t C _
    (DolevStrongExecCut.activeBroadcastEnv_cost 3 0 2 DolevStrongExecCut.corruptActs3)

/-- Unconditional non-vacuity on concrete `echoSig` (zero `S.EUFCMA` hypothesis) across arbitrary
`t : ℕ` and `C : Finset (Fin 3)`, plus proof that `scalingSigEnv` violates every `κ`-only bound and
every constant bound at `z = []`. -/
example (t : ℕ) (C : Finset (Fin 3)) :
    let D₃ := dummyAdversary 3 (SigQ 3) (SigR 3)
    let Z := scalingSigEnv 3 0 2 sigActs3
    (dsWordSimOfEUFCMA echoSig 3 0 t).IsPPT (broadcastRoutedNetPort 3) (dsSigRoutedNetPort 3) ∧
      (compSim (dsWordSimOfEUFCMA echoSig 3 0 t) D₃).IsPPT
        (broadcastRoutedNetPort 3) (dsSigRoutedNetPort 3) ∧
      Computational.ExecCap (broadcastPartyPort 3 .bits) (broadcastBackPort 3 .bits)
        (dsSigRoutedNetPort 3) (fbc 3 0 (List Bool)).toProtocol
        (dsWordSimOfEUFCMA echoSig 3 0 t) C Z ∧
      Computational.ExecCap (broadcastPartyPort 3 .bits) (broadcastBackPort 3 .bits)
        (dsSigRoutedNetPort 3) (fbc 3 0 (List Bool)).toProtocol
        (compSim (dsWordSimOfEUFCMA echoSig 3 0 t) D₃) C Z ∧
      IsPPT encBool (fun κ z => exec (fbc 3 0 (List Bool)).toProtocol
        (compSim (dsWordSimOfEUFCMA echoSig 3 0 t) D₃) C Z κ z) ∧
      (∀ (f : ℕ → ℕ) (κ : ℕ), ¬ OracleComp.IsCostBounded
        (WordInterface.exec (broadcastPartyPort 3 .bits) (dsSigRoutedNetPort 3)).requestCost
        (Z κ (List.replicate (f κ) false)) (f κ)) ∧
      (∀ K : ℕ, ¬ OracleComp.IsCostBounded
        (WordInterface.exec (broadcastPartyPort 3 .bits) (dsSigRoutedNetPort 3)).requestCost
        (Z K []) K) := by
  intro D₃ Z
  have hD := dsWordOfEUFCMAExecCutSource_eligible_dummy 3
  have hZp := scalingSigEnv_isPPT 3 0 2 sigActs3
  have hZc := scalingSigEnv_cost 3 0 2 sigActs3
  exact ⟨dsWordSimOfEUFCMA_isPPT echoSig 3 0 t,
    isPPT_compSim_dsWordSimOfEUFCMA echoSig 3 0 t hD.2,
    execCap_fbc_dsWordSimOfEUFCMA_of_cost echoSig 0 t C hZc,
    execCap_fbc_compSim_dsWordSimOfEUFCMA_of_cost echoSig 0 t hD.1 hD.2.requestCostBounded C hZc,
    isPPT_ideal_exec_dsWordOfEUFCMA echoSig 0 t hD.1 hD.2.requestCostBounded C hZp hZc,
    fun f κ h => by
      have hgt := scalingSigEnv_cost_gt 3 0 2 sigActs3 κ (List.replicate (f κ) false) h
      simp only [List.length_replicate] at hgt
      omega,
    fun K h => by
      have hgt := scalingSigEnv_cost_gt 3 0 2 sigActs3 K [] h
      simp only [List.length_nil] at hgt
      omega⟩

/-- Dishonest-majority (`n = 3, t = 2`) positive non-vacuity under `S.EUFCMA` for arbitrary `C`,
scaling `(κ, z)` environment `scalingSigEnv`, and growing `encUnary` sampler, including weakening
from `dsWordExecCutTarget` to uncapped `dsWordTarget` via `Computational.Witness.mono`. -/
example (S : WordSignatureScheme) (hS : S.EUFCMA) (C : Finset (Fin 3)) :
    let D₃ := dummyAdversary 3 (SigQ 3) (SigR 3)
    let Z := scalingSigEnv 3 0 2 sigActs3
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let port := dsSigRoutedNetPort 3
    let party := broadcastPartyPort 3 .bits
    (dsWordExecCutTarget 3 0 port).Tests party port (dsWordSimOfEUFCMA S 3 0 2) C Z ∧
      (dsWordExecCutTarget 3 0 port).Tests party port (compSim (dsWordSimOfEUFCMA S 3 0 2) D₃) C Z ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (dsWordProtocolOfEUFCMA S 3 0 2) D₃ C Z) draw κ)
        (Computational.sampled
          (exec (fbc 3 0 (List Bool)).toProtocol (dsWordSimOfEUFCMA S 3 0 2) C Z) draw κ)) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (dsWordProtocolOfEUFCMA S 3 0 2) D₃ C Z) draw κ)
        (Computational.sampled (exec (fbc 3 0 (List Bool)).toProtocol
          (compSim (dsWordSimOfEUFCMA S 3 0 2) D₃) C Z) draw κ)) ∧
      Computational.EmulatesOn party port (dsWordOfEUFCMAExecCutSource 3 port)
        (dsWordExecCutTarget 3 0 port)
        (dsWordProtocolOfEUFCMA S 3 0 2) (fbc 3 0 (List Bool)).toProtocol ∧
      Computational.Witness party port (dsWordOfEUFCMAExecCutSource 3 port)
        (dsWordTarget 3 (SigQ 3) (SigR 3))
        (dsWordProtocolOfEUFCMA S 3 0 2) (fbc 3 0 (List Bool)).toProtocol
        D₃ (compSim (dsWordSimOfEUFCMA S 3 0 2) D₃) := by
  intro D₃ Z draw port party
  have hD := dsWordOfEUFCMAExecCutSource_eligible_dummy 3
  have hZ : (dsWordOfEUFCMAExecCutSource 3 port).Tests party port D₃ C Z :=
    ⟨scalingSigEnv_isPPT 3 0 2 sigActs3, scalingSigEnv_cost 3 0 2 sigActs3⟩
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  have wDum := dsWordOfEUFCMA_execCut_dummy_witness S hS 3 0
  have wAdm := dsWordOfEUFCMA_execCut_admissible_witness S hS 3 0 port hD
  exact ⟨wDum.carry C Z hZ, wAdm.carry C Z hZ,
    wDum.close C Z hZ draw hdraw, wAdm.close C Z hZ draw hdraw,
    dsWordOfEUFCMA_emulatesOn_execCut_admissible S hS 3 0 port,
    wAdm.mono id (fun _ _ h => h) (fun _ _ _ h => ⟨h.1, trivial⟩)⟩

/-- Threshold-`t` (`n = 3, t = 1` and `n = 3, t = 0`) and single-party (`n = 1, t = 0`, arbitrary
`C : Finset (Fin 1)`) boundary instantiations, including sharp rejection of `{0, 1}` at `t = 1`
and `{0}` at `t = 0`. -/
example (S : WordSignatureScheme) (hS : S.EUFCMA) (C₁ : Finset (Fin 1)) :
    let D₃ := dummyAdversary 3 (SigQ 3) (SigR 3)
    let D₁ := dummyAdversary 1 (SigQ 1) (SigR 1)
    let Z₃ := scalingSigEnv 3 0 2 sigActs3
    let Z₁ := scalingSigEnv 1 0 0 sigActs1
    let p₃ := dsSigRoutedNetPort 3
    let p₁ := dsSigRoutedNetPort 1
    (dsWordExecCutTarget 3 0 p₃).Tests (broadcastPartyPort 3 .bits) p₃
        (dsWordSimOfEUFCMA S 3 0 1) {0} Z₃ ∧
      (dsWordExecCutTarget 3 0 p₃).Tests (broadcastPartyPort 3 .bits) p₃
        (compSim (dsWordSimOfEUFCMA S 3 0 1) D₃) Finset.univ Z₃ ∧
      Computational.EmulatesOn (broadcastPartyPort 3 .bits) p₃
        (dsWordOfEUFCMAExecCutThresholdSource 3 1 p₃) (dsWordExecCutTarget 3 0 p₃)
        (dsWordProtocolOfEUFCMA S 3 0 1) (fbc 3 0 (List Bool)).toProtocol ∧
      ¬ (dsWordOfEUFCMAExecCutThresholdSource 3 1 p₃).Tests (broadcastPartyPort 3 .bits) p₃
        D₃ ({0, 1} : Finset (Fin 3)) Z₃ ∧
      (dsWordOfEUFCMAExecCutThresholdSource 3 0 p₃).Tests (broadcastPartyPort 3 .bits) p₃
        D₃ ∅ Z₃ ∧
      (dsWordOfEUFCMAExecCutThresholdSource 3 0 p₃).Tests (broadcastPartyPort 3 .bits) p₃
        D₃ Finset.univ Z₃ ∧
      ¬ (dsWordOfEUFCMAExecCutThresholdSource 3 0 p₃).Tests (broadcastPartyPort 3 .bits) p₃
        D₃ ({0} : Finset (Fin 3)) Z₃ ∧
      (dsWordExecCutTarget 1 0 p₁).Tests (broadcastPartyPort 1 .bits) p₁
        (dsWordSimOfEUFCMA S 1 0 0) C₁ Z₁ ∧
      Computational.EmulatesOn (broadcastPartyPort 1 .bits) p₁
        (dsWordOfEUFCMAExecCutSource 1 p₁) (dsWordExecCutTarget 1 0 p₁)
        (dsWordProtocolOfEUFCMA S 1 0 0) (fbc 1 0 (List Bool)).toProtocol ∧
      Computational.EmulatesOn (broadcastPartyPort 1 .bits) p₁
        (dsWordOfEUFCMAExecCutThresholdSource 1 0 p₁) (dsWordExecCutTarget 1 0 p₁)
        (dsWordProtocolOfEUFCMA S 1 0 0) (fbc 1 0 (List Bool)).toProtocol ∧
      IsPPT encBool (fun κ z => exec (fbc 1 0 (List Bool)).toProtocol
        (compSim (dsWordSimOfEUFCMA S 1 0 0) D₁) C₁ Z₁ κ z) := by
  intro D₃ D₁ Z₃ Z₁ p₃ p₁
  have hD₃ := dsWordOfEUFCMAExecCutSource_eligible_dummy 3
  have hD₁ := dsWordOfEUFCMAExecCutSource_eligible_dummy 1
  have hZ₃p := scalingSigEnv_isPPT 3 0 2 sigActs3
  have hZ₃c := scalingSigEnv_cost 3 0 2 sigActs3
  have hZ₁p := scalingSigEnv_isPPT 1 0 0 sigActs1
  have hZ₁c := scalingSigEnv_cost 1 0 0 sigActs1
  have wD3 := dsWordOfEUFCMA_execCut_dummy_witness_of_card_le S hS 3 0 1
  have wA3 := dsWordOfEUFCMA_execCut_admissible_witness_of_card_le S hS 3 0 1 p₃ hD₃
  have wD1 := dsWordOfEUFCMA_execCut_dummy_witness S hS 1 0
  exact ⟨wD3.carry {0} Z₃ ⟨hZ₃p, hZ₃c, .inl (by decide)⟩,
    wA3.carry Finset.univ Z₃ ⟨hZ₃p, hZ₃c, .inr rfl⟩,
    dsWordOfEUFCMA_emulatesOn_execCut_admissible_of_card_le S hS 3 0 1 p₃,
    fun h => (by decide : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨
      ({0, 1} : Finset (Fin 3)) = Finset.univ)) h.2.2,
    ⟨hZ₃p, hZ₃c, .inl (by decide)⟩,
    ⟨hZ₃p, hZ₃c, .inr rfl⟩,
    fun h => (by decide : ¬ (({0} : Finset (Fin 3)).card ≤ 0 ∨
      ({0} : Finset (Fin 3)) = Finset.univ)) h.2.2,
    wD1.carry C₁ Z₁ ⟨hZ₁p, hZ₁c⟩,
    dsWordOfEUFCMA_emulatesOn_execCut_admissible S hS 1 0 p₁,
    dsWordOfEUFCMA_emulatesOn_execCut_admissible_of_card_le S hS 1 0 0 p₁,
    isPPT_ideal_exec_dsWordOfEUFCMA S 0 0 hD₁.1 hD₁.2.requestCostBounded C₁ hZ₁p hZ₁c⟩

/-! ### Non-steady adversary witness for ideal `ExecCap` and closed ideal `IsPPT` -/

private def inspectKey0Q : SigQ 3 :=
  .inr (.inr (.inr (.inr (.inr (.inspectKey 0)))))

/-- Stateful adversary returning its previously stored word and retaining the encoded reply to
`inspectKey 0` across activations: strict PPT and `AdversaryRequestCostBounded`, yet not
`SteadyAdversaryAdmissible`. -/
private def sigStashAdv : Adversary 3 (List Bool) (List Bool) (SigQ 3) (SigR 3) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => (fun r => (s, (dsSigRoutedNetPort 3).reply r)) <$> queryNet inspectKey0Q }

private theorem sigStashAdv_isPPT : sigStashAdv.IsPPT (dsSigRoutedNetPort 3) bitsPort := by
  let iN := WordInterface.net (dsSigRoutedNetPort 3)
  let eArg :=
    encHandlerCall (encPPTParam 3) (encFinite (WordInterface.net bitsPort).Channel) encBits
  obtain ⟨bound, hbound, hle⟩ := iN.exists_polyBounded_reply_take (n := 3)
  have hq := iN.isOraclePPTOn_lowerWith_query (input := eArg) (query := fun _ => inspectKey0Q)
    (limit := fun x => x.1.replyBound) (.const _) (.const _) (by
      unfold eArg encHandlerCall
      realize_ppt)
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)).of_eq fun _ => ?_
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
    growth := fun p _ => bound p
    growth_poly := hbound.comp
      (ComputableInPolyTime.fst (encPPTParam 3) encBits).polyBounded_length
    preserve := fun p _ _ _ hy => ?_ }⟩
  · dsimp only [wordHandle, sigStashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
    rfl
  · dsimp only [wordHandle, sigStashAdv, StateT.run] at hy
    rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hy
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound _ hr
    have hb := hle p inspectKey0Q u
    rw [List.take_of_length_le hu] at hb
    exact hb.trans (Nat.le_add_left _ _)

private theorem not_steady_sigStashAdv :
    ¬ SteadyAdversaryAdmissible (dsSigRoutedNetPort 3) bitsPort sigStashAdv := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let net := dsSigRoutedNetPort 3
  let rep (k : ℕ) : SigR 3 :=
    .inr (.inr (.inr (.inr (.inr (.key (some (List.replicate k false)))))))
  have hrep : Function.Injective rep := fun a b h => by
    simp only [rep, Sum.inr.injEq, SyncNetBackR.key.injEq, Option.some.injEq] at h
    simpa using congrArg List.length h
  let s₀ : (sigStashAdv 0 ∅).State := ([] : List Bool)
  let st (k : ℕ) : (sigStashAdv 0 ∅).State := net.reply (rep k)
  let req : (WordInterface.net bitsPort).Channel × List Bool := ((), [])
  refine Set.infinite_of_injective_forall_mem (f := fun k => (cert.codec 0 ∅).enc (st k))
    (fun a b h => hrep (net.reply.injective ((cert.codec 0 ∅).enc.injective h))) (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let cap := (net.reply (rep k)).length
  have hmem : (encBits [], (cert.codec 0 ∅).enc (st k)) ∈ OracleComp.support
      (wordHandle sigStashAdv (WordInterface.net net) (WordInterface.net bitsPort)
        cert.codec ⟨0, cap, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [sigStashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨rep k,
      (WordInterface.net net).mem_support_lowerWith_query inspectKey0Q (rep k) cap le_rfl, rfl⟩
  exact (cert.preserve ⟨0, cap, ∅⟩ req s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)

private def onePingEnv :
    Environment 3 (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (List Bool) (List Bool) :=
  fun _ z => (fun _ => true) <$> queryAdv z

private theorem onePingEnv_isPPT_and_cost :
    onePingEnv.IsPPT (broadcastPartyPort 3 .bits) bitsPort ∧
      HasPolyRequestCost (broadcastPartyPort 3 .bits) bitsPort onePingEnv := by
  let iE := WordInterface.exec (broadcastPartyPort 3 .bits) bitsPort
  have hreq : ComputableInPolyTime (fun e : EnvParam => iE.request (Sum.inr e.aux))
      encEnvParam encBits := by
    change ComputableInPolyTime (fun e : EnvParam => e.aux) encEnvParam encBits
    realize_ppt
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  refine ⟨(iE.isOraclePPTOn_lowerWith_queryIgnore (fun e : EnvParam => Sum.inr e.aux)
    (.const (Sum.inr () : iE.Channel)) hreq hlim
    (iE.isOraclePPTOn_lowerWith_pure (.const (encOut := encBool) true))).of_eq fun _ => by
      simp only [iE, onePingEnv, queryAdv, map_eq_bind_pure_comp, Function.comp_def],
    fun p => p.2.length + 1, by realize_ppt, fun _ z =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := iE.requestCost) (Sum.inr (Sum.inr z)))⟩

/-- `sigStashAdv` is ineligible for `dsWordOfEUFCMAExecCutSource`, yet accepted by
`execCap_fbc_compSim_dsWordSimOfEUFCMA_of_cost` and `isPPT_ideal_exec_dsWordOfEUFCMA` for every
`S`, `t`, and `C` without `S.EUFCMA`. -/
example (S : WordSignatureScheme) (t : ℕ) (C : Finset (Fin 3)) :
    ¬ (dsWordOfEUFCMAExecCutSource 3 bitsPort).Eligible bitsPort sigStashAdv ∧
      Computational.ExecCap (broadcastPartyPort 3 .bits) (broadcastBackPort 3 .bits) bitsPort
        (fbc 3 0 (List Bool)).toProtocol (compSim (dsWordSimOfEUFCMA S 3 0 t) sigStashAdv)
        C onePingEnv ∧
      IsPPT encBool (fun κ z => exec (fbc 3 0 (List Bool)).toProtocol
        (compSim (dsWordSimOfEUFCMA S 3 0 t) sigStashAdv) C onePingEnv κ z) := by
  have hcost : AdversaryRequestCostBounded (dsSigRoutedNetPort 3) bitsPort sigStashAdv :=
    ⟨fun _ _ => ((dsSigRoutedNetPort 3).query inspectKey0Q).length + 1, .const _, fun _ _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩
  obtain ⟨hZp, hZc⟩ := onePingEnv_isPPT_and_cost
  exact ⟨fun h => not_steady_sigStashAdv h.2,
    execCap_fbc_compSim_dsWordSimOfEUFCMA_of_cost S 0 t sigStashAdv_isPPT hcost C hZc,
    isPPT_ideal_exec_dsWordOfEUFCMA S 0 t sigStashAdv_isPPT hcost C hZp hZc⟩

/-! ### Echo-doubling, reply-forwarding, and `¬ Machine.IsReplyBounded` separations -/

/-- Strict-PPT environment that forwards one adversary reply back to the adversary: fails
`HasPolyRequestCost` (over untruncated replies), yet is admitted by `dsWordExecCutTarget` against
`compSim (dsWordSimOfEUFCMA S 3 0 2) doubleReal` (whose two replies have lengths `2` and `4`). -/
private def forwardOnceEnv :
    Environment 3 (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (List Bool) (List Bool) :=
  fun _ _ => do
    let r ← queryAdv [true]
    let _ ← queryAdv r
    pure true

private theorem forwardOnceEnv_isPPT :
    forwardOnceEnv.IsPPT (broadcastPartyPort 3 .bits) bitsPort := by
  let iE := WordInterface.exec (broadcastPartyPort 3 .bits) bitsPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hlim2 : ComputableInPolyTime (fun p : EnvParam × List Bool => p.1.replyBound)
      (encProd encEnvParam encBits) encUnary := hlim.comp (.fst _ _)
  exact iE.isOraclePPTOn_lowerWith_queryBind (q := fun _ => Sum.inr [true])
    (k := fun _ w => queryAdv w >>= fun _ => pure true)
    (.const (Sum.inr () : iE.Channel)) (.const [true]) hlim
    (iE.isOraclePPTOn_lowerWith_queryIgnore (fun p : EnvParam × List Bool => Sum.inr p.2)
      (.const (Sum.inr () : iE.Channel)) (.snd _ _) hlim2
      (iE.isOraclePPTOn_lowerWith_pure (.const (encOut := encBool) true)))

private theorem forwardOnceEnv_not_cost :
    ¬ HasPolyRequestCost (broadcastPartyPort 3 .bits) bitsPort forwardOnceEnv := by
  rintro ⟨B, -, hB⟩
  obtain ⟨-, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hB 0 [])
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp
    (hcont (List.replicate (B (0, []) + 1) false))).1
  change (List.replicate (B (0, []) + 1) false).length + 1 ≤ _ at h1
  rw [List.length_replicate] at h1
  omega

/-- Echo-doubling (`#10521`) and reply-forwarding separation for `dsWordSimOfEUFCMA`:
`doubleReal` is eligible and accepted with `onePingEnv`; `dsWordTarget` accepts `iterEchoEnv` while
`dsWordExecCutTarget` and `dsWordOfEUFCMAExecCutSource` reject it (and no witness exists from
`Profile.all` into `dsWordExecCutTarget`); conversely `dsWordExecCutTarget` accepts
`forwardOnceEnv` (for every `C`) even though `forwardOnceEnv` fails
`HasPolyRequestCost` (so `dsWordOfEUFCMAExecCutSource` rejects it). -/
example (S : WordSignatureScheme) (C : Finset (Fin 3)) :
    let party := broadcastPartyPort 3 .bits
    let doubleReal := DolevStrongExecCut.doubleAdv (SigQ 3) (SigR 3)
    let sim := compSim (dsWordSimOfEUFCMA S 3 0 2) doubleReal
    (dsWordOfEUFCMAExecCutSource 3 bitsPort).Eligible bitsPort doubleReal ∧
      IsPPT encBool (fun κ z => exec (fbc 3 0 (List Bool)).toProtocol sim C onePingEnv κ z) ∧
      (dsWordTarget 3 (List Bool) (List Bool)).Tests party bitsPort sim C
        DolevStrongExecCut.iterEchoEnv ∧
      ¬ (dsWordExecCutTarget 3 0 bitsPort).Tests party bitsPort sim C
        DolevStrongExecCut.iterEchoEnv ∧
      ¬ (dsWordOfEUFCMAExecCutSource 3 bitsPort).Tests party bitsPort doubleReal C
        DolevStrongExecCut.iterEchoEnv ∧
      ¬ Computational.Witness party bitsPort (Computational.Profile.all (dsSigRoutedNetPort 3))
        (dsWordExecCutTarget 3 0 bitsPort) (dsWordProtocolOfEUFCMA S 3 0 2)
        (fbc 3 0 (List Bool)).toProtocol doubleReal sim ∧
      ¬ (dsWordOfEUFCMAExecCutSource 3 bitsPort).Tests party bitsPort doubleReal C forwardOnceEnv ∧
      (dsWordExecCutTarget 3 0 bitsPort).Tests party bitsPort sim C forwardOnceEnv := by
  intro party doubleReal sim
  have hReal : (dsWordOfEUFCMAExecCutSource 3 bitsPort).Eligible bitsPort doubleReal :=
    ⟨DolevStrongExecCut.doubleAdv_isPPT _, DolevStrongExecCut.doubleAdv_steady _⟩
  obtain ⟨hOp, hOc⟩ := onePingEnv_isPPT_and_cost
  have hNotComp : ¬ (dsWordExecCutTarget 3 0 bitsPort).Tests party bitsPort sim C
      DolevStrongExecCut.iterEchoEnv := fun h =>
    DolevStrongExecCut.not_adversaryCap_of_double sim C (fun κ => by
      obtain ⟨s, hs⟩ := (sim κ C).init.eval.support_nonempty
      exact ⟨s, hs, fun _ => rfl⟩) h.2.1
  have hFwdAdv : Computational.AdversaryCap party (broadcastRoutedNetPort 3) bitsPort
      sim C forwardOnceEnv := by
    refine ⟨fun _ => 4, .const 4, fun e σ o sO s _ => ?_⟩
    have hq (w : List Bool) (hw : 2 * w.length ≤ 4) :
        RepliesFitPost (liftAdversary (n := 3) (In := BroadcastInput (List Bool))
          (Out := BroadcastOutput (List Bool)) (sim e.secParam C))
          (WordInterface.exec party (broadcastRoutedNetPort 3))
          (WordInterface.exec party bitsPort) e.replyBound 4 (queryAdv w) s
          fun r s' => r = w ++ w ∧ s' = s :=
      .query fun y hy => by
        change y ∈ OracleComp.support (ProbOracleComp.lowerWith _ _ (pure (w ++ w, s))) at hy
        obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
        refine ⟨?_, rfl, rfl⟩
        change (w ++ w).length ≤ 4
        rw [List.length_append]
        omega
    exact ((hq [true] (by decide)).bind fun r s₁ ⟨hr, hs₁⟩ => by
      subst s₁
      subst hr
      exact (hq ([true] ++ [true]) (by decide)).bind fun _ _ _ =>
        .pure (post := fun _ _ => True) trivial).1 σ o sO
  have hFwdProt : Computational.ProtocolCap party (broadcastBackPort 3 .bits)
      (fbc 3 0 (List Bool)).toProtocol sim C forwardOnceEnv := by
    refine ⟨fun _ => 0, .const 0, fun e σ o sO s _ => ?_⟩
    have hpost : RepliesFitPost (corruptRouter C ((fbc 3 0 (List Bool)).toProtocol e.secParam C))
        WordInterface.empty (WordInterface.exec party (broadcastRoutedNetPort 3)) e.replyBound 0
        (absorbAdversary C sim forwardOnceEnv e.secParam e.aux) s fun _ _ => True := by
      refine .sample_bind fun st _ => ?_
      change RepliesFitPost _ _ _ _ _ (pure true) s _
      exact .pure trivial
    exact hpost.1 σ o sO
  exact ⟨hReal,
    isPPT_ideal_exec_dsWordOfEUFCMA S 0 2 hReal.1 hReal.2.requestCostBounded C hOp hOc,
    ⟨DolevStrongExecCut.iterEchoEnv_isPPT, trivial⟩, hNotComp,
    fun h => hNotComp ⟨h.1, execCap_fbc_compSim_dsWordSimOfEUFCMA_of_cost S 0 2
      hReal.1 hReal.2.requestCostBounded C h.2⟩,
    fun w => hNotComp (w.carry C _ ⟨DolevStrongExecCut.iterEchoEnv_isPPT, trivial⟩),
    fun h => forwardOnceEnv_not_cost h.2,
    ⟨forwardOnceEnv_isPPT, hFwdAdv, hFwdProt⟩⟩

/-- `dsWordSimOfEUFCMA` is not globally `Machine.IsReplyBounded` (even on a state reached in one
step from `init` at `C = Finset.univ` and `replyBound = 0`): a corrupted `sender` registers a
`bound p`-bit key in round `0`, and `inspectKey sender` returns strictly more than `bound p` bits.
-/
example (S : WordSignatureScheme) (n : ℕ) [NeZero n] (sender : Fin n) (t : ℕ) :
    ¬ Machine.IsReplyBounded (dsWordSimOfEUFCMA S n sender t)
        (WordInterface.net (broadcastRoutedNetPort n))
        (WordInterface.net (dsSigRoutedNetPort n)) := by
  rintro ⟨bound, -, hle⟩
  let p : PPTParam n := ⟨0, 0, Finset.univ⟩
  let pk := List.replicate (bound p) false
  let sA : SyncSigSimState n :=
    { keys := fun _ => ⟨[], []⟩
      net := ({ corrupt := Finset.univ } : SyncNetState n (SyncSignedChain n)).registerKey
        sender pk }
  let st : SyncSigSimState n × DSWordSimState n := (sA, { syncSig := { corrupt := Finset.univ } })
  let q : SigQ n := .inr (.inr (.inr (.inr (.inr (.inspectKey sender)))))
  let rep : SigR n := .inr (.inr (.inr (.inr (.inr (.key (some pk))))))
  have hstep : ((dsWordSimOfEUFCMA S n sender t 0 Finset.univ).handle q).run st =
      pure (rep, st) := by
    dsimp only [dsWordSimOfEUFCMA, compSim, Machine.comp, hybridSim, hybridSimMachine, syncSigSim,
      q, st, sA, SyncNetState.registerKey, StateT.run]
    simp only [Finset.mem_univ, ↓reduceIte, and_self]
    change (pure ((.inr (.inr (.inr (.inr (.inr (.key
      (Function.update (fun _ => none) sender (some pk) sender)))))) : SigR n), _) :
      ProbOracleComp (netSpec _ _) _) = _
    rw [Function.update_self]
    rfl
  have hmem : (rep, st) ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (broadcastRoutedNetPort n)) 0 (pure (rep, st))) := by
    rw [ProbOracleComp.lowerWith_pure]
    exact Set.mem_singleton_self _
  have hbd := hle p q st (rep, st) (hstep.symm ▸ hmem)
  have hlen : ((dsSigRoutedNetPort n).reply rep).length = pk.length + 7 := rfl
  change ((dsSigRoutedNetPort n).reply rep).length ≤ bound p at hbd
  simp only [hlen, pk, List.length_replicate] at hbd
  omega

end CslibFrontierTests.Crypto.DolevStrongOfEUFCMA

end DolevStrongOfEUFCMATests

/-!
## Multi-Session EUF-CMA Dolev–Strong and `Profile.execCut` Tests (`#1212`, `#10521`)

Strictly additive private tests covering all 42 new or promoted non-`Internal` public declarations
(37 across `MultiWordOfEUFCMA`, `MultiWordOfEUFCMARealize`, and `MultiWordOfEUFCMAExecCut`, plus
`sum_sortedFinsetList_eq`, `protocolCap_fMultiBCWord_multiDSWordSim`,
`syncSigSim_handle_keyTagged`, `length_syncSigProtocolStep_reply_le`, and
`exists_multiSyncSigProtocol_sessionBounds`) across
`n = 0, 1, 2, 3`, `t = 0, 1, n - 1`, `C = ∅`, `C = Finset.univ`, partial `C` with `C.card ≤ t`,
sharp over-threshold rejections, `cap = 0`, arbitrary (unconstrained) caps, super-polynomial `2 ^ κ`
caps, interleaved multi-session `(κ, z)`-scaling environments, a non-steady adversary witness, the
`#10521` echo-doubling and
reply-forwarding separations, `¬ Machine.IsReplyBounded`, and concrete/asymptotic `S.EUFCMA`
instantiations.
-/

section MultiDolevStrongOfEUFCMATests

namespace CslibFrontierTests.Crypto.MultiDolevStrongOfEUFCMA

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.DolevStrong
open Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib (eventually_mul_add_one_pow_lt_pow)
open scoped NNReal

private abbrev bitsPort := DolevStrongExecCut.bitsPort
private abbrev echoSig := DolevStrongOfEUFCMA.echoSig

private abbrev MSigQ (n : ℕ) : Type :=
  RoutedNetQ n (MultiBCInput n) (MultiDSSigFullNetQ n)

private abbrev MSigR (n : ℕ) : Type :=
  RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR n)

private abbrev MEnv (n : ℕ) (Q R : Type) : Type :=
  Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) Q R

private def expCap : ℕ → ℕ := fun κ => 2 ^ κ

private theorem expCap_cpt : ComputableInPolyTime expCap encUnary encNat :=
  ComputableInPolyTime.binary_two_pow

private theorem zeroCap_cpt : ComputableInPolyTime (fun _ : ℕ => 0) encUnary encNat := .const 0

private theorem not_polyBounded_expCap : ¬ PolynomiallyBounded expCap := by
  rintro ⟨d, hd⟩
  obtain ⟨κ, h1, h2⟩ := (hd.and
    (eventually_mul_add_one_pow_lt_pow (1 : ℝ) d (by norm_num : (1 : ℝ) < 2))).exists
  have hlt : 1 * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast h2
  have hle : 2 ^ κ ≤ (κ + 1) ^ d := h1.trans (Nat.pow_le_pow_left (Nat.le_succ κ) d)
  omega

/-! ### `n = 0` boundary and concrete `(n - C.card)`-loss / zero-error bounds -/

/-- `n = 0` boundary exercising all `[NeZero n]`-free declarations (including `t = 0`, arbitrary
`t`, arbitrary `cap, msgCap`, `C = ∅`, `C = Finset.univ`, and `0`-loss concrete bounds). -/
example (S : WordSignatureScheme) (t : ℕ) (cap msgCap : ℕ → ℕ)
    (Z : MEnv 0 (MSigQ 0) (MSigR 0)) (draw : Computational.Sampler) (κ : ℕ) (z : List Bool) :
    let D₀ := dummyAdversary 0 (MSigQ 0) (MSigR 0)
    let π := multiDSWordProtocolOfEUFCMA S 0 t cap msgCap
    let sim := multiDSWordSimOfEUFCMA S 0 t cap msgCap
    let F := (fMultiBCWord 0 cap msgCap).toProtocol
    exec π D₀ ∅ Z κ z =
        exec (multiSyncSigProtocol S 0 (t + 1) cap msgCap) (dummyAdversary 0 _ _) ∅
          (absorbHybrid ∅ (multiDSHybrid 0 t cap msgCap) (absorbAdversary ∅ D₀ Z)) κ z ∧
      (exec F (compSim sim D₀) ∅ Z κ z).eval =
        (exec (fMultiSyncSigWord 0 (t + 1) cap msgCap).toProtocol
          (multiSyncSigSim S 0 (t + 1) cap) ∅
          (absorbHybrid ∅ (multiDSHybrid 0 t cap msgCap) (absorbAdversary ∅ D₀ Z)) κ z).eval ∧
      (exec π D₀ ∅ Z κ z).eval = (exec F (compSim sim D₀) ∅ Z κ z).eval ∧
      (exec π D₀ Finset.univ Z κ z).eval = (exec F (compSim sim D₀) Finset.univ Z κ z).eval ∧
      Game.advantage (Computational.sampled (exec π D₀ ∅ Z) draw κ)
        (Computational.sampled (exec F (compSim sim D₀) ∅ Z) draw κ) = 0 ∧
      Game.advantage
        (Computational.sampled
          (exec (multiDSWordProtocolOfEUFCMA S 0 0 cap msgCap) D₀ Finset.univ Z) draw κ)
        (Computational.sampled (exec F
          (compSim (multiDSWordSimOfEUFCMA S 0 0 cap msgCap) D₀) Finset.univ Z) draw κ) = 0 ∧
      advantage π F D₀ (compSim sim D₀) ∅ Z κ z = 0 ∧
      advantage (multiDSWordProtocolOfEUFCMA S 0 0 cap msgCap) F D₀
        (compSim (multiDSWordSimOfEUFCMA S 0 0 cap msgCap) D₀) Finset.univ Z κ z = 0 := by
  intro D₀ π sim F
  have h0 : ((∅ : Finset (Fin 0)).card ≤ t ∨ (∅ : Finset (Fin 0)) = Finset.univ) := .inl (by simp)
  exact ⟨exec_multiDSWordProtocolOfEUFCMA_eq S t cap msgCap D₀ ∅ Z κ z,
    eval_exec_fMultiBCWord_multiDSWordSimOfEUFCMA_eq S t cap msgCap D₀ ∅ h0 Z κ z,
    eval_exec_multiDSWordProtocolOfEUFCMA_of_empty S t cap msgCap D₀ Z κ z,
    eval_exec_multiDSWordProtocolOfEUFCMA_of_univ S t cap msgCap D₀ Z κ z,
    le_antisymm (by simpa using
      advantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le S t cap msgCap D₀ ∅ h0 Z draw κ) zero_le,
    le_antisymm (by simpa using
      advantage_multiDSWordOfEUFCMA_le_eufCma S cap msgCap D₀ Finset.univ Z draw κ) zero_le,
    le_antisymm (by simpa using
      ucAdvantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le S t cap msgCap D₀ ∅ h0 Z κ z) zero_le,
    le_antisymm (by simpa using
      ucAdvantage_multiDSWordOfEUFCMA_le_eufCma S cap msgCap D₀ Finset.univ Z κ z) zero_le⟩

/-- Concrete `(n - C.card)`-loss EUF-CMA bounds (no `cap` factor) and exact `0`-error endpoints at
`n = 2` (`t = 0` at `∅`/`univ`, `t = 1` at `{0}` with factor `1`) and `n = 3` (`t = 1` at `{1}`
with factor `2`). -/
example (S : WordSignatureScheme) (cap msgCap : ℕ → ℕ)
    (Z₂ : MEnv 2 (MSigQ 2) (MSigR 2)) (Z₃ : MEnv 3 (MSigQ 3) (MSigR 3))
    (draw : Computational.Sampler) (κ : ℕ) (z : List Bool) :
    let D₂ := dummyAdversary 2 (MSigQ 2) (MSigR 2)
    let D₃ := dummyAdversary 3 (MSigQ 3) (MSigR 3)
    (exec (multiDSWordProtocolOfEUFCMA echoSig 2 0 cap msgCap) D₂ ∅ Z₂ κ z).eval =
        (exec (fMultiBCWord 2 cap msgCap).toProtocol
          (compSim (multiDSWordSimOfEUFCMA echoSig 2 0 cap msgCap) D₂) ∅ Z₂ κ z).eval ∧
      (exec (multiDSWordProtocolOfEUFCMA echoSig 2 0 cap msgCap) D₂ Finset.univ Z₂ κ z).eval =
        (exec (fMultiBCWord 2 cap msgCap).toProtocol
          (compSim (multiDSWordSimOfEUFCMA echoSig 2 0 cap msgCap) D₂) Finset.univ Z₂ κ z).eval ∧
      advantage (multiDSWordProtocolOfEUFCMA S 2 1 cap msgCap)
          (fMultiBCWord 2 cap msgCap).toProtocol D₂
          (compSim (multiDSWordSimOfEUFCMA S 2 1 cap msgCap) D₂) {0} Z₂ κ z ≤
        Game.succProbability (S.eufCmaGame (multiSyncSigForger S 2 2 cap msgCap {0}
          (absorbHybrid {0} (multiDSHybrid 2 1 cap msgCap) (absorbAdversary {0} D₂ Z₂))
          (fun _ => pure z)) κ).eval ∧
      Game.advantage
          (Computational.sampled
            (exec (multiDSWordProtocolOfEUFCMA S 3 1 cap msgCap) D₃ {1} Z₃) draw κ)
          (Computational.sampled (exec (fMultiBCWord 3 cap msgCap).toProtocol
            (compSim (multiDSWordSimOfEUFCMA S 3 1 cap msgCap) D₃) {1} Z₃) draw κ) ≤
        (2 : ℝ≥0) * Game.succProbability (S.eufCmaGame (multiSyncSigForger S 3 2 cap msgCap {1}
          (absorbHybrid {1} (multiDSHybrid 3 1 cap msgCap) (absorbAdversary {1} D₃ Z₃))
          draw) κ).eval := by
  intro D₂ D₃
  exact ⟨eval_exec_multiDSWordProtocolOfEUFCMA_of_empty echoSig 0 cap msgCap D₂ Z₂ κ z,
    eval_exec_multiDSWordProtocolOfEUFCMA_of_univ echoSig 0 cap msgCap D₂ Z₂ κ z,
    (by
      simpa using ucAdvantage_multiDSWordOfEUFCMA_le_eufCma S cap msgCap D₂
        ({0} : Finset (Fin 2)) Z₂ κ z),
    (by
      simpa using advantage_multiDSWordOfEUFCMA_le_eufCma_of_card_le S 1 cap msgCap D₃
        ({1} : Finset (Fin 3)) (.inl (by decide)) Z₃ draw κ)⟩

/-- Word-port round-trips for `multiDSSigFullNetPort` and `multiDSSigRoutedNetPort` across distinct
sessions and senders (`sid = 0, 1`). -/
example (q : MultiDSSigFullNetQ 2) (r : DSSigFullNetR 2) (rq : MSigQ 2) (rr : MSigR 2) :
    (multiDSSigFullNetPort 2).queryDecoder.decode ((multiDSSigFullNetPort 2).query q) = q ∧
      (multiDSSigFullNetPort 2).replyDecoder.decode ((multiDSSigFullNetPort 2).reply r) = r ∧
      (multiDSSigRoutedNetPort 2).queryDecoder.decode ((multiDSSigRoutedNetPort 2).query rq) = rq ∧
      (multiDSSigRoutedNetPort 2).replyDecoder.decode ((multiDSSigRoutedNetPort 2).reply rr) = rr :=
  ⟨Decoder.decode_enc _ q, Decoder.decode_enc _ r,
    Decoder.decode_enc _ rq, Decoder.decode_enc _ rr⟩

/-! ### Interleaved multi-session `(κ, z)`-scaling environment -/

private def mRunActs {n : ℕ} :
    List (MultiDSSigFullNetQ n) →
      ProbOracleComp (execSpec n (MultiBCInput n) (BroadcastOutput (List Bool))
        (MSigQ n) (MSigR n)) Unit
  | [] => pure ()
  | a :: rest => queryAdv (.inr a) >>= fun _ => mRunActs rest

private def mActsCost {n : ℕ} [NeZero n] (acts : List (MultiDSSigFullNetQ n)) : ℕ :=
  (acts.map fun a => ((multiDSSigRoutedNetPort n).query (.inr a)).length + 1).sum

/-- Active two-session environment scaling in both `κ` and `z`: broadcasts `encUnary κ ++ z` in
session `k₀` and `z` in session `k₁`, executes interleaved network actions `acts`, and checks
whether `target` delivers `some (encUnary κ ++ z)` in session `k₀`. -/
private def mScaleEnv (n : ℕ) (k₀ k₁ : MultiBCSid n) (target : Fin n)
    (acts : List (MultiDSSigFullNetQ n)) : MEnv n (MSigQ n) (MSigR n) :=
  fun κ z => do
    let _ ← queryParty k₀.sender (k₀, .broadcast (encUnary κ ++ z))
    let _ ← queryParty k₁.sender (k₁, .broadcast z)
    mRunActs acts
    let out ← queryParty target (k₀, .poll)
    pure (decide (out = some (.delivered (some (encUnary κ ++ z)))))

private theorem mBCParty_broadcast_cost {n : ℕ} [NeZero n] {Q R : Type} (control : WordPort Q R)
    (k : MultiBCSid n) (msg : List Bool) :
    (WordInterface.exec (multiBCPartyPort n) control).requestCost
        (Sum.inr (.inl (k.sender, (k, .broadcast msg)))) =
      2 * k.sender.val + 2 * (encMultiBCSid n k).length + msg.length + 4 := by
  change (encProd (encFinEnum (Fin n)) (encProd (encMultiBCSid n) (encSilentOption encBits))
    (k.sender, (k, some msg))).length + 1 = _
  have hs : (encSilentOption encBits (some msg)).length = msg.length + 1 := rfl
  rw [length_encProd, length_encProd, encFinEnum_fin_apply, encUnary_apply,
    List.length_replicate, hs]
  dsimp only
  omega

private theorem cpt_mBCBroadcast {n : ℕ} [NeZero n] (k : MultiBCSid n) {f : EnvParam → List Bool}
    (hf : ComputableInPolyTime f encEnvParam encBits) :
    ComputableInPolyTime (fun e => (multiBCPartyPort n).query (k.sender, (k, .broadcast (f e))))
      encEnvParam encBits :=
  have hsome : ComputableInPolyTime (fun e => some (f e)) encEnvParam (encSilentOption encBits) :=
    by realize_ppt
  ((ComputableInPolyTime.const k.sender).prod
    ((ComputableInPolyTime.const k).prod hsome)).encoding_comp

private theorem mScaleEnv_isPPT (n : ℕ) [NeZero n] (k₀ k₁ : MultiBCSid n) (target : Fin n)
    (acts : List (MultiDSSigFullNetQ n)) :
    (mScaleEnv n k₀ k₁ target acts).IsPPT (multiBCPartyPort n) (multiDSSigRoutedNetPort n) := by
  generalize multiDSSigRoutedNetPort n = control
  let iE := WordInterface.exec (multiBCPartyPort n) control
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by realize_ppt
  have haux : ComputableInPolyTime EnvParam.aux encEnvParam encBits := by realize_ppt
  have hκw := (by realize_ppt : ComputableInPolyTime EnvParam.secParam encEnvParam
    encUnary).encoding_comp
  have hmsg : ComputableInPolyTime (fun e : EnvParam => encUnary e.secParam ++ e.aux)
      encEnvParam encBits := by realize_ppt
  have hacts : ∀ l, IsOraclePPTOn encEnvParam encUnit fun e =>
      ProbOracleComp.lowerWith iE e.replyBound (mRunActs l) := fun l => by
    induction l with
    | nil => exact iE.isOraclePPTOn_lowerWith_pure (.const ())
    | cons a _ ih =>
      exact iE.isOraclePPTOn_lowerWith_queryIgnore (fun _ => .inr (.inr a))
        (.const _) (.const _) hlim ih
  have hexp : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      (multiBCPartyPort n).reply (some (.delivered (some (encUnary p.1.secParam ++ p.1.aux)))))
      (encProd encEnvParam encBits) encBits :=
    have _ := hmsg.comp (ComputableInPolyTime.fst encEnvParam encBits)
    (by realize_ppt : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      some (some (encUnary p.1.secParam ++ p.1.aux)))
      (encProd encEnvParam encBits) (encSilentOption (encSilentOption encBits))).encoding_comp
  have hpoll0 := iE.isOraclePPTOn_lowerWith_queryBind
    (q := fun _ : EnvParam => Sum.inl (target, (k₀, BroadcastInput.poll)))
    (k := fun e w => pure (decide (w = (multiBCPartyPort n).reply
      (some (.delivered (some (encUnary e.secParam ++ e.aux)))))))
    (.const (Sum.inl () : iE.Channel)) (.const _) hlim
    (iE.isOraclePPTOn_lowerWith_pure (ComputableInPolyTime.decide_eq' (.snd _ _) hexp))
  have hdec (out : Option (BroadcastOutput (List Bool))) (w : List Bool) :
      decide ((multiBCPartyPort n).reply out =
          (multiBCPartyPort n).reply (some (.delivered (some w)))) =
        decide (out = some (.delivered (some w))) :=
    decide_eq_decide.mpr (multiBCPartyPort n).reply.injective.eq_iff
  have hpoll : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith iE e.replyBound (queryParty target (k₀, .poll) >>= fun out =>
        pure (decide (out = some (.delivered (some (encUnary e.secParam ++ e.aux)))))) :=
    hpoll0.of_eq fun e => congrArg (ProbOracleComp.lowerWith iE e.replyBound)
      (bind_congr fun out => congrArg pure (hdec out (encUnary e.secParam ++ e.aux)))
  have htail := iE.isOraclePPTOn_lowerWith_bind
    (k := fun e _ => queryParty target (k₀, .poll) >>= fun out =>
      pure (decide (out = some (.delivered (some (encUnary e.secParam ++ e.aux))))))
    (hacts acts) (hpoll.preprocess (.fst encEnvParam encUnit))
  have hq1 := cpt_mBCBroadcast k₁ haux
  have hq0 := cpt_mBCBroadcast k₀ hmsg
  have h1 := iE.isOraclePPTOn_lowerWith_queryIgnore (ea := encEnvParam)
    (fun e : EnvParam => .inl (k₁.sender, (k₁, .broadcast e.aux)))
    (.const (Sum.inl () : iE.Channel)) hq1 hlim htail
  have h0 := iE.isOraclePPTOn_lowerWith_queryIgnore (ea := encEnvParam)
    (fun e : EnvParam => .inl (k₀.sender, (k₀, .broadcast (encUnary e.secParam ++ e.aux))))
    (.const (Sum.inl () : iE.Channel)) hq0 hlim h1
  dsimp only [Environment.IsPPT]
  refine h0.of_eq fun e => congrArg (ProbOracleComp.lowerWith iE e.replyBound) ?_
  exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
    congrArg pure (decide_eq_decide.mpr Iff.rfl)

private theorem mScaleEnv_cost (n : ℕ) [NeZero n] (k₀ k₁ : MultiBCSid n) (target : Fin n)
    (acts : List (MultiDSSigFullNetQ n)) :
    HasPolyRequestCost (multiBCPartyPort n) (multiDSSigRoutedNetPort n)
      (mScaleEnv n k₀ k₁ target acts) := by
  let c := (WordInterface.exec (multiBCPartyPort n) (multiDSSigRoutedNetPort n)).requestCost
  let pCost := c (Sum.inr (.inl (target, (k₀, .poll))))
  let K := 2 * k₀.sender.val + 2 * (encMultiBCSid n k₀).length +
    2 * k₁.sender.val + 2 * (encMultiBCSid n k₁).length + mActsCost acts + pCost + 8
  refine ⟨fun p => p.1 + 2 * p.2.length + K, by realize_ppt, fun κ z => ?_⟩
  have hacts : ∀ l, OracleComp.IsCostBounded c (mRunActs l) (mActsCost l) := fun l => by
    induction l with
    | nil => exact .pure () 0
    | cons a _ ih =>
      exact (OracleComp.IsCostBounded.query (cost := c) (Sum.inr (.inr (.inr a)))).bind fun _ => ih
  have h0 := mBCParty_broadcast_cost (multiDSSigRoutedNetPort n) k₀ (encUnary κ ++ z)
  have h1 := mBCParty_broadcast_cost (multiDSSigRoutedNetPort n) k₁ z
  rw [show (encUnary κ ++ z).length = κ + z.length by simp [encUnary_apply]] at h0
  refine ((OracleComp.IsCostBounded.query (cost := c)
      (Sum.inr (.inl (k₀.sender, (k₀, .broadcast (encUnary κ ++ z)))))).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := c)
      (Sum.inr (.inl (k₁.sender, (k₁, .broadcast z))))).bind fun _ =>
    (hacts acts).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := c)
      (Sum.inr (.inl (target, (k₀, .poll))))).bind fun _ => .pure _ 0).mono ?_
  dsimp only [K, pCost, c] at h0 h1 ⊢
  omega

/-- Interleaved two-session (`sid = 0, sender = 0`; `sid = 1, sender = 1`) schedule at `n = 2`. -/
private def mActs2 : List (MultiDSSigFullNetQ 2) :=
  [ .inr (.inr (.inl (⟨0, 0⟩, .publishKey 0))),
    .inr (.inr (.inl (⟨1, 1⟩, .publishKey 1))),
    .inl (⟨0, 0⟩, .stepParty 0), .inl (⟨1, 1⟩, .stepParty 1),
    .inr (.inr (.inr (.inr (⟨0, 0⟩, .inspectParty 0)))),
    .inr (.inr (.inr (.inr (⟨1, 1⟩, .inject 0 { msg := [false], entries := [⟨1, [false]⟩] })))),
    .inr (.inr (.inr (.inr (⟨0, 0⟩, .advanceRound)))),
    .inr (.inr (.inr (.inr (⟨1, 1⟩, .advanceRound)))),
    .inl (⟨0, 0⟩, .stepParty 1) ]

/-- Interleaved two-session schedule at `n = 3` (distinct senders `0` and `2`). -/
private def mActs3 : List (MultiDSSigFullNetQ 3) :=
  [ .inr (.inr (.inl (⟨0, 0⟩, .publishKey 0))),
    .inl (⟨0, 0⟩, .stepParty 0), .inl (⟨1, 2⟩, .stepParty 2),
    .inr (.inr (.inr (.inr (⟨0, 0⟩, .inspectParty 0)))),
    .inr (.inr (.inr (.inr (⟨0, 0⟩, .advanceRound)))),
    .inl (⟨0, 0⟩, .stepParty 1), .inl (⟨1, 2⟩, .stepParty 0) ]

/-- Single-party schedule at `n = 1` across `sid = 0` and `sid = 1`. -/
private def mActs1 : List (MultiDSSigFullNetQ 1) :=
  [ .inr (.inr (.inl (⟨0, 0⟩, .publishKey 0))), .inl (⟨0, 0⟩, .stepParty 0),
    .inr (.inr (.inr (.inr (⟨0, 0⟩, .advanceRound)))), .inl (⟨1, 0⟩, .stepParty 0) ]

/-! ### Generic `replyCaps_multiDSHybrid_of_sessionBounds` and cap-free / `echoSig` non-vacuity -/

/-- Direct instantiation of `replyCaps_multiDSHybrid_of_sessionBounds` and `multiDSRoutedHybrid` on
a stateless silent subroutine with `SQ = MultiBCSid 2`, `SR = Unit`, and arbitrary `cap, msgCap`. -/
example (t : ℕ) (cap msgCap : ℕ → ℕ) (C : Finset (Fin 2)) :
    let subNet : WordPort (MultiBCSid 2) Unit := WordPort.ofDecoder (multiBCSidDecoder 2) .unit
    let P : Protocol 2 (MultiSyncSigIn 2) (SyncSigOut 2 (List Bool)) (MultiBCSid 2) Unit :=
      fun _ _ =>
      { State := Unit, init := pure ()
        handle := fun | .inl _ => fun _ => pure (none, ()) | .inr _ => fun _ => pure ((), ()) }
    let Z : MEnv 2 (RoutedNetQ 2 (MultiBCInput 2) (MultiDSNetQ 2 ⊕ MultiBCSid 2))
        (RoutedNetR (BroadcastOutput (List Bool)) (DSNetR ⊕ Unit)) := fun _ _ => pure false
    Computational.ReplyCap P WordInterface.empty (multiSyncSigPartyPort 2) subNet C
        (fun κ z => (multiDSRoutedHybrid t cap msgCap κ C (MultiBCSid 2) Unit).link (Z κ z)) ∧
      Computational.ReplyCap
        (fun κ set => (multiDSRoutedHybrid t cap msgCap κ set (MultiBCSid 2) Unit).comp (P κ set))
        WordInterface.empty (multiBCPartyPort 2)
        (WordPort.sum (multiBCPartyPort 2) (WordPort.sum (multiDSNetPort 2) subNet)) C Z := by
  intro subNet P Z
  exact replyCaps_multiDSHybrid_of_sessionBounds (t := t) (P := P) (subNet := subNet)
    cap msgCap C id (fun _ => le_rfl) ⟨fun _ => 0, .const 0, fun _ _ => .pure false 0⟩
    (grow := fun _ _ => 0) (i₀ := fun _ _ => 0) (fun _ _ _ _ => le_rfl)
    (fun _ _ => .const 0) (fun _ _ => .const 0) (fun _ _ _ => 0) (fun _ _ _ _ _ _ => le_rfl)
    fun _ q _ y hy => by
      rcases q with ⟨_, _, _⟩ | _ <;>
        (obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
         exact ⟨le_rfl, le_rfl, fun _ _ => rfl⟩)

/-- Cap-hypothesis-free theorems (arbitrary `cap, msgCap`, no `ComputableInPolyTime`, no `S.EUFCMA`,
arbitrary `t` and `C`) plus unconditional `echoSig` non-vacuity at `cap = 0` and super-polynomial
`expCap = 2 ^ κ`, and proof that `mScaleEnv` genuinely scales in both `κ` and `z`. -/
example (t : ℕ) (cap msgCap : ℕ → ℕ) (C : Finset (Fin 2)) :
    let D₂ := dummyAdversary 2 (MSigQ 2) (MSigR 2)
    let Z := mScaleEnv 2 ⟨0, 0⟩ ⟨1, 1⟩ 1 mActs2
    let p₂ := multiDSSigRoutedNetPort 2
    ¬ PolynomiallyBounded expCap ∧
      Computational.ReplyCap
        (fun κ set => corruptRouter set (multiSyncSigProtocol echoSig 2 (t + 1) cap msgCap κ set))
        WordInterface.empty (multiSyncSigPartyPort 2) (multiSyncSigRealNetPort 2) C
        (absorbHybrid C (multiDSHybrid 2 t cap msgCap) Z) ∧
      Computational.ExecCap (multiBCPartyPort 2) (multiDSSigFullNetPort 2) p₂
        (multiDSWordProtocolOfEUFCMA echoSig 2 t cap msgCap) D₂ C Z ∧
      Computational.ProtocolCap (multiBCPartyPort 2) (multiBCBackPort 2)
        (fMultiBCWord 2 cap msgCap).toProtocol (multiDSWordSimOfEUFCMA echoSig 2 t cap msgCap) C Z ∧
      (multiDSHybrid 2 t expCap expCap).IsPPT (multiBCPartyPort 2) (multiDSNetPort 2)
        (multiSyncSigPartyPort 2) ∧
      (absorbHybrid C (multiDSHybrid 2 t expCap expCap) (absorbAdversary C D₂ Z)).IsPPT
        (multiSyncSigPartyPort 2) (multiSyncSigRealNetPort 2) ∧
      (multiDSWordSimOfEUFCMA echoSig 2 t expCap expCap).IsPPT (multiBCNetPort 2) p₂ ∧
      (compSim (multiDSWordSimOfEUFCMA echoSig 2 t (fun _ => 0) expCap) D₂).IsPPT
        (multiBCNetPort 2) p₂ ∧
      Computational.ExecCap (multiBCPartyPort 2) (multiBCBackPort 2) p₂
        (fMultiBCWord 2 expCap expCap).toProtocol
        (multiDSWordSimOfEUFCMA echoSig 2 t expCap expCap) C Z ∧
      Computational.ExecCap (multiBCPartyPort 2) (multiBCBackPort 2) p₂
        (fMultiBCWord 2 expCap expCap).toProtocol
        (compSim (multiDSWordSimOfEUFCMA echoSig 2 t expCap expCap) D₂) C Z ∧
      IsPPT encBool (fun κ z =>
        exec (multiDSWordProtocolOfEUFCMA echoSig 2 t expCap expCap) D₂ C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (fMultiBCWord 2 expCap expCap).toProtocol
        (compSim (multiDSWordSimOfEUFCMA echoSig 2 t expCap expCap) D₂) C Z κ z) ∧
      (∀ (f : ℕ → ℕ) (κ : ℕ), ¬ OracleComp.IsCostBounded
        (WordInterface.exec (multiBCPartyPort 2) p₂).requestCost
        (Z κ (List.replicate (f κ) false)) (f κ)) ∧
      (∀ K : ℕ, ¬ OracleComp.IsCostBounded
        (WordInterface.exec (multiBCPartyPort 2) p₂).requestCost (Z K []) K) := by
  intro D₂ Z p₂
  have hD := multiDSWordOfEUFCMAExecCutSource_eligible_dummy 2
  have hZp := mScaleEnv_isPPT 2 ⟨0, 0⟩ ⟨1, 1⟩ 1 mActs2
  have hZc := mScaleEnv_cost 2 ⟨0, 0⟩ ⟨1, 1⟩ 1 mActs2
  have hgt (κ : ℕ) (z : List Bool) {B : ℕ}
      (h : OracleComp.IsCostBounded (WordInterface.exec (multiBCPartyPort 2) p₂).requestCost
        (Z κ z) B) : κ + z.length < B := by
    have h0 := mBCParty_broadcast_cost p₂ (⟨0, 0⟩ : MultiBCSid 2) (encUnary κ ++ z)
    rw [show (encUnary κ ++ z).length = κ + z.length by simp [encUnary_apply]] at h0
    have hle : (WordInterface.exec (multiBCPartyPort 2) p₂).requestCost
        (Sum.inr (.inl (0, (⟨0, 0⟩, .broadcast (encUnary κ ++ z))))) ≤ B :=
      (OracleComp.IsCostBounded.liftBind_iff.mp h).1
    dsimp only at h0
    omega
  exact ⟨not_polyBounded_expCap,
    (replyCaps_multiDSHybrid_multiSyncSigProtocol echoSig t cap msgCap C hZc).1,
    execCap_multiDSWordProtocolOfEUFCMA_of_cost echoSig t cap msgCap
      hD.1 hD.2.requestCostBounded C hZc,
    protocolCap_fMultiBCWord_multiDSWordSimOfEUFCMA_of_cost echoSig t cap msgCap C hZc,
    multiDSHybrid_isPPT 2 t expCap_cpt expCap_cpt,
    isPPT_absorbHybrid_multiDSHybrid t expCap_cpt expCap_cpt
      hD.1 hD.2.requestCostBounded C hZp hZc,
    multiDSWordSimOfEUFCMA_isPPT echoSig 2 t expCap_cpt expCap_cpt,
    isPPT_compSim_multiDSWordSimOfEUFCMA echoSig 2 t zeroCap_cpt expCap_cpt hD.2,
    execCap_fMultiBCWord_multiDSWordSimOfEUFCMA_of_cost echoSig t expCap_cpt expCap_cpt C hZc,
    execCap_fMultiBCWord_compSim_multiDSWordOfEUFCMA_of_cost echoSig t expCap_cpt expCap_cpt
      hD.1 hD.2.requestCostBounded C hZc,
    isPPT_real_exec_multiDSWordOfEUFCMA echoSig t expCap_cpt expCap_cpt
      hD.1 hD.2.requestCostBounded C hZp hZc,
    isPPT_ideal_exec_multiDSWordOfEUFCMA echoSig t expCap_cpt expCap_cpt
      hD.1 hD.2.requestCostBounded C hZp hZc,
    fun f κ h => by
      have := hgt κ (List.replicate (f κ) false) h
      simp at this,
    fun K h => by
      have := hgt K [] h
      simp at this⟩

/-- Direct tests for the five sibling-module helper theorems:
`sum_sortedFinsetList_eq` (empty, multi-element `ℕ`, and signed `ℤ` sums over `sortedFinsetList`),
`protocolCap_fMultiBCWord_multiDSWordSim` (arbitrary `t, cap, msgCap, C`),
`syncSigSim_handle_keyTagged` (key-tagging commutation on `syncSigSim`),
`length_syncSigProtocolStep_reply_le` (linear reply-length bound on `syncSigProtocolStep`), and
`exists_multiSyncSigProtocol_sessionBounds` (per-session additive bounds instantiated at
`rounds = 0` and arbitrary `cap, msgCap`; `rounds = t + 1` is exercised via
`replyCaps_multiDSHybrid_multiSyncSigProtocol`). -/
example (S : WordSignatureScheme) (t κ : ℕ) (cap msgCap : ℕ → ℕ) (C : Finset (Fin 2))
    (k : MultiBCSid 2) (nq : SyncSigFullNetQ 2) (st : SyncSigSimState 2)
    (q : (Fin 2 × SyncSigIn 2 (List Bool)) ⊕ SyncSigFullNetQ 2) (y)
    (hy : y ∈ OracleComp.support (syncSigProtocolStep S k.sender (t + 1) C q (st.keys, st.net))) :
    ((sortedFinsetList encBits (∅ : Finset (List Bool))).map List.length).sum = 0 ∧
      ((sortedFinsetList encBits ({[true, false], [false]} : Finset (List Bool))).map
        List.length).sum = 3 ∧
      ((sortedFinsetList encNat ({1, 3} : Finset ℕ)).map fun x : ℕ => (x : ℤ) - 2).sum = 0 ∧
      Computational.ProtocolCap (multiBCPartyPort 2) (multiBCBackPort 2)
        (fMultiBCWord 2 cap msgCap).toProtocol (multiDSWordSim 2 t cap msgCap) C
        (fun _ _ => pure false) ∧
      (fun r => (Sum.map id (untagSyncSigFullNetR 2) r.1, r.2)) <$>
          ((syncSigSim (keyTaggedWordSig S 2) 2 k.sender (t + 1) κ C).handle
            (.inr (tagSyncSigFullNetQ k nq))).run
            ⟨tagSyncSigKeys k st.keys, tagSyncSigNet k st.net⟩ =
        (fun r => (r.1, (⟨tagSyncSigKeys k st.keys, tagSyncSigNet k r.2.net⟩ :
            SyncSigSimState 2))) <$>
          ((syncSigSim (taggedWordSig S k) 2 k.sender (t + 1) κ C).handle (.inr nq)).run st ∧
      ((WordInterface.protocol (syncSigPartyPort 2) (syncSigFullNetPort 2)).reply q y.1).length ≤
        2 * (encSyncNetState 1 st.net).length + 12 ∧
      ((syncSigFullNetPort 2).reply (.inr (.inr (.key (st.net.pks 0))))).length ≤
        2 * (encSyncNetState 1 st.net).length + 12 ∧
      (∃ (keyOf : MultiSyncSigRealQ 2 → MultiBCSid 2) (grow : ℕ → ℕ),
        (∀ sq, (encMultiBCSid 2 (keyOf sq)).length ≤
          ((multiSyncSigRealNetPort 2).query sq).length) ∧
        Monotone grow ∧ ComputableInPolyTime grow encUnary encUnary) :=
  let ⟨keyOf, grow, _, _, _, hk, hm, hg, _, _⟩ :=
    exists_multiSyncSigProtocol_sessionBounds echoSig 2 0 cap msgCap C
  ⟨(sum_sortedFinsetList_eq encBits ∅ List.length).trans Finset.sum_empty,
    (sum_sortedFinsetList_eq encBits {[true, false], [false]} List.length).trans (by decide),
    (sum_sortedFinsetList_eq encNat {1, 3} fun x : ℕ => (x : ℤ) - 2).trans (by decide),
    protocolCap_fMultiBCWord_multiDSWordSim 2 t cap msgCap C _
      ⟨fun _ => 0, .const 0, fun _ _ => .pure false 0⟩,
    syncSigSim_handle_keyTagged S k k.sender (t + 1) κ C nq st,
    length_syncSigProtocolStep_reply_le S k.sender C q (st.keys, st.net) hy,
    length_syncSigProtocolStep_reply_le (rounds := t + 1) echoSig 0 C
      (.inr (.inr (.inr (.inspectKey 0)))) (st.keys, st.net)
      (Set.mem_singleton_self _),
    ⟨keyOf, grow, hk, hm, hg⟩⟩

/-! ### Asymptotic `S.EUFCMA` composition across `n = 1, 2, 3`, thresholds, and caps -/

/-- Asymptotic `S.EUFCMA` emulation across `n = 1, 2, 3`, `t = 0, 1, n - 1`, `C = ∅`,
`C = Finset.univ`, partial `C` with `C.card ≤ t`, sharp over-threshold rejections (`n = 2, t = 0,
C = {0}` and `n = 3, t = 1, C = {0, 1}`), `cap = 0` and `expCap = 2 ^ κ`, growing `encUnary`
sampler, and weakening `multiDSExecCutTarget` to uncapped `multiDSWordTarget`. -/
example (S : WordSignatureScheme) (hS : S.EUFCMA) (C₁ : Finset (Fin 1)) (C₂ : Finset (Fin 2)) :
    let p₁ := multiDSSigRoutedNetPort 1
    let p₂ := multiDSSigRoutedNetPort 2
    let p₃ := multiDSSigRoutedNetPort 3
    let D₁ := dummyAdversary 1 (MSigQ 1) (MSigR 1)
    let D₂ := dummyAdversary 2 (MSigQ 2) (MSigR 2)
    let D₃ := dummyAdversary 3 (MSigQ 3) (MSigR 3)
    let Z₁ := mScaleEnv 1 ⟨0, 0⟩ ⟨1, 0⟩ 0 mActs1
    let Z₂ := mScaleEnv 2 ⟨0, 0⟩ ⟨1, 1⟩ 1 mActs2
    let Z₃ := mScaleEnv 3 ⟨0, 0⟩ ⟨1, 2⟩ 1 mActs3
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (multiDSExecCutTarget 1 (fun _ => 0) (fun _ => 0) p₁).Tests (multiBCPartyPort 1) p₁
        (multiDSWordSimOfEUFCMA S 1 0 (fun _ => 0) (fun _ => 0)) C₁ Z₁ ∧
      Computational.EmulatesOn (multiBCPartyPort 1) p₁
        (multiDSWordOfEUFCMAExecCutSource 1 p₁) (multiDSExecCutTarget 1 expCap expCap p₁)
        (multiDSWordProtocolOfEUFCMA S 1 0 expCap expCap)
        (fMultiBCWord 1 expCap expCap).toProtocol ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled
          (exec (multiDSWordProtocolOfEUFCMA S 2 1 expCap expCap) D₂ C₂ Z₂) draw κ)
        (Computational.sampled (exec (fMultiBCWord 2 expCap expCap).toProtocol
          (compSim (multiDSWordSimOfEUFCMA S 2 1 expCap expCap) D₂) C₂ Z₂) draw κ)) ∧
      Computational.Witness (multiBCPartyPort 2) p₂
        (multiDSWordOfEUFCMAExecCutSource 2 p₂) (multiDSWordTarget 2 (MSigQ 2) (MSigR 2))
        (multiDSWordProtocolOfEUFCMA S 2 1 expCap expCap)
        (fMultiBCWord 2 expCap expCap).toProtocol D₂
        (compSim (multiDSWordSimOfEUFCMA S 2 1 expCap expCap) D₂) ∧
      (multiDSWordOfEUFCMAExecCutThresholdSource 2 0 p₂).Tests (multiBCPartyPort 2) p₂ D₂ ∅ Z₂ ∧
      (multiDSWordOfEUFCMAExecCutThresholdSource 2 0 p₂).Tests (multiBCPartyPort 2) p₂ D₂
        Finset.univ Z₂ ∧
      ¬ (multiDSWordOfEUFCMAExecCutThresholdSource 2 0 p₂).Tests (multiBCPartyPort 2) p₂ D₂
        ({0} : Finset (Fin 2)) Z₂ ∧
      (multiDSExecCutTarget 3 expCap expCap p₃).Tests (multiBCPartyPort 3) p₃
        (multiDSWordSimOfEUFCMA S 3 1 expCap expCap) {1} Z₃ ∧
      (multiDSExecCutTarget 3 expCap expCap p₃).Tests (multiBCPartyPort 3) p₃
        (compSim (multiDSWordSimOfEUFCMA S 3 1 expCap expCap) D₃) Finset.univ Z₃ ∧
      Computational.EmulatesOn (multiBCPartyPort 3) p₃
        (multiDSWordOfEUFCMAExecCutThresholdSource 3 1 p₃)
        (multiDSExecCutTarget 3 expCap expCap p₃)
        (multiDSWordProtocolOfEUFCMA S 3 1 expCap expCap)
        (fMultiBCWord 3 expCap expCap).toProtocol ∧
      ¬ (multiDSWordOfEUFCMAExecCutThresholdSource 3 1 p₃).Tests (multiBCPartyPort 3) p₃ D₃
        ({0, 1} : Finset (Fin 3)) Z₃ ∧
      (multiDSWordOfEUFCMAExecCutThresholdSource 1 0 p₁).Eligible p₁ D₁ := by
  intro p₁ p₂ p₃ D₁ D₂ D₃ Z₁ Z₂ Z₃ draw
  have hD₂ := multiDSWordOfEUFCMAExecCutSource_eligible_dummy 2
  have hD₃ := multiDSWordOfEUFCMAExecCutSource_eligible_dummy 3
  have hZ₂p := mScaleEnv_isPPT 2 ⟨0, 0⟩ ⟨1, 1⟩ 1 mActs2
  have hZ₂c := mScaleEnv_cost 2 ⟨0, 0⟩ ⟨1, 1⟩ 1 mActs2
  have hZ₃p := mScaleEnv_isPPT 3 ⟨0, 0⟩ ⟨1, 2⟩ 1 mActs3
  have hZ₃c := mScaleEnv_cost 3 ⟨0, 0⟩ ⟨1, 2⟩ 1 mActs3
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  have wD₁ := multiDSWordOfEUFCMA_execCut_dummy_witness S hS 1 zeroCap_cpt zeroCap_cpt
  have wA₂ := multiDSWordOfEUFCMA_execCut_admissible_witness S hS 2 expCap_cpt expCap_cpt p₂ hD₂
  have wD₃ := multiDSWordOfEUFCMA_execCut_dummy_witness_of_card_le S hS 3 1 expCap_cpt expCap_cpt
  have wA₃ := multiDSWordOfEUFCMA_execCut_admissible_witness_of_card_le
    S hS 3 1 expCap_cpt expCap_cpt p₃ hD₃
  exact ⟨wD₁.carry C₁ Z₁ ⟨mScaleEnv_isPPT 1 ⟨0, 0⟩ ⟨1, 0⟩ 0 mActs1,
      mScaleEnv_cost 1 ⟨0, 0⟩ ⟨1, 0⟩ 0 mActs1⟩,
    multiDSWordOfEUFCMA_emulatesOn_execCut_admissible S hS 1 expCap_cpt expCap_cpt p₁,
    wA₂.close C₂ Z₂ ⟨hZ₂p, hZ₂c⟩ draw hdraw,
    wA₂.mono id (fun _ _ h => h) (fun _ _ _ h => ⟨h.1, trivial⟩),
    ⟨hZ₂p, hZ₂c, .inl (by decide)⟩,
    ⟨hZ₂p, hZ₂c, .inr rfl⟩,
    fun h => (by decide : ¬ (({0} : Finset (Fin 2)).card ≤ 0 ∨
      ({0} : Finset (Fin 2)) = Finset.univ)) h.2.2,
    wD₃.carry {1} Z₃ ⟨hZ₃p, hZ₃c, .inl (by decide)⟩,
    wA₃.carry Finset.univ Z₃ ⟨hZ₃p, hZ₃c, .inr rfl⟩,
    multiDSWordOfEUFCMA_emulatesOn_execCut_admissible_of_card_le S hS 3 1 expCap_cpt expCap_cpt p₃,
    fun h => (by decide : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨
      ({0, 1} : Finset (Fin 3)) = Finset.univ)) h.2.2,
    multiDSWordOfEUFCMAExecCutSource_eligible_dummy 1⟩

/-! ### Non-steady adversary witness (accepted by `ExecCap`, closed `IsPPT`, and `Close`) -/

private def mInspectKey0Q : MSigQ 2 :=
  .inr (.inr (.inr (.inr (.inr (⟨0, 0⟩, .inspectKey 0)))))

/-- Two-party adversary caching the encoded reply to `inspectKey 0` in session `⟨0, 0⟩`: strict PPT
and `AdversaryRequestCostBounded`, yet not `SteadyAdversaryAdmissible`. -/
private def mStashAdv : Adversary 2 (List Bool) (List Bool) (MSigQ 2) (MSigR 2) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s =>
      (fun r => (s, (multiDSSigRoutedNetPort 2).reply r)) <$> queryNet mInspectKey0Q }

private theorem mStashAdv_isPPT : mStashAdv.IsPPT (multiDSSigRoutedNetPort 2) bitsPort := by
  let iN := WordInterface.net (multiDSSigRoutedNetPort 2)
  let eA := encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net bitsPort).Channel) encBits
  obtain ⟨bd, hbd, hle⟩ := iN.exists_polyBounded_reply_take (n := 2)
  have hrb : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      x.1.replyBound) eA encUnary := by
    unfold eA encHandlerCall
    realize_ppt
  have hq := iN.isOraclePPTOn_lowerWith_query (input := eA) (query := fun _ => mInspectKey0Q)
    (limit := fun x => x.1.replyBound) (.const _) (.const _) hrb
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)).of_eq fun _ => by
      dsimp only [wordHandle, mStashAdv, StateT.run]
      rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
    growth := fun p _ => bd p
    growth_poly := hbd.comp (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
    preserve := fun p _ _ _ hy => by
      dsimp only [wordHandle, mStashAdv, StateT.run] at hy
      rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hy
      obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound _ hr
      exact (List.take_of_length_le hu ▸ hle p mInspectKey0Q u).trans (Nat.le_add_left _ _) }⟩

private theorem mStashAdv_not_steady :
    ¬ SteadyAdversaryAdmissible (multiDSSigRoutedNetPort 2) bitsPort mStashAdv := by
  rintro ⟨⟨cert, hst⟩, _⟩
  let net := multiDSSigRoutedNetPort 2
  let rep (k : ℕ) : MSigR 2 :=
    .inr (.inr (.inr (.inr (.inr (.key (some (List.replicate k true)))))))
  let s₀ : (mStashAdv 0 ∅).State := ([] : List Bool)
  let encK (k : ℕ) : List Bool := (cert.codec 0 ∅).enc (net.reply (rep k) : List Bool)
  refine Set.infinite_of_injective_forall_mem (f := encK) (fun a b h => by
      have hr := net.reply.injective ((cert.codec 0 ∅).enc.injective h)
      simp only [rep, Sum.inr.injEq, SyncNetBackR.key.injEq, Option.some.injEq] at hr
      simpa using congrArg List.length hr)
    (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let b := (net.reply (rep k)).length
  have hm : (encBits [], encK k) ∈ OracleComp.support
      (wordHandle mStashAdv (WordInterface.net net) (WordInterface.net bitsPort)
        cert.codec ⟨0, b, ∅⟩ ((), []) ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [mStashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨rep k,
      (WordInterface.net net).mem_support_lowerWith_query mInspectKey0Q (rep k) b le_rfl, rfl⟩
  exact (cert.preserve ⟨0, b, ∅⟩ ((), []) s₀ _ hm).trans
    (Nat.add_le_add_left (hst ⟨0, 0, ∅⟩ b []) _)

private def mPingEnv (n : ℕ) : MEnv n (List Bool) (List Bool) :=
  fun _ z => queryAdv z >>= fun _ => pure true

private theorem mPingEnv_isPPT_cost (n : ℕ) [NeZero n] :
    (mPingEnv n).IsPPT (multiBCPartyPort n) bitsPort ∧
      HasPolyRequestCost (multiBCPartyPort n) bitsPort (mPingEnv n) := by
  let iE := WordInterface.exec (multiBCPartyPort n) bitsPort
  exact ⟨iE.isOraclePPTOn_lowerWith_queryIgnore (fun e : EnvParam => Sum.inr e.aux)
      (.const (Sum.inr () : iE.Channel))
      (by realize_ppt : ComputableInPolyTime EnvParam.aux encEnvParam encBits)
      (by realize_ppt : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary)
      (iE.isOraclePPTOn_lowerWith_pure (.const (encOut := encBool) true)),
    fun p => p.2.length + 1, by realize_ppt, fun _ z =>
      ((OracleComp.IsCostBounded.query (cost := iE.requestCost)
        (Sum.inr (Sum.inr z))).bind fun _ => .pure true 0).mono (Nat.le_of_eq (Nat.add_zero _))⟩

/-- `mStashAdv` is rejected by `multiDSWordOfEUFCMAExecCutSource` (and the threshold source), yet
accepted by real & ideal `ExecCap`, real & ideal closed `IsPPT`, and both `Close` theorems. -/
example (S : WordSignatureScheme) (t : ℕ) (C : Finset (Fin 2)) :
    let Z := mPingEnv 2
    let π := multiDSWordProtocolOfEUFCMA S 2 t expCap expCap
    let F := (fMultiBCWord 2 expCap expCap).toProtocol
    let sim := compSim (multiDSWordSimOfEUFCMA S 2 t expCap expCap) mStashAdv
    ¬ (multiDSWordOfEUFCMAExecCutSource 2 bitsPort).Eligible bitsPort mStashAdv ∧
      ¬ (multiDSWordOfEUFCMAExecCutThresholdSource 2 t bitsPort).Eligible bitsPort mStashAdv ∧
      Computational.ExecCap (multiBCPartyPort 2) (multiDSSigFullNetPort 2) bitsPort
        π mStashAdv C Z ∧
      Computational.ExecCap (multiBCPartyPort 2) (multiBCBackPort 2) bitsPort F sim C Z ∧
      IsPPT encBool (fun κ z => exec π mStashAdv C Z κ z) ∧
      IsPPT encBool (fun κ z => exec F sim C Z κ z) ∧
      (S.EUFCMA → (C.card ≤ t ∨ C = Finset.univ) →
        Computational.Close (exec π mStashAdv C Z) (exec F sim C Z)) ∧
      (S.EUFCMA → Computational.Close
        (exec (multiDSWordProtocolOfEUFCMA S 2 1 expCap expCap) mStashAdv C Z)
        (exec F (compSim (multiDSWordSimOfEUFCMA S 2 1 expCap expCap) mStashAdv) C Z)) := by
  intro Z π F sim
  have hcost : AdversaryRequestCostBounded (multiDSSigRoutedNetPort 2) bitsPort mStashAdv :=
    ⟨fun _ _ => ((multiDSSigRoutedNetPort 2).query mInspectKey0Q).length + 1, .const _,
      fun _ _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩
  obtain ⟨hZp, hZc⟩ := mPingEnv_isPPT_cost 2
  exact ⟨fun h => mStashAdv_not_steady h.2, fun h => mStashAdv_not_steady h.2,
    execCap_multiDSWordProtocolOfEUFCMA_of_cost S t expCap expCap mStashAdv_isPPT hcost C hZc,
    execCap_fMultiBCWord_compSim_multiDSWordOfEUFCMA_of_cost S t expCap_cpt expCap_cpt
      mStashAdv_isPPT hcost C hZc,
    isPPT_real_exec_multiDSWordOfEUFCMA S t expCap_cpt expCap_cpt mStashAdv_isPPT hcost C hZp hZc,
    isPPT_ideal_exec_multiDSWordOfEUFCMA S t expCap_cpt expCap_cpt mStashAdv_isPPT hcost C hZp hZc,
    fun hS hC => multiDSWordOfEUFCMA_close_of_card_le S hS t expCap_cpt expCap_cpt
      mStashAdv_isPPT hcost C hC hZp hZc,
    fun hS => multiDSWordOfEUFCMA_close S hS expCap_cpt expCap_cpt
      mStashAdv_isPPT hcost C hZp hZc⟩

/-! ### `#10521` echo-doubling, reply-forwarding, and `¬ Machine.IsReplyBounded` separations -/

private def mEchoEnv : MEnv 3 (List Bool) (List Bool) :=
  fun κ _ => (fun _ => true) <$> OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec 3 (MultiBCInput 3)
      (BroadcastOutput (List Bool)) (List Bool) (List Bool)) (Sum.inr w)) [true]

private theorem mEchoEnv_isPPT : mEchoEnv.IsPPT (multiBCPartyPort 3) bitsPort :=
  DolevStrongExecCut.iterEchoEnv_isPPT.of_eq fun _ => by
    simp only [DolevStrongExecCut.iterEchoEnv, mEchoEnv, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate, OracleComp.substitute_eq_interpret, OracleComp.interpret_map,
      OracleComp.interpret_iterate]
    rfl

private def mFwdEnv : MEnv 3 (List Bool) (List Bool) :=
  fun _ _ => queryAdv [true] >>= fun r => queryAdv r >>= fun _ => pure true

private theorem mFwdEnv_isPPT : mFwdEnv.IsPPT (multiBCPartyPort 3) bitsPort :=
  DolevStrongOfEUFCMA.forwardOnceEnv_isPPT.of_eq fun _ => rfl

private theorem mEcho_double_le {α : Type}
    (M : Machine (netSpec (RoutedNetQ 3 (MultiBCInput 3) (MultiBCBackQ 3))
      (RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR 3 (List Bool))))
      (netSpec (List Bool) (List Bool)))
    (s : M.State) (hstep : ∀ w, (M.handle w).run s = pure (w ++ w, s)) (L : ℕ) :
    ∀ (k : ℕ) (w : List Bool)
      (cont : List Bool → ProbOracleComp (execSpec 3 (MultiBCInput 3)
        (BroadcastOutput (List Bool)) (List Bool) (List Bool)) α),
      RepliesFitOn (liftAdversary M) (WordInterface.exec (multiBCPartyPort 3) (multiBCNetPort 3))
        (WordInterface.exec (multiBCPartyPort 3) bitsPort) 0 L
        (fun _ _ => PMF.pure ([], ()))
        (OracleComp.iterate k (fun u => ProbOracleComp.query (Sum.inr u)) w >>= cont) s () →
      (0 < k → 2 ^ k * w.length ≤ L) ∧
        RepliesFitOn (liftAdversary M) (WordInterface.exec (multiBCPartyPort 3) (multiBCNetPort 3))
          (WordInterface.exec (multiBCPartyPort 3) bitsPort) 0 L
          (fun _ _ => PMF.pure ([], ())) (cont (List.replicate (2 ^ k) w).flatten) s ()
  | 0, w, cont, h => by
    rw [OracleComp.iterate_zero, pure_bind] at h
    exact ⟨fun hk => (Nat.lt_irrefl 0 hk).elim, by simpa using h⟩
  | k + 1, w, cont, h => by
    rw [OracleComp.iterate_succ, bind_assoc] at h
    have hrest := (mEcho_double_le M s hstep L k w _ h).2
    set wk := (List.replicate (2 ^ k) w).flatten
    have hrun : ((liftAdversary (n := 3) (In := MultiBCInput 3)
        (Out := BroadcastOutput (List Bool)) M).handle (Sum.inr wk)).run s =
        pure (wk ++ wk, s) := by
      rw [liftAdversary_handle_inr, hstep, Machine.liftRightProgram_pure]
    have hmem : ((wk ++ wk, s), ()) ∈ (ProbOracleComp.runWith
        (fun _ _ => PMF.pure ([], ()))
        (ProbOracleComp.lowerWith (WordInterface.exec (multiBCPartyPort 3) (multiBCNetPort 3)) 0
          (((liftAdversary (n := 3) (In := MultiBCInput 3)
            (Out := BroadcastOutput (List Bool)) M).handle (Sum.inr wk)).run s)) ()).support :=
      Eq.mpr (congrArg (fun p => ((wk ++ wk, s), ()) ∈
          (ProbOracleComp.runWith (fun _ _ => PMF.pure ([], ())) p ()).support)
        ((congrArg (ProbOracleComp.lowerWith
          (WordInterface.exec (multiBCPartyPort 3) (multiBCNetPort 3)) 0) hrun).trans
          (ProbOracleComp.lowerWith_pure _ _ _)))
        (Eq.mpr (congrArg (((wk ++ wk, s), ()) ∈ PMF.support ·)
          (ProbOracleComp.runWith_pure (fun _ _ => PMF.pure ([], ())) (wk ++ wk, s) ()))
          ((PMF.mem_support_pure_iff _ _).mpr rfl))
    obtain ⟨hlen, hnxt⟩ := DolevStrongExecCut.repliesFitOn_query_inv hrest _ hmem
    have hflat : (List.replicate (2 ^ (k + 1)) w).flatten = wk ++ wk := by
      rw [pow_succ, Nat.mul_two, List.replicate_add, List.flatten_append]
    have hwl : wk.length = 2 ^ k * w.length := by
      simp [wk, List.length_flatten, List.map_replicate, List.sum_replicate]
    refine ⟨fun _ => ?_, hflat.symm ▸ hnxt⟩
    change (wk ++ wk).length ≤ L at hlen
    rw [List.length_append, hwl] at hlen
    rw [pow_succ, Nat.mul_two, Nat.add_mul]
    exact hlen

/-- `#10521` echo-doubling separation for `multiDSWordSimOfEUFCMA` at `n = 3`, reusing
`DolevStrongExecCut.doubleAdv`. -/
example (S : WordSignatureScheme) (C : Finset (Fin 3)) :
    let party := multiBCPartyPort 3
    let dbl := DolevStrongExecCut.doubleAdv (MSigQ 3) (MSigR 3)
    let sim := compSim (multiDSWordSimOfEUFCMA S 3 2 expCap expCap) dbl
    (multiDSWordOfEUFCMAExecCutSource 3 bitsPort).Eligible bitsPort dbl ∧
      IsPPT encBool (fun κ z => exec (fMultiBCWord 3 expCap expCap).toProtocol
        sim C (mPingEnv 3) κ z) ∧
      (multiDSWordTarget 3 (List Bool) (List Bool)).Tests party bitsPort sim C mEchoEnv ∧
      ¬ (multiDSExecCutTarget 3 expCap expCap bitsPort).Tests party bitsPort sim C mEchoEnv ∧
      ¬ (multiDSWordOfEUFCMAExecCutSource 3 bitsPort).Tests party bitsPort dbl C mEchoEnv ∧
      ¬ Computational.Witness party bitsPort (Computational.Profile.all (multiDSSigRoutedNetPort 3))
        (multiDSExecCutTarget 3 expCap expCap bitsPort)
        (multiDSWordProtocolOfEUFCMA S 3 2 expCap expCap)
        (fMultiBCWord 3 expCap expCap).toProtocol dbl sim := by
  intro party dbl sim
  have hDbl : (multiDSWordOfEUFCMAExecCutSource 3 bitsPort).Eligible bitsPort dbl :=
    ⟨DolevStrongExecCut.doubleAdv_isPPT _, DolevStrongExecCut.doubleAdv_steady _⟩
  obtain ⟨hPp, hPc⟩ := mPingEnv_isPPT_cost 3
  have hNoEcho : ¬ (multiDSExecCutTarget 3 expCap expCap bitsPort).Tests party bitsPort
      sim C mEchoEnv := by
    rintro ⟨-, ⟨lim, hlim, hreach⟩, -⟩
    have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam :=
      by realize_ppt
    obtain ⟨c, d, hcd⟩ := (hlim.comp hp).polyBounded_length.exists_le
    obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
      (eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
    have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
    have hle : lim ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
      simpa only [Function.comp_apply, encUnary_apply, List.length_replicate] using hcd κ
    obtain ⟨s, hs⟩ := (sim κ C).init.eval.support_nonempty
    have hfit := hreach ⟨κ, 0, []⟩ Unit (fun _ _ => PMF.pure ([], ())) () s hs
    rw [mEchoEnv, map_eq_bind_pure_comp] at hfit
    have hge := (mEcho_double_le (sim κ C) s (fun _ => rfl) (lim ⟨κ, 0, []⟩) (κ + 1) [true] _
      hfit).1 (Nat.succ_pos κ)
    simp only [List.length_singleton, mul_one, pow_succ] at hge
    omega
  exact ⟨hDbl,
    isPPT_ideal_exec_multiDSWordOfEUFCMA S 2 expCap_cpt expCap_cpt
      hDbl.1 hDbl.2.requestCostBounded C hPp hPc,
    ⟨mEchoEnv_isPPT, trivial⟩, hNoEcho,
    fun h => hNoEcho ⟨h.1, execCap_fMultiBCWord_compSim_multiDSWordOfEUFCMA_of_cost
      S 2 expCap_cpt expCap_cpt hDbl.1 hDbl.2.requestCostBounded C h.2⟩,
    fun w => hNoEcho (w.carry C _ ⟨mEchoEnv_isPPT, trivial⟩)⟩

/-- Reply-forwarding separation for `multiDSWordSimOfEUFCMA` at `n = 3`: `mFwdEnv` is admitted by
`multiDSExecCutTarget` yet rejected by `multiDSWordOfEUFCMAExecCutSource` (fails
`HasPolyRequestCost`). -/
example (S : WordSignatureScheme) (C : Finset (Fin 3)) :
    let party := multiBCPartyPort 3
    let dbl := DolevStrongExecCut.doubleAdv (MSigQ 3) (MSigR 3)
    let sim := compSim (multiDSWordSimOfEUFCMA S 3 2 expCap expCap) dbl
    ¬ (multiDSWordOfEUFCMAExecCutSource 3 bitsPort).Tests party bitsPort dbl C mFwdEnv ∧
      (multiDSExecCutTarget 3 expCap expCap bitsPort).Tests party bitsPort sim C mFwdEnv := by
  intro party dbl sim
  have hNoFwd : ¬ HasPolyRequestCost party bitsPort mFwdEnv := by
    rintro ⟨B, -, hB⟩
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp
      ((OracleComp.IsCostBounded.liftBind_iff.mp (hB 0 [])).2
        (List.replicate (B (0, []) + 1) true))).1
    change (List.replicate (B (0, []) + 1) true).length + 1 ≤ _ at h1
    rw [List.length_replicate] at h1
    omega
  have hFwdAdv : Computational.AdversaryCap party (multiBCNetPort 3) bitsPort sim C mFwdEnv :=
    ⟨fun _ => 4, .const 4, fun _ σ o sO s _ =>
      ((RepliesFitPost.query (post := fun r s' => r = [true, true] ∧ s' = s) fun y hy => by
          obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
          exact ⟨(by decide : 2 ≤ 4), rfl, rfl⟩).bind (post := fun _ _ => True)
        fun r s₁ ⟨hr, hs₁⟩ => by
        subst hr
        subst hs₁
        exact (RepliesFitPost.query (post := fun _ _ => True) fun y hy => by
          obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
          exact ⟨le_rfl, trivial⟩).bind fun _ _ _ => .pure trivial).1 σ o sO⟩
  have hFwdProt : Computational.ProtocolCap party (multiBCBackPort 3)
      (fMultiBCWord 3 expCap expCap).toProtocol sim C mFwdEnv :=
    ⟨fun _ => 0, .const 0, fun _ σ o sO _ _ =>
      (RepliesFitPost.sample_bind (post := fun _ _ => True) fun _ _ => .pure trivial).1 σ o sO⟩
  exact ⟨fun h => hNoFwd h.2, ⟨mFwdEnv_isPPT, hFwdAdv, hFwdProt⟩⟩

/-- `multiDSWordSimOfEUFCMA` is not globally `Machine.IsReplyBounded` (even at `cap = 1`,
`msgCap = 0`, `C = Finset.univ`, `replyBound = 0`): a corrupted party `0` registers a `bound p`-bit
key in session `⟨0, 0⟩`, and `inspectKey 0` returns strictly more than `bound p` bits. -/
example (S : WordSignatureScheme) (n : ℕ) [NeZero n] (t : ℕ) :
    ¬ Machine.IsReplyBounded (multiDSWordSimOfEUFCMA S n t (fun _ => 1) (fun _ => 0))
        (WordInterface.net (multiBCNetPort n))
        (WordInterface.net (multiDSSigRoutedNetPort n)) := by
  rintro ⟨bound, -, hle⟩
  let i0 : Fin n := ⟨0, NeZero.pos n⟩
  let k0 : MultiBCSid n := ⟨0, i0⟩
  let p : PPTParam n := ⟨0, 0, Finset.univ⟩
  let pk := List.replicate (bound p) false
  let bk : SyncSigBoundedKeys S n 0 := ⟨fun _ => ⟨[], []⟩, fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
  let net0 := ({ corrupt := Finset.univ } : SyncNetState n (SyncSignedChain n)).registerKey i0 pk
  let st : MultiSyncSigSimState S n 0 × MultiDSWordSimState n := (⟨bk, [(k0, net0)]⟩, [])
  let q : MSigQ n := .inr (.inr (.inr (.inr (.inr (k0, .inspectKey i0)))))
  let rep : MSigR n := .inr (.inr (.inr (.inr (.inr (.key (some pk))))))
  have hstep : ((multiDSWordSimOfEUFCMA S n t (fun _ => 1) (fun _ => 0) 0 Finset.univ).handle
      q).run st = pure (rep, st) := by
    dsimp only [multiDSWordSimOfEUFCMA, compSim, Machine.comp, hybridSim, hybridSimMachine,
      multiSyncSigSim, q, st, StateT.run, multiSyncSigNetQFits, k0]
    simp only [Nat.zero_lt_one, decide_true, ↓reduceIte, multiSyncSigFullNetQEquiv,
      Equiv.coe_fn_mk, MultiSyncSigSimState.getSession, syncSigSim, Finset.mem_univ, net0,
      SyncNetState.registerKey, and_self, ProbOracleComp.simulate_pure, map_pure]
    rfl
  have hmem : (rep, st) ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (multiBCNetPort n)) 0 (pure (rep, st))) := by
    rw [ProbOracleComp.lowerWith_pure]
    exact Set.mem_singleton_self _
  have hbd : ((multiDSSigRoutedNetPort n).reply rep).length ≤ bound p :=
    hle p q st (rep, st) (hstep.symm ▸ hmem)
  have hlen : ((multiDSSigRoutedNetPort n).reply rep).length = pk.length + 7 := rfl
  simp only [hlen, pk, List.length_replicate] at hbd
  omega

end CslibFrontierTests.Crypto.MultiDolevStrongOfEUFCMA

end MultiDolevStrongOfEUFCMATests
