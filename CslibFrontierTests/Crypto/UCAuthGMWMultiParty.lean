/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2CircuitFamilyOfHComAnd
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCollusion
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWHonest
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWRealStepEval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.NetPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfBC
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfBCBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfDolevStrong
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWWordOfHCom2
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.RelayExec
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.RelayPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.RelayStep
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBCExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.MultiWordSteps
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiNetCases
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyAdversary
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

/-!
# External-`module` tests for general `n`-party `authGMWProtocol`

Exercises the public surface of `AuthGMWMultiParty/` from an external `module` client without
`import all`:
* End-to-end `UC.exec` honest completeness (`eval_exec_authGMW3HonestEnv`) on all four Boolean
  input pairs `(a, b)` for `C = ∅` (committing inputs, evaluating `and 0 1`, running all `κ + 1`
  sacrifice rounds, finalizing, and opening `a && b` to party `0`).
* End-to-end `UC.exec` collusion-catching regression (`eval_exec_authGMW3CollusionEnv`) for
  `C = {1, 2}` where parties `1` and `2` flip `cross_{1, 2}` and `share_1`, showing exact slip
  probability `(2⁻¹ : ℝ≥0∞) ^ (κ + 1)` (`2⁻¹` at `κ = 0`, `4⁻¹` at `κ = 1`, across arbitrary
  `cCorrupt : ℕ → Bool`).
* Full-parameter slot/mul-ID injectivity (`mpGMWMultiSlot_inj`, `mpGMWPairSlot_inj`,
  `mpGMWMulId_inj`), call-budget bounds including boundary `n = 0, 1, 2, 3`, and closed
  single-step laws under static corruption `C = {0, 2}`.
* Simulator call-budget bounds (`authGMWSim_polyBounded`, `authGMWSimBudget`) across
  `n = 0, 1, 2, 3`.
* Concrete witnesses for `C.Nonempty`-gated `.abort` (positive at `C = {0, 2}`, negative no-op at
  `C = ∅` for both `n = 1` and `n = 3`), `C`-independent `openReady` / `authGMWAllOpenStarted`
  barriers (including `C = {2}` disjoint from recipient `r = 1`, negative `C = ∅` / unlatched peer
  no-ops, `C = {2}` vs `C = {1, 2}` agreement, and positive `sendOpen` execution once corrupt party
  `2` latches `openReady` and the pad share is delivered), and `authGMWPartyCanFinalize`'s
  documented `#1212` `i ∈ C` boundary.
* All-corrupt exact simulation (`eval_exec_authGMW_allCorrupt`) for `n = 0` (`C = ∅`) and
  `n = 3, C = Finset.univ`, against arbitrary environments.
* Association-list word-state execution equivalence (`eval_exec_fAuthGMWWord_eq`,
  `eval_exec_authGMWWordProtocol_eq`) across `n = 0, 1, 2, 3` and empty, partial, and full
  corruption sets, plus concrete `C = ∅` `.abort` no-op and `openReady` latch checks.
* Strict-PPT certificates at `n = 1, 2, 3` (total party word ports need `n ≥ 1`):
  `fAuthGMWWord_isPPT`, `authGMWSubFamilyWord_isPPT`, `authGMWHybridWord_isPPT`,
  `authGMWWordProtocol_isPPT`, and its `corruptRouter` lift onto `authGMWRealNetPort`.
* Intermediate synchronous-barrier call-bounded statistical UC realization steps
  (`advantage_authGMW_dummy_le`, `realizesWithin_authGMW_of_syncBarrier`,
  `realizes_authGMW_of_syncBarrier`) across `n = 0, 1, 3, 4` and boundary/nontrivial corruption
  sets (`∅`, `{0}`, `{0, 2}`, `{1, 2}`), plus instantiated `PolyBounded` adversary/environment
  witnesses.
* Association-list word-state simulator (`AuthGMWSimWordState`, `encAuthGMWSimWordState`,
  `authGMWSimWordStateDecoder`, `authGMWSimWord`): codec round-trips at `n = 1, 3`, honest vs.
  corrupt single-step handler behavior, `toSimState_init` / `pairWF_init`, and exact UC execution
  equivalence (`eval_exec_authGMWSimWord_eq`, `eval_exec_fAuthGMWWord_authGMWSimWord_eq`) across
  `n = 0, 1, 2, 3` and empty, partial, and full corruption sets.
* Strict-PPT certificates for that simulator (`authGMWSimWord_isPPT`,
  `isPPT_compSim_authGMWSimWord`, `authGMWSimWordCertificate_step_le`) at `n = 1, 2, 3`, including
  the superpolynomial binary capacity `cap κ = 2 ^ κ` and a concrete state-changing activation.
* Synchronous-barrier strict-PPT emulation steps (`AuthGMWWordRealize`): numeric values of the error
  `authGMWWordErr` (zero at `n = 1`, positive at `n = 2, 3`), pointwise advantage bounds, concrete
  emulation at `n = 1, 2, 3` (including `cap κ = 2 ^ κ`), asymptotic emulation at `n = 2, 3` for
  `cap κ = κ + 1`, and an explicit environment, sampler, and polynomial `RuntimeBudget` at `n = 3`.
* Execution-capped emulation steps (`AuthGMWExecCut`): at `n = 3`, `cap κ = κ + 2`, and dishonest
  majority `C = {0, 1}`, an interactive environment with an explicit request-cost bound and the
  sampler `1 ^ κ` exercise the witnesses, the strict-PPT output laws of both untruncated executions,
  and the pointwise advantage bound; emulation over an arbitrary control port at `n = 1, 3`; and a
  separation in which the uncapped target admits a simulator and an environment that
  `authGMWExecCutTarget` rejects.
* Synchronous-barrier strict-PPT emulation steps for `maliciousGMWWordProtocol`
  (`MaliciousGMWWordRealize`, four checks): closed-circuit capacity and numeric error bounds across
  `n = 0, 1, 2, 3` (including `< 1 / 2` at `n = 2, κ = 10` and `n = 3, κ = 12` and pointwise bounds
  for dummy and general adversaries), fixed-instance endpoint and simulator strict-PPT and
  concrete/asymptotic emulation at `n = 1, 2, 3` over an arbitrary control port, a scaling
  non-vacuity witness at `n = 3` with an explicit environment, sampler, and polynomial
  `RuntimeBudget` schedule, and rejection of the degenerate zero-state `RuntimeBudget`.
* Synchronous-barrier / implicit-broadcast strict-PPT emulation steps for
  `maliciousGMWWordProtocolOfHCom2` over `(fHCom2Word, fHComMulWord)` (`MaliciousGMWWordOfHCom2`,
  four checks): error-bound boundaries (`0` at `n = 0`, positive at `n = 1`, strictly between `0`
  and `1 / 10 < 1` at `n = 2` and `n = 3` for `κ = 20`), `PolynomiallyBounded` / `Negligible`
  witnesses, and pointwise bounds (including `n = 2, Cset = {0}` and `n = 3` dishonest-majority
  `Cset = {0, 1}`); `SteadyAdversaryAdmissible` simulator certificates, fixed-instance strict PPT,
  routed port round-trips, and concrete/asymptotic emulation across `n = 1, 2, 3`; explicit
  polynomial `RuntimeBudget` non-vacuity at `n = 2, Cset = {0}` and `n = 3, Cset = {0, 1}` for
  both direct dummy and general witnesses; and zero-state `RuntimeBudget` rejection.
* Explicit-broadcast commitment protocol (`MultiHComWordOfBC`) at `n = 1, 2, 3`, `cap κ = κ + 1`,
  and `cap κ = 2 ^ κ`: delivery of all four broadcast phases through slot `0`, distinct in-range
  session indices, rejection of spoofed and out-of-range broadcasts, agreed bits, handler and
  closed-slot sends and reads, exact relay execution equality (`n = 0, 1, 2, 3`), relay codec
  round-trip and `forwardable` / `takesEffect` / synchronous-abort boundary checks, relay and
  simulator steadiness and strict-PPT certificates (including `singleSlotSim` slot-`0` replacement),
  pointwise advantage bounds across empty, partial, dishonest-majority, and full corruption sets,
  concrete and asymptotic `EmulatesOn` steps with explicit `RuntimeBudget` and `Negligible`
  closeout, and negative/separation witnesses (invalid `RelayInv` / `LogInv`, zero-state
  `RuntimeBudget` rejection, and non-negligible error at `cap κ = 2 ^ κ`).
* Execution-capped explicit-broadcast commitment (`MultiHComWordOfBCExecCut`): positive
  instantiation with an interactive `(κ, z)`-reading `HasPolyRequestCost` environment and scaling
  `1 ^ κ` sampler across `n = 1, 2, 3` and empty, partial, dishonest-majority, and full corruption
  sets (dummy, admissible, and concrete `RuntimeBudget` witnesses, `EmulatesOn` over arbitrary
  control ports, and closed ideal/real `IsPPT` output laws); `n = 0` empty-port and
  zero/arbitrary/exponential/super-exponential capacity boundary checks; a strict-PPT
  `AdversaryRequestCostBounded` non-steady adversary rejected by `multiHComWordOfBCExecCutSource`
  yet accepted by the real `ExecCap` and both closed `IsPPT` output laws; a forged-commitment
  refutation of `Computational.EmulatesOn`; and a concrete echo-doubling separation accepted by the
  uncapped profiles and rejected by `multiHComExecCutTarget` and `multiHComWordOfBCExecCutSource`.
* Explicit-broadcast uniform circuit-family malicious GMW (`MaliciousGMWCircuitFamilyOfBC`) over
  local ideal `(fMultiBCWord, fMultiHComWord, fHComMulWord)`: computable protocol and simulator
  definitions, routed port round-trips and slot-wire separation at `n = 1, 3`, strict-PPT
  certificates and concrete/asymptotic/`Profile.execCut` emulation on a growing `.and` circuit
  family across `n = 1, 2, 3` and arbitrary control ports (plus zero-output/zero-width families),
  exact zero-error boundaries at `n = 0` (with exponential `wOut` and empty total party port),
  `n = 1`, `Cset = ∅`, and `Cset = Finset.univ`, sharp `Cset`-dependent bounds across all six
  partial corruption sets at `n = 3` (and non-negligible error at exponential input width), an
  interactive `(κ, z)`-scaling environment (proved unbounded by any constant `requestCost` in either
  `κ` or `z`) with `RuntimeBudget` inhabitation, zero-state budget rejection, and `0 < err < 1` at
  `κ = 20`, a non-steady `AdversaryRequestCostBounded` adversary accepted by the real `ExecCap` and
  both closed `IsPPT` output laws, refutation of concrete/uncapped/`Profile.execCut` emulation for a
  premature-output protocol, and the `doublingAdv` / `feedbackEnv` `#10521` separation.
* Generic circuit-family composition builders (`MaliciousGMW.CircuitFamily.Compose`): computable
  port, protocol, and simulator instantiations over ideal `fAuthGMWWord 2` with a barrier-free
  zero-error `MaliciousGMWCircuitFamilySteadySpec` exercising all nine witness/emulation builders,
  port round-trip and wire separation, zero-state `RuntimeBudget` rejection, non-steady
  `storeReplyAdv` rejection by the steady profiles and acceptance by the steadiness-free `ExecCap`
  and closed ideal/real `IsPPT` laws, `n = 0` exponential-`wOut` exact advantage reduction and
  call-bound polynomiality, concrete `maliciousGMWCircuitFamilyComposeCalls` and absorbed
  `OracleComp.IsQueryBounded` bounds at `n = 2`, and downward-closed call-indexed/asymptotic
  builders plus `maliciousGMWCircuitFamily_execCut_of_witness` (`{0}` accepted at `q = 0`, `{1}`
  rejected at `q = 0` and accepted at `q = 1`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCAuthGMWMultiParty

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal ENNReal

/-- End-to-end honest `UC.exec` witness (`C = ∅`) across all four input pairs at `cap := 3` and
`κ = 0, 1`, verifying that party `0` opens `a && b` with probability `1`. -/
private example :
    let cap : ℕ → ℕ := fun _ => 3
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ∅
      (authGMW3HonestEnv false false) 0 []).eval true = 1 ∧
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ∅
      (authGMW3HonestEnv false true) 0 [true]).eval true = 1 ∧
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ∅
      (authGMW3HonestEnv true false) 1 []).eval true = 1 ∧
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ∅
      (authGMW3HonestEnv true true) 1 [false]).eval true = 1 :=
  ⟨eval_exec_authGMW3HonestEnv _ 0 (by decide) false false [],
    eval_exec_authGMW3HonestEnv _ 0 (by decide) false true [true],
    eval_exec_authGMW3HonestEnv _ 1 (by decide) true false [],
    eval_exec_authGMW3HonestEnv _ 1 (by decide) true true [false]⟩

/-- End-to-end `C = {1, 2}` collusion-catching regression witness: flipping `cross_{1, 2}` and
`share_1` slips past honest party `0` with probability `2⁻¹` at `κ = 0` and `(2⁻¹) ^ 2` at `κ = 1`
(regardless of `a, b` and `cCorrupt`). -/
private example (a b : Bool) (cCorrupt : ℕ → Bool) :
    let cap : ℕ → ℕ := fun _ => 3
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ({1, 2} : Finset (Fin 3))
      (authGMW3CollusionEnv a b cCorrupt) 0 []).eval true = 2⁻¹ ∧
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ({1, 2} : Finset (Fin 3))
      (authGMW3CollusionEnv a b cCorrupt) 1 []).eval true = (2⁻¹ : ℝ≥0∞) ^ 2 ∧
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ({1, 2} : Finset (Fin 3))
      (authGMW3CollusionEnv false false cCorrupt) 2 []).eval true = (2⁻¹ : ℝ≥0∞) ^ 3 ∧
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ({1, 2} : Finset (Fin 3))
      (authGMW3CollusionEnv false false cCorrupt) 0 []).eval true ≠ 1 := by
  intro cap
  have h0 := eval_exec_authGMW3CollusionEnv cap 0 (by decide) a b cCorrupt []
  have h0ff := eval_exec_authGMW3CollusionEnv cap 0 (by decide) false false cCorrupt []
  refine ⟨by simpa using h0, eval_exec_authGMW3CollusionEnv cap 1 (by decide) a b cCorrupt [],
    eval_exec_authGMW3CollusionEnv cap 2 (by decide) false false cCorrupt [], ?_⟩
  rw [h0ff, pow_one, ne_eq, ENNReal.inv_eq_one]
  simp

/-- Non-vacuous slot/mul-ID injectivity, disjointness, capacity bounds, and call-budget bounds
(including degenerate `n = 0, 1` and `cap = fun _ => 0`) from an external `module`. -/
private example (cap : ℕ → ℕ) (hcap : PolynomiallyBounded cap) (κ w₁ w₂ t : ℕ) (ht : t < κ + 1) :
    PolynomiallyBounded (authGMWMultiCap 3 cap) ∧
    PolynomiallyBounded (authGMWPairCap cap) ∧
    mpGMWMultiSlot 3 κ 0 .share ≠ mpGMWMultiSlot 3 κ 0 .locAnd ∧
    mpGMWPairSlot κ 0 .share ≠ mpGMWPairSlot κ 0 .cross ∧
    mpGMWMulId κ 0 (.sacAY t) ≠ mpGMWMulId κ 0 (.sacYA t) ∧
    (mpGMWMultiSlot 3 κ w₁ (.sacMask t) = mpGMWMultiSlot 3 κ w₂ (.sacProd t) → False) ∧
    (mpGMWMulId κ w₁ .ab = mpGMWMulId κ w₂ .ba → False) ∧
    (∀ n, ∀ j, (authGMWSubFamily n cap j).PolyBounded 1) ∧
    (∀ n, (authGMWHybrid n cap).PolyBounded (Polynomial.C (authGMWHybridBudget n))) ∧
    (∀ n, (authGMWProtocol n cap).PolyBounded (Polynomial.C (authGMWProtocolBudget n))) ∧
    (authGMWProtocol 0 (fun _ => 0)).PolyBounded (Polynomial.C (authGMWProtocolBudget 0)) := by
  refine ⟨authGMWMultiCap_polynomiallyBounded 3 hcap, authGMWPairCap_polynomiallyBounded hcap,
    ?_, ?_, ?_, ?_, ?_,
    fun n j => authGMWSubFamily_polyBounded n cap j,
    fun n => authGMWHybrid_polyBounded n cap,
    fun n => authGMWProtocol_polyBounded n cap,
    authGMWProtocol_polyBounded 0 (fun _ => 0)⟩
  · intro h
    cases (mpGMWMultiSlot_inj (n := 3) (s₁ := .share) (s₂ := .locAnd) trivial trivial h).2
  · intro h
    cases (mpGMWPairSlot_inj (s₁ := .share) (s₂ := .cross) trivial trivial h).2
  · intro h
    cases (mpGMWMulId_inj (m₁ := .sacAY t) (m₂ := .sacYA t) ht ht h).2
  · intro h
    cases (mpGMWMultiSlot_inj (n := 3) (s₁ := .sacMask t) (s₂ := .sacProd t) ht ht h).2
  · intro h
    cases (mpGMWMulId_inj (m₁ := .ab) (m₂ := .ba) trivial trivial h).2

/-- Sacrifice-check soundness (`sacrifice_soundness_pmf`) plus closed single-step laws under static
corruption `C = {0, 2}`. -/
private example (cap : ℕ → ℕ) (κ m : ℕ) (Δc : Fin m → Bool) (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ ({0, 2} : Finset (Fin 3))) :
    ((PMF.uniformOfFintype (Fin m → Bool)).map fun e =>
      decide (∀ t : Fin m, (Δc t ^^ (e t && true)) = false)) true = (2⁻¹ : ℝ≥0∞) ^ m ∧
    Machine.closeEval (((corruptRouter ({0, 2} : Finset (Fin 3))
        (authGMWProtocol 3 cap κ {0, 2})).handle (.inl (0, .commitInput 0 0 true))).run
      (st, sub)) = PMF.pure (none, (st, sub)) ∧
    Machine.closeEval (((corruptRouter ({0, 2} : Finset (Fin 3))
        (authGMWProtocol 3 cap κ {0, 2})).handle (.inr (.inl (1, .queryWire 0)))).run
      (st, sub)) = PMF.pure (.inl none, (st, sub)) ∧
    Machine.closeEval (((corruptRouter ({0, 2} : Finset (Fin 3))
        (authGMWProtocol 3 cap κ {0, 2})).handle (.inr (.inr (.outer .abort)))).run
      (st, sub)) = PMF.pure (.inr (.inl .ack),
        ({ st with party := fun i =>
            if i ∈ ({0, 2} : Finset (Fin 3)) then st.party i
            else { st.party i with aborted := true } }, sub)) := by
  refine ⟨sacrifice_soundness_pmf m Δc rfl, ?_,
    closeEval_authGMWReal_routedParty 3 cap κ {0, 2} 1 (.queryWire 0) st sub, ?_⟩
  · have h := closeEval_authGMWReal_party 3 cap κ {0, 2} 0 (.commitInput 0 0 true) st sub
    rw [ite_eq_left (by decide : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))] at h
    exact h
  · refine (closeEval_authGMWReal_net_abort 3 cap κ {0, 2} st sub).trans ?_
    rw [authGMWSetAbort, ite_eq_left (by decide : ({0, 2} : Finset (Fin 3)).Nonempty)]
    rfl

/-- Positive (`C = {0, 2}`) vs negative (`C = ∅`, for `n = 1` with zero peers and `n = 3`)
witnesses for `C.Nonempty`-gated `AuthGMWNetQ.abort`: at `C = ∅`, `.outer .abort` is a no-op
(`authGMWSetAbort_empty`), leaving `queryWire 0 = none` and out-of-bounds `queryWire 99 = none`;
at `C = {0, 2}`, `.outer .abort` flips honest party `1` to `aborted = true` so `queryWire 0`
returns `some .aborted`. -/
private example (κ : ℕ)
    (sub1 : AuthGMWSubState 1 (fun _ => 3) κ ∅)
    (sub3 : AuthGMWSubState 3 (fun _ => 3) κ ∅) :
    let st1 : AuthGMWHybridState 1 := {}
    let st3 : AuthGMWHybridState 3 := {}
    let stCor : AuthGMWHybridState 3 := authGMWSetAbort ({0, 2} : Finset (Fin 3)) st3
    authGMWSetAbort ∅ st1 = st1 ∧
    Machine.closeEval (((corruptRouter ∅ (authGMWProtocol 1 (fun _ => 3) κ ∅)).handle
        (.inr (.inr (.outer .abort)))).run (st1, sub1)) =
      PMF.pure (.inr (.inl .ack), (st1, sub1)) ∧
    Machine.closeEval (((corruptRouter ∅ (authGMWProtocol 3 (fun _ => 3) κ ∅)).handle
        (.inr (.inr (.outer .abort)))).run (st3, sub3)) =
      PMF.pure (.inr (.inl .ack), (st3, sub3)) ∧
    ((st1.party 0).onInput 3 0 (.queryWire 0)).1 = none ∧
    ((st1.party 0).onInput 3 0 (.queryWire 99)).1 = none ∧
    ((stCor.party 1).onInput 3 1 (.queryWire 0)).1 = some .aborted := by
  intro st1 st3 stCor
  refine ⟨authGMWSetAbort_empty st1, ?_, ?_, rfl, rfl, by decide⟩
  · simpa only [authGMWSetAbort_empty] using
      closeEval_authGMWReal_net_abort 1 (fun _ => 3) κ ∅ st1 sub1
  · simpa only [authGMWSetAbort_empty] using
      closeEval_authGMWReal_net_abort 3 (fun _ => 3) κ ∅ st3 sub3

/-- Simulator call-budget bounds across `n = 0, 1, 2, 3` and arbitrary `cap`. -/
private example (cap : ℕ → ℕ) :
    authGMWSimBudget 0 = 2 ∧
    authGMWSimBudget 3 = 5 ∧
    (authGMWSim 0 cap).PolyBounded (Polynomial.C (authGMWSimBudget 0)) ∧
    (authGMWSim 1 cap).PolyBounded (Polynomial.C (authGMWSimBudget 1)) ∧
    (authGMWSim 2 cap).PolyBounded (Polynomial.C (authGMWSimBudget 2)) ∧
    (authGMWSim 3 cap).PolyBounded (Polynomial.C (authGMWSimBudget 3)) :=
  ⟨rfl, rfl, authGMWSim_polyBounded 0 cap, authGMWSim_polyBounded 1 cap,
    authGMWSim_polyBounded 2 cap, authGMWSim_polyBounded 3 cap⟩

/-- `C`-independence and disjoint-recipient (`C = {2}`, `r = 1`, plus `r = 2` at `C = {2}` vs
`C = {1, 2}`) witnesses for `openReady` and `authGMWAllOpenStarted`:
1. When honest parties `0` and `1` have started opening `(0, 1)` and latched `openReady` while
   party `2` has not, `authGMWAllOpenStarted st.pub 0 1 = false` and `sendOpen 0 0 1` is a no-op
   under both `C = ∅` and `C = {2}`.
2. When only party `0` has latched `openReady (0, 0, 2)`, `sendOpen 0 0 2` behaves identically
   (no-op) at both `C = {2}` and `C = {1, 2}`. -/
private example (κ : ℕ)
    (subE : AuthGMWSubState 3 (fun _ => 2) κ ∅)
    (sub2 : AuthGMWSubState 3 (fun _ => 2) κ ({2} : Finset (Fin 3)))
    (sub12 : AuthGMWSubState 3 (fun _ => 2) κ ({1, 2} : Finset (Fin 3))) :
    let p01 : AuthGMWPartyState 3 := { openStarted := fun wr => decide (wr = (0, 1)) }
    let st01 : AuthGMWHybridState 3 :=
      authGMWUpdOpenReady
        (authGMWUpdOpenReady ((({} : AuthGMWHybridState 3).updParty 0 p01).updParty 1 p01) 0 0 1)
        1 0 1
    let p02 : AuthGMWPartyState 3 := { openStarted := fun wr => decide (wr = (0, 2)) }
    let st02 : AuthGMWHybridState 3 :=
      authGMWUpdOpenReady (({} : AuthGMWHybridState 3).updParty 0 p02) 0 0 2
    authGMWAllOpenStarted st01.pub 0 1 = false ∧
    authGMWAllOpenStarted (authGMWUpdOpenReady st01 2 0 1).pub 0 1 = true ∧
    Machine.closeEval (((corruptRouter ∅ (authGMWProtocol 3 (fun _ => 2) κ ∅)).handle
        (.inr (.inr (.outer (.sendOpen 0 0 1))))).run (st01, subE)) =
      PMF.pure (.inr (.inl .ack), (st01, subE)) ∧
    Machine.closeEval (((corruptRouter {2} (authGMWProtocol 3 (fun _ => 2) κ {2})).handle
        (.inr (.inr (.outer (.sendOpen 0 0 1))))).run (st01, sub2)) =
      PMF.pure (.inr (.inl .ack), (st01, sub2)) ∧
    Machine.closeEval (((corruptRouter {2} (authGMWProtocol 3 (fun _ => 2) κ {2})).handle
        (.inr (.inr (.outer (.sendOpen 0 0 2))))).run (st02, sub2)) =
      PMF.pure (.inr (.inl .ack), (st02, sub2)) ∧
    Machine.closeEval (((corruptRouter {1, 2} (authGMWProtocol 3 (fun _ => 2) κ {1, 2})).handle
        (.inr (.inr (.outer (.sendOpen 0 0 2))))).run (st02, sub12)) =
      PMF.pure (.inr (.inl .ack), (st02, sub12)) := by
  intro p01 st01 p02 st02
  have noop {C : Finset (Fin 3)} (h0 : (0 : Fin 3) ∉ C) (r : Fin 3) (hr : (0 : Fin 3) ≠ r)
      (st : AuthGMWHybridState 3) (hf : authGMWAllOpenStarted st.pub 0 r = false)
      (sub : AuthGMWSubState 3 (fun _ => 2) κ C) :
      Machine.closeEval (((corruptRouter C (authGMWProtocol 3 (fun _ => 2) κ C)).handle
          (.inr (.inr (.outer (.sendOpen 0 0 r))))).run (st, sub)) =
        PMF.pure (.inr (.inl .ack), (st, sub)) := by
    refine (closeEval_authGMWReal_net_eq 3 (fun _ => 2) κ C (.sendOpen 0 0 r) st sub).trans ?_
    have hnet : authGMWNetHandle κ 2 C (.sendOpen 0 0 r) st = pure (.ack, st) := by
      simp only [authGMWNetHandle, dite_eq_left hr, ite_eq_right h0, hf, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
    let M := hetSessionRouter C fun j => authGMWSubFamily 3 (fun _ => 2) j κ C
    have hce : Machine.closeEval
        (M.runFrom (liftHetMultiParty (authGMWNetHandle κ 2 C (.sendOpen 0 0 r) st)) sub) =
        PMF.pure ((.ack, st), sub) := by
      rw [hnet]
      exact (congrArg (fun p => Machine.closeEval (M.runFrom p sub))
        (OracleComp.interpret_pure _ _)).trans
        ((congrArg Machine.closeEval (Machine.runFrom_pure M _ sub)).trans
          (Machine.closeEval_pure _))
    exact (congrArg (PMF.map _) hce).trans (PMF.pure_map _ _)
  exact ⟨by decide,
    (authGMWAllOpenStarted_eq_true_iff _ 0 1).mpr fun k => by fin_cases k <;> decide,
    noop (by decide) 1 (by decide) st01 (by decide) subE,
    noop (by decide) 1 (by decide) st01 (by decide) sub2,
    noop (by decide) 2 (by decide) st02 (by decide) sub2,
    noop (by decide) 2 (by decide) st02 (by decide) sub12⟩

/-- Positive `sendOpen` execution witness (`n = 3`, `C = {2}`, disjoint recipient `r = 1`): once
corrupt party `2 ∈ {2}` latches `openReady (2, 0, 1) = true` via `startOpen 2 0 1` (joining honest
parties `0` and `1`) and the `0 × 0` pad share is delivered on edge `{0, 1}`, `sendOpen 0 0 1`
opens the padded share `sh ^^ pad` on edge `{0, 1}` and sets `(st''.party 0).openSent (0, 1) =
true`. -/
private example (κ : ℕ) (sh pad : Bool)
    (sub : AuthGMWSubState 3 (fun _ => 2) κ ({2} : Finset (Fin 3)))
    (hwf : AuthGMWSubWF (fun _ => 2) κ ({2} : Finset (Fin 3)) sub)
    (hdel : ((sub (findPair (0 : Fin 3) 1 (by decide)).succ).mulSlots
      (mpGMWMulId κ 0 (.pad (pairRoleOf (1 : Fin 3) 0)))).delivered
        (pairRoleOf (0 : Fin 3) 1) = true)
    (hsh : ((sub (findPair (0 : Fin 3) 1 (by decide)).succ).mulSlots
      (mpGMWMulId κ 0 (.pad (pairRoleOf (1 : Fin 3) 0)))).shares = some (pad, pad))
    (hbitSh : ((sub (findPair (0 : Fin 3) 1 (by decide)).succ).hcomAnd.hcom.bank
      (pairRoleOf (0 : Fin 3) 1)).bits (mpGMWPairSlot κ 0 .share) = some sh)
    (hbitPad : ((sub (findPair (0 : Fin 3) 1 (by decide)).succ).hcomAnd.hcom.bank
      (pairRoleOf (0 : Fin 3) 1)).bits
        (mpGMWPairSlot κ 0 (.pad (pairRoleOf (1 : Fin 3) 0))) = some pad) :
    let C : Finset (Fin 3) := {2}
    let p0 : AuthGMWPartyState 3 := { openStarted := fun wr => decide (wr = (0, 1)) }
    let st : AuthGMWHybridState 3 :=
      authGMWUpdOpenReady
        (authGMWUpdOpenReady ((({} : AuthGMWHybridState 3).updParty 0 p0).updParty 1 p0) 0 0 1)
        1 0 1
    let st' := authGMWUpdOpenReady st 2 0 1
    let e := findPair (0 : Fin 3) 1 (by decide)
    Machine.closeEval (((AuthGMWR3 (fun _ => 2) κ C).handle
        (.inr (.inr (.outer (.startOpen 2 0 1))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt st' sub) ∧
    Machine.closeEval (((AuthGMWR3 (fun _ => 2) κ C).handle
        (.inr (.inr (.outer (.sendOpen 0 0 1))))).run (authGMWMkSt st' sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st'.updParty 0 { st'.party 0 with
          openSent := Function.update (st'.party 0).openSent (0, 1) true })
        (Function.update sub e.succ (hmUpdBank (sub e.succ) (pairRoleOf (0 : Fin 3) 1) fun bk =>
          { bk with
              opened := Function.update bk.opened
                (mpGMWPairLinOpen κ 0 (pairRoleOf (1 : Fin 3) 0)) (some (sh ^^ pad)) }))) := by
  intro C p0 st st' e
  refine ⟨?_, ?_⟩
  · refine closeEval_authGMWNet_pure ?_
    dsimp only [authGMWNetHandle]
    rw [ite_eq_left (by decide : (2 : Fin 3) ∈ C), ite_eq_left (by decide)]
    exact authGMWRunSub_pure _ _
  · simpa only [ite_self] using closeEval_sendOpen 0 1 (by decide) 0 pad pad sh hwf (by decide)
      (by decide) rfl rfl (fun k => by fin_cases k <;> decide) rfl hdel hsh hbitSh
      (by simpa only [ite_self] using hbitPad)

/-- All-corrupt exact simulation witness for `n = 0` (`C = ∅`) and `n = 3, C = Finset.univ`: the
dummy-adversary execution of `authGMWProtocol n cap` and the execution of `fAuthGMW n cap` with
simulator `authGMWSim n cap` have equal output distributions for every environment. -/
private example (cap : ℕ → ℕ) (κ : ℕ) (z : List Bool)
    (Z₀ : Environment 0 (AuthGMWInput 0) AuthGMWOutput (AuthGMWRealQ 0) (AuthGMWRealR 0))
    (Z₃ : Environment 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWRealQ 3) (AuthGMWRealR 3)) :
    (exec (authGMWProtocol 0 cap) (dummyAdversary 0 _ _) ∅ Z₀ κ z).eval =
      (exec (fAuthGMW 0 cap).toProtocol (authGMWSim 0 cap) ∅ Z₀ κ z).eval ∧
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) Finset.univ Z₃ κ z).eval =
      (exec (fAuthGMW 3 cap).toProtocol (authGMWSim 3 cap) Finset.univ Z₃ κ z).eval :=
  ⟨eval_exec_authGMW_allCorrupt cap κ (fun i => i.elim0) Z₀ z,
    eval_exec_authGMW_allCorrupt cap κ (fun i => Finset.mem_univ i) Z₃ z⟩

/-- Negative boundary witness for the documented `#1212` `C`-branching in `finalizeWire`:
`authGMWPartyCanFinalize` returns `pure true` for corrupt `2 ∈ {2}` while returning `pure false`
for unready honest `0 ∉ {2}`. -/
private example (κ : ℕ) :
    authGMWPartyCanFinalize κ 2 ({2} : Finset (Fin 3)) 2 {} 0 (.input 0) = pure true ∧
    authGMWPartyCanFinalize κ 2 ({2} : Finset (Fin 3)) 0 {} 0 (.input 0) = pure false := by
  refine ⟨?_, ?_⟩
  · simp [authGMWPartyCanFinalize]
  · simp [authGMWPartyCanFinalize]

/-- External-`module` witness for `fAuthGMWWord`, `authGMWWordProtocol`, and `authGMWRealNetPort`:
uniform strict PPT of `fAuthGMWWord 3 (fun _ => 4)`, unconditional `exec` equivalence with
`fAuthGMW` and `authGMWProtocol`, and `authGMWRealNetPort` decoding round-trip. -/
private example {AdvQ₁ AdvR₁ AdvQ₂ AdvR₂ : Type}
    (A₁ : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBackQ 3) (AuthGMWBackR 3)
      AdvQ₁ AdvR₁)
    (Z₁ : Environment 3 (AuthGMWInput 3) AuthGMWOutput AdvQ₁ AdvR₁)
    (A₂ : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWCompNetQ 3) (AuthGMWCompNetR 3)
      AdvQ₂ AdvR₂)
    (Z₂ : Environment 3 (AuthGMWInput 3) AuthGMWOutput AdvQ₂ AdvR₂)
    (C : Finset (Fin 3)) (κ : ℕ) (z : List Bool) :
    (fAuthGMWWord 3 (fun _ => 4)).IsPPT (authGMWPartyPort 3) (authGMWBackPort 3) ∧
      ((exec (fAuthGMWWord 3 (fun _ => 4)).toProtocol A₁ C Z₁ κ z).eval =
        (exec (fAuthGMW 3 (fun _ => 4)).toProtocol A₁ C Z₁ κ z).eval) ∧
      ((exec (authGMWWordProtocol 3 (fun _ => 4)) A₂ C Z₂ κ z).eval =
        (exec (authGMWProtocol 3 (fun _ => 4)) A₂ C Z₂ κ z).eval) ∧
      ((authGMWRealNetPort 3).queryDecoder.decode
          ((authGMWRealNetPort 3).query (.inr (.outer (.startOpen 2 0 1)))) =
        .inr (.outer (.startOpen 2 0 1))) :=
  ⟨fAuthGMWWord_isPPT 3 (Turing.MultiTapeTM.ComputableInPolyTime.const 4),
    eval_exec_fAuthGMWWord_eq 3 (fun _ => 4) A₁ C Z₁ κ z,
    eval_exec_authGMWWordProtocol_eq 3 (fun _ => 4) A₂ C Z₂ κ z,
    Turing.MultiTapeTM.Decoder.decode_enc _ _⟩

/-- Concrete word-state boundary witness matching `#22086`: `HybridState.setAbortAll ∅` leaves
state unchanged (whereas `{2}` aborts honest party `0`), `netStartOpen` on corrupt `2 ∈ {2}`
latches `pub.openReady` so `allOpenStarted` holds without touching `party 2`, and `netHandleWord`
simulates `authGMWNetHandle` along `HybridState.toHybridState`. -/
private example (κ : ℕ) :
    let st : AuthGMWWordState.HybridState 3 :=
      { pub := { openReady := [(0, 0, 1), (1, 0, 1)] } }
    let st' := st.updOpenReady 2 0 1
    st.setAbortAll ∅ = st ∧
      ((st.setAbortAll {2}).party 0).openSt.aborted = true ∧
      ((st.setAbortAll {2}).party 2).openSt.aborted = false ∧
      AuthGMWWordState.allOpenStarted st.pub 0 1 = false ∧
      AuthGMWWordState.allOpenStarted st'.pub 0 1 = true ∧
      (Prod.map id (AuthGMWWordState.HybridState.toHybridState 2) <$>
          AuthGMWWordState.netStartOpen κ 2 {2} 2 0 1 st =
        authGMWNetHandle κ 2 {2} (.startOpen 2 0 1) (st.toHybridState 2)) := by
  intro st st'
  refine ⟨ite_eq_right Finset.not_nonempty_empty, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · decide
  · exact AuthGMWWordState.map_netHandleWord κ 2 {2} (.startOpen 2 0 1) st

/- Concrete `PartyState.stepInput` transition, capability bounds, and `wireCmdAt` cap check. -/
private example :
    let p0 : AuthGMWWordState.PartyState 2 := {}
    let r0 := p0.stepInput 3 0 (.commitInput 0 0 true)
    let r1 := r0.2.stepInput 3 0 (.commitInput 1 1 false)
    let r2 := r1.2.stepInput 3 0 (.gate 2 (.and 0 1))
    r0.1 = none ∧ r0.2.wireCmdAt 3 0 = some (.input 0) ∧
    r1.2.wire.inputVal = [(0, true)] ∧ r2.2.wireCmdAt 3 2 = some (.gate (.and 0 1)) ∧
    r2.2.wireCmdAt 1 2 = none ∧
    authGMWMultiCap 3 (fun _ => 2) 1 = 82 ∧ authGMWPairCap (fun _ => 2) 1 = 49 := by
  decide

/- External `module`-mode codec round-trip, `stepInput` computability, and `oppt_netHandleWord`
witnesses (`n = 2` and `n = 3`). -/
private example :
    (∀ st : AuthGMWWordState.HybridState 2,
      (AuthGMWWordState.hybridStateDecoder 2).decode
        (AuthGMWWordState.encHybridState 2 st) = st) ∧
    (∀ st : AuthGMWWordState.PartyState 3,
      (AuthGMWWordState.partyStateDecoder 3).decode
        (AuthGMWWordState.encPartyState 3 st) = st) ∧
    Turing.MultiTapeTM.ComputableInPolyTime
      (authGMWMultiCap 3 (fun _ => 2)) Turing.MultiTapeTM.encUnary Cslib.Encoding.encNat ∧
    Turing.MultiTapeTM.ComputableInPolyTime
      (authGMWPairCap (fun _ => 2)) Turing.MultiTapeTM.encUnary Cslib.Encoding.encNat ∧
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × AuthGMWWordState.PartyState 2) × (Fin 2 × AuthGMWInput 2) =>
        AuthGMWWordState.PartyState.stepInput p.1.1 p.2.1 p.2.2 p.1.2)
      (Cslib.Encoding.encProd (Cslib.Encoding.encProd Cslib.Encoding.encNat
        (AuthGMWWordState.encPartyState 2)) (authGMWPartyPort 2).query)
      (Cslib.Encoding.encProd (authGMWPartyPort 2).reply
        (AuthGMWWordState.encPartyState 2)) ∧
    (Cslib.Probability.IsOraclePPTOn
      (Cslib.Encoding.encProd (Cslib.Encoding.encProd (encPPTParam 2)
        (AuthGMWWordState.encHybridState 2)) (authGMWNetPort 2).query)
      (Cslib.Encoding.encProd (authGMWNetPort 2).reply (AuthGMWWordState.encHybridState 2))
      fun x : (PPTParam 2 × AuthGMWWordState.HybridState 2) × AuthGMWNetQ 2 =>
        let (p, st) := x.1
        Cslib.ProbOracleComp.lowerWith (AuthGMWWordState.subIface 2) p.replyBound
          (AuthGMWWordState.netHandleWord p.secParam 4 p.corrupted x.2 st)) ∧
    (Cslib.Probability.IsOraclePPTOn
      (Cslib.Encoding.encProd (Cslib.Encoding.encProd (encPPTParam 3)
        (AuthGMWWordState.encHybridState 3)) (authGMWNetPort 3).query)
      (Cslib.Encoding.encProd (authGMWNetPort 3).reply (AuthGMWWordState.encHybridState 3))
      fun x : (PPTParam 3 × AuthGMWWordState.HybridState 3) × AuthGMWNetQ 3 =>
        let (p, st) := x.1
        Cslib.ProbOracleComp.lowerWith (AuthGMWWordState.subIface 3) p.replyBound
          (AuthGMWWordState.netHandleWord p.secParam 2 p.corrupted x.2 st)) :=
  ⟨(AuthGMWWordState.hybridStateDecoder 2).decode_enc,
    (AuthGMWWordState.partyStateDecoder 3).decode_enc,
    AuthGMWWordState.computable_authGMWMultiCap 3 (.const 2),
    AuthGMWWordState.computable_authGMWPairCap (.const 2),
    AuthGMWWordState.computable_partyStepInput 2,
    AuthGMWWordState.oppt_netHandleWord 2 (.const 4),
    AuthGMWWordState.oppt_netHandleWord 3 (.const 2)⟩

/-- External-`module` witness for `authGMWSubFamilyWord_isPPT`, `authGMWHybridWord_isPPT`,
`authGMWWordProtocol_isPPT`, and its `corruptRouter` lift onto `authGMWRealNetPort` across
`n = 1` (`pairCount 1 = 0`, `cap = 0`), `n = 2` (`pairCount 2 = 1`, `cap = 4`), and `n = 3`
(`pairCount 3 = 3`, dynamic `cap = id`, testing every session `j : Fin 4`). -/
private example :
    (fAuthGMWWord 1 fun _ => 0).IsPPT (authGMWPartyPort 1) (authGMWBackPort 1) ∧
    (authGMWSubFamilyWord 1 (fun _ => 0) 0).IsPPT
      (authGMWSubPartyPort 1 0) (authGMWSubBackPort 1 0) ∧
    (authGMWHybridWord 1 fun _ => 0).IsPPT
      (authGMWPartyPort 1) (authGMWNetPort 1) (authGMWSubPartyPort 1) ∧
    (authGMWWordProtocol 1 fun _ => 0).IsPPT (authGMWPartyPort 1) (authGMWCompNetPort 1) ∧
    (∀ j : Fin (pairCount 2 + 1), (authGMWSubFamilyWord 2 (fun _ => 4) j).IsPPT
      (authGMWSubPartyPort 2 j) (authGMWSubBackPort 2 j)) ∧
    (authGMWHybridWord 2 fun _ => 4).IsPPT
      (authGMWPartyPort 2) (authGMWNetPort 2) (authGMWSubPartyPort 2) ∧
    (authGMWWordProtocol 2 fun _ => 4).IsPPT (authGMWPartyPort 2) (authGMWCompNetPort 2) ∧
    (∀ j : Fin (pairCount 3 + 1), (authGMWSubFamilyWord 3 id j).IsPPT
      (authGMWSubPartyPort 3 j) (authGMWSubBackPort 3 j)) ∧
    (authGMWHybridWord 3 id).IsPPT
      (authGMWPartyPort 3) (authGMWNetPort 3) (authGMWSubPartyPort 3) ∧
    (authGMWWordProtocol 3 id).IsPPT (authGMWPartyPort 3) (authGMWCompNetPort 3) ∧
    Protocol.IsPPT (fun κ C => corruptRouter C (authGMWWordProtocol 3 id κ C))
      (authGMWPartyPort 3) (authGMWRealNetPort 3) :=
  let hid := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary
  ⟨fAuthGMWWord_isPPT 1 (.const 0),
    authGMWSubFamilyWord_isPPT 1 (.const 0) 0,
    authGMWHybridWord_isPPT 1 (.const 0),
    authGMWWordProtocol_isPPT 1 (.const 0),
    authGMWSubFamilyWord_isPPT 2 (.const 4),
    authGMWHybridWord_isPPT 2 (.const 4),
    authGMWWordProtocol_isPPT 2 (.const 4),
    authGMWSubFamilyWord_isPPT 3 hid,
    authGMWHybridWord_isPPT 3 hid,
    authGMWWordProtocol_isPPT 3 hid,
    (authGMWWordProtocol_isPPT 3 hid).corruptRouter
      (WordPort.computable_partyIndex (authGMWInputPort 3))⟩

/-- Boundary `n = 0, 1, 2, 3` execution-equivalence witnesses for `fAuthGMWWord` and
`authGMWWordProtocol` across empty (`∅`), partial (`{0}`, `{0, 2}`), and full (`Finset.univ`)
corruption sets. -/
private example {AdvQ AdvR : Type}
    (AI₀ : ExecAdversary 0 (AuthGMWInput 0) AuthGMWOutput (AuthGMWBackQ 0) (AuthGMWBackR 0)
      AdvQ AdvR)
    (AR₀ : ExecAdversary 0 (AuthGMWInput 0) AuthGMWOutput (AuthGMWCompNetQ 0) (AuthGMWCompNetR 0)
      AdvQ AdvR)
    (Z₀ : Environment 0 (AuthGMWInput 0) AuthGMWOutput AdvQ AdvR)
    (AR₁ : ExecAdversary 1 (AuthGMWInput 1) AuthGMWOutput (AuthGMWCompNetQ 1) (AuthGMWCompNetR 1)
      AdvQ AdvR)
    (Z₁ : Environment 1 (AuthGMWInput 1) AuthGMWOutput AdvQ AdvR)
    (AR₂ : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWCompNetQ 2) (AuthGMWCompNetR 2)
      AdvQ AdvR)
    (Z₂ : Environment 2 (AuthGMWInput 2) AuthGMWOutput AdvQ AdvR)
    (AR₃ : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWCompNetQ 3) (AuthGMWCompNetR 3)
      AdvQ AdvR)
    (Z₃ : Environment 3 (AuthGMWInput 3) AuthGMWOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fAuthGMWWord 0 fun _ => 0).toProtocol AI₀ ∅ Z₀ 0 []).eval =
      (exec (fAuthGMW 0 fun _ => 0).toProtocol AI₀ ∅ Z₀ 0 []).eval ∧
    (exec (authGMWWordProtocol 0 fun _ => 0) AR₀ ∅ Z₀ 0 []).eval =
      (exec (authGMWProtocol 0 fun _ => 0) AR₀ ∅ Z₀ 0 []).eval ∧
    (exec (authGMWWordProtocol 1 fun _ => 2) AR₁ ∅ Z₁ κ z).eval =
      (exec (authGMWProtocol 1 fun _ => 2) AR₁ ∅ Z₁ κ z).eval ∧
    (exec (authGMWWordProtocol 1 fun _ => 2) AR₁ Finset.univ Z₁ κ z).eval =
      (exec (authGMWProtocol 1 fun _ => 2) AR₁ Finset.univ Z₁ κ z).eval ∧
    (exec (authGMWWordProtocol 2 id) AR₂ {0} Z₂ κ z).eval =
      (exec (authGMWProtocol 2 id) AR₂ {0} Z₂ κ z).eval ∧
    (exec (authGMWWordProtocol 3 id) AR₃ ∅ Z₃ κ z).eval =
      (exec (authGMWProtocol 3 id) AR₃ ∅ Z₃ κ z).eval ∧
    (exec (authGMWWordProtocol 3 id) AR₃ {0, 2} Z₃ κ z).eval =
      (exec (authGMWProtocol 3 id) AR₃ {0, 2} Z₃ κ z).eval ∧
    (exec (authGMWWordProtocol 3 id) AR₃ Finset.univ Z₃ κ z).eval =
      (exec (authGMWProtocol 3 id) AR₃ Finset.univ Z₃ κ z).eval :=
  ⟨eval_exec_fAuthGMWWord_eq 0 _ AI₀ ∅ Z₀ 0 [],
    eval_exec_authGMWWordProtocol_eq 0 _ AR₀ ∅ Z₀ 0 [],
    eval_exec_authGMWWordProtocol_eq 1 _ AR₁ ∅ Z₁ κ z,
    eval_exec_authGMWWordProtocol_eq 1 _ AR₁ Finset.univ Z₁ κ z,
    eval_exec_authGMWWordProtocol_eq 2 _ AR₂ {0} Z₂ κ z,
    eval_exec_authGMWWordProtocol_eq 3 _ AR₃ ∅ Z₃ κ z,
    eval_exec_authGMWWordProtocol_eq 3 _ AR₃ {0, 2} Z₃ κ z,
    eval_exec_authGMWWordProtocol_eq 3 _ AR₃ Finset.univ Z₃ κ z⟩

/-- External-`module` intermediate synchronous-barrier call-bounded statistical UC realization
witnesses for `authGMWProtocol` across `n = 0, 1, 3, 4` and static corruption sets `∅`, `{0}`,
`{0, 2}`, and `{1, 2}`: concrete dummy-adversary bounds (`advantage_authGMW_dummy_le`, vanishing
at `C = ∅` and `n ≤ 1`, strictly below `1 / 4` at `n = 3, C = {0, 2}, κ = 10` for
`cap κ = κ + 4`), concrete `RealizesWithin` with black-box overhead
`compSimPoly (Polynomial.C (authGMWSimBudget n))`, and asymptotic `Realizes`. -/
private example (z : List Bool)
    (Z₀ : Environment 0 (AuthGMWInput 0) AuthGMWOutput (AuthGMWRealQ 0) (AuthGMWRealR 0))
    (Z₁ : Environment 1 (AuthGMWInput 1) AuthGMWOutput (AuthGMWRealQ 1) (AuthGMWRealR 1))
    (Z₃ : Environment 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWRealQ 3) (AuthGMWRealR 3))
    (Z₄ : Environment 4 (AuthGMWInput 4) AuthGMWOutput (AuthGMWRealQ 4) (AuthGMWRealR 4)) :
    let cap3 : ℕ → ℕ := fun κ => κ + 4
    let cap4 : ℕ → ℕ := fun _ => 3
    advantage (authGMWProtocol 3 cap3) (fAuthGMW 3 cap3).toProtocol
        (dummyAdversary 3 _ _) (authGMWSim 3 cap3) ({0, 2} : Finset (Fin 3)) Z₃ 10 z <
      (4 : ℝ≥0)⁻¹ ∧
    advantage (authGMWProtocol 3 cap3) (fAuthGMW 3 cap3).toProtocol
        (dummyAdversary 3 _ _) (authGMWSim 3 cap3) ∅ Z₃ 10 z = 0 ∧
    advantage (authGMWProtocol 1 cap4) (fAuthGMW 1 cap4).toProtocol
        (dummyAdversary 1 _ _) (authGMWSim 1 cap4) ∅ Z₁ 5 z = 0 ∧
    advantage (authGMWProtocol 1 cap4) (fAuthGMW 1 cap4).toProtocol
        (dummyAdversary 1 _ _) (authGMWSim 1 cap4) ({0} : Finset (Fin 1)) Z₁ 5 z = 0 ∧
    advantage (authGMWProtocol 0 (fun _ => 0)) (fAuthGMW 0 (fun _ => 0)).toProtocol
        (dummyAdversary 0 _ _) (authGMWSim 0 (fun _ => 0)) ∅ Z₀ 0 z = 0 ∧
    advantage (authGMWProtocol 4 cap4) (fAuthGMW 4 cap4).toProtocol
        (dummyAdversary 4 _ _) (authGMWSim 4 cap4) ({1, 2} : Finset (Fin 4)) Z₄ 10 z ≤
      180 * (2 : ℝ≥0)⁻¹ ^ 11 ∧
    RealizesWithin (authGMWProtocol 3 cap3) (fAuthGMW 3 cap3)
      (compSimPoly (Polynomial.C (authGMWSimBudget 3)))
      (fun _ _ κ =>
        (cap3 κ : ℝ≥0) * ((3 * (3 - 1) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
    RealizesWithin (authGMWProtocol 4 cap4) (fAuthGMW 4 cap4)
      (compSimPoly (Polynomial.C (authGMWSimBudget 4)))
      (fun _ _ κ =>
        (cap4 κ : ℝ≥0) * ((4 * (4 - 1) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
    Realizes (authGMWProtocol 0 (fun _ => 0)) (fAuthGMW 0 (fun _ => 0)) ∧
    Realizes (authGMWProtocol 1 (fun _ => 2)) (fAuthGMW 1 (fun _ => 2)) ∧
    Realizes (authGMWProtocol 3 cap3) (fAuthGMW 3 cap3) ∧
    Realizes (authGMWProtocol 4 cap4) (fAuthGMW 4 cap4) := by
  intro cap3 cap4
  have hcap3 : PolynomiallyBounded cap3 := by fun_prop
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    realizesWithin_authGMW_of_syncBarrier 3 cap3,
    realizesWithin_authGMW_of_syncBarrier 4 cap4,
    realizes_authGMW_of_syncBarrier 0 (PolynomiallyBounded.const 0),
    realizes_authGMW_of_syncBarrier 1 (PolynomiallyBounded.const 2),
    realizes_authGMW_of_syncBarrier 3 hcap3,
    realizes_authGMW_of_syncBarrier 4 (PolynomiallyBounded.const 3)⟩
  · refine lt_of_le_of_lt (advantage_authGMW_dummy_le 3 cap3 {0, 2} Z₃ 10 z) ?_
    norm_num [cap3]
  · refine le_antisymm ?_ zero_le
    simpa using advantage_authGMW_dummy_le 3 cap3 ∅ Z₃ 10 z
  · refine le_antisymm ?_ zero_le
    simpa using advantage_authGMW_dummy_le 1 cap4 ∅ Z₁ 5 z
  · refine le_antisymm ?_ zero_le
    simpa using advantage_authGMW_dummy_le 1 cap4 {0} Z₁ 5 z
  · refine le_antisymm ?_ zero_le
    simpa using advantage_authGMW_dummy_le 0 (fun _ => 0) ∅ Z₀ 0 z
  · refine (advantage_authGMW_dummy_le 4 cap4 {1, 2} Z₄ 10 z).trans ?_
    exact le_of_eq (by norm_num [cap4])

/-- External-`module` instantiation of `realizes_authGMW_of_syncBarrier` and
`realizesWithin_authGMW_of_syncBarrier` for arbitrary budgeted adversary `A` and environment `Z` at
`n = 3`, `C = {0, 2}`: simulator existence with polynomial call budget and negligible statistical
advantage, plus concrete `SimPolyBound (compSimPoly (Polynomial.C 5))` overhead. -/
private example {AdvQ AdvR : Type}
    (A : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWCompNetQ 3) (AuthGMWCompNetR 3)
      AdvQ AdvR)
    {pA pZ : Polynomial ℕ} (hA : A.PolyBounded pA)
    (Z : Environment 3 (AuthGMWInput 3) AuthGMWOutput AdvQ AdvR) (hZ : Z.PolyBounded pZ) :
    let cap : ℕ → ℕ := fun κ => κ + 4
    (∃ (S : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBackQ 3) (AuthGMWBackR 3)
        AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        ∃ ν : ℕ → ℝ≥0, Crypto.Negligible ν ∧ ∀ κ z,
          advantage (authGMWProtocol 3 cap) (fAuthGMW 3 cap).toProtocol
            A S ({0, 2} : Finset (Fin 3)) Z κ z ≤ ν κ) ∧
    (∃ (S : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBackQ 3) (AuthGMWBackR 3)
        AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ SimPolyBound (compSimPoly (Polynomial.C (authGMWSimBudget 3))) pA pS ∧
        ∀ κ z,
          advantage (authGMWProtocol 3 cap) (fAuthGMW 3 cap).toProtocol
            A S ({0, 2} : Finset (Fin 3)) Z κ z ≤
            (cap κ : ℝ≥0) * ((3 * (3 - 1) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  intro cap
  have hcap : PolynomiallyBounded cap := by fun_prop
  obtain ⟨S₁, pS₁, hS₁, hbound⟩ :=
    realizes_authGMW_of_syncBarrier 3 hcap AdvQ AdvR A pA hA
  obtain ⟨ν, hneg, hle⟩ := hbound pZ
  obtain ⟨S₂, pS₂, hS₂, hpoly₂, hle₂⟩ :=
    realizesWithin_authGMW_of_syncBarrier 3 cap AdvQ AdvR A pA hA
  exact ⟨⟨S₁, pS₁, hS₁, ν, hneg, fun κ z => hle ({0, 2} : Finset (Fin 3)) Z hZ κ z⟩,
    ⟨S₂, pS₂, hS₂, hpoly₂, fun κ z => hle₂ ({0, 2} : Finset (Fin 3)) Z pZ hZ κ z⟩⟩

/-- External-`module` witness for `AuthGMWSimWordState` initialization, framed codec round-trip on
mutated states (at `n = 1` and `n = 3`), and single-activation `authGMWSimWord` handler behavior
(honest mutation vs. corrupt no-op). -/
private example :
    let C : Finset (Fin 3) := {2}
    let s1 := AuthGMWSimWordState.init 1 0 2 ∅
    let s3 := AuthGMWSimWordState.init 3 1 4 C
    let s3Zero := AuthGMWSimWordState.simInitZeroWord C 0 s3
    let s3Cor := AuthGMWSimWordState.simInitZeroWord C 2 s3
    let s3Gate := AuthGMWSimWordState.simStartWireBodyWord 1 0 0 (.gate (.const true)) s3Zero
    let s3Mut : AuthGMWSimWordState 3 :=
      { s3Gate with pivotSacD := [((0, 0), true)], pivotSacV := [((0, 0), false)],
                    pivotOpenD := [((0, 1), true)] }
    (authGMWSimWordStateDecoder 1).decode (encAuthGMWSimWordState 1 s1) = s1 ∧
    (authGMWSimWordStateDecoder 3).decode (encAuthGMWSimWordState 3 s3Mut) = s3Mut ∧
    s3.toSimState 4 = AuthGMWSim.initState 3 1 4 C ∧
    AuthGMWSimWordState.PairWF s3.hm ∧
    (s3Zero.st.party 0).wire.zeroCommitted = true ∧
    (s3Cor.st.party 2).wire.zeroCommitted = false ∧
    (s3Gate.st.party 0).wireCmdAt 4 0 = some (.gate (.const true)) ∧
    AuthGMWSimWordState.mhBitWord s3Gate.mh (0 : Fin 3) (mpGMWMultiSlot 3 1 0 .share) = true ∧
    (authGMWSimWord 3 (fun _ => 4) 1 C).handle (.inl (0, .commitInput 0 0 true)) s3 =
      pure (.inl none, s3) ∧
    (authGMWSimWord 3 (fun _ => 4) 1 C).handle (.inr (.outer (.initZero 0))) s3 =
      pure (.inr (.inl .ack), s3Zero) :=
  ⟨Turing.MultiTapeTM.Decoder.decode_enc _ _, Turing.MultiTapeTM.Decoder.decode_enc _ _,
    AuthGMWSimWordState.toSimState_init 3 1 4 {2}, AuthGMWSimWordState.pairWF_init 3 1 4 {2},
    by decide, by decide, by decide, by decide, rfl, by simp [authGMWSimWord,
      AuthGMWSimWordState.handleWord, AuthGMWSimWordState.simNetWord]⟩

/-- Boundary `n = 0, 1, 2, 3` exact UC execution-equivalence witnesses for `authGMWSimWord`
against both `fAuthGMW` and `fAuthGMWWord`, across empty, partial, and full corruption sets. -/
private example
    (Z₀ : Environment 0 (AuthGMWInput 0) AuthGMWOutput (AuthGMWRealQ 0) (AuthGMWRealR 0))
    (Z₁ : Environment 1 (AuthGMWInput 1) AuthGMWOutput (AuthGMWRealQ 1) (AuthGMWRealR 1))
    (Z₂ : Environment 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWRealQ 2) (AuthGMWRealR 2))
    (Z₃ : Environment 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWRealQ 3) (AuthGMWRealR 3))
    (κ : ℕ) (z : List Bool) :
    (exec (fAuthGMW 0 fun _ => 0).toProtocol (authGMWSimWord 0 fun _ => 0) ∅ Z₀ 0 []).eval =
      (exec (fAuthGMW 0 fun _ => 0).toProtocol (authGMWSim 0 fun _ => 0) ∅ Z₀ 0 []).eval ∧
    (exec (fAuthGMWWord 0 fun _ => 0).toProtocol (authGMWSimWord 0 fun _ => 0) ∅ Z₀ 0 []).eval =
      (exec (fAuthGMW 0 fun _ => 0).toProtocol (authGMWSim 0 fun _ => 0) ∅ Z₀ 0 []).eval ∧
    (exec (fAuthGMW 1 fun _ => 2).toProtocol (authGMWSimWord 1 fun _ => 2) ∅ Z₁ κ z).eval =
      (exec (fAuthGMW 1 fun _ => 2).toProtocol (authGMWSim 1 fun _ => 2) ∅ Z₁ κ z).eval ∧
    (exec (fAuthGMWWord 1 fun _ => 2).toProtocol (authGMWSimWord 1 fun _ => 2) Finset.univ Z₁ κ z
      ).eval =
      (exec (fAuthGMW 1 fun _ => 2).toProtocol (authGMWSim 1 fun _ => 2) Finset.univ Z₁ κ z).eval ∧
    (exec (fAuthGMWWord 2 id).toProtocol (authGMWSimWord 2 id) {0} Z₂ κ z).eval =
      (exec (fAuthGMW 2 id).toProtocol (authGMWSim 2 id) {0} Z₂ κ z).eval ∧
    (exec (fAuthGMW 3 id).toProtocol (authGMWSimWord 3 id) ∅ Z₃ κ z).eval =
      (exec (fAuthGMW 3 id).toProtocol (authGMWSim 3 id) ∅ Z₃ κ z).eval ∧
    (exec (fAuthGMWWord 3 id).toProtocol (authGMWSimWord 3 id) {0, 2} Z₃ κ z).eval =
      (exec (fAuthGMW 3 id).toProtocol (authGMWSim 3 id) {0, 2} Z₃ κ z).eval ∧
    (exec (fAuthGMWWord 3 id).toProtocol (authGMWSimWord 3 id) Finset.univ Z₃ κ z).eval =
      (exec (fAuthGMW 3 id).toProtocol (authGMWSim 3 id) Finset.univ Z₃ κ z).eval :=
  ⟨eval_exec_authGMWSimWord_eq 0 _ ∅ Z₀ 0 [],
    eval_exec_fAuthGMWWord_authGMWSimWord_eq 0 _ ∅ Z₀ 0 [],
    eval_exec_authGMWSimWord_eq 1 _ ∅ Z₁ κ z,
    eval_exec_fAuthGMWWord_authGMWSimWord_eq 1 _ Finset.univ Z₁ κ z,
    eval_exec_fAuthGMWWord_authGMWSimWord_eq 2 _ {0} Z₂ κ z,
    eval_exec_authGMWSimWord_eq 3 _ ∅ Z₃ κ z,
    eval_exec_fAuthGMWWord_authGMWSimWord_eq 3 _ {0, 2} Z₃ κ z,
    eval_exec_fAuthGMWWord_authGMWSimWord_eq 3 _ Finset.univ Z₃ κ z⟩

/-- External-`module` witness for `authGMWSimWord_isPPT` and `isPPT_compSim_authGMWSimWord` across
`n = 1` (`pairCount 1 = 0`), `n = 2`, and `n = 3`, including the binary capacity `cap κ = 2 ^ κ`
that exceeds every polynomial in `κ`. -/
private example :
    (authGMWSimWord 1 fun _ => 0).IsPPT (authGMWIdealNetPort 1) (authGMWRealNetPort 1) ∧
    (authGMWSimWord 2 id).IsPPT (authGMWIdealNetPort 2) (authGMWRealNetPort 2) ∧
    (authGMWSimWord 3 fun κ => 2 ^ κ).IsPPT (authGMWIdealNetPort 3) (authGMWRealNetPort 3) ∧
    (compSim (authGMWSimWord 1 fun κ => 2 ^ κ) (dummyAdversary 1 _ _)).IsPPT
      (authGMWIdealNetPort 1) (authGMWRealNetPort 1) ∧
    (compSim (authGMWSimWord 3 fun κ => 2 ^ κ) (dummyAdversary 3 _ _)).IsPPT
      (authGMWIdealNetPort 3) (authGMWRealNetPort 3) :=
  let hpow := Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow
  ⟨authGMWSimWord_isPPT 1 (.const 0),
    authGMWSimWord_isPPT 2 .unary_to_binary,
    authGMWSimWord_isPPT 3 hpow,
    isPPT_compSim_authGMWSimWord 1 hpow (steadyAdversaryAdmissible_dummy 1 (authGMWRealNetPort 1)),
    isPPT_compSim_authGMWSimWord 3 hpow (steadyAdversaryAdmissible_dummy 3 (authGMWRealNetPort 3))⟩

/-- `authGMWSimWordCertificate_step_le` on a concrete state-changing activation: the encoded state
after honest party `0`'s `initZero` step at `C = {2}` stays within the certified increment, for
every reply bound `b`. -/
private example (b : ℕ) :
    let C : Finset (Fin 3) := {2}
    let s := AuthGMWSimWordState.init 3 1 2 C
    let s' := AuthGMWSimWordState.simInitZeroWord C 0 s
    let q : AuthGMWRealQ 3 := .inr (.outer (.initZero 0))
    let codec := (authGMWSimWordCertificate 3
      (cap := fun κ => 2 ^ κ) Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow).codec 1 C
    s' ≠ s ∧ (codec.enc s').length ≤ (codec.enc s).length +
      AuthGMWSimWordState.simStepFactor 3 1 2 * (((authGMWRealNetPort 3).query q).length + 1) := by
  intro C s s' q codec
  refine ⟨fun h => ?_, (authGMWSimWordCertificate_step_le 3 _ 1 C b q s (.inr (.inl .ack), s')
    ?_).2⟩
  · exact absurd (congrArg (fun t => (t.st.party 0).wire.zeroCommitted) h) (by decide)
  · exact Set.mem_singleton_self ((.inr (.inl .ack), s') : AuthGMWRealR 3 × AuthGMWSimWordState 3)

/-- Error values and pointwise bounds for `cap κ = κ + 1`: `authGMWWordErr` is `0` at `n = 1` and
strictly between `0` and `1 / 2` at `n = 2, 3`, `κ = 10`. The advantage of any adversary is `0` for
`C = ∅` and `C = Finset.univ`, and below `1 / 10` at `n = 2`, `C = {0}`, `κ = 10`. -/
private example {Q R : Type}
    (A₀ : ExecAdversary 0 (AuthGMWInput 0) AuthGMWOutput (AuthGMWCompNetQ 0) (AuthGMWCompNetR 0)
      Q R)
    (Z₀ : Environment 0 (AuthGMWInput 0) AuthGMWOutput Q R)
    (A₂ : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWCompNetQ 2) (AuthGMWCompNetR 2)
      Q R)
    (Z₂ : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (A₃ : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWCompNetQ 3) (AuthGMWCompNetR 3)
      Q R)
    (Z₃ : Environment 3 (AuthGMWInput 3) AuthGMWOutput Q R) (κ : ℕ) (z : List Bool) :
    let cap : ℕ → ℕ := fun κ => κ + 1
    authGMWWordErr 1 cap κ = 0 ∧
    (0 < authGMWWordErr 2 cap 10 ∧ authGMWWordErr 2 cap 10 < 2⁻¹) ∧
    (0 < authGMWWordErr 3 cap 10 ∧ authGMWWordErr 3 cap 10 < 2⁻¹) ∧
    advantage (authGMWWordProtocol 0 cap) (fAuthGMWWord 0 cap).toProtocol A₀
      (compSim (authGMWSimWord 0 cap) A₀) ∅ Z₀ κ z = 0 ∧
    advantage (authGMWWordProtocol 3 cap) (fAuthGMWWord 3 cap).toProtocol A₃
      (compSim (authGMWSimWord 3 cap) A₃) ∅ Z₃ κ z = 0 ∧
    advantage (authGMWWordProtocol 3 cap) (fAuthGMWWord 3 cap).toProtocol A₃
      (compSim (authGMWSimWord 3 cap) A₃) Finset.univ Z₃ κ z = 0 ∧
    advantage (authGMWWordProtocol 2 cap) (fAuthGMWWord 2 cap).toProtocol A₂
      (compSim (authGMWSimWord 2 cap) A₂) {0} Z₂ 10 z < 10⁻¹ := by
  intro cap
  refine ⟨by simp [authGMWWordErr], by norm_num [authGMWWordErr, cap],
    by norm_num [authGMWWordErr, cap], le_antisymm ?_ zero_le, le_antisymm ?_ zero_le,
    le_antisymm ?_ zero_le, ?_⟩
  · simpa using advantage_authGMWWord_compSim_le 0 cap A₀ ∅ Z₀ κ z
  · simpa using advantage_authGMWWord_compSim_le 3 cap A₃ ∅ Z₃ κ z
  · simpa using advantage_authGMWWord_compSim_le 3 cap A₃ Finset.univ Z₃ κ z
  · refine (advantage_authGMWWord_compSim_le 2 cap A₂ {0} Z₂ 10 z).trans_lt ?_
    norm_num [cap]

/-- Emulation steps over an arbitrary control port. The concrete step needs no polynomial bound on
the capacity (`cap κ = 2 ^ κ`), and covers `n = 1`; the asymptotic steps are instantiated at
`cap κ = κ + 1` for `n = 2, 3`, against both the word-state and the abstract functionality. -/
private example {Q R : Type} (control : WordPort Q R) :
    let cap : ℕ → ℕ := fun κ => κ + 1
    Computational.ConcreteEmulates
      (authGMWWordRuntimeSource 1 control) (authGMWWordRuntimeTarget 1 control)
      (authGMWWordProtocol 1 cap) (fAuthGMWWord 1 cap).toProtocol (fun _ b => b)
      (fun κ _ => authGMWWordErr 1 cap κ) ∧
    Computational.ConcreteEmulates
      (authGMWWordRuntimeSource 3 control) (authGMWWordRuntimeTarget 3 control)
      (authGMWWordProtocol 3 fun κ => 2 ^ κ) (fAuthGMWWord 3 fun κ => 2 ^ κ).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr 3 (fun κ => 2 ^ κ) κ) ∧
    Computational.EmulatesOn (authGMWPartyPort 2) control
      (authGMWWordSource 2 control) (authGMWWordTarget 2 Q R)
      (authGMWWordProtocol 2 cap) (fAuthGMWWord 2 cap).toProtocol ∧
    Computational.EmulatesOn (authGMWPartyPort 2) control
      (authGMWWordSource 2 control) (authGMWWordTarget 2 Q R)
      (authGMWWordProtocol 2 cap) (fAuthGMW 2 cap).toProtocol ∧
    Computational.EmulatesOn (authGMWPartyPort 3) control
      (authGMWWordSource 3 control) (authGMWWordTarget 3 Q R)
      (authGMWWordProtocol 3 cap) (fAuthGMWWord 3 cap).toProtocol ∧
    Computational.EmulatesOn (authGMWPartyPort 3) control
      (authGMWWordSource 3 control) (authGMWWordTarget 3 Q R)
      (authGMWWordProtocol 3 cap) (fAuthGMW 3 cap).toProtocol := by
  intro cap
  have hcap : Turing.MultiTapeTM.ComputableInPolyTime cap Turing.MultiTapeTM.encUnary
      Cslib.Encoding.encNat := by realize_ppt
  have hpoly : PolynomiallyBounded cap := by fun_prop
  exact ⟨authGMWWord_concreteEmulates_of_syncBarrier 1 hcap control,
    authGMWWord_concreteEmulates_of_syncBarrier 3
      Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow control,
    authGMWWord_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier 2 hcap hpoly control,
    authGMWWord_emulatesOn_admissible_of_syncBarrier 2 hcap hpoly control,
    authGMWWord_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier 3 hcap hpoly control,
    authGMWWord_emulatesOn_admissible_of_syncBarrier 3 hcap hpoly control⟩

/-- The premises are jointly satisfiable at `n = 3`, `cap κ = κ + 1`, for every corruption set: with
the dummy adversary, an environment reading its auxiliary input, and the sampler `1 ^ κ`, both
protocols are strict PPT, both witnesses give computational closeness, and some polynomial
`RuntimeBudget` schedule passes the source tester and yields the concrete bound at every `κ`. -/
private example (C : Finset (Fin 3)) :
    let cap : ℕ → ℕ := fun κ => κ + 1
    let D := dummyAdversary 3 (AuthGMWRealQ 3) (AuthGMWRealR 3)
    let Z : Environment 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWRealQ 3) (AuthGMWRealR 3) :=
      fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun κ => pure (Turing.MultiTapeTM.encUnary κ)
    (authGMWWordProtocol 3 cap).IsPPT (authGMWPartyPort 3) (authGMWCompNetPort 3) ∧
    (fAuthGMWWord 3 cap).IsPPT (authGMWPartyPort 3) (authGMWBackPort 3) ∧
    Computational.Close (exec (authGMWWordProtocol 3 cap) D C Z)
      (exec (fAuthGMWWord 3 cap).toProtocol (authGMWSimWord 3 cap) C Z) ∧
    Computational.Close (exec (authGMWWordProtocol 3 cap) D C Z)
      (exec (fAuthGMWWord 3 cap).toProtocol (compSim (authGMWSimWord 3 cap) D) C Z) ∧
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ κ, (authGMWWordRuntimeSource 3 (authGMWRealNetPort 3)).tester κ (budget κ) D C Z draw ∧
        Cslib.Crypto.Game.advantage
          (Computational.sampled (exec (authGMWWordProtocol 3 cap) D C Z) draw κ)
          (Computational.sampled (exec (fAuthGMWWord 3 cap).toProtocol
            (compSim (authGMWSimWord 3 cap) D) C Z) draw κ) ≤ authGMWWordErr 3 cap κ := by
  intro cap D Z draw
  have hcap : Turing.MultiTapeTM.ComputableInPolyTime cap Turing.MultiTapeTM.encUnary
      Cslib.Encoding.encNat := by realize_ppt
  have hpoly : PolynomiallyBounded cap := by fun_prop
  have hZ : Z.IsPPT (authGMWPartyPort 3) (authGMWRealNetPort 3) := by
    have hhead : Turing.MultiTapeTM.ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
        encEnvParam Cslib.Encoding.encBool := by realize_ppt
    exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hdraw : IsPPTOn Turing.MultiTapeTM.encUnary Cslib.Encoding.encBits draw :=
    (Turing.MultiTapeTM.ComputableInPolyTime.of_eq fun _ => rfl :
      Turing.MultiTapeTM.ComputableInPolyTime (fun κ => Turing.MultiTapeTM.encUnary κ)
        Turing.MultiTapeTM.encUnary Cslib.Encoding.encBits).isPPTOn
  obtain ⟨budget, hbudget, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have hD := authGMWWordSource_eligible_dummy 3
  have hconcrete := authGMWWord_concreteWitness_of_syncBarrier 3 hcap (authGMWRealNetPort 3) hD
  exact ⟨authGMWWordProtocol_isPPT 3 hcap, fAuthGMWWord_isPPT 3 hcap,
    (authGMWWordDummyWitness_of_syncBarrier 3 hcap hpoly).close C Z ⟨hZ, trivial⟩,
    (authGMWWordWitness_of_syncBarrier 3 hcap hpoly _ hD).close C Z ⟨hZ, trivial⟩,
    budget, hbudget, fun κ =>
      have ht := ⟨trivial, Nat.zero_le _, hrun κ⟩
      ⟨ht, hconcrete.bound κ (budget κ) C Z draw ht⟩⟩

section AuthGMWExecCut

open Turing.MultiTapeTM Cslib.Encoding

/-- Interactive environment that inputs its auxiliary bit through honest party `2` on wire `κ`,
inputs a bit for corrupt party `0` on the same wire through the adversary, and polls that wire. -/
private def wirePollEnv :
    Environment 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWRealQ 3) (AuthGMWRealR 3) := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _)
    (.inl ((2 : Fin 3), .commitInput κ 2 (z.headD false)))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _)
    (.inr (.inl ((0 : Fin 3), .commitInput κ 0 true)))
  let o ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inl ((2 : Fin 3), .queryWire κ))
  pure (o.isSome || z.headD false)

private theorem computable_commitInput_query {α : Type} {enc : α ↪ List Bool} {w : α → ℕ}
    {b : α → Bool} (hw : ComputableInPolyTime w enc encNat)
    (hb : ComputableInPolyTime b enc encBool) (i owner : Fin 3) :
    ComputableInPolyTime (fun a => (authGMWPartyPort 3).query (i, .commitInput (w a) owner (b a)))
      enc encBits :=
  have hq : ComputableInPolyTime (fun a => AuthGMWInput.commitInput (w a) owner (b a)) enc
      (authGMWInputPort 3).query :=
    ((ComputableInPolyTime.sumInl _ _).comp
      (hw.prod ((ComputableInPolyTime.const owner).prod hb))).of_enc_eq fun _ =>
        authGMWInputPort_query_apply 3 _
  ((ComputableInPolyTime.const i).prod hq).encoding_comp

private theorem computable_queryWire_query {α : Type} {enc : α ↪ List Bool} {w : α → ℕ}
    (hw : ComputableInPolyTime w enc encNat) (i : Fin 3) :
    ComputableInPolyTime (fun a => (authGMWPartyPort 3).query (i, .queryWire (w a)))
      enc encBits :=
  have hq : ComputableInPolyTime (fun a => (AuthGMWInput.queryWire (w a) : AuthGMWInput 3)) enc
      (authGMWInputPort 3).query :=
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.sumInr _ _).comp
        ((ComputableInPolyTime.sumInl _ _).comp hw)))).of_enc_eq fun _ =>
          authGMWInputPort_query_apply 3 _
  ((ComputableInPolyTime.const i).prod hq).encoding_comp

private theorem wirePollEnv_isPPT :
    wirePollEnv.IsPPT (authGMWPartyPort 3) (authGMWRealNetPort 3) := by
  let iE := WordInterface.exec (authGMWPartyPort 3) (authGMWRealNetPort 3)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hw : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encNat := by
    realize_ppt
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_commitInput_query hw hb 2 2) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (ComputableInPolyTime.bitsCons (.const false)
      (computable_commitInput_query hw (.const true) 0 0)) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_queryWire_query hw 2) hlim
  have _ := (authGMWPartyPort 3).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((authGMWPartyPort 3).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.bind_with
    (second := fun e u => pure (((authGMWPartyPort 3).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [wirePollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem wirePollEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort 3) (authGMWRealNetPort 3)).requestCost
        (wirePollEnv κ z) (B (κ, z)) := by
  have hw : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) (encProd encUnary encBits) encNat :=
    by realize_ppt
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have _ := computable_commitInput_query hw hb 2 2
  have _ := computable_commitInput_query hw (.const true) 0 0
  have _ := computable_queryWire_query hw 2
  exact ⟨fun p =>
      ((authGMWPartyPort 3).query ((2 : Fin 3), .commitInput p.1 2 (p.2.headD false))).length + 1 +
      ((((authGMWPartyPort 3).query ((0 : Fin 3), .commitInput p.1 0 true)).length + 1 + 1) +
      ((((authGMWPartyPort 3).query ((2 : Fin 3), .queryWire p.1)).length + 1) + 0)),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Positive check at `n = 3`, `cap κ = κ + 2`, dishonest majority `C = {0, 1}`: the dummy adversary
and `wirePollEnv` are admitted by `authGMWExecCutSource`, the dummy and composed simulators satisfy
the execution-capped target, both untruncated executions (and the dummy-simulator one) have
strict-PPT output laws, and the sampled advantage for the growing sampler `1 ^ κ` is negligible and
pointwise at most `(κ + 2) * (2 * (κ + 5)) * 2⁻¹ ^ (κ + 1)`. -/
private example :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let D := dummyAdversary 3 (AuthGMWRealQ 3) (AuthGMWRealR 3)
    let C : Finset (Fin 3) := {0, 1}
    let port := authGMWRealNetPort 3
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (authGMWExecCutSource 3 port).Eligible port D ∧
    (authGMWExecCutSource 3 port).Tests (authGMWPartyPort 3) port D C wirePollEnv ∧
    (authGMWExecCutTarget 3 cap port).Tests (authGMWPartyPort 3) port (authGMWSimWord 3 cap) C
      wirePollEnv ∧
    (authGMWExecCutTarget 3 cap port).Tests (authGMWPartyPort 3) port
      (compSim (authGMWSimWord 3 cap) D) C wirePollEnv ∧
    IsPPT encBool (fun κ z => exec (fAuthGMWWord 3 cap).toProtocol (authGMWSimWord 3 cap) C
      wirePollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (fAuthGMWWord 3 cap).toProtocol
      (compSim (authGMWSimWord 3 cap) D) C wirePollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (authGMWWordProtocol 3 cap) D C wirePollEnv κ z) ∧
    Cslib.Crypto.Negligible (fun κ => Cslib.Crypto.Game.advantage
      (Computational.sampled (exec (authGMWWordProtocol 3 cap) D C wirePollEnv) draw κ)
      (Computational.sampled (exec (fAuthGMWWord 3 cap).toProtocol (authGMWSimWord 3 cap) C
        wirePollEnv) draw κ)) ∧
    ∀ κ, advantage (authGMWWordProtocol 3 cap) (fAuthGMWWord 3 cap).toProtocol D
      (compSim (authGMWSimWord 3 cap) D) C wirePollEnv κ (encUnary κ) ≤
        ((κ + 2 : ℕ) : ℝ≥0) * ((2 * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  intro cap D C port draw
  have hcap : ComputableInPolyTime cap encUnary encNat := by realize_ppt
  have hpoly : PolynomiallyBounded cap := by fun_prop
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  have hD : (authGMWExecCutSource 3 port).Eligible port D := authGMWWordSource_eligible_dummy 3
  have hZ : (authGMWExecCutSource 3 port).Tests (authGMWPartyPort 3) port D C wirePollEnv :=
    ⟨wirePollEnv_isPPT, wirePollEnv_cost⟩
  have hdummy := authGMWWord_execCut_dummy_witness_of_syncBarrier 3 hcap hpoly
  exact ⟨hD, hZ, hdummy.carry C wirePollEnv hZ,
    (authGMWWord_execCut_admissible_witness_of_syncBarrier 3 hcap hpoly port hD).carry C
      wirePollEnv hZ,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2)
      (WordPort.computable_partyIndex (authGMWInputPort 3))
      (fAuthGMWWord_isPPT 3 hcap).toProtocol hZ,
    isPPT_ideal_exec_authGMWWord_execCut 3 hcap port hD C hZ,
    isPPT_real_exec_authGMWWord_execCut 3 hcap port hD C hZ,
    hdummy.close C wirePollEnv hZ draw hdraw,
    fun κ => advantage_authGMWWord_compSim_le 3 cap D C wirePollEnv κ (encUnary κ)⟩

/-- Emulation into the execution-capped target over an arbitrary control port at the boundary
`n = 1` (no pairwise sessions) and at `n = 3`, for the capacity `cap κ = κ + 2`. -/
private example {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 1) control (authGMWExecCutSource 1 control)
      (authGMWExecCutTarget 1 (fun κ => κ + 2) control)
      (authGMWWordProtocol 1 fun κ => κ + 2) (fAuthGMWWord 1 fun κ => κ + 2).toProtocol ∧
    Computational.EmulatesOn (authGMWPartyPort 3) control (authGMWExecCutSource 3 control)
      (authGMWExecCutTarget 3 (fun κ => κ + 2) control)
      (authGMWWordProtocol 3 fun κ => κ + 2) (fAuthGMWWord 3 fun κ => κ + 2).toProtocol :=
  have hcap : ComputableInPolyTime (fun κ => κ + 2) encUnary encNat := by realize_ppt
  have hpoly : PolynomiallyBounded fun κ => κ + 2 := by fun_prop
  ⟨authGMWWord_emulatesOn_execCut_admissible_of_syncBarrier 1 hcap hpoly control,
    authGMWWord_emulatesOn_execCut_admissible_of_syncBarrier 3 hcap hpoly control⟩

/-! #### Separation from the uncapped target (#10521) -/

private def bitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

/-- Stateless adversary that never uses the network and answers a control word `w` by `w ++ w`. -/
private def doublingAdv {NQ NR : Type} :
    Adversary 3 (List Bool) (List Bool) NQ NR := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem doublingAdv_isPPT {NQ NR : Type} (net : WordPort NQ NR) :
    (doublingAdv (NQ := NQ) (NR := NR)).IsPPT net bitsPort := by
  let EArg := encHandlerCall (encPPTParam 3) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 3 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hreq).prod
      (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
        fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem doublingAdv_steady {NQ NR : Type} (net : WordPort NQ NR) :
    SteadyAdversaryAdmissible net bitsPort (doublingAdv (NQ := NQ) (NR := NR)) where
  steady := by
    obtain ⟨a⟩ := doublingAdv_isPPT net
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Environment that feeds each control reply back as the next control request for `κ + 1`
rounds, starting from a one-bit word. -/
private def feedbackEnv {In Out : Type} :
    Environment 3 In Out (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec 3 In Out (List Bool) (List Bool)) (.inr w))
    [true]
  pure true

private theorem feedbackEnv_isPPT {In Out : Type} (party : WordPort (Fin 3 × In) (Option Out)) :
    (feedbackEnv (In := In) (Out := Out)).IsPPT party bitsPort := by
  let iE := WordInterface.exec party bitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool =>
      List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (count := fun e => e.secParam + 1)
    (by fun_prop) (ComputableInPolyTime.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun e _ next hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [feedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

/-- `k` feedback rounds against a machine that doubles every control word need a reply cap of at
least `2 ^ k` times the length of the initial word. -/
private theorem two_pow_mul_le_of_repliesFitOn {In Out ιI : Type} {I : ιI → Type}
    {iI : WordInterface I} {party : WordPort (Fin 3 × In) (Option Out)}
    {M : Machine I (execSpec 3 In Out (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp (execSpec 3 In Out (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec party bitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 3 In Out (List Bool) (List Bool)) (.inr u)) w >>= cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec 3 In Out
      (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

/-- No simulator that answers every control word `w` by `w ++ w` satisfies
`Computational.AdversaryCap` with `feedbackEnv`. -/
private theorem not_adversaryCap_feedbackEnv {In Out NQ NR : Type}
    {party : WordPort (Fin 3 × In) (Option Out)} {net : WordPort NQ NR}
    {S : Adversary 3 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 3))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap party net bitsPort S C feedbackEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ C).init.eval.support_nonempty
  have h := two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ C)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/-- Separation (#10521) at `n = 3`, `cap κ = κ + 2`, `C = {0, 1}`: for the
`SteadyAdversaryAdmissible` adversary `doublingAdv`, the uncapped emulation theorem supplies the
simulator `compSim (authGMWSimWord 3 cap) doublingAdv`, and both uncapped profiles admit
`feedbackEnv`. The execution-capped target rejects that simulator with `feedbackEnv`, so
`authGMWExecCutSource` must reject `feedbackEnv` although it accepts `doublingAdv`. -/
private example :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let C : Finset (Fin 3) := {0, 1}
    let A : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWCompNetQ 3) (AuthGMWCompNetR 3)
      (List Bool) (List Bool) := doublingAdv
    let S := compSim (authGMWSimWord 3 cap) A
    (authGMWExecCutSource 3 bitsPort).Eligible bitsPort A ∧
    (authGMWWordSource 3 bitsPort).Tests (authGMWPartyPort 3) bitsPort A C feedbackEnv ∧
    Computational.Witness (authGMWPartyPort 3) bitsPort (authGMWWordSource 3 bitsPort)
      (authGMWWordTarget 3 (List Bool) (List Bool))
      (authGMWWordProtocol 3 cap) (fAuthGMWWord 3 cap).toProtocol A S ∧
    (authGMWWordTarget 3 (List Bool) (List Bool)).Tests (authGMWPartyPort 3) bitsPort S C
      feedbackEnv ∧
    ¬ (authGMWExecCutTarget 3 cap bitsPort).Tests (authGMWPartyPort 3) bitsPort S C feedbackEnv ∧
    ¬ (authGMWExecCutSource 3 bitsPort).Tests (authGMWPartyPort 3) bitsPort A C feedbackEnv := by
  intro cap C A S
  have hcap : ComputableInPolyTime cap encUnary encNat := by realize_ppt
  have hpoly : PolynomiallyBounded cap := by fun_prop
  have hA : (authGMWExecCutSource 3 bitsPort).Eligible bitsPort A :=
    ⟨doublingAdv_isPPT _, doublingAdv_steady _⟩
  have hfb := feedbackEnv_isPPT (authGMWPartyPort 3)
  have hrej : ¬ (authGMWExecCutTarget 3 cap bitsPort).Tests (authGMWPartyPort 3) bitsPort S C
      feedbackEnv := fun h =>
    not_adversaryCap_feedbackEnv C (fun κ w s => ⟨s, by
      simp only [S, A, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩)
      ((tests_authGMWExecCutTarget_iff 3 cap bitsPort S C feedbackEnv).mp h).2
  exact ⟨hA, ⟨hfb, trivial⟩,
    authGMWWordWitness_of_syncBarrier 3 hcap hpoly bitsPort hA,
    ⟨hfb, trivial⟩, hrej,
    fun h => hrej
      ((authGMWWord_execCut_admissible_witness_of_syncBarrier 3 hcap hpoly bitsPort hA).carry C
        feedbackEnv h)⟩

end AuthGMWExecCut

section MaliciousGMWWordRealize

open Cslib.Crypto.Protocols

/-- Closed three-party, one-bit-per-party Boolean circuit with one `and` gate and one `or` gate. -/
private def threePartyAndOrCircuit :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (3 * 1) (3 * 1) :=
  { size := 2
    program :=
      .gate
        (.gate .empty ⟨.and, fun | 0 => .input 0 | 1 => .input 1⟩)
        ⟨.or, fun | 0 => .gate 0 | 1 => .input 2⟩
    outputs := fun | 0 => .gate 0 | 1 => .gate 1 | 2 => .input 2 }

/-- Closed two-party, one-bit-per-party Boolean `and` circuit. -/
private def twoPartyAndCircuit :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (2 * 1) (2 * 1) :=
  { size := 1
    program := .gate .empty ⟨.and, fun | 0 => .input 0 | 1 => .input 1⟩
    outputs := fun _ => .gate 0 }

/-- Closed zero-gate identity circuit for `n` parties with one-bit inputs and outputs. -/
private def idBitCircuit (n : ℕ) :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (n * 1) (n * 1) :=
  { size := 0, program := .empty, outputs := fun i => .input i }

/-- Closed-circuit capacity, numeric error values, and pointwise advantage bounds for
`maliciousGMWWordProtocol`: `gmwCapVal` evaluates to `17` on `threePartyAndOrCircuit`,
`authGMWWordErr` is `0` at `n = 1` and strictly between `0` and `1 / 2` at `n = 2, κ = 10` and
`n = 3, κ = 12`, and the advantage vanishes at `n = 0`, `Cset = ∅`, and `Cset = Finset.univ` and
lies below `1 / 10` at `n = 3, Cset = {0, 2}, κ = 12` for both dummy and arbitrary adversaries. -/
private example {Q R : Type}
    (A₀ : ExecAdversary 0 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWRealQ 0) (Unit ⊕ AuthGMWRealR 0) Q R)
    (Z₀ : Environment 0 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (A₃ : ExecAdversary 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWRealQ 3) (Unit ⊕ AuthGMWRealR 3) Q R)
    (Z₃ : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (ZD : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (RoutedNetQ 3 (SFEInput (BitString 1)) (Unit ⊕ AuthGMWRealQ 3))
      (RoutedNetR (SFEOutput (BitString 1)) (Unit ⊕ AuthGMWRealR 3)))
    (κ : ℕ) (z : List Bool) :
    let C₃ := threePartyAndOrCircuit
    let S₀ := compSim (maliciousGMWAuthSim 0 1 1 (idBitCircuit 0))
      (compSim (hybridSim (authGMWSimWord 0 (gmwCap 0 1 1 (idBitCircuit 0)))) A₀)
    let S₃ := compSim (maliciousGMWAuthSim 3 1 1 C₃)
      (compSim (hybridSim (authGMWSimWord 3 (gmwCap 3 1 1 C₃))) A₃)
    gmwCapVal 3 1 1 C₃ = 17 ∧
    authGMWWordErr 1 (gmwCap 1 1 1 (idBitCircuit 1)) κ = 0 ∧
    (0 < authGMWWordErr 2 (gmwCap 2 1 1 twoPartyAndCircuit) 10 ∧
      authGMWWordErr 2 (gmwCap 2 1 1 twoPartyAndCircuit) 10 < 2⁻¹) ∧
    (0 < authGMWWordErr 3 (gmwCap 3 1 1 C₃) 12 ∧
      authGMWWordErr 3 (gmwCap 3 1 1 C₃) 12 < 2⁻¹) ∧
    advantage (maliciousGMWWordProtocol 0 1 1 (idBitCircuit 0))
      (fsfe (MPC.circuitFunctionality 0 1 1 (idBitCircuit 0))).toProtocol A₀ S₀ ∅ Z₀ κ z = 0 ∧
    advantage (maliciousGMWWordProtocol 3 1 1 C₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol A₃ S₃ ∅ Z₃ κ z = 0 ∧
    advantage (maliciousGMWWordProtocol 3 1 1 C₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol A₃ S₃ Finset.univ Z₃ κ z = 0 ∧
    advantage (maliciousGMWWordProtocol 3 1 1 C₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol
      (dummyAdversary 3 _ _) (maliciousGMWWordDummySim 3 1 1 C₃) {0, 2} ZD 12 z < 10⁻¹ ∧
    advantage (maliciousGMWWordProtocol 3 1 1 C₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol A₃ S₃ {0, 2} Z₃ 12 z < 10⁻¹ := by
  intro C₃ S₀ S₃
  have hcap2 : gmwCapVal 2 1 1 twoPartyAndCircuit = 11 := by
    rw [gmwCapVal_eq, gmwOutBase_eq]
    rfl
  have hcap3 : gmwCapVal 3 1 1 C₃ = 17 := by
    rw [gmwCapVal_eq, gmwOutBase_eq]
    rfl
  refine ⟨hcap3, by simp [authGMWWordErr], by norm_num [authGMWWordErr, gmwCap, hcap2],
    by norm_num [authGMWWordErr, gmwCap, hcap3], le_antisymm ?_ zero_le, le_antisymm ?_ zero_le,
    le_antisymm ?_ zero_le, ?_, ?_⟩
  · exact (advantage_maliciousGMWWord_compSim_le 0 1 1 (idBitCircuit 0) A₀ ∅ Z₀ κ z).trans_eq
      (by simp)
  · exact (advantage_maliciousGMWWord_compSim_le 3 1 1 C₃ A₃ ∅ Z₃ κ z).trans_eq (by simp)
  · exact (advantage_maliciousGMWWord_compSim_le 3 1 1 C₃ A₃ Finset.univ Z₃ κ z).trans_eq (by simp)
  · refine (advantage_maliciousGMWWord_dummy_le 3 1 1 C₃ {0, 2} ZD 12 z).trans_lt ?_
    norm_num [hcap3]
  · refine (advantage_maliciousGMWWord_compSim_le 3 1 1 C₃ A₃ {0, 2} Z₃ 12 z).trans_lt ?_
    norm_num [hcap3]

/-- Fixed-instance endpoint and dummy-simulator strict-PPT certificates
(`maliciousGMWWordProtocol_isPPT_of_fixedFinite`, `fsfe_circuitFunctionality_isPPT_of_fixedFinite`,
and `maliciousGMWWordDummySim_isPPT_of_fixedFinite`, the last via
`isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite`) and concrete and asymptotic emulation steps for
`maliciousGMWWordProtocol` on closed circuits at `n = 1, 2, 3` over an arbitrary control port. -/
private example {Q R : Type} (control : WordPort Q R) :
    let C₁ := idBitCircuit 1
    let C₂ := twoPartyAndCircuit
    let C₃ := threePartyAndOrCircuit
    Computational.ConcreteEmulates (maliciousGMWWordRuntimeSource 1 1 1 control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 1 1 1) control
        (maliciousGMWAuthTarget 1 1 1 Q R) (fun _ => 0))
      (maliciousGMWWordProtocol 1 1 1 C₁)
      (fsfe (MPC.circuitFunctionality 1 1 1 C₁)).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr 1 (gmwCap 1 1 1 C₁) κ) ∧
    Computational.EmulatesOn (sfePartyPort 1 1 1) control
      (maliciousGMWWordSource 1 1 1 control) (maliciousGMWAuthTarget 1 1 1 Q R)
      (maliciousGMWWordProtocol 1 1 1 C₁)
      (fsfe (MPC.circuitFunctionality 1 1 1 C₁)).toProtocol ∧
    Computational.EmulatesOn (sfePartyPort 2 1 1) control
      (maliciousGMWWordSource 2 1 1 control) (maliciousGMWAuthTarget 2 1 1 Q R)
      (maliciousGMWWordProtocol 2 1 1 C₂)
      (fsfe (MPC.circuitFunctionality 2 1 1 C₂)).toProtocol ∧
    (maliciousGMWWordProtocol 3 1 1 C₃).IsPPT (sfePartyPort 3 1 1) (maliciousGMWWordNetPort 3) ∧
    (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).IsPPT (sfePartyPort 3 1 1) (sfeBackPort 3) ∧
    (maliciousGMWWordDummySim 3 1 1 C₃).IsPPT
      (gmwAuthIdealNetPort 3 1 1) (maliciousGMWWordRealNetPort 3 1 1) ∧
    Computational.ConcreteEmulates (maliciousGMWWordRuntimeSource 3 1 1 control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 3 1 1) control
        (maliciousGMWAuthTarget 3 1 1 Q R) (fun _ => 0))
      (maliciousGMWWordProtocol 3 1 1 C₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr 3 (gmwCap 3 1 1 C₃) κ) ∧
    Computational.EmulatesOn (sfePartyPort 3 1 1) control
      (maliciousGMWWordSource 3 1 1 control) (maliciousGMWAuthTarget 3 1 1 Q R)
      (maliciousGMWWordProtocol 3 1 1 C₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol :=
  ⟨maliciousGMWWord_concreteEmulates_of_syncBarrier 1 1 1 _ control,
    maliciousGMWWord_emulatesOn_admissible_of_syncBarrier 1 1 1 _ control,
    maliciousGMWWord_emulatesOn_admissible_of_syncBarrier 2 1 1 _ control,
    maliciousGMWWordProtocol_isPPT_of_fixedFinite 3 1 1 _,
    fsfe_circuitFunctionality_isPPT_of_fixedFinite 3 1 1 _,
    maliciousGMWWordDummySim_isPPT_of_fixedFinite 3 1 1 _,
    maliciousGMWWord_concreteEmulates_of_syncBarrier 3 1 1 _ control,
    maliciousGMWWord_emulatesOn_admissible_of_syncBarrier 3 1 1 _ control⟩

/-- Scaling non-vacuity witness at `n = 3` on `threePartyAndOrCircuit` for every static corruption
set: with the dummy adversary, an auxiliary-input-reading environment, and the sampler `1 ^ κ`, the
composed simulator satisfies fixed-instance strict PPT
(`isPPT_compSim_maliciousGMWWordSim_of_fixedFinite`, via
`isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite`), both witnesses give computational closeness,
and a polynomial `RuntimeBudget` schedule satisfies the source tester at every `κ` with sampled
advantage bounded by `authGMWWordErr` (and strictly below `1 / 2` at `κ = 12`). -/
private example (Cset : Finset (Fin 3)) :
    let C₃ := threePartyAndOrCircuit
    let port := maliciousGMWWordRealNetPort 3 1 1
    let D : ExecAdversary 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWRealQ 3) (Unit ⊕ AuthGMWRealR 3) _ _ := dummyAdversary 3 _ _
    let S := compSim (maliciousGMWAuthSim 3 1 1 C₃)
      (compSim (hybridSim (authGMWSimWord 3 (gmwCap 3 1 1 C₃))) D)
    let Z : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (RoutedNetQ 3 (SFEInput (BitString 1)) (Unit ⊕ AuthGMWRealQ 3))
        (RoutedNetR (SFEOutput (BitString 1)) (Unit ⊕ AuthGMWRealR 3)) :=
      fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun κ => pure (Turing.MultiTapeTM.encUnary κ)
    (maliciousGMWWordSource 3 1 1 port).Eligible port D ∧
    S.IsPPT (gmwAuthIdealNetPort 3 1 1) port ∧
    Computational.Close (exec (maliciousGMWWordProtocol 3 1 1 C₃) D Cset Z)
      (exec (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol
        (maliciousGMWWordDummySim 3 1 1 C₃) Cset Z) ∧
    Computational.Close (exec (maliciousGMWWordProtocol 3 1 1 C₃) D Cset Z)
      (exec (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol S Cset Z) ∧
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, (maliciousGMWWordRuntimeSource 3 1 1 port).tester κ (budget κ) D Cset Z draw ∧
        Cslib.Crypto.Game.advantage
          (Computational.sampled (exec (maliciousGMWWordProtocol 3 1 1 C₃) D Cset Z) draw κ)
          (Computational.sampled
            (exec (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol S Cset Z) draw κ) ≤
          authGMWWordErr 3 (gmwCap 3 1 1 C₃) κ) ∧
      Cslib.Crypto.Game.advantage
        (Computational.sampled (exec (maliciousGMWWordProtocol 3 1 1 C₃) D Cset Z) draw 12)
        (Computational.sampled
          (exec (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol S Cset Z) draw 12) < 2⁻¹ := by
  intro C₃ port D S Z draw
  have hD := maliciousGMWWordSource_eligible_dummy 3 1 1
  have hZ : Z.IsPPT (sfePartyPort 3 1 1) port := by
    have hhead : Turing.MultiTapeTM.ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
        encEnvParam Cslib.Encoding.encBool := by realize_ppt
    exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hdraw : IsPPTOn Turing.MultiTapeTM.encUnary Cslib.Encoding.encBits draw :=
    (Turing.MultiTapeTM.ComputableInPolyTime.of_eq fun _ => rfl :
      Turing.MultiTapeTM.ComputableInPolyTime (fun κ => Turing.MultiTapeTM.encUnary κ)
        Turing.MultiTapeTM.encUnary Cslib.Encoding.encBits).isPPTOn
  obtain ⟨budget, hbudget, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have hconcrete := maliciousGMWWord_concreteWitness_of_syncBarrier 3 1 1 C₃ port hD
  have hcap3 : gmwCapVal 3 1 1 C₃ = 17 := by
    rw [gmwCapVal_eq, gmwOutBase_eq]
    rfl
  refine ⟨hD, isPPT_compSim_maliciousGMWWordSim_of_fixedFinite 3 1 1 C₃ hD.2,
    (maliciousGMWWordDummyWitness_of_syncBarrier 3 1 1 C₃).close Cset Z ⟨hZ, trivial⟩,
    (maliciousGMWWordWitness_of_syncBarrier 3 1 1 C₃ port hD).close Cset Z ⟨hZ, trivial⟩,
    budget, hbudget, fun κ => ?_, ?_⟩
  · exact ⟨⟨trivial, Nat.zero_le _, hrun κ⟩,
      hconcrete.bound κ (budget κ) Cset Z draw ⟨trivial, Nat.zero_le _, hrun κ⟩⟩
  · refine (hconcrete.bound 12 (budget 12) Cset Z draw ⟨trivial, Nat.zero_le _, hrun 12⟩).trans_lt
      ?_
    norm_num [authGMWWordErr, gmwCap, hcap3]

/-- Boundary check: `maliciousGMWWordRuntimeSource` rejects the degenerate zero-state
`RuntimeBudget` for every adversary, corruption set, environment, and sampler. -/
private example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWRealQ 3) (Unit ⊕ AuthGMWRealR 3) Q R) (Cset : Finset (Fin 3))
    (Z : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (draw : Computational.Sampler) :
    ¬ (maliciousGMWWordRuntimeSource 3 1 1 control).tester 0
      ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ A Cset Z draw :=
  fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun

end MaliciousGMWWordRealize

section MaliciousGMWWordOfHCom2

open Cslib.Crypto.Protocols

/-- Numeric error bounds, `PolynomiallyBounded` / `Negligible` witnesses, and pointwise advantage
bounds for `maliciousGMWWordProtocolOfHCom2` across `n = 0, 1, 2, 3`, including `n = 2` (`{0}`),
`n = 3` dishonest-majority `{0, 1}`, and the `∅` / `Finset.univ` boundaries (where the `AuthGMW`
term vanishes while the `Cset`-independent `MultiHCom` term remains positive for `n ≥ 1`). -/
private example {Q R : Type}
    (A₀ : ExecAdversary 0 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWOfHCom2RealQ 0) (Unit ⊕ AuthGMWOfHCom2RealR 0) Q R)
    (Z₀ : Environment 0 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (A₂ : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWOfHCom2RealQ 2) (Unit ⊕ AuthGMWOfHCom2RealR 2) Q R)
    (Z₂ : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (A₃ : ExecAdversary 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWOfHCom2RealQ 3) (Unit ⊕ AuthGMWOfHCom2RealR 3) Q R)
    (Z₃ : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (ZD₃ : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (RoutedNetQ 3 (SFEInput (BitString 1)) (Unit ⊕ AuthGMWOfHCom2RealQ 3))
      (RoutedNetR (SFEOutput (BitString 1)) (Unit ⊕ AuthGMWOfHCom2RealR 3)))
    (κ : ℕ) (z : List Bool) :
    let C₂ := twoPartyAndCircuit
    let C₃ := threePartyAndOrCircuit
    let mhErr₃ :=
      ((3 * authGMWMultiCap 3 (gmwCap 3 1 1 C₃) κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)
    maliciousGMWWordOfHCom2Err 0 1 1 (idBitCircuit 0) κ = 0 ∧
    0 < maliciousGMWWordOfHCom2Err 1 1 1 (idBitCircuit 1) κ ∧
    (0 < maliciousGMWWordOfHCom2Err 2 1 1 C₂ 20 ∧
      maliciousGMWWordOfHCom2Err 2 1 1 C₂ 20 < 10⁻¹) ∧
    (0 < maliciousGMWWordOfHCom2Err 3 1 1 C₃ 20 ∧
      maliciousGMWWordOfHCom2Err 3 1 1 C₃ 20 < 10⁻¹) ∧
    PolynomiallyBounded (authGMWMultiCap 3 (gmwCap 3 1 1 C₃)) ∧
    Crypto.Negligible (maliciousGMWWordOfHCom2Err 3 1 1 C₃) ∧
    Crypto.Negligible (fun k =>
      ((3 * authGMWMultiCap 3 (fun j => j + 1) k : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (k + 1)) ∧
    advantage (maliciousGMWWordProtocolOfHCom2 0 1 1 (idBitCircuit 0))
      (fsfe (MPC.circuitFunctionality 0 1 1 (idBitCircuit 0))).toProtocol A₀
      (compSim (maliciousGMWWordDummySimOfHCom2 0 1 1 (idBitCircuit 0)) A₀) ∅ Z₀ κ z = 0 ∧
    advantage (maliciousGMWWordProtocolOfHCom2 2 1 1 C₂)
      (fsfe (MPC.circuitFunctionality 2 1 1 C₂)).toProtocol A₂
      (compSim (maliciousGMWWordDummySimOfHCom2 2 1 1 C₂) A₂) {0} Z₂ 20 z < 1 ∧
    advantage (maliciousGMWWordProtocolOfHCom2 3 1 1 C₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol
      (dummyAdversary 3 _ _) (maliciousGMWWordDummySimOfHCom2 3 1 1 C₃) {0, 1} ZD₃ 20 z < 10⁻¹ ∧
    advantage (maliciousGMWWordProtocolOfHCom2 3 1 1 C₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol A₃
      (compSim (maliciousGMWWordDummySimOfHCom2 3 1 1 C₃) A₃) {0, 1} Z₃ 20 z < 10⁻¹ ∧
    advantage (maliciousGMWWordProtocolOfHCom2 3 1 1 C₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol A₃
      (compSim (maliciousGMWWordDummySimOfHCom2 3 1 1 C₃) A₃) ∅ Z₃ κ z ≤ mhErr₃ ∧
    advantage (maliciousGMWWordProtocolOfHCom2 3 1 1 C₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol A₃
      (compSim (maliciousGMWWordDummySimOfHCom2 3 1 1 C₃) A₃) Finset.univ Z₃ κ z ≤ mhErr₃ := by
  intro C₂ C₃ mhErr₃
  have hcap1 : gmwCapVal 1 1 1 (idBitCircuit 1) = 5 := by
    rw [gmwCapVal_eq, gmwOutBase_eq]
    rfl
  have hcap2 : gmwCapVal 2 1 1 C₂ = 11 := by
    rw [gmwCapVal_eq, gmwOutBase_eq]
    rfl
  have hcap3 : gmwCapVal 3 1 1 C₃ = 17 := by
    rw [gmwCapVal_eq, gmwOutBase_eq]
    rfl
  have hpos1 : 0 < maliciousGMWWordOfHCom2Err 1 1 1 (idBitCircuit 1) κ := by
    simp only [maliciousGMWWordOfHCom2Err, authGMWMultiCap, mpGMWMultiStride, gmwCap, hcap1]
    positivity
  have hlin : PolynomiallyBounded (fun j => j + 1) := by fun_prop
  refine ⟨by simp [maliciousGMWWordOfHCom2Err, authGMWWordErr], hpos1,
    by norm_num [maliciousGMWWordOfHCom2Err, authGMWMultiCap, mpGMWMultiStride, authGMWWordErr,
      gmwCap, hcap2],
    by norm_num [maliciousGMWWordOfHCom2Err, authGMWMultiCap, mpGMWMultiStride, authGMWWordErr,
      gmwCap, hcap3],
    authGMWMultiCap_polynomiallyBounded 3 (.const (gmwCapVal 3 1 1 C₃)),
    negligible_maliciousGMWWordOfHCom2Err 3 1 1 C₃,
    negligible_authGMWOfHCom2_err 3 hlin,
    le_antisymm ((advantage_maliciousGMWWordOfHCom2_compSim_le 0 1 1 (idBitCircuit 0)
      A₀ ∅ Z₀ κ z).trans_eq (by simp)) zero_le,
    (advantage_maliciousGMWWordOfHCom2_compSim_le 2 1 1 C₂ A₂ {0} Z₂ 20 z).trans_lt
      (by norm_num [authGMWMultiCap, mpGMWMultiStride, gmwCap, hcap2]),
    (advantage_maliciousGMWWordOfHCom2_dummy_le 3 1 1 C₃ {0, 1} ZD₃ 20 z).trans_lt
      (by norm_num [authGMWMultiCap, mpGMWMultiStride, gmwCap, hcap3]),
    (advantage_maliciousGMWWordOfHCom2_compSim_le 3 1 1 C₃ A₃ {0, 1} Z₃ 20 z).trans_lt
      (by norm_num [authGMWMultiCap, mpGMWMultiStride, gmwCap, hcap3]),
    (advantage_maliciousGMWWordOfHCom2_compSim_le 3 1 1 C₃ A₃ ∅ Z₃ κ z).trans_eq (by simp [mhErr₃]),
    (advantage_maliciousGMWWordOfHCom2_compSim_le 3 1 1 C₃ A₃ Finset.univ Z₃ κ z).trans_eq
      (by simp [mhErr₃])⟩

/-- External `module`-mode check for `SteadyAdversaryAdmissible` simulator certificates (at dynamic
`cap = id`), fixed-instance protocol/simulator strict PPT, `maliciousGMWWordOfHCom2RealNetPort`
round-trips on both `fHCom2Word` (slot `0`) and `fHComMulWord` (tail slot) queries, and concrete
and asymptotic emulation across `n = 1, 2, 3` over an arbitrary control port. -/
private example {Q R : Type} (control : WordPort Q R) :
    let C₁ := idBitCircuit 1
    let C₂ := twoPartyAndCircuit
    let C₃ := threePartyAndOrCircuit
    let qHCom2 : RoutedNetQ 3 (SFEInput (BitString 1)) (Unit ⊕ AuthGMWOfHCom2RealQ 3) :=
      .inr (.inr (.inr (.sub 0 (.inr (.sub ⟨0, by decide⟩ (.inl (1, .commit 2 true)))))))
    let qMul : RoutedNetQ 3 (SFEInput (BitString 1)) (Unit ⊕ AuthGMWOfHCom2RealQ 3) :=
      .inr (.inr (.inr (.sub (⟨0, by decide⟩ : Fin (pairCount 3)).succ (.inl (1, .queryMul 4)))))
    SteadyAdversaryAdmissible (multiHComIdealNetPort 3) (multiHComRealNetPort 3)
      (multiHComSimWord 3 id) ∧
    SteadyAdversaryAdmissible (authGMWRealNetPort 2) (authGMWOfHCom2RealNetPort 2)
      (authGMWWordSimOfHCom2 2 id) ∧
    SteadyAdversaryAdmissible (authGMWRealNetPort 3) (authGMWOfHCom2RealNetPort 3)
      (authGMWWordSimOfHCom2 3 id) ∧
    (maliciousGMWWordOfHCom2RealNetPort 3 1 1).queryDecoder.decode
      ((maliciousGMWWordOfHCom2RealNetPort 3 1 1).query qHCom2) = qHCom2 ∧
    (maliciousGMWWordOfHCom2RealNetPort 3 1 1).queryDecoder.decode
      ((maliciousGMWWordOfHCom2RealNetPort 3 1 1).query qMul) = qMul ∧
    (maliciousGMWWordProtocolOfHCom2 1 1 1 C₁).IsPPT
      (sfePartyPort 1 1 1) (maliciousGMWWordOfHCom2NetPort 1) ∧
    (maliciousGMWWordProtocolOfHCom2 2 1 1 C₂).IsPPT
      (sfePartyPort 2 1 1) (maliciousGMWWordOfHCom2NetPort 2) ∧
    (maliciousGMWWordProtocolOfHCom2 3 1 1 C₃).IsPPT
      (sfePartyPort 3 1 1) (maliciousGMWWordOfHCom2NetPort 3) ∧
    (maliciousGMWWordDummySimOfHCom2 2 1 1 C₂).IsPPT
      (gmwAuthIdealNetPort 2 1 1) (maliciousGMWWordOfHCom2RealNetPort 2 1 1) ∧
    (maliciousGMWWordDummySimOfHCom2 3 1 1 C₃).IsPPT
      (gmwAuthIdealNetPort 3 1 1) (maliciousGMWWordOfHCom2RealNetPort 3 1 1) ∧
    Computational.ConcreteEmulates (maliciousGMWWordOfHCom2RuntimeSource 1 1 1 control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 1 1 1) control
        (maliciousGMWAuthTarget 1 1 1 Q R) (fun _ => 0))
      (maliciousGMWWordProtocolOfHCom2 1 1 1 C₁)
      (fsfe (MPC.circuitFunctionality 1 1 1 C₁)).toProtocol
      (fun _ b => b) (fun κ _ => maliciousGMWWordOfHCom2Err 1 1 1 C₁ κ) ∧
    Computational.ConcreteEmulates (maliciousGMWWordOfHCom2RuntimeSource 2 1 1 control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 1 1) control
        (maliciousGMWAuthTarget 2 1 1 Q R) (fun _ => 0))
      (maliciousGMWWordProtocolOfHCom2 2 1 1 C₂)
      (fsfe (MPC.circuitFunctionality 2 1 1 C₂)).toProtocol
      (fun _ b => b) (fun κ _ => maliciousGMWWordOfHCom2Err 2 1 1 C₂ κ) ∧
    Computational.ConcreteEmulates (maliciousGMWWordOfHCom2RuntimeSource 3 1 1 control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 3 1 1) control
        (maliciousGMWAuthTarget 3 1 1 Q R) (fun _ => 0))
      (maliciousGMWWordProtocolOfHCom2 3 1 1 C₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol
      (fun _ b => b) (fun κ _ => maliciousGMWWordOfHCom2Err 3 1 1 C₃ κ) ∧
    Computational.EmulatesOn (sfePartyPort 1 1 1) control
      (maliciousGMWWordOfHCom2Source 1 1 1 control) (maliciousGMWAuthTarget 1 1 1 Q R)
      (maliciousGMWWordProtocolOfHCom2 1 1 1 C₁)
      (fsfe (MPC.circuitFunctionality 1 1 1 C₁)).toProtocol ∧
    Computational.EmulatesOn (sfePartyPort 2 1 1) control
      (maliciousGMWWordOfHCom2Source 2 1 1 control) (maliciousGMWAuthTarget 2 1 1 Q R)
      (maliciousGMWWordProtocolOfHCom2 2 1 1 C₂)
      (fsfe (MPC.circuitFunctionality 2 1 1 C₂)).toProtocol ∧
    Computational.EmulatesOn (sfePartyPort 3 1 1) control
      (maliciousGMWWordOfHCom2Source 3 1 1 control) (maliciousGMWAuthTarget 3 1 1 Q R)
      (maliciousGMWWordProtocolOfHCom2 3 1 1 C₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol :=
  let hid := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary
  ⟨steadyAdversaryAdmissible_multiHComSimWord 3 hid,
    steadyAdversaryAdmissible_authGMWWordSimOfHCom2 2 hid,
    steadyAdversaryAdmissible_authGMWWordSimOfHCom2 3 hid,
    Turing.MultiTapeTM.Decoder.decode_enc _ _,
    Turing.MultiTapeTM.Decoder.decode_enc _ _,
    maliciousGMWWordProtocolOfHCom2_isPPT_of_fixedFinite 1 1 1 _,
    maliciousGMWWordProtocolOfHCom2_isPPT_of_fixedFinite 2 1 1 _,
    maliciousGMWWordProtocolOfHCom2_isPPT_of_fixedFinite 3 1 1 _,
    maliciousGMWWordDummySimOfHCom2_isPPT_of_fixedFinite 2 1 1 _,
    maliciousGMWWordDummySimOfHCom2_isPPT_of_fixedFinite 3 1 1 _,
    maliciousGMWWordOfHCom2_concreteEmulates_of_syncBarrier 1 1 1 _ control,
    maliciousGMWWordOfHCom2_concreteEmulates_of_syncBarrier 2 1 1 _ control,
    maliciousGMWWordOfHCom2_concreteEmulates_of_syncBarrier 3 1 1 _ control,
    maliciousGMWWordOfHCom2_emulatesOn_admissible_of_syncBarrier 1 1 1 _ control,
    maliciousGMWWordOfHCom2_emulatesOn_admissible_of_syncBarrier 2 1 1 _ control,
    maliciousGMWWordOfHCom2_emulatesOn_admissible_of_syncBarrier 3 1 1 _ control⟩

/-- Shared scaling `RuntimeBudget` non-vacuity helper for `maliciousGMWWordProtocolOfHCom2` with an
explicit auxiliary-input-reading strict-PPT environment and `1 ^ κ` sampler (no assumed `Z.IsPPT`),
exercising both the direct dummy witnesses and the general `SteadyAdversaryAdmissible` witnesses. -/
private theorem ofHCom2_runtime_nonvacuity (n : ℕ) [NeZero n]
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (n * 1) (n * 1))
    (Cset : Finset (Fin n)) (hlt : maliciousGMWWordOfHCom2Err n 1 1 C 20 < 1) :
    let port := maliciousGMWWordOfHCom2RealNetPort n 1 1
    let D : ExecAdversary n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) _ _ := dummyAdversary n _ _
    let SD := maliciousGMWWordDummySimOfHCom2 n 1 1 C
    let S := compSim SD D
    let Z : Environment n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (RoutedNetQ n (SFEInput (BitString 1)) (Unit ⊕ AuthGMWOfHCom2RealQ n))
        (RoutedNetR (SFEOutput (BitString 1)) (Unit ⊕ AuthGMWOfHCom2RealR n)) :=
      fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun κ => pure (Turing.MultiTapeTM.encUnary κ)
    (maliciousGMWWordOfHCom2Source n 1 1 port).Eligible port D ∧
    (fsfe (MPC.circuitFunctionality n 1 1 C)).IsPPT (sfePartyPort n 1 1) (sfeBackPort n) ∧
    S.IsPPT (gmwAuthIdealNetPort n 1 1) port ∧
    Computational.Close (exec (maliciousGMWWordProtocolOfHCom2 n 1 1 C) D Cset Z)
      (exec (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol SD Cset Z) ∧
    Computational.Close (exec (maliciousGMWWordProtocolOfHCom2 n 1 1 C) D Cset Z)
      (exec (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol S Cset Z) ∧
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, (maliciousGMWWordOfHCom2RuntimeSource n 1 1 port).tester κ (budget κ) D Cset Z draw ∧
        Cslib.Crypto.Game.advantage
          (Computational.sampled (exec (maliciousGMWWordProtocolOfHCom2 n 1 1 C) D Cset Z) draw κ)
          (Computational.sampled
            (exec (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol SD Cset Z) draw κ) ≤
          maliciousGMWWordOfHCom2Err n 1 1 C κ ∧
        Cslib.Crypto.Game.advantage
          (Computational.sampled (exec (maliciousGMWWordProtocolOfHCom2 n 1 1 C) D Cset Z) draw κ)
          (Computational.sampled
            (exec (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol S Cset Z) draw κ) ≤
          maliciousGMWWordOfHCom2Err n 1 1 C κ) ∧
      Cslib.Crypto.Game.advantage
        (Computational.sampled (exec (maliciousGMWWordProtocolOfHCom2 n 1 1 C) D Cset Z) draw 20)
        (Computational.sampled
          (exec (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol SD Cset Z) draw 20) < 1 := by
  intro port D SD S Z draw
  have hD := maliciousGMWWordOfHCom2Source_eligible_dummy n 1 1
  have hZ : Z.IsPPT (sfePartyPort n 1 1) port :=
    (show Turing.MultiTapeTM.ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
        encEnvParam Cslib.Encoding.encBool by realize_ppt).isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hdraw : IsPPTOn Turing.MultiTapeTM.encUnary Cslib.Encoding.encBits draw :=
    (show Turing.MultiTapeTM.ComputableInPolyTime Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encUnary Cslib.Encoding.encBits by realize_ppt).isPPTOn
  obtain ⟨budget, hbudget, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have hcd := maliciousGMWWordOfHCom2DummyConcreteWitness_of_syncBarrier n 1 1 C
  have hcg := maliciousGMWWordOfHCom2_concreteWitness_of_syncBarrier n 1 1 C port hD
  refine ⟨hD, fsfe_circuitFunctionality_isPPT_of_fixedFinite n 1 1 C,
    isPPT_compSim_maliciousGMWWordSimOfHCom2_of_fixedFinite n 1 1 C hD.2,
    (maliciousGMWWordOfHCom2DummyWitness_of_syncBarrier n 1 1 C).close Cset Z ⟨hZ, trivial⟩,
    (maliciousGMWWordOfHCom2Witness_of_syncBarrier n 1 1 C port hD).close Cset Z ⟨hZ, trivial⟩,
    budget, hbudget, fun κ => ?_,
    (hcd.bound 20 (budget 20) Cset Z draw ⟨trivial, Nat.zero_le _, hrun 20⟩).trans_lt hlt⟩
  have ht : (maliciousGMWWordOfHCom2RuntimeSource n 1 1 port).tester κ (budget κ) D Cset Z draw :=
    ⟨trivial, Nat.zero_le _, hrun κ⟩
  exact ⟨ht, hcd.bound κ (budget κ) Cset Z draw ht, hcg.bound κ (budget κ) Cset Z draw ht⟩

/-- Concrete `RuntimeBudget` non-vacuity instantiations at `n = 2` (`Cset = {0}`) and `n = 3`
dishonest-majority (`Cset = {0, 1}`), yielding polynomial schedules with sampled advantage strictly
below `1` at `κ = 20`. -/
private example :
    (∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (maliciousGMWWordOfHCom2RuntimeSource 2 1 1
        (maliciousGMWWordOfHCom2RealNetPort 2 1 1)).tester 20 (budget 20)
        (dummyAdversary 2 _ _) ({0} : Finset (Fin 2))
        (fun _ z => pure (z.headD false)) (fun κ => pure (Turing.MultiTapeTM.encUnary κ)) ∧
      Cslib.Crypto.Game.advantage
        (Computational.sampled (exec (maliciousGMWWordProtocolOfHCom2 2 1 1 twoPartyAndCircuit)
          (dummyAdversary 2 _ _) ({0} : Finset (Fin 2)) (fun _ z => pure (z.headD false)))
          (fun κ => pure (Turing.MultiTapeTM.encUnary κ)) 20)
        (Computational.sampled (exec (fsfe (MPC.circuitFunctionality 2 1 1
            twoPartyAndCircuit)).toProtocol
          (maliciousGMWWordDummySimOfHCom2 2 1 1 twoPartyAndCircuit) ({0} : Finset (Fin 2))
          (fun _ z => pure (z.headD false)))
          (fun κ => pure (Turing.MultiTapeTM.encUnary κ)) 20) < 1) ∧
    (∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (maliciousGMWWordOfHCom2RuntimeSource 3 1 1
        (maliciousGMWWordOfHCom2RealNetPort 3 1 1)).tester 20 (budget 20)
        (dummyAdversary 3 _ _) ({0, 1} : Finset (Fin 3))
        (fun _ z => pure (z.headD false)) (fun κ => pure (Turing.MultiTapeTM.encUnary κ)) ∧
      Cslib.Crypto.Game.advantage
        (Computational.sampled (exec (maliciousGMWWordProtocolOfHCom2 3 1 1 threePartyAndOrCircuit)
          (dummyAdversary 3 _ _) ({0, 1} : Finset (Fin 3)) (fun _ z => pure (z.headD false)))
          (fun κ => pure (Turing.MultiTapeTM.encUnary κ)) 20)
        (Computational.sampled (exec (fsfe (MPC.circuitFunctionality 3 1 1
            threePartyAndOrCircuit)).toProtocol
          (maliciousGMWWordDummySimOfHCom2 3 1 1 threePartyAndOrCircuit) ({0, 1} : Finset (Fin 3))
          (fun _ z => pure (z.headD false)))
          (fun κ => pure (Turing.MultiTapeTM.encUnary κ)) 20) < 1) := by
  have hcap2 : gmwCapVal 2 1 1 twoPartyAndCircuit = 11 := by
    rw [gmwCapVal_eq, gmwOutBase_eq]
    rfl
  have hcap3 : gmwCapVal 3 1 1 threePartyAndOrCircuit = 17 := by
    rw [gmwCapVal_eq, gmwOutBase_eq]
    rfl
  obtain ⟨_, _, _, _, _, b₂, hp₂, hall₂, hlt₂⟩ :=
    ofHCom2_runtime_nonvacuity 2 twoPartyAndCircuit {0}
      (by norm_num [maliciousGMWWordOfHCom2Err, authGMWMultiCap, mpGMWMultiStride, authGMWWordErr,
        gmwCap, hcap2])
  obtain ⟨_, _, _, _, _, b₃, hp₃, hall₃, hlt₃⟩ :=
    ofHCom2_runtime_nonvacuity 3 threePartyAndOrCircuit {0, 1}
      (by norm_num [maliciousGMWWordOfHCom2Err, authGMWMultiCap, mpGMWMultiStride, authGMWWordErr,
        gmwCap, hcap3])
  exact ⟨⟨b₂, hp₂, (hall₂ 20).1, hlt₂⟩, ⟨b₃, hp₃, (hall₃ 20).1, hlt₃⟩⟩

/-- Boundary check: `maliciousGMWWordOfHCom2RuntimeSource` rejects zero-state environment
`RuntimeBudget`s (including with positive tape and step counts), and zero-state stage-environment
and sampler control-time budgets are likewise rejected. -/
private example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWOfHCom2RealQ 3) (Unit ⊕ AuthGMWOfHCom2RealR 3) Q R)
    (Cset : Finset (Fin 3))
    (Z : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (draw : Computational.Sampler) :
    ¬ (maliciousGMWWordOfHCom2RuntimeSource 3 1 1 control).tester 0
      ⟨{ tapes := 1, states := 0, steps := 1 }, { tapes := 1, states := 1, steps := 1 }, 0, 0⟩
      A Cset Z draw ∧
    ¬ Computational.WithinStageEnvControlTime (sfePartyPort 3 1 1) control 0 0 0
      { tapes := 1, states := 0, steps := 1 } Z ∧
    ¬ Computational.WithinSamplerControlTime 0 { tapes := 1, states := 0, steps := 1 } draw :=
  ⟨fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun,
    Computational.not_withinStageEnvControlTime_zero_states,
    Computational.not_withinSamplerControlTime_zero_states⟩

end MaliciousGMWWordOfHCom2

section MultiHComWordOfBC

/-! ### Explicit-broadcast commitment protocol (`multiHComWordProtocolOfBC`)

Three parties, dishonest majority `C = {0, 1}`, `cap κ = κ + 1`: all four broadcast phases are sent
and read through slot `0`; sessions of different messages never collide; spoofed and out-of-range
broadcasts are rejected; and the strict-PPT certificates instantiate. -/

open Turing.MultiTapeTM MultiHComBroadcast

private abbrev bcCap : ℕ → ℕ := fun κ => κ + 1

private theorem bcCap_polyTime : ComputableInPolyTime bcCap encUnary encNat := by
  realize_ppt [bcCap]

/-- Round `(sender 0, commitment 1, challenger 2, round 1)`; party `2` is honest in `C = {0, 1}`. -/
private def bcRound : CheckKey 3 := ⟨0, 1, 2, 1⟩

/-- The four broadcast messages of `bcRound` whose broadcaster is `2` or the committer `0`. -/
private def bcKeys : List (MultiHComBCKey 3) :=
  [.ackMask ⟨2, bcRound⟩, .challenge bcRound, .response bcRound, .pubVer ⟨2, bcRound⟩]

/-- Poll the session of `key` as party `i`. -/
private def bcPoll (s : MultiBCState 3) (key : MultiHComBCKey 3) (i : Fin 3) : Option Bool :=
  multiHComBCReadBit (s.onInput i (key.bcSid 1, .poll)).1

/-- Party `p` submits bit `b` in the session of `key`; the adversary then issues the latching query
`q` and delivers the session to party `i`. -/
private def bcSend (C : Finset (Fin 3)) (p : Fin 3) (key : MultiHComBCKey 3) (b : Bool)
    (q : BroadcastBackQ 3 (List Bool)) (i : Fin 3) : MultiBCState 3 :=
  let s := (MultiBCState.init (multiHComBCCap 3 bcCap 1) (multiHComBCMsgCap 1) C).onInput p
    (key.bcSid 1, .broadcast [b])
  let s := s.2.onBackdoor (key.bcSid 1, q)
  (s.2.onBackdoor (key.bcSid 1, .deliver i)).2

/-- The latching query for a genuine broadcast of `b`: `finalize` for the honest broadcaster `2`,
and `corruptBroadcast` for the corrupted broadcaster `0`. -/
private def bcLatch (key : MultiHComBCKey 3) (b : Bool) : BroadcastBackQ 3 (List Bool) :=
  if key.sender = 2 then .finalize else .corruptBroadcast (some [b])

/-- Session indices of the four phases are pairwise distinct and in range, at `n = 3`, `κ = 1`. -/
example : (bcKeys.map fun key => (key.index 1, key.sender)) =
    [(156, 2), (157, 2), (158, 0), (159, 2)] ∧
    bcKeys.all (fun key => key.valid 1 (bcCap 1) && decide (key.index 1 < multiHComBCCap 3 bcCap 1))
      = true := by
  decide

/-- No collision between any two keys with rounds `< κ + 1`, in any phases, for every `n`
and `κ`. -/
example {n κ : ℕ} {k₁ k₂ : MultiHComBCKey n} (hr₁ : k₁.check.round < κ + 1)
    (hr₂ : k₂.check.round < κ + 1) (hne : k₁ ≠ k₂) : k₁.bcSid κ ≠ k₂.bcSid κ :=
  fun h => hne (MultiHComBCKey.bcSid_injOn hr₁ hr₂ h)

/-- Delivery in all four phases: party `1` reads exactly the bit sent by the key's broadcaster, no
other phase's session carries it, and nothing is read by a party it was not delivered to. -/
example : bcKeys.all (fun key => [false, true].all fun b =>
    let s := bcSend {0, 1} key.sender key b (bcLatch key b) 1
    decide (bcPoll s key 1 = some b) && decide (bcPoll s key 2 = none) &&
      bcKeys.all fun key' => decide (key'.phase = key.phase ∨ bcPoll s key' 1 = none)) = true := by
  decide

/-- Spoofing is rejected: a party other than the key's broadcaster cannot send in its session, even
when it is corrupted, and the adversary cannot choose the broadcast of the honest party `2`. -/
example : bcKeys.all (fun key => [0, 1, 2].all fun p => decide (p = key.sender ∨
      bcPoll (bcSend {0, 1} p key true .finalize 1) key 1 = none ∧
        (key.sender = 2 → bcPoll (bcSend {0, 1} p key true (.corruptBroadcast (some [true])) 1)
          key 1 = none))) = true := by
  decide

/-- Out-of-range broadcasts are rejected twice: the key of commitment index `cap κ = 2` is invalid,
and its session index exceeds the cap of the broadcast slot. -/
example :
    let key : MultiHComBCKey 3 := .challenge ⟨0, 2, 2, 1⟩
    key.valid 1 (bcCap 1) = false ∧ ¬ key.index 1 < multiHComBCCap 3 bcCap 1 ∧
      bcPoll (bcSend {0, 1} key.sender key true .finalize 1) key 1 = none := by
  decide

/-- Two-party case `n = 2`, `κ = 0`: the four messages of a round use distinct in-range
sessions. -/
example :
    let ck : CheckKey 2 := ⟨0, 0, 1, 0⟩
    let keys : List (MultiHComBCKey 2) :=
      [.ackMask ⟨1, ck⟩, .challenge ck, .response ck, .pubVer ⟨1, ck⟩]
    (keys.map fun key => (key.index 0, key.sender)).Nodup ∧
      keys.all (fun key => key.valid 0 (bcCap 0) &&
        decide (key.index 0 < multiHComBCCap 2 bcCap 0)) = true := by
  decide

/-- Views are updated in order only: a challenge is not recorded before all acknowledgements of its
round, and a recorded message is never overwritten. -/
example :
    let acks : MultiHComPubWordState 3 := { pubAckMask := [⟨1, bcRound⟩, ⟨2, bcRound⟩] }
    let v := acks.record 1 (bcCap 1) (.challenge bcRound) true
    (({} : MultiHComPubWordState 3).record 1 (bcCap 1) (.challenge bcRound) true).get
        (.challenge bcRound) = none ∧
      v.get (.challenge bcRound) = some true ∧
      (v.record 1 (bcCap 1) (.challenge bcRound) false).get (.challenge bcRound) = some true := by
  decide

/-- The agreed bit of a session is the bit sent, in all four phases, and every party that can read
the session reads it. -/
example : bcKeys.all (fun key => [false, true].all fun b => [0, 1, 2].all fun i =>
    let s := bcSend {0, 1} key.sender key b (bcLatch key b) i
    decide (agreedBit {0, 1} 1 s key = some b ∧ bcPoll s key i = some b)) = true := by
  decide

/-- After an honest send, no adversarial query changes the agreed bit, and no other key with an
in-range round acquires one. -/
example {κ : ℕ} {key key' : MultiHComBCKey 3} (hs : key.sender ∉ ({0, 1} : Finset (Fin 3)))
    (hr : key.check.round < κ + 1) (hcap : key.index κ < multiHComBCCap 3 bcCap κ)
    (hr' : key'.check.round < κ + 1) (hne : key' ≠ key) (b : Bool) (q : MultiBCBackQ 3) :
    let s := ((MultiBCState.init (multiHComBCCap 3 bcCap κ) 1 {0, 1}).onInput key.sender
      (key.bcSid κ, .broadcast [b])).2
    agreedBit {0, 1} κ (s.onBackdoor q).2 key = some b ∧ agreedBit {0, 1} κ s key' = none := by
  have hsend := fun (k : MultiHComBCKey 3) (hk : k.check.round < κ + 1) =>
    agreedBit_send (BroadcastInv.init {0, 1} (multiHComBCCap 3 bcCap κ)) hs hr hcap b hk
  refine ⟨?_, ?_⟩
  · rw [agreedBit_onBackdoor_of_honest _ q hs, hsend key hr, agreedBit_init]
    simp
  · rw [hsend key' hr', ite_eq_right hne, agreedBit_init]

/-- Agreed bits persist under backdoor queries without needing `BroadcastInv`, and inputs of any
party other than an honest sender (corrupt or non-sender honest) leave its agreed bit unchanged. -/
example (s : MultiBCState 3) {κ : ℕ} (q : MultiBCBackQ 3) (qi : MultiBCInput 3)
    {key : MultiHComBCKey 3} {b : Bool} (h : agreedBit {0, 1} κ s key = some b)
    (hk : key.sender = 2) :
    agreedBit {0, 1} κ (s.onBackdoor q).2 key = some b ∧
      (∀ (i : Fin 3), i ≠ 2 →
        agreedBit {0, 1} κ (s.onInput i qi).2 key = agreedBit {0, 1} κ s key) :=
  ⟨agreedBit_onBackdoor_of_some q h, fun i hi =>
    agreedBit_onInput_of_ne_sender s (fun _ => by rw [hk]; exact hi) qi⟩

/-- When `C = {0}`, inputs from both a non-sender honest party (`1 ≠ 2`) and a corrupted party
(`0 ≠ 2`) leave an honest sender's (`key.sender = 2`) agreed bit unchanged, and for a corrupted
sender (`key'.sender = 0 ∈ C`) even the sender's own input (`i = 0`) leaves it unchanged. -/
example (s : MultiBCState 3) {κ : ℕ} (qi : MultiBCInput 3) {key key' : MultiHComBCKey 3}
    (hk : key.sender = 2) (hk' : key'.sender = 0) :
    agreedBit {0} κ (s.onInput 1 qi).2 key = agreedBit {0} κ s key ∧
      agreedBit {0} κ (s.onInput 0 qi).2 key = agreedBit {0} κ s key ∧
      agreedBit {0} κ (s.onInput 0 qi).2 key' = agreedBit {0} κ s key' :=
  ⟨agreedBit_onInput_of_ne_sender s (fun _ => by rw [hk]; decide) qi,
    agreedBit_onInput_of_ne_sender s (fun _ => by rw [hk]; decide) qi,
    agreedBit_onInput_of_ne_sender s (fun h => absurd (by rw [hk']; decide) h) qi⟩

/-- An honest party with a valid key polls slot `0` and records a delivered bit in its own view. -/
example {n κ : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) {key : MultiHComBCKey n}
    (hv : key.valid κ (bcCap κ) = true) (st : MultiHComBCWordState n) :
    multiHComBCNetHandle κ (bcCap κ) C (.recv i key) st =
      qMultiHComBC i (key.bcSid κ) .poll >>= fun r => match multiHComBCReadBit r with
        | some b => pure (.ack, st.recordAt κ (bcCap κ) i key b)
        | none => pure (.ack, st) :=
  ite_eq_left ⟨hi, hv⟩

/-- Reads by corrupted parties, reads of invalid keys, and sends for a corrupted broadcaster call no
slot and change nothing: corrupted parties use the ports of slot `0` themselves. -/
example (st : MultiHComBCWordState 3) (key : MultiHComBCKey 3) :
    multiHComBCNetHandle 1 (bcCap 1) {0, 1} (.recv 1 key) st = pure (.ack, st) ∧
      multiHComBCNetHandle 1 (bcCap 1) {0, 1} (.recv 2 (.challenge ⟨0, 2, 2, 1⟩)) st =
        pure (.ack, st) ∧
      multiHComBCNetHandle 1 (bcCap 1) {0, 1} (.step (.respondCheck bcRound true)) st =
        pure (.ack, st) :=
  ⟨ite_eq_right fun h => absurd (by decide) h.1, ite_eq_right fun h => absurd h.2 (by decide), rfl⟩

/-- After all acknowledgements are in the challenger `2`'s view, a fresh challenge query
(starting from `get = none`) samples a bit, broadcasts it in the session of its own key, and
records it in `st.view 2`. -/
example (st : MultiHComBCWordState 3)
    (hst : st.view 2 = { pubAckMask := [⟨1, bcRound⟩, ⟨2, bcRound⟩] }) :
    (st.view 2).get (.challenge bcRound) = none ∧
      (∀ ch, ((st.recordAt 1 (bcCap 1) 2 (.challenge bcRound) ch).view 2).get
        (.challenge bcRound) = some ch) ∧
      multiHComBCNetHandle 1 (bcCap 1) {0, 1} (.step (.sampleChallenge bcRound false)) st =
        ProbOracleComp.sample unifBool >>= fun ch =>
          qMultiHComBC 2 (MultiHComBCKey.bcSid 1 (.challenge bcRound)) (.broadcast [ch]) >>=
            fun _ => pure (.ack, st.recordAt 1 (bcCap 1) 2 (.challenge bcRound) ch) := by
  have h : st.localState 2 = ⟨st.party, { pubAckMask := [⟨1, bcRound⟩, ⟨2, bcRound⟩] }⟩ :=
    congrArg (MultiHComHybridWordState.mk st.party) hst
  refine ⟨by rw [hst]; rfl, fun ch => ?_, ?_⟩
  · dsimp only [MultiHComBCWordState.recordAt]
    rw [Function.update_self, hst]
    cases ch <;> rfl
  · change (liftMultiHComPairs (MultiHComProtocolWord.netHandleWord 1 2 {0, 1}
      (.sampleChallenge bcRound false) (st.localState 2)) >>= _) = _
    rw [h]
    rfl

/-- A challenge requested before all acknowledgements are in the challenger's own view is not
broadcast. -/
example (st : MultiHComBCWordState 3) (hst : st.view 2 = { pubAckMask := [⟨2, bcRound⟩] }) :
    multiHComBCNetHandle 1 (bcCap 1) {0, 1} (.step (.sampleChallenge bcRound false)) st =
      pure (.ack, st) := by
  have h : st.localState 2 = ⟨st.party, { pubAckMask := [⟨2, bcRound⟩] }⟩ :=
    congrArg (MultiHComHybridWordState.mk st.party) hst
  change (liftMultiHComPairs (MultiHComProtocolWord.netHandleWord 1 2 {0, 1}
    (.sampleChallenge bcRound false) (st.localState 2)) >>= _) = _
  rw [h]
  rfl

/-- Strict-PPT certificates at `n = 1, 2, 3`: the composed protocol, the hybrid protocol, and its
broadcast slot. -/
example :
    (multiHComWordProtocolOfBC 1 bcCap).IsPPT (multiHComPartyPort 1) (multiHComBCCompNetPort 1) ∧
      (multiHComWordProtocolOfBC 2 bcCap).IsPPT (multiHComPartyPort 2)
        (multiHComBCCompNetPort 2) ∧
      (multiHComWordProtocolOfBC 3 bcCap).IsPPT (multiHComPartyPort 3)
        (multiHComBCCompNetPort 3) ∧
      HetMultiHybridProtocol.IsPPT (multiHComHybridWordOfBC 3 bcCap) (multiHComPartyPort 3)
        (multiHComBCNetPort 3) (multiHComBCSubPartyPort 3) ∧
      (multiHComBCSubFamily 3 bcCap 0).IsPPT (multiBCPartyPort 3) (multiBCBackPort 3) :=
  ⟨multiHComWordProtocolOfBC_isPPT 1 bcCap_polyTime,
    multiHComWordProtocolOfBC_isPPT 2 bcCap_polyTime,
    multiHComWordProtocolOfBC_isPPT 3 bcCap_polyTime,
    multiHComHybridWordOfBC_isPPT 3 bcCap_polyTime, multiHComBCSubFamily_isPPT 3 bcCap_polyTime 0⟩

/-- The hypotheses on the caller for replacing slot `0`: growth independent of the reply bound, and
a polynomial-time request budget that holds in every state. -/
example (p : PPTParam 3) (b : ℕ) (w : List Bool) (s : MultiHComBCWordState 3) :
    (multiHComHybridWordOfBCCert 3 bcCap_polyTime).growth ⟨p.secParam, b, p.corrupted⟩ w ≤
        (multiHComHybridWordOfBCCert 3 bcCap_polyTime).growth p w ∧
      ComputableInPolyTime
        (fun x : PPTParam 3 × List Bool => multiHComHybridWordOfBCBudget 3 x.1 x.2)
        (encProd (encPPTParam 3) encBits) encUnary ∧
      OracleComp.IsCostBounded (hetMultiPartyInterface (multiHComBCSubPartyPort 3)).requestCost
        (((multiHComHybridWordOfBC 3 bcCap p.secParam p.corrupted).handle
          (.inr ((multiHComBCNetPort 3).queryDecoder.decode w))).run s)
        (multiHComHybridWordOfBCBudget 3 p w) :=
  ⟨multiHComHybridWordOfBCCert_growth_replyBound 3 bcCap_polyTime p b w,
    computable_multiHComHybridWordOfBCBudget 3,
    isCostBounded_multiHComHybridWordOfBC bcCap p (.inr (), w) s⟩

/-- The broadcast slot has a typed state encoding with polynomial-time transitions. -/
example : ∃ (enc : MultiBCState 3 ↪ List Bool) (_ : Decoder enc),
    ComputableInPolyTime (fun x : MultiBCBackQ 3 × MultiBCState 3 => x.2.onBackdoor x.1)
      (encProd (multiBCBackPort 3).query enc) (encProd (multiBCBackPort 3).reply enc) :=
  let ⟨enc, dec, _, _, _, h, _⟩ := fMultiBCWord_exists_computable_steps 3
    (computable_multiHComBCCap 3 bcCap_polyTime) (msgCap := multiHComBCMsgCap) (.const 1)
  ⟨enc, dec, h⟩

/-- A simulator answering every scheduling query with `.ack` without contacting its backdoor. -/
private def ackSim : Adversary 3 (MultiHComBCNetQ 3) MultiHComNetR (MultiBCBackQ 3)
    (BroadcastBackR 3 (List Bool)) :=
  fun _ _ => ⟨Unit, pure (), fun _ s => pure (.ack, s)⟩

/-- `ackSim` is steady by `SteadyAdversaryAdmissible.of_decoder`, and so is its composition with the
dummy adversary by `SteadyAdversaryAdmissible.compSim`. -/
example : SteadyAdversaryAdmissible (multiBCBackPort 3) (multiHComBCNetPort 3)
    (compSim ackSim (dummyAdversary 3 _ _)) := by
  have hsim : SteadyAdversaryAdmissible (multiBCBackPort 3) (multiHComBCNetPort 3) ackSim :=
    .of_decoder (Decoder.finite Unit) (.const ()) (((ComputableInPolyTime.const
      (MultiHComNetR.ack, ())).isPPTOn.isOraclePPTOn).of_eq fun _ => by
        rw [ProbOracleComp.sample_pure]
        exact (ProbOracleComp.lowerWith_pure _ _ _).symm) 0 0
      (fun _ _ _ _ _ _ => by simp) fun _ _ _ _ => .pure _ _
  exact (steadyAdversaryAdmissible_dummy 3 (multiHComBCNetPort 3)).compSim hsim

/-- `MultiHComNetQ.deliverTarget?` extracts the `(committer, index)` pair only on `deliverCommit`
queries. -/
example : MultiHComNetQ.deliverTarget? (.deliverCommit (0 : Fin 3) 1 2) = some (1, 2) ∧
    MultiHComNetQ.deliverTarget? (.abort (0 : Fin 3)) = none :=
  ⟨rfl, rfl⟩

/-- An adversary against the composed protocol may treat scheduling queries and slot queries
separately. -/
example : Cslib.Probability.IsOraclePPTOn (Operation := Unit)
    (encProd encNat (multiHComBCCompNetPort 3).query) encBool
    fun p => match p.2 with
      | .outer _ => pure false
      | .sub _ _ => pure true :=
  isOraclePPTOn_of_hetMultiNet_snd (net := multiHComBCNetPort 3)
    (subNet := multiHComBCSubNetPort 3) (f := fun p => match p.2 with
      | .outer _ => pure false
      | .sub _ _ => pure true)
    ((ComputableInPolyTime.const false).isPPTOn.isOraclePPTOn.of_eq fun _ =>
      ProbOracleComp.sample_pure _)
    fun _ => (ComputableInPolyTime.const true).isPPTOn.isOraclePPTOn.of_eq fun _ =>
      ProbOracleComp.sample_pure _

/-! #### Relay, simulator strict PPT, and emulation steps -/

open MultiHComBCRelay

private theorem bcCap_polynomiallyBounded : PolynomiallyBounded bcCap :=
  PolynomiallyBounded.id.add (.const 1)

/-- Closed-slot read: when an honest party polls a valid key's session and slot `0` answers with bit
`b`, that bit enters the party's own view. -/
private example {n κ : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) {key : MultiHComBCKey n}
    (hv : key.valid κ (bcCap κ) = true) {bc : MultiBCState n} {b : Bool}
    (hb : multiHComBCReadBit (bc.onInput i (key.bcSid κ, .poll)).1 = some b)
    (st : MultiHComBCWordState n) (hm : PairBanks n) :
    runSlots bcCap κ C (multiHComBCNetHandle κ (bcCap κ) C (.recv i key) st)
        (slots bcCap κ C bc hm) =
      PMF.pure ((.ack, st.recordAt κ (bcCap κ) i key b),
        slots bcCap κ C (bc.onInput i (key.bcSid κ, .poll)).2 hm) := by
  dsimp only [multiHComBCNetHandle]
  rw [ite_eq_left ⟨hi, hv⟩, runSlots_bind, runSlots_broadcast bcCap κ C hi, PMF.pure_bind, hb]
  exact runSlots_pure bcCap κ C _ _

/-- Closed-slot send: the honest challenger `2` samples a uniform bit, broadcasts it in slot `0`,
and records it in its own view only. -/
private example (st : MultiHComBCWordState 3) (bc : MultiBCState 3) (hm : PairBanks 3)
    (hst : st.view 2 = { pubAckMask := [⟨1, bcRound⟩, ⟨2, bcRound⟩] }) :
    runSlots bcCap 1 {0, 1} (multiHComBCNetHandle 1 (bcCap 1) {0, 1}
        (.step (.sampleChallenge bcRound false)) st) (slots bcCap 1 {0, 1} bc hm) =
      unifBool.eval.map fun ch => ((.ack, st.recordAt 1 (bcCap 1) 2 (.challenge bcRound) ch),
        slots bcCap 1 {0, 1} (bc.onInput 2
          (MultiHComBCKey.bcSid 1 (.challenge bcRound), .broadcast [ch])).2 hm) := by
  have hC : bcRound.challenger ∉ ({0, 1} : Finset (Fin 3)) := by decide
  have hg : (st.view 2).get (.challenge bcRound) = none := by
    rw [hst]
    decide
  have hr : (MultiHComBCKey.valid 1 (bcCap 1) (.challenge bcRound) &&
      (st.view 2).ready (.challenge bcRound)) = true := by
    rw [hst]
    decide
  have hrun : runPairs bcCap 1 {0, 1} (MultiHComProtocolWord.netHandleWord 1 (bcCap 1) {0, 1}
      (.sampleChallenge bcRound false) (st.localState 2)) hm = unifBool.eval.map fun ch =>
        ((.pubBit (some ch), ⟨st.party, (st.view 2).insert (.challenge bcRound) ch⟩), hm) := by
    dsimp only [MultiHComBCWordState.localState]
    rw [handle_challenge hC false hg hr, runPairs_map, runPairs_sample, PMF.map_comp]
    rfl
  change runSlots bcCap 1 {0, 1} (if bcRound.challenger ∈ ({0, 1} : Finset (Fin 3)) then _
    else _ >>= _) _ = _
  rw [ite_eq_right hC, runSlots_bind, runSlots_liftMultiHComPairs]
  refine (congrArg (fun P => PMF.bind (PMF.map _ P) _) hrun).trans ?_
  rw [PMF.map_comp, PMF.bind_map]
  refine Eq.trans (congrArg (PMF.bind _) (funext fun ch => ?_)) (PMF.bind_pure_comp _ _)
  dsimp only [Function.comp_apply]
  rw [MultiHComPubWordState.get_insert_self (key := .challenge bcRound) (b := ch) rfl]
  refine (runSlots_bind bcCap 1 {0, 1} _ _ _).trans ?_
  refine (congrArg (PMF.bind · _) (runSlots_broadcast bcCap 1 {0, 1} hC _ _ _ _)).trans ?_
  exact (PMF.pure_bind _ _).trans (runSlots_pure bcCap 1 {0, 1} _ _)

/-- Concrete relay helpers, `handle_idle` with an already-populated response entry,
`relayStateDecoder` round-trip, and the `C.Nonempty`-gated synchronous-abort boundary (no-op at
`C = ∅`, aborting honest parties at `C = {2}`). -/
private example (p : Fin 3 → MultiHComPartyWordState 3) (s : MultiHComBCRelayState 3)
    (hs : s.view 2 = {}) :
    forwardable 1 ({} : MultiHComPubWordState 3) (.deliverCommit 2 0 1) = false ∧
      forwardable 1 ({} : MultiHComPubWordState 3) (.abort 0) = true ∧
      relayOuter 1 (bcCap 1) {0, 1} (.step (.deliverCommit 2 0 1)) s = pure s ∧
      takesEffect false (.deliverCommit 0) (.inr (some (.committed 0))) = true ∧
      takesEffect true (.deliverCommit 0) (.inr (some (.committed 0))) = false ∧
      takesEffect false (.deliverCommit 0) (.inr none) = false ∧
      takesEffect true .abort (.inr none) = true ∧
      (∃ r, MultiHComProtocolWord.netHandleWord 1 (bcCap 1) ({0, 1} : Finset (Fin 3))
        (.respondCheck bcRound false) ⟨p, { response := [(bcRound, true)] }⟩ =
          pure (r, ⟨p, { response := [(bcRound, true)] }⟩)) ∧
      (∃ (eB : MultiBCState 3 ↪ List Bool) (dB : Decoder eB),
        (relayStateDecoder dB).decode (encRelayState 3 eB s) = s) ∧
      multiHComBCNetHandle 1 (bcCap 1) (∅ : Finset (Fin 3)) (.step (.abort 0)) {} =
        pure (.ack, ({} : MultiHComBCWordState 3)) ∧
      (∃ st' : MultiHComBCWordState 3,
        multiHComBCNetHandle 1 (bcCap 1) ({2} : Finset (Fin 3)) (.step (.abort 0)) {} =
          pure (.ack, st') ∧
          (st'.party 0).aborted = [0] ∧ (st'.party 1).aborted = [0] ∧
          (st'.party 2).aborted = []) := by
  obtain ⟨eB, dB, _⟩ := fMultiBCWord_exists_computable_steps 3
    (computable_multiHComBCCap 3 bcCap_polyTime) (msgCap := multiHComBCMsgCap) (.const 1)
  refine ⟨by decide, rfl, ?_, rfl, rfl, rfl, rfl,
    handle_idle (key := .response bcRound) false (by decide),
    ⟨eB, dB, (relayStateDecoder dB).decode_enc s⟩, ?_, ?_⟩
  · simp only [relayOuter, MultiHComNetQ.bcKey, MultiHComNetQ.actor, hs]
    exact ite_eq_right (by decide)
  · dsimp only [multiHComBCNetHandle, MultiHComProtocolWord.netHandleWord,
      MultiHComHybridWordState.setAbortAll]
    simp only [Finset.not_nonempty_empty, ↓reduceIte]
    rfl
  · refine ⟨{ party := fun i => if i ∈ ({2} : Finset (Fin 3)) then {} else { aborted := [0] } },
      ?_, by decide, by decide, by decide⟩
    dsimp only [multiHComBCNetHandle, MultiHComProtocolWord.netHandleWord,
      MultiHComHybridWordState.setAbortAll]
    simp only [Finset.singleton_nonempty, ↓reduceIte]
    rfl

/-- Exact relay execution equivalence across `n = 0, 1, 2, 3` and empty, partial,
dishonest-majority, and full static corruption sets. -/
private example (κ : ℕ) (z : List Bool)
    (Z₀ : Environment 0 (MultiHComInput 0) (MultiHComOutput 0)
      (MultiHComBCRealQ 0) (MultiHComBCRealR 0))
    (Z₁ : Environment 1 (MultiHComInput 1) (MultiHComOutput 1)
      (MultiHComBCRealQ 1) (MultiHComBCRealR 1))
    (Z₂ : Environment 2 (MultiHComInput 2) (MultiHComOutput 2)
      (MultiHComBCRealQ 2) (MultiHComBCRealR 2))
    (Z₃ : Environment 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComBCRealQ 3) (MultiHComBCRealR 3)) :
    (exec (multiHComWordProtocolOfBC 0 bcCap) (dummyAdversary 0 _ _) ∅ Z₀ κ z).eval =
        (exec (multiHComWordProtocol 0 bcCap) (multiHComBCRelay 0 bcCap) ∅ Z₀ κ z).eval ∧
      (exec (multiHComWordProtocolOfBC 1 bcCap) (dummyAdversary 1 _ _) ∅ Z₁ κ z).eval =
        (exec (multiHComWordProtocol 1 bcCap) (multiHComBCRelay 1 bcCap) ∅ Z₁ κ z).eval ∧
      (exec (multiHComWordProtocolOfBC 2 bcCap) (dummyAdversary 2 _ _) {0} Z₂ κ z).eval =
        (exec (multiHComWordProtocol 2 bcCap) (multiHComBCRelay 2 bcCap) {0} Z₂ κ z).eval ∧
      (exec (multiHComWordProtocolOfBC 3 bcCap) (dummyAdversary 3 _ _) ∅ Z₃ κ z).eval =
        (exec (multiHComWordProtocol 3 bcCap) (multiHComBCRelay 3 bcCap) ∅ Z₃ κ z).eval ∧
      (exec (multiHComWordProtocolOfBC 3 bcCap) (dummyAdversary 3 _ _) {0} Z₃ κ z).eval =
        (exec (multiHComWordProtocol 3 bcCap) (multiHComBCRelay 3 bcCap) {0} Z₃ κ z).eval ∧
      (exec (multiHComWordProtocolOfBC 3 bcCap) (dummyAdversary 3 _ _) {0, 1} Z₃ κ z).eval =
        (exec (multiHComWordProtocol 3 bcCap) (multiHComBCRelay 3 bcCap) {0, 1} Z₃ κ z).eval ∧
      (exec (multiHComWordProtocolOfBC 3 bcCap) (dummyAdversary 3 _ _) Finset.univ Z₃ κ z).eval =
        (exec (multiHComWordProtocol 3 bcCap) (multiHComBCRelay 3 bcCap)
          Finset.univ Z₃ κ z).eval :=
  ⟨eval_exec_multiHComWordProtocolOfBC_eq bcCap ∅ Z₀ κ z,
    eval_exec_multiHComWordProtocolOfBC_eq bcCap ∅ Z₁ κ z,
    eval_exec_multiHComWordProtocolOfBC_eq bcCap {0} Z₂ κ z,
    eval_exec_multiHComWordProtocolOfBC_eq bcCap ∅ Z₃ κ z,
    eval_exec_multiHComWordProtocolOfBC_eq bcCap {0} Z₃ κ z,
    eval_exec_multiHComWordProtocolOfBC_eq bcCap {0, 1} Z₃ κ z,
    eval_exec_multiHComWordProtocolOfBC_eq bcCap Finset.univ Z₃ κ z⟩

/-- Relay and simulator steadiness, strict-PPT certificates, and `singleSlotSim` slot-`0`
replacement across `n = 1, 2, 3`, including the superpolynomial binary capacity `cap κ = 2 ^ κ`. -/
private example :
    SteadyAdversaryAdmissible (multiHComRealNetPort 1) (multiHComBCRealNetPort 1)
        (multiHComBCRelay 1 bcCap) ∧
      SteadyAdversaryAdmissible (multiHComIdealNetPort 1) (multiHComBCRealNetPort 1)
        (multiHComSimWordOfBC 1 bcCap) ∧
      (multiHComSimWordOfBC 1 bcCap).IsPPT (multiHComIdealNetPort 1) (multiHComBCRealNetPort 1) ∧
      (multiHComSimWordOfBC 2 bcCap).IsPPT (multiHComIdealNetPort 2) (multiHComBCRealNetPort 2) ∧
      SteadyAdversaryAdmissible (multiHComIdealNetPort 3) (multiHComBCRealNetPort 3)
        (multiHComSimWordOfBC 3 fun κ => 2 ^ κ) ∧
      (multiHComSimWordOfBC 3 bcCap).IsPPT (multiHComIdealNetPort 3) (multiHComBCRealNetPort 3) ∧
      (compSim (multiHComSimWordOfBC 3 bcCap) (dummyAdversary 3 _ _)).IsPPT
        (multiHComIdealNetPort 3) (multiHComBCRealNetPort 3) ∧
      (compSim (multiHComSimWordOfBC 1 bcCap) (singleSlotSim (SubIn := MultiHComBCSubIn 1)
        (SubOut := MultiHComBCSubOut 1) (TailNQ := fun _ => HCom2Backdoor)
        (TailNR := fun _ => Option HComOutput) (MultiHComInput 1) (MultiHComOutput 1)
        (MultiHComBCNetQ 1) MultiHComNetR (dummyAdversary 1 _ _))).IsPPT (multiHComIdealNetPort 1)
          (multiHComBCRealNetPort 1) ∧
      (compSim (multiHComSimWordOfBC 3 bcCap) (singleSlotSim (SubIn := MultiHComBCSubIn 3)
        (SubOut := MultiHComBCSubOut 3) (TailNQ := fun _ => HCom2Backdoor)
        (TailNR := fun _ => Option HComOutput) (MultiHComInput 3) (MultiHComOutput 3)
        (MultiHComBCNetQ 3) MultiHComNetR (dummyAdversary 3 _ _))).IsPPT (multiHComIdealNetPort 3)
          (multiHComBCRealNetPort 3) :=
  ⟨steadyAdversaryAdmissible_multiHComBCRelay 1 bcCap_polyTime,
    steadyAdversaryAdmissible_multiHComSimWordOfBC 1 bcCap_polyTime,
    multiHComSimWordOfBC_isPPT 1 bcCap_polyTime,
    multiHComSimWordOfBC_isPPT 2 bcCap_polyTime,
    steadyAdversaryAdmissible_multiHComSimWordOfBC 3 ComputableInPolyTime.binary_two_pow,
    multiHComSimWordOfBC_isPPT 3 bcCap_polyTime,
    isPPT_compSim_multiHComSimWordOfBC 3 bcCap_polyTime
      (steadyAdversaryAdmissible_dummy 3 (multiHComBCRealNetPort 3)),
    isPPT_compSim_singleSlotSim_multiHComSimWordOfBC 1 bcCap_polyTime (multiBCBackPort 1)
      (steadyAdversaryAdmissible_dummy 1 (multiBCNetPort 1)),
    isPPT_compSim_singleSlotSim_multiHComSimWordOfBC 3 bcCap_polyTime (multiBCBackPort 3)
      (steadyAdversaryAdmissible_dummy 3 (multiBCNetPort 3))⟩

/-- Pointwise advantage bounds across `n = 1, 2, 3` and empty, partial, dishonest-majority, and full
corruption sets (plus `n = 5` dishonest majority `C = {0, 1, 2}` where two honest parties remain so
`multiHComErr` is strictly positive). -/
private example {Q R : Type} (z : List Bool)
    (A₁ : ExecAdversary 1 (MultiHComInput 1) (MultiHComOutput 1)
      (MultiHComBCCompNetQ 1) (MultiHComBCCompNetR 1) Q R)
    (Z₁ : Environment 1 (MultiHComInput 1) (MultiHComOutput 1) Q R)
    (A₂ : ExecAdversary 2 (MultiHComInput 2) (MultiHComOutput 2)
      (MultiHComBCCompNetQ 2) (MultiHComBCCompNetR 2) Q R)
    (Z₂ : Environment 2 (MultiHComInput 2) (MultiHComOutput 2) Q R)
    (A₃ : ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComBCCompNetQ 3) (MultiHComBCCompNetR 3) Q R)
    (Z₃ : Environment 3 (MultiHComInput 3) (MultiHComOutput 3) Q R)
    (A₅ : ExecAdversary 5 (MultiHComInput 5) (MultiHComOutput 5)
      (MultiHComBCCompNetQ 5) (MultiHComBCCompNetR 5) Q R)
    (Z₅ : Environment 5 (MultiHComInput 5) (MultiHComOutput 5) Q R) :
    advantage (multiHComWordProtocolOfBC 1 bcCap) (fMultiHComWord 1 bcCap).toProtocol A₁
        (compSim (multiHComSimWordOfBC 1 bcCap) A₁) ∅ Z₁ 20 z = 0 ∧
      advantage (multiHComWordProtocolOfBC 1 bcCap) (fMultiHComWord 1 bcCap).toProtocol A₁
        (compSim (multiHComSimWordOfBC 1 bcCap) A₁) Finset.univ Z₁ 20 z = 0 ∧
      advantage (multiHComWordProtocolOfBC 2 bcCap) (fMultiHComWord 2 bcCap).toProtocol A₂
        (compSim (multiHComSimWordOfBC 2 bcCap) A₂) {0} Z₂ 20 z = 0 ∧
      advantage (multiHComWordProtocolOfBC 3 bcCap) (fMultiHComWord 3 bcCap).toProtocol A₃
        (compSim (multiHComSimWordOfBC 3 bcCap) A₃) ∅ Z₃ 20 z = 0 ∧
      (0 < multiHComErr 3 bcCap {0} 20 ∧ multiHComErr 3 bcCap {0} 20 = 21 / 2 ^ 21 ∧
        multiHComErr 3 bcCap {0} 20 < 1 ∧
        advantage (multiHComWordProtocolOfBC 3 bcCap) (fMultiHComWord 3 bcCap).toProtocol A₃
          (compSim (multiHComSimWordOfBC 3 bcCap) A₃) {0} Z₃ 20 z ≤ 21 / 2 ^ 21) ∧
      advantage (multiHComWordProtocolOfBC 3 bcCap) (fMultiHComWord 3 bcCap).toProtocol A₃
        (compSim (multiHComSimWordOfBC 3 bcCap) A₃) {0, 1} Z₃ 20 z = 0 ∧
      advantage (multiHComWordProtocolOfBC 3 bcCap) (fMultiHComWord 3 bcCap).toProtocol A₃
        (compSim (multiHComSimWordOfBC 3 bcCap) A₃) Finset.univ Z₃ 20 z = 0 ∧
      (0 < multiHComErr 5 bcCap {0, 1, 2} 20 ∧
        advantage (multiHComWordProtocolOfBC 5 bcCap) (fMultiHComWord 5 bcCap).toProtocol A₅
          (compSim (multiHComSimWordOfBC 5 bcCap) A₅) {0, 1, 2} Z₅ 20 z ≤ 63 / 2 ^ 21) := by
  have hzero {n : ℕ} (A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R)
      (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R) {C : Finset (Fin n)}
      (he : multiHComErr n bcCap C 20 = 0) :
      advantage (multiHComWordProtocolOfBC n bcCap) (fMultiHComWord n bcCap).toProtocol A
        (compSim (multiHComSimWordOfBC n bcCap) A) C Z 20 z = 0 :=
    le_antisymm ((advantage_multiHComWordOfBC_compSim_le bcCap A C Z 20 z).trans_eq he) zero_le
  have h3card : (Finset.univ \ ({0} : Finset (Fin 3))).card = 2 := by decide
  have h3eq : multiHComErr 3 bcCap {0} 20 = 21 / 2 ^ 21 := by
    simp only [multiHComErr, h3card, Finset.card_singleton, bcCap, inv_pow, div_eq_mul_inv]
    norm_num
  have h5card : (Finset.univ \ ({0, 1, 2} : Finset (Fin 5))).card = 2 := by decide
  have h5C : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
  have h5eq : multiHComErr 5 bcCap {0, 1, 2} 20 = 63 / 2 ^ 21 := by
    simp only [multiHComErr, h5card, h5C, bcCap, inv_pow, div_eq_mul_inv]
    norm_num
  refine ⟨hzero A₁ Z₁ (multiHComErr_empty 1 bcCap 20),
    hzero A₁ Z₁ (multiHComErr_univ 1 bcCap 20),
    hzero A₂ Z₂ (multiHComErr_of_le_two le_rfl bcCap {0} 20),
    hzero A₃ Z₃ (multiHComErr_empty 3 bcCap 20),
    ⟨h3eq ▸ by norm_num, h3eq, h3eq ▸ by norm_num,
      (advantage_multiHComWordOfBC_compSim_le bcCap A₃ {0} Z₃ 20 z).trans_eq h3eq⟩,
    hzero A₃ Z₃ (multiHComErr_of_honest_card_le_one bcCap (by decide) 20),
    hzero A₃ Z₃ (multiHComErr_univ 3 bcCap 20),
    ⟨h5eq ▸ by norm_num,
      (advantage_multiHComWordOfBC_compSim_le bcCap A₅ {0, 1, 2} Z₅ 20 z).trans_eq h5eq⟩⟩

/-- Concrete and asymptotic emulation steps at `n = 1, 2, 3` over an arbitrary control port,
including concrete emulation at the superpolynomial binary capacity `cap κ = 2 ^ κ`. -/
private example {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (multiHComOfBCRuntimeSource 1 control)
        (multiHComRuntimeTarget 1 control) (multiHComWordProtocolOfBC 1 bcCap)
        (fMultiHComWord 1 bcCap).toProtocol (fun _ b => b)
        (fun κ _ => ((1 * bcCap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.ConcreteEmulates (multiHComOfBCRuntimeSource 2 control)
        (multiHComRuntimeTarget 2 control) (multiHComWordProtocolOfBC 2 bcCap)
        (fMultiHComWord 2 bcCap).toProtocol (fun _ b => b)
        (fun κ _ => ((2 * bcCap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.ConcreteEmulates (multiHComOfBCRuntimeSource 3 control)
        (multiHComRuntimeTarget 3 control) (multiHComWordProtocolOfBC 3 fun κ => 2 ^ κ)
        (fMultiHComWord 3 fun κ => 2 ^ κ).toProtocol (fun _ b => b)
        (fun κ _ => ((3 * 2 ^ κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.EmulatesOn (multiHComPartyPort 1) control (multiHComOfBCSource 1 control)
        (multiHComTarget 1 Q R) (multiHComWordProtocolOfBC 1 bcCap)
        (fMultiHComWord 1 bcCap).toProtocol ∧
      Computational.EmulatesOn (multiHComPartyPort 2) control (multiHComOfBCSource 2 control)
        (multiHComTarget 2 Q R) (multiHComWordProtocolOfBC 2 bcCap)
        (fMultiHComWord 2 bcCap).toProtocol ∧
      Computational.EmulatesOn (multiHComPartyPort 3) control (multiHComOfBCSource 3 control)
        (multiHComTarget 3 Q R) (multiHComWordProtocolOfBC 3 bcCap)
        (fMultiHComWord 3 bcCap).toProtocol :=
  ⟨multiHComOfBC_concreteEmulates_of_syncAbort 1 bcCap_polyTime control,
    multiHComOfBC_concreteEmulates_of_syncAbort 2 bcCap_polyTime control,
    multiHComOfBC_concreteEmulates_of_syncAbort 3 ComputableInPolyTime.binary_two_pow control,
    multiHComOfBC_emulatesOn_fMultiHComWord_admissible_of_syncAbort 1 bcCap_polyTime
      bcCap_polynomiallyBounded control,
    multiHComOfBC_emulatesOn_fMultiHComWord_admissible_of_syncAbort 2 bcCap_polyTime
      bcCap_polynomiallyBounded control,
    multiHComOfBC_emulatesOn_fMultiHComWord_admissible_of_syncAbort 3 bcCap_polyTime
      bcCap_polynomiallyBounded control⟩

/-- Shared `RuntimeBudget` non-vacuity and `Negligible` closeout helper for
`multiHComWordProtocolOfBC` with an explicit auxiliary-input-reading strict-PPT environment and
`1 ^ κ` sampler (no assumed `Z.IsPPT`). -/
private theorem ofBC_closeout (n : ℕ) [NeZero n] (C : Finset (Fin n))
    (hlt : ((n * bcCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 < 1) :
    let port := multiHComBCRealNetPort n
    let D := dummyAdversary n (MultiHComBCRealQ n) (MultiHComBCRealR n)
    let SD := multiHComSimWordOfBC n bcCap
    let Z : Environment n (MultiHComInput n) (MultiHComOutput n)
        (MultiHComBCRealQ n) (MultiHComBCRealR n) := fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (multiHComOfBCSource n port).Eligible port D ∧
      (multiHComOfBCSource n port).Tests (multiHComPartyPort n) port D C Z ∧
      Crypto.Negligible (fun κ => Crypto.Game.advantage
        (Computational.sampled (exec (multiHComWordProtocolOfBC n bcCap) D C Z) draw κ)
        (Computational.sampled (exec (fMultiHComWord n bcCap).toProtocol SD C Z) draw κ)) ∧
      Crypto.Negligible (fun κ => Crypto.Game.advantage
        (Computational.sampled (exec (multiHComWordProtocolOfBC n bcCap) D C Z) draw κ)
        (Computational.sampled (exec (fMultiHComWord n bcCap).toProtocol (compSim SD D) C Z)
          draw κ)) ∧
      ∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, (multiHComOfBCRuntimeSource n port).tester κ (budget κ) D C Z draw) ∧
        Crypto.Game.advantage
          (Computational.sampled (exec (multiHComWordProtocolOfBC n bcCap) D C Z) draw 20)
          (Computational.sampled (exec (fMultiHComWord n bcCap).toProtocol (compSim SD D) C Z)
            draw 20) < 1 := by
  intro port D SD Z draw
  have hD := multiHComOfBCSource_eligible_dummy n
  have hZ : Z.IsPPT (multiHComPartyPort n) port :=
    (show ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
        encEnvParam Cslib.Encoding.encBool by realize_ppt).isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hdraw : IsPPTOn encUnary Cslib.Encoding.encBits draw :=
    (show ComputableInPolyTime encUnary encUnary Cslib.Encoding.encBits by realize_ppt).isPPTOn
  obtain ⟨budget, hbudget, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have hcw := multiHComOfBC_concreteWitness_of_syncAbort n bcCap_polyTime port hD
  have hdw := multiHComOfBCDummyWitness_of_syncAbort n bcCap_polyTime bcCap_polynomiallyBounded
  have hgw := multiHComOfBCWitness_of_syncAbort n bcCap_polyTime bcCap_polynomiallyBounded port hD
  exact ⟨hD, ⟨hZ, trivial⟩, hdw.close C Z ⟨hZ, trivial⟩ draw hdraw,
    hgw.close C Z ⟨hZ, trivial⟩ draw hdraw,
    budget, hbudget, fun κ => ⟨trivial, Nat.zero_le _, hrun κ⟩,
    (hcw.bound 20 (budget 20) C Z draw ⟨trivial, Nat.zero_le _, hrun 20⟩).trans_lt hlt⟩

/-- Non-vacuous `Negligible` closeout and polynomial `RuntimeBudget` instantiations at `n = 1`
(`∅`), `n = 2` (`{0}`), and `n = 3` (`∅`, `{0}`, `{0, 1}`, `Finset.univ`). -/
private example :
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (∀ C ∈ ([∅, {0}, {0, 1}, Finset.univ] : List (Finset (Fin 3))),
      Crypto.Negligible (fun κ => Crypto.Game.advantage
        (Computational.sampled (exec (multiHComWordProtocolOfBC 3 bcCap)
          (dummyAdversary 3 _ _) C (fun _ z => pure (z.headD false))) draw κ)
        (Computational.sampled (exec (fMultiHComWord 3 bcCap).toProtocol
          (multiHComSimWordOfBC 3 bcCap) C (fun _ z => pure (z.headD false))) draw κ))) ∧
      (∃ b₁ : ℕ → Computational.RuntimeBudget, Computational.RuntimeBudget.IsPolynomial b₁ ∧
        (multiHComOfBCRuntimeSource 1 (multiHComBCRealNetPort 1)).tester 20 (b₁ 20)
          (dummyAdversary 1 _ _) ∅ (fun _ z => pure (z.headD false)) draw) ∧
      (∃ b₂ : ℕ → Computational.RuntimeBudget, Computational.RuntimeBudget.IsPolynomial b₂ ∧
        (multiHComOfBCRuntimeSource 2 (multiHComBCRealNetPort 2)).tester 20 (b₂ 20)
          (dummyAdversary 2 _ _) {0} (fun _ z => pure (z.headD false)) draw) ∧
      (∃ b₃ : ℕ → Computational.RuntimeBudget, Computational.RuntimeBudget.IsPolynomial b₃ ∧
        (multiHComOfBCRuntimeSource 3 (multiHComBCRealNetPort 3)).tester 20 (b₃ 20)
          (dummyAdversary 3 _ _) {0, 1} (fun _ z => pure (z.headD false)) draw) := by
  have h1 : ((1 * bcCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 < 1 := by norm_num [bcCap]
  have h2 : ((2 * bcCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 < 1 := by norm_num [bcCap]
  have h3 : ((3 * bcCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 < 1 := by norm_num [bcCap]
  obtain ⟨_, _, _, _, b₁, hp₁, ht₁, _⟩ := ofBC_closeout 1 ∅ h1
  obtain ⟨_, _, _, _, b₂, hp₂, ht₂, _⟩ := ofBC_closeout 2 {0} h2
  obtain ⟨_, _, _, _, b₃, hp₃, ht₃, _⟩ := ofBC_closeout 3 {0, 1} h3
  exact ⟨fun C _ => (ofBC_closeout 3 C h3).2.2.1,
    ⟨b₁, hp₁, ht₁ 20⟩, ⟨b₂, hp₂, ht₂ 20⟩, ⟨b₃, hp₃, ht₃ 20⟩⟩

/-- Negative and separation witnesses: (1) initial state satisfies `RelayInv` and
`RelayInv.broadcast` preserves it on an adversarial broadcast step, while an unbroadcast entry
in an honest view or a forged abort entry in `log` breaks `RelayInv` / `LogInv`;
(2) `multiHComOfBCRuntimeSource` rejects zero-state `RuntimeBudget`s; (3) at `cap κ = 2 ^ κ`,
`multiHComErr 3 (2 ^ ·) {0}` is identically `2⁻¹` and hence not `Negligible`, separating the
concrete theorem from the asymptotic one. -/
private example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComBCCompNetQ 3) (MultiHComBCCompNetR 3) Q R)
    (C : Finset (Fin 3)) (Z : Environment 3 (MultiHComInput 3) (MultiHComOutput 3) Q R)
    (draw : Computational.Sampler) :
    let bc₀ := MultiBCState.init (multiHComBCCap 3 bcCap 1) 1 {0, 1}
    let hm₀ : PairBanks 3 := fun _ => HCom2WordState.init (multiHComPairCap 3 bcCap 1)
    let s₀ : MultiHComBCRelayState 3 := { bc := bc₀ }
    let sBadView : MultiHComBCRelayState 3 :=
      { bc := bc₀, view := Function.update (fun _ => {}) 2 { challenge := [(bcRound, true)] } }
    let badLog : List ((Fin 3 × Fin 3) × HComBackdoor) := [(pairLink ⟨0, by decide⟩ 0, .abort)]
    RelayInv bcCap 1 {0, 1} (relayBroadcast {0, 1} (.inl (0, (⟨3, 0⟩, .broadcast [true]))) s₀).2
        {} hm₀ ∧
      ¬ RelayInv bcCap 1 {0, 1} sBadView {} hm₀ ∧
      ¬ LogInv badLog hm₀ ∧
      ¬ (multiHComOfBCRuntimeSource 3 control).tester 0
        ⟨{ tapes := 1, states := 0, steps := 1 }, { tapes := 1, states := 1, steps := 1 }, 0, 0⟩
        A C Z draw ∧
      ¬ Crypto.Negligible (multiHComErr 3 (fun κ => 2 ^ κ) {0}) := by
  intro bc₀ hm₀ s₀ sBadView badLog
  have hempty : ∀ key : MultiHComBCKey 3, ({} : MultiHComPubWordState 3).get key = none :=
    fun key => by cases key <;> rfl
  have hinit : RelayInv bcCap 1 {0, 1} s₀ {} hm₀ := by
    refine ⟨.init {0, 1} _, fun _ role => ?_, fun _ _ k _ hk => ?_, fun _ _ ck _ hk => ?_,
      fun k _ _ _ hk => ?_, fun k _ _ hk => ?_, fun vk _ _ hk => ?_⟩
    · fin_cases role <;> exact ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    · exact absurd (hempty k ▸ hk) (by simp)
    · exact absurd (hempty (.challenge ck) ▸ hk) (by simp)
    · exact absurd (agreedBit_init {0, 1} 1 _ k ▸ hk) (by simp)
    · exact absurd (hempty k ▸ hk) (by simp)
    · exact absurd (agreedBit_init {0, 1} 1 _ (.pubVer vk) ▸ hk) (by simp)
  refine ⟨hinit.broadcast _, fun hbad => ?_, fun hlog => ?_,
    fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun, ?_⟩
  · have hv := (hbad.view 2 (by decide) (.challenge bcRound) true (by decide)).2
    exact absurd (agreedBit_init {0, 1} 1 _ (.challenge bcRound) ▸ hv) (by simp)
  · have ha := (hlog ⟨0, by decide⟩ 0).2.2
    simp only [badLog, List.contains_cons, beq_self_eq_true, Bool.true_or] at ha
    exact Bool.noConfusion ha
  · have hcard : (Finset.univ \ ({0} : Finset (Fin 3))).card = 2 := by decide
    have hconst : multiHComErr 3 (fun κ => 2 ^ κ) {0} = fun _ => (2 : ℝ≥0)⁻¹ := by
      funext κ
      simp only [multiHComErr, hcard, Finset.card_singleton, one_mul, Nat.cast_pow, Nat.cast_ofNat,
        pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    rw [hconst]
    exact Crypto.not_negligible_const (by norm_num)

end MultiHComWordOfBC

section MultiHComWordOfBCExecCut

/-! ### Execution-capped explicit-broadcast commitment (`MultiHComWordOfBCExecCut`) -/

open Turing.MultiTapeTM

private def bcUnaryDraw : Computational.Sampler := fun κ => pure (encUnary κ)

private theorem bcUnaryDraw_isPPTOn : IsPPTOn encUnary encBits bcUnaryDraw :=
  (ComputableInPolyTime.of_eq fun _ => rfl :
    ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn

private theorem computable_mhcom_commit_query (n : ℕ) [NeZero n] {α : Type} {enc : α ↪ List Bool}
    {id : α → ℕ} {b : α → Bool} (hid : ComputableInPolyTime id enc encNat)
    (hb : ComputableInPolyTime b enc encBool) (i : Fin n) :
    ComputableInPolyTime (fun a => (multiHComPartyPort n).query (i, .commit (id a) (b a)))
      enc encBits :=
  ((ComputableInPolyTime.const i).prod
    (computable_multiHComInput_commit (n := n) hid hb)).encoding_comp

private theorem computable_mhcom_queryCommit_query (n : ℕ) [NeZero n] {α : Type}
    {enc : α ↪ List Bool} {id : α → ℕ} (hid : ComputableInPolyTime id enc encNat)
    (i sender : Fin n) :
    ComputableInPolyTime (fun a => (multiHComPartyPort n).query (i, .queryCommit sender (id a)))
      enc encBits :=
  ((ComputableInPolyTime.const i).prod
    (computable_multiHComInput_queryCommit (.const sender) hid)).encoding_comp

/-- Interactive four-query environment reading both `κ` (as the commitment slot index and in the
first control query `q κ`) and `z` (as the committed bit and in the output decision): commits bit
`z.headD false` at slot `κ` for party `i`, issues control queries `q κ` and `q'`, polls party `i`
for `(0, κ)`, and outputs `r.isSome || z.headD false`. -/
private def bcSlotPollEnv (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type} (q : ℕ → Q) (q' : Q) :
    Environment n (MultiHComInput n) (MultiHComOutput n) Q R := fun κ z => do
  let _ ← ProbOracleComp.query
    (spec := execSpec n (MultiHComInput n) (MultiHComOutput n) Q R)
    (.inl (i, .commit κ (z.headD false)))
  let _ ← ProbOracleComp.query
    (spec := execSpec n (MultiHComInput n) (MultiHComOutput n) Q R) (.inr (q κ))
  let _ ← ProbOracleComp.query
    (spec := execSpec n (MultiHComInput n) (MultiHComOutput n) Q R) (.inr q')
  let r ← ProbOracleComp.query
    (spec := execSpec n (MultiHComInput n) (MultiHComOutput n) Q R)
    (.inl (i, .queryCommit 0 κ))
  pure (r.isSome || z.headD false)

private theorem bcSlotPollEnv_isPPT (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    {port : WordPort Q R} {q : ℕ → Q}
    (hq : ComputableInPolyTime (fun κ => port.query (q κ)) encUnary encBits) (q' : Q) :
    (bcSlotPollEnv n i q q').IsPPT (multiHComPartyPort n) port := by
  let iE := WordInterface.exec (multiHComPartyPort n) port
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hsec : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary := by
    fun_prop
  have hid : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encNat :=
    ComputableInPolyTime.unary_to_binary.comp hsec
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_mhcom_commit_query n hid hb i) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) (hq.comp hsec) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query q')) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_mhcom_queryCommit_query n hid i 0) hlim
  have _ := (multiHComPartyPort n).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((multiHComPartyPort n).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.bind_with
    (second := fun e u => pure (((multiHComPartyPort n).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn)))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [bcSlotPollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem bcSlotPollEnv_cost (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    {port : WordPort Q R} {q : ℕ → Q}
    (hq : ComputableInPolyTime (fun κ => port.query (q κ)) encUnary encBits) (q' : Q) :
    HasPolyRequestCost (multiHComPartyPort n) port (bcSlotPollEnv n i q q') := by
  have hs : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) (encProd encUnary encBits)
      encUnary := .fst encUnary encBits
  have hid : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) (encProd encUnary encBits)
      encNat := ComputableInPolyTime.unary_to_binary.comp hs
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have _ := computable_mhcom_commit_query n hid hb i
  have _ := computable_mhcom_queryCommit_query n hid i 0
  have hq₁ : ComputableInPolyTime (fun p : ℕ × List Bool => port.query (q p.1))
      (encProd encUnary encBits) encBits := hq.comp hs
  exact ⟨fun p =>
      ((multiHComPartyPort n).query (i, .commit p.1 (p.2.headD false))).length + 1 +
      (((port.query (q p.1)).length + 1) +
      (((port.query q').length + 1) +
      ((((multiHComPartyPort n).query (i, .queryCommit 0 p.1)).length + 1) + 0))),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem computable_bcReal_commit_query (n : ℕ) [NeZero n] :
    ComputableInPolyTime (fun κ =>
      (multiHComBCRealNetPort n).query (.inl ((0 : Fin n), .commit κ true)))
      encUnary encBits :=
  ComputableInPolyTime.bitsCons (.const false)
    (computable_mhcom_commit_query n ComputableInPolyTime.unary_to_binary (.const true) 0)

/-- Default interactive environment against `multiHComBCRealNetPort n`: queries party `i`, sends a
`κ`-indexed routed commit for party `0`, sends a one-bit broadcast into explicit slot `0`
(`fMultiBCWord`), and polls party `i` for `(0, κ)`. -/
private def bcRealPollEnv (n : ℕ) [NeZero n] (i : Fin n) :
    Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCRealQ n) (MultiHComBCRealR n) :=
  bcSlotPollEnv n i (fun κ => .inl (0, .commit κ true))
    (.inr (.sub 0 (.inl (0, (⟨0, 0⟩, .broadcast [true])))))

/-- Shared positive `ExecCut` instantiation for `multiHComWordProtocolOfBC n bcCap` with
`dummyAdversary`, the interactive `(κ, z)`-reading `bcRealPollEnv n i`, and the scaling sampler
`1 ^ κ`: exercises source eligibility/testing, both `ExecCap` theorems, the dummy, admissible, and
concrete `RuntimeBudget` witnesses, all three untruncated closed `IsPPT` output laws, negligible
sampled advantages, and the pointwise `multiHComErr` bound. -/
private theorem bc_execCut_check (n : ℕ) [NeZero n] (i : Fin n) (C : Finset (Fin n))
    (hlt : ((n * bcCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 < 1) :
    let port := multiHComBCRealNetPort n
    let D := dummyAdversary n (MultiHComBCRealQ n) (MultiHComBCRealR n)
    let Z := bcRealPollEnv n i
    let S := multiHComSimWordOfBC n bcCap
    let π := multiHComWordProtocolOfBC n bcCap
    let φ := (fMultiHComWord n bcCap).toProtocol
    (multiHComWordOfBCExecCutSource n port).Eligible port D ∧
      (multiHComWordOfBCExecCutSource n port).Tests (multiHComPartyPort n) port D C Z ∧
      (multiHComExecCutTarget n bcCap port).Tests (multiHComPartyPort n) port S C Z ∧
      (multiHComExecCutTarget n bcCap port).Tests (multiHComPartyPort n) port (compSim S D) C Z ∧
      Computational.ExecCap (multiHComPartyPort n) (multiHComBackPort n) port φ S C Z ∧
      Computational.ExecCap (multiHComPartyPort n) (multiHComBCCompNetPort n) port π D C Z ∧
      IsPPT encBool (fun κ z => exec φ S C Z κ z) ∧
      IsPPT encBool (fun κ z => exec φ (compSim S D) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec π D C Z κ z) ∧
      Crypto.Negligible (fun κ => Crypto.Game.advantage
        (Computational.sampled (exec π D C Z) bcUnaryDraw κ)
        (Computational.sampled (exec φ S C Z) bcUnaryDraw κ)) ∧
      Crypto.Negligible (fun κ => Crypto.Game.advantage
        (Computational.sampled (exec π D C Z) bcUnaryDraw κ)
        (Computational.sampled (exec φ (compSim S D) C Z) bcUnaryDraw κ)) ∧
      (∀ κ, advantage π φ D (compSim S D) C Z κ (encUnary κ) ≤ multiHComErr n bcCap C κ) ∧
      ∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, (multiHComOfBCRuntimeSource n port).tester κ (budget κ) D C Z bcUnaryDraw) ∧
        Crypto.Game.advantage (Computational.sampled (exec π D C Z) bcUnaryDraw 20)
          (Computational.sampled (exec φ (compSim S D) C Z) bcUnaryDraw 20) < 1 := by
  intro port D Z S π φ
  have hq := computable_bcReal_commit_query n
  have hD : (multiHComWordOfBCExecCutSource n port).Eligible port D :=
    multiHComOfBCSource_eligible_dummy n
  have hZppt : Z.IsPPT (multiHComPartyPort n) port := bcSlotPollEnv_isPPT n i hq _
  have hcost : HasPolyRequestCost (multiHComPartyPort n) port Z := bcSlotPollEnv_cost n i hq _
  have hZ : (multiHComWordOfBCExecCutSource n port).Tests (multiHComPartyPort n) port D C Z :=
    ⟨hZppt, hcost⟩
  have hdummy := multiHComWordOfBC_execCut_dummy_witness_of_syncAbort n bcCap_polyTime
    bcCap_polynomiallyBounded
  have hadm := multiHComWordOfBC_execCut_admissible_witness_of_syncAbort n bcCap_polyTime
    bcCap_polynomiallyBounded port hD
  have hcw := multiHComOfBC_concreteWitness_of_syncAbort n bcCap_polyTime port hD
  obtain ⟨budget, hbudget, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZppt bcUnaryDraw_isPPTOn (fun _ => 0) (.const 0)
  exact ⟨hD, hZ, hdummy.carry C Z hZ, hadm.carry C Z hZ,
    execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost n bcCap C Z hcost,
    execCap_multiHComWordProtocolOfBC_of_cost n bcCap hD.1 hD.2.requestCostBounded C Z hcost,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex (multiHComIn n))
      (fMultiHComWord_isPPT n bcCap_polyTime).toProtocol hZ,
    isPPT_ideal_exec_multiHComWordOfBC_of_cost n bcCap_polyTime hD.1 hD.2.requestCostBounded C
      hZppt hcost,
    isPPT_real_exec_multiHComWordOfBC_of_cost n bcCap_polyTime hD.1 hD.2.requestCostBounded C
      hZppt hcost,
    hdummy.close C Z hZ bcUnaryDraw bcUnaryDraw_isPPTOn,
    hadm.close C Z hZ bcUnaryDraw bcUnaryDraw_isPPTOn,
    fun κ => advantage_multiHComWordOfBC_compSim_le bcCap D C Z κ (encUnary κ),
    budget, hbudget, fun κ => ⟨trivial, Nat.zero_le _, hrun κ⟩,
    (hcw.bound 20 (budget 20) C Z bcUnaryDraw ⟨trivial, Nat.zero_le _, hrun 20⟩).trans_lt hlt⟩

/-- Positive instantiations at `n = 1` (`∅`, `Finset.univ`), `n = 2` (`{0}`, `{1}`), and `n = 3`
(`∅`, `{0}` where `multiHComErr > 0`, dishonest majorities `{0, 1}` and `{1, 2}`, and
`Finset.univ`), plus `bcRealPollEnv` sensitivity to both `κ` and `z`. -/
private example :=
  let h1 : ((1 * bcCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 < 1 := by norm_num [bcCap]
  let h2 : ((2 * bcCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 < 1 := by norm_num [bcCap]
  let h3 : ((3 * bcCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 21 < 1 := by norm_num [bcCap]
  have hκ : bcRealPollEnv 3 2 0 [] ≠ bcRealPollEnv 3 2 1 [] := fun h => by
    cases h
  have hz : bcRealPollEnv 3 2 0 [] ≠ bcRealPollEnv 3 2 0 [true] := fun h => by
    cases h
  And.intro (bc_execCut_check 1 0 ∅ h1) <|
    And.intro (bc_execCut_check 1 0 Finset.univ h1) <|
    And.intro (bc_execCut_check 2 1 {0} h2) <|
    And.intro (bc_execCut_check 2 0 {1} h2) <|
    And.intro (bc_execCut_check 3 2 ∅ h3) <|
    And.intro (bc_execCut_check 3 2 {0} h3) <|
    And.intro (bc_execCut_check 3 2 {0, 1} h3) <|
    And.intro (bc_execCut_check 3 0 {1, 2} h3) <|
    And.intro (bc_execCut_check 3 2 Finset.univ h3) <|
    And.intro hκ hz

/-- `EmulatesOn` into `multiHComExecCutTarget` over an arbitrary control port at `n = 1, 2, 3`
(including the zero-capacity boundary `cap = fun _ => 0`), together with the `n = 0` boundary
(`MultiHComBCCompNetQ 0` is empty so no total `WordPort` exists, while the pointwise advantage bound
still holds and vanishes). -/
private example {Q R : Type} (control : WordPort Q R)
    (A₀ : ExecAdversary 0 (MultiHComInput 0) (MultiHComOutput 0)
      (MultiHComBCCompNetQ 0) (MultiHComBCCompNetR 0) Q R)
    (Z₀ : Environment 0 (MultiHComInput 0) (MultiHComOutput 0) Q R) (κ : ℕ) (z : List Bool) :
    IsEmpty (MultiHComBCCompNetQ 0) ∧
      ¬ Nonempty (WordPort (MultiHComBCCompNetQ 0) (MultiHComBCCompNetR 0)) ∧
      advantage (multiHComWordProtocolOfBC 0 bcCap) (fMultiHComWord 0 bcCap).toProtocol A₀
        (compSim (multiHComSimWordOfBC 0 bcCap) A₀) ∅ Z₀ κ z = 0 ∧
      Computational.EmulatesOn (multiHComPartyPort 1) control
        (multiHComWordOfBCExecCutSource 1 control) (multiHComExecCutTarget 1 bcCap control)
        (multiHComWordProtocolOfBC 1 bcCap) (fMultiHComWord 1 bcCap).toProtocol ∧
      Computational.EmulatesOn (multiHComPartyPort 2) control
        (multiHComWordOfBCExecCutSource 2 control) (multiHComExecCutTarget 2 bcCap control)
        (multiHComWordProtocolOfBC 2 bcCap) (fMultiHComWord 2 bcCap).toProtocol ∧
      Computational.EmulatesOn (multiHComPartyPort 3) control
        (multiHComWordOfBCExecCutSource 3 control) (multiHComExecCutTarget 3 bcCap control)
        (multiHComWordProtocolOfBC 3 bcCap) (fMultiHComWord 3 bcCap).toProtocol ∧
      Computational.EmulatesOn (multiHComPartyPort 3) control
        (multiHComWordOfBCExecCutSource 3 control) (multiHComExecCutTarget 3 (fun _ => 0) control)
        (multiHComWordProtocolOfBC 3 fun _ => 0) (fMultiHComWord 3 fun _ => 0).toProtocol := by
  have hempty : IsEmpty (MultiHComBCCompNetQ 0) := ⟨fun q => by
    rcases q with (nq | ⟨i, _⟩) | ⟨j, sq⟩
    · exact nq.actor.elim0
    · exact i.elim0
    · cases j using Fin.cases with
      | zero =>
        rcases sq with ⟨i, _⟩ | ⟨sid, _⟩
        · exact i.elim0
        · exact sid.sender.elim0
      | succ e => exact Fin.elim0 e⟩
  exact ⟨hempty, fun ⟨p⟩ => hempty.false (p.queryDecoder.decode []),
    le_antisymm ((advantage_multiHComWordOfBC_compSim_le bcCap A₀ ∅ Z₀ κ z).trans_eq
      (multiHComErr_empty 0 bcCap κ)) zero_le,
    multiHComWordOfBC_emulatesOn_execCut_admissible_of_syncAbort 1 bcCap_polyTime
      bcCap_polynomiallyBounded control,
    multiHComWordOfBC_emulatesOn_execCut_admissible_of_syncAbort 2 bcCap_polyTime
      bcCap_polynomiallyBounded control,
    multiHComWordOfBC_emulatesOn_execCut_admissible_of_syncAbort 3 bcCap_polyTime
      bcCap_polynomiallyBounded control,
    multiHComWordOfBC_emulatesOn_execCut_admissible_of_syncAbort 3 (.const 0) (.const 0) control⟩

/-- Capacity-boundary checks: `adversaryRequestCostBounded_multiHComSimWordOfBC`,
`execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost`, and
`execCap_multiHComWordProtocolOfBC_of_cost` hold for an arbitrary unconstrained `cap' : ℕ → ℕ` and
for super-exponential `cap κ = 2 ^ 2 ^ κ` (no `ComputableInPolyTime` or `PolynomiallyBounded`), and
both closed `IsPPT` output laws hold at exponential `cap κ = 2 ^ κ` (which is not
`PolynomiallyBounded`). -/
private example (cap' : ℕ → ℕ) (C : Finset (Fin 3)) :
    let D := dummyAdversary 3 (MultiHComBCRealQ 3) (MultiHComBCRealR 3)
    let Z := bcRealPollEnv 3 2
    let port := multiHComBCRealNetPort 3
    ¬ PolynomiallyBounded (fun κ : ℕ => 2 ^ κ) ∧
      AdversaryRequestCostBounded (multiHComIdealNetPort 1) (multiHComBCRealNetPort 1)
        (multiHComSimWordOfBC 1 cap') ∧
      AdversaryRequestCostBounded (multiHComIdealNetPort 3) port
        (multiHComSimWordOfBC 3 fun κ => 2 ^ 2 ^ κ) ∧
      Computational.ExecCap (multiHComPartyPort 3) (multiHComBackPort 3) port
        (fMultiHComWord 3 cap').toProtocol (multiHComSimWordOfBC 3 cap') C Z ∧
      Computational.ExecCap (multiHComPartyPort 3) (multiHComBackPort 3) port
        (fMultiHComWord 3 fun κ => 2 ^ 2 ^ κ).toProtocol
        (multiHComSimWordOfBC 3 fun κ => 2 ^ 2 ^ κ) C Z ∧
      Computational.ExecCap (multiHComPartyPort 3) (multiHComBCCompNetPort 3) port
        (multiHComWordProtocolOfBC 3 cap') D C Z ∧
      Computational.ExecCap (multiHComPartyPort 3) (multiHComBCCompNetPort 3) port
        (multiHComWordProtocolOfBC 3 fun κ => 2 ^ 2 ^ κ) D C Z ∧
      IsPPT encBool (fun κ z => exec (fMultiHComWord 3 fun κ => 2 ^ κ).toProtocol
        (compSim (multiHComSimWordOfBC 3 fun κ => 2 ^ κ) D) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (multiHComWordProtocolOfBC 3 fun κ => 2 ^ κ) D C Z κ z) := by
  intro D Z port
  have hq := computable_bcReal_commit_query 3
  have hZppt : Z.IsPPT (multiHComPartyPort 3) port := bcSlotPollEnv_isPPT 3 2 hq _
  have hcost : HasPolyRequestCost (multiHComPartyPort 3) port Z := bcSlotPollEnv_cost 3 2 hq _
  have hD := multiHComOfBCSource_eligible_dummy 3
  have hpow := ComputableInPolyTime.binary_two_pow
  have hnotpoly : ¬ PolynomiallyBounded (fun κ : ℕ => 2 ^ κ) := fun hp => by
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hp
    obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
      (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
    have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
    exact absurd (hcd κ) (not_le_of_gt hκ)
  exact ⟨hnotpoly,
    adversaryRequestCostBounded_multiHComSimWordOfBC 1 cap',
    adversaryRequestCostBounded_multiHComSimWordOfBC 3 (fun κ => 2 ^ 2 ^ κ),
    execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost 3 cap' C Z hcost,
    execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost 3 (fun κ => 2 ^ 2 ^ κ) C Z hcost,
    execCap_multiHComWordProtocolOfBC_of_cost 3 cap' hD.1 hD.2.requestCostBounded C Z hcost,
    execCap_multiHComWordProtocolOfBC_of_cost 3 (fun κ => 2 ^ 2 ^ κ) hD.1 hD.2.requestCostBounded
      C Z hcost,
    isPPT_ideal_exec_multiHComWordOfBC_of_cost 3 hpow hD.1 hD.2.requestCostBounded C hZppt hcost,
    isPPT_real_exec_multiHComWordOfBC_of_cost 3 hpow hD.1 hD.2.requestCostBounded C hZppt hcost⟩

/-! #### Non-steady adversary witnessing minimal `AdversaryRequestCostBounded` -/

private def bcProbeQuery : MultiHComBCRealQ 3 := .inl ((0 : Fin 3), .queryCommit 0 0)

/-- Strict-PPT, `AdversaryRequestCostBounded` adversary that stores the encoded network reply to
`probe` verbatim across activations, so its state growth depends on the reply bound and it is not
`SteadyAdversaryAdmissible` whenever `NR` is infinite. -/
private noncomputable def storeReplyAdv {n : ℕ} {NQ NR : Type}
    (net : WordPort NQ NR) (probe : NQ) : Adversary n (List Bool) (List Bool) NQ NR := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let r ← ProbOracleComp.query (spec := netSpec NQ NR) probe
      return (s, net.reply r) }

private theorem storeReplyAdv_isPPT {n : ℕ} {NQ NR : Type}
    (net : WordPort NQ NR) (probe : NQ) :
    (storeReplyAdv (n := n) net probe).IsPPT net bitsPort := by
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam n) (encFinite (WordInterface.net bitsPort).Channel)
    encBits
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := n)
  obtain ⟨c, d, hcd⟩ := hbound_poly.exists_le
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply probe <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) probe) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel probe))
      (.const (iN.request probe)) (by
        unfold EArg encHandlerCall
        fun_prop)
  have hmap := hq.map_with (output := encProd encBits encBits) (f := fun x w => (x.2.2, w))
    (by realize_ppt)
  have hfst := (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => by
              dsimp only [storeReplyAdv]
              rw [map_pure]
              rfl
            handle := hmap.of_eq fun x => by
              dsimp only [wordHandle, storeReplyAdv, StateT.run, iN]
              rw [ProbOracleComp.lowerWith_bind]
              simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
              rfl
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := ((PolyBounded.const c).mul ((hfst.add (.const 1)).pow d)).mono
              fun x => hcd x.1
            preserve := fun p req s y hy => ?_ }⟩
  rw [wordHandle] at hy
  dsimp only [storeReplyAdv, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_bind] at hy
  simp only [ProbOracleComp.lowerWith_pure] at hy
  obtain ⟨z, hz, hyz⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨r, hr, hzr⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
  rw [OracleComp.eq_of_mem_supportWith_pure hzr] at hyz
  obtain ⟨rfl, rfl⟩ := hyz.symm
  obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound probe hr
  have hb := hbound_le p probe u
  rw [List.take_of_length_le hu] at hb
  exact hb.trans (Nat.le_add_left _ _)

private theorem storeReplyAdv_requestCostBounded {n : ℕ} {NQ NR : Type}
    (net : WordPort NQ NR) (probe : NQ) :
    AdversaryRequestCostBounded net bitsPort (storeReplyAdv (n := n) net probe) :=
  ⟨fun _ _ => (net.query probe).length + 1 + 0, .const _,
    fun _ _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private theorem not_steady_storeReplyAdv {n : ℕ} {NQ NR : Type}
    (net : WordPort NQ NR) (probe : NQ) {r : ℕ → NR} (hrInj : Function.Injective r) :
    ¬ SteadyAdversaryAdmissible net bitsPort (storeReplyAdv (n := n) net probe) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let st : ℕ → List Bool := fun k => (cert.codec 0 ∅).enc (net.reply (r k))
  let s₀ : (storeReplyAdv (n := n) net probe 0 ∅).State := ([] : List Bool)
  let req : (WordInterface.net bitsPort).Channel × List Bool := ((), [])
  let L := ((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []
  have hle (k : ℕ) : (st k).length ≤ L := by
    have hmem : (encBits [], st k) ∈ OracleComp.support
        (wordHandle (storeReplyAdv (n := n) net probe) (WordInterface.net net)
          (WordInterface.net bitsPort) cert.codec ⟨0, (net.reply (r k)).length, ∅⟩ req
          ((cert.codec 0 ∅).enc s₀)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [storeReplyAdv, StateT.run, s₀]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], net.reply (r k)),
        OracleComp.mem_supportWith_bind_iff.mpr ⟨r k,
          (WordInterface.net net).mem_support_lowerWith_query probe (r k) _ le_rfl, ?_⟩,
        rfl⟩
      rw [ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton_self _
    exact (cert.preserve _ req s₀ _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ _ []) _)
  exact Set.infinite_range_of_injective (f := st)
    (fun _ _ h => hrInj (net.reply.injective ((cert.codec 0 ∅).enc.injective h)))
    ((List.finite_length_le Bool L).subset (Set.range_subset_iff.mpr hle))

private noncomputable abbrev bcStoreReplyAdv :
    ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComBCCompNetQ 3) (MultiHComBCCompNetR 3) (List Bool) (List Bool) :=
  storeReplyAdv (multiHComBCRealNetPort 3) bcProbeQuery

/-- `bcStoreReplyAdv` is rejected by `multiHComWordOfBCExecCutSource.Eligible` (not steady), yet
accepted by `execCap_multiHComWordProtocolOfBC_of_cost` (for arbitrary `cap'`) and both closed
`IsPPT` output laws (at `bcCap` and `2 ^ κ`) for every static corruption set `C`. -/
private example (cap' : ℕ → ℕ) (C : Finset (Fin 3)) :
    let Z := bcSlotPollEnv 3 2 (R := List Bool) (fun κ => List.replicate κ true) [true]
    ¬ SteadyAdversaryAdmissible (multiHComBCRealNetPort 3) bitsPort bcStoreReplyAdv ∧
      ¬ (multiHComWordOfBCExecCutSource 3 bitsPort).Eligible bitsPort bcStoreReplyAdv ∧
      Computational.ExecCap (multiHComPartyPort 3) (multiHComBCCompNetPort 3) bitsPort
        (multiHComWordProtocolOfBC 3 cap') bcStoreReplyAdv C Z ∧
      IsPPT encBool (fun κ z => exec (multiHComWordProtocolOfBC 3 bcCap) bcStoreReplyAdv C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (fMultiHComWord 3 bcCap).toProtocol
        (compSim (multiHComSimWordOfBC 3 bcCap) bcStoreReplyAdv) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (multiHComWordProtocolOfBC 3 fun κ => 2 ^ κ)
        bcStoreReplyAdv C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (fMultiHComWord 3 fun κ => 2 ^ κ).toProtocol
        (compSim (multiHComSimWordOfBC 3 fun κ => 2 ^ κ) bcStoreReplyAdv) C Z κ z) := by
  have hq : ComputableInPolyTime (fun κ : ℕ => bitsPort.query (List.replicate κ true))
      encUnary encBits :=
    (show ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary by fun_prop).encoding_comp
  have hZ := bcSlotPollEnv_isPPT 3 2 hq [true]
  have hcost := bcSlotPollEnv_cost 3 2 hq [true]
  have hAppt := storeReplyAdv_isPPT (n := 3) (multiHComBCRealNetPort 3) bcProbeQuery
  have hAcost :=
    storeReplyAdv_requestCostBounded (n := 3) (multiHComBCRealNetPort 3) bcProbeQuery
  have hnot : ¬ SteadyAdversaryAdmissible (multiHComBCRealNetPort 3) bitsPort bcStoreReplyAdv :=
    not_steady_storeReplyAdv _ _ (r := fun k => .inl (some (.committed 0 k))) fun _ _ hr =>
      (MultiHComOutput.committed.inj (Option.some.inj (Sum.inl.inj hr))).2
  exact ⟨hnot, fun h => hnot h.2,
    execCap_multiHComWordProtocolOfBC_of_cost 3 cap' hAppt hAcost C _ hcost,
    isPPT_real_exec_multiHComWordOfBC_of_cost 3 bcCap_polyTime hAppt hAcost C hZ hcost,
    isPPT_ideal_exec_multiHComWordOfBC_of_cost 3 bcCap_polyTime hAppt hAcost C hZ hcost,
    isPPT_real_exec_multiHComWordOfBC_of_cost 3 ComputableInPolyTime.binary_two_pow
      hAppt hAcost C hZ hcost,
    isPPT_ideal_exec_multiHComWordOfBC_of_cost 3 ComputableInPolyTime.binary_two_pow
      hAppt hAcost C hZ hcost⟩

/-! #### Refuted `EmulatesOn` non-vacuity witness -/

/-- Broken three-party protocol that immediately forges `some (.committed 0 0)` on every party input
without any commitment or delivery. -/
private def forgeMultiHComBC3 :
    Protocol 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComBCCompNetQ 3) (MultiHComBCCompNetR 3) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle
      | .inl _ => fun _ => pure (some (.committed 0 0), PUnit.unit)
      | .inr _ => fun _ => pure (.inl .ack, PUnit.unit) }

/-- One-query environment asking honest party `2` for `.queryCommit 0 0` and returning `r.isSome`,
without activating the adversary. -/
private def bcQueryCommitEnv :
    Environment 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComBCRealQ 3) (MultiHComBCRealR 3) := fun _ _ => do
  let r ← ProbOracleComp.query
    (spec := execSpec 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComBCRealQ 3) (MultiHComBCRealR 3)) (.inl (2, .queryCommit 0 0))
  pure r.isSome

private theorem bcQueryCommitEnv_tests (C : Finset (Fin 3)) :
    (multiHComWordOfBCExecCutSource 3 (multiHComBCRealNetPort 3)).Tests (multiHComPartyPort 3)
      (multiHComBCRealNetPort 3) (dummyAdversary 3 _ _) C bcQueryCommitEnv := by
  let iE := WordInterface.exec (multiHComPartyPort 3) (multiHComBCRealNetPort 3)
  have hq := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (ComputableInPolyTime.const ((multiHComPartyPort 3).query ((2 : Fin 3), .queryCommit 0 0)))
    (show ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary by fun_prop)
  have _ := (multiHComPartyPort 3).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun u : List Bool =>
      ((multiHComPartyPort 3).replyDecoder.decode u).isSome) encBits encBool := by realize_ppt
  refine ⟨(hq.map hfin).congr fun _ _ o t => ?_,
    ⟨fun _ => ((multiHComPartyPort 3).query ((2 : Fin 3), .queryCommit 0 0)).length + 1 + 0,
      .const _, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩⟩
  apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
  dsimp only [bcQueryCommitEnv, ProbOracleComp.lowerWith, iE]
  rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
  rfl

/-- Refutation check: `forgeMultiHComBC3` does not emulate `fMultiHComWord 3 bcCap` under
`multiHComWordOfBCExecCutSource` and `multiHComExecCutTarget`, because `bcQueryCommitEnv`
distinguishes it from every simulator `S` with advantage `1` at `C = {0, 1}`. -/
private example :
    let port := multiHComBCRealNetPort 3
    ¬ Computational.EmulatesOn (multiHComPartyPort 3) port
      (multiHComWordOfBCExecCutSource 3 port) (multiHComExecCutTarget 3 bcCap port)
      forgeMultiHComBC3 (fMultiHComWord 3 bcCap).toProtocol := by
  intro port hem
  obtain ⟨S, w⟩ := hem _ (multiHComOfBCSource_eligible_dummy 3)
  have hneg := w.close {0, 1} bcQueryCommitEnv (bcQueryCommitEnv_tests {0, 1})
    bcUnaryDraw bcUnaryDraw_isPPTOn
  have h2 : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
  have hreal (κ : ℕ) (z : List Bool) :
      (exec forgeMultiHComBC3 (dummyAdversary 3 _ _) {0, 1} bcQueryCommitEnv κ z).eval =
        PMF.pure true := by
    rw [exec_dummyAdversary]
    simp only [Machine.run, Machine.link, bcQueryCommitEnv, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, corruptRouter_handle_inl_of_notMem _ _ h2,
      forgeMultiHComBC3, StateT.run]
    rfl
  have hideal (κ : ℕ) (z : List Bool) :
      (exec (fMultiHComWord 3 bcCap).toProtocol S {0, 1} bcQueryCommitEnv κ z).eval =
        PMF.pure false := by
    let F := corruptRouter ({0, 1} : Finset (Fin 3))
      ((fMultiHComWord 3 bcCap).toProtocol κ {0, 1})
    let L := liftAdversary (n := 3) (In := MultiHComInput 3) (Out := MultiHComOutput 3)
      (S κ {0, 1})
    let s₀ : F.State :=
      MultiHComWordState.init (bcCap κ) (decide ({0, 1} : Finset (Fin 3)).Nonempty)
    have hq : (F.handle (.inl (2, .queryCommit 0 0))).run s₀ = pure (none, s₀) :=
      congrArg (StateT.run · s₀)
        (corruptRouter_handle_inl_of_notMem {0, 1} _ h2 (.queryCommit 0 0))
    have hinner (a : L.State) :
        F.runFrom (Prod.fst <$> L.runFrom (bcQueryCommitEnv κ z) a) s₀ = pure (false, s₀) := by
      have h1 : L.runFrom (bcQueryCommitEnv κ z) a =
          (ProbOracleComp.query
            (spec := execSpec 3 (MultiHComInput 3) (MultiHComOutput 3)
              (RoutedNetQ 3 (MultiHComInput 3) (MultiHComBackdoor 3))
              (RoutedNetR (MultiHComOutput 3) (Option (MultiHComOutput 3))))
            (Sum.inl (2, .queryCommit 0 0)) >>= fun r => pure (r, a)) >>=
            fun x => pure (x.1.isSome, x.2) := by
        dsimp only [bcQueryCommitEnv]
        rw [Machine.runFrom_bind, Machine.runFrom_query]
        rfl
      rw [h1, Machine.runFrom_map, bind_assoc, Machine.runFrom_bind, Machine.runFrom_query, hq,
        pure_bind, pure_bind, Machine.runFrom_pure]
      exact map_pure _ _
    have hF : Machine.closeEval (F.link (L.link (bcQueryCommitEnv κ z))) = PMF.pure false := by
      dsimp only [Machine.link]
      have hinit : F.init.eval = PMF.pure s₀ := ProbComp.eval_pure s₀
      rw [Machine.closeEval_bind, Machine.closeEval_sample, hinit, PMF.pure_bind,
        Machine.closeEval_map, Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left,
        Machine.closeEval_bind, Machine.closeEval_sample]
      dsimp only
      have hc : (fun a : L.State =>
          Machine.closeEval (F.runFrom (Prod.fst <$> L.runFrom (bcQueryCommitEnv κ z) a) s₀)) =
          fun _ => PMF.pure (false, s₀) := funext fun a => by rw [hinner a, Machine.closeEval_pure]
      rw [hc, PMF.bind_const]
      exact PMF.pure_map _ _
    rw [exec_eq_exec_dummy, exec_dummyAdversary]
    exact hF
  refine Crypto.not_negligible_const one_ne_zero (Crypto.negligible_of_le hneg fun κ =>
    le_of_eq ?_)
  simp only [Computational.sampled, hreal, hideal, PMF.bind_const, Crypto.Game.advantage,
    Crypto.Game.succProbability, PMF.pure_apply, ↓reduceIte, Bool.true_eq_false]
  norm_num

/-! #### Target-hardening separation from the uncapped target (`#10521`) -/

/-- Concrete separation (`#10521`) at `n = 3`, `cap = bcCap`, and every static corruption set `C`
over `bitsPort`: the non-dummy `SteadyAdversaryAdmissible` echo-doubling adversary `doublingAdv` is
eligible for `multiHComWordOfBCExecCutSource` and satisfies the hardened admissible witness and both
closed `IsPPT` output laws against the bounded interactive `bcSlotPollEnv`. Against the iterated
`feedbackEnv`, however, the uncapped profiles `multiHComOfBCSource` and `multiHComTarget` allow both
`doublingAdv` and `S := compSim (multiHComSimWordOfBC 3 bcCap) doublingAdv` (with a witness from
`multiHComOfBCWitness_of_syncAbort`), whereas both `doublingAdv` and `S` violate
`Computational.AdversaryCap`, `multiHComExecCutTarget` rejects `(S, feedbackEnv)`, `feedbackEnv`
fails `HasPolyRequestCost` and `multiHComWordOfBCExecCutSource.Tests`, and no
`Computational.Witness` goes from `multiHComOfBCSource` to `multiHComExecCutTarget` for
`(doublingAdv, S)`. -/
private example (C : Finset (Fin 3)) :
    let A : ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComBCCompNetQ 3) (MultiHComBCCompNetR 3) (List Bool) (List Bool) := doublingAdv
    let S := compSim (multiHComSimWordOfBC 3 bcCap) A
    let Zok := bcSlotPollEnv 3 2 (R := List Bool) (fun κ => List.replicate κ true) [true]
    let fb : Environment 3 (MultiHComInput 3) (MultiHComOutput 3) (List Bool) (List Bool) :=
      feedbackEnv
    (multiHComWordOfBCExecCutSource 3 bitsPort).Eligible bitsPort A ∧
      (multiHComExecCutTarget 3 bcCap bitsPort).Tests (multiHComPartyPort 3) bitsPort S C Zok ∧
      Crypto.Negligible (fun κ => Crypto.Game.advantage
        (Computational.sampled (exec (multiHComWordProtocolOfBC 3 bcCap) A C Zok) bcUnaryDraw κ)
        (Computational.sampled (exec (fMultiHComWord 3 bcCap).toProtocol S C Zok) bcUnaryDraw κ)) ∧
      IsPPT encBool (fun κ z => exec (fMultiHComWord 3 bcCap).toProtocol S C Zok κ z) ∧
      IsPPT encBool (fun κ z => exec (multiHComWordProtocolOfBC 3 bcCap) A C Zok κ z) ∧
      (multiHComOfBCSource 3 bitsPort).Tests (multiHComPartyPort 3) bitsPort A C fb ∧
      Computational.Witness (multiHComPartyPort 3) bitsPort (multiHComOfBCSource 3 bitsPort)
        (multiHComTarget 3 (List Bool) (List Bool))
        (multiHComWordProtocolOfBC 3 bcCap) (fMultiHComWord 3 bcCap).toProtocol A S ∧
      (multiHComTarget 3 (List Bool) (List Bool)).Tests (multiHComPartyPort 3) bitsPort S C fb ∧
      ¬ Computational.AdversaryCap (multiHComPartyPort 3) (multiHComBCRealNetPort 3) bitsPort
        A C fb ∧
      ¬ Computational.AdversaryCap (multiHComPartyPort 3) (multiHComIdealNetPort 3) bitsPort
        S C fb ∧
      ¬ (multiHComExecCutTarget 3 bcCap bitsPort).Tests (multiHComPartyPort 3) bitsPort S C fb ∧
      ¬ HasPolyRequestCost (multiHComPartyPort 3) bitsPort fb ∧
      ¬ (multiHComWordOfBCExecCutSource 3 bitsPort).Tests (multiHComPartyPort 3) bitsPort A C fb ∧
      ¬ Nonempty (Computational.Witness (multiHComPartyPort 3) bitsPort
        (multiHComOfBCSource 3 bitsPort) (multiHComExecCutTarget 3 bcCap bitsPort)
        (multiHComWordProtocolOfBC 3 bcCap) (fMultiHComWord 3 bcCap).toProtocol A S) := by
  intro A S Zok fb
  have hA : (multiHComWordOfBCExecCutSource 3 bitsPort).Eligible bitsPort A :=
    ⟨doublingAdv_isPPT _, doublingAdv_steady _⟩
  have hq : ComputableInPolyTime (fun κ : ℕ => bitsPort.query (List.replicate κ true))
      encUnary encBits :=
    (show ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary by fun_prop).encoding_comp
  have hZok : Zok.IsPPT (multiHComPartyPort 3) bitsPort := bcSlotPollEnv_isPPT 3 2 hq [true]
  have hcostOk : HasPolyRequestCost (multiHComPartyPort 3) bitsPort Zok :=
    bcSlotPollEnv_cost 3 2 hq [true]
  have hfb := feedbackEnv_isPPT (multiHComPartyPort 3)
  have hNoRealCap : ¬ Computational.AdversaryCap (multiHComPartyPort 3) (multiHComBCRealNetPort 3)
      bitsPort A C fb :=
    not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, rfl⟩
  have hNoSimCap : ¬ Computational.AdversaryCap (multiHComPartyPort 3) (multiHComIdealNetPort 3)
      bitsPort S C fb :=
    not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, by
      simp only [S, A, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩
  have hNoTarget : ¬ (multiHComExecCutTarget 3 bcCap bitsPort).Tests (multiHComPartyPort 3)
      bitsPort S C fb :=
    fun h => hNoSimCap ((Computational.Profile.tests_execCut_iff _ _ _ _ S C fb).mp h).2.1
  have hNoCost : ¬ HasPolyRequestCost (multiHComPartyPort 3) bitsPort fb := fun hc =>
    hNoRealCap ((hA.1.liftAdversary (party := multiHComPartyPort 3)).replyCapOn_of_cost C fb hc)
  have hadm := multiHComWordOfBC_execCut_admissible_witness_of_syncAbort 3 bcCap_polyTime
    bcCap_polynomiallyBounded bitsPort hA
  exact ⟨hA,
    hadm.carry C Zok ⟨hZok, hcostOk⟩,
    hadm.close C Zok ⟨hZok, hcostOk⟩ bcUnaryDraw bcUnaryDraw_isPPTOn,
    isPPT_ideal_exec_multiHComWordOfBC_of_cost 3 bcCap_polyTime hA.1 hA.2.requestCostBounded C
      hZok hcostOk,
    isPPT_real_exec_multiHComWordOfBC_of_cost 3 bcCap_polyTime hA.1 hA.2.requestCostBounded C
      hZok hcostOk,
    ⟨hfb, trivial⟩,
    multiHComOfBCWitness_of_syncAbort 3 bcCap_polyTime bcCap_polynomiallyBounded bitsPort hA,
    ⟨hfb, trivial⟩, hNoRealCap, hNoSimCap, hNoTarget, hNoCost, fun h => hNoCost h.2,
    fun ⟨w⟩ => hNoTarget (w.carry C fb ⟨hfb, trivial⟩)⟩

end MultiHComWordOfBCExecCut

section MaliciousGMWCircuitFamilyOfBC

/-! ### Explicit-broadcast uniform circuit-family malicious GMW (`MaliciousGMWCircuitFamilyOfBC`) -/

open Cslib.Circuits Turing.MultiTapeTM

private def cfAndInputZeroProg (totalW : ℕ) (ht : 0 < totalW) :
    (m : ℕ) → m ≤ totalW → Program Boolean.signature totalW m
  | 0, _ => .empty
  | k + 1, hk =>
    (cfAndInputZeroProg totalW ht k (Nat.le_of_succ_le hk)).gate
      ⟨.and, fun s => if s = 0 then .input ⟨k, by omega⟩ else .input ⟨0, ht⟩⟩

private theorem code_cfAndInputZeroProg (totalW : ℕ) (ht : 0 < totalW) :
    ∀ (m : ℕ) (hm : m ≤ totalW),
      (cfAndInputZeroProg totalW ht m hm).code =
        (List.range m).map fun j => (Boolean.Op.and, [j, 0])
  | 0, _ => rfl
  | k + 1, hk => by
    rw [cfAndInputZeroProg, Program.code_gate,
      code_cfAndInputZeroProg totalW ht k (Nat.le_of_succ_le hk),
      List.range_succ, List.map_append, List.map_singleton]
    rfl

private abbrev cfWidth (κ : ℕ) : ℕ := κ + 1

private def cfGrowingAndFamily (n : ℕ) [NeZero n] (κ : ℕ) :
    Circuit Boolean.signature (n * cfWidth κ) (n * cfWidth κ) where
  size := n * (κ + 1)
  program := cfAndInputZeroProg (n * (κ + 1))
    (Nat.mul_pos (NeZero.pos n) (Nat.succ_pos κ)) (n * (κ + 1)) le_rfl
  outputs u := .gate ⟨u.val, u.isLt⟩

private theorem cfWidth_polyTime : ComputableInPolyTime cfWidth encUnary encUnary :=
  ComputableInPolyTime.unary_add' .id' (.const 1)

private theorem computable_cfGrowingAndFamily_code (n : ℕ) [NeZero n] :
    ComputableInPolyTime (fun κ => (cfGrowingAndFamily n κ).code) encUnary Boolean.encCode := by
  have hm : ComputableInPolyTime (fun κ : ℕ => n * (κ + 1)) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const n) cfWidth_polyTime
  have hgates : ComputableInPolyTime
      (fun κ : ℕ => (List.range (n * (κ + 1))).map fun j => (Boolean.Op.and, [j, 0]))
      encUnary (encList Boolean.encGate) :=
    ComputableInPolyTime.listTabulate hm
      ((ComputableInPolyTime.const Boolean.Op.and).prod
        (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp (.snd _ _))
          (.const [0])))
  have houts : ComputableInPolyTime
      (fun κ : ℕ => (List.range (n * (κ + 1))).map fun u => n * (κ + 1) + u)
      encUnary (encList encNat) :=
    ComputableInPolyTime.listTabulate hm
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (hm.comp (.fst _ _)) (.snd _ _)))
  refine (hgates.prod houts).of_enc_eq fun κ => congrArg Boolean.encCode (Prod.ext ?_ ?_)
  · simp only [cfGrowingAndFamily, Circuit.code, code_cfAndInputZeroProg]
  · refine List.ext_getElem
      (by simp only [cfGrowingAndFamily, Circuit.code, List.length_ofFn, List.length_map,
        List.length_range]) fun u _ _ => ?_
    simp only [cfGrowingAndFamily, Circuit.code, List.getElem_ofFn, List.getElem_map,
      List.getElem_range, Wire.toNat_gate]

private theorem gmwCircuitFamilyCap_cfGrowingAnd (n : ℕ) [NeZero n] (κ : ℕ) :
    gmwCircuitFamilyCap n cfWidth cfWidth (cfGrowingAndFamily n) κ = 6 * (n * (κ + 1)) + 2 := by
  rw [gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
    Circuit.length_code_fst]
  simp only [Circuit.code, List.length_ofFn, cfGrowingAndFamily, cfWidth]
  omega

private theorem cfBCErr_growingAnd_20 :
    (0 < authGMWWordErr 2 (gmwCircuitFamilyCap 2 cfWidth cfWidth (cfGrowingAndFamily 2)) 20 ∧
      authGMWWordErr 2 (gmwCircuitFamilyCap 2 cfWidth cfWidth (cfGrowingAndFamily 2)) 20 < 1) ∧
    (0 < authGMWWordErr 3 (gmwCircuitFamilyCap 3 cfWidth cfWidth (cfGrowingAndFamily 3)) 20 ∧
      authGMWWordErr 3 (gmwCircuitFamilyCap 3 cfWidth cfWidth (cfGrowingAndFamily 3)) 20 < 1) := by
  simp only [authGMWWordErr, gmwCircuitFamilyCap_cfGrowingAnd]
  norm_num

/-- Computable instantiation of `maliciousGMWCircuitFamilyProtocolOfBC` (no `noncomputable`). -/
private def cfBCProto3 :
    Protocol 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWBCRealQ 3) (Unit ⊕ AuthGMWBCRealR 3) :=
  maliciousGMWCircuitFamilyProtocolOfBC 3 cfWidth cfWidth (cfGrowingAndFamily 3)

/-- Computable instantiation of `maliciousGMWCircuitFamilySimOfBC` (no `noncomputable`). -/
private def cfBCSim3 :
    Adversary 3
      (RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWBCRealR 3))
      (GMWCircuitFamilyIdealQ 3) (GMWCircuitFamilyIdealR 3) :=
  maliciousGMWCircuitFamilySimOfBC 3 cfWidth cfWidth (cfGrowingAndFamily 3)

/-- Explicit slot-`0` `fMultiBCWord` broadcast query inside `maliciousGMWCircuitFamilyOfBC`. -/
private def cfBCSlot0Query (n : ℕ) [NeZero n] :
    RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ n) :=
  .inr (.inr (.inr (.sub 0 (.inl (0, (⟨1, 0⟩, .broadcast [true]))))))

/-- Outer `AuthGMWBCNetQ.recv` scheduling query polling an `openReady` broadcast slot. -/
private def cfBCRecvQuery (n : ℕ) [NeZero n] :
    RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ n) :=
  .inr (.inr (.inr (.outer (.recv 0 (.openReady 0 1 0)))))

/-- Routed port round-trips and slot-wire separation at `n = 1` (`pairCount 1 = 0`) and `n = 3`
(`pairCount 3 = 3`), covering party input, outer `Unit`, `AuthGMWBCNetQ.recv`, slot-`0`
`fMultiBCWord`, slot-`1` `fMultiHComWord`, and slot-`2` pairwise `fHComMulWord`. -/
private example :
    let p1 := maliciousGMWCircuitFamilyOfBCRealNetPort 1
    let p3 := maliciousGMWCircuitFamilyOfBCRealNetPort 3
    let qUnit1 : RoutedNetQ 1 (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ 1) := .inr (.inl ())
    let qMH1 : RoutedNetQ 1 (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ 1) :=
      .inr (.inr (.inr (.sub (0 : Fin (pairCount 1 + 1)).succ (.inl (0, .queryCommit 0 2)))))
    let qMH3 : RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ 3) :=
      .inr (.inr (.inr (.sub (0 : Fin (pairCount 3 + 1)).succ (.inl (1, .queryCommit 0 2)))))
    let qMul3 : RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ 3) :=
      .inr (.inr (.inr (.sub (⟨0, by decide⟩ : Fin (pairCount 3)).succ.succ
        (.inl (1, .queryMul 4)))))
    p1.queryDecoder.decode (p1.query (.inl (0, .input [true, false]))) =
        .inl (0, .input [true, false]) ∧
      p1.queryDecoder.decode (p1.query qUnit1) = qUnit1 ∧
      p1.queryDecoder.decode (p1.query (cfBCSlot0Query 1)) = cfBCSlot0Query 1 ∧
      p1.queryDecoder.decode (p1.query (cfBCRecvQuery 1)) = cfBCRecvQuery 1 ∧
      p1.queryDecoder.decode (p1.query qMH1) = qMH1 ∧
      p3.queryDecoder.decode (p3.query (cfBCSlot0Query 3)) = cfBCSlot0Query 3 ∧
      p3.queryDecoder.decode (p3.query qMH3) = qMH3 ∧
      p3.queryDecoder.decode (p3.query qMul3) = qMul3 ∧
      p3.query (cfBCSlot0Query 3) ≠ p3.query qMH3 ∧
      p3.query (cfBCSlot0Query 3) ≠ p3.query qMul3 ∧
      p3.query qMH3 ≠ p3.query qMul3 := by
  intro p1 p3 qUnit1 qMH1 qMH3 qMul3
  refine ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, Decoder.decode_enc _ _, ?_, ?_, ?_⟩
  · intro h
    have h' := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (p3.query.injective h)))
    injection h' with hi
    exact Fin.succ_ne_zero _ hi.symm
  · intro h
    have h' := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (p3.query.injective h)))
    injection h' with hi
    exact Fin.succ_ne_zero _ hi.symm
  · intro h
    have h' := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (p3.query.injective h)))
    injection h' with hi
    exact Fin.succ_ne_zero _ (Fin.succ_inj.mp hi).symm

private theorem cfBC_certificates (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    let C := cfGrowingAndFamily n
    let port := maliciousGMWCircuitFamilyOfBCRealNetPort n
    let P := maliciousGMWCircuitFamilyProtocolOfBC n cfWidth cfWidth C
    let F := (fsfeCircuitFamily n cfWidth cfWidth C).toProtocol
    let Sim := maliciousGMWCircuitFamilySimOfBC n cfWidth cfWidth C
    P.IsPPT (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWBCRealNetPort n)) ∧
      Sim.IsPPT (sfeFamilyIdealNetPort n) port ∧
      (compSim Sim (dummyAdversary n _ _)).IsPPT (sfeFamilyIdealNetPort n) port ∧
      Computational.ConcreteEmulates (maliciousGMWCircuitFamilyOfBCRuntimeSource n ctl)
        (maliciousGMWCircuitFamilyRuntimeTarget n ctl) P F (fun _ b => b)
        (fun κ _ => authGMWWordErr n (gmwCircuitFamilyCap n cfWidth cfWidth C) κ) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyOfBCSource n ctl)
        (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) P F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyOfBCExecCutSource n ctl)
        (maliciousGMWCircuitFamilyExecCutTarget n cfWidth cfWidth C ctl) P F ∧
      Crypto.Negligible (authGMWWordErr n (gmwCircuitFamilyCap n cfWidth cfWidth C)) := by
  intro C port P F Sim
  have hC := computable_cfGrowingAndFamily_code n
  exact ⟨maliciousGMWCircuitFamilyProtocolOfBC_isPPT n C cfWidth_polyTime hC,
    maliciousGMWCircuitFamilySimOfBC_isPPT n C cfWidth_polyTime hC,
    isPPT_compSim_maliciousGMWCircuitFamilySimOfBC n C cfWidth_polyTime hC
      (maliciousGMWCircuitFamilyOfBCSource_eligible_dummy n).2,
    maliciousGMWCircuitFamilyOfBC_concreteEmulates_of_syncBarrier n C cfWidth_polyTime hC ctl,
    maliciousGMWCircuitFamilyOfBC_emulatesOn_admissible_of_syncBarrier n C cfWidth_polyTime hC ctl,
    maliciousGMWCircuitFamilyOfBC_emulatesOn_execCut_admissible_of_syncBarrier n C cfWidth_polyTime
      hC ctl,
    negligible_authGMWWordErr n
      (computableInPolyTime_gmwCircuitFamilyCap_unary n cfWidth_polyTime hC).polynomiallyBounded⟩

/-- Strict-PPT and emulation certificates across `n = 1, 2, 3` over an arbitrary control port, plus
asymmetric zero-output-width (`wIn = κ + 1, wOut = 0`) and zero-width (`wIn = wOut = 0`) uniform
families at `n = 2` and `n = 1`. -/
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    let z0 : ℕ → ℕ := fun _ => 0
    let C2 : (κ : ℕ) → Circuit Boolean.signature (2 * cfWidth κ) (2 * z0 κ) :=
      fun _ => ⟨.empty, fun u => absurd u.isLt (by simp [z0])⟩
    let C1 : (κ : ℕ) → Circuit Boolean.signature (1 * z0 κ) (1 * z0 κ) :=
      fun _ => ⟨.empty, fun u => absurd u.isLt (by simp [z0])⟩
    (cfGrowingAndFamily 3 2).size = 9 ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
        (maliciousGMWCircuitFamilyOfBCExecCutSource 2 ctl)
        (maliciousGMWCircuitFamilyExecCutTarget 2 cfWidth z0 C2 ctl)
        (maliciousGMWCircuitFamilyProtocolOfBC 2 cfWidth z0 C2)
        (fsfeCircuitFamily 2 cfWidth z0 C2).toProtocol ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 1) ctl
        (maliciousGMWCircuitFamilyOfBCExecCutSource 1 ctl)
        (maliciousGMWCircuitFamilyExecCutTarget 1 z0 z0 C1 ctl)
        (maliciousGMWCircuitFamilyProtocolOfBC 1 z0 z0 C1)
        (fsfeCircuitFamily 1 z0 z0 C1).toProtocol ∧
      cfBCProto3.IsPPT (sfeFamilyPartyPort 3)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWBCRealNetPort 3)) ∧
      cfBCSim3.IsPPT (sfeFamilyIdealNetPort 3) (maliciousGMWCircuitFamilyOfBCRealNetPort 3) := by
  intro z0 C2 C1
  have hC2 : ComputableInPolyTime (fun κ => (C2 κ).code) encUnary Boolean.encCode :=
    (ComputableInPolyTime.const (([], []) : Cslib.Complexity.CircuitCode)).of_enc_eq fun _ => rfl
  have hC1 : ComputableInPolyTime (fun κ => (C1 κ).code) encUnary Boolean.encCode :=
    (ComputableInPolyTime.const (([], []) : Cslib.Complexity.CircuitCode)).of_enc_eq fun _ => rfl
  have h3 := cfBC_certificates 3 ctl
  exact ⟨rfl,
    maliciousGMWCircuitFamilyOfBC_emulatesOn_execCut_admissible_of_syncBarrier 2 C2
      cfWidth_polyTime hC2 ctl,
    maliciousGMWCircuitFamilyOfBC_emulatesOn_execCut_admissible_of_syncBarrier 1 C1
      (.const 0) hC1 ctl,
    h3.1, h3.2.1⟩

private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :=
  And.intro (cfBC_certificates 1 ctl)
    (And.intro (cfBC_certificates 2 ctl) (cfBC_certificates 3 ctl))

/-- `n = 0` and `n = 1` exact zero-error boundaries (including exponential `wOut κ = 2 ^ κ` at
`n = 0`, arbitrary non-uniform circuit family at `n = 1` exercising the `pairCount 1 = 0`
`authGMWSimWordOfBC` path, and emptiness of total party `WordPort` at `n = 0`). -/
private example {AdvQ AdvR : Type} (wIn1 wOut1 : ℕ → ℕ)
    (C1 : (k : ℕ) → Circuit Boolean.signature (1 * wIn1 k) (1 * wOut1 k))
    (A0 : ExecAdversary 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWBCRealQ 0) (Unit ⊕ AuthGMWBCRealR 0) AdvQ AdvR)
    (Z0 : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (ZD0 : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 0 (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ 0))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWBCRealR 0)))
    (A1 : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWBCRealQ 1) (Unit ⊕ AuthGMWBCRealR 1) AdvQ AdvR)
    (Z1 : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (Cset0 : Finset (Fin 0)) (Cset1 : Finset (Fin 1)) (κ : ℕ) (z : List Bool) :
    let wIn0 : ℕ → ℕ := fun _ => 0
    let wOut0 : ℕ → ℕ := fun k => 2 ^ k
    let C0 : (k : ℕ) → Circuit Boolean.signature (0 * wIn0 k) (0 * wOut0 k) :=
      fun _ => ⟨.empty, fun u => absurd u.isLt (by simp)⟩
    let P0 := maliciousGMWCircuitFamilyProtocolOfBC 0 wIn0 wOut0 C0
    let F0 := (fsfeCircuitFamily 0 wIn0 wOut0 C0).toProtocol
    let S0 := maliciousGMWCircuitFamilySimOfBC 0 wIn0 wOut0 C0
    let P1 := maliciousGMWCircuitFamilyProtocolOfBC 1 wIn1 wOut1 C1
    let F1 := (fsfeCircuitFamily 1 wIn1 wOut1 C1).toProtocol
    let S1 := maliciousGMWCircuitFamilySimOfBC 1 wIn1 wOut1 C1
    authGMWWordErr 0 (gmwCircuitFamilyCap 0 wIn0 wOut0 C0) κ = 0 ∧
      authGMWWordErr 1 (gmwCircuitFamilyCap 1 wIn1 wOut1 C1) κ = 0 ∧
      advantage P0 F0 (dummyAdversary 0 _ _) S0 Cset0 ZD0 κ z = 0 ∧
      (exec P0 A0 Cset0 Z0 κ z).eval = (exec F0 (compSim S0 A0) Cset0 Z0 κ z).eval ∧
      (exec P1 A1 Cset1 Z1 κ z).eval = (exec F1 (compSim S1 A1) Cset1 Z1 κ z).eval ∧
      Crypto.Negligible (authGMWWordErr 0 (gmwCircuitFamilyCap 0 wIn0 wOut0 C0)) ∧
      IsEmpty (WordPort (Fin 0 × SFEInput (List Bool)) (Option (SFEOutput (List Bool)))) := by
  intro wIn0 wOut0 C0 P0 F0 S0 P1 F1 S1
  have h0D := advantage_maliciousGMWCircuitFamilyOfBC_dummy_le 0 wIn0 wOut0 C0 Cset0 ZD0 κ z
  have h0A := advantage_maliciousGMWCircuitFamilyOfBC_compSim_le 0 wIn0 wOut0 C0 A0 Cset0 Z0 κ z
  have h1A := advantage_maliciousGMWCircuitFamilyOfBC_compSim_le 1 wIn1 wOut1 C1 A1 Cset1 Z1 κ z
  have hc1 : Cset1.card * (1 - Cset1.card) = 0 := by
    rcases Cset1.card with _ | _ <;> simp
  simp only [Nat.zero_sub, Nat.cast_zero, mul_zero, zero_mul] at h0D h0A
  simp only [hc1, Nat.cast_zero, mul_zero, zero_mul] at h1A
  exact ⟨by simp [authGMWWordErr], by simp [authGMWWordErr],
    le_antisymm h0D zero_le,
    Crypto.Game.advantage_eq_zero_iff.mp (le_antisymm h0A zero_le),
    Crypto.Game.advantage_eq_zero_iff.mp (le_antisymm h1A zero_le),
    negligible_authGMWWordErr 0 ((PolynomiallyBounded.const 2).mono_of_le fun _ => by
      simp [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, C0]),
    ⟨fun p => (p.queryDecoder.decode []).1.elim0⟩⟩

/-- Pointwise bounds across all eight corruption sets at `n = 3`: exact zero error (and exact `PMF`
equality) at `∅` and `Finset.univ` for an arbitrary non-uniform circuit family; sharp
`Cset`-dependent bound strictly tighter than `authGMWWordErr` on all six partial corruption sets
(including non-downward-closed `{1}` and dishonest majority `{1, 2}`); and non-negligibility of
`authGMWWordErr` on an exponential-input-width family `wIn κ = 2 ^ κ`. -/
private example {AdvQ AdvR : Type} (wIn wOut : ℕ → ℕ)
    (C : (k : ℕ) → Circuit Boolean.signature (3 * wIn k) (3 * wOut k))
    (A : ExecAdversary 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWBCRealQ 3) (Unit ⊕ AuthGMWBCRealR 3) AdvQ AdvR)
    (Z : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    let P := maliciousGMWCircuitFamilyProtocolOfBC 3 wIn wOut C
    let F := (fsfeCircuitFamily 3 wIn wOut C).toProtocol
    let S := maliciousGMWCircuitFamilySimOfBC 3 wIn wOut C
    let cap3 := gmwCircuitFamilyCap 3 cfWidth cfWidth (cfGrowingAndFamily 3)
    let Cexp : (k : ℕ) → Circuit Boolean.signature (3 * 2 ^ k) (3 * 0) :=
      fun _ => ⟨.empty, fun u => absurd u.isLt (by simp)⟩
    (exec P A ∅ Z κ z).eval = (exec F (compSim S A) ∅ Z κ z).eval ∧
      (exec P A Finset.univ Z κ z).eval = (exec F (compSim S A) Finset.univ Z κ z).eval ∧
      (∀ Cset ∈ ([{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}] : List (Finset (Fin 3))),
        advantage cfBCProto3 (fsfeCircuitFamily 3 cfWidth cfWidth (cfGrowingAndFamily 3)).toProtocol
            A (compSim cfBCSim3 A) Cset Z κ z ≤
          (cap3 κ : ℝ≥0) * ((2 * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) ∧
        (cap3 κ : ℝ≥0) * ((2 * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) <
          authGMWWordErr 3 cap3 κ) ∧
      ¬ Crypto.Negligible
        (authGMWWordErr 3 (gmwCircuitFamilyCap 3 (fun k => 2 ^ k) (fun _ => 0) Cexp)) := by
  intro P F S cap3 Cexp
  have he := advantage_maliciousGMWCircuitFamilyOfBC_compSim_le 3 wIn wOut C A ∅ Z κ z
  have hu := advantage_maliciousGMWCircuitFamilyOfBC_compSim_le 3 wIn wOut C A Finset.univ Z κ z
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul] at he
  simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Nat.cast_zero, mul_zero,
    zero_mul] at hu
  refine ⟨Crypto.Game.advantage_eq_zero_iff.mp (le_antisymm he zero_le),
    Crypto.Game.advantage_eq_zero_iff.mp (le_antisymm hu zero_le), fun Cset hCset => ?_,
    fun hneg => ?_⟩
  · have hprod : Cset.card * (3 - Cset.card) = 2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hCset
      rcases hCset with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine ⟨by
      have hadv := advantage_maliciousGMWCircuitFamilyOfBC_compSim_le
        3 cfWidth cfWidth (cfGrowingAndFamily 3) A Cset Z κ z
      rw [hprod] at hadv
      dsimp only [cfBCProto3, cfBCSim3, cap3]
      exact hadv, ?_⟩
    have hcapPos : (0 : ℝ≥0) < (cap3 κ : ℝ≥0) := by
      dsimp only [cap3]
      rw [gmwCircuitFamilyCap_cfGrowingAnd]
      positivity
    have hpowPos : (0 : ℝ≥0) < (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by positivity
    have hmid : ((2 * (κ + 5) : ℕ) : ℝ≥0) < ((3 * (3 - 1) * (κ + 5) : ℕ) : ℝ≥0) := by
      exact_mod_cast (show 2 * (κ + 5) < 3 * (3 - 1) * (κ + 5) by omega)
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hmid hcapPos) hpowPos
  · refine Crypto.not_negligible_const one_ne_zero (Crypto.negligible_of_le hneg fun k => ?_)
    have hcap : 2 ^ (k + 1) ≤ gmwCircuitFamilyCap 3 (fun j => 2 ^ j) (fun _ => 0) Cexp k := by
      simp only [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, Cexp, pow_succ]
      omega
    have h1 : (2 : ℝ≥0) ^ (k + 1) ≤
        (gmwCircuitFamilyCap 3 (fun j => 2 ^ j) (fun _ => 0) Cexp k : ℝ≥0) := by
      exact_mod_cast hcap
    have h2 : (1 : ℝ≥0) ≤ ((3 * (3 - 1) * (k + 5) : ℕ) : ℝ≥0) := by
      exact_mod_cast (show 1 ≤ 3 * (3 - 1) * (k + 5) by omega)
    calc (1 : ℝ≥0) = (2 : ℝ≥0) ^ (k + 1) * 1 * (2 : ℝ≥0)⁻¹ ^ (k + 1) := by
            rw [mul_one, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul' h1 h2) zero_le

private theorem computable_sfeFamilyParty_input {n : ℕ} [NeZero n] {α : Type}
    {enc : α ↪ List Bool} {val : α → List Bool}
    (hval : ComputableInPolyTime val enc encBits) (i : Fin n) :
    ComputableInPolyTime (fun a => (i, SFEInput.input (val a))) enc
      (sfeFamilyPartyPort n).query :=
  (ComputableInPolyTime.const i).prod
    (((ComputableInPolyTime.optionSome encBits).comp hval).of_enc_eq fun _ => rfl)

private theorem computable_cfBCReal_input (n : ℕ) [NeZero n] (i : Fin n) :
    ComputableInPolyTime (fun κ : ℕ =>
      (maliciousGMWCircuitFamilyOfBCRealNetPort n).query
        (.inl (i, .input (List.replicate (κ + 1) true)))) encUnary encBits :=
  ((ComputableInPolyTime.sumInl (sfeFamilyPartyPort n).query
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWBCRealNetPort n)).query).comp
    (computable_sfeFamilyParty_input cfWidth_polyTime.encoding_comp i)).encoding_comp

/-- Interactive six-query environment scaling in both `κ` and `z.length`: submits a valid
`(κ + 1)`-bit input carrying `z.headD false` on party `i`, submits `z` itself on party `i`
(exercising duplicate/wrong-length input handling and `z`-dependent request cost), sends a
`κ`-dependent control query `q κ` plus two fixed control queries `q₁, q₂`, and polls party `i`. -/
private def cfBCPollEnv (n : ℕ) (i : Fin n) {Q R : Type}
    (q : ℕ → Q) (q₁ q₂ : Q) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R)
    (.inl (i, .input (z.headD false :: List.replicate κ true)))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inl (i, .input z))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inr (q κ))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inr q₁)
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inr q₂)
  let o ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inl (i, .query))
  pure (o.isSome || z.headD false)

private theorem cfBCPollEnv_isPPT (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (ctl : WordPort Q R) {q : ℕ → Q}
    (hq : ComputableInPolyTime (fun κ => ctl.query (q κ)) encUnary encBits) (q₁ q₂ : Q) :
    (cfBCPollEnv n i q q₁ q₂).IsPPT (sfeFamilyPartyPort n) ctl := by
  let iE := WordInterface.exec (sfeFamilyPartyPort n) ctl
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hκ : ComputableInPolyTime EnvParam.secParam encEnvParam encUnary := by fun_prop
  have hz : ComputableInPolyTime EnvParam.aux encEnvParam encBits := by fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeFamilyParty_input (hb.encoding_comp.bitsAppend hκ.encoding_comp) i).encoding_comp
    hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeFamilyParty_input hz i).encoding_comp hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) (hq.comp hκ) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (ctl.query q₁)) hlim
  have hq₅ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (ctl.query q₂)) hlim
  have hq₆ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort n).query (i, .query))) hlim
  have _ := (sfeFamilyPartyPort n).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfeFamilyPartyPort n).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.seq (hq₅.seq (hq₆.bind_with
    (second := fun e u => pure (((sfeFamilyPartyPort n).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn)))))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [cfBCPollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem cfBCPollEnv_hasPolyCost (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (ctl : WordPort Q R) {q : ℕ → Q}
    (hq : ComputableInPolyTime (fun κ => ctl.query (q κ)) encUnary encBits) (q₁ q₂ : Q) :
    HasPolyRequestCost (sfeFamilyPartyPort n) ctl (cfBCPollEnv n i q q₁ q₂) := by
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have hk : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 true)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.fst encUnary encBits).encoding_comp
  have hw : ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2.headD false :: List.replicate p.1 true)
      (encProd encUnary encBits) encBits :=
    (hb.encoding_comp.bitsAppend hk).of_enc_eq fun _ => rfl
  have _ := (computable_sfeFamilyParty_input hw i).encoding_comp
  have _ := (computable_sfeFamilyParty_input
    (ComputableInPolyTime.snd encUnary encBits) i).encoding_comp
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool => ctl.query (q p.1))
      (encProd encUnary encBits) encBits := hq.comp (.fst encUnary encBits)
  exact ⟨fun p =>
      ((sfeFamilyPartyPort n).query (i, .input (p.2.headD false ::
        List.replicate p.1 true))).length + 1 +
      ((((sfeFamilyPartyPort n).query (i, .input p.2)).length + 1) +
      (((ctl.query (q p.1)).length + 1) +
      (((ctl.query q₁).length + 1) +
      (((ctl.query q₂).length + 1) +
      ((((sfeFamilyPartyPort n).query (i, .query)).length + 1) + 0))))),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ =>
                (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private abbrev cfBCRealPollEnv (n : ℕ) [NeZero n] (i : Fin n) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWBCRealR n)) :=
  cfBCPollEnv n i (fun κ => .inl (0, .input (List.replicate (κ + 1) true)))
    (cfBCSlot0Query n) (cfBCRecvQuery n)

/-- `cfBCRealPollEnv 3 2` genuinely scales in both `κ` and `z`: neither
`κ ↦ cfBCRealPollEnv 3 2 κ []` nor `z ↦ cfBCRealPollEnv 3 2 0 z` has any constant
`WordInterface.requestCost` bound. -/
private example :
    let cost := (WordInterface.exec (sfeFamilyPartyPort 3)
      (maliciousGMWCircuitFamilyOfBCRealNetPort 3)).requestCost
    (¬ ∃ K, ∀ κ, OracleComp.IsCostBounded cost (cfBCRealPollEnv 3 2 κ []) K) ∧
      (¬ ∃ K, ∀ z, OracleComp.IsCostBounded cost (cfBCRealPollEnv 3 2 0 z) K) := by
  intro cost
  have hlen (v : List Bool) :
      v.length ≤ ((sfeFamilyPartyPort 3).query ((2 : Fin 3), .input v)).length := by
    change v.length ≤ (encProd (encFinEnum (Fin 3)) sfeFamilyInputPort.query (2, .input v)).length
    rw [length_encProd]
    change v.length ≤ _ + (true :: v).length
    simp only [List.length_cons]
    omega
  refine ⟨fun ⟨K, hK⟩ => ?_, fun ⟨K, hK⟩ => ?_⟩
  · have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (hK K)).1
    have hv := hlen (([] : List Bool).headD false :: List.replicate K true)
    dsimp only [cost, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, Sum.elim_inr, Sum.elim_inl] at h1
    simp only [List.length_cons, List.length_replicate] at hv
    omega
  · have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp
      ((OracleComp.IsCostBounded.liftBind_iff.mp (hK (List.replicate K true))).2 none)).1
    have hv := hlen (List.replicate K true)
    dsimp only [cost, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, Sum.elim_inr, Sum.elim_inl] at h2
    simp only [List.length_replicate] at hv
    omega

/-- Positive `RuntimeBudget`, uncapped asymptotic, and `Profile.execCut` instantiation on the
`(κ, z)`-scaling `cfBCRealPollEnv` and `bcUnaryDraw` at `n = 3` (all `Cset : Finset (Fin 3)`), with
`0 < err < 1` at `κ = 20`, both closed `IsPPT` output laws, and zero-state `RuntimeBudget`
rejection (for both `env` and `sampler`). -/
private example (Cset : Finset (Fin 3)) (f : ℕ → List Bool → Bool) :
    let C := cfGrowingAndFamily 3
    let port := maliciousGMWCircuitFamilyOfBCRealNetPort 3
    let P := maliciousGMWCircuitFamilyProtocolOfBC 3 cfWidth cfWidth C
    let F := (fsfeCircuitFamily 3 cfWidth cfWidth C).toProtocol
    let Sim := maliciousGMWCircuitFamilySimOfBC 3 cfWidth cfWidth C
    let D := dummyAdversary 3
      (RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWBCRealR 3))
    let Z := cfBCRealPollEnv 3 2
    let err := authGMWWordErr 3 (gmwCircuitFamilyCap 3 cfWidth cfWidth C)
    let advD (κ : ℕ) := Crypto.Game.advantage
      (Computational.sampled (exec P D Cset Z) bcUnaryDraw κ)
      (Computational.sampled (exec F Sim Cset Z) bcUnaryDraw κ)
    let advC (κ : ℕ) := Crypto.Game.advantage
      (Computational.sampled (exec P D Cset Z) bcUnaryDraw κ)
      (Computational.sampled (exec F (compSim Sim D) Cset Z) bcUnaryDraw κ)
    let badEnv : Computational.RuntimeBudget := ⟨⟨1, 0, 1⟩, ⟨1, 1, 1⟩, 0, 0⟩
    let badSmp : Computational.RuntimeBudget := ⟨⟨1, 1, 1⟩, ⟨1, 0, 1⟩, 0, 0⟩
    (∃ b, Computational.RuntimeBudget.IsPolynomial b ∧
      ∀ κ, (maliciousGMWCircuitFamilyRuntimeTarget 3 port).tester κ (b κ) Sim Cset Z
          bcUnaryDraw ∧ advD κ ≤ err κ ∧ advC κ ≤ err κ) ∧
      0 < err 20 ∧ advD 20 < 1 ∧ Crypto.Negligible advD ∧ Crypto.Negligible advC ∧
      (maliciousGMWCircuitFamilyExecCutTarget 3 cfWidth cfWidth C port).Tests
        (sfeFamilyPartyPort 3) port Sim Cset Z ∧
      (maliciousGMWCircuitFamilyExecCutTarget 3 cfWidth cfWidth C port).Tests
        (sfeFamilyPartyPort 3) port (compSim Sim D) Cset Z ∧
      Computational.ExecCap (sfeFamilyPartyPort 3)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWBCRealNetPort 3))
        port P D Cset (fun κ z => pure (f κ z)) ∧
      IsPPT encBool (fun κ z => exec F (compSim Sim D) Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec P D Cset Z κ z) ∧
      ¬ (maliciousGMWCircuitFamilyOfBCRuntimeSource 3 port).tester 0 badEnv D Cset Z bcUnaryDraw ∧
      ¬ (maliciousGMWCircuitFamilyOfBCRuntimeSource 3 port).tester 0 badSmp D Cset Z
        bcUnaryDraw := by
  intro C port P F Sim D Z err advD advC badEnv badSmp
  have hC := computable_cfGrowingAndFamily_code 3
  have hD := maliciousGMWCircuitFamilyOfBCSource_eligible_dummy 3
  have hq := computable_cfBCReal_input 3 0
  have hZppt : Z.IsPPT (sfeFamilyPartyPort 3) port := cfBCPollEnv_isPPT 3 2 port hq _ _
  have hZcost : HasPolyRequestCost (sfeFamilyPartyPort 3) port Z :=
    cfBCPollEnv_hasPolyCost 3 2 port hq _ _
  obtain ⟨b, hbPoly, hbFloor, hbRun⟩ :=
    Computational.exists_polyRuntimeSchedule hZppt bcUnaryDraw_isPPTOn (fun _ => 0) (.const 0)
  have wcD := maliciousGMWCircuitFamilyOfBC_dummy_concreteWitness_of_syncBarrier 3 C
    cfWidth_polyTime hC
  have wcA := maliciousGMWCircuitFamilyOfBC_concreteWitness_of_syncBarrier 3 C
    cfWidth_polyTime hC port hD
  have wD := maliciousGMWCircuitFamilyOfBC_dummy_witness_of_syncBarrier 3 C cfWidth_polyTime hC
  have wA := maliciousGMWCircuitFamilyOfBC_witness_of_syncBarrier 3 C cfWidth_polyTime hC port hD
  have weD := maliciousGMWCircuitFamilyOfBC_execCut_dummy_witness_of_syncBarrier 3 C
    cfWidth_polyTime hC
  have weA := maliciousGMWCircuitFamilyOfBC_execCut_admissible_witness_of_syncBarrier 3 C
    cfWidth_polyTime hC port hD
  have htest (κ : ℕ) : (maliciousGMWCircuitFamilyOfBCRuntimeSource 3 port).tester κ (b κ) D Cset Z
      bcUnaryDraw := ⟨trivial, hbFloor κ, hbRun κ⟩
  have hcostF : HasPolyRequestCost (sfeFamilyPartyPort 3) port (fun κ z => pure (f κ z)) :=
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  dsimp only [advD, advC, err, P, F, Sim, D]
  have h20 := wcD.bound 20 (b 20) Cset Z bcUnaryDraw (htest 20)
  exact ⟨⟨b, hbPoly, fun κ =>
      ⟨wcD.carry κ (b κ) Cset Z bcUnaryDraw (htest κ),
        wcD.bound κ (b κ) Cset Z bcUnaryDraw (htest κ),
        wcA.bound κ (b κ) Cset Z bcUnaryDraw (htest κ)⟩⟩,
    cfBCErr_growingAnd_20.2.1,
    h20.trans_lt cfBCErr_growingAnd_20.2.2,
    wD.close Cset Z ⟨hZppt, trivial⟩ bcUnaryDraw bcUnaryDraw_isPPTOn,
    wA.close Cset Z ⟨hZppt, trivial⟩ bcUnaryDraw bcUnaryDraw_isPPTOn,
    weD.carry Cset Z ⟨hZppt, hZcost⟩,
    weA.carry Cset Z ⟨hZppt, hZcost⟩,
    execCap_maliciousGMWCircuitFamilyProtocolOfBC_of_cost 3 C cfWidth_polyTime hC hD.1
      hD.2.requestCostBounded Cset hcostF,
    isPPT_ideal_exec_maliciousGMWCircuitFamilyOfBC_of_cost 3 C cfWidth_polyTime hC hD.1
      hD.2.requestCostBounded Cset hZppt hZcost,
    isPPT_real_exec_maliciousGMWCircuitFamilyOfBC_of_cost 3 C cfWidth_polyTime hC hD.1
      hD.2.requestCostBounded Cset hZppt hZcost,
    fun h => Computational.not_withinEnvControlTime_zero_states h.2.2.1,
    fun h => Computational.not_withinSamplerControlTime_zero_states h.2.2.2.1⟩

/-- Positive `n = 1` (`pairCount 1 = 0`) interactive instantiation on `cfBCRealPollEnv 1 0` across
every `Cset : Finset (Fin 1)`: zero concrete error and `Profile.execCut` acceptance. -/
private example (Cset : Finset (Fin 1)) :
    let C := cfGrowingAndFamily 1
    let port := maliciousGMWCircuitFamilyOfBCRealNetPort 1
    let P := maliciousGMWCircuitFamilyProtocolOfBC 1 cfWidth cfWidth C
    let F := (fsfeCircuitFamily 1 cfWidth cfWidth C).toProtocol
    let Sim := maliciousGMWCircuitFamilySimOfBC 1 cfWidth cfWidth C
    let Z := cfBCRealPollEnv 1 0
    (maliciousGMWCircuitFamilyExecCutTarget 1 cfWidth cfWidth C port).Tests
        (sfeFamilyPartyPort 1) port Sim Cset Z ∧
      ∀ κ, Crypto.Game.advantage
        (Computational.sampled (exec P (dummyAdversary 1 _ _) Cset Z) bcUnaryDraw κ)
        (Computational.sampled (exec F Sim Cset Z) bcUnaryDraw κ) = 0 := by
  intro C port P F Sim Z
  have hC := computable_cfGrowingAndFamily_code 1
  have hq := computable_cfBCReal_input 1 0
  have hZppt : Z.IsPPT (sfeFamilyPartyPort 1) port := cfBCPollEnv_isPPT 1 0 port hq _ _
  have hZcost : HasPolyRequestCost (sfeFamilyPartyPort 1) port Z :=
    cfBCPollEnv_hasPolyCost 1 0 port hq _ _
  obtain ⟨b, _, hbFloor, hbRun⟩ :=
    Computational.exists_polyRuntimeSchedule hZppt bcUnaryDraw_isPPTOn (fun _ => 0) (.const 0)
  have wcD := maliciousGMWCircuitFamilyOfBC_dummy_concreteWitness_of_syncBarrier 1 C
    cfWidth_polyTime hC
  refine ⟨(maliciousGMWCircuitFamilyOfBC_execCut_dummy_witness_of_syncBarrier 1 C
      cfWidth_polyTime hC).carry Cset Z ⟨hZppt, hZcost⟩, fun κ => ?_⟩
  exact le_antisymm ((wcD.bound κ (b κ) Cset Z bcUnaryDraw ⟨trivial, hbFloor κ, hbRun κ⟩).trans_eq
    (by simp [authGMWWordErr])) zero_le

/-- Non-steady adversary minimal-hypothesis witness at `n = 3` for every `Cset : Finset (Fin 3)`:
`storeReplyAdv` is rejected by both `maliciousGMWCircuitFamilyOfBCSource` and
`maliciousGMWCircuitFamilyOfBCExecCutSource`, yet accepted by the real-side `ExecCap` and both
closed `IsPPT` output laws. -/
private example (Cset : Finset (Fin 3)) :
    let port := maliciousGMWCircuitFamilyOfBCRealNetPort 3
    let A := storeReplyAdv (n := 3) port (.inl ((0 : Fin 3), .query))
    let Z := cfBCPollEnv 3 2 (R := List Bool) (fun κ => List.replicate κ true) [true] [false]
    let F := (fsfeCircuitFamily 3 cfWidth cfWidth (cfGrowingAndFamily 3)).toProtocol
    ¬ SteadyAdversaryAdmissible port bitsPort A ∧
      ¬ (maliciousGMWCircuitFamilyOfBCSource 3 bitsPort).Eligible bitsPort A ∧
      ¬ (maliciousGMWCircuitFamilyOfBCExecCutSource 3 bitsPort).Eligible bitsPort A ∧
      Computational.ExecCap (sfeFamilyPartyPort 3)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWBCRealNetPort 3))
        bitsPort cfBCProto3 A Cset Z ∧
      IsPPT encBool (fun κ z => exec F (compSim cfBCSim3 A) Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec cfBCProto3 A Cset Z κ z) := by
  intro port A Z F
  have hC := computable_cfGrowingAndFamily_code 3
  have hq : ComputableInPolyTime (fun κ : ℕ => bitsPort.query (List.replicate κ true))
      encUnary encBits :=
    (show ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary by fun_prop).encoding_comp
  have hZppt : Z.IsPPT (sfeFamilyPartyPort 3) bitsPort := cfBCPollEnv_isPPT 3 2 bitsPort hq _ _
  have hZcost : HasPolyRequestCost (sfeFamilyPartyPort 3) bitsPort Z :=
    cfBCPollEnv_hasPolyCost 3 2 bitsPort hq _ _
  have hAppt := storeReplyAdv_isPPT (n := 3) port (.inl ((0 : Fin 3), .query))
  have hAcost := storeReplyAdv_requestCostBounded (n := 3) port (.inl ((0 : Fin 3), .query))
  have hnot : ¬ SteadyAdversaryAdmissible port bitsPort A :=
    not_steady_storeReplyAdv port _
      (r := fun k => .inl (some (.output (List.replicate k true)))) fun a b hr => by
        have hl := congrArg List.length
          (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj hr)))
        simpa only [List.length_replicate] using hl
  exact ⟨hnot, fun h => hnot h.2, fun h => hnot h.2,
    execCap_maliciousGMWCircuitFamilyProtocolOfBC_of_cost 3 _ cfWidth_polyTime hC hAppt hAcost
      Cset hZcost,
    isPPT_ideal_exec_maliciousGMWCircuitFamilyOfBC_of_cost 3 _ cfWidth_polyTime hC hAppt hAcost
      Cset hZppt hZcost,
    isPPT_real_exec_maliciousGMWCircuitFamilyOfBC_of_cost 3 _ cfWidth_polyTime hC hAppt hAcost
      Cset hZppt hZcost⟩

/-- Broken two-party protocol returning `some (.output [])` immediately on every party query. -/
private def cfEagerProtocol :
    Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWBCRealQ 2) (Unit ⊕ AuthGMWBCRealR 2) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle
      | .inl _ => fun _ => pure (some (.output []), PUnit.unit)
      | .inr _ => fun _ => pure (.inl (), PUnit.unit) }

/-- One-query environment polling honest party `0` without activating the adversary. -/
private def cfPollOnceEnv :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWBCRealR 2)) := fun _ _ => do
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((0 : Fin 2), .query))
  pure o.isSome

private theorem cfPollOnceEnv_isPPT :
    cfPollOnceEnv.IsPPT (sfeFamilyPartyPort 2) (maliciousGMWCircuitFamilyOfBCRealNetPort 2) := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 2) (maliciousGMWCircuitFamilyOfBCRealNetPort 2)
  have hq := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)))
    (show ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary by fun_prop)
  have _ := (sfeFamilyPartyPort 2).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun u : List Bool =>
      ((sfeFamilyPartyPort 2).replyDecoder.decode u).isSome) encBits encBool := by realize_ppt
  refine (hq.map hfin).congr fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t)
    ?_
  dsimp only [cfPollOnceEnv, ProbOracleComp.lowerWith, iE]
  rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
  rfl

private theorem eval_exec_fsfe_cfPollOnce
    (S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2)
      (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWBCRealR 2))) (κ : ℕ) (z : List Bool) :
    (exec (fsfeCircuitFamily 2 cfWidth cfWidth (cfGrowingAndFamily 2)).toProtocol S ∅
      cfPollOnceEnv κ z).eval = PMF.pure false := by
  let F := (fsfeCircuitFamily 2 cfWidth cfWidth (cfGrowingAndFamily 2)).toProtocol
  let mkSt (s : (S κ ∅).State) : (execMachine F S κ ∅).State :=
    (s, ({ secParam := κ } : SFEFamilyState 2))
  change (exec F S ∅ cfPollOnceEnv κ z).eval = PMF.pure false
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hinit : (execMachine F S κ ∅).init.eval = (S κ ∅).init.eval.map mkSt := by
    simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, F,
      IdealFunctionality.toProtocol, fsfeCircuitFamily, mkSt]
  rw [hinit, PMF.bind_map]
  refine (congrArg (PMF.bind _) (funext fun s => ?_)).trans (PMF.bind_const _ _)
  dsimp only [Function.comp_apply, cfPollOnceEnv]
  rw [Machine.runFrom_bind, Machine.runFrom_query,
    execMachine_handle_inl_of_notMem F S κ ∅ (Finset.notMem_empty _)]
  let res : Option (SFEOutput (List Bool)) × (F κ ∅).State :=
    SFEFamilyState.input cfWidth cfWidth (cfGrowingAndFamily 2) (0 : Fin 2) .query { secParam := κ }
  have hq : ((F κ ∅).handle (.inl ((0 : Fin 2), .query))).run (mkSt s).2 = pure res := rfl
  rw [hq, map_pure, pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  exact congrArg PMF.pure (by simp [res, SFEFamilyState.input, SFEState.partyOutput])

/-- Refutation and contrast at `n = 2`, `Cset = ∅`: `maliciousGMWCircuitFamilyProtocolOfBC` returns
`PMF.pure false` on `cfPollOnceEnv` (matching `fsfeCircuitFamily`), whereas `cfEagerProtocol`
returns `PMF.pure true` and is rejected by `ConcreteEmulates`, uncapped `EmulatesOn`, and
`Profile.execCut` `EmulatesOn`. -/
private example (κ : ℕ) (z : List Bool) :
    let C := cfGrowingAndFamily 2
    let port := maliciousGMWCircuitFamilyOfBCRealNetPort 2
    let F := (fsfeCircuitFamily 2 cfWidth cfWidth C).toProtocol
    (exec (maliciousGMWCircuitFamilyProtocolOfBC 2 cfWidth cfWidth C) (dummyAdversary 2 _ _) ∅
        cfPollOnceEnv κ z).eval = PMF.pure false ∧
      ¬ Computational.ConcreteEmulates (maliciousGMWCircuitFamilyOfBCRuntimeSource 2 port)
        (maliciousGMWCircuitFamilyRuntimeTarget 2 port) cfEagerProtocol F (fun _ b => b)
        (fun k _ => authGMWWordErr 2 (gmwCircuitFamilyCap 2 cfWidth cfWidth C) k) ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) port
        (maliciousGMWCircuitFamilyOfBCSource 2 port) (maliciousGMWCircuitFamilyTarget 2 _ _)
        cfEagerProtocol F ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) port
        (maliciousGMWCircuitFamilyOfBCExecCutSource 2 port)
        (maliciousGMWCircuitFamilyExecCutTarget 2 cfWidth cfWidth C port) cfEagerProtocol F := by
  intro C port F
  have hD := maliciousGMWCircuitFamilyOfBCSource_eligible_dummy 2
  have hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) port cfPollOnceEnv :=
    ⟨fun _ => ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)).length + 1 + 0, .const _,
      fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩
  have heager (k : ℕ) (u : List Bool) :
      (exec cfEagerProtocol (dummyAdversary 2 _ _) ∅ cfPollOnceEnv k u).eval = PMF.pure true := by
    rw [exec_dummyAdversary]
    simp [Machine.run, cfPollOnceEnv, corruptRouter, routeNet, cfEagerProtocol, StateT.run,
      Machine.runFrom_query, Machine.link]
  have hadv1 (S) (k : ℕ) : Crypto.Game.advantage
      (Computational.sampled (exec cfEagerProtocol (dummyAdversary 2 _ _) ∅ cfPollOnceEnv)
        bcUnaryDraw k)
      (Computational.sampled (exec F S ∅ cfPollOnceEnv) bcUnaryDraw k) = 1 := by
    simp [-exec_dummyAdversary, Computational.sampled, bcUnaryDraw, heager,
      eval_exec_fsfe_cfPollOnce, F, C, Crypto.Game.advantage_pure_false,
      Crypto.Game.succProbability]
  have hok : advantage (maliciousGMWCircuitFamilyProtocolOfBC 2 cfWidth cfWidth C) F
      (dummyAdversary 2 _ _) (maliciousGMWCircuitFamilySimOfBC 2 cfWidth cfWidth C) ∅
      cfPollOnceEnv κ z = 0 := by
    have h := advantage_maliciousGMWCircuitFamilyOfBC_dummy_le 2 cfWidth cfWidth C ∅
      cfPollOnceEnv κ z
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul] at h
    exact le_antisymm h zero_le
  refine ⟨(Crypto.Game.advantage_eq_zero_iff.mp hok).trans (eval_exec_fsfe_cfPollOnce _ κ z),
    fun hem => ?_, fun hem => ?_, fun hem => ?_⟩
  · obtain ⟨S, w⟩ := hem _ hD
    obtain ⟨b, _, hbFloor, hbRun⟩ := Computational.exists_polyRuntimeSchedule
      cfPollOnceEnv_isPPT bcUnaryDraw_isPPTOn (fun _ => 0) (.const 0)
    have hle := w.bound 20 (b 20) ∅ cfPollOnceEnv bcUnaryDraw ⟨trivial, hbFloor 20, hbRun 20⟩
    exact not_lt_of_ge ((hadv1 S 20).symm.le.trans hle) cfBCErr_growingAnd_20.1.2
  · obtain ⟨S, w⟩ := hem _ hD
    exact Crypto.not_negligible_const one_ne_zero (Crypto.negligible_of_le
      (w.close ∅ cfPollOnceEnv ⟨cfPollOnceEnv_isPPT, trivial⟩ bcUnaryDraw bcUnaryDraw_isPPTOn)
      fun k => (hadv1 S k).symm.le)
  · obtain ⟨S, w⟩ := hem _ hD
    exact Crypto.not_negligible_const one_ne_zero (Crypto.negligible_of_le
      (w.close ∅ cfPollOnceEnv ⟨cfPollOnceEnv_isPPT, hcost⟩ bcUnaryDraw bcUnaryDraw_isPPTOn)
      fun k => (hadv1 S k).symm.le)

/-- Computable `maliciousGMWCircuitFamilyComposeRealNetPort` over `authGMWIdealNetPort 2`. -/
private def cfIdealPort2 :=
  maliciousGMWCircuitFamilyComposeRealNetPort 2 (authGMWIdealNetPort 2)

/-- Computable `maliciousGMWCircuitFamilyComposeProtocol` over `fAuthGMWWord 2`. -/
private def cfIdealProto2 :=
  maliciousGMWCircuitFamilyComposeProtocol 2 cfWidth cfWidth (cfGrowingAndFamily 2)
    fun cap => (fAuthGMWWord 2 cap).toProtocol

/-- Computable `maliciousGMWCircuitFamilyComposeSim` over `dummyAdversary`. -/
private def cfIdealSim2 :=
  maliciousGMWCircuitFamilyComposeSim 2 cfWidth cfWidth (cfGrowingAndFamily 2)
    fun _ => dummyAdversary 2 _ _

/-- Barrier-free, zero-error `MaliciousGMWCircuitFamilySteadySpec` for ideal `fAuthGMWWord`. -/
private def cfIdealSteadySpec (n : ℕ) [NeZero n] :
    MaliciousGMWCircuitFamilySteadySpec n (authGMWBackPort n)
      (fun cap => (fAuthGMWWord n cap).toProtocol) (fun _ => dummyAdversary n _ _)
      (fun _ _ => 0) where
  sim_isPPT _ := Adversary.isPPT_dummyAdversary n (authGMWIdealNetPort n)
  advantage_le _ _ _ _ _ := by
    simp only [advantage_compSim_dummy, advantage_self, le_refl]

/-- Generic `MaliciousGMWCircuitFamilySteadySpec` grid on computable `cfIdealProto2` /
`cfIdealSim2`: port round-trip and wire separation, zero concrete advantage on the
`(κ, z)`-scaling `cfBCPollEnv`, zero-state `RuntimeBudget` rejection, uncapped and
`Profile.execCut` witnesses, and emulation over an arbitrary control port `ctl`. -/
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) (Cset : Finset (Fin 2)) :
    let C := cfGrowingAndFamily 2
    let sub := authGMWIdealNetPort 2
    let F := (fsfeCircuitFamily 2 cfWidth cfWidth C).toProtocol
    let D := dummyAdversary 2
      (RoutedNetQ 2 (SFEInput (List Bool))
        (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2)))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR 2)))
    let qSub : RoutedNetQ 2 (SFEInput (List Bool))
        (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2)) :=
      .inr (.inr (.inl (1, .queryWire 0)))
    let Z := cfBCPollEnv 2 0
      (R := RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR 2)))
      (fun _ => .inl ((0 : Fin 2), .query)) (.inr (.inl ())) qSub
    let advD (κ : ℕ) := Crypto.Game.advantage
      (Computational.sampled (exec cfIdealProto2 D Cset Z) bcUnaryDraw κ)
      (Computational.sampled (exec F cfIdealSim2 Cset Z) bcUnaryDraw κ)
    let advC (κ : ℕ) := Crypto.Game.advantage
      (Computational.sampled (exec cfIdealProto2 D Cset Z) bcUnaryDraw κ)
      (Computational.sampled (exec F (compSim cfIdealSim2 D) Cset Z) bcUnaryDraw κ)
    let badEnv : Computational.RuntimeBudget := ⟨⟨1, 0, 1⟩, ⟨1, 1, 1⟩, 0, 0⟩
    cfIdealPort2.queryDecoder.decode (cfIdealPort2.query qSub) = qSub ∧
      cfIdealPort2.query qSub ≠ cfIdealPort2.query (.inr (.inl ())) ∧
      (∃ b, Computational.RuntimeBudget.IsPolynomial b ∧
        ∀ κ, (maliciousGMWCircuitFamilyRuntimeTarget 2 cfIdealPort2).tester κ (b κ) cfIdealSim2
            Cset Z bcUnaryDraw ∧ advD κ = 0 ∧ advC κ = 0) ∧
      ¬ (maliciousGMWCircuitFamilySteadyRuntimeSource 2 sub cfIdealPort2).tester 0 badEnv D Cset Z
          bcUnaryDraw ∧
      Crypto.Negligible advD ∧ Crypto.Negligible advC ∧
      (maliciousGMWCircuitFamilyExecCutTarget 2 cfWidth cfWidth C cfIdealPort2).Tests
        (sfeFamilyPartyPort 2) cfIdealPort2 cfIdealSim2 Cset Z ∧
      (maliciousGMWCircuitFamilyExecCutTarget 2 cfWidth cfWidth C cfIdealPort2).Tests
        (sfeFamilyPartyPort 2) cfIdealPort2 (compSim cfIdealSim2 D) Cset Z ∧
      Computational.ConcreteEmulates (maliciousGMWCircuitFamilySteadyRuntimeSource 2 sub ctl)
        (maliciousGMWCircuitFamilyRuntimeTarget 2 ctl) cfIdealProto2 F
        (fun _ b => b) (fun _ _ => 0) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
        (maliciousGMWCircuitFamilySteadySource 2 sub ctl)
        (maliciousGMWCircuitFamilyTarget 2 AdvQ AdvR) cfIdealProto2 F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
        (maliciousGMWCircuitFamilySteadyExecCutSource 2 sub ctl)
        (maliciousGMWCircuitFamilyExecCutTarget 2 cfWidth cfWidth C ctl) cfIdealProto2 F := by
  intro C sub F D qSub Z advD advC badEnv
  have hC := computable_cfGrowingAndFamily_code 2
  have hs := cfIdealSteadySpec 2
  have hD := maliciousGMWCircuitFamilySteadySource_eligible_dummy 2 sub
  have hZppt : Z.IsPPT (sfeFamilyPartyPort 2) cfIdealPort2 :=
    cfBCPollEnv_isPPT 2 0 cfIdealPort2 (.const _) _ _
  have hZcost : HasPolyRequestCost (sfeFamilyPartyPort 2) cfIdealPort2 Z :=
    cfBCPollEnv_hasPolyCost 2 0 cfIdealPort2 (.const _) _ _
  obtain ⟨b, hbPoly, hbFloor, hbRun⟩ :=
    Computational.exists_polyRuntimeSchedule hZppt bcUnaryDraw_isPPTOn (fun _ => 0) (.const 0)
  have hneg : PolynomiallyBounded (gmwCircuitFamilyCap 2 cfWidth cfWidth C) →
      Crypto.Negligible (fun _ : ℕ => (0 : ℝ≥0)) := fun _ => Crypto.negligible_zero
  have wcD := hs.dummy_concreteWitness C cfWidth_polyTime hC
  have wcA := hs.concreteWitness C cfWidth_polyTime hC cfIdealPort2 hD
  have wD := hs.dummy_witness C cfWidth_polyTime hC hneg
  have wA := hs.witness C cfWidth_polyTime hC cfIdealPort2 hneg hD
  have weD := hs.execCut_dummy_witness C cfWidth_polyTime hC hneg
  have weA := hs.execCut_witness C cfWidth_polyTime hC cfIdealPort2 hneg hD
  have ht (κ : ℕ) : (maliciousGMWCircuitFamilySteadyRuntimeSource 2 sub cfIdealPort2).tester
      κ (b κ) D Cset Z bcUnaryDraw := ⟨trivial, hbFloor κ, hbRun κ⟩
  refine ⟨Decoder.decode_enc _ _, (fun h => nomatch Sum.inr.inj (cfIdealPort2.query.injective h)),
    ⟨b, hbPoly, fun κ => ⟨wcD.carry κ (b κ) Cset Z bcUnaryDraw (ht κ),
      le_antisymm (wcD.bound κ (b κ) Cset Z bcUnaryDraw (ht κ)) zero_le,
      le_antisymm (wcA.bound κ (b κ) Cset Z bcUnaryDraw (ht κ)) zero_le⟩⟩,
    fun h => Computational.not_withinEnvControlTime_zero_states h.2.2.1,
    wD.close Cset Z ⟨hZppt, trivial⟩ bcUnaryDraw bcUnaryDraw_isPPTOn,
    wA.close Cset Z ⟨hZppt, trivial⟩ bcUnaryDraw bcUnaryDraw_isPPTOn,
    weD.carry Cset Z ⟨hZppt, hZcost⟩, weA.carry Cset Z ⟨hZppt, hZcost⟩,
    hs.concreteEmulates C cfWidth_polyTime hC ctl,
    hs.emulatesOn C cfWidth_polyTime hC ctl hneg,
    hs.emulatesOn_execCut C cfWidth_polyTime hC ctl hneg⟩

/-- Steadiness-free `Compose` strict-PPT, `ExecCap`, and closed output laws on `cfIdealProto2` /
`cfIdealSim2` with the non-steady `storeReplyAdv` (rejected by both steady source profiles). -/
private example (Cset : Finset (Fin 2)) :
    let sub := authGMWIdealNetPort 2
    let A := storeReplyAdv (n := 2) cfIdealPort2 (.inl ((0 : Fin 2), .query))
    let Z := cfBCPollEnv 2 1 (R := List Bool) (fun κ => List.replicate κ true) [true] [false]
    let F := (fsfeCircuitFamily 2 cfWidth cfWidth (cfGrowingAndFamily 2)).toProtocol
    ¬ (maliciousGMWCircuitFamilySteadySource 2 sub bitsPort).Eligible bitsPort A ∧
      ¬ (maliciousGMWCircuitFamilySteadyExecCutSource 2 sub bitsPort).Eligible bitsPort A ∧
      Computational.ExecCap (sfeFamilyPartyPort 2)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) sub)
        bitsPort cfIdealProto2 A Cset Z ∧
      IsPPT encBool (fun κ z => exec cfIdealProto2 A Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec F (compSim cfIdealSim2 A) Cset Z κ z) := by
  intro sub A Z F
  have hC := computable_cfGrowingAndFamily_code 2
  have hP := maliciousGMWCircuitFamilyComposeProtocol_isPPT 2 (cfGrowingAndFamily 2)
    cfWidth_polyTime hC (π := fun cap => (fAuthGMWWord 2 cap).toProtocol)
    (fAuthGMWWord_isPPT 2
      (computableInPolyTime_gmwCircuitFamilyCap 2 cfWidth_polyTime hC)).toProtocol
  have hS := maliciousGMWCircuitFamilyComposeSim_isPPT 2 (cfGrowingAndFamily 2)
    cfWidth_polyTime hC (S := fun _ => dummyAdversary 2 _ _)
    (Adversary.isPPT_dummyAdversary 2 sub)
  have hq : ComputableInPolyTime (fun κ : ℕ => bitsPort.query (List.replicate κ true))
      encUnary encBits :=
    (show ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary from .id').encoding_comp
  have hZppt : Z.IsPPT (sfeFamilyPartyPort 2) bitsPort := cfBCPollEnv_isPPT 2 1 bitsPort hq _ _
  have hZcost : HasPolyRequestCost (sfeFamilyPartyPort 2) bitsPort Z :=
    cfBCPollEnv_hasPolyCost 2 1 bitsPort hq _ _
  have hAppt := storeReplyAdv_isPPT (n := 2) cfIdealPort2 (.inl ((0 : Fin 2), .query))
  have hAcost :=
    storeReplyAdv_requestCostBounded (n := 2) cfIdealPort2 (.inl ((0 : Fin 2), .query))
  have hnot : ¬ SteadyAdversaryAdmissible cfIdealPort2 bitsPort A :=
    not_steady_storeReplyAdv cfIdealPort2 _
      (r := fun k => .inl (some (.output (List.replicate k true)))) fun _ _ hr => by
        simpa only [List.length_replicate] using
          congrArg List.length (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj hr)))
  exact ⟨fun h => hnot h.2, fun h => hnot h.2,
    execCap_sfeFamily_of_cost 2 hP hAppt hAcost Cset hZcost,
    isPPT_real_exec_sfeFamily_of_cost 2 hP hAppt hAcost Cset hZppt hZcost,
    isPPT_ideal_exec_fsfeCircuitFamily_compSim_of_cost 2 (cfGrowingAndFamily 2)
      (ComputableInPolyTime.unary_to_binary.comp cfWidth_polyTime) hC hS hAppt hAcost
      Cset hZppt hZcost⟩

/-- `n = 0` exponential-`wOut` exact advantage reduction and call-bound polynomiality, plus
concrete `maliciousGMWCircuitFamilyComposeCalls` and absorbed 1-query bound at `n = 2`. -/
private example (Cset0 : Finset (Fin 0)) (Cset2 : Finset (Fin 2))
    (Z0 : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 0 (SFEInput (List Bool))
        (Unit ⊕ RoutedNetQ 0 (AuthGMWInput 0) (AuthGMWBackQ 0)))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR 0))))
    (κ : ℕ) (z : List Bool) :
    let wIn0 : ℕ → ℕ := fun _ => 0
    let wOut0 : ℕ → ℕ := fun k => 2 ^ k
    let C0 : (k : ℕ) → Circuit Boolean.signature (0 * wIn0 k) (0 * wOut0 k) :=
      fun _ => ⟨.empty, fun u => absurd u.isLt (by simp)⟩
    let P0 := maliciousGMWCircuitFamilyComposeProtocol 0 wIn0 wOut0 C0
      fun cap => (fAuthGMWWord 0 cap).toProtocol
    let S0 := maliciousGMWCircuitFamilyComposeSim 0 wIn0 wOut0 C0 fun _ => dummyAdversary 0 _ _
    (exec P0 (dummyAdversary 0 _ _) Cset0 Z0 κ z).eval =
        (exec (fsfeCircuitFamily 0 wIn0 wOut0 C0).toProtocol S0 Cset0 Z0 κ z).eval ∧
      maliciousGMWCircuitFamilyComposeCalls 0 wIn0 wOut0 C0 3 0 = 3 ∧
      PolynomiallyBounded
        (fun k => maliciousGMWCircuitFamilyComposeCalls 0 wIn0 wOut0 C0 k (k + 1)) ∧
      maliciousGMWCircuitFamilyComposeCalls 2 cfWidth cfWidth (cfGrowingAndFamily 2) 0 1 = 39 ∧
      OracleComp.IsQueryBounded
        (absorbHybrid Cset2
          (maliciousGMWCircuitFamilyHybrid 2 cfWidth cfWidth (cfGrowingAndFamily 2))
          cfPollOnceEnv 0 z) 39 := by
  intro wIn0 wOut0 C0 P0 S0
  have h0 := advantage_maliciousGMWCircuitFamilyCompose_dummy_eq 0 wIn0 wOut0 C0
    (fun cap => (fAuthGMWWord 0 cap).toProtocol) (fun _ => dummyAdversary 0 _ _) Cset0 Z0 κ z
  rw [advantage_compSim_dummy, advantage_self] at h0
  have hcap0 : PolynomiallyBounded (gmwCircuitFamilyCap 0 wIn0 wOut0 C0) :=
    (PolynomiallyBounded.const 2).mono_of_le fun _ => by
      simp [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, C0]
  have hcalls2 :
      maliciousGMWCircuitFamilyComposeCalls 2 cfWidth cfWidth (cfGrowingAndFamily 2) 0 1 = 39 := by
    simp [maliciousGMWCircuitFamilyComposeCalls, ucAbsorbBound, gmwCircuitFamilyCap_cfGrowingAnd,
      cfWidth]
  have hq1 : OracleComp.IsQueryBounded (cfPollOnceEnv 0 z) 1 :=
    (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  refine ⟨Crypto.Game.advantage_eq_zero_iff.mp h0,
    by simp [maliciousGMWCircuitFamilyComposeCalls, ucAbsorbBound, gmwCircuitFamilyCap,
      gmwCapVal_eq, gmwOutBase_eq, C0],
    polynomiallyBounded_maliciousGMWCircuitFamilyComposeCalls 0 C0 hcap0 (by fun_prop),
    hcalls2, ?_⟩
  rw [← hcalls2]
  exact isQueryBounded_absorbHybrid_maliciousGMWCircuitFamilyHybrid 2 cfWidth cfWidth
    (cfGrowingAndFamily 2) Cset2 hq1

/-- Downward-closed call-indexed and asymptotic builders plus
`maliciousGMWCircuitFamily_execCut_of_witness` at `n = 2` on 1-query `cfPollOnceEnv`: `{0}` is
accepted at `q = 0`, `{1}` is rejected at `q = 0` and accepted at `q = 1`, and the `q`-growing
error stays strictly below `1` at `κ = 20`. -/
private example (κ : ℕ) (draw : Computational.Sampler) :
    let C := cfGrowingAndFamily 2
    let sub := authGMWBCRealNetPort 2
    let port := maliciousGMWCircuitFamilyOfBCRealNetPort 2
    let P := maliciousGMWCircuitFamilyProtocolOfBC 2 cfWidth cfWidth C
    let F := (fsfeCircuitFamily 2 cfWidth cfWidth C).toProtocol
    let Sim := maliciousGMWCircuitFamilySimOfBC 2 cfWidth cfWidth C
    let D := dummyAdversary 2
      (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWBCRealR 2))
    let cap := gmwCircuitFamilyCap 2 cfWidth cfWidth C
    let err (k q : ℕ) : ℝ≥0 := authGMWWordErr 2 (fun j => cap j + q) k
    let csrc := maliciousGMWCircuitFamilyDownClosedCallSource 2 sub port
    let src' := (maliciousGMWCircuitFamilyDownClosedSource 2 sub port).andTester fun _ _ Z =>
      HasPolyRequestCost (sfeFamilyPartyPort 2) port Z
    let adv (Cset : Finset (Fin 2)) (k : ℕ) := Crypto.Game.advantage
      (Computational.sampled (exec P D Cset cfPollOnceEnv) bcUnaryDraw k)
      (Computational.sampled (exec F Sim Cset cfPollOnceEnv) bcUnaryDraw k)
    csrc.tester κ 0 D {0} cfPollOnceEnv draw ∧
      ¬ csrc.tester κ 0 D {1} cfPollOnceEnv draw ∧
      csrc.tester κ 1 D {1} cfPollOnceEnv draw ∧
      err 20 0 < err 20 1 ∧ err 20 1 < 1 ∧
      adv {0} κ ≤ err κ 0 ∧ adv {1} κ ≤ err κ 1 ∧
      Crypto.Negligible (adv {0}) ∧ Crypto.Negligible (adv {1}) ∧
      src'.Tests (sfeFamilyPartyPort 2) port D {1} cfPollOnceEnv ∧
      (maliciousGMWCircuitFamilyExecCutTarget 2 cfWidth cfWidth C port).Tests
        (sfeFamilyPartyPort 2) port Sim {1} cfPollOnceEnv := by
  intro C sub port P F Sim D cap err csrc src' adv
  have hC := computable_cfGrowingAndFamily_code 2
  have hq1 (k : ℕ) (u : List Bool) : OracleComp.IsQueryBounded (cfPollOnceEnv k u) 1 :=
    (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  have hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) port cfPollOnceEnv :=
    ⟨fun _ => ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)).length + 1 + 0, .const _,
      fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩
  have hle (Cset : Finset (Fin 2)) (Z) (k q : ℕ) (u : List Bool) :
      advantage P F D Sim Cset Z k u ≤ err k q :=
    ((advantage_maliciousGMWCircuitFamilyOfBC_dummy_le 2 cfWidth cfWidth C Cset Z k u).trans
      (corruptErr_le_authGMWWordErr cap Cset k)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_add_right (cap k) q) zero_le) zero_le)
  have hcap : PolynomiallyBounded cap := by
    have heq : cap = fun k => 6 * (2 * (k + 1)) + 2 := funext (gmwCircuitFamilyCap_cfGrowingAnd 2)
    rw [heq]
    fun_prop
  have wc := maliciousGMWCircuitFamily_downClosed_concreteWitness 2 (subReal := sub) (err := err)
    (maliciousGMWCircuitFamilySimOfBC_isPPT 2 C cfWidth_polyTime hC)
    (fun _ => hle _) (fun Cset Z k q u _ => hle Cset Z k q u)
  have w := maliciousGMWCircuitFamily_downClosed_witness_of_concreteWitness 2
    (fun hq => negligible_authGMWWordErr 2 (hcap.add hq)) wc
  have we := maliciousGMWCircuitFamily_execCut_of_witness 2 (src' := src')
    (show PolynomiallyBounded cfWidth by fun_prop) w fun _ _ h => h
  have hdown0 : ∀ i j : Fin 2, i < j → j ∈ ({0} : Finset (Fin 2)) →
      i ∈ ({0} : Finset (Fin 2)) := by decide
  have ht1 : src'.Tests (sfeFamilyPartyPort 2) port D {1} cfPollOnceEnv :=
    ⟨cfPollOnceEnv_isPPT, .inr ⟨1, fun k u => by
      simpa only [D, absorbAdversary_dummy, Polynomial.eval_one] using hq1 k u⟩, hcost⟩
  have herr : err 20 0 < err 20 1 ∧ err 20 1 < 1 := by
    simp only [err, authGMWWordErr, cap, C, gmwCircuitFamilyCap_cfGrowingAnd]
    norm_num
  refine ⟨.inl hdown0, ?_,
    .inr fun u _ => by simpa only [D, absorbAdversary_dummy] using hq1 κ u,
    herr.1, herr.2,
    wc.bound κ 0 {0} cfPollOnceEnv bcUnaryDraw (.inl hdown0),
    wc.bound κ 1 {1} cfPollOnceEnv bcUnaryDraw
      (.inr fun u _ => by simpa only [D, absorbAdversary_dummy] using hq1 κ u),
    w.close {0} cfPollOnceEnv ⟨cfPollOnceEnv_isPPT, .inl hdown0⟩ bcUnaryDraw bcUnaryDraw_isPPTOn,
    we.close {1} cfPollOnceEnv ht1 bcUnaryDraw bcUnaryDraw_isPPTOn,
    ht1, we.carry {1} cfPollOnceEnv ht1⟩
  rintro (hd | hq)
  · exact absurd hd (by decide)
  · obtain ⟨u, hu⟩ := (draw κ).eval.support_nonempty
    have h0 := hq u hu
    rw [absorbAdversary_dummy] at h0
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h0).1 (by decide)

/-- Target-hardening separation (`#10521`) at `n = 3` for every static corruption set `Cset`,
reusing `bitsPort`, `doublingAdv`, and `feedbackEnv`: `doublingAdv` is eligible and succeeds with
`cfBCPollEnv` under the hardened profiles (and both closed `IsPPT` laws), and is accepted with
`feedbackEnv` by the uncapped profiles, whereas `doublingAdv` and `compSim cfBCSim3 doublingAdv`
both fail `Computational.AdversaryCap` against `feedbackEnv`, both
`maliciousGMWCircuitFamilyExecCutTarget` and `maliciousGMWCircuitFamilyOfBCExecCutSource` reject
it, and no `Computational.Witness` carries the uncapped source into the `Profile.execCut` target
for that pair. -/
private example (Cset : Finset (Fin 3)) :
    let C := cfGrowingAndFamily 3
    let F := (fsfeCircuitFamily 3 cfWidth cfWidth C).toProtocol
    let A : ExecAdversary 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWBCRealQ 3) (Unit ⊕ AuthGMWBCRealR 3) (List Bool) (List Bool) := doublingAdv
    let S := compSim cfBCSim3 A
    let Zok := cfBCPollEnv 3 2 (R := List Bool) (fun κ => List.replicate κ true) [true] [false]
    let fb : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool) (List Bool) :=
      feedbackEnv
    (maliciousGMWCircuitFamilyOfBCExecCutSource 3 bitsPort).Eligible bitsPort A ∧
      (maliciousGMWCircuitFamilyExecCutTarget 3 cfWidth cfWidth C bitsPort).Tests
        (sfeFamilyPartyPort 3) bitsPort S Cset Zok ∧
      Crypto.Negligible (fun κ => Crypto.Game.advantage
        (Computational.sampled (exec cfBCProto3 A Cset Zok) bcUnaryDraw κ)
        (Computational.sampled (exec F S Cset Zok) bcUnaryDraw κ)) ∧
      IsPPT encBool (fun κ z => exec F S Cset Zok κ z) ∧
      IsPPT encBool (fun κ z => exec cfBCProto3 A Cset Zok κ z) ∧
      (maliciousGMWCircuitFamilyOfBCSource 3 bitsPort).Tests
        (sfeFamilyPartyPort 3) bitsPort A Cset fb ∧
      Computational.Witness (sfeFamilyPartyPort 3) bitsPort
        (maliciousGMWCircuitFamilyOfBCSource 3 bitsPort)
        (maliciousGMWCircuitFamilyTarget 3 (List Bool) (List Bool)) cfBCProto3 F A S ∧
      (maliciousGMWCircuitFamilyTarget 3 (List Bool) (List Bool)).Tests
        (sfeFamilyPartyPort 3) bitsPort S Cset fb ∧
      ¬ Computational.AdversaryCap (sfeFamilyPartyPort 3)
        (maliciousGMWCircuitFamilyOfBCRealNetPort 3) bitsPort A Cset fb ∧
      ¬ Computational.AdversaryCap (sfeFamilyPartyPort 3)
        (sfeFamilyIdealNetPort 3) bitsPort S Cset fb ∧
      ¬ (maliciousGMWCircuitFamilyExecCutTarget 3 cfWidth cfWidth C bitsPort).Tests
        (sfeFamilyPartyPort 3) bitsPort S Cset fb ∧
      ¬ HasPolyRequestCost (sfeFamilyPartyPort 3) bitsPort fb ∧
      ¬ (maliciousGMWCircuitFamilyOfBCExecCutSource 3 bitsPort).Tests
        (sfeFamilyPartyPort 3) bitsPort A Cset fb ∧
      ¬ Nonempty (Computational.Witness (sfeFamilyPartyPort 3) bitsPort
        (maliciousGMWCircuitFamilyOfBCSource 3 bitsPort)
        (maliciousGMWCircuitFamilyExecCutTarget 3 cfWidth cfWidth C bitsPort)
        cfBCProto3 F A S) := by
  intro C F A S Zok fb
  have hC := computable_cfGrowingAndFamily_code 3
  have hA : (maliciousGMWCircuitFamilyOfBCExecCutSource 3 bitsPort).Eligible bitsPort A :=
    ⟨doublingAdv_isPPT _, doublingAdv_steady _⟩
  have hq : ComputableInPolyTime (fun κ : ℕ => bitsPort.query (List.replicate κ true))
      encUnary encBits :=
    (show ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary by fun_prop).encoding_comp
  have hZok : Zok.IsPPT (sfeFamilyPartyPort 3) bitsPort := cfBCPollEnv_isPPT 3 2 bitsPort hq _ _
  have hcostOk : HasPolyRequestCost (sfeFamilyPartyPort 3) bitsPort Zok :=
    cfBCPollEnv_hasPolyCost 3 2 bitsPort hq _ _
  have hfb := feedbackEnv_isPPT (sfeFamilyPartyPort 3)
  have hNoRealCap : ¬ Computational.AdversaryCap (sfeFamilyPartyPort 3)
      (maliciousGMWCircuitFamilyOfBCRealNetPort 3) bitsPort A Cset fb :=
    not_adversaryCap_feedbackEnv Cset fun _ _ s => ⟨s, rfl⟩
  have hNoSimCap : ¬ Computational.AdversaryCap (sfeFamilyPartyPort 3)
      (sfeFamilyIdealNetPort 3) bitsPort S Cset fb :=
    not_adversaryCap_feedbackEnv Cset fun _ _ s => ⟨s, by
      simp only [S, A, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩
  have hNoTarget : ¬ (maliciousGMWCircuitFamilyExecCutTarget 3 cfWidth cfWidth C bitsPort).Tests
      (sfeFamilyPartyPort 3) bitsPort S Cset fb :=
    fun h => hNoSimCap ((Computational.Profile.tests_execCut_iff _ _ _ _ S Cset fb).mp h).2.1
  have hNoCost : ¬ HasPolyRequestCost (sfeFamilyPartyPort 3) bitsPort fb := fun hc =>
    hNoRealCap ((hA.1.liftAdversary (party := sfeFamilyPartyPort 3)).replyCapOn_of_cost Cset fb hc)
  have hadm := maliciousGMWCircuitFamilyOfBC_execCut_admissible_witness_of_syncBarrier 3 C
    cfWidth_polyTime hC bitsPort hA
  exact ⟨hA, hadm.carry Cset Zok ⟨hZok, hcostOk⟩,
    hadm.close Cset Zok ⟨hZok, hcostOk⟩ bcUnaryDraw bcUnaryDraw_isPPTOn,
    isPPT_ideal_exec_maliciousGMWCircuitFamilyOfBC_of_cost 3 C cfWidth_polyTime hC hA.1
      hA.2.requestCostBounded Cset hZok hcostOk,
    isPPT_real_exec_maliciousGMWCircuitFamilyOfBC_of_cost 3 C cfWidth_polyTime hC hA.1
      hA.2.requestCostBounded Cset hZok hcostOk,
    ⟨hfb, trivial⟩,
    maliciousGMWCircuitFamilyOfBC_witness_of_syncBarrier 3 C cfWidth_polyTime hC bitsPort hA,
    ⟨hfb, trivial⟩, hNoRealCap, hNoSimCap, hNoTarget, hNoCost, fun h => hNoCost h.2,
    fun ⟨w⟩ => hNoTarget (w.carry Cset fb ⟨hfb, trivial⟩)⟩

end MaliciousGMWCircuitFamilyOfBC

end CslibFrontierTests.Crypto.UCAuthGMWMultiParty

/-!
## External-`module` tests for `MaliciousGMW2CircuitFamilyOfHComAnd`

Exercises every exported declaration of `MaliciousGMW2CircuitFamilyOfHComAnd` from an external
`module` client without `import all`, reusing `bitsPort`, `bcUnaryDraw`, `bcUnaryDraw_isPPTOn`,
`storeReplyAdv` (with its strict-PPT, request-cost, and non-steadiness lemmas), `cfWidth`,
`cfWidth_polyTime`, and `computable_sfeFamilyParty_input` from `UCAuthGMWMultiParty` above (the
earlier `doublingAdv` and `feedbackEnv` helpers are fixed to three parties, and `cfEagerProtocol` /
`cfPollOnceEnv` are typed for the broadcast network, so two-party private counterparts are defined
here to leave all existing tests untouched):
* growing uniform bitwise AND/OR family (`cfWidth κ = κ + 1`), asymmetric growing-input family,
  zero-width empty family, and an arbitrary-selector (possibly non-computable) family;
* `(κ, z)`-scaling interactive environment (unbounded in `κ` alone and in `z.length` alone) routing
  queries to both `fHComAndWord` (session `0`) and `fMulOTWord` (session `1`), plus `AGMWNetQ`;
* exact zero-error equalities at `∅` and `{0, 1}`, call-free pointwise bounds across all four static
  corruption sets, concrete `RuntimeBudget` witnesses and `0 < err < 1` at `κ = 16`;
* non-steady `AdversaryRequestCostBounded` adversary rejected by source eligibility yet accepted by
  the real-side execution cap and both closed `IsPPT` output laws, plus a non-PPT-assumed
  environment following an arbitrary `PolynomiallyBounded` poll schedule;
* `#10521` echo-doubling separation (positive on scaling bounded-cost environments, rejected on the
  `(κ + 1)`-round feedback environment on both real and ideal sides) and broken-endpoint
  `¬ Computational.EmulatesOn` refutations on both sides.
-/

namespace CslibFrontierTests.Crypto.UCMaliciousGMW2CircuitFamilyOfHComAnd

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCAuthGMWMultiParty
  (bitsPort bcUnaryDraw bcUnaryDraw_isPPTOn storeReplyAdv storeReplyAdv_isPPT
    storeReplyAdv_requestCostBounded not_steady_storeReplyAdv cfWidth cfWidth_polyTime
    computable_sfeFamilyParty_input)
open scoped NNReal

/-! ### Growing uniform and boundary circuit families -/

private abbrev width := cfWidth

private def andGates (w : ℕ) : (m : ℕ) → m ≤ w → Program Boolean.signature (2 * w) m
  | 0, _ => .empty
  | k + 1, hk => (andGates w k (Nat.le_of_succ_le hk)).gate
      ⟨.and, fun s => if s = 0 then .input ⟨k, by omega⟩ else .input ⟨w + k, by omega⟩⟩

private def andOrGates (w : ℕ) : (m : ℕ) → m ≤ w → Program Boolean.signature (2 * w) (w + m)
  | 0, _ => andGates w w le_rfl
  | k + 1, hk => (andOrGates w k (Nat.le_of_succ_le hk)).gate
      ⟨.or, fun s => if s = 0 then .input ⟨k, by omega⟩ else .input ⟨w + k, by omega⟩⟩

private theorem code_andGates (w : ℕ) : ∀ (m : ℕ) (hm : m ≤ w),
    (andGates w m hm).code = (List.range m).map fun j => (Boolean.Op.and, [j, w + j])
  | 0, _ => rfl
  | k + 1, hk => by
    rw [andGates, Program.code_gate, code_andGates w k (Nat.le_of_succ_le hk), List.range_succ,
      List.map_append, List.map_singleton]
    rfl

private theorem code_andOrGates (w : ℕ) : ∀ (m : ℕ) (hm : m ≤ w),
    (andOrGates w m hm).code = ((List.range w).map fun j => (Boolean.Op.and, [j, w + j])) ++
      (List.range m).map fun j => (Boolean.Op.or, [j, w + j])
  | 0, _ => by
    rw [andOrGates, List.range_zero, List.map_nil, List.append_nil]
    exact code_andGates w w le_rfl
  | k + 1, hk => by
    rw [andOrGates, Program.code_gate, code_andOrGates w k (Nat.le_of_succ_le hk),
      List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    rfl

/-- Bitwise AND to party `0` and bitwise OR to party `1`, on `(κ + 1)`-bit inputs. -/
private def andOrFamily (κ : ℕ) :
    Circuit Boolean.signature (2 * width κ) (2 * width κ) where
  size := width κ + width κ
  program := andOrGates (width κ) (width κ) le_rfl
  outputs u := .gate ⟨u.val, by omega⟩

/-- Zero-width empty wiring family (`wIn = wOut = 0`). -/
private def zeroFamily (_ : ℕ) : Circuit Boolean.signature (2 * 0) (2 * 0) where
  size := 0
  program := .empty
  outputs u := Fin.elim0 u

/-- Asymmetric growing-input, single-bit-output wiring family (`wIn κ = κ + 1`, `wOut κ = 1`). -/
private def asymFamily (κ : ℕ) : Circuit Boolean.signature (2 * width κ) (2 * 1) where
  size := 0
  program := .empty
  outputs u := .input ⟨u.val, by
    dsimp only [width, cfWidth]
    omega⟩

-- Concrete evaluation check on inputs `10` and `11`.
private example :
    circuitFamilyEval 2 2 2 (andOrFamily 1) ![[true, false], [true, true]] 0 = [true, false] ∧
      circuitFamilyEval 2 2 2 (andOrFamily 1) ![[true, false], [true, true]] 1 =
        [true, true] := by
  decide

private theorem computable_width : ComputableInPolyTime width encUnary encUnary :=
  cfWidth_polyTime

private theorem computable_andOrFamily_code :
    ComputableInPolyTime (fun κ => (andOrFamily κ).code) encUnary Boolean.encCode := by
  have hgates (op : Boolean.Op) : ComputableInPolyTime
      (fun κ : ℕ => (List.range (width κ)).map fun j => (op, [j, width κ + j]))
      encUnary (encList Boolean.encGate) :=
    ComputableInPolyTime.listTabulate computable_width
      ((ComputableInPolyTime.const op).prod
        (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp (.snd _ _))
          (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add' (computable_width.comp (.fst _ _)) (.snd _ _)))
              (.const []))))
  have hm : ComputableInPolyTime (fun κ : ℕ => 2 * width κ) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const 2) computable_width
  have houts : ComputableInPolyTime
      (fun κ : ℕ => (List.range (2 * width κ)).map fun u => 2 * width κ + u)
      encUnary (encList encNat) :=
    ComputableInPolyTime.listTabulate hm (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (hm.comp (.fst _ _)) (.snd _ _)))
  refine ((((ComputableInPolyTime.listAppend _).comp ((hgates .and).prod (hgates .or))).prod
    houts)).of_enc_eq fun κ => congrArg Boolean.encCode (Prod.ext ?_ ?_)
  · simp only [andOrFamily, Circuit.code, code_andOrGates, Function.comp_apply]
  · refine List.ext_getElem (by simp only [andOrFamily, Circuit.code, List.length_ofFn,
      List.length_map, List.length_range]) fun u _ _ => ?_
    simp only [andOrFamily, Circuit.code, List.getElem_ofFn, List.getElem_map,
      List.getElem_range, Wire.toNat_gate]

private abbrev SfeSpec (Q R : Type) :=
  execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R

private noncomputable abbrev realPort := maliciousGMW2CircuitFamilyOfHComAndRealNetPort

private abbrev RealQ :=
  RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetQ

private abbrev RealR :=
  RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetR

-- Both `proto` and `sim` are computable (no `noncomputable` modifier).
private abbrev proto := maliciousGMW2CircuitFamilyProtocolOfHComAnd width width andOrFamily

private abbrev sim := maliciousGMW2CircuitFamilyDummySimOfHComAnd width width andOrFamily

private abbrev andOrSFE := (fsfeCircuitFamily 2 width width andOrFamily).toProtocol

private abbrev dummy : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR RealQ RealR :=
  dummyAdversary 2 _ _

/-! ### Interactive and `(κ, z)`-scaling environments -/

/-- Sends the control queries `msgs`, polls party `0`, and reports whether an output arrived. -/
private def relayThenPoll {Q R : Type} (msgs : List (ℕ → Q)) (κ : ℕ) :
    ProbOracleComp (SfeSpec Q R) Bool :=
  msgs.foldr (fun m rest => ProbOracleComp.query (spec := SfeSpec Q R) (.inr (m κ)) >>=
      fun _ => rest)
    (ProbOracleComp.query (spec := SfeSpec Q R) (.inl ((0 : Fin 2), .query)) >>=
      fun o => pure (Option.isSome o))

/-- Submits a `(κ + 1)`-bit input for party `0` whose first bit comes from `z`, then runs
`relayThenPoll msgs`. -/
private def relayEnv {Q R : Type} (msgs : List (ℕ → Q)) :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R := fun κ z =>
  ProbOracleComp.query (spec := SfeSpec Q R)
    (.inl ((0 : Fin 2), .input (z.headD false :: List.replicate κ true))) >>=
      fun _ => relayThenPoll msgs κ

private def pollStep {Q R : Type} (_ : Unit) : ProbOracleComp (SfeSpec Q R) Unit :=
  (fun _ => ()) <$> ProbOracleComp.query (spec := SfeSpec Q R) (.inl ((0 : Fin 2), .query))

/-- Polls party `0` for `κ + z.length` rounds, then runs `relayEnv msgs κ z`. -/
private def scaleEnv {Q R : Type} (msgs : List (ℕ → Q)) :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R := fun κ z =>
  OracleComp.iterate (κ + z.length) (pollStep (Q := Q) (R := R)) () >>=
    fun _ => relayEnv msgs κ z

private theorem computable_input0 {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {z : α → List Bool}
    (hκ : ComputableInPolyTime κ enc encUnary) (hz : ComputableInPolyTime z enc encBits) :
    ComputableInPolyTime (fun a => (sfeFamilyPartyPort 2).query
      ((0 : Fin 2), .input ((z a).headD false :: List.replicate (κ a) true))) enc encBits := by
  have hb : ComputableInPolyTime (fun a => (z a).headD false) enc encBool := by realize_ppt
  exact (computable_sfeFamilyParty_input ((hb.encoding_comp.bitsAppend hκ.encoding_comp).of_enc_eq
    (g := fun a => (z a).headD false :: List.replicate (κ a) true) fun _ => rfl) 0).encoding_comp

private theorem relayEnv_isPPT {Q R : Type} {control : WordPort Q R} {msgs : List (ℕ → Q)}
    (hmsgs : ∀ m ∈ msgs, ComputableInPolyTime (fun κ => control.query (m κ)) encUnary encBits) :
    (relayEnv msgs).IsPPT (sfeFamilyPartyPort 2) control := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 2) control
  have hκ : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary := by
    fun_prop
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have h : IsOraclePPTOn encEnvParam encBool fun e : EnvParam =>
      ProbOracleComp.lowerWith iE e.replyBound (relayThenPoll (R := R) msgs e.secParam) := by
    induction msgs with
    | nil =>
      have _ := (sfeFamilyPartyPort 2).replyDecoder.computableInPolyTime
      have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
          ((sfeFamilyPartyPort 2).replyDecoder.decode p.2).isSome)
          (encProd encEnvParam encBits) encBool := by realize_ppt
      refine (iE.isOraclePPTOn_lowerWith_queryBind
        (q := fun _ : EnvParam => .inl ((0 : Fin 2), .query))
        (k := fun _ w => pure ((sfeFamilyPartyPort 2).replyDecoder.decode w).isSome)
        (.const (.inl () : iE.Channel))
        (.const ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query))) hlim
        (hfin.isOraclePPTOn.of_eq fun _ => by rw [ProbOracleComp.lowerWith_pure])).of_eq
          fun e => ?_
      refine congrArg (ProbOracleComp.lowerWith iE e.replyBound)
        (congrArg (ProbOracleComp.query _ >>= ·) (funext fun o => ?_))
      exact congrArg (fun r => pure (Option.isSome r))
        ((sfeFamilyPartyPort 2).replyDecoder.decode_enc o)
    | cons m msgs ih =>
      exact iE.isOraclePPTOn_lowerWith_queryIgnore (fun e : EnvParam => .inr (m e.secParam))
        (.const (.inr () : iE.Channel)) ((hmsgs m (.head _)).comp hκ) hlim
        (ih fun m' hm' => hmsgs m' (.tail _ hm'))
  exact iE.isOraclePPTOn_lowerWith_queryIgnore
    (fun e : EnvParam => .inl ((0 : Fin 2), .input (e.aux.headD false ::
      List.replicate e.secParam true)))
    (.const (.inl () : iE.Channel)) (computable_input0 hκ (by fun_prop)) hlim h

private theorem relayEnv_hasPolyRequestCost {Q R : Type} {control : WordPort Q R}
    {msgs : List (ℕ → Q)}
    (hmsgs : ∀ m ∈ msgs, ComputableInPolyTime (fun κ => control.query (m κ)) encUnary encBits) :
    HasPolyRequestCost (sfeFamilyPartyPort 2) control (relayEnv msgs) := by
  have hκ := ComputableInPolyTime.fst encUnary encBits
  have h : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ p, OracleComp.IsCostBounded
        (WordInterface.exec (sfeFamilyPartyPort 2) control).requestCost
        (relayThenPoll (R := R) msgs p.1) (B p) := by
    induction msgs with
    | nil => exact ⟨fun _ => _, .const _, fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩
    | cons m msgs ih =>
      obtain ⟨B, hB, hcost⟩ := ih fun m' hm' => hmsgs m' (.tail _ hm')
      have _ := (hmsgs m (.head _)).comp hκ
      exact ⟨fun p => (control.query (m p.1)).length + 1 + B p, by realize_ppt,
        fun p => (OracleComp.IsCostBounded.query _).bind fun _ => hcost p⟩
  obtain ⟨B, hB, hcost⟩ := h
  have _ := computable_input0 hκ (ComputableInPolyTime.snd encUnary encBits)
  exact ⟨fun p => ((sfeFamilyPartyPort 2).query ((0 : Fin 2),
      .input (p.2.headD false :: List.replicate p.1 true))).length + 1 + B p, by realize_ppt,
    fun κ z => (OracleComp.IsCostBounded.query _).bind fun _ => hcost (κ, z)⟩

private theorem pollIter_cost {Q R : Type} (control : WordPort Q R)
    {cont : ProbOracleComp (SfeSpec Q R) Bool} {m : ℕ}
    (hcont : OracleComp.IsCostBounded
      (WordInterface.exec (sfeFamilyPartyPort 2) control).requestCost cont m) :
    ∀ k : ℕ, OracleComp.IsCostBounded
      (WordInterface.exec (sfeFamilyPartyPort 2) control).requestCost
      (OracleComp.iterate k (pollStep (Q := Q) (R := R)) () >>= fun _ => cont)
      (k * (((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)).length + 1) + m)
  | 0 => by simpa [OracleComp.iterate_zero] using hcont
  | k + 1 => by
    let iE := WordInterface.exec (sfeFamilyPartyPort 2) control
    let c := ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)).length + 1
    rw [OracleComp.iterate_succ_bind, bind_assoc]
    refine (((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (cost := iE.requestCost)
        (Sum.inr (Sum.inl ((0 : Fin 2), .query))))).bind fun _ =>
          pollIter_cost control hcont k).mono ?_
    change c + (k * c + m) ≤ (k + 1) * c + m
    rw [Nat.succ_mul]
    omega

private theorem le_of_pollIter_cost {Q R : Type} (control : WordPort Q R)
    {cont : ProbOracleComp (SfeSpec Q R) Bool} :
    ∀ (k B : ℕ), OracleComp.IsCostBounded
      (WordInterface.exec (sfeFamilyPartyPort 2) control).requestCost
      (OracleComp.iterate k (pollStep (Q := Q) (R := R)) () >>= fun _ => cont) B → k ≤ B
  | 0, _, _ => Nat.zero_le _
  | k + 1, B, h => by
    rw [OracleComp.iterate_succ_bind, bind_assoc, pollStep, bind_map_left] at h
    obtain ⟨h1, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    have hle : ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)).length + 1 ≤ B := h1
    have ih := le_of_pollIter_cost control k _ (hcont none)
    change k ≤ B - (((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)).length + 1) at ih
    omega

private theorem scaleEnv_isPPT {Q R : Type} {control : WordPort Q R} {msgs : List (ℕ → Q)}
    (hmsgs : ∀ m ∈ msgs, ComputableInPolyTime (fun κ => control.query (m κ)) encUnary encBits) :
    (scaleEnv msgs).IsPPT (sfeFamilyPartyPort 2) control := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 2) control
  have hcnt : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length)
      encEnvParam encUnary := by realize_ppt
  let step (e : EnvParam) (_ : Unit) : FunctionOracleComp iE.Channel Unit :=
    (fun _ => ()) <$> (List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool)
      (.inl (), (sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)))
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encUnit) encUnit
      (fun p => step p.1 p.2) :=
    (IsOraclePPTOn.query_take (Sum.inl () : iE.Channel) (.const _) (by fun_prop)).map
      (ComputableInPolyTime.const (encOut := encUnit) ())
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + e.aux.length) (step := step)
    hcnt (ComputableInPolyTime.const (encOut := encUnit) ()) hstep (PolyBounded.const 0)
    fun _ _ _ _ => Nat.le_add_right _ _
  refine (hloop.seq (relayEnv_isPPT hmsgs)).of_eq fun e => ?_
  change _ = ProbOracleComp.lowerWith iE e.replyBound (_ >>= _)
  rw [ProbOracleComp.lowerWith_bind]
  refine congrArg (fun p => p >>= _) ?_
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    OracleComp.interpret_iterate]
  refine congrArg (fun f => OracleComp.iterate (e.secParam + e.aux.length) f ())
    (funext fun _ => ?_)
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate, pollStep,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    Functor.map_map]
  rfl

private theorem scaleEnv_hasPolyRequestCost {Q R : Type} {control : WordPort Q R}
    {msgs : List (ℕ → Q)}
    (hmsgs : ∀ m ∈ msgs, ComputableInPolyTime (fun κ => control.query (m κ)) encUnary encBits) :
    HasPolyRequestCost (sfeFamilyPartyPort 2) control (scaleEnv msgs) := by
  obtain ⟨B, hB, hcost⟩ := relayEnv_hasPolyRequestCost hmsgs
  let c0 := ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)).length + 1
  exact ⟨fun p => (p.1 + p.2.length) * c0 + B p, by realize_ppt [c0],
    fun κ z => pollIter_cost control (hcost κ z) (κ + z.length)⟩

/-- Queries routed through `dummyAdversary`: a `(κ + 1)`-bit input for party `1`, an `AGMWNetQ`
open command, a committed-AND query to `fHComAndWord` (session `0`), a backdoor query to
`fMulOTWord` (session `1`), and an `AGMWNetQ.abort`. -/
private def realMsgs : List (ℕ → RealQ) :=
  [fun κ => .inl ((1 : Fin 2), .input (List.replicate (κ + 1) true)),
    fun _ => .inr (.inr (.inr (.inl (.startOpen 0 0 0)))),
    fun _ => .inr (.inr (.inr (.inr (.inr (.sub 0 (.inl (0, .proveAnd 0 1 2))))))),
    fun _ => .inr (.inr (.inr (.inr (.inr (.sub 1 (.inr (⟨⟨⟨0, 0, 0, 0⟩, 0, 0⟩, .query⟩ :
      SubSessionBackdoor MulOTSID OTBackdoor))))))),
    fun _ => .inr (.inr (.inr (.inl .abort)))]

private theorem realMsgs_computable : ∀ m ∈ realMsgs,
    ComputableInPolyTime (fun κ => realPort.query (m κ)) encUnary encBits := by
  intro m hm
  simp only [realMsgs, List.mem_cons, List.not_mem_nil, or_false] at hm
  obtain rfl | rfl | rfl | rfl | rfl := hm
  · exact ((ComputableInPolyTime.sumInl (sfeFamilyPartyPort 2).query
      maliciousGMW2CircuitFamilyOfHComAndCompNetPort.query).comp
        (computable_sfeFamilyParty_input
          ((ComputableInPolyTime.unary_add' .id' (.const 1)).encoding_comp) 1)).encoding_comp
  · exact .const _
  · exact .const _
  · exact .const _
  · exact .const _

private def bitMsgs : List (ℕ → List Bool) := [fun κ => List.replicate (κ + 1) true]

private theorem bitMsgs_computable : ∀ m ∈ bitMsgs,
    ComputableInPolyTime (fun κ => bitsPort.query (m κ)) encUnary encBits := by
  intro m hm
  simp only [bitMsgs, List.mem_singleton] at hm
  subst hm
  exact (ComputableInPolyTime.unary_add' .id' (.const 1)).encoding_comp

/-! ### Baseline and execution-capped emulation, scaling, and boundary families -/

-- Strict-PPT certificates, uncapped concrete/asymptotic emulation, scaling cost unboundedness in
-- `κ` alone and in `z.length` alone, and negligible sampled advantage for every corruption set.
private example (Cset : Finset (Fin 2)) {Q R : Type} (control : WordPort Q R) :
    let Z : Environment 2 _ _ RealQ RealR := scaleEnv realMsgs
    let iE := WordInterface.exec (sfeFamilyPartyPort 2) realPort
    proto.IsPPT (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHComAndCompNetPort ∧
      sim.IsPPT (sfeFamilyIdealNetPort 2) realPort ∧
      (compSim sim dummy).IsPPT (sfeFamilyIdealNetPort 2) realPort ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) control
        (maliciousGMW2CircuitFamilyOfHComAndSource control)
        (maliciousGMWCircuitFamilyTarget 2 Q R) proto andOrSFE ∧
      Computational.ConcreteEmulates (maliciousGMW2CircuitFamilyOfHComAndRuntimeSource control)
        (maliciousGMWCircuitFamilyRuntimeTarget 2 control) proto andOrSFE (fun _ b => b)
        (fun κ _ => maliciousGMW2CircuitFamilyOfHComAndErr width width andOrFamily κ) ∧
      (∀ M : ℕ, ∃ κ, ¬ OracleComp.IsCostBounded iE.requestCost (Z κ []) M) ∧
      (∀ M : ℕ, ∃ z, ¬ OracleComp.IsCostBounded iE.requestCost (Z 0 z) M) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec proto dummy Cset Z) bcUnaryDraw κ)
        (Computational.sampled (exec andOrSFE sim Cset Z) bcUnaryDraw κ)) ∧
      Computational.Close (exec proto dummy Cset Z) (exec andOrSFE (compSim sim dummy) Cset Z) :=
  have hw := computable_width
  have hC := computable_andOrFamily_code
  have hD := maliciousGMW2CircuitFamilyOfHComAndSource_eligible_dummy
  have hZ := scaleEnv_isPPT realMsgs_computable
  ⟨maliciousGMW2CircuitFamilyProtocolOfHComAnd_isPPT _ hw hC,
    maliciousGMW2CircuitFamilyDummySimOfHComAnd_isPPT _ hw hC,
    isPPT_compSim_maliciousGMW2CircuitFamilySimOfHComAnd _ hw hC hD.2,
    maliciousGMW2CircuitFamilyOfHComAnd_emulatesOn_of_syncBarrier _ hw hC control,
    maliciousGMW2CircuitFamilyOfHComAnd_concreteEmulates_of_syncBarrier andOrFamily hw hC control,
    fun M => ⟨M + 1, fun h => by
      have hle := le_of_pollIter_cost realPort (M + 1) M h
      omega⟩,
    fun M => ⟨List.replicate (M + 1) false, fun h => by
      have hle := le_of_pollIter_cost realPort (0 + (List.replicate (M + 1) false).length) M h
      simp only [List.length_replicate, Nat.zero_add] at hle
      omega⟩,
    (maliciousGMW2CircuitFamilyOfHComAnd_dummy_witness_of_syncBarrier andOrFamily hw hC).close
      Cset _ ⟨hZ, trivial⟩ bcUnaryDraw bcUnaryDraw_isPPTOn,
    (maliciousGMW2CircuitFamilyOfHComAnd_witness_of_syncBarrier andOrFamily hw hC realPort hD).close
      Cset _ ⟨hZ, trivial⟩⟩

-- Execution-capped emulation: definitional `dummyAdversary` eligibility, real/ideal `ExecCap`,
-- both closed `IsPPT` output laws, concrete and asymptotic `execCut` emulation, and closeness.
private example (Cset : Finset (Fin 2)) {Q R : Type} (control : WordPort Q R) :
    let Z : Environment 2 _ _ RealQ RealR := scaleEnv realMsgs
    (maliciousGMW2CircuitFamilyOfHComAndExecCutSource realPort).Eligible realPort dummy ∧
      Computational.ExecCap (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHComAndCompNetPort
        realPort proto dummy Cset Z ∧
      (maliciousGMWCircuitFamilyExecCutTarget 2 width width andOrFamily realPort).Tests
        (sfeFamilyPartyPort 2) realPort sim Cset Z ∧
      IsPPT encBool (fun κ z => exec proto dummy Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec andOrSFE (compSim sim dummy) Cset Z κ z) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) control
        (maliciousGMW2CircuitFamilyOfHComAndExecCutSource control)
        (maliciousGMWCircuitFamilyExecCutTarget 2 width width andOrFamily control)
        proto andOrSFE ∧
      Computational.ConcreteEmulates
        (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) control
          (maliciousGMW2CircuitFamilyOfHComAndExecCutSource control) (fun _ => 0))
        (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) control
          (maliciousGMWCircuitFamilyExecCutTarget 2 width width andOrFamily control) (fun _ => 0))
        proto andOrSFE (fun _ b => b)
        (fun κ _ => maliciousGMW2CircuitFamilyOfHComAndErr width width andOrFamily κ) ∧
      Computational.Close (exec proto dummy Cset Z) (exec andOrSFE sim Cset Z) :=
  have hw := computable_width
  have hC := computable_andOrFamily_code
  have hD := maliciousGMW2CircuitFamilyOfHComAndSource_eligible_dummy
  have hZ := scaleEnv_isPPT realMsgs_computable
  have hcost := scaleEnv_hasPolyRequestCost realMsgs_computable
  have hdummy := maliciousGMW2CircuitFamilyOfHComAnd_execCut_dummy_witness_of_syncBarrier
    andOrFamily hw hC
  ⟨hD,
    execCap_maliciousGMW2CircuitFamilyProtocolOfHComAnd_of_cost _ hw hC hD.1
      hD.2.requestCostBounded Cset hcost,
    hdummy.carry Cset _ ⟨hZ, hcost⟩,
    isPPT_real_exec_maliciousGMW2CircuitFamilyOfHComAnd_execCut _ hw hC hD.1
      hD.2.requestCostBounded Cset hZ hcost,
    isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfHComAnd_execCut _ hw hC hD.1
      hD.2.requestCostBounded Cset hZ hcost,
    maliciousGMW2CircuitFamilyOfHComAnd_emulatesOn_execCut_of_syncBarrier _ hw hC control,
    maliciousGMW2CircuitFamilyOfHComAnd_execCut_concreteEmulates_of_syncBarrier andOrFamily hw hC
      control,
    hdummy.close Cset _ ⟨hZ, hcost⟩⟩

-- Boundary circuit families: zero-width (`0 → 0`) and asymmetric growing-input (`κ + 1 → 1`).
private example {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfeFamilyPartyPort 2) control
        (maliciousGMW2CircuitFamilyOfHComAndExecCutSource control)
        (maliciousGMWCircuitFamilyExecCutTarget 2 (fun _ => 0) (fun _ => 0) zeroFamily control)
        (maliciousGMW2CircuitFamilyProtocolOfHComAnd (fun _ => 0) (fun _ => 0) zeroFamily)
        (fsfeCircuitFamily 2 (fun _ => 0) (fun _ => 0) zeroFamily).toProtocol ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) control
        (maliciousGMW2CircuitFamilyOfHComAndExecCutSource control)
        (maliciousGMWCircuitFamilyExecCutTarget 2 width (fun _ => 1) asymFamily control)
        (maliciousGMW2CircuitFamilyProtocolOfHComAnd width (fun _ => 1) asymFamily)
        (fsfeCircuitFamily 2 width (fun _ => 1) asymFamily).toProtocol := by
  have hzero : ComputableInPolyTime (fun κ => (zeroFamily κ).code) encUnary Boolean.encCode :=
    .const (zeroFamily 0).code
  have hasym : ComputableInPolyTime (fun κ => (asymFamily κ).code) encUnary Boolean.encCode :=
    (ComputableInPolyTime.const (asymFamily 0).code).of_enc_eq fun κ => rfl
  exact ⟨maliciousGMW2CircuitFamilyOfHComAnd_emulatesOn_execCut_of_syncBarrier zeroFamily
      (.const 0) hzero control,
    maliciousGMW2CircuitFamilyOfHComAnd_emulatesOn_execCut_of_syncBarrier asymFamily
      computable_width hasym control⟩

/-! ### Exact zero-error cases, concrete error bounds, and `RuntimeBudget` witnesses -/

private theorem gmwCircuitFamilyCap_andOrFamily_16 :
    gmwCircuitFamilyCap 2 width width andOrFamily 16 = 206 := by
  rw [gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
    Circuit.length_code_fst]
  simp only [Circuit.code, List.length_ofFn, andOrFamily]
  rfl

-- At `κ = 16`, `authGMW2MulCap = 1237` and the error equals `22266 / 131072 ∈ (0, 1)`. Both the
-- uncapped and execution-capped `RuntimeBudget` concrete witnesses bound the sampled advantage
-- of `scaleEnv realMsgs` at `Cset = {0}` and `Cset = {1}` under a single polynomial schedule.
private example :
    let err := maliciousGMW2CircuitFamilyOfHComAndErr width width andOrFamily 16
    authGMW2MulCap (gmwCircuitFamilyCap 2 width width andOrFamily) 16 = 1237 ∧
      err = 22266 / 131072 ∧ 0 < err ∧ err < 1 ∧
      Game.advantage
        (Computational.sampled (exec proto dummy {0} (scaleEnv realMsgs)) bcUnaryDraw 16)
        (Computational.sampled (exec andOrSFE (compSim sim dummy) {0} (scaleEnv realMsgs))
          bcUnaryDraw 16) < 1 ∧
      Game.advantage
        (Computational.sampled (exec proto dummy {1} (scaleEnv realMsgs)) bcUnaryDraw 16)
        (Computational.sampled (exec andOrSFE (compSim sim dummy) {1} (scaleEnv realMsgs))
          bcUnaryDraw 16) < 1 := by
  have hmul : authGMW2MulCap (gmwCircuitFamilyCap 2 width width andOrFamily) 16 = 1237 := by
    simp only [authGMW2MulCap, gmwCircuitFamilyCap_andOrFamily_16]
  have herr : maliciousGMW2CircuitFamilyOfHComAndErr width width andOrFamily 16 =
      22266 / 131072 := by
    norm_num [maliciousGMW2CircuitFamilyOfHComAndErr, hmul]
  have hlt : maliciousGMW2CircuitFamilyOfHComAndErr width width andOrFamily 16 < 1 := by
    rw [herr]
    norm_num
  have hZ := scaleEnv_isPPT realMsgs_computable
  have hcost := scaleEnv_hasPolyRequestCost realMsgs_computable
  obtain ⟨budget, _, hfloor, hrun⟩ := Computational.exists_polyRuntimeSchedule hZ
    bcUnaryDraw_isPPTOn (fun _ => 0) (.const 0)
  have hD := maliciousGMW2CircuitFamilyOfHComAndSource_eligible_dummy
  have w0 := maliciousGMW2CircuitFamilyOfHComAnd_concreteWitness_of_syncBarrier andOrFamily
    computable_width computable_andOrFamily_code realPort (A := dummy) hD
  have w1 := maliciousGMW2CircuitFamilyOfHComAnd_execCut_concreteWitness_of_syncBarrier andOrFamily
    computable_width computable_andOrFamily_code realPort (A := dummy) hD
  have hpos : 0 < maliciousGMW2CircuitFamilyOfHComAndErr width width andOrFamily 16 := by
    rw [herr]
    norm_num
  refine ⟨hmul, herr, hpos, hlt, ?_, ?_⟩
  · exact (w0.bound 16 (budget 16) {0} _ bcUnaryDraw ⟨trivial, hfloor 16, hrun 16⟩).trans_lt hlt
  · exact (w1.bound 16 (budget 16) {1} _ bcUnaryDraw ⟨hcost, hfloor 16, hrun 16⟩).trans_lt hlt

-- All four static corruption sets for arbitrary (possibly unbounded) adversaries and environments,
-- with no call bound; exact zero error at `∅` and `{0, 1}`; and negligibility for an arbitrary
-- selector-gated (possibly non-computable) circuit family of polynomially bounded capacity.
private example {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R)
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
    (Zd : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) RealQ RealR)
    (sel : ℕ → Bool) (κ : ℕ) (z : List Bool) :
    let err := maliciousGMW2CircuitFamilyOfHComAndErr width width andOrFamily κ
    let idFam (k : ℕ) : Circuit Boolean.signature (2 * width k) (2 * width k) :=
      { size := 0, program := .empty, outputs := Wire.input }
    let selFam (k : ℕ) := if sel k then andOrFamily k else idFam k
    (exec proto dummy ∅ Zd κ z).eval = (exec andOrSFE sim ∅ Zd κ z).eval ∧
      (exec proto dummy {0, 1} Zd κ z).eval = (exec andOrSFE sim {0, 1} Zd κ z).eval ∧
      advantage proto andOrSFE A (compSim sim A) ∅ Z κ z = 0 ∧
      advantage proto andOrSFE A (compSim sim A) {0, 1} Z κ z = 0 ∧
      advantage proto andOrSFE dummy sim {1} Zd κ z ≤ err ∧
      advantage proto andOrSFE A (compSim sim A) {0} Z κ z ≤ err ∧
      advantage proto andOrSFE A (compSim sim A) {1} Z κ z ≤ err ∧
      Negligible (maliciousGMW2CircuitFamilyOfHComAndErr width width selFam) := by
  intro err idFam selFam
  have hcap : PolynomiallyBounded (gmwCircuitFamilyCap 2 width width selFam) := by
    refine (show PolynomiallyBounded (fun k => 12 * (k + 1) + 2) by fun_prop).mono
      (Filter.Eventually.of_forall fun k => ?_)
    rw [gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
      Circuit.length_code_fst]
    cases hsel : sel k
    · simp only [selFam, hsel, Bool.false_eq_true, ↓reduceIte, idFam, Circuit.code,
        List.length_ofFn, width, cfWidth]
      omega
    · simp only [selFam, hsel, ↓reduceIte, andOrFamily, Circuit.code, List.length_ofFn, width,
        cfWidth]
      omega
  refine ⟨eval_exec_maliciousGMW2CircuitFamilyOfHComAnd_eq _ _ _ (by decide) Zd κ z,
    eval_exec_maliciousGMW2CircuitFamilyOfHComAnd_eq _ _ _ (by decide) Zd κ z, ?_, ?_,
    advantage_maliciousGMW2CircuitFamilyOfHComAnd_dummy_le _ _ _ {1} Zd κ z,
    advantage_maliciousGMW2CircuitFamilyOfHComAnd_compSim_le _ _ _ A {0} Z κ z,
    advantage_maliciousGMW2CircuitFamilyOfHComAnd_compSim_le _ _ _ A {1} Z κ z,
    negligible_maliciousGMW2CircuitFamilyOfHComAndErr selFam hcap⟩
  · rw [advantage, eval_exec_maliciousGMW2CircuitFamilyOfHComAnd_compSim_eq _ _ _ A (by decide),
      Game.advantage_self]
  · rw [advantage, eval_exec_maliciousGMW2CircuitFamilyOfHComAnd_compSim_eq _ _ _ A (by decide),
      Game.advantage_self]

/-! ### Non-steady adversary and non-PPT-assumed environment -/

private def probeQuery : RealQ := .inl ((0 : Fin 2), .query)

private noncomputable abbrev storeReplyAdv2 :
    ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR
      (List Bool) (List Bool) :=
  storeReplyAdv realPort probeQuery

private theorem not_steady_storeReplyAdv2 :
    ¬ SteadyAdversaryAdmissible realPort bitsPort storeReplyAdv2 :=
  not_steady_storeReplyAdv realPort probeQuery
    (r := fun k => .inl (some (.output (List.replicate k true)))) fun _ _ h => by
      have hlist := SFEOutput.output.inj (Option.some.inj (Sum.inl.inj h))
      simpa only [List.length_replicate] using congrArg List.length hlist

-- `storeReplyAdv2` is rejected by both source profiles yet accepted by the real-side `ExecCap`
-- and both closed `IsPPT` output laws (no `SteadyAdversaryAdmissible`) for every corruption set.
private example (Cset : Finset (Fin 2)) :
    let Z : Environment 2 _ _ (List Bool) (List Bool) := scaleEnv bitMsgs
    ¬ (maliciousGMW2CircuitFamilyOfHComAndSource bitsPort).Eligible bitsPort storeReplyAdv2 ∧
      ¬ (maliciousGMW2CircuitFamilyOfHComAndExecCutSource bitsPort).Eligible bitsPort
        storeReplyAdv2 ∧
      Computational.ExecCap (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHComAndCompNetPort
        bitsPort proto storeReplyAdv2 Cset Z ∧
      IsPPT encBool (fun κ z => exec proto storeReplyAdv2 Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec andOrSFE (compSim sim storeReplyAdv2) Cset Z κ z) :=
  have hw := computable_width
  have hC := computable_andOrFamily_code
  have hA := storeReplyAdv_isPPT (n := 2) realPort probeQuery
  have hAc := storeReplyAdv_requestCostBounded (n := 2) realPort probeQuery
  have hZ := scaleEnv_isPPT bitMsgs_computable
  have hcost := scaleEnv_hasPolyRequestCost bitMsgs_computable
  ⟨fun h => not_steady_storeReplyAdv2 h.2, fun h => not_steady_storeReplyAdv2 h.2,
    execCap_maliciousGMW2CircuitFamilyProtocolOfHComAnd_of_cost _ hw hC hA hAc Cset hcost,
    isPPT_real_exec_maliciousGMW2CircuitFamilyOfHComAnd_execCut _ hw hC hA hAc Cset hZ hcost,
    isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfHComAnd_execCut _ hw hC hA hAc Cset hZ hcost⟩

-- `execCap_maliciousGMW2CircuitFamilyProtocolOfHComAnd_of_cost` does not require
-- `Environment.IsPPT`: an arbitrary predicate `P` and arbitrary `PolynomiallyBounded` poll schedule
-- `sched` (neither assumed computable) suffice against the non-steady `storeReplyAdv2`.
private example (P : ℕ → List Bool → Bool) (sched : ℕ → ℕ) (hsched : PolynomiallyBounded sched)
    (Cset : Finset (Fin 2)) :
    let Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool) (List Bool) :=
      fun κ z => OracleComp.iterate (sched κ) pollStep () >>= fun _ => pure (P κ z)
    Computational.ExecCap (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHComAndCompNetPort
      bitsPort proto storeReplyAdv2 Cset Z := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hsched
  let c0 := ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)).length + 1
  have hB : ComputableInPolyTime (fun p : ℕ × List Bool => c * (p.1 + 1) ^ d * c0 + 0)
      (encProd encUnary encBits) encUnary := by realize_ppt [c0]
  refine execCap_maliciousGMW2CircuitFamilyProtocolOfHComAnd_of_cost andOrFamily computable_width
    computable_andOrFamily_code (storeReplyAdv_isPPT realPort probeQuery)
    (storeReplyAdv_requestCostBounded realPort probeQuery) Cset
    ⟨_, hB, fun κ z => (pollIter_cost bitsPort (OracleComp.IsCostBounded.pure _ 0) (sched κ)).mono
      (Nat.add_le_add_right (Nat.mul_le_mul_right c0 (hcd κ)) 0)⟩

/-! ### Echo-doubling separation (`#10521`) and broken-endpoint refutations -/

/-- Two-party stateless adversary that never uses the network and answers `w` by `w ++ w`. -/
private def doublingAdv2 {NQ NR : Type} : Adversary 2 (List Bool) (List Bool) NQ NR := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem doublingAdv2_isPPT {NQ NR : Type} (net : WordPort NQ NR) :
    (doublingAdv2 (NQ := NQ) (NR := NR)).IsPPT net bitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hreq).prod
      (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
        fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem doublingAdv2_steady {NQ NR : Type} (net : WordPort NQ NR) :
    SteadyAdversaryAdmissible net bitsPort (doublingAdv2 (NQ := NQ) (NR := NR)) where
  steady := by
    obtain ⟨a⟩ := doublingAdv2_isPPT net
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

-- Positive side of `doublingAdv2`: not globally `Machine.IsReplyBounded`, yet eligible and accepted
-- by the hardened `execCut` witness and both closed `IsPPT` laws on the scaling `scaleEnv bitMsgs`.
private example (Cset : Finset (Fin 2)) :
    let A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR _ _ :=
        doublingAdv2
    let Z : Environment 2 _ _ (List Bool) (List Bool) := scaleEnv bitMsgs
    (maliciousGMW2CircuitFamilyOfHComAndExecCutSource bitsPort).Eligible bitsPort A ∧
      ¬ Machine.IsReplyBounded A (WordInterface.net realPort) (WordInterface.net bitsPort) ∧
      (∀ M : ℕ, ∃ κ, ¬ OracleComp.IsCostBounded
        (WordInterface.exec (sfeFamilyPartyPort 2) bitsPort).requestCost (Z κ []) M) ∧
      (maliciousGMWCircuitFamilyExecCutTarget 2 width width andOrFamily bitsPort).Tests
        (sfeFamilyPartyPort 2) bitsPort (compSim sim A) Cset Z ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec proto A Cset Z) bcUnaryDraw κ)
        (Computational.sampled (exec andOrSFE (compSim sim A) Cset Z) bcUnaryDraw κ)) ∧
      IsPPT encBool (fun κ z => exec proto A Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec andOrSFE (compSim sim A) Cset Z κ z) := by
  intro A Z
  have hw := computable_width
  have hC := computable_andOrFamily_code
  have hA : (maliciousGMW2CircuitFamilyOfHComAndExecCutSource bitsPort).Eligible bitsPort A :=
    ⟨doublingAdv2_isPPT realPort, doublingAdv2_steady realPort⟩
  have hZ := scaleEnv_isPPT bitMsgs_computable
  have hcost := scaleEnv_hasPolyRequestCost bitMsgs_computable
  have w := maliciousGMW2CircuitFamilyOfHComAnd_execCut_witness_of_syncBarrier andOrFamily hw hC
    bitsPort hA
  refine ⟨hA, ?_, fun M => ⟨M + 1, fun h => by
      have hle := le_of_pollIter_cost bitsPort (M + 1) M h
      omega⟩,
    w.carry Cset Z ⟨hZ, hcost⟩,
    w.close Cset Z ⟨hZ, hcost⟩ bcUnaryDraw bcUnaryDraw_isPPTOn,
    isPPT_real_exec_maliciousGMW2CircuitFamilyOfHComAnd_execCut _ hw hC hA.1
      hA.2.requestCostBounded Cset hZ hcost,
    isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfHComAnd_execCut _ hw hC hA.1
      hA.2.requestCostBounded Cset hZ hcost⟩
  rintro ⟨bound, _, hbound⟩
  let u := List.replicate (bound ⟨0, 0, ∅⟩ + 1) true
  have h := hbound ⟨0, 0, ∅⟩ u PUnit.unit (u ++ u, PUnit.unit) (by
    simp only [A, doublingAdv2, StateT.run, ProbOracleComp.lowerWith_pure]
    exact Set.mem_singleton_self _)
  change (u ++ u).length ≤ _ at h
  simp only [u, List.length_append, List.length_replicate] at h
  omega

/-- Two-party environment feeding each control reply back as the next request for `κ + 1` rounds. -/
private def feedbackEnv2 :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool) (List Bool) :=
  fun κ _ => do
    let _ ← OracleComp.iterate (κ + 1)
      (fun w => ProbOracleComp.query (spec := SfeSpec (List Bool) (List Bool)) (.inr w)) [true]
    pure true

private theorem feedbackEnv2_isPPT : feedbackEnv2.IsPPT (sfeFamilyPartyPort 2) bitsPort := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 2) bitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (count := fun e => e.secParam + 1)
    (by fun_prop) (ComputableInPolyTime.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).of_eq fun e => ?_
  rw [feedbackEnv2, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem two_pow_mul_le_of_repliesFitOn2 {ιI : Type} {I : ιI → Type}
    {iI : WordInterface I} {M : Machine I (SfeSpec (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp (SfeSpec (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec (sfeFamilyPartyPort 2) bitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := SfeSpec (List Bool) (List Bool)) (.inr u)) w >>= cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := SfeSpec (List Bool) (List Bool))
      (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem not_adversaryCap_feedbackEnv2 {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (Cset : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ Cset).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap (sfeFamilyPartyPort 2) net bitsPort S Cset feedbackEnv2 := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ Cset).init.eval.support_nonempty
  have h := two_pow_mul_le_of_repliesFitOn2 (M := liftAdversary (S κ Cset)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

-- Negative side of `#10521`: `feedbackEnv2` with `doublingAdv2` is admitted by the uncapped source
-- and target, yet fails `AdversaryCap` and `ExecCap` on both real and ideal sides, is rejected by
-- both capped profiles, and admits no witness from the uncapped source into the capped target.
private example (Cset : Finset (Fin 2)) :
    let A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR _ _ :=
        doublingAdv2
    let S := compSim sim A
    let src := maliciousGMW2CircuitFamilyOfHComAndSource bitsPort
    let tgtCut := maliciousGMWCircuitFamilyExecCutTarget 2 width width andOrFamily bitsPort
    src.Tests (sfeFamilyPartyPort 2) bitsPort A Cset feedbackEnv2 ∧
      (maliciousGMWCircuitFamilyTarget 2 _ _).Tests (sfeFamilyPartyPort 2) bitsPort S Cset
        feedbackEnv2 ∧
      ¬ Computational.ExecCap (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHComAndCompNetPort
        bitsPort proto A Cset feedbackEnv2 ∧
      ¬ Computational.ExecCap (sfeFamilyPartyPort 2) (sfeBackPort 2) bitsPort andOrSFE S Cset
        feedbackEnv2 ∧
      ¬ tgtCut.Tests (sfeFamilyPartyPort 2) bitsPort S Cset feedbackEnv2 ∧
      ¬ (maliciousGMW2CircuitFamilyOfHComAndExecCutSource bitsPort).Tests (sfeFamilyPartyPort 2)
        bitsPort A Cset feedbackEnv2 ∧
      ¬ Nonempty (Computational.Witness (sfeFamilyPartyPort 2) bitsPort src tgtCut
        proto andOrSFE A S) := by
  intro A S src tgtCut
  have hfb := feedbackEnv2_isPPT
  have hNoReal : ¬ Computational.AdversaryCap (sfeFamilyPartyPort 2) realPort bitsPort A Cset
      feedbackEnv2 := not_adversaryCap_feedbackEnv2 Cset fun _ _ s => ⟨s, rfl⟩
  have hNoSim : ¬ Computational.AdversaryCap (sfeFamilyPartyPort 2) (sfeFamilyIdealNetPort 2)
      bitsPort S Cset feedbackEnv2 := not_adversaryCap_feedbackEnv2 Cset fun _ _ s => ⟨s, by
    simp only [S, A, compSim, Machine.comp, doublingAdv2, StateT.run, Machine.runFrom_pure,
      map_pure]
    rfl⟩
  have hNoTgt : ¬ tgtCut.Tests (sfeFamilyPartyPort 2) bitsPort S Cset feedbackEnv2 :=
    fun h => hNoSim h.2.1
  have hA := doublingAdv2_isPPT (NQ := RealQ) (NR := RealR) realPort
  exact ⟨⟨hfb, trivial⟩, ⟨hfb, trivial⟩, fun h => hNoReal h.1, fun h => hNoSim h.1, hNoTgt,
    fun h => hNoReal ((hA.liftAdversary (party := sfeFamilyPartyPort 2)).replyCapOn_of_cost
      Cset feedbackEnv2 h.2),
    fun ⟨w⟩ => hNoTgt (w.carry Cset feedbackEnv2 ⟨hfb, trivial⟩)⟩

/-- Broken endpoint answering every party query with `[true]` before both inputs arrive. -/
private def eager {NQ NR : Type} (r : NR) :
    Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun
      | .inl _ => pure (some (.output [true]))
      | .inr _ => pure r }

private theorem eval_run_relayEnv_nil {Q R : Type}
    (M : Machine OracleSpec.empty (SfeSpec Q R)) (κ : ℕ) (z : List Bool) (b : Bool)
    (h : ∀ s ∈ M.init.eval.support, ∃ (o₁ o₂ : Option (SFEOutput (List Bool))) (s₁ s₂ : M.State),
      Machine.closeEval ((M.handle (.inl ((0 : Fin 2),
        .input (z.headD false :: List.replicate κ true)))).run s) = PMF.pure (o₁, s₁) ∧
      Machine.closeEval ((M.handle (.inl ((0 : Fin 2), .query))).run s₁) = PMF.pure (o₂, s₂) ∧
      o₂.isSome = b) :
    (M.run (relayEnv [] κ z)).eval = PMF.pure b := by
  rw [Machine.eval_run_eq_bind_closeEval]
  refine (PMF.bind_congr_on_support _ _ _ fun s hs => ?_).trans (PMF.bind_const _ _)
  obtain ⟨o₁, o₂, s₁, s₂, h₁, h₂, rfl⟩ := h s hs
  rw [Machine.closeEval_runFrom, relayEnv, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, h₁, PMF.pure_bind, relayThenPoll, List.foldr_nil,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, h₂, PMF.pure_bind,
    ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem exec_andOrSFE_poll {Q R : Type}
    (S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2) Q R) (κ : ℕ) (z : List Bool) :
    (exec andOrSFE S ∅ (relayEnv []) κ z).eval = PMF.pure false := by
  let M := execMachine andOrSFE S κ ∅
  let mkSt (sA : (S κ ∅).State) (sF : SFEFamilyState 2) : M.State := (sA, sF)
  have hinit : M.init.eval = (S κ ∅).init.eval.map fun sA => mkSt sA { secParam := κ } := by
    simp only [M, mkSt, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, andOrSFE, fsfeCircuitFamily, IdealFunctionality.toProtocol,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.map]
    rfl
  have hstep (x : SFEInput (List Bool)) (sA : (S κ ∅).State) (sF : SFEFamilyState 2) :
      Machine.closeEval ((M.handle (.inl ((0 : Fin 2), x))).run (mkSt sA sF)) =
        PMF.pure ((SFEFamilyState.input width width andOrFamily 0 x sF).1,
          mkSt sA (SFEFamilyState.input width width andOrFamily 0 x sF).2) := by
    simp only [M, mkSt, execMachine, Machine.closeEval, Machine.comp, liftAdversary,
      Machine.liftRight, corruptRouter, andOrSFE, fsfeCircuitFamily,
      IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure]
    rfl
  refine eval_run_relayEnv_nil M κ z false fun s hs => ?_
  rw [hinit, PMF.mem_support_map_iff] at hs
  obtain ⟨sA, _, rfl⟩ := hs
  refine ⟨_, _, _, _, hstep _ sA _, hstep .query sA _, ?_⟩
  rw [SFEFamilyState.input_query_of_not_allSubmitted (j := 1)]
  · rfl
  · simp [SFEFamilyState.input, SFEState.input]
  · simp [SFEFamilyState.input, SFEState.input]

private theorem exec_eager_poll {NQ NR Q R : Type} (r : NR)
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (eager r) A ∅ (relayEnv []) κ z).eval = PMF.pure true :=
  eval_run_relayEnv_nil (execMachine (eager r) A κ ∅) κ z true fun s _ =>
    ⟨_, _, s, s, rfl, rfl, rfl⟩

private theorem not_close_of_eval {x y : Computational.Run}
    (hx : ∀ κ z, (x κ z).eval = PMF.pure true) (hy : ∀ κ z, (y κ z).eval = PMF.pure false) :
    ¬ Computational.Close x y := fun h => by
  have hlim := h bcUnaryDraw bcUnaryDraw_isPPTOn 0
  simp [Computational.sampled, hx, hy, Game.succProbability] at hlim

-- Broken-endpoint refutations (uncapped and execution-capped, real and ideal sides).
private example :
    let src := maliciousGMW2CircuitFamilyOfHComAndSource realPort
    let srcCut := maliciousGMW2CircuitFamilyOfHComAndExecCutSource realPort
    let tgt := maliciousGMWCircuitFamilyTarget 2 RealQ RealR
    let tgtCut := maliciousGMWCircuitFamilyExecCutTarget 2 width width andOrFamily realPort
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) realPort src tgt (eager (.inl ())) andOrSFE ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) realPort src tgt proto (eager .ack) ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) realPort srcCut tgtCut
        (eager (.inl ())) andOrSFE ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) realPort srcCut tgtCut
        proto (eager .ack) := by
  intro src srcCut tgt tgtCut
  have hD := maliciousGMW2CircuitFamilyOfHComAndSource_eligible_dummy
  have hnil : ∀ m ∈ ([] : List (ℕ → RealQ)),
      ComputableInPolyTime (fun κ => realPort.query (m κ)) encUnary encBits :=
    fun _ h => absurd h List.not_mem_nil
  have hZ := relayEnv_isPPT hnil
  have hcost := relayEnv_hasPolyRequestCost hnil
  have hproto (κ : ℕ) (z : List Bool) :
      (exec proto dummy ∅ (relayEnv []) κ z).eval = PMF.pure false :=
    (eval_exec_maliciousGMW2CircuitFamilyOfHComAnd_eq _ _ _ (by decide) _ κ z).trans
      (exec_andOrSFE_poll sim κ z)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h dummy hD
    exact not_close_of_eval (exec_eager_poll _ dummy) (exec_andOrSFE_poll S)
      (w.close ∅ _ ⟨hZ, trivial⟩)
  · obtain ⟨S, w⟩ := h dummy hD
    exact not_close_of_eval (exec_eager_poll _ S) hproto (w.close ∅ _ ⟨hZ, trivial⟩).symm
  · obtain ⟨S, w⟩ := h dummy hD
    exact not_close_of_eval (exec_eager_poll _ dummy) (exec_andOrSFE_poll S)
      (w.close ∅ _ ⟨hZ, hcost⟩)
  · obtain ⟨S, w⟩ := h dummy hD
    exact not_close_of_eval (exec_eager_poll _ S) hproto (w.close ∅ _ ⟨hZ, hcost⟩).symm

end CslibFrontierTests.Crypto.UCMaliciousGMW2CircuitFamilyOfHComAnd

namespace CslibFrontierTests.Crypto.UCAuthGMWMultiParty

section MaliciousGMWCircuitFamilyOfDolevStrong

/-! ### Threshold composition with a growing family, without an ideal broadcast slot -/

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCMaliciousGMW2CircuitFamilyOfHComAnd
  (width andOrFamily andOrSFE computable_andOrFamily_code zeroFamily scaleEnv bitMsgs
    bitMsgs_computable scaleEnv_isPPT scaleEnv_hasPolyRequestCost doublingAdv2 doublingAdv2_isPPT
    doublingAdv2_steady feedbackEnv2 feedbackEnv2_isPPT not_adversaryCap_feedbackEnv2 eager
    relayEnv relayEnv_isPPT relayEnv_hasPolyRequestCost exec_eager_poll exec_andOrSFE_poll
    not_close_of_eval)
open scoped NNReal

private abbrev DSQuery (n : ℕ) :=
  RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongRealQ n)

private abbrev DSReply (n : ℕ) :=
  RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongRealR n)

private abbrev dsDummy (n : ℕ) := dummyAdversary n (DSQuery n) (DSReply n)

-- Exercise the Dolev–Strong slot, commitment slot, and first multiplication slot through the
-- authenticated network, with auxiliary-input-dependent party traffic and unary sampling.
private def dsSlot : DSQuery 3 :=
  .inr (.inr (.inr (.sub 0 (.inl (1, (⟨1, 0⟩, .broadcast [true]))))))

private def dsCommit : DSQuery 3 :=
  .inr (.inr (.inr (.sub (0 : Fin (pairCount 3 + 1)).succ (.inl (1, .queryCommit 0 2)))))

private def dsMul : DSQuery 3 :=
  .inr (.inr (.inr (.sub (⟨0, by decide⟩ : Fin (pairCount 3)).succ.succ (.inl (1, .queryMul 4)))))

private abbrev dsPoll : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (DSQuery 3) (DSReply 3) :=
  cfBCPollEnv 3 2 (fun _ => dsSlot) dsCommit dsMul

private noncomputable abbrev dsPort3 := maliciousGMWCircuitFamilyOfDolevStrongRealNetPort 3

private theorem dsPoll_ppt : dsPoll.IsPPT (sfeFamilyPartyPort 3) dsPort3 :=
  cfBCPollEnv_isPPT 3 2 dsPort3 (q := fun _ => dsSlot) (.const (dsPort3.query dsSlot))
    dsCommit dsMul

private theorem dsPoll_cost : HasPolyRequestCost (sfeFamilyPartyPort 3) dsPort3 dsPoll :=
  cfBCPollEnv_hasPolyCost 3 2 dsPort3 (q := fun _ => dsSlot) (.const (dsPort3.query dsSlot))
    dsCommit dsMul

-- `{1}` is not downward closed. The same tester fails at `t = 0`, whereas the exceptional
-- full-corruption case remains admissible.
private example :
    let D : Finset (Fin 3) := {1}
    let src := maliciousGMWCircuitFamilyOfDolevStrongThresholdSource 3 0 dsPort3
    let cut := maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource 3 0 dsPort3
    (¬ ∀ i j : Fin 3, i < j → j ∈ D → i ∈ D) ∧
      ¬ src.Tests (sfeFamilyPartyPort 3) dsPort3 (dsDummy 3) D dsPoll ∧
      ¬ cut.Tests (sfeFamilyPartyPort 3) dsPort3 (dsDummy 3) D dsPoll ∧
      cut.Tests (sfeFamilyPartyPort 3) dsPort3 (dsDummy 3) Finset.univ dsPoll := by
  intro D src cut
  have hbad : ¬ (D.card ≤ 0 ∨ D = Finset.univ) := by
    unfold D
    decide
  exact ⟨fun h => (by simp [D] : (0 : Fin 3) ∉ D) (h 0 1 (by decide) (by simp [D])),
    fun h => hbad h.2, fun h => hbad h.2.1, ⟨dsPoll_ppt, .inr rfl, dsPoll_cost⟩⟩

-- Certificates and pointwise bound at the non-downward-closed singleton.
private example (z : List Bool) :
    let C := cfGrowingAndFamily 3
    let P := maliciousGMWCircuitFamilyProtocolOfDolevStrong 3 1 cfWidth cfWidth C
    let S := maliciousGMWCircuitFamilySimOfDolevStrong 3 1 cfWidth cfWidth C
    P.IsPPT (sfeFamilyPartyPort 3) (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfDolevStrongRealNetPort 3)) ∧
      S.IsPPT (sfeFamilyIdealNetPort 3) dsPort3 ∧
      (compSim S (dsDummy 3)).IsPPT (sfeFamilyIdealNetPort 3) dsPort3 ∧
      advantage P (fsfeCircuitFamily 3 cfWidth cfWidth C).toProtocol (dsDummy 3)
        (compSim S (dsDummy 3)) {1} dsPoll 20 z < 1 := by
  intro C P S
  have hc := computable_cfGrowingAndFamily_code 3
  have hd := maliciousGMWCircuitFamilyOfDolevStrongThresholdSource_eligible_dummy 3 1
  refine ⟨maliciousGMWCircuitFamilyProtocolOfDolevStrong_isPPT 3 1 C cfWidth_polyTime hc,
    maliciousGMWCircuitFamilySimOfDolevStrong_isPPT 3 1 C cfWidth_polyTime hc,
    isPPT_compSim_maliciousGMWCircuitFamilySimOfDolevStrong 3 1 dsPort3 C cfWidth_polyTime hc hd.2,
    ?_⟩
  have h := advantage_maliciousGMWCircuitFamilyOfDolevStrong_compSim_le
    3 1 cfWidth cfWidth C (dsDummy 3) {1} dsPoll 20 z (.inl (by decide))
  exact (h.trans (corruptErr_le_authGMWWordErr _ ({1} : Finset (Fin 3)) 20)).trans_lt
    cfBCErr_growingAnd_20.2.2

-- A concrete admitted tester is carried all the way to the execution-capped ideal target.
private example :
    (maliciousGMWCircuitFamilyExecCutTarget 3 cfWidth cfWidth (cfGrowingAndFamily 3) dsPort3).Tests
      (sfeFamilyPartyPort 3) dsPort3
      (compSim
        (maliciousGMWCircuitFamilySimOfDolevStrong 3 1 cfWidth cfWidth (cfGrowingAndFamily 3))
        (dsDummy 3)) {1} dsPoll := by
  have hc := computable_cfGrowingAndFamily_code 3
  have hd := maliciousGMWCircuitFamilyOfDolevStrongThresholdSource_eligible_dummy 3 1
  have u := maliciousGMWCircuitFamilyOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
    3 1 dsPort3 (cfGrowingAndFamily 3) cfWidth_polyTime hc hd
  have hw := u.toWitness_runtime (.const 0) fun _ _ => negligible_authGMWWordErr 3
    (polynomiallyBounded_gmwCircuitFamilyCap 3 cfWidth_polyTime hc)
  exact hw.carry {1} dsPoll ⟨dsPoll_ppt, .inl (by decide), dsPoll_cost⟩

-- Apply both concrete emulations to the same family; no preselected adversary or tester.
private example (t : ℕ) :
    let C := cfGrowingAndFamily 3
    let p := sfeFamilyPartyPort 3
    let rt := fun src => Computational.ConcreteProfile.ofRuntime p bitsPort src (fun _ => 0)
    let P := maliciousGMWCircuitFamilyProtocolOfDolevStrong 3 t cfWidth cfWidth C
    let F := (fsfeCircuitFamily 3 cfWidth cfWidth C).toProtocol
    let err := fun κ (_ : Computational.RuntimeBudget) =>
      authGMWWordErr 3 (gmwCircuitFamilyCap 3 cfWidth cfWidth C) κ
    Computational.ConcreteEmulates
      (rt (maliciousGMWCircuitFamilyOfDolevStrongThresholdSource 3 t bitsPort))
      (maliciousGMWCircuitFamilyRuntimeTarget 3 bitsPort) P F (fun _ b => b) err ∧
      Computational.ConcreteEmulates
        (rt (maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource 3 t bitsPort))
        (Computational.ConcreteProfile.ofRuntime p bitsPort
          (maliciousGMWCircuitFamilyExecCutTarget 3 cfWidth cfWidth C bitsPort) (fun _ => 0))
        P F (fun _ b => b) err :=
  have hc := computable_cfGrowingAndFamily_code 3
  ⟨maliciousGMWCircuitFamilyOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le
      3 t bitsPort _ cfWidth_polyTime hc,
    maliciousGMWCircuitFamilyOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le
      3 t bitsPort _ cfWidth_polyTime hc⟩

-- No word ports or nonzero-party assumption are needed for the distributional statement.
private example (t κ : ℕ) (z : List Bool)
    (Z : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool)) (DSQuery 0) (DSReply 0)) :
    let w := fun _ : ℕ => 0
    (exec (maliciousGMWCircuitFamilyProtocolOfDolevStrong 0 t w w zeroFamily)
      (dsDummy 0) ∅ Z κ z).eval =
      (exec (fsfeCircuitFamily 0 w w zeroFamily).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfDolevStrong 0 t w w zeroFamily) (dsDummy 0))
        ∅ Z κ z).eval :=
  eval_exec_maliciousGMWCircuitFamilyOfDolevStrong_eq_of_le_one 0 t (fun _ => 0) (fun _ => 0)
    zeroFamily (dsDummy 0) ∅ Z κ z (by decide)

private example (D : Finset (Fin 1)) (κ : ℕ) (z : List Bool)
    (Z : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) (DSQuery 1) (DSReply 1)) :
    let C := cfGrowingAndFamily 1
    (exec (maliciousGMWCircuitFamilyProtocolOfDolevStrong 1 0 width width C)
      (dsDummy 1) D Z κ z).eval =
      (exec (fsfeCircuitFamily 1 width width C).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfDolevStrong 1 0 width width C) (dsDummy 1))
        D Z κ z).eval :=
  eval_exec_maliciousGMWCircuitFamilyOfDolevStrong_eq_of_le_one 1 0 width width
    (cfGrowingAndFamily 1) (dsDummy 1) D Z κ z le_rfl

private noncomputable abbrev dsPort := maliciousGMWCircuitFamilyOfDolevStrongRealNetPort 2
private abbrev dsProto (t : ℕ) := maliciousGMWCircuitFamilyProtocolOfDolevStrong 2 t width width
  andOrFamily
private abbrev dsSim (t : ℕ) :=
  maliciousGMWCircuitFamilySimOfDolevStrong 2 t width width andOrFamily

-- Expand the paired signature machine even for a proper corruption set above threshold.
private example (κ : ℕ) (z : List Bool) (D : Finset (Fin 2)) :
    let cap := gmwCircuitFamilyCap 2 width width andOrFamily
    let sub := compose (DolevStrong.multiDSHybrid 2 0 (authGMWBCCap 2 cap) multiBCBitMsgCap)
      (DolevStrong.fMultiSyncSigWord 2 1 (authGMWBCCap 2 cap) multiBCBitMsgCap).toProtocol
    let slots := singleSlotProto (SubIn := AuthGMWBCSubIn 2) (SubOut := AuthGMWBCSubOut 2)
      sub (authGMWSubFamilyWord 2 cap)
    let P := compose (maliciousGMWCircuitFamilyHybrid 2 width width andOrFamily)
      (composeHetFamily (authGMWHybridWordOfBC 2 cap) slots)
    (exec (dsProto 0) (dsDummy 2) D (relayEnv []) κ z).eval =
      (exec P (dsDummy 2) D (relayEnv []) κ z).eval :=
  eval_exec_maliciousGMWCircuitFamilyProtocolOfDolevStrong_eq_compose 2 0 width width
    andOrFamily (dsDummy 2) D (relayEnv []) κ z

-- Non-steady, yet all execution laws hold even when `{1}` exceeds `t = 0`.
private example (D : Finset (Fin 2)) (t : ℕ) :
    let q : DSQuery 2 := .inl (0, .query)
    let A := storeReplyAdv (n := 2) dsPort q
    let Z := scaleEnv (R := List Bool) bitMsgs
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongThresholdSource 2 t bitsPort).Eligible bitsPort A ∧
      Computational.ExecCap (sfeFamilyPartyPort 2)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfDolevStrongRealNetPort 2)) bitsPort (dsProto t) A D Z ∧
      IsPPT encBool (fun κ z => exec (dsProto t) A D Z κ z) ∧
      IsPPT encBool (fun κ z => exec andOrSFE (compSim (dsSim t) A) D Z κ z) := by
  intro q A Z
  have ha := storeReplyAdv_isPPT (n := 2) dsPort q
  have hc := storeReplyAdv_requestCostBounded (n := 2) dsPort q
  have hz := scaleEnv_isPPT bitMsgs_computable
  have hk := scaleEnv_hasPolyRequestCost bitMsgs_computable
  have hC := computable_andOrFamily_code
  refine ⟨fun h => ?_, execCap_maliciousGMWCircuitFamilyProtocolOfDolevStrong_of_cost
    2 t _ cfWidth_polyTime hC ha hc D hk,
    isPPT_real_exec_maliciousGMWCircuitFamilyOfDolevStrong_of_cost
      2 t _ cfWidth_polyTime hC ha hc D hz hk,
    isPPT_ideal_exec_maliciousGMWCircuitFamilyOfDolevStrong_of_cost
      2 t _ cfWidth_polyTime hC ha hc D hz hk⟩
  refine not_steady_storeReplyAdv dsPort q
    (r := fun k => .inl (some (.output (List.replicate k true)))) ?_ h.2
  intro i j hij
  simpa only [List.length_replicate] using congrArg List.length
    (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj hij)))

-- Echo feedback is a strict-PPT tester in the uncapped model but has no polynomial cap on
-- either execution. Its exclusion from the capped source is not a threshold failure.
private example :
    let A := doublingAdv2 (NQ := DSQuery 2) (NR := DSReply 2)
    let S := compSim (dsSim 1) A
    let D : Finset (Fin 2) := {1}
    let src := maliciousGMWCircuitFamilyOfDolevStrongThresholdSource 2 1 bitsPort
    let cut := maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource 2 1 bitsPort
    src.Eligible bitsPort A ∧ src.Tests (sfeFamilyPartyPort 2) bitsPort A D feedbackEnv2 ∧
      ¬ cut.Tests (sfeFamilyPartyPort 2) bitsPort A D feedbackEnv2 ∧
      ¬ Computational.AdversaryCap (sfeFamilyPartyPort 2) dsPort bitsPort A D feedbackEnv2 ∧
      ¬ Computational.AdversaryCap (sfeFamilyPartyPort 2) (sfeFamilyIdealNetPort 2) bitsPort S D
        feedbackEnv2 ∧
      Computational.Close (exec (dsProto 1) A D feedbackEnv2) (exec andOrSFE S D feedbackEnv2) := by
  intro A S D src cut
  have ha : src.Eligible bitsPort A := ⟨doublingAdv2_isPPT dsPort, doublingAdv2_steady dsPort⟩
  have hr : ¬ Computational.AdversaryCap (sfeFamilyPartyPort 2) dsPort bitsPort A D feedbackEnv2 :=
    not_adversaryCap_feedbackEnv2 D fun _ _ s => ⟨s, rfl⟩
  have ht : src.Tests (sfeFamilyPartyPort 2) bitsPort A D feedbackEnv2 :=
    ⟨feedbackEnv2_isPPT, .inl (by simp [D])⟩
  have w := maliciousGMWCircuitFamilyOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
    2 1 bitsPort andOrFamily cfWidth_polyTime computable_andOrFamily_code ha
  refine ⟨ha, ht, fun h => hr (ha.1.liftAdversary.replyCapOn_of_cost D feedbackEnv2 h.2.2),
    hr, not_adversaryCap_feedbackEnv2 D ?_, ?_⟩
  · intro κ u s
    refine ⟨s, ?_⟩
    simp only [S, A, compSim, Machine.comp, doublingAdv2, StateT.run, Machine.runFrom_pure,
      map_pure]
    rfl
  · have u := w.toWitness_runtime (.const 0) fun _ _ => negligible_authGMWWordErr 2
      (polynomiallyBounded_gmwCircuitFamilyCap 2 cfWidth_polyTime computable_andOrFamily_code)
    exact u.close D feedbackEnv2 ht

-- The premature-output protocol fails against every simulator. The actual protocol satisfies
-- both emulation goals and is also exact for the all-corrupt exception at `t = 0`.
private example :
    let src := maliciousGMWCircuitFamilyOfDolevStrongThresholdSource 2 0 dsPort
    let cut := maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource 2 0 dsPort
    let tgt := maliciousGMWCircuitFamilyTarget 2 (DSQuery 2) (DSReply 2)
    let cap := maliciousGMWCircuitFamilyExecCutTarget 2 width width andOrFamily dsPort
    let em := Computational.EmulatesOn (sfeFamilyPartyPort 2) dsPort
    em src tgt (dsProto 0) andOrSFE ∧ em cut cap (dsProto 0) andOrSFE ∧
      ¬ em src tgt (eager (.inl ())) andOrSFE ∧ ¬ em cut cap (eager (.inl ())) andOrSFE ∧
      ∀ D : Finset (Fin 2), D = ∅ ∨ D = Finset.univ → ∀ κ z,
        (exec (dsProto 0) (dsDummy 2) D (relayEnv []) κ z).eval =
          (exec andOrSFE (compSim (dsSim 0) (dsDummy 2)) D (relayEnv []) κ z).eval := by
  intro src cut tgt cap em
  have hd := maliciousGMWCircuitFamilyOfDolevStrongThresholdSource_eligible_dummy 2 0
  have hn : ∀ m ∈ ([] : List (ℕ → DSQuery 2)),
      ComputableInPolyTime (fun κ => dsPort.query (m κ)) encUnary encBits :=
    fun _ h => absurd h List.not_mem_nil
  have hz := relayEnv_isPPT hn
  have hk := relayEnv_hasPolyRequestCost hn
  refine ⟨maliciousGMWCircuitFamilyOfDolevStrong_emulatesOn_admissible_of_syncBarrier_of_card_le
      2 0 dsPort andOrFamily cfWidth_polyTime computable_andOrFamily_code,
    maliciousGMWCircuitFamilyOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le
      2 0 dsPort andOrFamily cfWidth_polyTime computable_andOrFamily_code, ?_, ?_,
    fun D h κ z => eval_exec_maliciousGMWCircuitFamilyOfDolevStrong_eq_of_empty_or_univ
      2 0 width width andOrFamily (dsDummy 2) D (relayEnv []) κ z h⟩
  · intro h
    obtain ⟨S, w⟩ := h (dsDummy 2) hd
    exact not_close_of_eval (exec_eager_poll _ (dsDummy 2)) (exec_andOrSFE_poll S)
      (w.close ∅ _ ⟨hz, .inl (by decide)⟩)
  · intro h
    obtain ⟨S, w⟩ := h (dsDummy 2) hd
    exact not_close_of_eval (exec_eager_poll _ (dsDummy 2)) (exec_andOrSFE_poll S)
      (w.close ∅ _ ⟨hz, .inl (by decide), hk⟩)

end MaliciousGMWCircuitFamilyOfDolevStrong

end CslibFrontierTests.Crypto.UCAuthGMWMultiParty

/-! ## Multi-party authenticated GMW over explicit broadcast and bit OT (`#1212`, `#10521`) -/

namespace CslibFrontierTests.Crypto.UCAuthGMWWordOfBCBitOT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCAuthGMWMultiParty
  (bitsPort bcCap bcUnaryDraw bcUnaryDraw_isPPTOn doublingAdv doublingAdv_isPPT doublingAdv_steady
    feedbackEnv feedbackEnv_isPPT not_adversaryCap_feedbackEnv storeReplyAdv storeReplyAdv_isPPT
    storeReplyAdv_requestCostBounded not_steady_storeReplyAdv)
open scoped NNReal

private theorem bcCap_unary : ComputableInPolyTime bcCap encUnary encUnary := by
  realize_ppt [bcCap]

-- Direct checks for shared `computable_authGMWCaps_unary` and `authGMWOfBitOTBaseErr_eq`.
private example (n κ : ℕ) :
    ComputableInPolyTime (authGMWMultiCap n bcCap) encUnary encUnary ∧
      ComputableInPolyTime (authGMWPairCap bcCap) encUnary encUnary ∧
      ComputableInPolyTime (multiHComPairCap n (authGMWMultiCap n bcCap)) encUnary encUnary ∧
      authGMWOfBitOTBaseErr n bcCap κ =
        multiHComWordOfBitOTErr n (authGMWMultiCap n bcCap) κ +
          (pairCount n : ℝ≥0) * hComMulOfBitOTErr (authGMWPairCap bcCap) κ +
          authGMWWordErr n bcCap κ := by
  obtain ⟨h1, h2, h3⟩ := computable_authGMWCaps_unary n bcCap_unary
  exact ⟨h1, h2, h3, authGMWOfBitOTBaseErr_eq n bcCap κ⟩

private abbrev ARQ := AuthGMWOfBCBitOTRealQ
private abbrev ARR := AuthGMWOfBCBitOTRealR
private abbrev ACQ := AuthGMWOfBCBitOTCompNetQ
private abbrev ACR := AuthGMWOfBCBitOTCompNetR

-- The protocol, both simulators, and both call-indexed source profiles are computable Lean defs.
private def proto3 := authGMWWordProtocolOfBCBitOT 3 bcCap
private def tailSim3 := authGMWWordTailSimOfBCBitOT 3 bcCap
private def sim3 := authGMWWordSimOfBCBitOT 3 bcCap
private def callSrc3 := authGMWOfBCBitOTCallSource 3 bitsPort
private def execCallSrc3 := authGMWOfBCBitOTExecCutCallSource 3 bitsPort

private abbrev slot1 (n : ℕ) : Fin (pairCount n + 2) := (0 : Fin (pairCount n + 1)).succ

private def outerBCFin {n : ℕ} (i : Fin n) : ARQ n :=
  .inr (.sub 0 (.inr (⟨0, i⟩, .finalize)))

private def innerBCFin {n : ℕ} (i : Fin n) : ARQ n :=
  .inr (.sub (slot1 n) (.inr (.sub 0 (.inr (⟨0, i⟩, .finalize)))))

private def pairMulInit {n : ℕ} (a b : Fin n) (h : a ≠ b := by decide) : ARQ n :=
  .inr (.sub (findPair a b h).succ.succ (.inr (.outer (.initR 0))))

/-! ### Boundary `n = 0`, wire types, port round trips, and certificates -/

/-- At `n = 0`, both `Fin 0 × AuthGMWInput 0` and slot `0`'s backdoor query type are empty, so no
total `WordPort` exists for either; slot reply types match the three component families. -/
private example (R : Type) :
    let e0 : Fin (pairCount 2) := ⟨0, by decide⟩
    IsEmpty (WordPort (Fin 0 × AuthGMWInput 0) R) ∧
      IsEmpty (WordPort (AuthGMWOfBCBitOTSubBackQ 0 0) R) ∧
      AuthGMWOfBCBitOTSubBackR 0 0 = BroadcastBackR 0 (List Bool) ∧
      AuthGMWOfBCBitOTSubBackR 2 (slot1 2) = MultiHComOfBCBitOTCompNetR 2 ∧
      AuthGMWOfBCBitOTSubBackR 2 e0.succ.succ = HComMulOfBitOTCompNetR :=
  ⟨⟨fun p => (p.queryDecoder.decode []).1.elim0⟩,
    ⟨fun p => (p.queryDecoder.decode []).1.sender.elim0⟩, rfl, rfl, rfl⟩

/-- Queries and replies on the outer network, outer `fMultiBCWord` slot `0`, inner slot `1`
(`MultiHComWordOfBCBitOT`), and pairwise slot `e.succ.succ` (`HComMulWordOfBitOT`) survive
`SubBackPort`, `CompNetPort`, and `RealNetPort` round trips, with distinct encodings across the two
separate `fMultiBCWord` slots. -/
private example :
    let p1 := authGMWOfBCBitOTRealNetPort 1
    let p3 := authGMWOfBCBitOTRealNetPort 3
    let c3 := authGMWOfBCBitOTCompNetPort 3
    let e0 : Fin (pairCount 3) := findPair (1 : Fin 3) 2 (by decide)
    let sb0 := authGMWOfBCBitOTSubBackPort 1 0
    let sb1 := authGMWOfBCBitOTSubBackPort 1 (slot1 1)
    let sb2 := authGMWOfBCBitOTSubBackPort 3 e0.succ.succ
    let q0 : AuthGMWOfBCBitOTSubBackQ 1 0 := (⟨0, 0⟩, .finalize)
    let q1 : AuthGMWOfBCBitOTSubBackQ 1 (slot1 1) := .outer (.step (.abort 0))
    let q2 : AuthGMWOfBCBitOTSubBackQ 3 e0.succ.succ := .outer (.initR 0)
    let cq : ACQ 3 := .outer (.step .abort)
    let cr : ACR 3 := .inl .ack
    sb0.queryDecoder.decode (sb0.query q0) = q0 ∧
      sb1.queryDecoder.decode (sb1.query q1) = q1 ∧
      sb2.queryDecoder.decode (sb2.query q2) = q2 ∧
      c3.queryDecoder.decode (c3.query cq) = cq ∧
      c3.replyDecoder.decode (c3.reply cr) = cr ∧
      p1.queryDecoder.decode (p1.query (.inr (.outer (.recv 0 (.openReady 0 2 0))))) =
        .inr (.outer (.recv 0 (.openReady 0 2 0))) ∧
      p1.queryDecoder.decode (p1.query (outerBCFin 0)) = outerBCFin 0 ∧
      p1.queryDecoder.decode (p1.query (innerBCFin 0)) = innerBCFin 0 ∧
      p3.queryDecoder.decode (p3.query (pairMulInit 1 2)) = pairMulInit 1 2 ∧
      p1.query (outerBCFin 0) ≠ p1.query (innerBCFin 0) :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    fun h => by
      have heq := (authGMWOfBCBitOTRealNetPort 1).query.injective h
      simp only [outerBCFin, innerBCFin, Sum.inr.injEq] at heq
      cases heq⟩

/-- Uniform strict-PPT, steadiness, and composed-simulator certificates at `n = 1` and `n = 3`, plus
exact simulation at `n = 0` and `n = 1` (for arbitrary `C₁` and `cap`). -/
private example (cap' : ℕ → ℕ) (κ : ℕ) (z : List Bool) (C₁ : Finset (Fin 1))
    (Z₀ : Environment 0 (AuthGMWInput 0) AuthGMWOutput (ARQ 0) (ARR 0))
    (Z₁ : Environment 1 (AuthGMWInput 1) AuthGMWOutput (ARQ 1) (ARR 1)) :=
  let hD := authGMWOfBCBitOTSource_eligible_dummy 3
  And.intro (authGMWWordProtocolOfBCBitOT_isPPT 1 bcCap_unary) <|
  And.intro (authGMWWordProtocolOfBCBitOT_isPPT 3 bcCap_unary) <|
  And.intro (steadyAdversaryAdmissible_authGMWWordTailSimOfBCBitOT 3 bcCap_unary) <|
  And.intro (steadyAdversaryAdmissible_authGMWWordSimOfBCBitOT 3 bcCap_unary) <|
  And.intro (authGMWWordSimOfBCBitOT_isPPT 1 bcCap_unary) <|
  And.intro (authGMWWordSimOfBCBitOT_isPPT 3 bcCap_unary) <|
  And.intro (isPPT_compSim_authGMWWordSimOfBCBitOT 3 bcCap_unary hD.2) <|
  And.intro (eval_exec_authGMWWordOfBCBitOT_dummy_eq_of_le_one (Nat.zero_le 1) cap' ∅ Z₀ κ z)
    (eval_exec_authGMWWordOfBCBitOT_dummy_eq_of_le_one le_rfl cap' C₁ Z₁ κ z)

/-! ### Explicit error bounds, pointwise theorems, and negligibility -/

private theorem err_60_lt (n : ℕ) (hn : n ∈ ({1, 2, 3, 4} : Finset ℕ)) :
    0 < authGMWOfBCBitOTErr n bcCap 60 4 ∧ authGMWOfBCBitOTErr n bcCap 60 4 < 1 := by
  have hp1 : pairCount 1 = 0 := by decide
  have hp2 : pairCount 2 = 1 := by decide
  have hp3 : pairCount 3 = 3 := by decide
  have hp4 : pairCount 4 = 6 := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl <;>
    (simp only [authGMWOfBCBitOTErr, authGMWOfBitOTBaseErr, authGMWBitOTComErr,
      authGMWOfHCom2OTBaseErr, hComMulOfHCom2Err, authGMWWordErr, hComMulBitOTOTErr, hComMulOTErr,
      hComMulOTCalls, hComMulBitOTSlotSimBudget, ucAbsorbBound, authGMWBCHybridBudget,
      authGMWHybridBudget, authGMWMultiCap, mpGMWMultiStride, authGMWPairCap, mpGMWPairStride,
      mulExtCap, mulSlotStride, mulOTLen, mulCheckReps, bcCap, hp1, hp2, hp3, hp4]
     norm_num)

/-- Error-bound boundary facts: `0` at `n = 0`; positive call-independent `n = 1` bound equal to
`authGMWMultiCap 1 bcCap 60 * 2⁻¹ ^ 61` despite exact `n = 1` simulation; strict ordering
`empty/univ < base < total < 1` at `n = 3, κ = 60, q = 4`; negligibility at `n = 0` and `n = 3`;
and non-negligibility when `cap κ = 2 ^ κ` at `n = 3`. -/
private example (κ q : ℕ) :
    authGMWOfBCBitOTErr 0 bcCap κ q = 0 ∧
      authGMWOfBCBitOTErr 1 bcCap 60 4 = authGMWOfBitOTBaseErr 1 bcCap 60 ∧
      authGMWOfBitOTBaseErr 1 bcCap 60 =
        (authGMWMultiCap 1 bcCap 60 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 61 ∧
      0 < authGMWOfBitOTBaseErr 1 bcCap 60 ∧
      (pairCount 3 : ℝ≥0) * ((mulExtCap (authGMWPairCap bcCap) 60 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 60) <
        authGMWOfBitOTBaseErr 3 bcCap 60 ∧
      authGMWOfBitOTBaseErr 3 bcCap 60 < authGMWOfBCBitOTErr 3 bcCap 60 4 ∧
      Negligible (fun k => authGMWOfBCBitOTErr 0 bcCap k (k + 1)) ∧
      Negligible (fun k => authGMWOfBCBitOTErr 3 bcCap k (k + 1)) ∧
      ¬ Negligible (fun k => authGMWOfBCBitOTErr 3 (fun m => 2 ^ m) k 0) := by
  have hpoly : PolynomiallyBounded bcCap := bcCap_unary.polynomiallyBounded
  have hq : PolynomiallyBounded (fun k : ℕ => k + 1) := by fun_prop
  have hp0 : pairCount 0 = 0 := by decide
  have hp1 : pairCount 1 = 0 := by decide
  have hp3 : pairCount 3 = 3 := by decide
  refine ⟨by simp [authGMWOfBCBitOTErr, authGMWOfBitOTBaseErr, authGMWBitOTComErr,
      authGMWOfHCom2OTBaseErr, authGMWWordErr, hp0],
    by simp [authGMWOfBCBitOTErr, hp1],
    by simp [authGMWOfBitOTBaseErr, authGMWBitOTComErr, authGMWOfHCom2OTBaseErr, authGMWWordErr,
      hp1],
    by simpa [authGMWOfBCBitOTErr, hp1] using (err_60_lt 1 (by decide)).1,
    ?_, ?_, negligible_authGMWOfBCBitOTErr 0 hpoly hq,
    negligible_authGMWOfBCBitOTErr 3 hpoly hq, fun hneg => ?_⟩
  · simp only [authGMWOfBitOTBaseErr, authGMWBitOTComErr, authGMWOfHCom2OTBaseErr,
      hComMulOfHCom2Err, authGMWWordErr, authGMWMultiCap, mpGMWMultiStride, authGMWPairCap,
      mpGMWPairStride, mulExtCap, mulSlotStride, mulOTLen, mulCheckReps, hp3, bcCap]
    norm_num
  · simp only [authGMWOfBCBitOTErr, hComMulBitOTOTErr, hComMulOTErr, hComMulOTCalls,
      hComMulBitOTSlotSimBudget, ucAbsorbBound, authGMWBCHybridBudget, authGMWHybridBudget, hp3]
    exact lt_add_of_pos_right _ (by norm_num)
  · refine not_negligible_const (c := 15) (by norm_num) (negligible_of_le hneg fun k => ?_)
    have hpow : (2 : ℝ≥0) ^ k * (2 : ℝ≥0)⁻¹ ^ (k + 1) = (2 : ℝ≥0)⁻¹ := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    have hk : (30 : ℝ≥0) ≤ ((3 * (3 - 1) * (k + 5) : ℕ) : ℝ≥0) := by
      exact_mod_cast (by omega : 30 ≤ 3 * (3 - 1) * (k + 5))
    have hle : (15 : ℝ≥0) ≤ authGMWWordErr 3 (fun m => 2 ^ m) k := by
      calc (15 : ℝ≥0) = 30 * ((2 : ℝ≥0) ^ k * (2 : ℝ≥0)⁻¹ ^ (k + 1)) := by
              rw [hpow]
              norm_num
        _ ≤ ((3 * (3 - 1) * (k + 5) : ℕ) : ℝ≥0) *
              ((2 : ℝ≥0) ^ k * (2 : ℝ≥0)⁻¹ ^ (k + 1)) := mul_le_mul_of_nonneg_right hk zero_le
        _ = authGMWWordErr 3 (fun m => 2 ^ m) k := by
              simp only [authGMWWordErr, Nat.cast_pow, Nat.cast_ofNat]
              ring
    exact hle.trans ((le_add_of_nonneg_left zero_le).trans
      ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)))

/-- Pointwise tail, general dishonest-majority (`C = {1, 2}`), downward-closed dishonest-majority
(`C = {0, 1}`), and `∅`/`univ` bounds, including zero tail and zero `∅` advantage at `n = 1`. -/
private example {Q R : Type} (z : List Bool)
    (A₁ : ExecAdversary 1 (AuthGMWInput 1) AuthGMWOutput (ACQ 1) (ACR 1) Q R)
    (Z₁ : Environment 1 (AuthGMWInput 1) AuthGMWOutput Q R)
    (Z₁' : Environment 1 (AuthGMWInput 1) AuthGMWOutput (ARQ 1) (ARR 1))
    (hZ₁' : ProbOracleComp.IsQueryBounded (Z₁' 60 z) 4)
    (A₃ : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (ACQ 3) (ACR 3) Q R)
    (Z₃ : Environment 3 (AuthGMWInput 3) AuthGMWOutput Q R)
    (hZ₃ : ProbOracleComp.IsQueryBounded (absorbAdversary {1, 2} A₃ Z₃ 60 z) 4)
    (Z₃' : Environment 3 (AuthGMWInput 3) AuthGMWOutput (ARQ 3) (ARR 3))
    (hZ₃' : ProbOracleComp.IsQueryBounded (Z₃' 60 z) 4) :
    advantage (authGMWWordProtocolOfBCBitOT 1 bcCap) (authGMWWordProtocolOfBC 1 bcCap)
        (dummyAdversary 1 _ _) (authGMWWordTailSimOfBCBitOT 1 bcCap) ∅ Z₁' 60 z = 0 ∧
      advantage (authGMWWordProtocolOfBCBitOT 1 bcCap) (fAuthGMWWord 1 bcCap).toProtocol A₁
        (compSim (authGMWWordSimOfBCBitOT 1 bcCap) A₁) ∅ Z₁ 60 z = 0 ∧
      advantage proto3 (authGMWWordProtocolOfBC 3 bcCap) (dummyAdversary 3 _ _)
        tailSim3 {1, 2} Z₃' 60 z ≤
        multiHComErr 3 (authGMWMultiCap 3 bcCap) {1, 2} 60 +
          ((({1, 2} : Finset (Fin 3)).card * (3 - ({1, 2} : Finset (Fin 3)).card) *
            (2 * max (60 + 1) (2 * 60)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 60 +
          (pairCount 3 : ℝ≥0) * hComMulOfBitOTTotalErr (authGMWPairCap bcCap) 60
            (ucAbsorbBound 4 (authGMWBCHybridBudget 3)) ∧
      advantage proto3 (fAuthGMWWord 3 bcCap).toProtocol A₃ (compSim sim3 A₃) {1, 2} Z₃ 60 z < 1 ∧
      advantage proto3 (fAuthGMWWord 3 bcCap).toProtocol A₃ (compSim sim3 A₃) {0, 1} Z₃ 60 z ≤
        authGMWOfBitOTBaseErr 3 bcCap 60 ∧
      advantage proto3 (fAuthGMWWord 3 bcCap).toProtocol A₃ (compSim sim3 A₃) ∅ Z₃ 60 z ≤
        (pairCount 3 : ℝ≥0) * ((mulExtCap (authGMWPairCap bcCap) 60 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 60) ∧
      advantage proto3 (fAuthGMWWord 3 bcCap).toProtocol A₃ (compSim sim3 A₃) Finset.univ Z₃ 60 z ≤
        (pairCount 3 : ℝ≥0) *
          ((mulExtCap (authGMWPairCap bcCap) 60 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 60) := by
  have hp1 : pairCount 1 = 0 := by decide
  exact ⟨nonpos_iff_eq_zero.mp
      ((advantage_authGMWWordOfBCBitOT_tail_le bcCap ∅ Z₁' 60 4 z hZ₁').trans_eq (by simp [hp1])),
    nonpos_iff_eq_zero.mp
      ((advantage_authGMWWordOfBCBitOT_compSim_le_of_empty_or_univ bcCap A₁ (.inl rfl)
        Z₁ 60 z).trans_eq (by simp [hp1])),
    advantage_authGMWWordOfBCBitOT_tail_le bcCap {1, 2} Z₃' 60 4 z hZ₃',
    (advantage_authGMWWordOfBCBitOT_compSim_le bcCap A₃ {1, 2} Z₃ 60 4 z hZ₃).trans_lt
      (err_60_lt 3 (by decide)).2,
    advantage_authGMWWordOfBCBitOT_compSim_le_of_exact bcCap A₃ (by decide) Z₃ 60 z,
    advantage_authGMWWordOfBCBitOT_compSim_le_of_empty_or_univ bcCap A₃ (.inl rfl) Z₃ 60 z,
    advantage_authGMWWordOfBCBitOT_compSim_le_of_empty_or_univ bcCap A₃ (.inr rfl) Z₃ 60 z⟩

/-! ### `(κ, z)`-scaling interactive environment -/

/-- Party `i` queries `.queryOpen (κ + z.length)` and XORs `out.isSome` with `z.headD false`. -/
private def probeEnv (n : ℕ) (i : Fin n) {Q R : Type} :
    Environment n (AuthGMWInput n) AuthGMWOutput Q R := fun κ z =>
  queryParty i (.queryOpen (κ + z.length)) >>= fun out =>
    pure (xor out.isSome (z.headD false))

/-- Four-query interactive environment: sends `.openTo (κ + z.length) i`, sends two control queries
`q₁` and `q₂`, and finishes with `probeEnv n i`. -/
private def openProbeEnv (n : ℕ) (i : Fin n) {Q R : Type} (q₁ q₂ : Q) :
    Environment n (AuthGMWInput n) AuthGMWOutput Q R := fun κ z =>
  queryParty i (.openTo (κ + z.length) i) >>= fun _ =>
    queryAdv q₁ >>= fun _ =>
      queryAdv q₂ >>= fun _ => probeEnv n i κ z

private theorem computable_openQueries (n : ℕ) [NeZero n] (i : Fin n) {α : Type}
    {enc : α ↪ List Bool} {κ : α → ℕ} {z : α → List Bool}
    (hκ : ComputableInPolyTime κ enc encUnary) (hz : ComputableInPolyTime z enc encBits) :
    ComputableInPolyTime
        (fun a => (authGMWPartyPort n).query (i, .openTo (κ a + (z a).length) i)) enc encBits ∧
      ComputableInPolyTime
        (fun a => (authGMWPartyPort n).query (i, .queryOpen (κ a + (z a).length))) enc encBits := by
  have hi := ComputableInPolyTime.const (encIn := enc) (encOut := encFinEnum (Fin n)) i
  have hw : ComputableInPolyTime (fun a => κ a + (z a).length) enc encNat := by realize_ppt
  exact ⟨(hi.prod (computable_authGMWInput_openTo hw hi)).encoding_comp,
    (hi.prod (computable_authGMWInput_queryOpen hw)).encoding_comp⟩

private theorem isPPT_probeEnv (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (port : WordPort Q R) : (probeEnv n i).IsPPT (authGMWPartyPort n) port := by
  let iface := WordInterface.exec (authGMWPartyPort n) port
  have hq := (computable_openQueries n i
    (show ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary by realize_ppt)
    (show ComputableInPolyTime (fun e : EnvParam => e.aux) encEnvParam encBits by realize_ppt)).2
  let wNone := (authGMWPartyPort n).reply none
  have hpost : ComputableInPolyTime
      (fun p : EnvParam × List Bool => xor (!decide (p.2 = wNone)) (p.1.aux.headD false))
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (iface.isOraclePPTOn_lowerWith_queryBind
    (q := fun e : EnvParam => Sum.inl (i, .queryOpen (e.secParam + e.aux.length)))
    (k := fun e w => pure (xor (!decide (w = wNone)) (e.aux.headD false)))
    (.const (encOut := encFinite iface.Channel) (.inl ())) hq (by realize_ppt)
    (iface.isOraclePPTOn_lowerWith_pure hpost)).of_eq fun e =>
      congrArg (ProbOracleComp.lowerWith iface e.replyBound) <| bind_congr fun r => by
        change pure (xor (!decide ((authGMWPartyPort n).reply r = (authGMWPartyPort n).reply none))
          (e.aux.headD false)) = pure (xor r.isSome (e.aux.headD false))
        cases r <;> simp [(authGMWPartyPort n).reply.injective.eq_iff]

private theorem hasPolyRequestCost_probeEnv (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (port : WordPort Q R) : HasPolyRequestCost (authGMWPartyPort n) port (probeEnv n i) := by
  have _ := (computable_openQueries n i
    (ComputableInPolyTime.fst encUnary encBits) (.snd encUnary encBits)).2
  exact ⟨fun p => ((authGMWPartyPort n).query (i, .queryOpen (p.1 + p.2.length))).length + 1 + 0,
    by realize_ppt, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private theorem isPPT_openProbeEnv (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (port : WordPort Q R) (q₁ q₂ : Q) :
    (openProbeEnv n i q₁ q₂).IsPPT (authGMWPartyPort n) port := by
  let iface := WordInterface.exec (authGMWPartyPort n) port
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hopen := (computable_openQueries n i
    (show ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary by realize_ppt)
    (show ComputableInPolyTime (fun e : EnvParam => e.aux) encEnvParam encBits by realize_ppt)).1
  exact iface.isOraclePPTOn_lowerWith_queryIgnore
    (fun e : EnvParam => Sum.inl (i, .openTo (e.secParam + e.aux.length) i))
    (.const (encOut := encFinite iface.Channel) (.inl ())) hopen hlim
    (iface.isOraclePPTOn_lowerWith_queryIgnore (fun _ => Sum.inr q₁)
      (.const (encOut := encFinite iface.Channel) (.inr ())) (.const _) hlim
      (iface.isOraclePPTOn_lowerWith_queryIgnore (fun _ => Sum.inr q₂)
        (.const (encOut := encFinite iface.Channel) (.inr ())) (.const _) hlim
        (isPPT_probeEnv n i port)))

private theorem hasPolyRequestCost_openProbeEnv (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (port : WordPort Q R) (q₁ q₂ : Q) :
    HasPolyRequestCost (authGMWPartyPort n) port (openProbeEnv n i q₁ q₂) := by
  obtain ⟨B, hB, hle⟩ := hasPolyRequestCost_probeEnv n i port
  have _ := (computable_openQueries n i
    (ComputableInPolyTime.fst encUnary encBits) (.snd encUnary encBits)).1
  exact ⟨fun p => ((authGMWPartyPort n).query (i, .openTo (p.1 + p.2.length) i)).length + 1 +
      ((port.query q₁).length + 1 + ((port.query q₂).length + 1 + B p)),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => hle κ z⟩

private theorem isQueryBounded_openProbeEnv (n : ℕ) (i : Fin n) {Q R : Type} (q₁ q₂ : Q)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (openProbeEnv n i (R := R) q₁ q₂ κ z) 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `openProbeEnv`'s request cost is unbounded by any constant in `κ` alone (`z = []`) and
independently in `z.length` alone (`κ = 0`). -/
private example (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type} (port : WordPort Q R) (q₁ q₂ : Q) :
    (¬ ∃ B : ℕ, ∀ κ, OracleComp.IsCostBounded
      (WordInterface.exec (authGMWPartyPort n) port).requestCost
      (openProbeEnv n i (R := R) q₁ q₂ κ []) B) ∧
    (¬ ∃ B : ℕ, ∀ z, OracleComp.IsCostBounded
      (WordInterface.exec (authGMWPartyPort n) port).requestCost
      (openProbeEnv n i (R := R) q₁ q₂ 0 z) B) := by
  have hbad (B κ : ℕ) (z : List Bool) (hsum : κ + z.length = 2 ^ B)
      (h : OracleComp.IsCostBounded (WordInterface.exec (authGMWPartyPort n) port).requestCost
        (openProbeEnv n i (R := R) q₁ q₂ κ z) B) : False := by
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h).1
    change ((authGMWPartyPort n).query (i, .openTo (κ + z.length) i)).length + 1 ≤ B at h1
    rw [hsum] at h1
    have hlen := length_authGMWPartyPort_query_openTo_le n i (2 ^ B) i
    have hpow : (encNat (2 ^ B)).length = B + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_pow]
    omega
  exact ⟨fun ⟨B, hB⟩ => hbad B (2 ^ B) [] (by simp) (hB (2 ^ B)),
    fun ⟨B, hB⟩ => hbad B 0 (List.replicate (2 ^ B) false) (by simp) (hB _)⟩

/-! ### Positive joint closeout, polymorphic emulation, and call-budget rejections -/

private def closeEnv (n : ℕ) (i : Fin n) (q₂ : AuthGMWOfBCBitOTRealQ n) :
    Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n) :=
  openProbeEnv n i (R := AuthGMWOfBCBitOTRealR n) (outerBCFin i) q₂

private theorem uncapped_closeout (n κ₀ : ℕ) [NeZero n] (i : Fin n)
    (q₂ : AuthGMWOfBCBitOTRealQ n) (C : Finset (Fin n))
    (hlt : authGMWOfBCBitOTErr n bcCap κ₀ 4 < 1) :
    (authGMWOfBCBitOTSource n (authGMWOfBCBitOTRealNetPort n)).Tests
        (authGMWPartyPort n) (authGMWOfBCBitOTRealNetPort n)
        (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
        C (closeEnv n i q₂) ∧
      (authGMWWordTarget n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n)).Tests
        (authGMWPartyPort n) (authGMWOfBCBitOTRealNetPort n)
        (authGMWWordSimOfBCBitOT n bcCap) C (closeEnv n i q₂) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfBCBitOT n bcCap)
          (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
          C (closeEnv n i q₂)) bcUnaryDraw κ)
        (Computational.sampled (exec (fAuthGMWWord n bcCap).toProtocol
          (authGMWWordSimOfBCBitOT n bcCap) C (closeEnv n i q₂)) bcUnaryDraw κ)) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfBCBitOT n bcCap)
          (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
          C (closeEnv n i q₂)) bcUnaryDraw κ)
        (Computational.sampled (exec (fAuthGMWWord n bcCap).toProtocol
          (compSim (authGMWWordSimOfBCBitOT n bcCap)
            (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n)))
          C (closeEnv n i q₂)) bcUnaryDraw κ)) ∧
      Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfBCBitOT n bcCap)
          (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
          C (closeEnv n i q₂)) bcUnaryDraw κ₀)
        (Computational.sampled (exec (fAuthGMWWord n bcCap).toProtocol
          (compSim (authGMWWordSimOfBCBitOT n bcCap)
            (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n)))
          C (closeEnv n i q₂)) bcUnaryDraw κ₀) < 1 := by
  have hD := authGMWOfBCBitOTSource_eligible_dummy n
  have hZ : (closeEnv n i q₂).IsPPT (authGMWPartyPort n) (authGMWOfBCBitOTRealNetPort n) :=
    isPPT_openProbeEnv n i (authGMWOfBCBitOTRealNetPort n) (outerBCFin i) q₂
  have hq : ∀ κ z, ProbOracleComp.IsQueryBounded
      (absorbAdversary C (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
        (closeEnv n i q₂) κ z) 4 := fun κ z => by
    rw [absorbAdversary_dummy]
    exact isQueryBounded_openProbeEnv n i (outerBCFin i) q₂ κ z
  have hU : (authGMWOfBCBitOTSource n (authGMWOfBCBitOTRealNetPort n)).Tests
      (authGMWPartyPort n) (authGMWOfBCBitOTRealNetPort n)
      (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
      C (closeEnv n i q₂) :=
    ⟨hZ, .inr ⟨Polynomial.C 4, fun κ z => by
      rw [Polynomial.eval_C]
      exact hq κ z⟩⟩
  have wU := authGMWWordOfBCBitOT_dummyWitness_of_syncBarrier n bcCap_unary
  have wUA := authGMWWordOfBCBitOT_admissibleWitness_of_syncBarrier n bcCap_unary
    (authGMWOfBCBitOTRealNetPort n) hD
  have wUC := authGMWWordOfBCBitOT_concreteWitness_of_syncBarrier n bcCap_unary
    (authGMWOfBCBitOTRealNetPort n) hD
  have hb := wUC.bound κ₀ 4 C (closeEnv n i q₂) bcUnaryDraw (.inr fun z _ => hq κ₀ z)
  exact ⟨hU, wU.carry C (closeEnv n i q₂) hU,
    wU.close C (closeEnv n i q₂) hU bcUnaryDraw bcUnaryDraw_isPPTOn,
    wUA.close C (closeEnv n i q₂) hU bcUnaryDraw bcUnaryDraw_isPPTOn,
    hb.trans_lt hlt⟩

private theorem execCut_closeout (n κ₀ : ℕ) [NeZero n] (i : Fin n)
    (q₂ : AuthGMWOfBCBitOTRealQ n) (C : Finset (Fin n))
    (hlt : authGMWOfBCBitOTErr n bcCap κ₀ 4 < 1) :
    (authGMWOfBCBitOTExecCutSource n (authGMWOfBCBitOTRealNetPort n)).Tests
        (authGMWPartyPort n) (authGMWOfBCBitOTRealNetPort n)
        (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
        C (closeEnv n i q₂) ∧
      (authGMWExecCutTarget n bcCap (authGMWOfBCBitOTRealNetPort n)).Tests
        (authGMWPartyPort n) (authGMWOfBCBitOTRealNetPort n)
        (authGMWWordSimOfBCBitOT n bcCap) C (closeEnv n i q₂) ∧
      (authGMWExecCutTarget n bcCap (authGMWOfBCBitOTRealNetPort n)).Tests
        (authGMWPartyPort n) (authGMWOfBCBitOTRealNetPort n)
        (compSim (authGMWWordSimOfBCBitOT n bcCap)
          (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n)))
        C (closeEnv n i q₂) ∧
      (authGMWExecCutCallTarget n bcCap (authGMWOfBCBitOTRealNetPort n)).tester κ₀ 4
        (compSim (authGMWWordSimOfBCBitOT n bcCap)
          (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n)))
        C (closeEnv n i q₂) bcUnaryDraw ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWOfBCBitOTCompNetPort n)
        (authGMWOfBCBitOTRealNetPort n) (authGMWWordProtocolOfBCBitOT n bcCap)
        (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
        C (closeEnv n i q₂) ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n)
        (authGMWOfBCBitOTRealNetPort n) (fAuthGMWWord n bcCap).toProtocol
        (authGMWWordSimOfBCBitOT n bcCap) C (closeEnv n i q₂) ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord n bcCap).toProtocol
        (compSim (authGMWWordSimOfBCBitOT n bcCap)
          (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n)))
        C (closeEnv n i q₂) κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfBCBitOT n bcCap)
        (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
        C (closeEnv n i q₂) κ z) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfBCBitOT n bcCap)
          (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
          C (closeEnv n i q₂)) bcUnaryDraw κ)
        (Computational.sampled (exec (fAuthGMWWord n bcCap).toProtocol
          (authGMWWordSimOfBCBitOT n bcCap) C (closeEnv n i q₂)) bcUnaryDraw κ)) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfBCBitOT n bcCap)
          (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
          C (closeEnv n i q₂)) bcUnaryDraw κ)
        (Computational.sampled (exec (fAuthGMWWord n bcCap).toProtocol
          (compSim (authGMWWordSimOfBCBitOT n bcCap)
            (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n)))
          C (closeEnv n i q₂)) bcUnaryDraw κ)) ∧
      Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfBCBitOT n bcCap)
          (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
          C (closeEnv n i q₂)) bcUnaryDraw κ₀)
        (Computational.sampled (exec (fAuthGMWWord n bcCap).toProtocol
          (compSim (authGMWWordSimOfBCBitOT n bcCap)
            (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n)))
          C (closeEnv n i q₂)) bcUnaryDraw κ₀) < 1 := by
  have hD := authGMWOfBCBitOTSource_eligible_dummy n
  have hZ : (closeEnv n i q₂).IsPPT (authGMWPartyPort n) (authGMWOfBCBitOTRealNetPort n) :=
    isPPT_openProbeEnv n i (authGMWOfBCBitOTRealNetPort n) (outerBCFin i) q₂
  have hcost : HasPolyRequestCost (authGMWPartyPort n) (authGMWOfBCBitOTRealNetPort n)
      (closeEnv n i q₂) :=
    hasPolyRequestCost_openProbeEnv n i (authGMWOfBCBitOTRealNetPort n) (outerBCFin i) q₂
  have hE : (authGMWOfBCBitOTExecCutSource n (authGMWOfBCBitOTRealNetPort n)).Tests
      (authGMWPartyPort n) (authGMWOfBCBitOTRealNetPort n)
      (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
      C (closeEnv n i q₂) := ⟨hZ, hcost⟩
  have wED := authGMWWordOfBCBitOT_execCut_dummy_witness_of_syncBarrier n bcCap_unary
  have wEA := authGMWWordOfBCBitOT_execCut_admissible_witness_of_syncBarrier n bcCap_unary
    (authGMWOfBCBitOTRealNetPort n) hD
  have wEC := authGMWWordOfBCBitOT_execCut_concreteWitness_of_syncBarrier n bcCap_unary
    (authGMWOfBCBitOTRealNetPort n) hD
  have hECt : (authGMWOfBCBitOTExecCutCallSource n (authGMWOfBCBitOTRealNetPort n)).tester κ₀ 4
      (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
      C (closeEnv n i q₂) bcUnaryDraw := ⟨hE, .inr fun z _ => by
    rw [absorbAdversary_dummy]
    exact isQueryBounded_openProbeEnv n i (outerBCFin i) q₂ κ₀ z⟩
  have hb := wEC.bound κ₀ 4 C (closeEnv n i q₂) bcUnaryDraw hECt
  exact ⟨hE, wED.carry C (closeEnv n i q₂) hE, wEA.carry C (closeEnv n i q₂) hE,
    wEC.carry κ₀ 4 C (closeEnv n i q₂) bcUnaryDraw hECt,
    execCap_authGMWWordProtocolOfBCBitOT_of_cost n bcCap_unary hD.1 hD.2.requestCostBounded C
      (closeEnv n i q₂) hcost,
    execCap_fAuthGMWWord_of_cost n bcCap (authGMWWordSimOfBCBitOT_isPPT n bcCap_unary) C
      (closeEnv n i q₂) hcost,
    isPPT_ideal_exec_authGMWWordOfBCBitOT_of_cost n bcCap_unary hD.1 hD.2.requestCostBounded C hZ
      hcost,
    isPPT_real_exec_authGMWWordOfBCBitOT_of_cost n bcCap_unary hD.1 hD.2.requestCostBounded C hZ
      hcost,
    wED.close C (closeEnv n i q₂) hE bcUnaryDraw bcUnaryDraw_isPPTOn,
    wEA.close C (closeEnv n i q₂) hE bcUnaryDraw bcUnaryDraw_isPPTOn,
    hb.trans_lt hlt⟩

/-- Joint execution-capped closeout across `n = 1, 2, 3, 4` with no corruption threshold, including
`∅`, `Finset.univ`, downward-closed `{0}` and `{0, 1}`, non-downward-closed `{1}` and `{1, 2}`,
arbitrary `C₃ : Finset (Fin 3)`, and dishonest-majority `(n = 4, {1, 2, 3})`. -/
private example (C₃ : Finset (Fin 3)) :=
  let h1 := (err_60_lt 1 (by decide)).2
  let h2 := (err_60_lt 2 (by decide)).2
  let h3 := (err_60_lt 3 (by decide)).2
  let h4 := (err_60_lt 4 (by decide)).2
  And.intro (execCut_closeout 1 60 0 (innerBCFin 0) ∅ h1) <|
  And.intro (execCut_closeout 1 60 0 (innerBCFin 0) Finset.univ h1) <|
  And.intro (execCut_closeout 2 60 0 (pairMulInit 0 1) {0} h2) <|
  And.intro (execCut_closeout 2 60 0 (pairMulInit 0 1) {1} h2) <|
  And.intro (execCut_closeout 3 60 0 (innerBCFin 0) ∅ h3) <|
  And.intro (execCut_closeout 3 60 0 (pairMulInit 1 2) {0, 1} h3) <|
  And.intro (execCut_closeout 3 60 0 (pairMulInit 0 2) {1, 2} h3) <|
  And.intro (execCut_closeout 3 60 0 (pairMulInit 1 2) C₃ h3)
    (execCut_closeout 4 60 0 (pairMulInit 2 3) {1, 2, 3} h4)

/-- Joint uncapped closeout at `n = 1` (`∅`), `n = 3` (`{0, 1}` and non-downward-closed `{1, 2}`),
and arbitrary `C₃ : Finset (Fin 3)` (plus `execCut_closeout` at `n = 3, Finset.univ`). -/
private example (C₃ : Finset (Fin 3)) :=
  let h1 := (err_60_lt 1 (by decide)).2
  let h3 := (err_60_lt 3 (by decide)).2
  And.intro (uncapped_closeout 1 60 0 (innerBCFin 0) ∅ h1) <|
  And.intro (uncapped_closeout 3 60 0 (pairMulInit 1 2) {0, 1} h3) <|
  And.intro (uncapped_closeout 3 60 0 (pairMulInit 0 2) {1, 2} h3) <|
  And.intro (uncapped_closeout 3 60 0 (pairMulInit 1 2) C₃ h3)
    (execCut_closeout 3 60 0 (pairMulInit 1 2) Finset.univ h3)

/-- All four `EmulatesOn` / `ConcreteEmulates` theorems hold over an arbitrary control `WordPort`,
and real-side `ExecCap` holds for an arbitrary (not assumed PPT) zero-query environment
`fun κ _ => pure (P κ)` and arbitrary `C`. -/
private example {Q R : Type} (control : WordPort Q R) (P : ℕ → Bool) (C : Finset (Fin 3)) :=
  let hD := authGMWOfBCBitOTSource_eligible_dummy 3
  let ZP : Environment 3 (AuthGMWInput 3) AuthGMWOutput (ARQ 3) (ARR 3) := fun κ _ => pure (P κ)
  let hcostP : HasPolyRequestCost (authGMWPartyPort 3) (authGMWOfBCBitOTRealNetPort 3) ZP :=
    ⟨fun _ => 0, .const 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩
  And.intro (authGMWWordOfBCBitOT_concreteEmulates_of_syncBarrier 3 bcCap_unary control) <|
  And.intro (authGMWWordOfBCBitOT_emulatesOn_admissible_of_syncBarrier 3 bcCap_unary control) <|
  And.intro (authGMWWordOfBCBitOT_execCut_concreteEmulates_of_syncBarrier 3 bcCap_unary control) <|
  And.intro
    (authGMWWordOfBCBitOT_emulatesOn_execCut_admissible_of_syncBarrier 3 bcCap_unary control) <|
  And.intro (authGMWWordOfBCBitOT_concreteEmulates_of_syncBarrier 3 bcCap_unary bitsPort :
    Computational.ConcreteEmulates callSrc3 (authGMWWordCallTarget 3 bitsPort) proto3
      (fAuthGMWWord 3 bcCap).toProtocol (fun _ q => q) (authGMWOfBCBitOTErr 3 bcCap)) <|
  And.intro (authGMWWordOfBCBitOT_execCut_concreteEmulates_of_syncBarrier 3 bcCap_unary bitsPort :
    Computational.ConcreteEmulates execCallSrc3 (authGMWExecCutCallTarget 3 bcCap bitsPort) proto3
      (fAuthGMWWord 3 bcCap).toProtocol (fun _ q => q) (authGMWOfBCBitOTErr 3 bcCap))
    (execCap_authGMWWordProtocolOfBCBitOT_of_cost 3 bcCap_unary hD.1 hD.2.requestCostBounded C ZP
      hcostP)

/-- Call-budget `q = 0` rejection at non-downward-closed `{1}` and `{1, 2}` versus acceptance at
downward-closed dishonest-majority `{0, 1}`, for both call-indexed source profiles. -/
private example :
    let p3 := authGMWOfBCBitOTRealNetPort 3
    let D3 := dummyAdversary 3 (ARQ 3) (ARR 3)
    let Z3 := openProbeEnv 3 0 (R := ARR 3) (outerBCFin 0) (innerBCFin 0)
    ¬ (authGMWOfBCBitOTCallSource 3 p3).tester 60 0 D3 {1} Z3 bcUnaryDraw ∧
      ¬ (authGMWOfBCBitOTExecCutCallSource 3 p3).tester 60 0 D3 {1, 2} Z3 bcUnaryDraw ∧
      (authGMWOfBCBitOTCallSource 3 p3).tester 60 0 D3 {0, 1} Z3 bcUnaryDraw ∧
      (authGMWOfBCBitOTExecCutCallSource 3 p3).tester 60 0 D3 {0, 1} Z3 bcUnaryDraw := by
  intro p3 D3 Z3
  have hno (C : Finset (Fin 3)) (hnd : ¬ ∀ i j : Fin 3, i < j → j ∈ C → i ∈ C)
      (hq : (∀ i j : Fin 3, i < j → j ∈ C → i ∈ C) ∨
        ∀ z ∈ (bcUnaryDraw 60).eval.support,
          ProbOracleComp.IsQueryBounded (absorbAdversary C D3 Z3 60 z) 0) : False := by
    rcases hq with hdown | h0
    · exact hnd hdown
    · have hq0 := h0 (encUnary 60) (by simp [bcUnaryDraw])
      rw [absorbAdversary_dummy] at hq0
      exact Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp hq0).1
  have hE : (authGMWOfBCBitOTExecCutSource 3 p3).Tests (authGMWPartyPort 3) p3 D3 {0, 1} Z3 :=
    ⟨isPPT_openProbeEnv 3 0 p3 (outerBCFin 0) (innerBCFin 0),
      hasPolyRequestCost_openProbeEnv 3 0 p3 (outerBCFin 0) (innerBCFin 0)⟩
  exact ⟨hno {1} (by decide), fun ⟨_, hq⟩ => hno {1, 2} (by decide) hq,
    .inl (by decide), ⟨hE, .inl (by decide)⟩⟩

/-! ### Non-steady reply-stashing adversary witness (`#5293`) -/

private theorem stash_witness (n : ℕ) [NeZero n] (C : Finset (Fin n)) :
    let net := authGMWOfBCBitOTRealNetPort n
    let q : ARQ n := .inr (.sub (slot1 n) (.inl (0, .queryCommit 0 0)))
    let A := storeReplyAdv (n := n) net q
    let Z := openProbeEnv n 0 (R := List Bool) ([] : List Bool) [true]
    ¬ SteadyAdversaryAdmissible net bitsPort A ∧
      ¬ (authGMWOfBCBitOTSource n bitsPort).Eligible bitsPort A ∧
      ¬ (authGMWOfBCBitOTExecCutSource n bitsPort).Eligible bitsPort A ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWOfBCBitOTCompNetPort n) bitsPort
        (authGMWWordProtocolOfBCBitOT n bcCap) A C Z ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n) bitsPort
        (fAuthGMWWord n bcCap).toProtocol (compSim (authGMWWordSimOfBCBitOT n bcCap) A) C Z ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord n bcCap).toProtocol
        (compSim (authGMWWordSimOfBCBitOT n bcCap) A) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfBCBitOT n bcCap) A C Z κ z) := by
  intro net q A Z
  have hns : ¬ SteadyAdversaryAdmissible net bitsPort A :=
    not_steady_storeReplyAdv net q
      (r := fun k => (.inr (.inr ⟨slot1 n, .inl (some (.committed 0 k))⟩) : ARR n))
      fun a b h => by
        have h1 := Sum.inr.inj (Sum.inr.inj h)
        have h2 : (Sum.inl (some (.committed 0 a)) :
            RoutedNetR (MultiHComOutput n) (MultiHComOfBCBitOTCompNetR n)) =
            Sum.inl (some (.committed 0 b)) := eq_of_heq (Sigma.mk.inj h1).2
        cases h2
        rfl
  have hA := storeReplyAdv_isPPT (n := n) net q
  have hcostA := storeReplyAdv_requestCostBounded (n := n) net q
  have hZ := isPPT_openProbeEnv n 0 bitsPort [] [true]
  have hcost := hasPolyRequestCost_openProbeEnv n 0 bitsPort [] [true]
  exact ⟨hns, fun h => hns h.2, fun h => hns h.2,
    execCap_authGMWWordProtocolOfBCBitOT_of_cost n bcCap_unary hA hcostA C Z hcost,
    execCap_fAuthGMWWord_compSim_of_cost n bcCap
      (authGMWWordSimOfBCBitOT_isPPT n bcCap_unary) hA hcostA C Z hcost,
    isPPT_ideal_exec_authGMWWordOfBCBitOT_of_cost n bcCap_unary hA hcostA C hZ hcost,
    isPPT_real_exec_authGMWWordOfBCBitOT_of_cost n bcCap_unary hA hcostA C hZ hcost⟩

/-- Non-steady adversary check at `n = 1` (`∅`) and `n = 3` (arbitrary `C`, including `{1, 2}`). -/
private example (C : Finset (Fin 3)) :=
  And.intro (stash_witness 1 ∅) (stash_witness 3 C)

/-! ### Echo-doubling separation from uncapped `authGMWWordTarget` (`#10521`) -/

private theorem isQueryBounded_absorb_doubling_feedback (C : Finset (Fin 3)) (κ : ℕ)
    (z : List Bool) :
    ProbOracleComp.IsQueryBounded
      (absorbAdversary C (doublingAdv (NQ := ARQ 3) (NR := ARR 3))
        (feedbackEnv (In := AuthGMWInput 3) (Out := AuthGMWOutput)) κ z) 0 := by
  let A := doublingAdv (NQ := ARQ 3) (NR := ARR 3)
  let M := liftAdversary (n := 3) (In := AuthGMWInput 3) (Out := AuthGMWOutput) (A κ C)
  have hiter (k : ℕ) (w : List Bool) (s : M.State) :
      M.runFrom (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 3 (AuthGMWInput 3) AuthGMWOutput (List Bool) (List Bool)) (.inr u)) w)
        s = pure (Nat.iterate (fun u => u ++ u) k w, s) := by
    induction k generalizing w with
    | zero => exact Machine.runFrom_pure _ _ _
    | succ k ih =>
      rw [OracleComp.iterate_succ_bind, Machine.runFrom_bind, Machine.runFrom_query]
      have hs : (M.handle (.inr w)).run s = pure (w ++ w, s) := by
        simp only [M, A, liftAdversary, Machine.liftRight, doublingAdv, StateT.run,
          Machine.liftRightProgram_pure]
        rw [show PUnit.unit = s from Subsingleton.elim _ _]
      rw [hs, pure_bind, ih (w ++ w), Function.iterate_succ_apply]
  have hbody (s : M.State) :
      ProbOracleComp.IsQueryBounded (Prod.fst <$> M.runFrom (feedbackEnv κ z) s) 0 := by
    rw [feedbackEnv, Machine.runFrom_bind, hiter, pure_bind, Machine.runFrom_pure, map_pure]
    exact OracleComp.IsCostBounded.pure _ 0
  change ProbOracleComp.IsQueryBounded (M.link (feedbackEnv κ z)) 0
  rw [Machine.link]
  exact (ProbOracleComp.IsQueryBounded.sample M.init).bind hbody

private abbrev dblAdv3 :
    ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ 3) (AuthGMWOfBCBitOTCompNetR 3) (List Bool) (List Bool) :=
  doublingAdv

/-- Positive side of `doublingAdv`: not globally `Machine.IsReplyBounded`, yet eligible and carried
by the execution-capped witness and both closed `IsPPT` laws on `openProbeEnv` for every `C`. -/
private example (C : Finset (Fin 3)) :
    (authGMWOfBCBitOTExecCutSource 3 bitsPort).Eligible bitsPort dblAdv3 ∧
      ¬ Machine.IsReplyBounded dblAdv3
        (WordInterface.net (authGMWOfBCBitOTRealNetPort 3)) (WordInterface.net bitsPort) ∧
      (authGMWExecCutTarget 3 bcCap bitsPort).Tests (authGMWPartyPort 3) bitsPort
        (compSim (authGMWWordSimOfBCBitOT 3 bcCap) dblAdv3) C
        (openProbeEnv 3 0 (R := List Bool) [] [true]) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfBCBitOT 3 bcCap) dblAdv3 C
          (openProbeEnv 3 0 (R := List Bool) [] [true])) bcUnaryDraw κ)
        (Computational.sampled (exec (fAuthGMWWord 3 bcCap).toProtocol
          (compSim (authGMWWordSimOfBCBitOT 3 bcCap) dblAdv3) C
          (openProbeEnv 3 0 (R := List Bool) [] [true])) bcUnaryDraw κ)) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfBCBitOT 3 bcCap) dblAdv3 C
        (openProbeEnv 3 0 (R := List Bool) [] [true]) κ z) ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 3 bcCap).toProtocol
        (compSim (authGMWWordSimOfBCBitOT 3 bcCap) dblAdv3) C
        (openProbeEnv 3 0 (R := List Bool) [] [true]) κ z) := by
  have hA : (authGMWOfBCBitOTExecCutSource 3 bitsPort).Eligible bitsPort dblAdv3 :=
    ⟨doublingAdv_isPPT (authGMWOfBCBitOTRealNetPort 3),
      doublingAdv_steady (authGMWOfBCBitOTRealNetPort 3)⟩
  have hZ := isPPT_openProbeEnv 3 0 bitsPort [] [true]
  have hcost := hasPolyRequestCost_openProbeEnv 3 0 bitsPort [] [true]
  have w := authGMWWordOfBCBitOT_execCut_admissible_witness_of_syncBarrier 3 bcCap_unary bitsPort hA
  refine ⟨hA, ?_, w.carry C _ ⟨hZ, hcost⟩, w.close C _ ⟨hZ, hcost⟩ bcUnaryDraw bcUnaryDraw_isPPTOn,
    isPPT_real_exec_authGMWWordOfBCBitOT_of_cost 3 bcCap_unary hA.1 hA.2.requestCostBounded C hZ
      hcost,
    isPPT_ideal_exec_authGMWWordOfBCBitOT_of_cost 3 bcCap_unary hA.1 hA.2.requestCostBounded C hZ
      hcost⟩
  rintro ⟨bound, _, hbound⟩
  let u := List.replicate (bound ⟨0, 0, ∅⟩ + 1) true
  have h := hbound ⟨0, 0, ∅⟩ u PUnit.unit (u ++ u, PUnit.unit) (by
    simp only [dblAdv3, doublingAdv, StateT.run, ProbOracleComp.lowerWith_pure]
    exact Set.mem_singleton_self _)
  change (u ++ u).length ≤ _ at h
  simp only [u, List.length_append, List.length_replicate] at h
  omega

/-- Negative side of `#10521` (asymptotic and call-indexed) for every `C : Finset (Fin 3)`
(including downward-closed `{0, 1}` and non-downward-closed `{1}`, `{1, 2}`): `doublingAdv` with
`feedbackEnv` is admitted by the uncapped source and target profiles (even at `q = 0`), yet fails
`AdversaryCap` and `ExecCap` on both sides, is rejected by all capped profiles, and admits no
witness from `authGMWOfBCBitOTSource` into `authGMWExecCutTarget`. -/
private example (C : Finset (Fin 3)) :
    let port := authGMWOfBCBitOTRealNetPort 3
    let A := dblAdv3
    let S := compSim sim3 A
    let fb : Environment 3 (AuthGMWInput 3) AuthGMWOutput (List Bool) (List Bool) := feedbackEnv
    (authGMWOfBCBitOTExecCutSource 3 bitsPort).Eligible bitsPort A ∧
      (authGMWOfBCBitOTSource 3 bitsPort).Tests (authGMWPartyPort 3) bitsPort A C fb ∧
      callSrc3.tester 60 0 A C fb bcUnaryDraw ∧
      Computational.Witness (authGMWPartyPort 3) bitsPort (authGMWOfBCBitOTSource 3 bitsPort)
        (authGMWWordTarget 3 (List Bool) (List Bool)) proto3 (fAuthGMWWord 3 bcCap).toProtocol A S ∧
      (authGMWWordTarget 3 (List Bool) (List Bool)).Tests (authGMWPartyPort 3) bitsPort S C fb ∧
      ¬ Computational.AdversaryCap (authGMWPartyPort 3) port bitsPort A C fb ∧
      ¬ Computational.AdversaryCap (authGMWPartyPort 3) (authGMWIdealNetPort 3) bitsPort S C fb ∧
      ¬ Computational.ExecCap (authGMWPartyPort 3) (authGMWOfBCBitOTCompNetPort 3) bitsPort
        proto3 A C fb ∧
      ¬ Computational.ExecCap (authGMWPartyPort 3) (authGMWBackPort 3) bitsPort
        (fAuthGMWWord 3 bcCap).toProtocol S C fb ∧
      ¬ (authGMWExecCutTarget 3 bcCap bitsPort).Tests (authGMWPartyPort 3) bitsPort S C fb ∧
      ¬ (authGMWOfBCBitOTExecCutSource 3 bitsPort).Tests (authGMWPartyPort 3) bitsPort A C fb ∧
      ¬ (authGMWExecCutCallTarget 3 bcCap bitsPort).tester 60 0 S C fb bcUnaryDraw ∧
      ¬ execCallSrc3.tester 60 0 A C fb bcUnaryDraw ∧
      ¬ Nonempty (Computational.Witness (authGMWPartyPort 3) bitsPort
        (authGMWOfBCBitOTSource 3 bitsPort) (authGMWExecCutTarget 3 bcCap bitsPort)
        proto3 (fAuthGMWWord 3 bcCap).toProtocol A S) := by
  intro port A S fb
  have hA : (authGMWOfBCBitOTExecCutSource 3 bitsPort).Eligible bitsPort A :=
    ⟨doublingAdv_isPPT port, doublingAdv_steady port⟩
  have hfb := feedbackEnv_isPPT (authGMWPartyPort 3)
  have hU : (authGMWOfBCBitOTSource 3 bitsPort).Tests (authGMWPartyPort 3) bitsPort A C fb :=
    ⟨hfb, .inr ⟨0, fun κ z => by
      simpa only [Polynomial.eval_zero] using isQueryBounded_absorb_doubling_feedback C κ z⟩⟩
  have hNoReal : ¬ Computational.AdversaryCap (authGMWPartyPort 3) port bitsPort A C fb :=
    not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, rfl⟩
  have hNoIdeal : ¬ Computational.AdversaryCap (authGMWPartyPort 3) (authGMWIdealNetPort 3)
      bitsPort S C fb :=
    not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, A, dblAdv3, doublingAdv, StateT.run,
        Machine.runFrom_pure, map_pure]
      rfl⟩
  have hNoTgt : ¬ (authGMWExecCutTarget 3 bcCap bitsPort).Tests (authGMWPartyPort 3) bitsPort
      S C fb := fun h => hNoIdeal ((tests_authGMWExecCutTarget_iff 3 bcCap bitsPort S C fb).mp h).2
  have wEA := authGMWWordOfBCBitOT_execCut_admissible_witness_of_syncBarrier 3 bcCap_unary
    bitsPort hA
  have wEC := authGMWWordOfBCBitOT_execCut_concreteWitness_of_syncBarrier 3 bcCap_unary bitsPort hA
  exact ⟨hA, hU, .inr fun z _ => isQueryBounded_absorb_doubling_feedback C 60 z,
    authGMWWordOfBCBitOT_admissibleWitness_of_syncBarrier 3 bcCap_unary bitsPort hA,
    ⟨hfb, trivial⟩, hNoReal, hNoIdeal, fun h => hNoReal h.1, fun h => hNoIdeal h.1, hNoTgt,
    fun h => hNoTgt (wEA.carry C fb h), hNoTgt,
    fun h => hNoTgt (wEC.carry 60 0 C fb bcUnaryDraw h), fun ⟨w⟩ => hNoTgt (w.carry C fb hU)⟩

/-! ### Broken-protocol refutation -/

/-- Broken protocol claiming every queried wire opened to `true`. -/
private def forge3 : Protocol 3 (AuthGMWInput 3) AuthGMWOutput (ACQ 3) (ACR 3) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun
      | .inl (_, .queryOpen _) => pure (some (.opened true))
      | .inl _ => pure none
      | .inr _ => pure (.inl .ack) }

private theorem eval_probeEnv_forge3 (κ : ℕ) (z : List Bool) :
    (exec forge3 (dummyAdversary 3 _ _) {0} (probeEnv 3 1) κ z).eval =
      PMF.pure (xor true (z.headD false)) := by
  let M := corruptRouter ({0} : Finset (Fin 3)) (forge3 κ {0})
  let u₀ : M.State := ()
  have hs : (M.handle (.inl (1, .queryOpen (κ + z.length)))).run u₀ =
      pure (some (.opened true), u₀) :=
    congrFun (congrArg StateT.run (corruptRouter_handle_inl_of_notMem {0} (forge3 κ {0})
      (by decide) (.queryOpen (κ + z.length)))) ()
  rw [exec_dummyAdversary]
  change (M.run (probeEnv 3 1 κ z)).eval = _
  rw [Machine.eval_run_eq_bind_closeEval,
    show M.init.eval = PMF.pure u₀ from ProbComp.eval_pure _, PMF.pure_bind]
  dsimp only [probeEnv, queryParty]
  rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]
  rfl

private theorem eval_probeEnv_ideal
    (S : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBackQ 3) (AuthGMWBackR 3)
      (ARQ 3) (ARR 3)) (κ : ℕ) (z : List Bool) :
    (exec (fAuthGMWWord 3 bcCap).toProtocol S {0} (probeEnv 3 1) κ z).eval =
      PMF.pure (z.headD false) := by
  rw [eval_exec_fAuthGMWWord_eq]
  let M := execMachine (fAuthGMW 3 bcCap).toProtocol S κ {0}
  let s₀ : AuthGMWState 3 := { cap := bcCap κ, canAbort := decide ({0} : Finset (Fin 3)).Nonempty }
  let mk (sA : (S κ {0}).State) : M.State := (sA, s₀)
  have hinit : M.init.eval = (S κ {0}).init.eval.map mk := by
    change ((S κ {0}).init >>= fun sA => pure (sA, s₀)).eval = _
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl
  have hs (sA) : (M.handle (.inl (1, .queryOpen (κ + z.length)))).run (mk sA) =
      pure (none, mk sA) := by
    refine (execMachine_handle_inl_of_notMem (fAuthGMW 3 bcCap).toProtocol S κ {0}
      (by decide) (.queryOpen (κ + z.length)) (mk sA)).trans ?_
    change (fun p : Option AuthGMWOutput × AuthGMWState 3 => (p.1, (sA, p.2))) <$>
      ProbOracleComp.sample (pure (s₀.onInput 1 (.queryOpen (κ + z.length)))) = _
    rw [show s₀.onInput 1 (.queryOpen (κ + z.length)) = (none, s₀) by
      simp [s₀, AuthGMWState.onInput], ProbOracleComp.sample_pure, map_pure]
    rfl
  change (M.run (probeEnv 3 1 κ z)).eval = _
  rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_map]
  refine Eq.trans (congrArg (PMF.bind (S κ {0}).init.eval) (funext fun sA => ?_))
    (PMF.bind_const _ _)
  dsimp only [Function.comp_apply, probeEnv, queryParty]
  rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]
  simp

private theorem adv_forge3_eq_one
    (S : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBackQ 3) (AuthGMWBackR 3)
      (ARQ 3) (ARR 3)) (κ : ℕ) :
    Game.advantage
      (Computational.sampled (exec forge3 (dummyAdversary 3 _ _) {0} (probeEnv 3 1)) bcUnaryDraw κ)
      (Computational.sampled (exec (fAuthGMWWord 3 bcCap).toProtocol S {0} (probeEnv 3 1))
        bcUnaryDraw κ) = 1 := by
  simp only [Computational.sampled, bcUnaryDraw, ProbComp.eval_pure, PMF.pure_bind,
    eval_probeEnv_forge3, eval_probeEnv_ideal S]
  cases (encUnary κ).headD false <;> simp [Game.advantage, Game.succProbability]

/-- `forge3` achieves advantage `1` against every simulator under `probeEnv 3 1`, refuting both
uncapped emulation theorems (asymptotic and concrete) of `fAuthGMWWord 3 bcCap`. -/
private example :
    let port := authGMWOfBCBitOTRealNetPort 3
    ¬ Computational.EmulatesOn (authGMWPartyPort 3) port (authGMWOfBCBitOTSource 3 port)
        (authGMWWordTarget 3 (ARQ 3) (ARR 3)) forge3 (fAuthGMWWord 3 bcCap).toProtocol ∧
      ¬ Computational.ConcreteEmulates (authGMWOfBCBitOTCallSource 3 port)
        (authGMWWordCallTarget 3 port) forge3 (fAuthGMWWord 3 bcCap).toProtocol
        (fun _ q => q) (authGMWOfBCBitOTErr 3 bcCap) := by
  intro port
  have hD := authGMWOfBCBitOTSource_eligible_dummy 3
  have hU : (authGMWOfBCBitOTSource 3 port).Tests (authGMWPartyPort 3) port
      (dummyAdversary 3 _ _) {0} (probeEnv 3 1) := ⟨isPPT_probeEnv 3 1 port, .inl (by decide)⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h _ hD
    exact not_negligible_const one_ne_zero (negligible_of_le
      (w.close {0} (probeEnv 3 1) hU bcUnaryDraw bcUnaryDraw_isPPTOn)
      fun κ => (adv_forge3_eq_one S κ).ge)
  · obtain ⟨S, w⟩ := h _ hD
    have hle := w.bound 60 4 {0} (probeEnv 3 1) bcUnaryDraw (.inl (by decide))
    rw [adv_forge3_eq_one S 60] at hle
    exact not_lt_of_ge hle (err_60_lt 3 (by decide)).2

/-- `forge3` also refutes both execution-capped emulation theorems (asymptotic and concrete) of
`fAuthGMWWord 3 bcCap`. -/
private example :
    let port := authGMWOfBCBitOTRealNetPort 3
    ¬ Computational.EmulatesOn (authGMWPartyPort 3) port (authGMWOfBCBitOTExecCutSource 3 port)
        (authGMWExecCutTarget 3 bcCap port) forge3 (fAuthGMWWord 3 bcCap).toProtocol ∧
      ¬ Computational.ConcreteEmulates (authGMWOfBCBitOTExecCutCallSource 3 port)
        (authGMWExecCutCallTarget 3 bcCap port) forge3 (fAuthGMWWord 3 bcCap).toProtocol
        (fun _ q => q) (authGMWOfBCBitOTErr 3 bcCap) := by
  intro port
  have hD := authGMWOfBCBitOTSource_eligible_dummy 3
  have hE : (authGMWOfBCBitOTExecCutSource 3 port).Tests (authGMWPartyPort 3) port
      (dummyAdversary 3 _ _) {0} (probeEnv 3 1) :=
    ⟨isPPT_probeEnv 3 1 port, hasPolyRequestCost_probeEnv 3 1 port⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h _ hD
    exact not_negligible_const one_ne_zero (negligible_of_le
      (w.close {0} (probeEnv 3 1) hE bcUnaryDraw bcUnaryDraw_isPPTOn)
      fun κ => (adv_forge3_eq_one S κ).ge)
  · obtain ⟨S, w⟩ := h _ hD
    have hle := w.bound 60 4 {0} (probeEnv 3 1) bcUnaryDraw ⟨hE, .inl (by decide)⟩
    rw [adv_forge3_eq_one S 60] at hle
    exact not_lt_of_ge hle (err_60_lt 3 (by decide)).2

end CslibFrontierTests.Crypto.UCAuthGMWWordOfBCBitOT

/-! ## Uniform circuit-family malicious GMW over broadcast and bit OT (`#1212`, `#10521`) -/

namespace CslibFrontierTests.Crypto.UCMaliciousGMWCircuitFamilyOfBCBitOT

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCAuthGMWMultiParty
  (bitsPort bcUnaryDraw bcUnaryDraw_isPPTOn doublingAdv doublingAdv_isPPT doublingAdv_steady
    feedbackEnv feedbackEnv_isPPT not_adversaryCap_feedbackEnv storeReplyAdv storeReplyAdv_isPPT
    storeReplyAdv_requestCostBounded not_steady_storeReplyAdv cfWidth cfWidth_polyTime
    cfGrowingAndFamily computable_cfGrowingAndFamily_code gmwCircuitFamilyCap_cfGrowingAnd
    cfBCPollEnv cfBCPollEnv_isPPT cfBCPollEnv_hasPolyCost)
open CslibFrontierTests.Crypto.UCMaliciousGMW2CircuitFamilyOfHComAnd
  (andOrFamily andOrSFE computable_andOrFamily_code relayEnv relayEnv_isPPT
    relayEnv_hasPolyRequestCost pollStep scaleEnv scaleEnv_isPPT scaleEnv_hasPolyRequestCost
    eager exec_eager_poll exec_andOrSFE_poll not_close_of_eval)
open CslibFrontierTests.Crypto.UCAuthGMWWordOfBCBitOT (slot1 outerBCFin innerBCFin pairMulInit)
open scoped NNReal

private abbrev NetQ (n : ℕ) : Type := Unit ⊕ AuthGMWOfBCBitOTRealQ n
private abbrev NetR (n : ℕ) : Type := Unit ⊕ AuthGMWOfBCBitOTRealR n
private abbrev RealQ (n : ℕ) : Type := RoutedNetQ n (SFEInput (List Bool)) (NetQ n)
private abbrev RealR (n : ℕ) : Type := RoutedNetR (SFEOutput (List Bool)) (NetR n)

private noncomputable abbrev cfErr (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (κ q : ℕ) : ℝ≥0 :=
  authGMWOfBCBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
    (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q)

private noncomputable abbrev port2 := maliciousGMWCircuitFamilyOfBCBitOTRealNetPort 2
private noncomputable abbrev port3 := maliciousGMWCircuitFamilyOfBCBitOTRealNetPort 3

-- Computability witnesses: protocol, simulator, and both call-indexed sources are computable.
private def proto3 :=
  maliciousGMWCircuitFamilyProtocolOfBCBitOT 3 cfWidth cfWidth (cfGrowingAndFamily 3)
private def sim3 :=
  maliciousGMWCircuitFamilySimOfBCBitOT 3 cfWidth cfWidth (cfGrowingAndFamily 3)
private def callSrc3 := maliciousGMWCircuitFamilyOfBCBitOTCallSource 3 bitsPort
private def execCallSrc3 := maliciousGMWCircuitFamilyOfBCBitOTExecCutCallSource 3 bitsPort
private abbrev ideal3 := (fsfeCircuitFamily 3 cfWidth cfWidth (cfGrowingAndFamily 3)).toProtocol

private abbrev poll3 : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RealQ 3) (RealR 3) :=
  cfBCPollEnv 3 0 (fun _ => .inr (.inr (outerBCFin 0)))
    (.inr (.inr (innerBCFin 0))) (.inr (.inr (pairMulInit 1 2)))

private theorem poll3_tests :
    poll3.IsPPT (sfeFamilyPartyPort 3) port3 ∧
      HasPolyRequestCost (sfeFamilyPartyPort 3) port3 poll3 :=
  let hq : ComputableInPolyTime (fun _ : ℕ => port3.query (.inr (.inr (outerBCFin 0))))
      encUnary encBits := .const _
  ⟨cfBCPollEnv_isPPT 3 0 port3 hq _ _, cfBCPollEnv_hasPolyCost 3 0 port3 hq _ _⟩

private theorem poll3_q6 (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (poll3 κ z) 6 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
            (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-! ### Dual-slot broadcast separation, `fot Bool` leaves, and error bounds -/

-- The two local `fMultiBCWord` slots get distinct wire encodings at `n = 1, 3`, a `fot Bool` leaf
-- round-trips at `n = 3`, and `proto3` unfolds across the `module` boundary into both slots.
private example :
    let p1 := maliciousGMWCircuitFamilyOfBCBitOTRealNetPort 1
    let mulOT : RealQ 3 := .inr (.inr (.inr (.sub (⟨0, by decide⟩ : Fin (pairCount 3)).succ.succ
      (.inr (.sub 1 (.inr (.sub ⟨⟨0, 1, 2, 3⟩, 0, 0⟩ (.inr (.sub 0 (.inl (1, .choose true)))))))))))
    let cap3 := gmwCircuitFamilyCap 3 cfWidth cfWidth (cfGrowingAndFamily 3)
    p1.query (.inr (.inr (outerBCFin 0))) ≠ p1.query (.inr (.inr (innerBCFin 0))) ∧
      port3.query (.inr (.inr (outerBCFin 0))) ≠ port3.query (.inr (.inr (innerBCFin 0))) ∧
      port3.queryDecoder.decode (port3.query mulOT) = mulOT ∧
      proto3 = compose (maliciousGMWCircuitFamilyHybrid 3 cfWidth cfWidth (cfGrowingAndFamily 3))
        (composeHetFamily (authGMWHybridWordOfBC 3 cap3)
          (singleSlotProto (SubIn := AuthGMWBCSubIn 3) (SubOut := AuthGMWBCSubOut 3)
            (fMultiBCWord 3 (authGMWBCCap 3 cap3) multiBCBitMsgCap).toProtocol
            (singleSlotProto (SubIn := AuthGMWSubIn 3) (SubOut := AuthGMWSubOut 3)
              (composeHetFamily (multiHComHybridWordOfBC 3 (authGMWMultiCap 3 cap3))
                (singleSlotProto (SubIn := MultiHComBCSubIn 3) (SubOut := MultiHComBCSubOut 3)
                  (fMultiBCWord 3 (multiHComBCCap 3 (authGMWMultiCap 3 cap3))
                    multiHComBCMsgCap).toProtocol
                  (multiHComPairSubsOfBitOT 3 (authGMWMultiCap 3 cap3))))
              fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap3)).embedPair
                (pair0 e) (pair1 e) (pair0_ne_pair1 e)))) := by
  refine ⟨fun h => ?_, fun h => ?_, Decoder.decode_enc _ _, rfl⟩
  · have heq := (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort 1).query.injective h
    simp only [outerBCFin, innerBCFin, slot1, Sum.inr.injEq] at heq
    cases heq
  · have heq := port3.query.injective h
    simp only [outerBCFin, innerBCFin, slot1, Sum.inr.injEq] at heq
    cases heq

private theorem err_growingAnd3_120 :
    let cap := gmwCircuitFamilyCap 3 cfWidth cfWidth (cfGrowingAndFamily 3)
    let eu : ℝ≥0 := (pairCount 3 : ℝ≥0) *
      ((mulExtCap (authGMWPairCap cap) 120 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 120)
    let base := authGMWOfBitOTBaseErr 3 cap 120
    let tot := cfErr 3 cfWidth cfWidth (cfGrowingAndFamily 3) 120 6
    0 < eu ∧ eu < base ∧ base < tot ∧ tot < 1 := by
  have hp3 : pairCount 3 = 3 := by decide
  have hnum (cap : ℕ → ℕ) (hcap : cap 120 = 2180) :
      let eu : ℝ≥0 := (pairCount 3 : ℝ≥0) *
        ((mulExtCap (authGMWPairCap cap) 120 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 120)
      let tot := authGMWOfBCBitOTErr 3 cap 120 (ucAbsorbBound 6 (cap 120 + 3 * (121 + 1)))
      0 < eu ∧ eu < authGMWOfBitOTBaseErr 3 cap 120 ∧
        authGMWOfBitOTBaseErr 3 cap 120 < tot ∧ tot < 1 := by
    dsimp only
    simp only [authGMWOfBCBitOTErr, authGMWOfBitOTBaseErr, authGMWBitOTComErr,
      authGMWOfHCom2OTBaseErr, hComMulOfHCom2Err, authGMWWordErr, hComMulBitOTOTErr, hComMulOTErr,
      hComMulOTCalls, hComMulBitOTSlotSimBudget, ucAbsorbBound, authGMWBCHybridBudget,
      authGMWHybridBudget, authGMWMultiCap, mpGMWMultiStride, authGMWPairCap, mpGMWPairStride,
      mulExtCap, mulSlotStride, mulOTLen, mulCheckReps, hp3, hcap]
    norm_num
  exact hnum _ (by simpa using gmwCircuitFamilyCap_cfGrowingAnd 3 120)

private theorem err_andOr2_120_lt_one :
    cfErr 2 cfWidth cfWidth andOrFamily 120 2 < 1 := by
  have hp2 : pairCount 2 = 1 := by decide
  have hcap2 : gmwCircuitFamilyCap 2 cfWidth cfWidth andOrFamily 120 = 1454 := by
    rw [gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
      Circuit.length_code_fst]
    simp only [Circuit.code, List.length_ofFn, andOrFamily]
    rfl
  have hnum (cap : ℕ → ℕ) (hcap : cap 120 = 1454) :
      authGMWOfBCBitOTErr 2 cap 120 (ucAbsorbBound 2 (cap 120 + 2 * (121 + 1))) < 1 := by
    simp only [authGMWOfBCBitOTErr, authGMWOfBitOTBaseErr, authGMWBitOTComErr,
      authGMWOfHCom2OTBaseErr, hComMulOfHCom2Err, authGMWWordErr, hComMulBitOTOTErr, hComMulOTErr,
      hComMulOTCalls, hComMulBitOTSlotSimBudget, ucAbsorbBound, authGMWBCHybridBudget,
      authGMWHybridBudget, authGMWMultiCap, mpGMWMultiStride, authGMWPairCap, mpGMWPairStride,
      mulExtCap, mulSlotStride, mulOTLen, mulCheckReps, hp2, hcap]
    norm_num
  exact hnum _ hcap2

/-! ### `n ≤ 1` boundaries and exponential-width non-negligibility -/

-- `n = 0`: zero error, exact simulation, and negligibility under exponential `wOut`, while both
-- the party port and slot-`0` backdoor port are empty (justifying `[NeZero n]`).
private example {AdvQ AdvR : Type} (κ q : ℕ) (z : List Bool) (Cset : Finset (Fin 0))
    (A : ExecAdversary 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (NetQ 0) (NetR 0) AdvQ AdvR)
    (Z : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (ZD : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool)) (RealQ 0) (RealR 0)) :
    let wOut : ℕ → ℕ := fun k => 2 ^ k
    let C : (k : ℕ) → Circuit Boolean.signature (0 * 0) (0 * wOut k) :=
      fun _ => ⟨.empty, fun u => absurd u.isLt (by simp)⟩
    let P := maliciousGMWCircuitFamilyProtocolOfBCBitOT 0 (fun _ => 0) wOut C
    let F := (fsfeCircuitFamily 0 (fun _ => 0) wOut C).toProtocol
    let Sim := maliciousGMWCircuitFamilySimOfBCBitOT 0 (fun _ => 0) wOut C
    cfErr 0 (fun _ => 0) wOut C κ q = 0 ∧
      (exec P (dummyAdversary 0 _ _) Cset ZD κ z).eval = (exec F Sim Cset ZD κ z).eval ∧
      (exec P A Cset Z κ z).eval = (exec F (compSim Sim A) Cset Z κ z).eval ∧
      Negligible (fun k => cfErr 0 (fun _ => 0) wOut C k (k + 1)) ∧
      IsEmpty (WordPort (Fin 0 × SFEInput (List Bool)) (Option (SFEOutput (List Bool)))) ∧
      IsEmpty (WordPort (AuthGMWOfBCBitOTSubBackQ 0 0) (BroadcastBackR 0 (List Bool))) := by
  intro wOut C P F Sim
  have hcap0 : PolynomiallyBounded (gmwCircuitFamilyCap 0 (fun _ => 0) wOut C) :=
    (PolynomiallyBounded.const 2).mono_of_le fun _ => by
      simp [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, C]
  exact ⟨by simp [cfErr, authGMWOfBCBitOTErr, authGMWOfBitOTBaseErr, authGMWBitOTComErr,
      authGMWOfHCom2OTBaseErr, authGMWWordErr, show pairCount 0 = 0 by decide],
    eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_dummy_eq_of_le_one (Nat.zero_le 1)
      _ wOut C Cset ZD κ z,
    eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_eq_of_le_one (Nat.zero_le 1) _ wOut C A Cset Z κ z,
    negligible_authGMWOfBCBitOTErr 0 hcap0
      (polynomiallyBounded_maliciousGMWCircuitFamilyComposeCalls 0 C hcap0 (by fun_prop)),
    ⟨fun p => (p.queryDecoder.decode []).1.elim0⟩,
    ⟨fun p => (p.queryDecoder.decode []).1.sender.elim0⟩⟩

-- `n = 1`: exact simulation holds for arbitrary (possibly non-uniform) circuit families, strictly
-- sharper than the uniform `n = 1` base error (which stays strictly positive at `κ = 120`).
private example {AdvQ AdvR : Type} (κ q : ℕ) (z : List Bool) (wIn wOut : ℕ → ℕ)
    (C₁ : (k : ℕ) → Circuit Boolean.signature (1 * wIn k) (1 * wOut k))
    (Cset₁ : Finset (Fin 1))
    (A₁ : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (NetQ 1) (NetR 1) AdvQ AdvR)
    (Z₁ : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) :
    let cap1 := gmwCircuitFamilyCap 1 cfWidth cfWidth (cfGrowingAndFamily 1)
    (exec (maliciousGMWCircuitFamilyProtocolOfBCBitOT 1 wIn wOut C₁) A₁ Cset₁ Z₁ κ z).eval =
      (exec (fsfeCircuitFamily 1 wIn wOut C₁).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfBCBitOT 1 wIn wOut C₁) A₁) Cset₁ Z₁ κ z).eval ∧
      cfErr 1 cfWidth cfWidth (cfGrowingAndFamily 1) 120 q = authGMWOfBitOTBaseErr 1 cap1 120 ∧
      0 < authGMWOfBitOTBaseErr 1 cap1 120 := by
  intro cap1
  have hp1 : pairCount 1 = 0 := by decide
  have hc1 : cap1 120 = 728 := by simpa [cap1] using gmwCircuitFamilyCap_cfGrowingAnd 1 120
  refine ⟨eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_eq_of_le_one le_rfl wIn wOut C₁ A₁ Cset₁
      Z₁ κ z, by simp [cfErr, authGMWOfBCBitOTErr, cap1, hp1], ?_⟩
  simp only [authGMWOfBitOTBaseErr, authGMWBitOTComErr, authGMWOfHCom2OTBaseErr, authGMWWordErr,
    authGMWMultiCap, mpGMWMultiStride, hp1, hc1]
  norm_num

-- Exponential input width `wIn κ = 2 ^ κ` breaks negligibility of the composed error at `n = 3`.
private example :
    let wExp : ℕ → ℕ := fun k => 2 ^ k
    let Cexp : (k : ℕ) → Circuit Boolean.signature (3 * wExp k) (3 * 0) :=
      fun _ => ⟨.empty, fun u => absurd u.isLt (by simp)⟩
    ¬ Negligible (fun k => cfErr 3 wExp (fun _ => 0) Cexp k 0) := by
  intro wExp Cexp hneg
  refine not_negligible_const (c := 15) (by norm_num) (negligible_of_le hneg fun k => ?_)
  have hcapk : 2 ^ k ≤ gmwCircuitFamilyCap 3 wExp (fun _ => 0) Cexp k := by
    rw [gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
      Circuit.length_code_fst]
    simp only [Circuit.code, List.length_ofFn, wExp, Cexp]
    omega
  have hpow : (2 : ℝ≥0) ^ k * (2 : ℝ≥0)⁻¹ ^ (k + 1) = (2 : ℝ≥0)⁻¹ := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have hfac : (30 : ℝ≥0) ≤ ((3 * (3 - 1) * (k + 5) : ℕ) : ℝ≥0) := by
    exact_mod_cast (by omega : 30 ≤ 3 * (3 - 1) * (k + 5))
  have h15 : (15 : ℝ≥0) = (2 : ℝ≥0) ^ k * 30 * (2 : ℝ≥0)⁻¹ ^ (k + 1) := by
    rw [mul_right_comm, hpow]
    norm_num
  have hle : (15 : ℝ≥0) ≤ authGMWWordErr 3 (gmwCircuitFamilyCap 3 wExp (fun _ => 0) Cexp) k :=
    h15.trans_le (mul_le_mul' (mul_le_mul' (by exact_mod_cast hcapk) hfac) le_rfl)
  exact hle.trans ((le_add_of_nonneg_left zero_le).trans
    ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)))

/-! ### Threshold-free non-vacuity, call-budget rejection, and uncharged coins -/

private theorem closeout3 (κ₀ : ℕ)
    (hlt : cfErr 3 cfWidth cfWidth (cfGrowingAndFamily 3) κ₀ 6 < 1) (Cset : Finset (Fin 3)) :
    Game.advantage
        (Computational.sampled (exec (maliciousGMWCircuitFamilyProtocolOfBCBitOT 3 cfWidth cfWidth
          (cfGrowingAndFamily 3)) (dummyAdversary 3 _ _) Cset poll3) bcUnaryDraw κ₀)
        (Computational.sampled (exec (fsfeCircuitFamily 3 cfWidth cfWidth
          (cfGrowingAndFamily 3)).toProtocol (compSim (maliciousGMWCircuitFamilySimOfBCBitOT 3
            cfWidth cfWidth (cfGrowingAndFamily 3)) (dummyAdversary 3 _ _)) Cset poll3)
          bcUnaryDraw κ₀) < 1 ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (maliciousGMWCircuitFamilyProtocolOfBCBitOT 3 cfWidth cfWidth
          (cfGrowingAndFamily 3)) (dummyAdversary 3 _ _) Cset poll3) bcUnaryDraw κ)
        (Computational.sampled (exec (fsfeCircuitFamily 3 cfWidth cfWidth
          (cfGrowingAndFamily 3)).toProtocol (maliciousGMWCircuitFamilySimOfBCBitOT 3 cfWidth
            cfWidth (cfGrowingAndFamily 3)) Cset poll3) bcUnaryDraw κ)) ∧
      (maliciousGMWCircuitFamilyExecCutTarget 3 cfWidth cfWidth (cfGrowingAndFamily 3)
        port3).Tests (sfeFamilyPartyPort 3) port3
        (maliciousGMWCircuitFamilySimOfBCBitOT 3 cfWidth cfWidth (cfGrowingAndFamily 3))
        Cset poll3 ∧
      (maliciousGMWCircuitFamilyExecCutCallTarget 3 cfWidth cfWidth (cfGrowingAndFamily 3)
        port3).tester κ₀ 6 (compSim (maliciousGMWCircuitFamilySimOfBCBitOT 3 cfWidth cfWidth
          (cfGrowingAndFamily 3)) (dummyAdversary 3 _ _)) Cset poll3 bcUnaryDraw := by
  dsimp only [cfErr] at hlt
  have hw := cfWidth_polyTime
  have hC := computable_cfGrowingAndFamily_code 3
  have hD := maliciousGMWCircuitFamilyOfBCBitOTSource_eligible_dummy 3
  have hqt : (maliciousGMWCircuitFamilyOfBCBitOTCallSource 3 port3).tester κ₀ 6
      (dummyAdversary 3 _ _) Cset poll3 bcUnaryDraw := .inr fun z _ => by
    rw [absorbAdversary_dummy]
    exact poll3_q6 κ₀ z
  have wEC := maliciousGMWCircuitFamilyOfBCBitOT_execCut_concreteWitness_of_syncBarrier 3 _ hw hC
    port3 ⟨hD.1, hD.2⟩
  have wED := maliciousGMWCircuitFamilyOfBCBitOT_execCut_dummy_witness_of_syncBarrier 3 _ hw hC
  exact ⟨(wEC.bound κ₀ 6 Cset poll3 bcUnaryDraw ⟨poll3_tests, hqt⟩).trans_lt hlt,
    wED.close Cset poll3 poll3_tests bcUnaryDraw bcUnaryDraw_isPPTOn,
    wED.carry Cset poll3 poll3_tests, wEC.carry κ₀ 6 Cset poll3 bcUnaryDraw ⟨poll3_tests, hqt⟩⟩

-- Threshold-free non-vacuity at `n = 3, κ = 120` on the 6-query `poll3` across `∅`, `{1}`,
-- dishonest majorities `{0, 1}`, `{0, 2}`, `{1, 2}`, and `Finset.univ`.
private example :=
  let ⟨_, _, _, hlt3⟩ := err_growingAnd3_120
  And.intro (closeout3 120 hlt3 ∅) <| And.intro (closeout3 120 hlt3 {1}) <|
    And.intro (closeout3 120 hlt3 {0, 1}) <| And.intro (closeout3 120 hlt3 {0, 2}) <|
      And.intro (closeout3 120 hlt3 {1, 2}) (closeout3 120 hlt3 Finset.univ)

-- Call-budget boundary on all eight `n = 3` corruption sets (`q = 0` accepts downward-closed,
-- rejects non-downward-closed) and strict 3-tier error ordering `0 < eu < base < tot < 1`.
private example (κ : ℕ) (z : List Bool) (draw : Computational.Sampler) :
    let C := cfGrowingAndFamily 3
    let cap := gmwCircuitFamilyCap 3 cfWidth cfWidth C
    let eu := (pairCount 3 : ℝ≥0) * ((mulExtCap (authGMWPairCap cap) 120 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 120)
    0 < eu ∧ eu < authGMWOfBitOTBaseErr 3 cap 120 ∧
      authGMWOfBitOTBaseErr 3 cap 120 < cfErr 3 cfWidth cfWidth C 120 6 ∧
      (∀ Cset ∈ ([∅, {0}, {0, 1}, Finset.univ] : List (Finset (Fin 3))),
        (maliciousGMWCircuitFamilyOfBCBitOTExecCutCallSource 3 port3).tester κ 0
          (dummyAdversary 3 _ _) Cset poll3 draw) ∧
      (∀ Cset ∈ ([{1}, {2}, {0, 2}, {1, 2}] : List (Finset (Fin 3))),
        ¬ (maliciousGMWCircuitFamilyOfBCBitOTCallSource 3 port3).tester κ 0
            (dummyAdversary 3 _ _) Cset poll3 draw ∧
        ¬ (maliciousGMWCircuitFamilyOfBCBitOTExecCutCallSource 3 port3).tester κ 0
            (dummyAdversary 3 _ _) Cset poll3 draw) ∧
      advantage proto3 ideal3 (dummyAdversary 3 _ _) sim3 ∅ poll3 120 z <
        authGMWOfBitOTBaseErr 3 cap 120 ∧
      advantage proto3 ideal3 (dummyAdversary 3 _ _) sim3 {0, 1} poll3 120 z <
        cfErr 3 cfWidth cfWidth C 120 6 ∧
      advantage proto3 ideal3 (dummyAdversary 3 _ _) sim3 {1, 2} poll3 120 z < 1 := by
  intro C cap eu
  obtain ⟨h0, h1, h2, h3⟩ := err_growingAnd3_120
  refine ⟨h0, h1, h2, fun Cset hm => ⟨poll3_tests, .inl ?_⟩, fun Cset hm => ?_,
    (advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le_of_empty_or_univ
      3 cfWidth cfWidth C (.inl rfl) poll3 120 z).trans_lt h1,
    (advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le_of_exact
      3 cfWidth cfWidth C (Cset := {0, 1}) (by decide) poll3 120 z).trans_lt h2,
    (advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le
      3 cfWidth cfWidth C {1, 2} poll3 120 6 z (poll3_q6 120 z)).trans_lt h3⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  · have hrej : ¬ (maliciousGMWCircuitFamilyOfBCBitOTCallSource 3 port3).tester κ 0
        (dummyAdversary 3 _ _) Cset poll3 draw := by
      rintro (hdown | hq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> exact absurd hdown (by decide)
      · obtain ⟨z', hz'⟩ := (draw κ).eval.support_nonempty
        have hz0 := hq z' hz'
        rw [absorbAdversary_dummy] at hz0
        exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp hz0).1 (by simp)
    exact ⟨hrej, fun h => hrej h.2⟩

-- Private coins are uncharged: a 1-coin, 0-external-call environment passes `CallSource` at `q = 0`
-- on dishonest-majority `{1, 2}` while failing `maliciousGMWCircuitFamilyDownClosedCallSource`.
private example (κ : ℕ) :
    let coinEnv : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
        (RealQ 3) (RealR 3) := fun _ _ =>
      PFunctor.FreeM.liftBind (Sum.inl 1) fun b => pure (b.val == 0)
    (maliciousGMWCircuitFamilyOfBCBitOTCallSource 3 port3).tester κ 0
        (dummyAdversary 3 _ _) {1, 2} coinEnv bcUnaryDraw ∧
      ¬ (maliciousGMWCircuitFamilyDownClosedCallSource 3
          (authGMWOfBCBitOTRealNetPort 3) port3).tester
          κ 0 (dummyAdversary 3 _ _) {1, 2} coinEnv bcUnaryDraw := by
  intro coinEnv
  refine ⟨.inr fun _ _ => ?_, ?_⟩
  · rw [absorbAdversary_dummy]
    exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun _ => .pure _ 0⟩
  · rintro (hdown | hq)
    · exact absurd hdown (by decide)
    · have h0 := hq (encUnary κ) (by simp [bcUnaryDraw])
      rw [absorbAdversary_dummy] at h0
      exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h0).1 (by simp)

/-! ### `(κ, z)`-scaling separation and non-steady adversary -/

-- At `n = 2, {1}`, `ExecCutSource` admits `scaleEnv []` (whose call count is `κ + z.length + 2`),
-- carrying it into `ExecCutTarget` with `Close`, while uncapped `Source` rejects it.
private example :
    let D := dummyAdversary 2 (RealQ 2) (RealR 2)
    let Z : Environment 2 _ _ (RealQ 2) (RealR 2) := scaleEnv []
    let P2 := maliciousGMWCircuitFamilyProtocolOfBCBitOT 2 cfWidth cfWidth andOrFamily
    let S2 := maliciousGMWCircuitFamilySimOfBCBitOT 2 cfWidth cfWidth andOrFamily
    (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource 2 port2).Tests
        (sfeFamilyPartyPort 2) port2 D {1} Z ∧
      (maliciousGMWCircuitFamilyExecCutTarget 2 cfWidth cfWidth andOrFamily port2).Tests
        (sfeFamilyPartyPort 2) port2 S2 {1} Z ∧
      Computational.Close (exec P2 D {1} Z) (exec andOrSFE S2 {1} Z) ∧
      ¬ (maliciousGMWCircuitFamilyOfBCBitOTSource 2 port2).Tests
        (sfeFamilyPartyPort 2) port2 D {1} Z := by
  intro D Z P2 S2
  have hn : ∀ m ∈ ([] : List (ℕ → RealQ 2)),
      ComputableInPolyTime (fun κ => port2.query (m κ)) encUnary encBits :=
    fun _ h => absurd h List.not_mem_nil
  have hZ : (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource 2 port2).Tests
      (sfeFamilyPartyPort 2) port2 D {1} Z :=
    ⟨scaleEnv_isPPT hn, scaleEnv_hasPolyRequestCost hn⟩
  have w := maliciousGMWCircuitFamilyOfBCBitOT_execCut_dummy_witness_of_syncBarrier
    2 andOrFamily cfWidth_polyTime computable_andOrFamily_code
  refine ⟨hZ, w.carry {1} Z hZ, w.close {1} Z hZ, ?_⟩
  rintro ⟨_, hdown | ⟨pZ, hpZ⟩⟩
  · exact absurd hdown (by decide)
  · have hq := hpZ 0 (List.replicate (pZ.eval 0 + 1) true)
    rw [absorbAdversary_dummy] at hq
    let spec := execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (RealQ 2) (RealR 2)
    have hlb : ∀ {cost : ℕ ⊕ ((Fin 2 × SFEInput (List Bool)) ⊕ RealQ 2) → ℕ},
        1 ≤ cost (.inr (.inl ((0 : Fin 2), .query))) →
        ∀ (c : Unit → ProbOracleComp spec Bool) (k B : ℕ), OracleComp.IsCostBounded cost
          (OracleComp.iterate k (pollStep (Q := RealQ 2) (R := RealR 2)) () >>= c) B → k ≤ B := by
      intro cost hcost c k B hB
      induction k generalizing B with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        rw [OracleComp.iterate_succ_bind, bind_assoc, pollStep, bind_map_left] at hB
        obtain ⟨h1, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hB
        have hstep := ih _ (hcont none)
        omega
    have hle := hlb le_rfl _ (pZ.eval 0 + 1) (pZ.eval 0)
      (by simpa only [Z, scaleEnv, List.length_replicate, Nat.zero_add] using hq)
    omega

-- Non-steady `storeReplyAdv` is rejected by all four source profiles at `n = 3`, yet satisfies
-- real-side `ExecCap` (incl. arbitrary zero-query `Zpure`) and both closed `IsPPT` output laws.
private example (Cset : Finset (Fin 3)) (f : ℕ → List Bool → Bool) :
    let q : RealQ 3 := .inr (.inl ())
    let A := storeReplyAdv (n := 3) port3 q
    let Z := cfBCPollEnv 3 0 (R := List Bool) (fun κ => List.replicate (κ + 1) true) [] []
    let Zpure : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (List Bool) (List Bool) := fun κ z => pure (f κ z)
    let netPort := WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWOfBCBitOTRealNetPort 3)
    ¬ (maliciousGMWCircuitFamilyOfBCBitOTSource 3 bitsPort).Eligible bitsPort A ∧
      ¬ (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource 3 bitsPort).Eligible bitsPort A ∧
      ¬ callSrc3.adversary A ∧ ¬ execCallSrc3.adversary A ∧
      Computational.ExecCap (sfeFamilyPartyPort 3) netPort bitsPort proto3 A Cset Z ∧
      Computational.ExecCap (sfeFamilyPartyPort 3) netPort bitsPort proto3 A Cset Zpure ∧
      IsPPT encBool (fun κ z => exec proto3 A Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec ideal3 (compSim sim3 A) Cset Z κ z) := by
  intro q A Z Zpure netPort
  have hns : ¬ SteadyAdversaryAdmissible port3 bitsPort A :=
    not_steady_storeReplyAdv port3 q (r := fun k => .inl (some (.output (List.replicate k true))))
      fun _ _ h => by
        simpa only [List.length_replicate] using congrArg List.length
          (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj h)))
  have hw := cfWidth_polyTime
  have hC := computable_cfGrowingAndFamily_code 3
  have hA := storeReplyAdv_isPPT (n := 3) port3 q
  have hAc := storeReplyAdv_requestCostBounded (n := 3) port3 q
  have hq : ComputableInPolyTime (fun κ => bitsPort.query (List.replicate (κ + 1) true))
      encUnary encBits := hw.encoding_comp
  have hZ := cfBCPollEnv_isPPT 3 0 bitsPort hq [] []
  have hZc := cfBCPollEnv_hasPolyCost 3 0 bitsPort hq [] []
  have hZpc : HasPolyRequestCost (sfeFamilyPartyPort 3) bitsPort Zpure :=
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  exact ⟨fun h => hns h.2, fun h => hns h.2, fun h => hns h.2, fun h => hns h.2,
    execCap_maliciousGMWCircuitFamilyProtocolOfBCBitOT_of_cost 3 _ hw hC hA hAc Cset hZc,
    execCap_maliciousGMWCircuitFamilyProtocolOfBCBitOT_of_cost 3 _ hw hC hA hAc Cset hZpc,
    isPPT_real_exec_maliciousGMWCircuitFamilyOfBCBitOT_of_cost 3 _ hw hC hA hAc Cset hZ hZc,
    isPPT_ideal_exec_maliciousGMWCircuitFamilyOfBCBitOT_of_cost 3 _ hw hC hA hAc Cset hZ hZc⟩

/-! ### `#10521` echo-doubling separation and broken-protocol refutation -/

-- `#10521` echo-doubling separation at `n = 3` (all `Cset`): admitted uncapped (even at `q = 0`),
-- yet breaks real-side `ExecCap`, all capped profiles, and both uncapped-to-`execCut` witnesses.
private example (Cset : Finset (Fin 3)) :
    let A := doublingAdv (NQ := RealQ 3) (NR := RealR 3)
    let S := compSim sim3 A
    let fb : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (List Bool) (List Bool) := feedbackEnv
    let src := maliciousGMWCircuitFamilyOfBCBitOTSource 3 bitsPort
    let csrc := maliciousGMWCircuitFamilyOfBCBitOTExecCutSource 3 bitsPort
    let ctgt := maliciousGMWCircuitFamilyExecCutTarget 3 cfWidth cfWidth
      (cfGrowingAndFamily 3) bitsPort
    let cctgt := maliciousGMWCircuitFamilyExecCutCallTarget 3 cfWidth cfWidth
      (cfGrowingAndFamily 3) bitsPort
    let netPort := WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWOfBCBitOTRealNetPort 3)
    src.Tests (sfeFamilyPartyPort 3) bitsPort A Cset fb ∧
      callSrc3.tester 0 0 A Cset fb bcUnaryDraw ∧
      Computational.Close (exec proto3 A Cset fb) (exec ideal3 S Cset fb) ∧
      ¬ Computational.ExecCap (sfeFamilyPartyPort 3) netPort bitsPort proto3 A Cset fb ∧
      ¬ HasPolyRequestCost (sfeFamilyPartyPort 3) bitsPort fb ∧
      ¬ ctgt.Tests (sfeFamilyPartyPort 3) bitsPort S Cset fb ∧
      ¬ csrc.Tests (sfeFamilyPartyPort 3) bitsPort A Cset fb ∧
      ¬ execCallSrc3.tester 0 0 A Cset fb bcUnaryDraw ∧
      ¬ Nonempty (Computational.Witness (sfeFamilyPartyPort 3) bitsPort src ctgt
          proto3 ideal3 A S) ∧
      ¬ Nonempty (Computational.ConcreteWitness callSrc3 cctgt proto3 ideal3 A S (fun _ q => q)
          (cfErr 3 cfWidth cfWidth (cfGrowingAndFamily 3))) := by
  intro A S fb src csrc ctgt cctgt netPort
  have hA : src.Eligible bitsPort A := ⟨doublingAdv_isPPT port3, doublingAdv_steady port3⟩
  have hw := cfWidth_polyTime
  have hC := computable_cfGrowingAndFamily_code 3
  have hq0 (κ : ℕ) (z : List Bool) :
      ProbOracleComp.IsQueryBounded (absorbAdversary Cset A fb κ z) 0 := by
    let M := liftAdversary (n := 3) (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (A κ Cset)
    have hiter (k : ℕ) (w : List Bool) (s : M.State) : M.runFrom (OracleComp.iterate k (fun u =>
        ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inr u)) w) s =
        pure (Nat.iterate (fun u => u ++ u) k w, s) := by
      induction k generalizing w with
      | zero => exact Machine.runFrom_pure _ _ _
      | succ k ih =>
        have hs : (M.handle (.inr w)).run s = pure (w ++ w, s) := by
          simp only [M, A, liftAdversary, Machine.liftRight, doublingAdv, StateT.run,
            Machine.liftRightProgram_pure, Subsingleton.elim PUnit.unit s]
        rw [OracleComp.iterate_succ_bind, Machine.runFrom_bind, Machine.runFrom_query, hs,
          pure_bind, ih (w ++ w), Function.iterate_succ_apply]
    have hbody (s : M.State) :
        ProbOracleComp.IsQueryBounded (Prod.fst <$> M.runFrom (feedbackEnv κ z) s) 0 := by
      rw [feedbackEnv, Machine.runFrom_bind, hiter, pure_bind, Machine.runFrom_pure, map_pure]
      exact OracleComp.IsCostBounded.pure _ 0
    change ProbOracleComp.IsQueryBounded (M.link (feedbackEnv κ z)) 0
    rw [Machine.link]
    exact (ProbOracleComp.IsQueryBounded.sample M.init).bind hbody
  have hU : src.Tests (sfeFamilyPartyPort 3) bitsPort A Cset fb :=
    ⟨feedbackEnv_isPPT (sfeFamilyPartyPort 3), .inr ⟨0, fun κ z => by
      simpa only [Polynomial.eval_zero] using hq0 κ z⟩⟩
  have hNoReal : ¬ Computational.ExecCap (sfeFamilyPartyPort 3) netPort bitsPort proto3 A Cset fb :=
    fun ⟨hcap, _⟩ => not_adversaryCap_feedbackEnv (net := port3) Cset (fun _ _ s => ⟨s, rfl⟩) hcap
  have hNoTgt : ¬ ctgt.Tests (sfeFamilyPartyPort 3) bitsPort S Cset fb := fun ⟨_, hcap, _⟩ =>
    not_adversaryCap_feedbackEnv (S := S) Cset (fun _ _ s => ⟨s, by
      simp only [S, A, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩) hcap
  have wU := maliciousGMWCircuitFamilyOfBCBitOT_witness_of_syncBarrier 3 _ hw hC bitsPort hA
  have wC := maliciousGMWCircuitFamilyOfBCBitOT_execCut_admissible_witness_of_syncBarrier 3 _ hw hC
    bitsPort ⟨hA.1, hA.2⟩
  exact ⟨hU, .inr fun z _ => hq0 0 z, wU.close Cset fb hU, hNoReal,
    fun hc => hNoReal (execCap_maliciousGMWCircuitFamilyProtocolOfBCBitOT_of_cost 3 _ hw hC hA.1
      hA.2.requestCostBounded Cset hc),
    hNoTgt, fun h => hNoTgt (wC.carry Cset fb h), fun h => hNoTgt (wC.carry Cset fb h.1),
    fun ⟨w⟩ => hNoTgt (w.carry Cset fb hU),
    fun ⟨w⟩ => hNoTgt (w.carry 0 0 Cset fb bcUnaryDraw (.inr fun z _ => hq0 0 z))⟩

-- Premature-output `eager` fails all four emulation theorems against `andOrSFE`, contrasting with
-- `maliciousGMWCircuitFamilyProtocolOfBCBitOT` (which satisfies all four).
private example :
    let P2 := maliciousGMWCircuitFamilyProtocolOfBCBitOT 2 cfWidth cfWidth andOrFamily
    let src := maliciousGMWCircuitFamilyOfBCBitOTSource 2 port2
    let csrc := maliciousGMWCircuitFamilyOfBCBitOTExecCutSource 2 port2
    let qsrc := maliciousGMWCircuitFamilyOfBCBitOTCallSource 2 port2
    let cqsrc := maliciousGMWCircuitFamilyOfBCBitOTExecCutCallSource 2 port2
    let tgt := maliciousGMWCircuitFamilyTarget 2 (RealQ 2) (RealR 2)
    let ctgt := maliciousGMWCircuitFamilyExecCutTarget 2 cfWidth cfWidth andOrFamily port2
    let qtgt := maliciousGMWCircuitFamilyCallTarget 2 port2
    let cqtgt := maliciousGMWCircuitFamilyExecCutCallTarget 2 cfWidth cfWidth andOrFamily port2
    let ce := fun q t P => Computational.ConcreteEmulates q t P andOrSFE (fun _ k => k)
      (cfErr 2 cfWidth cfWidth andOrFamily)
    let em := Computational.EmulatesOn (sfeFamilyPartyPort 2) port2
    ce qsrc qtgt P2 ∧ ce cqsrc cqtgt P2 ∧ em src tgt P2 andOrSFE ∧ em csrc ctgt P2 andOrSFE ∧
      ¬ ce qsrc qtgt (eager (.inl ())) ∧ ¬ ce cqsrc cqtgt (eager (.inl ())) ∧
      ¬ em src tgt (eager (.inl ())) andOrSFE ∧ ¬ em csrc ctgt (eager (.inl ())) andOrSFE := by
  intro P2 src csrc qsrc cqsrc tgt ctgt qtgt cqtgt ce em
  let D := dummyAdversary 2 (RealQ 2) (RealR 2)
  have hD := maliciousGMWCircuitFamilyOfBCBitOTSource_eligible_dummy 2
  have hn : ∀ m ∈ ([] : List (ℕ → RealQ 2)),
      ComputableInPolyTime (fun κ => port2.query (m κ)) encUnary encBits :=
    fun _ h => absurd h List.not_mem_nil
  have hz := relayEnv_isPPT hn
  have hk := relayEnv_hasPolyRequestCost hn
  have hw := cfWidth_polyTime
  have hC := computable_andOrFamily_code
  have hadv1 (S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2) (RealQ 2) (RealR 2)) :
      Game.advantage
        (Computational.sampled (exec (eager (.inl ())) D ∅ (relayEnv [])) bcUnaryDraw 120)
        (Computational.sampled (exec andOrSFE S ∅ (relayEnv [])) bcUnaryDraw 120) = 1 := by
    simp [-exec_dummyAdversary, Computational.sampled, bcUnaryDraw, exec_eager_poll,
      exec_andOrSFE_poll, Game.advantage_pure_false, Game.succProbability]
  exact ⟨maliciousGMWCircuitFamilyOfBCBitOT_concreteEmulates_of_syncBarrier 2 _ hw hC port2,
    maliciousGMWCircuitFamilyOfBCBitOT_execCut_concreteEmulates_of_syncBarrier 2 _ hw hC port2,
    maliciousGMWCircuitFamilyOfBCBitOT_emulatesOn_admissible_of_syncBarrier 2 _ hw hC port2,
    maliciousGMWCircuitFamilyOfBCBitOT_emulatesOn_execCut_admissible_of_syncBarrier 2 _ hw hC port2,
    fun h => let ⟨S, w⟩ := h D hD
      not_lt_of_ge ((hadv1 S).symm.le.trans
        (w.bound 120 2 ∅ (relayEnv []) bcUnaryDraw (.inl (by decide)))) err_andOr2_120_lt_one,
    fun h => let ⟨S, w⟩ := h D ⟨hD.1, hD.2⟩
      not_lt_of_ge ((hadv1 S).symm.le.trans
        (w.bound 120 2 ∅ (relayEnv []) bcUnaryDraw ⟨⟨hz, hk⟩, .inl (by decide)⟩))
        err_andOr2_120_lt_one,
    fun h => let ⟨S, w⟩ := h D hD
      not_close_of_eval (exec_eager_poll _ D) (exec_andOrSFE_poll S)
        (w.close ∅ _ ⟨hz, .inl (by decide)⟩),
    fun h => let ⟨S, w⟩ := h D ⟨hD.1, hD.2⟩
      not_close_of_eval (exec_eager_poll _ D) (exec_andOrSFE_poll S) (w.close ∅ _ ⟨hz, hk⟩)⟩

end CslibFrontierTests.Crypto.UCMaliciousGMWCircuitFamilyOfBCBitOT
