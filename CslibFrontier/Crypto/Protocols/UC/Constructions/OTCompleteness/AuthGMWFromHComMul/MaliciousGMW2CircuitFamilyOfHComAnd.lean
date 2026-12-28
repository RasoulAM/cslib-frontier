/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfHComAnd
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.SimPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Uniform circuit-family two-party malicious GMW over committed AND and string OT

Intermediate step toward `#1212`, `#5285`, and `#10521`. The uniform circuit-family malicious GMW
hybrid `maliciousGMWCircuitFamilyHybrid` calls `fAuthGMWWord` at the capacity schedule
`gmwCircuitFamilyCap`. This module answers those calls in the two-party case by
`authGMW2WordProtocolOfHComAnd`, which runs over the ideal committed-AND functionality
`fHComAndWord` (session 0, at extended capacity `mulExtCap` of `authGMW2MulCap`) and the ideal
string oblivious transfer `fMulOTWord` (session 1, at string width `mulOTLen`), and proves that the
composite `maliciousGMW2CircuitFamilyProtocolOfHComAnd` emulates secure evaluation
`fsfeCircuitFamily` of a growing Boolean circuit family across all four static corruption sets.

The outer step is exact (`eval_exec_maliciousGMWCircuitFamily_compSim_eq`), so execution reduces to
`authGMW2WordProtocolOfHComAnd` against `fAuthGMWWord` with the outer hybrid absorbed into the
environment via `absorbHybrid`. The straight-line simulator
`maliciousGMW2CircuitFamilyDummySimOfHComAnd` is fixed by the width schedules and circuit family
alone, before any control port, corruption set, environment, or auxiliary-input sampler is chosen;
general adversaries are handled by `compSim`.

## Error and corruption-set cases

Because `fMulOTWord` remains ideal, no corruption set requires an external-call bound (unlike the
sibling bit-OT circuit-family endpoint, where realizing string OT from bit OT introduces a
call-dependent error when only party 1 is corrupted):

* **Both honest or both corrupted (`∅` and `{0, 1}`).** Simulation is exact (zero error) for every
  circuit family, adversary, environment, and auxiliary input.
* **All four static corruption sets.** Pointwise distinguishing advantage is at most
  `maliciousGMW2CircuitFamilyOfHComAndErr`, namely
  `authGMW2MulCap (gmwCircuitFamilyCap 2 wIn wOut C) κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`, with no call
  bound and for arbitrary (possibly unbounded) adversaries and environments.

## Uncapped and execution-capped targets

* **Uncapped.** `maliciousGMW2CircuitFamilyOfHComAndSource` imposes no condition on environments
  beyond strict PPT; its concrete counterpart `maliciousGMW2CircuitFamilyOfHComAndRuntimeSource`
  indexes by `Computational.RuntimeBudget` (reply-cap floor 0, identity budget map) into
  `maliciousGMWCircuitFamilyRuntimeTarget`. The asymptotic target `maliciousGMWCircuitFamilyTarget`
  carries no `Computational.ExecCap` (`#10521`).
* **Execution-capped.** `maliciousGMW2CircuitFamilyOfHComAndExecCutSource` restricts environments to
  `HasPolyRequestCost`, independent of the adversary, simulator, circuit family, and corruption set.
  The target `maliciousGMWCircuitFamilyExecCutTarget` enforces full `Computational.ExecCap` on the
  untruncated ideal execution via `execCap_fsfeCircuitFamily_of_cost`; the real-side counterpart is
  `execCap_maliciousGMW2CircuitFamilyProtocolOfHComAnd_of_cost`. Concrete execution-capped emulation
  uses `Computational.ConcreteProfile.ofRuntime` (reply-cap floor 0) directly on both profiles, and
  both closed strict-PPT output laws hold without `SteadyAdversaryAdmissible`.

## Model boundary

Every result is an intermediate step, neither unrestricted `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, single-session, static-corruption,
pull-based, uniform strict-PPT word-port UC model, with no computational hardness assumption. No
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

* **Synchronous barrier (`_of_syncBarrier`).** `authGMW2HybridWord` keeps a monolithic
  `AGMWNetQ.finalizeWire` activation that reads both honest parties' uncommunicated wire-command
  lists, skips the check for corrupted parties, and marks honest ready logs atomically, plus an
  `AGMWNetQ.abort` gated on the corruption set being nonempty. Witness and emulation theorems that
  inherit it carry the suffix `_of_syncBarrier`.
* **Ideal hybrids and outer channel (`#1212`).** Both `fHComAndWord` and `fMulOTWord` remain ideal.
  Inside `hComMulWordProtocol`, `MulNetQ.respondChal1` and `MulNetQ.respondChal2` accept
  adversary-supplied bit lists, and `MulNetQ.abortParty` may selectively abort an undelivered
  requested multiplication session per party, including when no party is corrupted. Realizing both
  hybrids down to bit OT is handled in sibling modules under `#1212`.
* **Adversaries (`#5293`).** Source profiles restrict general adversaries to
  `SteadyAdversaryAdmissible` (which includes `dummyAdversary`) so `compSim` with
  `maliciousGMW2CircuitFamilyDummySimOfHComAnd` is certified strict PPT: the inner `hComMulSimWord`
  returns stored challenge bit lists of unbounded length on arbitrary off-trace states (length
  `mulCheckReps` when freshly sampled in `HComMulSimWord.Internal.simSendChal1Word`), so neither
  `Machine.IsReplyBounded` nor `AdversaryRequestCostBounded.isPPT_compSim_of_linearReply` applies.
  The pointwise bounds and exact equalities hold for arbitrary (possibly unbounded) adversaries, the
  dummy witnesses need no steadiness premise, and the real-side execution cap plus both closed
  strict-PPT output laws require only strict PPT and `AdversaryRequestCostBounded` (the ideal law
  rewrites along `exec_compSim` and absorbs the adversary into the environment).
* **Uniformity (`#5285`).** Strict-PPT, execution-cap, and emulation theorems require only
  unary-to-unary polynomial-time computability of the input width and polynomial-time computability
  of the circuit-code schedule into `Boolean.encCode`; output-width and capacity bounds follow
  automatically. Pointwise results hold for every circuit family, and negligibility requires only
  `PolynomiallyBounded` capacity. Fixed-circuit malicious-GMW realization modules are not imported.
* **Environments, runtime budgets, and auxiliary input (`#10521`, `#11047`).** `HasPolyRequestCost`
  bounds `WordInterface.requestCost` over all oracle reply sequences, not only reachable ones.
  `Computational.ConcreteProfile.ofRuntime` bounds only the environment and sampler (reply-cap
  floor 0), not the adversary or simulator. `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice.
* **Computability.** `maliciousGMW2CircuitFamilyProtocolOfHComAnd` and
  `maliciousGMW2CircuitFamilyDummySimOfHComAnd` are computable. The error schedule is
  `noncomputable` because `ℝ≥0` arithmetic is noncomputable, and the composed network ports and
  source profiles are `noncomputable` because `authGMW2OfHComAndRealNetPort` wraps
  `HComMulSimWord.hcomMulRealNetPort` (which tags the fixed two-element subroutine index via
  `WordPort.hetMultiNet`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyProtocolOfHComAnd`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyDummySimOfHComAnd`: computable composed
  protocol over `fHComAndWord` and `fMulOTWord`, and its straight-line simulator.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfHComAndErr`: call-independent statistical
  error schedule.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfHComAndSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfHComAndRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfHComAndExecCutSource`: uncapped asymptotic,
  runtime-budget, and execution-capped source profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyProtocolOfHComAnd_isPPT`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyDummySimOfHComAnd_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMW2CircuitFamilySimOfHComAnd`: uniform
  strict-PPT certificates.
* `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMW2CircuitFamilyOfHComAnd_eq`,
  `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMW2CircuitFamilyOfHComAnd_compSim_eq`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2CircuitFamilyOfHComAnd_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2CircuitFamilyOfHComAnd_compSim_le`,
  `Cslib.Crypto.Protocols.UC.negligible_maliciousGMW2CircuitFamilyOfHComAndErr`: exact equality when
  both parties share corruption status, pointwise bounds, and negligibility.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfHComAnd_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfHComAnd_emulatesOn_of_syncBarrier`:
  concrete and asymptotic emulation into the uncapped target.
* `Cslib.Crypto.Protocols.UC.execCap_maliciousGMW2CircuitFamilyProtocolOfHComAnd_of_cost`,
  `UC.maliciousGMW2CircuitFamilyOfHComAnd_execCut_concreteEmulates_of_syncBarrier`,
  `UC.maliciousGMW2CircuitFamilyOfHComAnd_emulatesOn_execCut_of_syncBarrier`: steadiness-free
  real-side execution cap, and concrete and asymptotic emulation into the execution-capped target.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfHComAnd_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMW2CircuitFamilyOfHComAnd_execCut`:
  steadiness-free strict-PPT output laws of the untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and hybrid composition, adapted here to this library's word-port framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  and §23.5.7 (pp. 1043–1044, 1056): ideal SFE and 1-out-of-2 oblivious transfer specifications.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, and error bound -/

/-- Unrouted network queries of `maliciousGMW2CircuitFamilyProtocolOfHComAnd`: the outer `Unit`
channel beside the routed network queries of `authGMW2WordProtocolOfHComAnd`. -/
abbrev MaliciousGMW2CircuitFamilyOfHComAndNetQ : Type :=
  Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ

/-- Unrouted network replies of `maliciousGMW2CircuitFamilyProtocolOfHComAnd`. -/
abbrev MaliciousGMW2CircuitFamilyOfHComAndNetR : Type :=
  Unit ⊕ RoutedNetR AuthGMWOutput AuthGMW2OfHComAndNetR

/-- Unrouted network port of `maliciousGMW2CircuitFamilyProtocolOfHComAnd`. -/
noncomputable abbrev maliciousGMW2CircuitFamilyOfHComAndCompNetPort :
    WordPort MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) authGMW2OfHComAndRealNetPort

/-- Statically routed real-world network port of `maliciousGMW2CircuitFamilyProtocolOfHComAnd`,
independent of `κ` and of the circuit family. -/
noncomputable abbrev maliciousGMW2CircuitFamilyOfHComAndRealNetPort :
    WordPort (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetR) :=
  WordPort.sum (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHComAndCompNetPort

/-- Two-party malicious GMW for the circuit family `C` over ideal `fHComAndWord` and `fMulOTWord`:
`maliciousGMWCircuitFamilyHybrid 2 wIn wOut C` with its authenticated-GMW calls answered by
`authGMW2WordProtocolOfHComAnd` at capacity `gmwCircuitFamilyCap 2 wIn wOut C`. -/
@[expose] def maliciousGMW2CircuitFamilyProtocolOfHComAnd (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) :
    Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR :=
  compose (maliciousGMWCircuitFamilyHybrid 2 wIn wOut C)
    (authGMW2WordProtocolOfHComAnd (gmwCircuitFamilyCap 2 wIn wOut C))

/-- Straight-line dummy-adversary simulator for `maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn
wOut C` against `fsfeCircuitFamily 2 wIn wOut C`: `authGMW2WordSimOfHComAnd`, lifted past the outer
network, runs on top of `maliciousGMWCircuitFamilySim 2 wIn wOut C`. -/
@[expose] def maliciousGMW2CircuitFamilyDummySimOfHComAnd (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) :
    Adversary 2
      (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetR)
      (GMWCircuitFamilyIdealQ 2) (GMWCircuitFamilyIdealR 2) :=
  compSim (maliciousGMWCircuitFamilySim 2 wIn wOut C)
    (hybridSim (authGMW2WordSimOfHComAnd (gmwCircuitFamilyCap 2 wIn wOut C)))

/-- Call-independent statistical error bound of `maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn
wOut C`: the error of `authGMW2WordProtocolOfHComAnd` at capacity
`gmwCircuitFamilyCap 2 wIn wOut C`. -/
@[expose] noncomputable def maliciousGMW2CircuitFamilyOfHComAndErr (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (κ : ℕ) : ℝ≥0 :=
  (authGMW2MulCap (gmwCircuitFamilyCap 2 wIn wOut C) κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) *
    (2 : ℝ≥0)⁻¹ ^ (κ + 1)

/-! ### Source profiles -/

/-- Real-world profile for `maliciousGMW2CircuitFamilyProtocolOfHComAnd` over control port
`control`: adversaries are `SteadyAdversaryAdmissible` (`#5293`), and environments are unrestricted
beyond strict PPT. -/
@[expose] noncomputable def maliciousGMW2CircuitFamilyOfHComAndSource {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R where
  network := maliciousGMW2CircuitFamilyOfHComAndRealNetPort
  adversary := SteadyAdversaryAdmissible maliciousGMW2CircuitFamilyOfHComAndRealNetPort control
  tester _ _ _ := True

/-- `maliciousGMW2CircuitFamilyOfHComAndSource control` indexed by `Computational.RuntimeBudget`,
with reply-cap floor `0` (`#11047`). -/
@[expose] noncomputable def maliciousGMW2CircuitFamilyOfHComAndRuntimeSource {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) control
    (maliciousGMW2CircuitFamilyOfHComAndSource control) (fun _ => 0)

/-- `maliciousGMW2CircuitFamilyOfHComAndSource control` restricted to environments satisfying
`HasPolyRequestCost` (`#10521`): the environment's total `WordInterface.requestCost` is at most a
polynomial-time computable unary function of `(1^κ, z)`, whatever replies it receives. The condition
mentions neither the adversary, simulator, circuit family, nor corruption set. -/
@[expose] noncomputable def maliciousGMW2CircuitFamilyOfHComAndExecCutSource {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R :=
  { maliciousGMW2CircuitFamilyOfHComAndSource control with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort 2) control Z }

/-- `dummyAdversary` is eligible for `maliciousGMW2CircuitFamilyOfHComAndSource` (and definitionally
for `maliciousGMW2CircuitFamilyOfHComAndExecCutSource`) at the routed real-network port. -/
theorem maliciousGMW2CircuitFamilyOfHComAndSource_eligible_dummy :
    (maliciousGMW2CircuitFamilyOfHComAndSource
      maliciousGMW2CircuitFamilyOfHComAndRealNetPort).Eligible
      maliciousGMW2CircuitFamilyOfHComAndRealNetPort (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 maliciousGMW2CircuitFamilyOfHComAndRealNetPort,
    steadyAdversaryAdmissible_dummy 2 maliciousGMW2CircuitFamilyOfHComAndRealNetPort⟩

/-! ### Uniform strict-PPT certificates -/

/-- For every circuit family `C` with `wIn` polynomial-time computable from unary to unary and
`κ ↦ (C κ).code` polynomial-time computable,
`maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C` is uniform strict PPT over
`(sfeFamilyPartyPort 2, maliciousGMW2CircuitFamilyOfHComAndCompNetPort)`: one machine runs in time
polynomial in `κ` across the growing circuits `C κ` (`#5285`). -/
theorem maliciousGMW2CircuitFamilyProtocolOfHComAnd_isPPT {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C).IsPPT
      (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHComAndCompNetPort :=
  maliciousGMWCircuitFamilyHybrid_isPPT_compose 2 C hwIn hC
    (authGMW2WordProtocolOfHComAnd_isPPT (computableInPolyTime_gmwCircuitFamilyCap 2 hwIn hC))

/-- For every circuit family `C` with `wIn` and `κ ↦ (C κ).code` polynomial-time computable,
`maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C` is uniform strict PPT over
`(sfeFamilyIdealNetPort 2, maliciousGMW2CircuitFamilyOfHComAndRealNetPort)`. -/
theorem maliciousGMW2CircuitFamilyDummySimOfHComAnd_isPPT {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C).IsPPT
      (sfeFamilyIdealNetPort 2) maliciousGMW2CircuitFamilyOfHComAndRealNetPort :=
  isPPT_compSim_maliciousGMWCircuitFamilySim 2 C hwIn hC _
    (Adversary.IsPPT.hybridSim (sfeFamilyPartyPort 2)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMW2WordSimOfHComAnd_isPPT (computableInPolyTime_gmwCircuitFamilyCap 2 hwIn hC)))

/-- Every `SteadyAdversaryAdmissible` adversary (`#5293`) attacking
`maliciousGMW2CircuitFamilyOfHComAndRealNetPort` compiles via
`maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C` to a uniform strict-PPT adversary against
`sfeFamilyIdealNetPort 2`. -/
theorem isPPT_compSim_maliciousGMW2CircuitFamilySimOfHComAnd {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R}
    (hA : SteadyAdversaryAdmissible maliciousGMW2CircuitFamilyOfHComAndRealNetPort control A) :
    (compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A).IsPPT
      (sfeFamilyIdealNetPort 2) control :=
  hA.isPPT_compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd_isPPT C hwIn hC)

/-! ### Exact equalities, pointwise statistical bounds, and negligibility -/

private theorem eval_exec_maliciousGMW2CircuitFamilyDummySimOfHComAnd_eq (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (fsfeCircuitFamily 2 wIn wOut C).toProtocol
        (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) Cset Z κ z).eval =
      (exec (fAuthGMWWord 2 (gmwCircuitFamilyCap 2 wIn wOut C)).toProtocol
        (authGMW2WordSimOfHComAnd (gmwCircuitFamilyCap 2 wIn wOut C)) Cset
        (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid 2 wIn wOut C) Z) κ z).eval := by
  rw [maliciousGMW2CircuitFamilyDummySimOfHComAnd,
    ← eval_exec_maliciousGMWCircuitFamily_compSim_eq, maliciousGMWCircuitFamilyProtocol,
    eval_exec_compose_hybridSim]

/-- Exact zero-error execution equality against `dummyAdversary` when both parties are honest or
both are corrupted (`Cset = ∅` or `Cset = {0, 1}`), for every (possibly non-uniform) circuit family,
environment, and auxiliary input. -/
theorem eval_exec_maliciousGMW2CircuitFamilyOfHComAnd_eq (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) {Cset : Finset (Fin 2)}
    (hC : (0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset)
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
        (dummyAdversary 2 _ _) Cset Z κ z).eval =
      (exec (fsfeCircuitFamily 2 wIn wOut C).toProtocol
        (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) Cset Z κ z).eval := by
  rw [maliciousGMW2CircuitFamilyProtocolOfHComAnd, exec_compose_dummy,
    eval_exec_maliciousGMW2CircuitFamilyDummySimOfHComAnd_eq]
  exact eval_exec_authGMW2WordProtocolOfHComAnd_eq (gmwCircuitFamilyCap 2 wIn wOut C) hC _ κ z

/-- Exact zero-error execution equality for an arbitrary (possibly unbounded) adversary `A` and
`compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A` when both parties are honest or
both are corrupted (`Cset = ∅` or `Cset = {0, 1}`), for every circuit family, environment, and
auxiliary input. -/
theorem eval_exec_maliciousGMW2CircuitFamilyOfHComAnd_compSim_eq (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R)
    {Cset : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset)
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfeCircuitFamily 2 wIn wOut C).toProtocol
        (compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A) Cset Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compSim]
  exact eval_exec_maliciousGMW2CircuitFamilyOfHComAnd_eq wIn wOut C hC
    (absorbAdversary Cset A Z) κ z

/-- Pointwise distinguishing advantage at most
`maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C κ` between
`maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C` with `dummyAdversary` and
`fsfeCircuitFamily 2 wIn wOut C` with `maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C`, for
every circuit family, static corruption set, environment, and auxiliary input, with no call
bound. -/
theorem advantage_maliciousGMW2CircuitFamilyOfHComAnd_dummy_le (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
        (fsfeCircuitFamily 2 wIn wOut C).toProtocol (dummyAdversary 2 _ _)
        (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) Cset Z κ z ≤
      maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C κ := by
  rw [advantage, maliciousGMW2CircuitFamilyProtocolOfHComAnd, exec_compose_dummy,
    eval_exec_maliciousGMW2CircuitFamilyDummySimOfHComAnd_eq]
  exact advantage_authGMW2WordProtocolOfHComAnd_dummy_le (gmwCircuitFamilyCap 2 wIn wOut C) Cset _
    κ z

/-- Pointwise distinguishing advantage at most
`maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C κ` for an arbitrary (possibly unbounded)
adversary `A` and environment `Z`, across every circuit family, static corruption set, and auxiliary
input, with no call bound. -/
theorem advantage_maliciousGMW2CircuitFamilyOfHComAnd_compSim_le (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
        (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
        (compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A) Cset Z κ z ≤
      maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C κ := by
  rw [advantage_compSim]
  exact advantage_maliciousGMW2CircuitFamilyOfHComAnd_dummy_le wIn wOut C Cset _ κ z

/-- `maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C` is negligible for every circuit family of
polynomially bounded capacity `gmwCircuitFamilyCap 2 wIn wOut C`. No computability of `wIn` or `C`
is assumed. -/
theorem negligible_maliciousGMW2CircuitFamilyOfHComAndErr {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap 2 wIn wOut C)) :
    Negligible (maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C) :=
  negligible_hComMulWord_error (authGMW2MulCap_polynomiallyBounded hcap)

/-! ### Concrete and asymptotic emulation into the uncapped target -/

/-- Intermediate step toward `#1212` and `#5285` under the module's model boundary (synchronous
barrier, ideal `fHComAndWord` and `fMulOTWord`, static corruption, pull-based word ports,
`SteadyAdversaryAdmissible` adversaries `#5293`, uncapped target `#10521`, `RuntimeBudget` bounding
only `(Z, draw)` `#11047`; not unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]):
`Computational.RuntimeBudget`-indexed witness pairing any eligible adversary `A` with
`compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A`, with identity budget map and
error `maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C`. -/
theorem maliciousGMW2CircuitFamilyOfHComAnd_concreteWitness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfHComAndSource control).Eligible control A) :
    Computational.ConcreteWitness (maliciousGMW2CircuitFamilyOfHComAndRuntimeSource control)
      (maliciousGMWCircuitFamilyRuntimeTarget 2 control)
      (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A) (fun _ b => b)
      (fun κ _ => maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C κ) where
  eligible := ⟨isPPT_compSim_maliciousGMW2CircuitFamilySimOfHComAnd C hwIn hC hA.2, trivial⟩
  carry _ _ _ _ _ h := ⟨trivial, h.2⟩
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    advantage_maliciousGMW2CircuitFamilyOfHComAnd_compSim_le wIn wOut C A Cset Z κ z

/-- Intermediate step toward `#1212` and `#5285` under the module's model boundary (synchronous
barrier, ideal `fHComAndWord` and `fMulOTWord`, static corruption, pull-based word ports,
`SteadyAdversaryAdmissible` adversaries `#5293`, uncapped target `#10521`, `RuntimeBudget` bounding
only `(Z, draw)` `#11047`; not unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]):
`maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C` concretely emulates
`fsfeCircuitFamily 2 wIn wOut C` at every `Computational.RuntimeBudget`, with error
`maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C`. -/
theorem maliciousGMW2CircuitFamilyOfHComAnd_concreteEmulates_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (maliciousGMW2CircuitFamilyOfHComAndRuntimeSource control)
      (maliciousGMWCircuitFamilyRuntimeTarget 2 control)
      (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol (fun _ b => b)
      (fun κ _ => maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C κ) :=
  fun _ hA =>
    ⟨_, maliciousGMW2CircuitFamilyOfHComAnd_concreteWitness_of_syncBarrier C hwIn hC control hA⟩

/-- Intermediate step toward `#1212` and `#5285` under the module's model boundary (synchronous
barrier, ideal `fHComAndWord` and `fMulOTWord`, static corruption, pull-based word ports,
`SteadyAdversaryAdmissible` adversaries `#5293`, uncapped target `#10521`; not unrestricted
`Computational.Realizes` and not ITM UC [Canetti2020]): asymptotic strict-PPT witness pairing any
eligible adversary `A` with `compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A` for
every static corruption set. -/
theorem maliciousGMW2CircuitFamilyOfHComAnd_witness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfHComAndSource control).Eligible control A) :
    Computational.Witness (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilyOfHComAndSource control) (maliciousGMWCircuitFamilyTarget 2 Q R)
      (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A) :=
  (maliciousGMW2CircuitFamilyOfHComAnd_concreteWitness_of_syncBarrier C hwIn hC control
    hA).toWitness_runtime (.const 0) fun _ _ =>
      negligible_maliciousGMW2CircuitFamilyOfHComAndErr C
        (polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hC)

/-- Intermediate step toward `#1212` and `#5285` under the module's model boundary (synchronous
barrier, ideal `fHComAndWord` and `fMulOTWord`, static corruption, pull-based word ports, uncapped
target `#10521`; not unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]): against
`dummyAdversary`, `maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C` itself is an asymptotic
strict-PPT witness for every static corruption set. -/
theorem maliciousGMW2CircuitFamilyOfHComAnd_dummy_witness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHComAndRealNetPort
      (maliciousGMW2CircuitFamilyOfHComAndSource maliciousGMW2CircuitFamilyOfHComAndRealNetPort)
      (maliciousGMWCircuitFamilyTarget 2 _ _)
      (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) where
  eligible := ⟨maliciousGMW2CircuitFamilyDummySimOfHComAnd_isPPT C hwIn hC, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close Cset Z _ draw _ :=
    negligible_of_le
      (negligible_maliciousGMW2CircuitFamilyOfHComAndErr C
        (polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hC))
      fun κ => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
        advantage_maliciousGMW2CircuitFamilyOfHComAnd_dummy_le wIn wOut C Cset Z κ z

/-- Intermediate step toward `#1212` and `#5285` under the module's model boundary (synchronous
barrier, ideal `fHComAndWord` and `fMulOTWord`, static corruption, pull-based word ports,
`SteadyAdversaryAdmissible` adversaries `#5293`, uncapped target `#10521`; not unrestricted
`Computational.Realizes` and not ITM UC [Canetti2020]): for every uniform circuit family `C`,
`maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C` emulates `fsfeCircuitFamily 2 wIn wOut C`
over `(fHComAndWord, fMulOTWord)` for every static corruption set. -/
theorem maliciousGMW2CircuitFamilyOfHComAnd_emulatesOn_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilyOfHComAndSource control) (maliciousGMWCircuitFamilyTarget 2 Q R)
      (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol :=
  (maliciousGMW2CircuitFamilyOfHComAnd_concreteEmulates_of_syncBarrier C hwIn hC
    control).toEmulatesOn_runtime (.const 0) fun _ _ =>
      negligible_maliciousGMW2CircuitFamilyOfHComAndErr C
        (polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hC)

/-! ### Real-side execution cap -/

/-- For a strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and an environment `Z` with `HasPolyRequestCost` (not requiring
`Environment.IsPPT`), the untruncated real execution of
`maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C` carries full `Computational.ExecCap`
(`#10521`). The ideal-side counterpart is `execCap_fsfeCircuitFamily_of_cost`. -/
theorem execCap_maliciousGMW2CircuitFamilyProtocolOfHComAnd_of_cost {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyOfHComAndRealNetPort control)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyOfHComAndRealNetPort control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) control Z) :
    Computational.ExecCap (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHComAndCompNetPort
      control (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C) A Cset Z :=
  ⟨(hA.liftAdversary (party := sfeFamilyPartyPort 2)).replyCapOn_of_cost Cset Z hcost,
    ((maliciousGMW2CircuitFamilyProtocolOfHComAnd_isPPT C hwIn hC).corruptRouter
      (WordPort.computable_partyIndex sfeFamilyInputPort)).replyCapOn_of_cost Cset _
        (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort 2)
          maliciousGMW2CircuitFamilyOfHComAndRealNetPort control hAcost Cset Z hcost)⟩

/-! ### Concrete and asymptotic emulation into the execution-capped target -/

/-- Intermediate step toward `#1212`, `#5285`, and `#10521` under the module's model boundary
(synchronous barrier, ideal `fHComAndWord` and `fMulOTWord`, static corruption, pull-based word
ports, `SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost` environments,
`RuntimeBudget` bounding only `(Z, draw)` `#11047`; neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]): `Computational.RuntimeBudget`-indexed
`Computational.ConcreteWitness` between `Computational.ConcreteProfile.ofRuntime` lifts (reply-cap
floor `0`) of `maliciousGMW2CircuitFamilyOfHComAndExecCutSource` and
`maliciousGMWCircuitFamilyExecCutTarget`, pairing any eligible adversary `A` with
`compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A`. -/
theorem maliciousGMW2CircuitFamilyOfHComAnd_execCut_concreteWitness_of_syncBarrier
    {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfHComAndExecCutSource control).Eligible control A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) control
        (maliciousGMW2CircuitFamilyOfHComAndExecCutSource control) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) control
        (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C control) (fun _ => 0))
      (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A) (fun _ b => b)
      (fun κ _ => maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C κ) :=
  have hS := isPPT_compSim_maliciousGMW2CircuitFamilySimOfHComAnd C hwIn hC hA.2
  { eligible := ⟨hS, trivial⟩
    carry := fun _ _ Cset _ _ ⟨hcost, hrest⟩ =>
      ⟨execCap_fsfeCircuitFamily_of_cost 2 C
        (polynomiallyBounded_gmwCircuitFamily_wOut 2 hC) hS Cset hcost, hrest⟩
    bound := fun κ b Cset Z draw h =>
      (maliciousGMW2CircuitFamilyOfHComAnd_concreteWitness_of_syncBarrier C hwIn hC control
        hA).bound κ b Cset Z draw ⟨trivial, h.2⟩ }

/-- Intermediate step toward `#1212`, `#5285`, and `#10521` under the module's model boundary
(synchronous barrier, ideal `fHComAndWord` and `fMulOTWord`, static corruption, pull-based word
ports, `SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost` environments,
`RuntimeBudget` bounding only `(Z, draw)` `#11047`; neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]):
`maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C` concretely emulates
`fsfeCircuitFamily 2 wIn wOut C` into the `Computational.ConcreteProfile.ofRuntime` lift of
`maliciousGMWCircuitFamilyExecCutTarget`, with identity budget map and error
`maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C`. -/
theorem maliciousGMW2CircuitFamilyOfHComAnd_execCut_concreteEmulates_of_syncBarrier
    {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) control
        (maliciousGMW2CircuitFamilyOfHComAndExecCutSource control) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) control
        (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C control) (fun _ => 0))
      (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol (fun _ b => b)
      (fun κ _ => maliciousGMW2CircuitFamilyOfHComAndErr wIn wOut C κ) :=
  fun _ hA =>
    ⟨_, maliciousGMW2CircuitFamilyOfHComAnd_execCut_concreteWitness_of_syncBarrier C hwIn hC
      control hA⟩

/-- Intermediate step toward `#1212`, `#5285`, and `#10521` under the module's model boundary
(synchronous barrier, ideal `fHComAndWord` and `fMulOTWord`, static corruption, pull-based word
ports, `SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost` environments; neither
`Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC [Canetti2020]):
`compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A` simulates every eligible
adversary `A` for every static corruption set and carries full `Computational.ExecCap` into
`maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C control`. -/
theorem maliciousGMW2CircuitFamilyOfHComAnd_execCut_witness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfHComAndExecCutSource control).Eligible control A) :
    Computational.Witness (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilyOfHComAndExecCutSource control)
      (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A) :=
  (maliciousGMW2CircuitFamilyOfHComAnd_execCut_concreteWitness_of_syncBarrier C hwIn hC control
    hA).toWitness_runtime (.const 0) fun _ _ =>
      negligible_maliciousGMW2CircuitFamilyOfHComAndErr C
        (polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hC)

/-- Intermediate step toward `#1212`, `#5285`, and `#10521` under the module's model boundary
(synchronous barrier, ideal `fHComAndWord` and `fMulOTWord`, static corruption, pull-based word
ports, `HasPolyRequestCost` environments; neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]): against `dummyAdversary`,
`maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C` itself is an asymptotic strict-PPT witness
into the execution-capped target for every static corruption set. -/
theorem maliciousGMW2CircuitFamilyOfHComAnd_execCut_dummy_witness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHComAndRealNetPort
      (maliciousGMW2CircuitFamilyOfHComAndExecCutSource
        maliciousGMW2CircuitFamilyOfHComAndRealNetPort)
      (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C
        maliciousGMW2CircuitFamilyOfHComAndRealNetPort)
      (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) where
  eligible := ⟨maliciousGMW2CircuitFamilyDummySimOfHComAnd_isPPT C hwIn hC, trivial⟩
  carry Cset _ hZ := ⟨hZ.1, execCap_fsfeCircuitFamily_of_cost 2 C
    (polynomiallyBounded_gmwCircuitFamily_wOut 2 hC)
    (maliciousGMW2CircuitFamilyDummySimOfHComAnd_isPPT C hwIn hC) Cset hZ.2⟩
  close Cset Z hZ :=
    (maliciousGMW2CircuitFamilyOfHComAnd_dummy_witness_of_syncBarrier C hwIn hC).close
      Cset Z ⟨hZ.1, trivial⟩

/-- Intermediate step toward `#1212`, `#5285`, and `#10521` under the module's model boundary
(synchronous barrier, ideal `fHComAndWord` and `fMulOTWord`, static corruption, pull-based word
ports, `SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost` environments; neither
`Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC [Canetti2020]): for every
uniform circuit family `C`, `maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C` emulates
`fsfeCircuitFamily 2 wIn wOut C` over `(fHComAndWord, fMulOTWord)` into the execution-capped target,
for every static corruption set. -/
theorem maliciousGMW2CircuitFamilyOfHComAnd_emulatesOn_execCut_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilyOfHComAndExecCutSource control)
      (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol :=
  (maliciousGMW2CircuitFamilyOfHComAnd_execCut_concreteEmulates_of_syncBarrier C hwIn hC
    control).toEmulatesOn_runtime (.const 0) fun _ _ =>
      negligible_maliciousGMW2CircuitFamilyOfHComAndErr C
        (polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hC)

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- Under the module's model boundary (synchronous barrier, ideal `fHComAndWord` and `fMulOTWord`
`#1212`, `HasPolyRequestCost` environments `#10521`; not ITM UC [Canetti2020]): for every strict-PPT
`AdversaryRequestCostBounded` adversary `A` (not requiring `SteadyAdversaryAdmissible`), one uniform
closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated ideal execution
of `fsfeCircuitFamily 2 wIn wOut C` with
`compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A`. -/
theorem isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfHComAnd_execCut {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyOfHComAndRealNetPort control)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyOfHComAndRealNetPort control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) control)
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) control Z) :
    IsPPT encBool (fun κ z => exec (fsfeCircuitFamily 2 wIn wOut C).toProtocol
      (compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd wIn wOut C) A) Cset Z κ z) := by
  have hS := maliciousGMW2CircuitFamilyDummySimOfHComAnd_isPPT C hwIn hC
  have hcaps := execCap_fsfeCircuitFamily_of_cost 2 C
    (polynomiallyBounded_gmwCircuitFamily_wOut 2 hC) hS Cset
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort 2)
      maliciousGMW2CircuitFamilyOfHComAndRealNetPort control hAcost Cset Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (fsfeCircuitFamily_isPPT 2 C (ComputableInPolyTime.unary_to_binary.comp hwIn) hC).toProtocol
    hS (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := sfeFamilyPartyPort 2)).replyCapOn_of_cost Cset Z hcost))
    Cset hcaps.1 hcaps.2

/-- Under the module's model boundary (synchronous barrier, ideal `fHComAndWord` and `fMulOTWord`
`#1212`, `HasPolyRequestCost` environments `#10521`; not ITM UC [Canetti2020]): for every strict-PPT
`AdversaryRequestCostBounded` adversary `A` (not requiring `SteadyAdversaryAdmissible`), one uniform
closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated real execution of
`maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C` with `A`. -/
theorem isPPT_real_exec_maliciousGMW2CircuitFamilyOfHComAnd_execCut {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyOfHComAndRealNetPort control)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyOfHComAndRealNetPort control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) control)
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) control Z) :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMW2CircuitFamilyProtocolOfHComAnd wIn wOut C) A Cset Z κ z) :=
  have hcaps := execCap_maliciousGMW2CircuitFamilyProtocolOfHComAnd_of_cost C hwIn hC hA hAcost
    Cset hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (maliciousGMW2CircuitFamilyProtocolOfHComAnd_isPPT C hwIn hC) hA hZ Cset hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
