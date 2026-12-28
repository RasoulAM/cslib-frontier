/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Uniform circuit-family two-party malicious GMW over bit oblivious transfer alone

Intermediate step toward `#1212`, `#5285`, and `#10521`. The uniform circuit-family malicious GMW
hybrid `maliciousGMWCircuitFamilyHybrid 2 wIn wOut C` calls an authenticated-GMW functionality at
the capacity schedule `gmwCircuitFamilyCap 2 wIn wOut C`. This module answers those calls by
`authGMW2WordProtocolOfBitOT`, whose sole ideal subroutine is 1-out-of-2 bit OT `fot Bool`
(including the party-swapped `(fot Bool).embedPair 1 0 _` inside `hCom2BitOTWordProtocol`), and
proves that the composite `maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C` emulates secure
evaluation `fsfeCircuitFamily 2 wIn wOut C` of the `κ`-indexed Boolean circuit family `C`.

The outer step is exact (`eval_exec_maliciousGMWCircuitFamily_compSim_eq`), so the distinguishing
advantage equals that of `authGMW2WordProtocolOfBitOT` against `fAuthGMWWord 2` with the outer
hybrid absorbed into the environment. The straight-line simulator
`maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C` is fixed by `(wIn, wOut, C)` alone, before
the corruption set, environment, and sampler are chosen; general adversaries are handled by
`compSim`.

## Error and call budgets

* **Positive error for every corruption set.** `authGMW2MulCap cap κ = 6 * cap κ + 1 ≥ 1`, so no
  corruption set is simulated exactly.
* **`Cset ∈ {∅, {0}, {0, 1}}`.** The inner string-OT session is simulated exactly and no call bound
  is needed. When the parties share corruption status, only the committed-AND term
  `mulExtCap (authGMW2MulCap cap) κ * 2⁻¹ ^ κ` remains.
* **`Cset = {1}`.** The bound depends on the number `q` of external calls made by the environment
  and adversary together. Absorbing the outer hybrid, whose activations make at most
  `2 * gmwCircuitFamilyCap 2 wIn wOut C κ + 2` calls, turns `q` into
  `ucAbsorbBound q (2 * gmwCircuitFamilyCap 2 wIn wOut C κ + 2)`.
* **Private coins are free.** `advantage_authGMW2WordProtocolOfBitOT_dummy_le` counts private coin
  draws as calls. Fixing the best private coins (`ProbOracleComp.fixCoins`) removes that charge, so
  `q` counts external calls only (`ProbOracleComp.IsQueryBounded`).

## Uncapped and execution-capped targets

* **Uncapped.** `maliciousGMW2CircuitFamilyOfBitOTSource` requires polynomially many external calls
  at `Cset = {1}`, because `Environment.IsPPT` alone does not bound that count in an untruncated
  execution (`#10521`). Its target `maliciousGMWCircuitFamilyTarget` has no `Computational.ExecCap`.
* **Execution-capped.** `maliciousGMW2CircuitFamilyOfBitOTExecCutSource` instead requires
  `HasPolyRequestCost` of the environment, a condition independent of the adversary, simulator,
  circuit family, and corruption set. Each external call costs at least one unit of request cost, so
  this already bounds the calls at `Cset = {1}`, and no separate call bound is needed. The target
  `maliciousGMWCircuitFamilyExecCutTarget` requires full `Computational.ExecCap` on the ideal
  execution, supplied by `execCap_fsfeCircuitFamily_of_cost`; the real side is
  `execCap_maliciousGMW2CircuitFamilyProtocolOfBitOT_of_cost`.

## Model boundary

Every result is an intermediate step, neither unrestricted `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, single-session, static-corruption,
pull-based, uniform strict-PPT word-port UC model, with no computational hardness assumption. No
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

* **Synchronous barrier (`_of_syncBarrier`).** `authGMW2HybridWord` keeps a monolithic
  `AGMWNetQ.finalizeWire` activation that reads both honest parties' uncommunicated wire-command
  lists, and an `AGMWNetQ.abort` gated on the corruption set being nonempty. Emulation and witness
  theorems that inherit it carry the suffix `_of_syncBarrier`.
* **Hybrid functionality (`#1212`).** `fot Bool` remains ideal, authenticated channels are modelled
  inline, and the challenge deliveries of the committed-AND and committed-multiplication layers
  accept adversary-supplied bit lists.
* **Adversaries (`#5293`).** Emulation is restricted to `SteadyAdversaryAdmissible` adversaries,
  which include `dummyAdversary`. The pointwise bounds hold for arbitrary, possibly unbounded,
  adversaries, and the real-side execution cap and output law need only strict PPT and
  `AdversaryRequestCostBounded`.
* **Uniformity (`#5285`).** The strict-PPT and emulation theorems need `wIn` computable from unary
  to unary and `κ ↦ (C κ).code` computable into `Boolean.encCode`, both in polynomial time. The
  pointwise bounds hold for every circuit family, and negligibility needs only polynomially bounded
  capacity.
* **Auxiliary input.** `Computational.Close` quantifies over uniform strict-PPT auxiliary-input
  samplers rather than non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyProtocolOfBitOT`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyDummySimOfBitOT`: the composed protocol over
  `fot Bool` and its straight-line simulator.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfBitOTErr`: statistical error indexed by the
  number of external calls.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfBitOTSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfBitOTCallSource`: uncapped asymptotic and
  call-indexed source profiles.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfBitOTExecCutSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource`: execution-capped
  asymptotic and call-indexed source profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyProtocolOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyDummySimOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMW2CircuitFamilySimOfBitOT`: uniform strict-PPT
  certificates.
* `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2CircuitFamilyOfBitOT_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le_of_iff`,
  `Cslib.Crypto.Protocols.UC.negligible_maliciousGMW2CircuitFamilyOfBitOTErr`: pointwise bounds per
  corruption set, and negligibility.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfBitOT_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfBitOT_emulatesOn_of_syncBarrier`: concrete
  and asymptotic emulation into the uncapped target, for all four static corruption sets.
* `Cslib.Crypto.Protocols.UC.execCap_maliciousGMW2CircuitFamilyProtocolOfBitOT_of_cost`,
  `UC.maliciousGMW2CircuitFamilyOfBitOT_execCut_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfBitOT_emulatesOn_execCut_of_syncBarrier`:
  the real-side execution cap, and concrete and asymptotic emulation into the execution-capped
  target.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfBitOT_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMW2CircuitFamilyOfBitOT_execCut`: strict-PPT
  output laws of the untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and hybrid composition, adapted here to this library's word-port framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  and §23.5.7 (pp. 1043–1044, 1056): ideal SFE and 1-out-of-2 oblivious transfer specifications.
-/

public section

noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Ports, protocol, simulator, and error bound -/

/-- Unrouted network queries of `maliciousGMW2CircuitFamilyProtocolOfBitOT`: the outer `Unit`
channel beside the routed network queries of `authGMW2WordProtocolOfBitOT`. -/
abbrev MaliciousGMW2CircuitFamilyOfBitOTNetQ : Type :=
  Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ

/-- Unrouted network replies of `maliciousGMW2CircuitFamilyProtocolOfBitOT`. -/
abbrev MaliciousGMW2CircuitFamilyOfBitOTNetR : Type :=
  Unit ⊕ RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR

/-- Unrouted network port of `maliciousGMW2CircuitFamilyProtocolOfBitOT`. -/
abbrev maliciousGMW2CircuitFamilyOfBitOTCompNetPort :
    WordPort MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) authGMW2OfBitOTRealNetPort

/-- Statically routed real-world network port of `maliciousGMW2CircuitFamilyProtocolOfBitOT`,
independent of `κ` and of the circuit family. -/
abbrev maliciousGMW2CircuitFamilyOfBitOTRealNetPort :
    WordPort (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetR) :=
  WordPort.sum (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfBitOTCompNetPort

/-- Two-party malicious GMW for the circuit family `C` over ideal `fot Bool` alone (including the
party-swapped `(fot Bool).embedPair 1 0 _`): `maliciousGMWCircuitFamilyHybrid 2 wIn wOut C` with its
authenticated-GMW calls answered by `authGMW2WordProtocolOfBitOT` at capacity
`gmwCircuitFamilyCap 2 wIn wOut C`. -/
@[expose] def maliciousGMW2CircuitFamilyProtocolOfBitOT (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) :
    Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR :=
  compose (maliciousGMWCircuitFamilyHybrid 2 wIn wOut C)
    (authGMW2WordProtocolOfBitOT (gmwCircuitFamilyCap 2 wIn wOut C))

/-- Straight-line dummy-adversary simulator for `maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut
C` against `fsfeCircuitFamily 2 wIn wOut C`: the bit-OT authenticated-GMW simulator, lifted past the
outer network, runs on top of `maliciousGMWCircuitFamilySim 2 wIn wOut C`. -/
@[expose] def maliciousGMW2CircuitFamilyDummySimOfBitOT (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) :
    Adversary 2
      (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetR)
      (GMWCircuitFamilyIdealQ 2) (GMWCircuitFamilyIdealR 2) :=
  compSim (maliciousGMWCircuitFamilySim 2 wIn wOut C)
    (hybridSim (authGMW2WordSimOfBitOT (gmwCircuitFamilyCap 2 wIn wOut C)))

/-- Statistical error of `maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C` when `q` external
calls enter the composition: the error of `authGMW2WordProtocolOfBitOT` at capacity
`gmwCircuitFamilyCap 2 wIn wOut C`, after absorbing `maliciousGMWCircuitFamilyHybrid`
(per-activation budget `2 * gmwCircuitFamilyCap 2 wIn wOut C κ + 2`). -/
@[expose] def maliciousGMW2CircuitFamilyOfBitOTErr (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (κ q : ℕ) : ℝ≥0 :=
  authGMW2OfBitOTTotalErr (gmwCircuitFamilyCap 2 wIn wOut C) κ
    (ucAbsorbBound q (2 * gmwCircuitFamilyCap 2 wIn wOut C κ + 2))

/-! ### Source profiles -/

/-- Real-world profile for `maliciousGMW2CircuitFamilyProtocolOfBitOT` over control port `control`:
adversaries are `SteadyAdversaryAdmissible` (`#5293`), and environments are unrestricted beyond
strict PPT except at `Cset = {1}`, where `absorbAdversary Cset A Z` must make polynomially many
external calls (`#10521`; private coins are free). -/
@[expose] def maliciousGMW2CircuitFamilyOfBitOTSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R where
  network := maliciousGMW2CircuitFamilyOfBitOTRealNetPort
  adversary := SteadyAdversaryAdmissible maliciousGMW2CircuitFamilyOfBitOTRealNetPort control
  tester A Cset Z := ((0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset) ∨ ∃ pZ : Polynomial ℕ,
    ∀ κ z, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) (pZ.eval κ)

/-- `maliciousGMW2CircuitFamilyOfBitOTSource control` indexed by the number of external calls made
by the environment and adversary together at `Cset = {1}`. -/
@[expose] def maliciousGMW2CircuitFamilyOfBitOTCallSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R ℕ where
  adversary := (maliciousGMW2CircuitFamilyOfBitOTSource control).Eligible control
  tester κ q A Cset Z draw := ((0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- `maliciousGMW2CircuitFamilyOfBitOTSource control` with its tester condition replaced by
`HasPolyRequestCost` (`#10521`): the environment's total `WordInterface.requestCost` is at most a
polynomial-time computable unary function of `(1^κ, z)`, whatever replies it receives. The condition
mentions neither the adversary, simulator, circuit family, nor corruption set. -/
@[expose] def maliciousGMW2CircuitFamilyOfBitOTExecCutSource {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R :=
  { maliciousGMW2CircuitFamilyOfBitOTSource control with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort 2) control Z }

/-- `maliciousGMW2CircuitFamilyOfBitOTCallSource control` restricted to the tests admitted by
`maliciousGMW2CircuitFamilyOfBitOTExecCutSource control`. -/
@[expose] def maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R ℕ :=
  { maliciousGMW2CircuitFamilyOfBitOTCallSource control with
    tester := fun κ q A Cset Z draw =>
      (maliciousGMW2CircuitFamilyOfBitOTExecCutSource control).Tests (sfeFamilyPartyPort 2) control
          A Cset Z ∧
        (maliciousGMW2CircuitFamilyOfBitOTCallSource control).tester κ q A Cset Z draw }

/-- `dummyAdversary` is eligible for `maliciousGMW2CircuitFamilyOfBitOTSource` at the routed
real-network port. -/
theorem maliciousGMW2CircuitFamilyOfBitOTSource_eligible_dummy :
    (maliciousGMW2CircuitFamilyOfBitOTSource
      maliciousGMW2CircuitFamilyOfBitOTRealNetPort).Eligible
      maliciousGMW2CircuitFamilyOfBitOTRealNetPort (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 maliciousGMW2CircuitFamilyOfBitOTRealNetPort,
    steadyAdversaryAdmissible_dummy 2 maliciousGMW2CircuitFamilyOfBitOTRealNetPort⟩

/-! ### Uniform strict-PPT certificates -/

/-- For every circuit family `C` with `wIn` polynomial-time computable from unary to unary and
`κ ↦ (C κ).code` polynomial-time computable, `maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C`
is uniform strict PPT over `(sfeFamilyPartyPort 2, maliciousGMW2CircuitFamilyOfBitOTCompNetPort)`:
one machine runs in time polynomial in `κ` across the growing circuits `C κ` (`#5285`). -/
theorem maliciousGMW2CircuitFamilyProtocolOfBitOT_isPPT {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C).IsPPT
      (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfBitOTCompNetPort :=
  maliciousGMWCircuitFamilyHybrid_isPPT_compose 2 C hwIn hC
    (authGMW2WordProtocolOfBitOT_isPPT (computableInPolyTime_gmwCircuitFamilyCap_unary 2 hwIn hC))

/-- For every circuit family `C` with `wIn` and `κ ↦ (C κ).code` polynomial-time computable,
`maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C` is uniform strict PPT over
`(sfeFamilyIdealNetPort 2, maliciousGMW2CircuitFamilyOfBitOTRealNetPort)`. -/
theorem maliciousGMW2CircuitFamilyDummySimOfBitOT_isPPT {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C).IsPPT
      (sfeFamilyIdealNetPort 2) maliciousGMW2CircuitFamilyOfBitOTRealNetPort :=
  isPPT_compSim_maliciousGMWCircuitFamilySim 2 C hwIn hC _
    (Adversary.IsPPT.hybridSim (sfeFamilyPartyPort 2) (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMW2WordSimOfBitOT_isPPT (computableInPolyTime_gmwCircuitFamilyCap_unary 2 hwIn hC)))

/-- Every `SteadyAdversaryAdmissible` adversary (`#5293`) attacking
`maliciousGMW2CircuitFamilyOfBitOTRealNetPort` compiles via
`maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C` to a uniform strict-PPT adversary against
`sfeFamilyIdealNetPort 2`. -/
theorem isPPT_compSim_maliciousGMW2CircuitFamilySimOfBitOT {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R}
    (hA : SteadyAdversaryAdmissible maliciousGMW2CircuitFamilyOfBitOTRealNetPort control A) :
    (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A).IsPPT
      (sfeFamilyIdealNetPort 2) control :=
  hA.isPPT_compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT_isPPT C hwIn hC)

/-! ### Pointwise statistical simulation bounds and negligibility -/

private theorem advantage_maliciousGMW2CircuitFamilyOfBitOT_dummy_eq (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
        (fsfeCircuitFamily 2 wIn wOut C).toProtocol
        (dummyAdversary 2 _ _) (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) Cset Z κ z =
      advantage (authGMW2WordProtocolOfBitOT (gmwCircuitFamilyCap 2 wIn wOut C))
        (fAuthGMWWord 2 (gmwCircuitFamilyCap 2 wIn wOut C)).toProtocol (dummyAdversary 2 _ _)
        (authGMW2WordSimOfBitOT (gmwCircuitFamilyCap 2 wIn wOut C)) Cset
        (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid 2 wIn wOut C) Z) κ z := by
  rw [advantage, advantage, maliciousGMW2CircuitFamilyProtocolOfBitOT, exec_compose_dummy,
    maliciousGMW2CircuitFamilyDummySimOfBitOT, ← eval_exec_maliciousGMWCircuitFamily_compSim_eq,
    maliciousGMWCircuitFamilyProtocol, eval_exec_compose_hybridSim]

private theorem isQueryBounded_absorbHybrid_maliciousGMWCircuitFamilyHybrid (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetR)}
    {κ q : ℕ} {z : List Bool} (hq : OracleComp.IsQueryBounded (Z κ z) q) :
    OracleComp.IsQueryBounded
      (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid 2 wIn wOut C) Z κ z)
      (ucAbsorbBound q (2 * gmwCircuitFamilyCap 2 wIn wOut C κ + 2)) := by
  have hhyb := maliciousGMWCircuitFamilyHybrid_polyBounded 2 (fun _ => wIn κ) (fun _ => wOut κ)
    (fun _ => C κ) (p := Polynomial.C (gmwCircuitFamilyCap 2 wIn wOut C κ))
    fun _ => (Polynomial.eval_C).ge
  have h := absorbHybrid_polyBounded Cset hhyb (Z := fun _ _ => Z κ z) (pZ := Polynomial.C q)
    (fun _ _ => by rwa [Polynomial.eval_C]) κ z
  rwa [eval_absorbPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C] at h

/-- Pointwise distinguishing advantage at most `maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C κ q`
between `maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C` with `dummyAdversary` and
`fsfeCircuitFamily 2 wIn wOut C` with `maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C`, for
every circuit family, static corruption set, and environment making at most `q` external calls.
Private coins of the environment are free. -/
theorem advantage_maliciousGMW2CircuitFamilyOfBitOT_dummy_le (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetR))
    (κ q : ℕ) (z : List Bool) (hq : ProbOracleComp.IsQueryBounded (Z κ z) q) :
    advantage (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
        (fsfeCircuitFamily 2 wIn wOut C).toProtocol
        (dummyAdversary 2 _ _) (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) Cset Z κ z ≤
      maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C κ q := by
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ Cset Z hq
  refine hle.trans ((advantage_maliciousGMW2CircuitFamilyOfBitOT_dummy_eq wIn wOut C Cset
    (fun _ _ => prog) κ z).trans_le ?_)
  exact advantage_authGMW2WordProtocolOfBitOT_dummy_le _ Cset _ κ _ z
    (isQueryBounded_absorbHybrid_maliciousGMWCircuitFamilyHybrid wIn wOut C Cset
      (Z := fun _ _ => prog) hprog)

/-- Pointwise distinguishing advantage at most `maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C κ q`
for an arbitrary, possibly unbounded, adversary `A` and environment that together make at most `q`
external calls. -/
theorem advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
    (κ q : ℕ) (z : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
        (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
        (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A) Cset Z κ z ≤
      maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C κ q := by
  rw [advantage_compSim]
  exact advantage_maliciousGMW2CircuitFamilyOfBitOT_dummy_le wIn wOut C Cset _ κ q z hq

/-- Unless `Cset = {1}`, the pointwise bound drops the string-OT term and requires no call
bound. -/
theorem advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le_of_exact (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R)
    {Cset : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset)
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
        (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
        (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A) Cset Z κ z ≤
      authGMW2OfBitOTErr (gmwCircuitFamilyCap 2 wIn wOut C) κ := by
  rw [advantage_compSim, advantage_maliciousGMW2CircuitFamilyOfBitOT_dummy_eq,
    ← advantage_compSim_dummy]
  exact advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_exact _ (dummyAdversary 2 _ _) hC _ κ z

/-- When both parties are honest or both are corrupted (`Cset = ∅` or `Cset = {0, 1}`), only the
committed-AND soundness term remains, without a call bound. -/
theorem advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le_of_iff (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R)
    {Cset : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset)
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
        (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
        (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A) Cset Z κ z ≤
      (mulExtCap (authGMW2MulCap (gmwCircuitFamilyCap 2 wIn wOut C)) κ : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [advantage_compSim, advantage_maliciousGMW2CircuitFamilyOfBitOT_dummy_eq,
    ← advantage_compSim_dummy]
  exact advantage_authGMW2WordProtocolOfBitOT_compSim_le_of_iff _ (dummyAdversary 2 _ _) hC _ κ z

/-- `maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C` is negligible for every circuit family of
polynomially bounded capacity `gmwCircuitFamilyCap 2 wIn wOut C` and every polynomially bounded call
schedule. No computability of `wIn` or `C` is assumed. -/
theorem negligible_maliciousGMW2CircuitFamilyOfBitOTErr {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap 2 wIn wOut C)) {q : ℕ → ℕ}
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C κ (q κ)) := by
  refine negligible_authGMW2OfBitOTTotalErr hcap ?_
  unfold ucAbsorbBound
  fun_prop

/-! ### Concrete and asymptotic emulation into the uncapped target -/

/-- Intermediate step toward `#1212` and `#5285` under the module's model boundary (synchronous
barrier, ideal `fot Bool` with inline authenticated channels, static corruption, pull-based word
ports, `SteadyAdversaryAdmissible` adversaries `#5293`, call bound at `Cset = {1}` and uncapped
target `#10521`; not unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]):
call-indexed `Computational.ConcreteWitness` pairing any eligible adversary `A` with
`compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A`. -/
theorem maliciousGMW2CircuitFamilyOfBitOT_concreteWitness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfBitOTSource control).Eligible control A) :
    Computational.ConcreteWitness (maliciousGMW2CircuitFamilyOfBitOTCallSource control)
      (maliciousGMWCircuitFamilyCallTarget 2 control)
      (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A) (fun _ q => q)
      (maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C) where
  eligible := ⟨isPPT_compSim_maliciousGMW2CircuitFamilySimOfBitOT C hwIn hC hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hE => (advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le_of_exact wIn wOut C A hE Z
        κ z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_maliciousGMW2CircuitFamilyOfBitOT_compSim_le wIn wOut C A Cset Z κ q z
        (hq z hz)

/-- Intermediate step toward `#1212` and `#5285` under the module's model boundary (synchronous
barrier, ideal `fot Bool` with inline authenticated channels, static corruption, pull-based word
ports, `SteadyAdversaryAdmissible` adversaries `#5293`, call bound at `Cset = {1}` and uncapped
target `#10521`; not unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]):
`maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C` concretely emulates
`fsfeCircuitFamily 2 wIn wOut C` with call-indexed error
`maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C`. -/
theorem maliciousGMW2CircuitFamilyOfBitOT_concreteEmulates_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (maliciousGMW2CircuitFamilyOfBitOTCallSource control)
      (maliciousGMWCircuitFamilyCallTarget 2 control)
      (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol (fun _ q => q)
      (maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C) :=
  fun _ hA =>
    ⟨_, maliciousGMW2CircuitFamilyOfBitOT_concreteWitness_of_syncBarrier C hwIn hC control hA⟩

/-- Intermediate step toward `#1212` and `#5285` under the module's model boundary (synchronous
barrier, ideal `fot Bool` with inline authenticated channels, static corruption, pull-based word
ports, `SteadyAdversaryAdmissible` adversaries `#5293`, polynomial call bound at `Cset = {1}` and
uncapped target `#10521`; not unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]):
asymptotic strict-PPT witness pairing any eligible adversary `A` with
`compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A` for every static corruption
set. -/
theorem maliciousGMW2CircuitFamilyOfBitOT_witness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfBitOTSource control).Eligible control A) :
    Computational.Witness (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilyOfBitOTSource control) (maliciousGMWCircuitFamilyTarget 2 Q R)
      (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A) := by
  have w := maliciousGMW2CircuitFamilyOfBitOT_concreteWitness_of_syncBarrier C hwIn hC control hA
  have hcap := polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hC
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => ?_⟩
  obtain hE | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (negligible_maliciousGMW2CircuitFamilyOfBitOTErr C hcap (.const 0))
      fun κ => w.bound κ 0 Cset Z draw (.inl hE)
  · exact negligible_of_le (negligible_maliciousGMW2CircuitFamilyOfBitOTErr C hcap (by fun_prop))
      fun κ => w.bound κ (pZ.eval κ) Cset Z draw (.inr fun z _ => hpZ κ z)

/-- Intermediate step toward `#1212` and `#5285` under the module's model boundary (synchronous
barrier, ideal `fot Bool` with inline authenticated channels, static corruption, pull-based word
ports, polynomial call bound at `Cset = {1}` and uncapped target `#10521`; not unrestricted
`Computational.Realizes` and not ITM UC [Canetti2020]): against `dummyAdversary`,
`maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C` itself is an asymptotic strict-PPT witness
for every static corruption set. -/
theorem maliciousGMW2CircuitFamilyOfBitOT_dummy_witness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfBitOTRealNetPort
      (maliciousGMW2CircuitFamilyOfBitOTSource maliciousGMW2CircuitFamilyOfBitOTRealNetPort)
      (maliciousGMWCircuitFamilyTarget 2 _ _)
      (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) :=
  have w := maliciousGMW2CircuitFamilyOfBitOT_witness_of_syncBarrier C hwIn hC _
    maliciousGMW2CircuitFamilyOfBitOTSource_eligible_dummy
  ⟨⟨maliciousGMW2CircuitFamilyDummySimOfBitOT_isPPT C hwIn hC, trivial⟩,
    fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ =>
      (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
        rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Intermediate step toward `#1212` and `#5285` under the module's model boundary (synchronous
barrier, ideal `fot Bool` with inline authenticated channels, static corruption, pull-based word
ports, `SteadyAdversaryAdmissible` adversaries `#5293`, polynomial call bound at `Cset = {1}` and
uncapped target `#10521`; not unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]):
for every uniform circuit family `C`, `maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C`
emulates `fsfeCircuitFamily 2 wIn wOut C` over bit OT alone for every static corruption set. -/
theorem maliciousGMW2CircuitFamilyOfBitOT_emulatesOn_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilyOfBitOTSource control) (maliciousGMWCircuitFamilyTarget 2 Q R)
      (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol :=
  fun _ hA => ⟨_, maliciousGMW2CircuitFamilyOfBitOT_witness_of_syncBarrier C hwIn hC control hA⟩

/-! ### Real-side execution cap -/

/-- For a strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and an environment with `HasPolyRequestCost`, the untruncated real
execution of `maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C` carries full
`Computational.ExecCap` (`#10521`). The ideal-side counterpart is
`execCap_fsfeCircuitFamily_of_cost`. -/
theorem execCap_maliciousGMW2CircuitFamilyProtocolOfBitOT_of_cost {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyOfBitOTRealNetPort control)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyOfBitOTRealNetPort control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) control Z) :
    Computational.ExecCap (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfBitOTCompNetPort
      control (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C) A Cset Z :=
  ⟨(hA.liftAdversary (party := sfeFamilyPartyPort 2)).replyCapOn_of_cost Cset Z hcost,
    ((maliciousGMW2CircuitFamilyProtocolOfBitOT_isPPT C hwIn hC).corruptRouter
      (WordPort.computable_partyIndex sfeFamilyInputPort)).replyCapOn_of_cost Cset _
        (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort 2)
          maliciousGMW2CircuitFamilyOfBitOTRealNetPort control hAcost Cset Z hcost)⟩

/-! ### Concrete and asymptotic emulation into the execution-capped target -/

/-- Intermediate step toward `#1212`, `#5285`, and `#10521` under the module's model boundary
(synchronous barrier, ideal `fot Bool` with inline authenticated channels, static corruption,
pull-based word ports, `SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost`
environments, call bound at `Cset = {1}`; neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]): call-indexed `Computational.ConcreteWitness`
into the execution-capped target, pairing any eligible adversary `A` with
`compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A`. -/
theorem maliciousGMW2CircuitFamilyOfBitOT_execCut_concreteWitness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfBitOTExecCutSource control).Eligible control A) :
    Computational.ConcreteWitness (maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource control)
      (maliciousGMWCircuitFamilyExecCutCallTarget 2 wIn wOut C control)
      (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A) (fun _ q => q)
      (maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C) :=
  have hS := isPPT_compSim_maliciousGMW2CircuitFamilySimOfBitOT C hwIn hC hA.2
  { eligible := ⟨hS, trivial⟩
    carry := fun _ _ Cset _ _ h => ⟨h.1.1, execCap_fsfeCircuitFamily_of_cost 2 C
      (polynomiallyBounded_gmwCircuitFamily_wOut 2 hC) hS Cset h.1.2⟩
    bound := fun κ q Cset Z draw h =>
      (maliciousGMW2CircuitFamilyOfBitOT_concreteWitness_of_syncBarrier C hwIn hC control hA).bound
        κ q Cset Z draw h.2 }

/-- Intermediate step toward `#1212`, `#5285`, and `#10521` under the module's model boundary
(synchronous barrier, ideal `fot Bool` with inline authenticated channels, static corruption,
pull-based word ports, `SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost`
environments, call bound at `Cset = {1}`; neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]):
`maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C` concretely emulates
`fsfeCircuitFamily 2 wIn wOut C` into the execution-capped target, with call-indexed error
`maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C`. -/
theorem maliciousGMW2CircuitFamilyOfBitOT_execCut_concreteEmulates_of_syncBarrier
    {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource control)
      (maliciousGMWCircuitFamilyExecCutCallTarget 2 wIn wOut C control)
      (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol (fun _ q => q)
      (maliciousGMW2CircuitFamilyOfBitOTErr wIn wOut C) :=
  fun _ hA =>
    ⟨_, maliciousGMW2CircuitFamilyOfBitOT_execCut_concreteWitness_of_syncBarrier C hwIn hC control
      hA⟩

/-- Intermediate step toward `#1212`, `#5285`, and `#10521` under the module's model boundary
(synchronous barrier, ideal `fot Bool` with inline authenticated channels, static corruption,
pull-based word ports, `SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost`
environments; neither `Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC
[Canetti2020]): `compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A` simulates every
eligible adversary `A` for every static corruption set and carries full `Computational.ExecCap` into
`maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C control`. The environment's request-cost bound
already bounds its external calls at `Cset = {1}`, so no separate call bound is needed. -/
theorem maliciousGMW2CircuitFamilyOfBitOT_execCut_witness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfBitOTExecCutSource control).Eligible control A) :
    Computational.Witness (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilyOfBitOTExecCutSource control)
      (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A) := by
  have w := maliciousGMW2CircuitFamilyOfBitOT_execCut_concreteWitness_of_syncBarrier C hwIn hC
    control hA
  refine ⟨w.eligible, fun Cset Z hZ => ⟨hZ.1, execCap_fsfeCircuitFamily_of_cost 2 C
    (polynomiallyBounded_gmwCircuitFamily_wOut 2 hC) w.eligible.1 Cset hZ.2⟩,
    fun Cset Z hZ draw hdraw => ?_⟩
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort 2)
      maliciousGMW2CircuitFamilyOfBitOTRealNetPort control hA.2.requestCostBounded Cset Z hZ.2)
    hdraw
  exact negligible_of_le (negligible_maliciousGMW2CircuitFamilyOfBitOTErr C
    (polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hC) hq)
      fun κ => w.bound κ (q κ) Cset Z draw ⟨hZ, .inr (hcalls κ)⟩

/-- Intermediate step toward `#1212`, `#5285`, and `#10521` under the module's model boundary
(synchronous barrier, ideal `fot Bool` with inline authenticated channels, static corruption,
pull-based word ports, `HasPolyRequestCost` environments; neither `Computational.BoundedEmulation`
nor `Computational.Realizes` nor ITM UC [Canetti2020]): against `dummyAdversary`,
`maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C` itself is an asymptotic strict-PPT witness
into the execution-capped target for every static corruption set. -/
theorem maliciousGMW2CircuitFamilyOfBitOT_execCut_dummy_witness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfBitOTRealNetPort
      (maliciousGMW2CircuitFamilyOfBitOTExecCutSource maliciousGMW2CircuitFamilyOfBitOTRealNetPort)
      (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C
        maliciousGMW2CircuitFamilyOfBitOTRealNetPort)
      (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) :=
  have hS := maliciousGMW2CircuitFamilyDummySimOfBitOT_isPPT C hwIn hC
  have w := maliciousGMW2CircuitFamilyOfBitOT_execCut_witness_of_syncBarrier C hwIn hC _
    maliciousGMW2CircuitFamilyOfBitOTSource_eligible_dummy
  ⟨⟨hS, trivial⟩, fun Cset _ hZ => ⟨hZ.1, execCap_fsfeCircuitFamily_of_cost 2 C
      (polynomiallyBounded_gmwCircuitFamily_wOut 2 hC) hS Cset hZ.2⟩, fun Cset Z hZ =>
    (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Intermediate step toward `#1212`, `#5285`, and `#10521` under the module's model boundary
(synchronous barrier, ideal `fot Bool` with inline authenticated channels, static corruption,
pull-based word ports, `SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost`
environments; neither `Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC
[Canetti2020]): for every uniform circuit family `C`,
`maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C` emulates `fsfeCircuitFamily 2 wIn wOut C`
over bit OT alone into the execution-capped target, for every static corruption set. -/
theorem maliciousGMW2CircuitFamilyOfBitOT_emulatesOn_execCut_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilyOfBitOTExecCutSource control)
      (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol :=
  fun _ hA =>
    ⟨_, maliciousGMW2CircuitFamilyOfBitOT_execCut_witness_of_syncBarrier C hwIn hC control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- Under the module's model boundary (synchronous barrier and ideal `fot Bool` `#1212`,
`SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost` environments `#10521`; not ITM
UC [Canetti2020]): one uniform closed strict-PPT machine in `(1^κ, z)` realizes the output law of
the untruncated ideal execution of `fsfeCircuitFamily 2 wIn wOut C` with
`compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A`. -/
theorem isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfBitOT_execCut {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfBitOTExecCutSource control).Eligible control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hZ : (maliciousGMW2CircuitFamilyOfBitOTExecCutSource control).Tests
      (sfeFamilyPartyPort 2) control A Cset Z) :
    IsPPT encBool (fun κ z => exec (fsfeCircuitFamily 2 wIn wOut C).toProtocol
      (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT wIn wOut C) A) Cset Z κ z) :=
  (maliciousGMW2CircuitFamilyOfBitOT_execCut_witness_of_syncBarrier C hwIn hC control
    hA).isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex sfeFamilyInputPort)
      (fsfeCircuitFamily_isPPT 2 C (ComputableInPolyTime.unary_to_binary.comp hwIn) hC).toProtocol
      hZ

/-- Under the module's model boundary (synchronous barrier and ideal `fot Bool` `#1212`,
`HasPolyRequestCost` environments `#10521`; not ITM UC [Canetti2020]): for every strict-PPT
`AdversaryRequestCostBounded` adversary `A` (not requiring `SteadyAdversaryAdmissible`), one uniform
closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated real execution of
`maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C` with `A`. -/
theorem isPPT_real_exec_maliciousGMW2CircuitFamilyOfBitOT_execCut {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyOfBitOTRealNetPort control)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyOfBitOTRealNetPort control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) control)
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) control Z) :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMW2CircuitFamilyProtocolOfBitOT wIn wOut C) A Cset Z κ z) :=
  have hcaps := execCap_maliciousGMW2CircuitFamilyProtocolOfBitOT_of_cost C hwIn hC hA hAcost Cset
    hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (maliciousGMW2CircuitFamilyProtocolOfBitOT_isPPT C hwIn hC) hA hZ Cset hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end

end
