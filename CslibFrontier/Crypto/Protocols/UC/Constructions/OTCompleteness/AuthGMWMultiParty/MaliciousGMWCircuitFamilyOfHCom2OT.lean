/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfHCom2OT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.SimPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Uniform Circuit-Family `n`-Party Malicious GMW over `(fHCom2Word, fot Bool)`

Composes the uniform circuit-family `fAuthGMWWord`-hybrid protocol
`Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyHybrid` with
`Cslib.Crypto.Protocols.UC.authGMWWordProtocolOfHCom2OT` at the circuit-family capacity
`Cslib.Crypto.Protocols.UC.gmwCircuitFamilyCap`. The result realizes
`Cslib.Crypto.Protocols.UC.fsfeCircuitFamily` using only local ideal pairwise `fHCom2Word` and
`fot Bool` subroutines: no ideal `fAuthGMWWord`, `fMultiHComWord`, `fHComMulWord`, or `fMulOTWord`
remains.

Every result holds uniformly for a polynomial-time computable Boolean circuit family
`C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)` (from unary `κ` to
`Boolean.encCode`, with unary polynomial-time input width `wIn`), so the circuit, its input and
output widths, and the number of subroutine calls may all grow with `κ`.

## Call budgets

The string-OT step inside `authGMWWordProtocolOfHCom2OT` is exact unless some pair `i < j` has
`i ∉ Cset` and `j ∈ Cset`. Composition with the outer hybrid keeps `Cset`, so the same dichotomy
governs the bounds here:

* If `Cset` is downward closed (`∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset`), the error is
  `authGMWOfHCom2OTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ` with no bound on calls.
* Otherwise the error `maliciousGMWCircuitFamilyOfHCom2OTErr n wIn wOut C κ q` depends on the number
  `q` of calls of `absorbAdversary Cset A Z κ z`. Absorbing the outer hybrid, whose activations make
  at most `gmwCircuitFamilyCap n wIn wOut C κ + n * (wOut κ + 1)` calls, turns `q` into
  `maliciousGMWCircuitFamilyOfHCom2OTCalls n wIn wOut C κ q`.

As in `AuthGMWWordOfHCom2OT`, concrete emulation is therefore indexed by `q : ℕ` rather than by
`Computational.RuntimeBudget`, which does not bound the calls of an untruncated execution
(`#10521`).

## Execution caps

`maliciousGMWCircuitFamilyOfHCom2OTExecCutSource` conjoins `HasPolyRequestCost` with the tester of
`maliciousGMWCircuitFamilyOfHCom2OTSource`. The conjunction is not redundant:
`WordInterface.requestCost` charges words sent to a port but not private coins, while the string-OT
bound counts both. The request-cost bound alone gives the real-side `Computational.ExecCap` and
closed real execution for every strict-PPT `AdversaryRequestCostBounded` adversary, with neither
`SteadyAdversaryAdmissible` nor a call bound.

## Model boundary

Every result is an intermediate step toward `#1212`, not unrestricted `Computational.Realizes` or
`Computational.BoundedEmulation`, in this library's constant-party (`n ≥ 1`, `[NeZero n]`),
single-session, static-corruption, pull-based, uniform strict-PPT word-port UC model. No equivalence
with interactive Turing machine UC [Canetti2020] is claimed.

* **Synchronous barriers and implicit broadcast (`#1212`):** the `_of_syncBarrier` suffix marks the
  stand-ins inherited from `authGMWHybridWord` (`AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and
  the shared transcript `AuthGMWHybridState.pub`) and from `multiHComHybridWord` (implicit
  authenticated broadcast through `MultiHComHybridWordState.pub` and synchronous abort). The module
  docstring of `AuthGMWWordOfHCom2OT` lists them, together with the inline authenticated channels.
* **Local hybrid functionalities (`#1212`):** the pairwise `fHCom2Word` and `fot Bool` sessions are
  local ideal functionalities, not realizations of them.
* **Adversaries (`#5293`):** the source profiles require `SteadyAdversaryAdmissible`, which
  `dummyAdversary` satisfies. The pointwise bounds hold for all (possibly unbounded) adversaries.
* **Environments (`#10521`):** see the two sections above.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2OTRealNetPort`: routed real-world
  network word port.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyProtocolOfHCom2OT`: the composed protocol.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySimOfHCom2OT`: the composed straight-line
  simulator. It is a function of `(n, wIn, wOut, C)` only, chosen before the corruption set,
  environment, and auxiliary-input sampler.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2OTCalls`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2OTErr`: call count reaching the
  `fAuthGMWWord` realization, and the resulting statistical error.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2OTSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2OTCallSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyCallTarget`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2OTExecCutSource`: asymptotic,
  call-indexed, and execution-capped profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyProtocolOfHCom2OT_isPPT`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySimOfHCom2OT_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMWCircuitFamilySimOfHCom2OT`: uniform strict
  PPT of the protocol, the simulator, and its composition with admissible adversaries.
* `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWCircuitFamilyOfHCom2OT_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWCircuitFamilyOfHCom2OT_dummy_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWCircuitFamilyOfHCom2OT_compSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWCircuitFamilyOfHCom2OT_compSim_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.negligible_maliciousGMWCircuitFamilyOfHCom2OTErr`: pointwise advantage
  bounds and negligibility.
* `UC.maliciousGMWCircuitFamilyOfHCom2OT_dummy_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2OT_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2OT_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2OT_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilyOfHCom2OT_witness_of_syncBarrier`,
  `UC.maliciousGMWCircuitFamilyOfHCom2OT_emulatesOn_admissible_of_syncBarrier`: call-indexed and
  asymptotic emulation of `fsfeCircuitFamily`.
* `Cslib.Crypto.Protocols.UC.execCap_maliciousGMWCircuitFamilyProtocolOfHCom2OT_of_cost`,
  `UC.maliciousGMWCircuitFamilyOfHCom2OT_execCut_dummy_witness_of_syncBarrier`,
  `UC.maliciousGMWCircuitFamilyOfHCom2OT_execCut_admissible_witness_of_syncBarrier`,
  `UC.maliciousGMWCircuitFamilyOfHCom2OT_emulatesOn_execCut_admissible_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMWCircuitFamilyOfHCom2OT`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2OT`: execution caps,
  emulation into the `Computational.Profile.execCut` target, and strict-PPT output laws of both
  untruncated executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC composition and emulation.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]:
  multi-party Boolean-circuit evaluation over authenticated shares.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Sections 7.5.2.3–7.5.4: multi-party circuit evaluation and malicious security background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, composed protocol, simulator, error bound, and UC profiles -/

/-- Routed real-world network word port of `maliciousGMWCircuitFamilyProtocolOfHCom2OT`, pairing
`sfeFamilyPartyPort n` with the outer `Unit` hybrid channel and `authGMWOfHCom2OTRealNetPort n`. -/
noncomputable abbrev maliciousGMWCircuitFamilyOfHCom2OTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealR n)) :=
  WordPort.sum (sfeFamilyPartyPort n)
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfHCom2OTRealNetPort n))

/-- Library construction (no cited definition): uniform circuit-family `n`-party malicious GMW
protocol over local ideal pairwise `fHCom2Word` and `fot Bool`, composing
`maliciousGMWCircuitFamilyHybrid n wIn wOut C` with
`authGMWWordProtocolOfHCom2OT n (gmwCircuitFamilyCap n wIn wOut C)`. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyProtocolOfHCom2OT (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) :=
  compose (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
    (authGMWWordProtocolOfHCom2OT n (gmwCircuitFamilyCap n wIn wOut C))

/-- Library construction (no cited definition): straight-line dummy-adversary simulator for
`maliciousGMWCircuitFamilyProtocolOfHCom2OT` against `fsfeCircuitFamily`, layering
`maliciousGMWCircuitFamilySim` over `hybridSim` of `authGMWWordSimOfHCom2OT` at capacity
`gmwCircuitFamilyCap n wIn wOut C`. -/
@[expose] noncomputable def maliciousGMWCircuitFamilySimOfHCom2OT (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) :
    Adversary n
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealR n))
      (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n) :=
  compSim (maliciousGMWCircuitFamilySim n wIn wOut C)
    (hybridSim (authGMWWordSimOfHCom2OT n (gmwCircuitFamilyCap n wIn wOut C)))

/-- Upper bound on the calls reaching the `fAuthGMWWord` realization when `q` calls enter
`maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C`: `q` absorbed by the per-activation call
bound of `maliciousGMWCircuitFamilyHybrid`
(`isQueryBounded_maliciousGMWCircuitFamilyHybridHandle`). -/
@[expose] def maliciousGMWCircuitFamilyOfHCom2OTCalls (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (κ q : ℕ) : ℕ :=
  ucAbsorbBound q (gmwCircuitFamilyCap n wIn wOut C κ + n * (wOut κ + 1))

/-- Statistical error of `maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C` against
`fsfeCircuitFamily n wIn wOut C` when `q` calls enter the composition: the outer hybrid is exact, so
only `authGMWOfHCom2OTErr` at capacity `gmwCircuitFamilyCap n wIn wOut C` remains. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfHCom2OTErr (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (κ q : ℕ) : ℝ≥0 :=
  authGMWOfHCom2OTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
    (maliciousGMWCircuitFamilyOfHCom2OTCalls n wIn wOut C κ q)

/-- Library construction (no cited definition): asymptotic source profile of
`maliciousGMWCircuitFamilyProtocolOfHCom2OT` over control port `ctl`. Adversaries are
`SteadyAdversaryAdmissible` (`#5293`). Environments are unrestricted beyond strict PPT when `Cset`
is downward closed, and otherwise require a polynomial call bound on `absorbAdversary Cset A Z`
(`#10521`). -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfHCom2OTSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR where
  network := maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n
  adversary := SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n) ctl
  tester A Cset Z := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∃ pZ, (absorbAdversary Cset A Z).PolyBounded pZ

/-- `maliciousGMWCircuitFamilyOfHCom2OTSource n ctl` indexed by the call count `q : ℕ` of
`absorbAdversary Cset A Z` when `Cset` is not downward closed. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfHCom2OTCallSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR ℕ where
  adversary := (maliciousGMWCircuitFamilyOfHCom2OTSource n ctl).Eligible ctl
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- `maliciousGMWCircuitFamilyTarget n AdvQ AdvR` over control port `ctl`, with a trivial call index
`ℕ` and no `Computational.ExecCap` bound (`#10521`). -/
@[expose] def maliciousGMWCircuitFamilyCallTarget (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR ℕ where
  adversary := (maliciousGMWCircuitFamilyTarget n AdvQ AdvR).Eligible ctl
  tester _ _ _ _ _ _ := True

/-- Hardened source profile for the `Computational.Profile.execCut` target:
`maliciousGMWCircuitFamilyOfHCom2OTSource n ctl` with a polynomial-time bound on the total request
cost of the environment (`#10521`). -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfHCom2OTExecCutSource (n : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR :=
  (maliciousGMWCircuitFamilyOfHCom2OTSource n ctl).andTester fun _ _ Z =>
    HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z

/-- `dummyAdversary` is eligible in `maliciousGMWCircuitFamilyOfHCom2OTSource` over
`maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n`. -/
theorem maliciousGMWCircuitFamilyOfHCom2OTSource_eligible_dummy (n : ℕ) [NeZero n] :
    (maliciousGMWCircuitFamilyOfHCom2OTSource n
      (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n)).Eligible
      (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### Uniform strict PPT for the composed protocol and simulators -/

/-- `maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C` is uniform strict PPT for every fixed
`n ≥ 1`, unary polynomial-time `wIn`, and polynomial-time computable circuit family `C`. -/
theorem maliciousGMWCircuitFamilyProtocolOfHCom2OT_isPPT (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C).IsPPT (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfHCom2OTRealNetPort n)) :=
  maliciousGMWCircuitFamilyHybrid_isPPT_compose n C hwIn hC
    (authGMWWordProtocolOfHCom2OT_isPPT n (computableInPolyTime_gmwCircuitFamilyCap n hwIn hC))

/-- `maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C` is uniform strict PPT over
`sfeFamilyIdealNetPort n` and `maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n`. -/
theorem maliciousGMWCircuitFamilySimOfHCom2OT_isPPT (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C).IsPPT
      (sfeFamilyIdealNetPort n) (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n) :=
  have hcap := computableInPolyTime_gmwCircuitFamilyCap n hwIn hC
  isPPT_compSim_maliciousGMWCircuitFamilySim n C hwIn hC _
    ((authGMWWordSimOfHCom2OT_isPPT n hcap).hybridSim (sfeFamilyPartyPort n)
      (WordPort.ofDecoder Decoder.unit Decoder.unit))

/-- Every `SteadyAdversaryAdmissible` real-world adversary `A` compiles to the uniform strict-PPT
simulator `compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A` over
`sfeFamilyIdealNetPort n`. -/
theorem isPPT_compSim_maliciousGMWCircuitFamilySimOfHCom2OT (n : ℕ) [NeZero n]
    {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n) ctl A) :
    (compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A).IsPPT
      (sfeFamilyIdealNetPort n) ctl :=
  hA.isPPT_compSim (maliciousGMWCircuitFamilySimOfHCom2OT_isPPT n C hwIn hC)

/-! ### Statistical advantage bounds and negligibility -/

private theorem advantage_dummy_eq_absorbHybrid (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealR n)))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol
        (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) Cset Z κ z =
      advantage (authGMWWordProtocolOfHCom2OT n (gmwCircuitFamilyCap n wIn wOut C))
        (fAuthGMWWord n (gmwCircuitFamilyCap n wIn wOut C)).toProtocol
        (dummyAdversary n _ _)
        (compSim (authGMWWordSimOfHCom2OT n (gmwCircuitFamilyCap n wIn wOut C))
          (dummyAdversary n _ _))
        Cset (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid n wIn wOut C) Z) κ z := by
  rw [advantage_compSim_dummy, ← advantage_compose, advantage, advantage,
    maliciousGMWCircuitFamilySimOfHCom2OT, ← eval_exec_maliciousGMWCircuitFamily_compSim_eq]
  rfl

/-- Intermediate `#1212` step (for the synchronous-barrier and implicit-broadcast protocol described
in the module docstring; not ITM UC [Canetti2020]): for an environment `Z` making at most `q` calls,
the distinguishing advantage between `maliciousGMWCircuitFamilyProtocolOfHCom2OT` with
`dummyAdversary` and `fsfeCircuitFamily` with `maliciousGMWCircuitFamilySimOfHCom2OT` is at most
`maliciousGMWCircuitFamilyOfHCom2OTErr n wIn wOut C κ q`. -/
theorem advantage_maliciousGMWCircuitFamilyOfHCom2OT_dummy_le (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealR n)))
    (κ q : ℕ) (z : List Bool) (hq : OracleComp.IsQueryBounded (Z κ z) q) :
    advantage (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol
        (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) Cset Z κ z ≤
      maliciousGMWCircuitFamilyOfHCom2OTErr n wIn wOut C κ q := by
  have hρ : (maliciousGMWCircuitFamilyHybrid n wIn wOut C κ Cset).IsBounded
      (gmwCircuitFamilyCap n wIn wOut C κ + n * (wOut κ + 1)) :=
    ⟨.pure _ _, isQueryBounded_maliciousGMWCircuitFamilyHybridHandle n wIn wOut C κ⟩
  rw [advantage_dummy_eq_absorbHybrid]
  refine advantage_authGMWWordProtocolOfHCom2OT_compSim_le n _ (dummyAdversary n _ _) Cset _ κ _ z
    ?_
  rw [absorbAdversary_dummy]
  exact Machine.isQueryBounded_link (isBounded_routeCorrupt Cset (isBounded_hybridWrap hρ)) hq

/-- When `Cset` is downward closed, the string-OT error term vanishes and the bound of
`advantage_maliciousGMWCircuitFamilyOfHCom2OT_dummy_le` drops to `authGMWOfHCom2OTBaseErr` for every
(possibly unbounded) environment. -/
theorem advantage_maliciousGMWCircuitFamilyOfHCom2OT_dummy_le_of_exact (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) {Cset : Finset (Fin n)}
    (hCset : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealR n)))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol
        (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) Cset Z κ z ≤
      authGMWOfHCom2OTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ :=
  (advantage_dummy_eq_absorbHybrid n wIn wOut C Cset Z κ z).trans_le
    (advantage_authGMWWordProtocolOfHCom2OT_compSim_le_of_exact n _ (dummyAdversary n _ _) hCset _ κ
      z)

/-- `advantage_maliciousGMWCircuitFamilyOfHCom2OT_dummy_le` for an arbitrary, possibly unbounded,
adversary `A` and an environment `Z` that together make at most `q` calls, with simulator
`compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A`. -/
theorem advantage_maliciousGMWCircuitFamilyOfHCom2OT_compSim_le (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ q : ℕ) (z : List Bool)
    (hq : OracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A) Cset Z κ z ≤
      maliciousGMWCircuitFamilyOfHCom2OTErr n wIn wOut C κ q :=
  (advantage_compSim ..).trans_le
    (advantage_maliciousGMWCircuitFamilyOfHCom2OT_dummy_le n wIn wOut C Cset _ κ q z hq)

/-- `advantage_maliciousGMWCircuitFamilyOfHCom2OT_dummy_le_of_exact` for an arbitrary, possibly
unbounded, adversary `A` with simulator
`compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A`. -/
theorem advantage_maliciousGMWCircuitFamilyOfHCom2OT_compSim_le_of_exact (n : ℕ)
    (wIn wOut : ℕ → ℕ) (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A) Cset Z κ z ≤
      authGMWOfHCom2OTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ :=
  (advantage_compSim ..).trans_le
    (advantage_maliciousGMWCircuitFamilyOfHCom2OT_dummy_le_of_exact n wIn wOut C hCset _ κ z)

/-- `maliciousGMWCircuitFamilyOfHCom2OTErr n wIn wOut C κ (q κ)` is negligible whenever the wire
capacity and the call schedule `q` are polynomially bounded. -/
theorem negligible_maliciousGMWCircuitFamilyOfHCom2OTErr (n : ℕ) {wIn wOut q : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap n wIn wOut C))
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => maliciousGMWCircuitFamilyOfHCom2OTErr n wIn wOut C κ (q κ)) := by
  have hwOut : PolynomiallyBounded (fun κ => n * (wOut κ + 1)) :=
    (hcap.add (.const n)).mono_of_le fun κ => by
      dsimp only [gmwCircuitFamilyCap]
      rw [gmwCapVal_eq, Nat.mul_add, Nat.mul_one]
      omega
  refine negligible_authGMWOfHCom2OTErr n hcap ?_
  unfold maliciousGMWCircuitFamilyOfHCom2OTCalls ucAbsorbBound
  fun_prop

/-! ### Call-indexed and asymptotic emulation -/

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212`
(`SteadyAdversaryAdmissible` source `#5293`, call-bounded tester when `Cset` is not downward closed,
uncapped target `#10521`; not ITM UC [Canetti2020]): call-indexed `Computational.ConcreteWitness`
pairing every eligible adversary `A` with
`compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A` against `fsfeCircuitFamily`. -/
theorem maliciousGMWCircuitFamilyOfHCom2OT_concreteWitness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyOfHCom2OTSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyOfHCom2OTCallSource n ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A)
      (fun _ q => q) (maliciousGMWCircuitFamilyOfHCom2OTErr n wIn wOut C) where
  eligible := ⟨isPPT_compSim_maliciousGMWCircuitFamilySimOfHCom2OT n C hwIn hC hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hCset => (advantage_maliciousGMWCircuitFamilyOfHCom2OT_compSim_le_of_exact n wIn wOut C A
        hCset Z κ z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_maliciousGMWCircuitFamilyOfHCom2OT_compSim_le n wIn wOut C A Cset Z κ q z
        (hq z hz)

/-- `maliciousGMWCircuitFamilyOfHCom2OT_concreteWitness_of_syncBarrier` for `dummyAdversary`, with
`maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C` itself as the simulator. -/
theorem maliciousGMWCircuitFamilyOfHCom2OT_dummy_concreteWitness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyOfHCom2OTCallSource n
        (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n))
      (maliciousGMWCircuitFamilyCallTarget n (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n))
      (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C)
      (fun _ q => q) (maliciousGMWCircuitFamilyOfHCom2OTErr n wIn wOut C) where
  eligible := ⟨maliciousGMWCircuitFamilySimOfHCom2OT_isPPT n C hwIn hC, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hCset => (advantage_maliciousGMWCircuitFamilyOfHCom2OT_dummy_le_of_exact n wIn wOut C
        hCset Z κ z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_maliciousGMWCircuitFamilyOfHCom2OT_dummy_le n wIn wOut C Cset Z κ q z
        (by simpa only [absorbAdversary_dummy] using hq z hz)

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212`
(`SteadyAdversaryAdmissible` source `#5293`, call-bounded tester when `Cset` is not downward closed,
uncapped target `#10521`; not ITM UC [Canetti2020]): call-indexed `Computational.ConcreteEmulates`
of `fsfeCircuitFamily` over local ideal pairwise `fHCom2Word` and `fot Bool`, with adversary-uniform
error `maliciousGMWCircuitFamilyOfHCom2OTErr n wIn wOut C κ q`. -/
theorem maliciousGMWCircuitFamilyOfHCom2OT_concreteEmulates_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (maliciousGMWCircuitFamilyOfHCom2OTCallSource n ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (fun _ q => q) (maliciousGMWCircuitFamilyOfHCom2OTErr n wIn wOut C) :=
  fun _ hA => ⟨_, maliciousGMWCircuitFamilyOfHCom2OT_concreteWitness_of_syncBarrier n C hwIn hC ctl
    hA⟩

private theorem witness_of_concreteWitness (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (w : Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyOfHCom2OTCallSource n ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A S (fun _ q => q) (maliciousGMWCircuitFamilyOfHCom2OTErr n wIn wOut C)) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfHCom2OTSource n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol A S := by
  have hneg {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :=
    negligible_maliciousGMWCircuitFamilyOfHCom2OTErr n C
      (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC) hq
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => ?_⟩
  obtain hCset | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (hneg (.const 0)) fun κ => w.bound κ 0 Cset Z draw (.inl hCset)
  · exact negligible_of_le (hneg (q := fun κ => pZ.eval κ) (by fun_prop)) fun κ =>
      w.bound κ (pZ.eval κ) Cset Z draw (.inr fun z _ => hpZ κ z)

/-- Asymptotic counterpart of
`maliciousGMWCircuitFamilyOfHCom2OT_dummy_concreteWitness_of_syncBarrier`, with the same model
boundary: `maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C` is a `Computational.Witness` for
`dummyAdversary`. -/
theorem maliciousGMWCircuitFamilyOfHCom2OT_dummy_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n)
      (maliciousGMWCircuitFamilyOfHCom2OTSource n (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n))
      (maliciousGMWCircuitFamilyTarget n _ _)
      (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) :=
  witness_of_concreteWitness n hwIn hC
    (maliciousGMWCircuitFamilyOfHCom2OT_dummy_concreteWitness_of_syncBarrier n C hwIn hC)

/-- Asymptotic counterpart of `maliciousGMWCircuitFamilyOfHCom2OT_concreteWitness_of_syncBarrier`,
with the same model boundary. -/
theorem maliciousGMWCircuitFamilyOfHCom2OT_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyOfHCom2OTSource n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfHCom2OTSource n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A) :=
  witness_of_concreteWitness n hwIn hC
    (maliciousGMWCircuitFamilyOfHCom2OT_concreteWitness_of_syncBarrier n C hwIn hC ctl hA)

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212`
(`SteadyAdversaryAdmissible` source `#5293`, call-bounded tester when `Cset` is not downward closed,
uncapped target `#10521`; neither unrestricted `Computational.Realizes` nor ITM UC [Canetti2020]):
asymptotic uniform strict-PPT `Computational.EmulatesOn` of `fsfeCircuitFamily` directly over local
ideal pairwise `fHCom2Word` and `fot Bool`, for every fixed `n ≥ 1` and every uniform circuit family
`(hwIn, hC)`. -/
theorem maliciousGMWCircuitFamilyOfHCom2OT_emulatesOn_admissible_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfHCom2OTSource n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  fun _ hA => ⟨_, maliciousGMWCircuitFamilyOfHCom2OT_witness_of_syncBarrier n C hwIn hC ctl hA⟩

/-! ### Execution caps, `Profile.execCut` emulation, and closed execution PPT -/

/-- Real-side `Computational.ExecCap` of `maliciousGMWCircuitFamilyProtocolOfHCom2OT` for every
strict-PPT, `AdversaryRequestCostBounded` adversary `A` (`SteadyAdversaryAdmissible` is not needed)
and every `HasPolyRequestCost` environment `Z` (no call bound is needed). -/
theorem execCap_maliciousGMWCircuitFamilyProtocolOfHCom2OT_of_cost (n : ℕ) [NeZero n]
    {wIn wOut : ℕ → ℕ} (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR}
    (hA : A.IsPPT (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfHCom2OTRealNetPort n))
      ctl (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C) A Cset Z :=
  have hrouter := (maliciousGMWCircuitFamilyProtocolOfHCom2OT_isPPT n C hwIn hC).corruptRouter
    (WordPort.computable_partyIndex sfeFamilyInputPort)
  ⟨hA.liftAdversary.replyCapOn_of_cost Cset Z hZ, hrouter.replyCapOn_of_cost Cset _
    (hasPolyRequestCost_absorbAdversary _ _ _ hcostA Cset Z hZ)⟩

private theorem execCut_of_witness (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (w : Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfHCom2OTSource n ctl) (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol A S) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfHCom2OTExecCutSource n ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol A S where
  eligible := w.eligible
  carry Cset _ hZ := ⟨hZ.1, execCap_fsfeCircuitFamily_of_cost n C
    (polynomiallyBounded_gmwCircuitFamily_wOut n hC) w.eligible.1 Cset hZ.2.2⟩
  close Cset Z hZ := w.close Cset Z ⟨hZ.1, hZ.2.1⟩

/-- `maliciousGMWCircuitFamilyOfHCom2OT_dummy_witness_of_syncBarrier` into the
`Computational.Profile.execCut` target, for environments with a polynomial-time request-cost bound
(`#10521`). -/
theorem maliciousGMWCircuitFamilyOfHCom2OT_execCut_dummy_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n)
      (maliciousGMWCircuitFamilyOfHCom2OTExecCutSource n
        (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n))
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C
        (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n))
      (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) :=
  execCut_of_witness n hC
    (maliciousGMWCircuitFamilyOfHCom2OT_dummy_witness_of_syncBarrier n C hwIn hC)

/-- `maliciousGMWCircuitFamilyOfHCom2OT_witness_of_syncBarrier` into the
`Computational.Profile.execCut` target, for environments with a polynomial-time request-cost bound
(`#10521`). -/
theorem maliciousGMWCircuitFamilyOfHCom2OT_execCut_admissible_witness_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR}
    (hA : (maliciousGMWCircuitFamilyOfHCom2OTExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfHCom2OTExecCutSource n ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A) :=
  execCut_of_witness n hC
    (maliciousGMWCircuitFamilyOfHCom2OT_witness_of_syncBarrier n C hwIn hC ctl hA)

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212`
(`SteadyAdversaryAdmissible` source `#5293`; environments with a polynomial-time request-cost bound
and, when `Cset` is not downward closed, a polynomial call bound; neither
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): `Computational.EmulatesOn` of
`fsfeCircuitFamily` over local ideal pairwise `fHCom2Word` and `fot Bool` into
`maliciousGMWCircuitFamilyExecCutTarget`, whose tests require the untruncated ideal execution to
stay within `Computational.ExecCap` (`#10521`). -/
theorem maliciousGMWCircuitFamilyOfHCom2OT_emulatesOn_execCut_admissible_of_syncBarrier
    (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfHCom2OTExecCutSource n ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  fun _ hA => ⟨_, maliciousGMWCircuitFamilyOfHCom2OT_execCut_admissible_witness_of_syncBarrier n C
    hwIn hC ctl hA⟩

/-- The untruncated ideal execution of `fsfeCircuitFamily` with
`compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A` has a uniform strict-PPT output law
for every `SteadyAdversaryAdmissible` adversary `A` (`#5293`) and every strict-PPT
`HasPolyRequestCost` environment `Z` (`#10521`). No call bound is needed. -/
theorem isPPT_ideal_exec_maliciousGMWCircuitFamilyOfHCom2OT (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fsfeCircuitFamily n wIn wOut C).toProtocol
      (compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A) Cset Z κ z) :=
  have hS := isPPT_compSim_maliciousGMWCircuitFamilySimOfHCom2OT n C hwIn hC hA
  have hcaps := execCap_fsfeCircuitFamily_of_cost n C
    (polynomiallyBounded_gmwCircuitFamily_wOut n hC) hS Cset hcostZ
  isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (fsfeCircuitFamily_isPPT n C (ComputableInPolyTime.unary_to_binary.comp hwIn) hC).toProtocol
    hS hZ Cset hcaps.1 hcaps.2

/-- The untruncated real execution of `maliciousGMWCircuitFamilyProtocolOfHCom2OT` has a uniform
strict-PPT output law for every strict-PPT `AdversaryRequestCostBounded` adversary `A`
(`SteadyAdversaryAdmissible` is not needed, `#5293`) and every strict-PPT `HasPolyRequestCost`
environment `Z` (`#10521`). No call bound is needed. -/
theorem isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2OT (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR}
    (hA : A.IsPPT (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C) A Cset Z κ z) :=
  have hcaps := execCap_maliciousGMWCircuitFamilyProtocolOfHCom2OT_of_cost n C hwIn hC hA hcostA
    Cset hcostZ
  isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (maliciousGMWCircuitFamilyProtocolOfHCom2OT_isPPT n C hwIn hC) hA hZ Cset hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
