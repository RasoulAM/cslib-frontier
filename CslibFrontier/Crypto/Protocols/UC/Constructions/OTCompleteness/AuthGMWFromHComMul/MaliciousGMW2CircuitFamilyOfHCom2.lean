/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2WordOfHCom2
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.SimPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Uniform circuit-family two-party malicious GMW over homomorphic commitments and string OT

Intermediate step toward `#1212`, `#5285`, and `#10521`. The uniform circuit-family malicious GMW
hybrid `maliciousGMWCircuitFamilyHybrid 2 wIn wOut C` calls an authenticated-GMW functionality at
the capacity schedule `gmwCircuitFamilyCap 2 wIn wOut C`. This module answers those calls by
`authGMW2WordProtocolOfHCom2`, whose ideal subroutines are the two-party homomorphic commitment
functionality `fHCom2Word` and the string oblivious transfer functionality `fMulOTWord`, and proves
that the composite `maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C` emulates secure evaluation
`fsfeCircuitFamily 2 wIn wOut C` of the `κ`-indexed Boolean circuit family `C`.

The outer step is exact (`eval_exec_maliciousGMWCircuitFamily_compSim_eq`), so the distinguishing
advantage equals that of `authGMW2WordProtocolOfHCom2` against `fAuthGMWWord 2` with the outer
hybrid absorbed into the environment. The straight-line simulator
`maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C` is fixed by `(wIn, wOut, C)` alone, before
the corruption set, environment, and sampler are chosen; general adversaries are handled by
`compSim`.

## Error

With `mcap = authGMW2MulCap (gmwCircuitFamilyCap 2 wIn wOut C)`, the error
`maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C κ` is the sum of two terms: the committed-AND term
`mulExtCap mcap κ * 2⁻¹ ^ κ` and the committed-multiplication term
`mcap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`.

* **No call or runtime bound.** The bound holds for arbitrary, possibly unbounded, adversaries and
  environments, at every static corruption set. (Over bit OT alone,
  `AuthGMWFromHComMul.MaliciousGMW2CircuitFamilyOfBitOT` needs a call bound at `Cset = {1}`.)
* **Equal corruption status.** For `Cset = ∅` and `Cset = {0, 1}` only the committed-AND term
  remains.
* **Positive error.** `mcap κ = 6 * gmwCircuitFamilyCap 2 wIn wOut C κ + 1 ≥ 1`, so the bound is
  never `0`.

## Uncapped and execution-capped targets

* **Uncapped.** `maliciousGMW2CircuitFamilyOfHCom2Source` places no condition on environments beyond
  strict PPT. Its target `maliciousGMWCircuitFamilyTarget` has no `Computational.ExecCap`
  (`#10521`).
* **Execution-capped.** `maliciousGMW2CircuitFamilyOfHCom2ExecCutSource` requires
  `HasPolyRequestCost` of the environment, a condition independent of the adversary, simulator,
  circuit family, and corruption set. The target `maliciousGMWCircuitFamilyExecCutTarget` requires
  full `Computational.ExecCap` on the ideal execution, supplied by
  `execCap_fsfeCircuitFamily_of_cost`; the real side is
  `execCap_maliciousGMW2CircuitFamilyProtocolOfHCom2_of_cost`.

## Model boundary

Every result is an intermediate step, neither unrestricted `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, single-session, static-corruption,
pull-based, uniform strict-PPT word-port UC model, with no computational hardness assumption. No
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

* **Synchronous barrier (`_of_syncBarrier`).** `authGMW2HybridWord` keeps a monolithic
  `AGMWNetQ.finalizeWire` activation that reads both honest parties' uncommunicated wire-command
  lists, and an `AGMWNetQ.abort` gated on the corruption set being nonempty. Emulation and witness
  theorems that inherit it carry the suffix `_of_syncBarrier`.
* **Ideal hybrids (`#1212`).** `fHCom2Word` and `fMulOTWord` remain ideal. Inside
  `hComMulWordProtocolOfHCom2`, `comAndHybridWord` keeps the authenticated proof-announcement check
  of `ComAndNetQ.sendChallenge`, and the challenge deliveries of both the committed-AND and
  committed-multiplication layers accept adversary-supplied bit lists.
* **Adversaries (`#5293`).** Emulation is restricted to `SteadyAdversaryAdmissible` adversaries,
  which include `dummyAdversary`. The pointwise bounds hold for arbitrary adversaries, and the
  real-side execution cap and both closed output laws need only strict PPT and
  `AdversaryRequestCostBounded`.
* **Uniformity (`#5285`).** The strict-PPT and emulation theorems need `wIn` computable from unary
  to unary and `κ ↦ (C κ).code` computable into `Boolean.encCode`, both in polynomial time. The
  pointwise bounds hold for every circuit family, and negligibility needs only polynomially bounded
  capacity.
* **Concrete index (`#11047`).** `maliciousGMW2CircuitFamilyOfHCom2RuntimeSource` bounds only the
  environment and sampler by a `Computational.RuntimeBudget`, with reply-cap floor `0`; the
  adversary and simulator enter through separate uniform strict-PPT certificates.
* **Auxiliary input.** `Computational.Close` quantifies over uniform strict-PPT auxiliary-input
  samplers rather than non-uniform advice.
* **Noncomputable ports.** The network ports and source profiles are `noncomputable` because
  `hComMulOfHCom2RealNetPort` is; the protocol and simulator are computable definitions.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyProtocolOfHCom2`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyDummySimOfHCom2`: the composed protocol over
  `(fHCom2Word, fMulOTWord)` and its straight-line simulator.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfHCom2Err`: statistical error.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfHCom2Source`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfHCom2RuntimeSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfHCom2ExecCutSource`: uncapped asymptotic,
  `Computational.RuntimeBudget`-indexed, and execution-capped source profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyProtocolOfHCom2_isPPT`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyDummySimOfHCom2_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMW2CircuitFamilySimOfHCom2`: uniform strict-PPT
  certificates.
* `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2CircuitFamilyOfHCom2_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2CircuitFamilyOfHCom2_compSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMW2CircuitFamilyOfHCom2_compSim_le_of_iff`,
  `Cslib.Crypto.Protocols.UC.negligible_maliciousGMW2CircuitFamilyOfHCom2Err`: pointwise bounds and
  negligibility.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfHCom2_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfHCom2_emulatesOn_of_syncBarrier`: concrete
  and asymptotic emulation into the uncapped target, for all four static corruption sets.
* `Cslib.Crypto.Protocols.UC.execCap_maliciousGMW2CircuitFamilyProtocolOfHCom2_of_cost`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2CircuitFamilyOfHCom2_emulatesOn_execCut_of_syncBarrier`:
  the real-side execution cap, and emulation into the execution-capped target.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfHCom2_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMW2CircuitFamilyOfHCom2_of_cost`: strict-PPT
  output laws of the untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and hybrid composition, adapted here to this library's word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface extended by `fHCom2Word`.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  and §23.5.7 (pp. 1043–1044, 1056): ideal SFE and 1-out-of-2 oblivious transfer specifications.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, and error bound -/

/-- Unrouted network queries of `maliciousGMW2CircuitFamilyProtocolOfHCom2`: the outer `Unit`
channel beside the routed network queries of `authGMW2WordProtocolOfHCom2`. -/
abbrev MaliciousGMW2CircuitFamilyOfHCom2NetQ : Type :=
  Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHCom2NetQ

/-- Unrouted network replies of `maliciousGMW2CircuitFamilyProtocolOfHCom2`. -/
abbrev MaliciousGMW2CircuitFamilyOfHCom2NetR : Type :=
  Unit ⊕ RoutedNetR AuthGMWOutput AuthGMW2OfHCom2NetR

/-- Unrouted network port of `maliciousGMW2CircuitFamilyProtocolOfHCom2`. -/
noncomputable abbrev maliciousGMW2CircuitFamilyOfHCom2CompNetPort :
    WordPort MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) authGMW2OfHCom2RealNetPort

/-- Statically routed real-world network port of `maliciousGMW2CircuitFamilyProtocolOfHCom2`,
independent of `κ` and of the circuit family. -/
noncomputable abbrev maliciousGMW2CircuitFamilyOfHCom2RealNetPort :
    WordPort (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfHCom2NetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfHCom2NetR) :=
  WordPort.sum (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHCom2CompNetPort

/-- Two-party malicious GMW for the circuit family `C` over ideal `fHCom2Word` and `fMulOTWord`:
`maliciousGMWCircuitFamilyHybrid 2 wIn wOut C` with its authenticated-GMW calls answered by
`authGMW2WordProtocolOfHCom2` at capacity `gmwCircuitFamilyCap 2 wIn wOut C`. -/
@[expose] def maliciousGMW2CircuitFamilyProtocolOfHCom2 (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) :
    Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR :=
  compose (maliciousGMWCircuitFamilyHybrid 2 wIn wOut C)
    (authGMW2WordProtocolOfHCom2 (gmwCircuitFamilyCap 2 wIn wOut C))

/-- Straight-line dummy-adversary simulator for `maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut
C` against `fsfeCircuitFamily 2 wIn wOut C`: the authenticated-GMW simulator
`authGMW2WordSimOfHCom2`, lifted past the outer network, runs on top of
`maliciousGMWCircuitFamilySim 2 wIn wOut C`. -/
@[expose] def maliciousGMW2CircuitFamilyDummySimOfHCom2 (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) :
    Adversary 2
      (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfHCom2NetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfHCom2NetR)
      (GMWCircuitFamilyIdealQ 2) (GMWCircuitFamilyIdealR 2) :=
  compSim (maliciousGMWCircuitFamilySim 2 wIn wOut C)
    (hybridSim (authGMW2WordSimOfHCom2 (gmwCircuitFamilyCap 2 wIn wOut C)))

/-- Statistical error of `maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C`: the error of
`authGMW2WordProtocolOfHCom2` at capacity `gmwCircuitFamilyCap 2 wIn wOut C`. -/
@[expose] noncomputable def maliciousGMW2CircuitFamilyOfHCom2Err (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) : ℕ → ℝ≥0 :=
  hComMulOfHCom2Err (authGMW2MulCap (gmwCircuitFamilyCap 2 wIn wOut C))

/-! ### Source profiles -/

/-- Real-world profile for `maliciousGMW2CircuitFamilyProtocolOfHCom2` over control port `control`:
adversaries are `SteadyAdversaryAdmissible` (`#5293`), and environments are unrestricted beyond
strict PPT. -/
@[expose] noncomputable def maliciousGMW2CircuitFamilyOfHCom2Source {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R where
  network := maliciousGMW2CircuitFamilyOfHCom2RealNetPort
  adversary := SteadyAdversaryAdmissible maliciousGMW2CircuitFamilyOfHCom2RealNetPort control
  tester _ _ _ := True

/-- `maliciousGMW2CircuitFamilyOfHCom2Source control` indexed by `Computational.RuntimeBudget`, with
reply-cap floor `0` (`#11047`). -/
@[expose] noncomputable def maliciousGMW2CircuitFamilyOfHCom2RuntimeSource {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) control
    (maliciousGMW2CircuitFamilyOfHCom2Source control) (fun _ => 0)

/-- `maliciousGMW2CircuitFamilyOfHCom2Source control` restricted to environments with
`HasPolyRequestCost` (`#10521`): the environment's total `WordInterface.requestCost` is at most a
polynomial-time computable unary function of `(1^κ, z)`, whatever replies it receives. The condition
mentions neither the adversary, simulator, circuit family, nor corruption set. -/
@[expose] noncomputable def maliciousGMW2CircuitFamilyOfHCom2ExecCutSource {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R :=
  { maliciousGMW2CircuitFamilyOfHCom2Source control with
    tester := fun _ _ Z => HasPolyRequestCost (sfeFamilyPartyPort 2) control Z }

/-- `dummyAdversary` is eligible for `maliciousGMW2CircuitFamilyOfHCom2Source` at the routed
real-network port. -/
theorem maliciousGMW2CircuitFamilyOfHCom2Source_eligible_dummy :
    (maliciousGMW2CircuitFamilyOfHCom2Source
      maliciousGMW2CircuitFamilyOfHCom2RealNetPort).Eligible
      maliciousGMW2CircuitFamilyOfHCom2RealNetPort (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 maliciousGMW2CircuitFamilyOfHCom2RealNetPort,
    steadyAdversaryAdmissible_dummy 2 maliciousGMW2CircuitFamilyOfHCom2RealNetPort⟩

/-! ### Uniform strict-PPT certificates -/

/-- For every circuit family `C` with `wIn` polynomial-time computable from unary to unary and
`κ ↦ (C κ).code` polynomial-time computable, `maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C`
is uniform strict PPT over `(sfeFamilyPartyPort 2, maliciousGMW2CircuitFamilyOfHCom2CompNetPort)`:
one machine runs in time polynomial in `κ` across the growing circuits `C κ` (`#5285`). -/
theorem maliciousGMW2CircuitFamilyProtocolOfHCom2_isPPT {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C).IsPPT
      (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHCom2CompNetPort :=
  maliciousGMWCircuitFamilyHybrid_isPPT_compose 2 C hwIn hC
    (authGMW2WordProtocolOfHCom2_isPPT (computableInPolyTime_gmwCircuitFamilyCap 2 hwIn hC))

/-- For every circuit family `C` with `wIn` and `κ ↦ (C κ).code` polynomial-time computable,
`maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C` is uniform strict PPT over
`(sfeFamilyIdealNetPort 2, maliciousGMW2CircuitFamilyOfHCom2RealNetPort)`. -/
theorem maliciousGMW2CircuitFamilyDummySimOfHCom2_isPPT {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C).IsPPT
      (sfeFamilyIdealNetPort 2) maliciousGMW2CircuitFamilyOfHCom2RealNetPort :=
  isPPT_compSim_maliciousGMWCircuitFamilySim 2 C hwIn hC _
    (Adversary.IsPPT.hybridSim (sfeFamilyPartyPort 2) (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMW2WordSimOfHCom2_isPPT (computableInPolyTime_gmwCircuitFamilyCap 2 hwIn hC)))

/-- Every `SteadyAdversaryAdmissible` adversary (`#5293`) attacking
`maliciousGMW2CircuitFamilyOfHCom2RealNetPort` compiles via
`maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C` to a uniform strict-PPT adversary against
`sfeFamilyIdealNetPort 2`. -/
theorem isPPT_compSim_maliciousGMW2CircuitFamilySimOfHCom2 {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R}
    (hA : SteadyAdversaryAdmissible maliciousGMW2CircuitFamilyOfHCom2RealNetPort control A) :
    (compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A).IsPPT
      (sfeFamilyIdealNetPort 2) control :=
  hA.isPPT_compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2_isPPT C hwIn hC)

/-! ### Pointwise statistical simulation bounds and negligibility -/

private theorem advantage_maliciousGMW2CircuitFamilyOfHCom2_dummy_eq (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfHCom2NetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfHCom2NetR))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C)
        (fsfeCircuitFamily 2 wIn wOut C).toProtocol
        (dummyAdversary 2 _ _) (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) Cset Z κ z =
      advantage (authGMW2WordProtocolOfHCom2 (gmwCircuitFamilyCap 2 wIn wOut C))
        (fAuthGMWWord 2 (gmwCircuitFamilyCap 2 wIn wOut C)).toProtocol (dummyAdversary 2 _ _)
        (authGMW2WordSimOfHCom2 (gmwCircuitFamilyCap 2 wIn wOut C)) Cset
        (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid 2 wIn wOut C) Z) κ z := by
  rw [advantage, advantage, maliciousGMW2CircuitFamilyProtocolOfHCom2, exec_compose_dummy,
    maliciousGMW2CircuitFamilyDummySimOfHCom2, ← eval_exec_maliciousGMWCircuitFamily_compSim_eq,
    maliciousGMWCircuitFamilyProtocol, eval_exec_compose_hybridSim]

/-- Pointwise distinguishing advantage at most `maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C κ`
between `maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C` with `dummyAdversary` and
`fsfeCircuitFamily 2 wIn wOut C` with `maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C`, for
every circuit family, static corruption set, environment, and auxiliary input. -/
theorem advantage_maliciousGMW2CircuitFamilyOfHCom2_dummy_le (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfHCom2NetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfHCom2NetR))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C)
        (fsfeCircuitFamily 2 wIn wOut C).toProtocol
        (dummyAdversary 2 _ _) (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) Cset Z κ z ≤
      maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C κ :=
  (advantage_maliciousGMW2CircuitFamilyOfHCom2_dummy_eq wIn wOut C Cset Z κ z).trans_le
    (advantage_authGMW2WordProtocolOfHCom2_dummy_le _ Cset _ κ z)

/-- Pointwise distinguishing advantage at most `maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C κ`
for an arbitrary, possibly unbounded, adversary `A` and the simulator
`compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A`. -/
theorem advantage_maliciousGMW2CircuitFamilyOfHCom2_compSim_le (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C)
        (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
        (compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A) Cset Z κ z ≤
      maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C κ := by
  rw [advantage_compSim]
  exact advantage_maliciousGMW2CircuitFamilyOfHCom2_dummy_le wIn wOut C Cset _ κ z

/-- When both parties are honest or both are corrupted (`Cset = ∅` or `Cset = {0, 1}`), only the
committed-AND soundness term remains. -/
theorem advantage_maliciousGMW2CircuitFamilyOfHCom2_compSim_le_of_iff (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R)
    {Cset : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset)
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C)
        (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
        (compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A) Cset Z κ z ≤
      (mulExtCap (authGMW2MulCap (gmwCircuitFamilyCap 2 wIn wOut C)) κ : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [advantage_compSim, advantage_maliciousGMW2CircuitFamilyOfHCom2_dummy_eq]
  exact advantage_authGMW2WordProtocolOfHCom2_dummy_le_of_iff _ hC _ κ z

/-- `maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C` is negligible for every circuit family of
polynomially bounded capacity `gmwCircuitFamilyCap 2 wIn wOut C`. No computability of `wIn` or `C`
is assumed. -/
theorem negligible_maliciousGMW2CircuitFamilyOfHCom2Err {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap 2 wIn wOut C)) :
    Negligible (maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C) :=
  negligible_hComMulOfHCom2Err (authGMW2MulCap_polynomiallyBounded hcap)

/-! ### Concrete and asymptotic emulation into the uncapped target -/

/-- Intermediate step toward `#1212` and `#5285` under the module's model boundary (synchronous
barrier, ideal `fHCom2Word` and `fMulOTWord`, static corruption, pull-based word ports,
`SteadyAdversaryAdmissible` adversaries `#5293`, uncapped target `#10521`; not unrestricted
`Computational.Realizes` and not ITM UC [Canetti2020]): `Computational.RuntimeBudget`-indexed
`Computational.ConcreteWitness` pairing any eligible adversary `A` with
`compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A`. The error does not depend on the
budget. -/
theorem maliciousGMW2CircuitFamilyOfHCom2_concreteWitness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfHCom2Source control).Eligible control A) :
    Computational.ConcreteWitness (maliciousGMW2CircuitFamilyOfHCom2RuntimeSource control)
      (maliciousGMWCircuitFamilyRuntimeTarget 2 control)
      (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A) (fun _ b => b)
      (fun κ _ => maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C κ) where
  eligible := ⟨isPPT_compSim_maliciousGMW2CircuitFamilySimOfHCom2 C hwIn hC hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    advantage_maliciousGMW2CircuitFamilyOfHCom2_compSim_le wIn wOut C A Cset Z κ z

/-- Intermediate step toward `#1212` and `#5285` under the module's model boundary (synchronous
barrier, ideal `fHCom2Word` and `fMulOTWord`, static corruption, pull-based word ports,
`SteadyAdversaryAdmissible` adversaries `#5293`, uncapped target `#10521`; not unrestricted
`Computational.Realizes` and not ITM UC [Canetti2020]):
`maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C` concretely emulates
`fsfeCircuitFamily 2 wIn wOut C` at every `Computational.RuntimeBudget`, with error
`maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C`. -/
theorem maliciousGMW2CircuitFamilyOfHCom2_concreteEmulates_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (maliciousGMW2CircuitFamilyOfHCom2RuntimeSource control)
      (maliciousGMWCircuitFamilyRuntimeTarget 2 control)
      (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol (fun _ b => b)
      (fun κ _ => maliciousGMW2CircuitFamilyOfHCom2Err wIn wOut C κ) :=
  fun _ hA =>
    ⟨_, maliciousGMW2CircuitFamilyOfHCom2_concreteWitness_of_syncBarrier C hwIn hC control hA⟩

/-- Intermediate step toward `#1212` and `#5285` under the module's model boundary (synchronous
barrier, ideal `fHCom2Word` and `fMulOTWord`, static corruption, pull-based word ports,
`SteadyAdversaryAdmissible` adversaries `#5293`, uncapped target `#10521`; not unrestricted
`Computational.Realizes` and not ITM UC [Canetti2020]): asymptotic strict-PPT witness pairing any
eligible adversary `A` with `compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A` for
every static corruption set. -/
theorem maliciousGMW2CircuitFamilyOfHCom2_witness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfHCom2Source control).Eligible control A) :
    Computational.Witness (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilyOfHCom2Source control) (maliciousGMWCircuitFamilyTarget 2 Q R)
      (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A) :=
  (maliciousGMW2CircuitFamilyOfHCom2_concreteWitness_of_syncBarrier C hwIn hC control
    hA).toWitness_runtime (.const 0) fun _ _ =>
      negligible_maliciousGMW2CircuitFamilyOfHCom2Err C
        (polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hC)

/-- Intermediate step toward `#1212` and `#5285` under the module's model boundary (synchronous
barrier, ideal `fHCom2Word` and `fMulOTWord`, static corruption, pull-based word ports, uncapped
target `#10521`; not unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]): against
`dummyAdversary`, `maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C` itself is an asymptotic
strict-PPT witness for every static corruption set. -/
theorem maliciousGMW2CircuitFamilyOfHCom2_dummy_witness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHCom2RealNetPort
      (maliciousGMW2CircuitFamilyOfHCom2Source maliciousGMW2CircuitFamilyOfHCom2RealNetPort)
      (maliciousGMWCircuitFamilyTarget 2 _ _)
      (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) where
  eligible := ⟨maliciousGMW2CircuitFamilyDummySimOfHCom2_isPPT C hwIn hC, trivial⟩
  carry _ _ h := h
  close Cset Z _ draw _ :=
    negligible_of_le (negligible_maliciousGMW2CircuitFamilyOfHCom2Err C
      (polynomiallyBounded_gmwCircuitFamilyCap 2 hwIn hC)) fun κ =>
        Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
          advantage_maliciousGMW2CircuitFamilyOfHCom2_dummy_le wIn wOut C Cset Z κ z

/-- Intermediate step toward `#1212` and `#5285` under the module's model boundary (synchronous
barrier, ideal `fHCom2Word` and `fMulOTWord`, static corruption, pull-based word ports,
`SteadyAdversaryAdmissible` adversaries `#5293`, uncapped target `#10521`; not unrestricted
`Computational.Realizes` and not ITM UC [Canetti2020]): for every uniform circuit family `C`,
`maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C` emulates `fsfeCircuitFamily 2 wIn wOut C`
for every static corruption set. -/
theorem maliciousGMW2CircuitFamilyOfHCom2_emulatesOn_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilyOfHCom2Source control) (maliciousGMWCircuitFamilyTarget 2 Q R)
      (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol :=
  fun _ hA => ⟨_, maliciousGMW2CircuitFamilyOfHCom2_witness_of_syncBarrier C hwIn hC control hA⟩

/-! ### Real-side execution cap -/

/-- For a strict-PPT `AdversaryRequestCostBounded` adversary `A` (not requiring
`SteadyAdversaryAdmissible`) and an environment with `HasPolyRequestCost`, the untruncated real
execution of `maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C` carries full
`Computational.ExecCap` (`#10521`). The ideal-side counterpart is
`execCap_fsfeCircuitFamily_of_cost`. -/
theorem execCap_maliciousGMW2CircuitFamilyProtocolOfHCom2_of_cost {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyOfHCom2RealNetPort control)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyOfHCom2RealNetPort control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) control Z) :
    Computational.ExecCap (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHCom2CompNetPort
      control (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C) A Cset Z :=
  ⟨(hA.liftAdversary (party := sfeFamilyPartyPort 2)).replyCapOn_of_cost Cset Z hcost,
    ((maliciousGMW2CircuitFamilyProtocolOfHCom2_isPPT C hwIn hC).corruptRouter
      (WordPort.computable_partyIndex sfeFamilyInputPort)).replyCapOn_of_cost Cset _
        (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort 2)
          maliciousGMW2CircuitFamilyOfHCom2RealNetPort control hAcost Cset Z hcost)⟩

/-! ### Emulation into the execution-capped target -/

/-- Intermediate step toward `#1212`, `#5285`, and `#10521` under the module's model boundary
(synchronous barrier, ideal `fHCom2Word` and `fMulOTWord`, static corruption, pull-based word ports,
`SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost` environments; neither
`Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC [Canetti2020]):
`compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A` simulates every eligible
adversary `A` for every static corruption set and carries full `Computational.ExecCap` into
`maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C control`. -/
theorem maliciousGMW2CircuitFamilyOfHCom2_execCut_witness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R}
    (hA : (maliciousGMW2CircuitFamilyOfHCom2ExecCutSource control).Eligible control A) :
    Computational.Witness (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilyOfHCom2ExecCutSource control)
      (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol A
      (compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A) :=
  have w := maliciousGMW2CircuitFamilyOfHCom2_witness_of_syncBarrier C hwIn hC control hA
  ⟨w.eligible, fun Cset _ hZ => ⟨hZ.1, execCap_fsfeCircuitFamily_of_cost 2 C
    (polynomiallyBounded_gmwCircuitFamily_wOut 2 hC) w.eligible.1 Cset hZ.2⟩,
    fun Cset Z hZ => w.close Cset Z ⟨hZ.1, trivial⟩⟩

/-- Intermediate step toward `#1212`, `#5285`, and `#10521` under the module's model boundary
(synchronous barrier, ideal `fHCom2Word` and `fMulOTWord`, static corruption, pull-based word ports,
`HasPolyRequestCost` environments; neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]): against `dummyAdversary`,
`maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C` itself is an asymptotic strict-PPT witness
into the execution-capped target for every static corruption set. -/
theorem maliciousGMW2CircuitFamilyOfHCom2_execCut_dummy_witness_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    Computational.Witness (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHCom2RealNetPort
      (maliciousGMW2CircuitFamilyOfHCom2ExecCutSource maliciousGMW2CircuitFamilyOfHCom2RealNetPort)
      (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C
        maliciousGMW2CircuitFamilyOfHCom2RealNetPort)
      (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) :=
  have w := maliciousGMW2CircuitFamilyOfHCom2_dummy_witness_of_syncBarrier C hwIn hC
  ⟨w.eligible, fun Cset _ hZ => ⟨hZ.1, execCap_fsfeCircuitFamily_of_cost 2 C
    (polynomiallyBounded_gmwCircuitFamily_wOut 2 hC) w.eligible.1 Cset hZ.2⟩,
    fun Cset Z hZ => w.close Cset Z ⟨hZ.1, trivial⟩⟩

/-- Intermediate step toward `#1212`, `#5285`, and `#10521` under the module's model boundary
(synchronous barrier, ideal `fHCom2Word` and `fMulOTWord`, static corruption, pull-based word ports,
`SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost` environments; neither
`Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC [Canetti2020]): for every
uniform circuit family `C`, `maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C` emulates
`fsfeCircuitFamily 2 wIn wOut C` into the execution-capped target, for every static corruption
set. -/
theorem maliciousGMW2CircuitFamilyOfHCom2_emulatesOn_execCut_of_syncBarrier {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfeFamilyPartyPort 2) control
      (maliciousGMW2CircuitFamilyOfHCom2ExecCutSource control)
      (maliciousGMWCircuitFamilyExecCutTarget 2 wIn wOut C control)
      (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C)
      (fsfeCircuitFamily 2 wIn wOut C).toProtocol :=
  fun _ hA =>
    ⟨_, maliciousGMW2CircuitFamilyOfHCom2_execCut_witness_of_syncBarrier C hwIn hC control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- Under the module's model boundary (ideal `fHCom2Word` and `fMulOTWord` `#1212`,
`HasPolyRequestCost` environments `#10521`; not ITM UC [Canetti2020]): for every strict-PPT
`AdversaryRequestCostBounded` adversary `A` (not requiring `SteadyAdversaryAdmissible`), one uniform
closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated ideal execution
of `fsfeCircuitFamily 2 wIn wOut C` with
`compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A`. This is a statement about the
closed execution, not a strict-PPT certificate for the composed simulator alone. -/
theorem isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfHCom2_of_cost {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyOfHCom2RealNetPort control)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyOfHCom2RealNetPort control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) control)
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) control Z) :
    IsPPT encBool (fun κ z => exec (fsfeCircuitFamily 2 wIn wOut C).toProtocol
      (compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 wIn wOut C) A) Cset Z κ z) := by
  have hS := maliciousGMW2CircuitFamilyDummySimOfHCom2_isPPT C hwIn hC
  have hcaps := execCap_fsfeCircuitFamily_of_cost 2 C
    (polynomiallyBounded_gmwCircuitFamily_wOut 2 hC) hS Cset
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort 2)
      maliciousGMW2CircuitFamilyOfHCom2RealNetPort control hAcost Cset Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (fsfeCircuitFamily_isPPT 2 C (ComputableInPolyTime.unary_to_binary.comp hwIn) hC).toProtocol
    hS (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := sfeFamilyPartyPort 2)).replyCapOn_of_cost Cset Z hcost))
    Cset hcaps.1 hcaps.2

/-- Under the module's model boundary (synchronous barrier, ideal `fHCom2Word` and `fMulOTWord`
`#1212`, `HasPolyRequestCost` environments `#10521`; not ITM UC [Canetti2020]): for every strict-PPT
`AdversaryRequestCostBounded` adversary `A` (not requiring `SteadyAdversaryAdmissible`), one uniform
closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated real execution of
`maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C` with `A`. -/
theorem isPPT_real_exec_maliciousGMW2CircuitFamilyOfHCom2_of_cost {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ) (2 * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R}
    (hA : A.IsPPT maliciousGMW2CircuitFamilyOfHCom2RealNetPort control)
    (hAcost : AdversaryRequestCostBounded maliciousGMW2CircuitFamilyOfHCom2RealNetPort control A)
    (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) control)
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) control Z) :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMW2CircuitFamilyProtocolOfHCom2 wIn wOut C) A Cset Z κ z) :=
  have hcaps := execCap_maliciousGMW2CircuitFamilyProtocolOfHCom2_of_cost C hwIn hC hA hAcost Cset
    hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
    (maliciousGMW2CircuitFamilyProtocolOfHCom2_isPPT C hwIn hC) hA hZ Cset hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
