/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Realize
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Explicit-Broadcast `n`-Party Malicious GMW over `(fMultiBCWord, fMultiHComWord, fHComMulWord)`

Intermediate step toward `#1212` (and `#10521`). The outer malicious-GMW hybrid
`maliciousGMWAuthHybrid n wIn wOut C` evaluates a fixed Boolean circuit `C` among `n` parties by
calling the authenticated-GMW functionality. This module answers those calls with the
explicit-broadcast authenticated-GMW protocol `authGMWWordProtocolOfBC n (gmwCap n wIn wOut C)`
(`AuthGMWMultiParty.AuthGMWWordOfBC`) and proves that the composite
`maliciousGMWWordProtocolOfBC n wIn wOut C` emulates
`fsfe (MPC.circuitFunctionality n wIn wOut C)`—both into the uncapped target
`maliciousGMWAuthTarget` and into the `Computational.Profile.execCut` target
`maliciousGMWAuthExecCutTarget`—with closed strict-PPT output laws for both untruncated executions.

All three authenticated-GMW broadcast message kinds (`syncChallenge`, `syncResponse`, `openReady`)
travel through the explicit slot-`0` `fMultiBCWord` subroutine rather than a globally shared
transcript `AuthGMWWordState.HybridState.pub`; slot `1` (`fMultiHComWord`) and tail slots `e + 2`
(pairwise `fHComMulWord`) remain ideal functionalities.

The straight-line simulator `maliciousGMWWordSimOfBC n wIn wOut C` lifts
`authGMWSimWordOfBC n (gmwCap n wIn wOut C)` past the outer network via `hybridSim` and runs it
beneath `maliciousGMWAuthSim n wIn wOut C`. It is fixed before and independently of the corruption
set `Cset`, the environment `Z`, and the auxiliary-input sampler `draw`.

## Statistical error and single-party exactness

Because the outer `maliciousGMWAuthProtocol`-to-`fsfe` step is exact
(`eval_exec_compSim_maliciousGMWAuthSim_hybridSim_eq`), composing the two layers adds no extra
error term:

* `advantage_maliciousGMWWordOfBC_dummy_le` and `advantage_maliciousGMWWordOfBC_compSim_le` inherit
  the exact pointwise bound of `advantage_authGMWWordOfBC_compSim_le`, namely
  `gmwCapVal n wIn wOut C * (Cset.card * (n - Cset.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`, for every
  `n : ℕ` (including `n = 0` and `n = 1`), every `z : List Bool`, and every (possibly unbounded)
  adversary `A` and environment `Z`, with no call bound.
* Whenever `Cset = ∅ ∨ Cset = Finset.univ`—and in particular for every `Cset : Finset (Fin 1)` at
  `n = 1`, where `authGMWSimWordOfBC 1` uses `AuthGMWBCRelay.peekSim` and
  `AuthGMWBCRelay.relayOne`—the pointwise bound vanishes and
  `eval_exec_maliciousGMWWordOfBC_eq_of_empty_or_univ` / `eval_exec_maliciousGMWWordOfBC_one_eq`
  give exact distributional equality between the real and ideal executions.
* The concrete `Computational.RuntimeBudget` theorems use the `Cset`-independent error
  `authGMWWordErr n (gmwCap n wIn wOut C) κ`, which vanishes identically at `n = 1` and is
  negligible for every fixed `(n, wIn, wOut, C)` without any capacity hypothesis (since
  `gmwCap n wIn wOut C` is constant in `κ`).

## Execution caps and closed strict-PPT output laws

`maliciousGMWWordOfBCExecCutSource` restricts environments to a polynomial-time computable unary
bound on total per-run `WordInterface.requestCost` over every reply sequence (stated inline so
`CslibFrontier.Crypto.Protocols.UC.PPT.Concrete` stays a `private import`), mentioning neither the
adversary, the simulator, the protocol, nor the corruption set:

* **Ideal `ExecCap`:** `fsfe` replies have constant bounded length at fixed `(n, wIn, wOut, C)`, so
  `execCap_fsfe_circuitFunctionality_of_cost` supplies ideal-side `Computational.ExecCap` for every
  strict-PPT simulator and request-cost-bounded environment.
* **Real `ExecCap` and closed `IsPPT` laws without steadiness:**
  `execCap_maliciousGMWWordProtocolOfBC_of_cost`, `isPPT_ideal_exec_maliciousGMWWordOfBC_of_cost`,
  and `isPPT_real_exec_maliciousGMWWordOfBC_of_cost` require only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded` on `A` (plus `Environment.IsPPT` for the two output laws) and the
  inline unary `WordInterface.requestCost` bound on `Z`—never `SteadyAdversaryAdmissible`. On the
  ideal side, `exec_compSim` absorbs `A` into `Z` via
  `Environment.IsPPT.absorbAdversary_of_reachable` and `hasPolyRequestCost_absorbAdversary`. Every
  `SteadyAdversaryAdmissible` adversary (including `dummyAdversary`) satisfies
  `AdversaryRequestCostBounded` via `SteadyAdversaryAdmissible.requestCostBounded`.

## Model boundary

Every result is an intermediate step toward `#1212`, not a registered textbook endpoint and neither
unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation`. The model is this
library's constant-party, fixed-circuit, single-session, static-corruption, pull-based, uniform
strict-PPT word-port UC model, with zero computational hardness assumptions. No equivalence with
interactive Turing machine UC [Canetti2020] is claimed.

* **Synchronous barriers remain (`#1212`).** The `_of_syncBarrier` suffix marks the stand-ins
  inherited from `authGMWHybridWordOfBC`: only the shared broadcast transcript
  `AuthGMWWordState.HybridState.pub` is replaced by slot-`0` `fMultiBCWord`.
  `AuthGMWNetQ.finalizeWire` still checks every honest party in one activation (branching directly
  on `i ∈ Cset` and implicitly relaying the input owner's `mpGMWPairLinIn` check) and updates all
  honest parties' `ready` flags at once via `AuthGMWWordState.HybridState.setReadyAll`;
  `AuthGMWNetQ.abort` remains a `Finset.Nonempty`-gated synchronous abort across all honest parties
  via `AuthGMWWordState.HybridState.setAbortAll` (a no-op when `Cset = ∅`), not derived from
  `fMultiBCWord`.
* **Hybrid model (`#1212`).** Slot `0`
  (`fMultiBCWord n (authGMWBCCap n (gmwCap n wIn wOut C)) multiBCBitMsgCap`), slot `1`
  (`fMultiHComWord n (authGMWMultiCap n (gmwCap n wIn wOut C))`), and tail slots `e + 2`
  (pairwise-embedded `fHComMulWord (authGMWPairCap (gmwCap n wIn wOut C))`) remain ideal
  functionalities. Replacing them with explicit-broadcast commitment / bit-OT / Dolev-Strong
  realizations is separate scope under `#1212`.
* **Fixed instance (`#5285`).** `(n, wIn, wOut, C)` and constant `gmwCap n wIn wOut C` are fixed
  outside `Protocol.IsPPT`, `Adversary.IsPPT`, and `IsPPT`, and the outer hybrid and simulator
  certificates use fixed-instance `IsOraclePPTOn.finite_cases` witnesses (`_of_fixedFinite`), so no
  running time uniform in `|C|` is claimed. Ports, profiles, strict-PPT certificates, execution
  caps, and output laws require `[NeZero n]` (at `n = 0`, no total party or broadcast backdoor port
  exists). The pointwise bounds and exact-boundary equalities hold for all `n : ℕ` (including
  `n = 0` and `n = 1`).
* **Adversaries (`#5293`).** `maliciousGMWWordOfBCSource` and `maliciousGMWWordOfBCExecCutSource`
  restrict general adversaries to `SteadyAdversaryAdmissible` so `compSim` preserves
  `Adversary.IsPPT` for target eligibility; `dummyAdversary` satisfies this restriction, and the
  dummy witnesses pair `dummyAdversary` directly with `maliciousGMWWordSimOfBC` without a
  `SteadyAdversaryAdmissible` premise. `execCap_maliciousGMWWordProtocolOfBC_of_cost` and both
  closed output laws drop `SteadyAdversaryAdmissible` in favor of `AdversaryRequestCostBounded`.
  The pointwise bounds hold for arbitrary (possibly unbounded) adversaries.
* **Environments and targets (`#10521`).** `maliciousGMWWordOfBCSource` imposes no tester predicate
  beyond strict PPT, targeting the uncapped `maliciousGMWAuthTarget`.
  `maliciousGMWWordOfBCExecCutSource` adds the unary `WordInterface.requestCost` bound over every
  reply sequence (not only reachable ones), targeting `maliciousGMWAuthExecCutTarget`.
  `Computational.RuntimeBudget` bounds only `(Z, draw)` with reply-cap floor `0`.
* **Computability and auxiliary input.** `maliciousGMWWordProtocolOfBC` and
  `maliciousGMWWordSimOfBC` are computable; the ports and profiles are `noncomputable` (inheriting
  from `authGMWBCRealNetPort`). `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice, while pointwise bounds hold for every
  `z : List Bool`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBCNetPort`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBCRealNetPort`: unrouted and statically routed
  network word ports for `maliciousGMWWordProtocolOfBC n wIn wOut C`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocolOfBC`: composed explicit-broadcast `n`-party
  malicious GMW word-state protocol over `(fMultiBCWord, fMultiHComWord, fHComMulWord)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordSimOfBC`: composed straight-line dummy-adversary
  simulator against `fsfe (MPC.circuitFunctionality n wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBCSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBCRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBCExecCutSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBCExecCutRuntimeSource`: asymptotic and
  `Computational.RuntimeBudget`-indexed uncapped and execution-capped source profiles (reusing
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthTarget` and
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthExecCutTarget` as targets).

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBCSource_eligible_dummy`: `dummyAdversary` is
  eligible for `maliciousGMWWordOfBCSource` (and `maliciousGMWWordOfBCExecCutSource`).
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocolOfBC_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordSimOfBC_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMWWordSimOfBC_of_fixedFinite`: fixed-instance
  uniform strict-PPT protocol and simulator certificates.
* `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWWordOfBC_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWWordOfBC_compSim_le`,
  `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMWWordOfBC_eq_of_empty_or_univ`,
  `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMWWordOfBC_one_eq`: pointwise distinguishing
  advantage bounds and exact zero-error equalities for `Cset = ∅`, `Cset = Finset.univ`, and all
  `n = 1` corruption sets.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBC_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBC_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBCDummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBCWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBC_emulatesOn_admissible_of_syncBarrier`: concrete
  `Computational.RuntimeBudget`-indexed and asymptotic emulation into `maliciousGMWAuthTarget`.
* `Cslib.Crypto.Protocols.UC.execCap_maliciousGMWWordProtocolOfBC_of_cost`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBC_execCut_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBC_execCut_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBC_execCut_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBC_execCut_admissible_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordOfBC_emulatesOn_execCut_admissible_of_syncBarrier`:
  real-side `Computational.ExecCap` and concrete/asymptotic emulation into
  `maliciousGMWAuthExecCutTarget`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_maliciousGMWWordOfBC_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_maliciousGMWWordOfBC_of_cost`: closed strict-PPT
  output laws of the untruncated ideal and real executions under `AdversaryRequestCostBounded`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22):
  static-corruption UC realization and hybrid composition, adapted here to this library's
  word-port framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3–7.5.4 treat malicious security via the GMW zero-knowledge
  compiler (this construction instead evaluates Boolean circuits on committed authenticated shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, and source profiles -/

/-- Unrouted network word port of `maliciousGMWWordProtocolOfBC n wIn wOut C` (`[NeZero n]`): the
trivial `Unit` network port of `maliciousGMWAuthHybrid` beside `authGMWBCRealNetPort n`. -/
noncomputable abbrev maliciousGMWWordOfBCNetPort (n : ℕ) [NeZero n] :
    WordPort (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWBCRealNetPort n)

/-- Statically routed real-world network word port of `maliciousGMWWordProtocolOfBC n wIn wOut C`
(`[NeZero n]`). -/
noncomputable abbrev maliciousGMWWordOfBCRealNetPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWBCRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWBCRealR n)) :=
  WordPort.sum (sfePartyPort n wIn wOut) (maliciousGMWWordOfBCNetPort n)

/-- Library construction (no cited definition): intermediate fixed-circuit (`C`), static-corruption
`n`-party malicious GMW word-state protocol over explicit slot-`0` `fMultiBCWord`, slot-`1`
`fMultiHComWord`, and pairwise `fHComMulWord` subroutines, composing
`maliciousGMWAuthHybrid n wIn wOut C` with `authGMWWordProtocolOfBC n (gmwCap n wIn wOut C)`.
Retains the synchronous `finalizeWire` and `Finset.Nonempty`-gated `abort` barriers of
`authGMWHybridWordOfBC` (`#1212`, `#5285`). -/
@[expose] def maliciousGMWWordProtocolOfBC (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Protocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) :=
  compose (maliciousGMWAuthHybrid n wIn wOut C)
    (authGMWWordProtocolOfBC n (gmwCap n wIn wOut C))

/-- Library construction (no cited definition): composed straight-line dummy-adversary simulator for
`maliciousGMWWordProtocolOfBC n wIn wOut C` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`. -/
@[expose] def maliciousGMWWordSimOfBC (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Adversary n
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWBCRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWBCRealR n))
      (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut) :=
  compSim (maliciousGMWAuthSim n wIn wOut C)
    (hybridSim (authGMWSimWordOfBC n (gmwCap n wIn wOut C)))

/-- Library construction (no cited definition): real-world computational UC profile for
`maliciousGMWWordProtocolOfBC n wIn wOut C` over control port `control`. Restricts adversaries to
`SteadyAdversaryAdmissible` (`#5293`) and imposes no tester predicate beyond strict PPT. -/
@[expose] noncomputable def maliciousGMWWordOfBCSource (n wIn wOut : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) Q R where
  network := maliciousGMWWordOfBCRealNetPort n wIn wOut
  adversary := SteadyAdversaryAdmissible (maliciousGMWWordOfBCRealNetPort n wIn wOut) control
  tester _ _ _ := True

/-- Concrete `Computational.RuntimeBudget`-indexed form of `maliciousGMWWordOfBCSource` with
reply-cap floor `0` (`#1212`, `#5293`, `#10521`). -/
@[expose] noncomputable def maliciousGMWWordOfBCRuntimeSource (n wIn wOut : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
    (maliciousGMWWordOfBCSource n wIn wOut control) (fun _ => 0)

/-- Library construction (no cited definition): `maliciousGMWWordOfBCSource n wIn wOut control`
restricted to environments whose total `WordInterface.requestCost` is bounded by a polynomial-time
computable unary function of `(1^κ, z)` over every reply sequence (`#10521`). The added condition
mentions neither the adversary, the simulator, the protocol, nor the corruption set. -/
@[expose] noncomputable def maliciousGMWWordOfBCExecCutSource (n wIn wOut : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) Q R :=
  { maliciousGMWWordOfBCSource n wIn wOut control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z)) }

/-- Concrete `Computational.RuntimeBudget`-indexed form of `maliciousGMWWordOfBCExecCutSource` with
reply-cap floor `0` (`#1212`, `#5293`, `#10521`). -/
@[expose] noncomputable def maliciousGMWWordOfBCExecCutRuntimeSource (n wIn wOut : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
    (maliciousGMWWordOfBCExecCutSource n wIn wOut control) (fun _ => 0)

/-- `dummyAdversary` is eligible for `maliciousGMWWordOfBCSource` (and definitionally for
`maliciousGMWWordOfBCExecCutSource`) over `maliciousGMWWordOfBCRealNetPort n wIn wOut`. -/
theorem maliciousGMWWordOfBCSource_eligible_dummy (n wIn wOut : ℕ) [NeZero n] :
    (maliciousGMWWordOfBCSource n wIn wOut (maliciousGMWWordOfBCRealNetPort n wIn wOut)).Eligible
      (maliciousGMWWordOfBCRealNetPort n wIn wOut) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n (maliciousGMWWordOfBCRealNetPort n wIn wOut),
    steadyAdversaryAdmissible_dummy n (maliciousGMWWordOfBCRealNetPort n wIn wOut)⟩

/-! ### Fixed-instance protocol and simulator strict-PPT certificates -/

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(n, wIn, wOut, |C|)` strict PPT across growing circuit families because
`(n, wIn, wOut, C)` and constant `gmwCap n wIn wOut C` are fixed outside `Protocol.IsPPT`; not ITM
UC [Canetti2020]): `maliciousGMWWordProtocolOfBC n wIn wOut C` satisfies `Protocol.IsPPT` over
`(sfePartyPort n wIn wOut, maliciousGMWWordOfBCNetPort n)` for every fixed `n ≥ 1`. -/
theorem maliciousGMWWordProtocolOfBC_isPPT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordProtocolOfBC n wIn wOut C).IsPPT
      (sfePartyPort n wIn wOut) (maliciousGMWWordOfBCNetPort n) :=
  maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite n wIn wOut C
    (authGMWWordProtocolOfBC_isPPT n (.const (gmwCapVal n wIn wOut C)))

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(n, wIn, wOut, |C|)` strict PPT across growing circuit families because
`(n, wIn, wOut, C)` and constant `gmwCap n wIn wOut C` are fixed outside `Adversary.IsPPT`; not ITM
UC [Canetti2020]): `maliciousGMWWordSimOfBC n wIn wOut C` satisfies `Adversary.IsPPT` over
`(gmwAuthIdealNetPort n wIn wOut, maliciousGMWWordOfBCRealNetPort n wIn wOut)` for every fixed
`n ≥ 1` (including `n = 1` via `AuthGMWBCRelay.peekSim` and `AuthGMWBCRelay.relayOne`). -/
theorem maliciousGMWWordSimOfBC_isPPT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordSimOfBC n wIn wOut C).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) (maliciousGMWWordOfBCRealNetPort n wIn wOut) :=
  isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite n wIn wOut C
    (maliciousGMWWordOfBCRealNetPort n wIn wOut)
    (Adversary.IsPPT.hybridSim (sfePartyPort n wIn wOut)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWSimWordOfBC_isPPT n (cap := gmwCap n wIn wOut C)
        (.const (gmwCapVal n wIn wOut C))))

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` / `#5293` (not ITM
UC [Canetti2020]): every `SteadyAdversaryAdmissible` adversary `A` over
`maliciousGMWWordOfBCRealNetPort n wIn wOut` compiles via `maliciousGMWWordSimOfBC n wIn wOut C` to
a uniform strict-PPT simulator against `gmwAuthIdealNetPort n wIn wOut`. -/
theorem isPPT_compSim_maliciousGMWWordSimOfBC_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) Q R}
    (hA : SteadyAdversaryAdmissible (maliciousGMWWordOfBCRealNetPort n wIn wOut) control A) :
    (compSim (maliciousGMWWordSimOfBC n wIn wOut C) A).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) control :=
  hA.isPPT_compSim (maliciousGMWWordSimOfBC_isPPT_of_fixedFinite n wIn wOut C)

/-! ### Pointwise statistical bounds and exact zero-error boundaries -/

/-- Intermediate `#1212` step (retains synchronous `finalizeWire` and `Finset.Nonempty`-gated
`abort` barriers over ideal explicit `fMultiBCWord`, `fMultiHComWord`, and pairwise `fHComMulWord`
hybrids; pull-based word-port model, not ITM UC [Canetti2020]): the dummy adversary's
distinguishing advantage between `maliciousGMWWordProtocolOfBC n wIn wOut C` and
`fsfe (MPC.circuitFunctionality n wIn wOut C)` with simulator
`maliciousGMWWordSimOfBC n wIn wOut C` is at most
`gmwCapVal n wIn wOut C * (Cset.card * (n - Cset.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`, for every
`n : ℕ` (including `n = 0` and `n = 1`), `wIn`, `wOut`, `C`, `Cset`, `Z`, `κ`, and `z`. -/
theorem advantage_maliciousGMWWordOfBC_dummy_le (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWBCRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWBCRealR n)))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfBC n wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (dummyAdversary n _ _) (maliciousGMWWordSimOfBC n wIn wOut C) Cset Z κ z ≤
      (gmwCapVal n wIn wOut C : ℝ≥0) *
        ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [advantage, maliciousGMWWordProtocolOfBC, exec_compose_dummy, maliciousGMWWordSimOfBC,
    eval_exec_compSim_maliciousGMWAuthSim_hybridSim_eq, ← advantage, ← advantage_compSim_dummy]
  exact advantage_authGMWWordOfBC_compSim_le n (gmwCap n wIn wOut C) _ Cset _ κ z

/-- Intermediate `#1212` step (same model boundary as `advantage_maliciousGMWWordOfBC_dummy_le`):
the pointwise distinguishing bound holds for every (possibly unbounded) adversary `A` paired with
`compSim (maliciousGMWWordSimOfBC n wIn wOut C) A`, with no call or runtime premise. -/
theorem advantage_maliciousGMWWordOfBC_compSim_le (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) Q R)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfBC n wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordSimOfBC n wIn wOut C) A) Cset Z κ z ≤
      (gmwCapVal n wIn wOut C : ℝ≥0) *
        ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [advantage_compSim]
  exact advantage_maliciousGMWWordOfBC_dummy_le n wIn wOut C Cset (absorbAdversary Cset A Z) κ z

/-- Exact zero-error boundary (`#1212`, same model boundary as
`advantage_maliciousGMWWordOfBC_compSim_le`): whenever `Cset = ∅` or `Cset = Finset.univ` (in
particular for every `n ≤ 1`), `maliciousGMWWordProtocolOfBC n wIn wOut C` under any adversary `A`
and `fsfe (MPC.circuitFunctionality n wIn wOut C)` under
`compSim (maliciousGMWWordSimOfBC n wIn wOut C) A` have identical execution distributions. -/
theorem eval_exec_maliciousGMWWordOfBC_eq_of_empty_or_univ (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) Q R)
    {Cset : Finset (Fin n)} (hC : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWWordProtocolOfBC n wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWWordSimOfBC n wIn wOut C) A) Cset Z κ z).eval := by
  have hle := advantage_maliciousGMWWordOfBC_compSim_le n wIn wOut C A Cset Z κ z
  have hzero : Cset.card * (n - Cset.card) = 0 := by
    rcases hC with rfl | rfl
    · simp
    · simp
  rw [hzero, zero_mul, Nat.cast_zero, mul_zero, zero_mul] at hle
  exact Game.advantage_eq_zero_iff.mp (le_antisymm hle zero_le)

/-- Single-party exactness (`#1212`, matching `AuthGMWWordOfBC`'s `AuthGMWBCRelay.peekSim` /
`AuthGMWBCRelay.relayOne` branch): at `n = 1`, `maliciousGMWWordProtocolOfBC 1 wIn wOut C` and
`fsfe (MPC.circuitFunctionality 1 wIn wOut C)` under
`compSim (maliciousGMWWordSimOfBC 1 wIn wOut C) A` induce the exact same execution distribution for
every static corruption set `Cset : Finset (Fin 1)`, adversary `A`, environment `Z`, `κ`, and `z`.
-/
theorem eval_exec_maliciousGMWWordOfBC_one_eq (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (1 * wIn) (1 * wOut)) {Q R : Type}
    (A : ExecAdversary 1 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ 1) (Unit ⊕ AuthGMWBCRealR 1) Q R)
    (Cset : Finset (Fin 1))
    (Z : Environment 1 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWWordProtocolOfBC 1 wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality 1 wIn wOut C)).toProtocol
        (compSim (maliciousGMWWordSimOfBC 1 wIn wOut C) A) Cset Z κ z).eval :=
  eval_exec_maliciousGMWWordOfBC_eq_of_empty_or_univ 1 wIn wOut C A
    (by
      rcases Cset.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact .inl rfl
      · exact .inr (Finset.eq_univ_iff_forall.mpr fun j => Subsingleton.elim i j ▸ hi))
    Z κ z

/-! ### Concrete `RuntimeBudget`-indexed and asymptotic emulation into `maliciousGMWAuthTarget` -/

/-- Synchronous-barrier step of `#1212` (ideal `(fMultiBCWord, fMultiHComWord, fHComMulWord)`
hybrids, fixed `(n, wIn, wOut, C)` `#5285`, `SteadyAdversaryAdmissible` `#5293`, uncapped target
`#10521`; not ITM UC [Canetti2020]): `Computational.RuntimeBudget`-indexed
`Computational.ConcreteWitness` pairing any eligible adversary `A` with
`compSim (maliciousGMWWordSimOfBC n wIn wOut C) A` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`, with identity budget map and statistical error
`authGMWWordErr n (gmwCap n wIn wOut C) κ`. -/
theorem maliciousGMWWordOfBC_concreteWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) Q R}
    (hA : (maliciousGMWWordOfBCSource n wIn wOut control).Eligible control A) :
    Computational.ConcreteWitness
      (maliciousGMWWordOfBCRuntimeSource n wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthTarget n wIn wOut Q R) (fun _ => 0))
      (maliciousGMWWordProtocolOfBC n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfBC n wIn wOut C) A)
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) where
  eligible := ⟨isPPT_compSim_maliciousGMWWordSimOfBC_of_fixedFinite n wIn wOut C hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_maliciousGMWWordOfBC_compSim_le n wIn wOut C A Cset Z κ z).trans
      (corruptErr_le_authGMWWordErr (gmwCap n wIn wOut C) Cset κ)

/-- Synchronous-barrier step of `#1212` (restrictions as in
`maliciousGMWWordOfBC_concreteWitness_of_syncBarrier`; not ITM UC [Canetti2020]):
`Computational.RuntimeBudget`-indexed concrete emulation of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` by `maliciousGMWWordProtocolOfBC n wIn wOut C` over
any control port `control`, with identity budget map and statistical error
`authGMWWordErr n (gmwCap n wIn wOut C) κ`. -/
theorem maliciousGMWWordOfBC_concreteEmulates_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMWWordOfBCRuntimeSource n wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthTarget n wIn wOut Q R) (fun _ => 0))
      (maliciousGMWWordProtocolOfBC n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) :=
  fun _ hA => ⟨_, maliciousGMWWordOfBC_concreteWitness_of_syncBarrier n wIn wOut C control hA⟩

/-- Synchronous-barrier step of `#1212` (ideal `(fMultiBCWord, fMultiHComWord, fHComMulWord)`
hybrids, fixed `(n, wIn, wOut, C)` `#5285`, uncapped target `#10521`; not ITM UC [Canetti2020]):
asymptotic uniform strict-PPT `Computational.Witness` pairing `dummyAdversary` directly with
`maliciousGMWWordSimOfBC n wIn wOut C` against `fsfe (MPC.circuitFunctionality n wIn wOut C)` for
every strict-PPT environment, uniform strict-PPT sampler, and static corruption set. No
`SteadyAdversaryAdmissible` premise is required. -/
theorem maliciousGMWWordOfBCDummyWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.Witness (sfePartyPort n wIn wOut) (maliciousGMWWordOfBCRealNetPort n wIn wOut)
      (maliciousGMWWordOfBCSource n wIn wOut (maliciousGMWWordOfBCRealNetPort n wIn wOut))
      (maliciousGMWAuthTarget n wIn wOut
        (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWBCRealQ n))
        (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWBCRealR n)))
      (maliciousGMWWordProtocolOfBC n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordSimOfBC n wIn wOut C) where
  eligible := ⟨maliciousGMWWordSimOfBC_isPPT_of_fixedFinite n wIn wOut C, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close Cset Z _ draw _ :=
    negligible_of_le (negligible_authGMWWordErr n (.const (gmwCapVal n wIn wOut C))) fun κ =>
      Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
        (advantage_maliciousGMWWordOfBC_dummy_le n wIn wOut C Cset Z κ z).trans
          (corruptErr_le_authGMWWordErr (gmwCap n wIn wOut C) Cset κ)

/-- Synchronous-barrier step of `#1212` (ideal `(fMultiBCWord, fMultiHComWord, fHComMulWord)`
hybrids, fixed `(n, wIn, wOut, C)` `#5285`, `SteadyAdversaryAdmissible` `#5293`, uncapped target
`#10521`; not ITM UC [Canetti2020]): asymptotic uniform strict-PPT `Computational.Witness` pairing
any eligible adversary `A` with `compSim (maliciousGMWWordSimOfBC n wIn wOut C) A` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)` over any control port `control`. -/
theorem maliciousGMWWordOfBCWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) Q R}
    (hA : (maliciousGMWWordOfBCSource n wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfBCSource n wIn wOut control) (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocolOfBC n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfBC n wIn wOut C) A) :=
  (maliciousGMWWordOfBC_concreteWitness_of_syncBarrier n wIn wOut C control hA).toWitness_runtime
    (.const 0) fun _ _ => negligible_authGMWWordErr n (.const (gmwCapVal n wIn wOut C))

/-- Synchronous-barrier step of `#1212` (ideal `(fMultiBCWord, fMultiHComWord, fHComMulWord)`
hybrids, fixed `(n, wIn, wOut, C)` `#5285`, `SteadyAdversaryAdmissible` `#5293`, uncapped target
`#10521`; neither unrestricted `Computational.Realizes` nor ITM UC [Canetti2020]): asymptotic
uniform strict-PPT `Computational.EmulatesOn` of `fsfe (MPC.circuitFunctionality n wIn wOut C)` by
`maliciousGMWWordProtocolOfBC n wIn wOut C` across all static corruption sets and every control
port `control`. -/
theorem maliciousGMWWordOfBC_emulatesOn_admissible_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfBCSource n wIn wOut control) (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocolOfBC n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  (maliciousGMWWordOfBC_concreteEmulates_of_syncBarrier n wIn wOut C control).toEmulatesOn_runtime
    (.const 0) fun _ _ => negligible_authGMWWordErr n (.const (gmwCapVal n wIn wOut C))

/-! ### Execution-capped (`Profile.execCut`) emulation and closed strict-PPT output laws -/

/-- For a strict-PPT, `AdversaryRequestCostBounded` adversary `A` and an environment of polynomially
bounded unary `WordInterface.requestCost`, the untruncated real execution of
`maliciousGMWWordProtocolOfBC n wIn wOut C` at fixed `(n, wIn, wOut, C)` carries the full
`Computational.ExecCap` (`#10521`, `#5285`). Neither `SteadyAdversaryAdmissible` nor
`Environment.IsPPT` is required. -/
theorem execCap_maliciousGMWWordProtocolOfBC_of_cost (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordOfBCRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMWWordOfBCRealNetPort n wIn wOut) control A) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (sfePartyPort n wIn wOut) (maliciousGMWWordOfBCNetPort n) control
      (maliciousGMWWordProtocolOfBC n wIn wOut C) A Cset Z :=
  execCap_sfeProtocol_of_cost n wIn wOut
    (maliciousGMWWordProtocolOfBC_isPPT_of_fixedFinite n wIn wOut C) hA hcostA Cset Z hcost

/-- Synchronous-barrier step of `#1212` / `#10521` (ideal
`(fMultiBCWord, fMultiHComWord, fHComMulWord)` hybrids, fixed `(n, wIn, wOut, C)` `#5285`,
`SteadyAdversaryAdmissible` `#5293`, request-cost-bounded environments; neither
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): `Computational.RuntimeBudget`-indexed
`Computational.ConcreteWitness` into the `Computational.Profile.execCut` target
`maliciousGMWAuthExecCutTarget`, with identity budget map and statistical error
`authGMWWordErr n (gmwCap n wIn wOut C) κ`. -/
theorem maliciousGMWWordOfBC_execCut_concreteWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) Q R}
    (hA : (maliciousGMWWordOfBCExecCutSource n wIn wOut control).Eligible control A) :
    Computational.ConcreteWitness
      (maliciousGMWWordOfBCExecCutRuntimeSource n wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthExecCutTarget n wIn wOut C control) (fun _ => 0))
      (maliciousGMWWordProtocolOfBC n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfBC n wIn wOut C) A)
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) where
  eligible := ⟨isPPT_compSim_maliciousGMWWordSimOfBC_of_fixedFinite n wIn wOut C hA.2, trivial⟩
  carry _ _ Cset Z _ h :=
    ⟨execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C
      (isPPT_compSim_maliciousGMWWordSimOfBC_of_fixedFinite n wIn wOut C hA.2) Cset Z h.1, h.2⟩
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_maliciousGMWWordOfBC_compSim_le n wIn wOut C A Cset Z κ z).trans
      (corruptErr_le_authGMWWordErr (gmwCap n wIn wOut C) Cset κ)

/-- Synchronous-barrier step of `#1212` / `#10521` (restrictions as in
`maliciousGMWWordOfBC_execCut_concreteWitness_of_syncBarrier`; not ITM UC [Canetti2020]):
`Computational.RuntimeBudget`-indexed concrete emulation into `maliciousGMWAuthExecCutTarget` over
any control port `control`, with statistical error `authGMWWordErr n (gmwCap n wIn wOut C) κ`. -/
theorem maliciousGMWWordOfBC_execCut_concreteEmulates_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMWWordOfBCExecCutRuntimeSource n wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthExecCutTarget n wIn wOut C control) (fun _ => 0))
      (maliciousGMWWordProtocolOfBC n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) :=
  fun _ hA =>
    ⟨_, maliciousGMWWordOfBC_execCut_concreteWitness_of_syncBarrier n wIn wOut C control hA⟩

/-- Synchronous-barrier step of `#1212` / `#10521` (ideal
`(fMultiBCWord, fMultiHComWord, fHComMulWord)` hybrids, fixed `(n, wIn, wOut, C)` `#5285`,
request-cost-bounded environments; neither `Computational.BoundedEmulation` nor ITM UC
[Canetti2020]): `maliciousGMWWordSimOfBC n wIn wOut C` simulates `dummyAdversary` directly for every
static corruption set and carries the full `Computational.ExecCap` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`. -/
theorem maliciousGMWWordOfBC_execCut_dummy_witness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.Witness (sfePartyPort n wIn wOut) (maliciousGMWWordOfBCRealNetPort n wIn wOut)
      (maliciousGMWWordOfBCExecCutSource n wIn wOut (maliciousGMWWordOfBCRealNetPort n wIn wOut))
      (maliciousGMWAuthExecCutTarget n wIn wOut C (maliciousGMWWordOfBCRealNetPort n wIn wOut))
      (maliciousGMWWordProtocolOfBC n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordSimOfBC n wIn wOut C) where
  eligible := ⟨maliciousGMWWordSimOfBC_isPPT_of_fixedFinite n wIn wOut C, trivial⟩
  carry Cset Z hZ := ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C
    (maliciousGMWWordSimOfBC_isPPT_of_fixedFinite n wIn wOut C) Cset Z hZ.2⟩
  close Cset Z hZ :=
    (maliciousGMWWordOfBCDummyWitness_of_syncBarrier n wIn wOut C).close Cset Z ⟨hZ.1, trivial⟩

/-- Synchronous-barrier step of `#1212` / `#10521` (restrictions as in
`maliciousGMWWordOfBC_execCut_concreteWitness_of_syncBarrier`; not ITM UC [Canetti2020]):
asymptotic `Computational.Witness` pairing any eligible adversary `A` with
`compSim (maliciousGMWWordSimOfBC n wIn wOut C) A` into `maliciousGMWAuthExecCutTarget`. -/
theorem maliciousGMWWordOfBC_execCut_admissible_witness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) Q R}
    (hA : (maliciousGMWWordOfBCExecCutSource n wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfBCExecCutSource n wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfBC n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfBC n wIn wOut C) A) :=
  (maliciousGMWWordOfBC_execCut_concreteWitness_of_syncBarrier n wIn wOut C control
    hA).toWitness_runtime (.const 0) fun _ _ =>
    negligible_authGMWWordErr n (.const (gmwCapVal n wIn wOut C))

/-- Synchronous-barrier step of `#1212` / `#10521` (ideal
`(fMultiBCWord, fMultiHComWord, fHComMulWord)` hybrids, fixed `(n, wIn, wOut, C)` `#5285`,
`SteadyAdversaryAdmissible` `#5293`, request-cost-bounded environments; neither
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): asymptotic uniform strict-PPT
`Computational.EmulatesOn` into `maliciousGMWAuthExecCutTarget` across all static corruption sets
and every control port `control`. -/
theorem maliciousGMWWordOfBC_emulatesOn_execCut_admissible_of_syncBarrier (n wIn wOut : ℕ)
    [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfBCExecCutSource n wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfBC n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  (maliciousGMWWordOfBC_execCut_concreteEmulates_of_syncBarrier n wIn wOut C
    control).toEmulatesOn_runtime (.const 0) fun _ _ =>
    negligible_authGMWWordErr n (.const (gmwCapVal n wIn wOut C))

/-- For a strict-PPT, `AdversaryRequestCostBounded` adversary `A` and a strict-PPT environment `Z`
of polynomially bounded unary `WordInterface.requestCost`, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated ideal execution of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` with
`compSim (maliciousGMWWordSimOfBC n wIn wOut C) A`, at fixed `(n, wIn, wOut, C)` (`#10521`,
`#5285`). `SteadyAdversaryAdmissible` is not required because `A` is absorbed into `Z` along
`exec_compSim`; in particular this covers every test accepted by
`maliciousGMWWordOfBCExecCutSource` via `SteadyAdversaryAdmissible.requestCostBounded`. -/
theorem isPPT_ideal_exec_maliciousGMWWordOfBC_of_cost (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordOfBCRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMWWordOfBCRealNetPort n wIn wOut) control A) (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : Z.IsPPT (sfePartyPort n wIn wOut) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (compSim (maliciousGMWWordSimOfBC n wIn wOut C) A) Cset Z κ z) := by
  have hS := maliciousGMWWordSimOfBC_isPPT_of_fixedFinite n wIn wOut C
  have hcaps := execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C hS Cset
    (absorbAdversary Cset A Z)
    (hasPolyRequestCost_absorbAdversary (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfBCRealNetPort n wIn wOut) control hcostA Cset Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (fsfe_circuitFunctionality_isPPT_of_fixedFinite n wIn wOut C).toProtocol hS
    (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := sfePartyPort n wIn wOut)).replyCapOn_of_cost Cset Z hcost))
    Cset hcaps.1 hcaps.2

/-- For a strict-PPT, `AdversaryRequestCostBounded` adversary `A` and a strict-PPT environment `Z`
of polynomially bounded unary `WordInterface.requestCost`, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated real execution of
`maliciousGMWWordProtocolOfBC n wIn wOut C` with `A`, at fixed `(n, wIn, wOut, C)` (`#10521`,
`#5285`). `SteadyAdversaryAdmissible` is not required, so this covers every test accepted by
`maliciousGMWWordOfBCExecCutSource` via `SteadyAdversaryAdmissible.requestCostBounded`. -/
theorem isPPT_real_exec_maliciousGMWWordOfBC_of_cost (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordOfBCRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMWWordOfBCRealNetPort n wIn wOut) control A) (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : Z.IsPPT (sfePartyPort n wIn wOut) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (maliciousGMWWordProtocolOfBC n wIn wOut C) A Cset Z κ z) :=
  have hcaps :=
    execCap_maliciousGMWWordProtocolOfBC_of_cost n wIn wOut C hA hcostA Cset Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (maliciousGMWWordProtocolOfBC_isPPT_of_fixedFinite n wIn wOut C) hA hZ Cset hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
