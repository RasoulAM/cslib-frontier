/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBCBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Compose
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Uniform Circuit-Family `n`-Party Malicious GMW over Explicit Broadcast and Bit OT

Intermediate step toward `#1212`, `#5285`, and `#10521` (original library composition, not a
registered textbook endpoint; falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, a point-to-point-channel realization, and interactive Turing
machine UC [Canetti2020]; `#1212`, `#5285`, `#5293`, and `#10521` remain open).

This module composes the uniform circuit-family `fAuthGMWWord`-hybrid protocol
`maliciousGMWCircuitFamilyHybrid` with `authGMWWordProtocolOfBCBitOT` at the circuit-family wire
capacity `gmwCircuitFamilyCap`, reusing the shared builders of `MaliciousGMW.CircuitFamily.Compose`.
The resulting computable protocol `maliciousGMWCircuitFamilyProtocolOfBCBitOT` emulates
`fsfeCircuitFamily` for every static corruption set, with no corruption threshold, using only two
separate local instances of explicit ideal broadcast `fMultiBCWord` and local bidirectional
1-out-of-2 bit OT `fot Bool` as ideal subroutines. No `fAuthGMWWord`, no shared broadcast transcript
(`AuthGMWWordState.HybridState.pub` or `MultiHComHybridWordState.pub`), and no `fMultiHComWord`,
`fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or `fMulOTWord` remains.

Every strict-PPT, execution-cap, output-law, and emulation theorem holds uniformly for a
polynomial-time computable Boolean circuit family
`C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)` (from unary `κ` to
`Boolean.encCode`, with unary-to-unary polynomial-time input width `wIn`), so the circuit, its
input and output widths, and the subroutine wire capacities may all grow with `κ`. The
unary-to-unary capacity premise of `authGMWWordProtocolOfBCBitOT_isPPT` and
`authGMWWordSimOfBCBitOT_isPPT` is discharged by `computableInPolyTime_gmwCircuitFamilyCap_unary`,
with no separate premise on `wOut` or `gmwCircuitFamilyCap`.

## Statistical error, external-call budgets, and boundary cases

Because the outer `maliciousGMWCircuitFamilyHybrid` step to `fsfeCircuitFamily` is exact
(`advantage_maliciousGMWCircuitFamilyCompose_dummy_eq`), composition adds no extra error term. This
module reuses `authGMWOfBCBitOTErr`, `negligible_authGMWOfBCBitOTErr`,
`maliciousGMWCircuitFamilyComposeCalls`, and
`polynomiallyBounded_maliciousGMWCircuitFamilyComposeCalls` directly with no redundant error-alias
definition or negligibility wrapper:

* **General corruption sets (threshold-free).** For every static corruption set `Cset` (including
  dishonest majorities), when `absorbAdversary Cset A Z κ z` makes at most `q` external calls
  (`ProbOracleComp.IsQueryBounded`, private coins uncharged), coin fixing
  (`exists_isQueryBounded_env_advantage_le`) yields a deterministic-coin program with at most `q`
  total calls (`OracleComp.IsQueryBounded`). Absorbing the outer hybrid via
  `isQueryBounded_absorbHybrid_maliciousGMWCircuitFamilyHybrid` produces at most
  `maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q` calls entering
  `authGMWWordProtocolOfBCBitOT`, giving the bound `authGMWOfBCBitOTErr` at capacity
  `gmwCircuitFamilyCap n wIn wOut C` and that absorbed call count.
* **Downward-closed corruption sets.** When `∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset`, the
  string-OT error vanishes and the call-independent bound
  `authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ` holds for arbitrary (possibly
  unbounded) adversaries and environments.
* **Empty and full corruption sets.** When `Cset = ∅ ∨ Cset = Finset.univ`, no call bound is needed:
  only `pairCount n` copies of the committed-AND soundness term
  `mulExtCap (authGMWPairCap (gmwCircuitFamilyCap n wIn wOut C)) κ * 2⁻¹ ^ κ` remain. For `n ≥ 2`,
  exact simulation is not claimed at `Cset = ∅` or `Cset = Finset.univ`.
* **At most one party (`n ≤ 1`).** For `n = 0` and `n = 1` (where `pairCount n = 0`), simulation is
  exact (`ProbComp.eval` equality) for every corruption set, arbitrary circuit family, adversary,
  environment, `κ`, and `z` (even though `authGMWOfBitOTBaseErr 1` stays strictly positive whenever
  `gmwCircuitFamilyCap` is positive).

Concrete emulation is indexed by the external-call count `q : ℕ` (`ProbOracleComp.IsQueryBounded`,
reusing `maliciousGMWCircuitFamilyCallTarget` and `maliciousGMWCircuitFamilyExecCutCallTarget`)
rather than `Computational.RuntimeBudget`, because `Computational.RuntimeBudget` does not bound
untruncated calls at non-downward-closed corruption sets (`#10521`).

## Execution caps and removal of the call bound

`maliciousGMWCircuitFamilyOfBCBitOTExecCutSource` instantiates
`maliciousGMWCircuitFamilySteadyExecCutSource` at `authGMWOfBCBitOTRealNetPort n`, so its tester is
solely `HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z` (with no `z`-uniform polynomial call bound,
and independent of the adversary, corruption set, circuit family, protocol, and simulator).
`maliciousGMWCircuitFamilyOfBCBitOTExecCutCallSource` restricts
`maliciousGMWCircuitFamilyOfBCBitOTCallSource` to those tests for concrete emulation into
`maliciousGMWCircuitFamilyExecCutCallTarget`. Against any uniform strict-PPT auxiliary-input
sampler, `hasPolyRequestCost_absorbAdversary` and `exists_polynomiallyBounded_calls_of_requestCost`
yield a polynomially bounded external-call schedule over the sampler's support, discharging the
execution-capped concrete witness bound directly; `maliciousGMWCircuitFamily_execCut_of_witness`
lifts the resulting witness into `maliciousGMWCircuitFamilyExecCutTarget`. At non-downward-closed
corruption sets, `maliciousGMWCircuitFamilyOfBCBitOTSource` and
`maliciousGMWCircuitFamilyOfBCBitOTExecCutSource` are incomparable: the former admits reply-feedback
environments with polynomially many external calls, while the latter admits strict-PPT environments
whose call count grows polynomially with `z.length`.

Real-side `Computational.ExecCap` (`execCap_maliciousGMWCircuitFamilyProtocolOfBCBitOT_of_cost`) and
both untruncated closed strict-PPT output laws
(`isPPT_ideal_exec_maliciousGMWCircuitFamilyOfBCBitOT_of_cost` and
`isPPT_real_exec_maliciousGMWCircuitFamilyOfBCBitOT_of_cost`) delegate to
`execCap_sfeFamily_of_cost`, `isPPT_ideal_exec_fsfeCircuitFamily_compSim_of_cost`, and
`isPPT_real_exec_sfeFamily_of_cost`. They hold for every static corruption set (with no call bound),
requiring only `Adversary.IsPPT` and `AdversaryRequestCostBounded` on the adversary (not
`SteadyAdversaryAdmissible`); the real-side cap also omits `Environment.IsPPT`. Ideal-side
`Computational.ExecCap` reuses `execCap_fsfeCircuitFamily_of_cost` directly.

## Model boundary

Every result holds in this library's constant-party, single-session, static-corruption, pull-based,
monolithic-state, uniform strict-PPT word-port UC model, with zero computational hardness
assumptions. Neither `Computational.Realizes`, nor `Computational.BoundedEmulation` (whose
`Computational.Profile.execCut` source admits all strict-PPT adversaries and all
`Computational.ExecCap` environments rather than only `SteadyAdversaryAdmissible` and
`HasPolyRequestCost`), nor equivalence with interactive Turing machine UC [Canetti2020] is claimed.
The suffix `_of_syncBarrier` marks the retained synchronous barriers.

* **Explicit broadcast; synchronous barriers remain (`#1212`).** Neither shared broadcast transcript
  remains (`authGMWHybridWordOfBC` and `multiHComHybridWordOfBC` store per-party views). However,
  `authGMWHybridWordOfBC` retains monolithic synchronous `AuthGMWNetQ.finalizeWire` (branching
  directly on `i ∈ Cset`, implicitly relaying the input owner's `mpGMWPairLinIn` check, and updating
  all honest parties via `AuthGMWWordState.HybridState.setReadyAll`) and `Finset.Nonempty`-gated
  synchronous `AuthGMWNetQ.abort` (`AuthGMWWordState.HybridState.setAbortAll`, a no-op when
  `Cset = ∅`). Inside slot `1`, `multiHComHybridWordOfBC` retains `Finset.Nonempty`-gated
  synchronous `MultiHComNetQ.abort` (`MultiHComHybridWordState.setAbortAll`, a no-op when
  `Cset = ∅`). None of these barriers is derived from `fMultiBCWord`.
* **Local ideal hybrids and inline channels (`#1212`).** Writing
  `cap := gmwCircuitFamilyCap n wIn wOut C`, unfolding the exposed definitions
  `authGMWWordProtocolOfBCBitOT` and `multiHComWordProtocolOfBCBitOT` leaves two separate local
  (non-global, simulator-emulated, not joint-state-merged) instances of `fMultiBCWord` with 1-bit
  payload caps (`multiBCBitMsgCap` and `multiHComBCMsgCap`): outer slot `0` at capacity
  `authGMWBCCap n cap`, and slot `1`'s inner slot `0` at capacity
  `multiHComBCCap n (authGMWMultiCap n cap)`. Broadcast is not realized here from point-to-point
  channels. All remaining ideal subroutines (in `multiHComPairSubsOfBitOT` and
  `hComMulWordProtocolOfBitOT`) are local `fot Bool` in nested dynamic-SID sessions beneath each
  unordered pair `(pair0 e, pair1 e)`, in both directions (`pair0 e → pair1 e`, and party-swapped
  `pair1 e → pair0 e` via `hCom2BitOTWordProtocol`, with no OT reversal; `pair0 e → pair1 e` in
  `dynStringOTWordProtocol`). Authenticated point-to-point channels in `hComHybrid0Word`,
  `stringOTHybrid`, and `comAndHybridWord` are modeled inline, and challenge deliveries of
  `comAndHybridWord` and `hComMulHybridWord` accept adversary-supplied bit lists.
* **Fixed `n`, threshold-free corruption, and boundary cases (`#1212`, `#5285`).** `n` is a fixed
  constant, not a function of `κ`, and no corruption threshold is imposed on `Cset`. Ports,
  profiles, strict-PPT certificates, execution caps, output laws, and emulation theorems require
  `[NeZero n]` (at `n = 0`, `Fin 0 × SFEInput (List Bool)` and `AuthGMWOfBCBitOTSubBackQ 0 0` are
  empty, so no total `WordPort` exists). Pointwise bounds and `n ≤ 1` exactness hold for every
  `n : ℕ` (including `n = 0` and `n = 1`) and arbitrary (possibly non-uniform) circuit families.
* **Adversaries (`#5293`).** The four source profiles restrict general adversaries to
  `SteadyAdversaryAdmissible` so that `compSim` preserves `Adversary.IsPPT`; `dummyAdversary` is
  eligible and receives direct witnesses without a `SteadyAdversaryAdmissible` premise. Pointwise
  bounds and `n ≤ 1` exactness hold for all (possibly unbounded) adversaries. Real-side
  `Computational.ExecCap` and both closed output laws require only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded`.
* **Environments and auxiliary input (`#10521`).** `maliciousGMWCircuitFamilyTarget` and
  `maliciousGMWCircuitFamilyCallTarget` impose no `Computational.ExecCap`. `HasPolyRequestCost`
  bounds total `WordInterface.requestCost` over all reply sequences, not only reachable ones,
  excluding reply-feedback environments. `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice, while pointwise bounds hold for every
  `z : List Bool`.
* **Computability and imports.** `maliciousGMWCircuitFamilyProtocolOfBCBitOT`,
  `maliciousGMWCircuitFamilySimOfBCBitOT`, `maliciousGMWCircuitFamilyOfBCBitOTCallSource`, and
  `maliciousGMWCircuitFamilyOfBCBitOTExecCutCallSource` are computable Lean definitions (not marked
  `noncomputable`). `maliciousGMWCircuitFamilyOfBCBitOTRealNetPort` and the two
  `Computational.Profile` definitions are `noncomputable`, inheriting from
  `authGMWOfBCBitOTRealNetPort`. This module uses no `import all` and does not import (directly or
  transitively) the fixed-circuit `MaliciousGMW.Certificates`, `MaliciousGMW.SimStep`, or
  `MaliciousGMW.Realize`.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `maliciousGMWCircuitFamilyOfBCBitOTRealNetPort`: statically routed real-world network word port
  (`n ≥ 1`).
* `maliciousGMWCircuitFamilyProtocolOfBCBitOT`: computable composed protocol over two separate local
  `fMultiBCWord` instances and local bidirectional `fot Bool`.
* `maliciousGMWCircuitFamilySimOfBCBitOT`: computable composed straight-line dummy-adversary
  simulator, fixed from `(n, wIn, wOut, C)` before the control port, adversary, corruption set,
  environment, and auxiliary-input sampler.
* `maliciousGMWCircuitFamilyOfBCBitOTSource`, `maliciousGMWCircuitFamilyOfBCBitOTCallSource`,
  `maliciousGMWCircuitFamilyOfBCBitOTExecCutSource`,
  `maliciousGMWCircuitFamilyOfBCBitOTExecCutCallSource`: uncapped and execution-capped asymptotic
  and external-call-indexed source profiles (reusing `maliciousGMWCircuitFamilyTarget`,
  `maliciousGMWCircuitFamilyCallTarget`, `maliciousGMWCircuitFamilyExecCutTarget`, and
  `maliciousGMWCircuitFamilyExecCutCallTarget` as targets, and `authGMWOfBCBitOTErr` as the error
  bound).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `maliciousGMWCircuitFamilyOfBCBitOTSource_eligible_dummy`: `dummyAdversary` eligibility.
* `advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le`,
  `advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le_of_exact`,
  `advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le_of_empty_or_univ`,
  `advantage_maliciousGMWCircuitFamilyOfBCBitOT_compSim_le`,
  `advantage_maliciousGMWCircuitFamilyOfBCBitOT_compSim_le_of_exact`,
  `advantage_maliciousGMWCircuitFamilyOfBCBitOT_compSim_le_of_empty_or_univ`,
  `eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_dummy_eq_of_le_one`,
  `eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_eq_of_le_one`: threshold-free pointwise bounds and
  exact `n ≤ 1` execution equalities (all `n : ℕ`, including `n = 0`).
* `maliciousGMWCircuitFamilyProtocolOfBCBitOT_isPPT`, `maliciousGMWCircuitFamilySimOfBCBitOT_isPPT`,
  `isPPT_compSim_maliciousGMWCircuitFamilySimOfBCBitOT`: uniform strict-PPT certificates for the
  protocol, simulator, and composition with `SteadyAdversaryAdmissible` adversaries.
* `maliciousGMWCircuitFamilyOfBCBitOT_concreteWitness_of_syncBarrier`,
  `maliciousGMWCircuitFamilyOfBCBitOT_dummy_concreteWitness_of_syncBarrier`,
  `maliciousGMWCircuitFamilyOfBCBitOT_concreteEmulates_of_syncBarrier`,
  `maliciousGMWCircuitFamilyOfBCBitOT_witness_of_syncBarrier`,
  `maliciousGMWCircuitFamilyOfBCBitOT_dummy_witness_of_syncBarrier`,
  `maliciousGMWCircuitFamilyOfBCBitOT_emulatesOn_admissible_of_syncBarrier`: uncapped
  external-call-indexed concrete and asymptotic emulation of `fsfeCircuitFamily`.
* `maliciousGMWCircuitFamilyOfBCBitOT_execCut_concreteWitness_of_syncBarrier`,
  `maliciousGMWCircuitFamilyOfBCBitOT_execCut_concreteEmulates_of_syncBarrier`,
  `maliciousGMWCircuitFamilyOfBCBitOT_execCut_admissible_witness_of_syncBarrier`,
  `maliciousGMWCircuitFamilyOfBCBitOT_execCut_dummy_witness_of_syncBarrier`,
  `maliciousGMWCircuitFamilyOfBCBitOT_emulatesOn_execCut_admissible_of_syncBarrier`,
  `execCap_maliciousGMWCircuitFamilyProtocolOfBCBitOT_of_cost`,
  `isPPT_ideal_exec_maliciousGMWCircuitFamilyOfBCBitOT_of_cost`,
  `isPPT_real_exec_maliciousGMWCircuitFamilyOfBCBitOT_of_cost`: concrete and asymptotic emulation
  into `maliciousGMWCircuitFamilyExecCutCallTarget` and `maliciousGMWCircuitFamilyExecCutTarget`
  (with no separate call-bound clause in the asymptotic profile), plus steadiness-free real-side
  `Computational.ExecCap` and closed strict-PPT output laws.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22): UC
  emulation and hybrid composition framework context, adapted to this library's word-port model.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3–7.5.4 (pp. 708–728) treat malicious multi-party security
  with abort via the GMW zero-knowledge compiler (this construction instead uses committed
  authenticated shares).
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party Boolean-circuit
  evaluation background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Port, composed protocol, simulator, and UC profiles -/

/-- Statically routed real-world network word port of
`maliciousGMWCircuitFamilyProtocolOfBCBitOT` (`n ≥ 1`), pairing `sfeFamilyPartyPort n` with the
outer `Unit` hybrid channel and `authGMWOfBCBitOTRealNetPort n`. -/
noncomputable abbrev maliciousGMWCircuitFamilyOfBCBitOTRealNetPort (n : ℕ) [NeZero n] :=
  maliciousGMWCircuitFamilyComposeRealNetPort n (authGMWOfBCBitOTRealNetPort n)

section Compose

variable (n : ℕ) (wIn wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))

/-- Library construction (no cited definition; intermediate step of `#1212`): computable uniform
circuit-family `n`-party malicious GMW protocol composing
`maliciousGMWCircuitFamilyHybrid n wIn wOut C` with
`authGMWWordProtocolOfBCBitOT n (gmwCircuitFamilyCap n wIn wOut C)`. Its only ideal subroutines are
two separate local instances of `fMultiBCWord` and local bidirectional `fot Bool`; no shared
broadcast transcript, `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or
`fMulOTWord` remains. Retains the synchronous `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and
slot-`1` `MultiHComNetQ.abort` barriers. -/
@[expose] def maliciousGMWCircuitFamilyProtocolOfBCBitOT :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) :=
  maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C (authGMWWordProtocolOfBCBitOT n)

/-- Library construction (no cited definition; intermediate step of `#1212`): computable
straight-line dummy-adversary simulator for `maliciousGMWCircuitFamilyProtocolOfBCBitOT` against
`fsfeCircuitFamily`, layering `maliciousGMWCircuitFamilySim` over `hybridSim` of
`authGMWWordSimOfBCBitOT n` at capacity `gmwCircuitFamilyCap n wIn wOut C`. Fixed before the control
port, adversary, corruption set, environment, and auxiliary-input sampler. -/
@[expose] def maliciousGMWCircuitFamilySimOfBCBitOT :
    Adversary n (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n))
      (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n) :=
  maliciousGMWCircuitFamilyComposeSim n wIn wOut C (authGMWWordSimOfBCBitOT n)

/-- Library construction (no cited definition; intermediate step of `#1212`): uncapped,
threshold-free asymptotic source profile of `maliciousGMWCircuitFamilyProtocolOfBCBitOT` over
control port `ctl`. Adversaries are `SteadyAdversaryAdmissible` (`#5293`), no corruption threshold
is imposed, and when `Cset` is not downward closed, `absorbAdversary Cset A Z` must obey a
`z`-uniform polynomial external-call bound (`ProbOracleComp.IsQueryBounded`, private coins
uncharged; `#10521`). -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfBCBitOTSource [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR :=
  { maliciousGMWCircuitFamilySteadySource n (authGMWOfBCBitOTRealNetPort n) ctl with
    tester := fun A Cset Z => (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
      ∃ pZ : Polynomial ℕ, ∀ κ z,
        ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) (pZ.eval κ) }

/-- Library construction (no cited definition): computable form of
`maliciousGMWCircuitFamilyOfBCBitOTSource n ctl` indexed by the external-call count `q : ℕ`
(`ProbOracleComp.IsQueryBounded`, private coins uncharged) of `absorbAdversary Cset A Z` when `Cset`
is not downward closed (`#10521`). Pairs with `maliciousGMWCircuitFamilyCallTarget n ctl`. -/
@[expose] def maliciousGMWCircuitFamilyOfBCBitOTCallSource [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR ℕ where
  adversary := (maliciousGMWCircuitFamilyOfBCBitOTSource n ctl).Eligible ctl
  tester κ q A Cset Z draw := (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
    ∀ z ∈ (draw κ).eval.support,
      ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q

/-- Library construction (no cited definition; `#1212`, `#5293`, `#10521`): execution-capped,
threshold-free source profile for `maliciousGMWCircuitFamilyExecCutTarget`, instantiating
`maliciousGMWCircuitFamilySteadyExecCutSource` at `authGMWOfBCBitOTRealNetPort n`. Its tester is
solely `HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z`, with no separate call-bound clause for any
corruption set. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfBCBitOTExecCutSource [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR :=
  maliciousGMWCircuitFamilySteadyExecCutSource n (authGMWOfBCBitOTRealNetPort n) ctl

/-- Library construction (no cited definition; `#1212`, `#5293`, `#10521`): computable
external-call-indexed form of `maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n ctl`, restricting
`maliciousGMWCircuitFamilyOfBCBitOTCallSource n ctl` to tests admitted by
`maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n ctl`. Pairs with
`maliciousGMWCircuitFamilyExecCutCallTarget`. -/
@[expose] def maliciousGMWCircuitFamilyOfBCBitOTExecCutCallSource [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR ℕ where
  adversary := (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n ctl).Eligible ctl
  tester κ q A Cset Z draw :=
    (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n ctl).Tests
        (sfeFamilyPartyPort n) ctl A Cset Z ∧
      (maliciousGMWCircuitFamilyOfBCBitOTCallSource n ctl).tester κ q A Cset Z draw

/-- `dummyAdversary` is eligible in `maliciousGMWCircuitFamilyOfBCBitOTSource` (and definitionally
in `maliciousGMWCircuitFamilyOfBCBitOTExecCutSource`) over
`maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n`. -/
theorem maliciousGMWCircuitFamilyOfBCBitOTSource_eligible_dummy [NeZero n] :
    (maliciousGMWCircuitFamilyOfBCBitOTSource n
      (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n)).Eligible
      (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n) (dummyAdversary n _ _) :=
  maliciousGMWCircuitFamilySteadySource_eligible_dummy n (authGMWOfBCBitOTRealNetPort n)

/-! ### Pointwise statistical bounds and boundary cases -/

/-- Intermediate step of `#1212` (retains synchronous `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` barriers over two separate local
`fMultiBCWord` instances and local bidirectional `fot Bool`; pull-based word-port model, not ITM UC
[Canetti2020], and neither `Computational.Realizes` nor `Computational.BoundedEmulation`): for every
`n : ℕ` (including `n = 0`), arbitrary circuit family `C`, static corruption set `Cset` (no
corruption threshold), and environment `Z` making at most `q` external calls
(`ProbOracleComp.IsQueryBounded`, private coins uncharged), the dummy-adversary distinguishing
advantage against `fsfeCircuitFamily` is at most `authGMWOfBCBitOTErr` at capacity
`gmwCircuitFamilyCap n wIn wOut C` and absorbed call count
`maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q`. -/
theorem advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n)))
    (κ q : ℕ) (z : List Bool) (hq : ProbOracleComp.IsQueryBounded (Z κ z) q) :
    advantage (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol (dummyAdversary n _ _)
        (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) Cset Z κ z ≤
      authGMWOfBCBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
        (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q) := by
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ Cset Z hq
  have habs := isQueryBounded_absorbHybrid_maliciousGMWCircuitFamilyHybrid n wIn wOut C Cset
    (Z := fun _ _ => prog) (κ := κ) (z := z) hprog
  refine hle.trans ((advantage_maliciousGMWCircuitFamilyCompose_dummy_eq n wIn wOut C _ _ Cset
    (fun _ _ => prog) κ z).trans_le ?_)
  refine advantage_authGMWWordOfBCBitOT_compSim_le _ (dummyAdversary n _ _) Cset _ κ _ z ?_
  rw [absorbAdversary_dummy]
  exact habs.of_le fun op => by cases op <;> simp

/-- Intermediate step of `#1212` (same synchronous-barrier and local-hybrid model boundary as
`advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le`; not ITM UC [Canetti2020]): when `Cset` is
downward closed, the string-OT error vanishes and the dummy-adversary advantage is at most
`authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ` for every `n : ℕ` (including `n = 0`)
and every (possibly unbounded) environment `Z`, with no call bound. -/
theorem advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le_of_exact
    {Cset : Finset (Fin n)} (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n)))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol (dummyAdversary n _ _)
        (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ :=
  (advantage_maliciousGMWCircuitFamilyCompose_dummy_eq n wIn wOut C _ _ Cset Z κ z).trans_le
    (advantage_authGMWWordOfBCBitOT_compSim_le_of_exact _ (dummyAdversary n _ _) hdown _ κ z)

/-- Intermediate step of `#1212` (same synchronous-barrier and local-hybrid model boundary as
`advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le`; not ITM UC [Canetti2020]): when
`Cset = ∅ ∨ Cset = Finset.univ`, for every `n : ℕ` (including `n = 0`) and every (possibly
unbounded) environment `Z` (no call bound), only the `pairCount n` committed-AND soundness terms
remain. Exact simulation is not claimed for `n ≥ 2`. -/
theorem advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le_of_empty_or_univ
    {Cset : Finset (Fin n)} (hC : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n)))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol (dummyAdversary n _ _)
        (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) Cset Z κ z ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap n wIn wOut C)) κ : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ κ) :=
  (advantage_maliciousGMWCircuitFamilyCompose_dummy_eq n wIn wOut C _ _ Cset Z κ z).trans_le
    (advantage_authGMWWordOfBCBitOT_compSim_le_of_empty_or_univ _ (dummyAdversary n _ _) hC _ κ z)

variable {AdvQ AdvR : Type}
  (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR)

/-- Intermediate step of `#1212` (same synchronous-barrier and local-hybrid model boundary as
`advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le`; not ITM UC [Canetti2020]): general
(possibly unbounded) adversary `A` with simulator
`compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A`, for every static corruption set
`Cset` (no corruption threshold), when `absorbAdversary Cset A Z κ z` makes at most `q` external
calls (`ProbOracleComp.IsQueryBounded`, private coins uncharged). -/
theorem advantage_maliciousGMWCircuitFamilyOfBCBitOT_compSim_le (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ q : ℕ) (z : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A) Cset Z κ z ≤
      authGMWOfBCBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
        (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q) :=
  (advantage_compSim ..).trans_le
    (advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le n wIn wOut C Cset _ κ q z hq)

/-- Intermediate step of `#1212` (same synchronous-barrier and local-hybrid model boundary as
`advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le`; not ITM UC [Canetti2020]): call-independent
bound for an arbitrary (possibly unbounded) adversary `A` and environment `Z` when `Cset` is
downward closed. -/
theorem advantage_maliciousGMWCircuitFamilyOfBCBitOT_compSim_le_of_exact
    {Cset : Finset (Fin n)} (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ :=
  (advantage_compSim ..).trans_le
    (advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le_of_exact n wIn wOut C hdown _ κ z)

/-- Intermediate step of `#1212` (same synchronous-barrier and local-hybrid model boundary as
`advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le`; not ITM UC [Canetti2020]): call-independent
committed-AND bound for an arbitrary (possibly unbounded) adversary `A` and environment `Z` when
`Cset = ∅ ∨ Cset = Finset.univ`. Exact simulation is not claimed for `n ≥ 2`. -/
theorem advantage_maliciousGMWCircuitFamilyOfBCBitOT_compSim_le_of_empty_or_univ
    {Cset : Finset (Fin n)} (hC : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A) Cset Z κ z ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap n wIn wOut C)) κ : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ κ) :=
  (advantage_compSim ..).trans_le
    (advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le_of_empty_or_univ n wIn wOut C hC _ κ z)

end Compose

/-- Intermediate step of `#1212` (same synchronous-barrier and local-hybrid model boundary as
`advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le`; not ITM UC [Canetti2020]): for `n ≤ 1`
(`n = 0` or `n = 1`, where `pairCount n = 0`), simulation of `dummyAdversary` by
`maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C` is exact for every arbitrary circuit family
`C`, corruption set `Cset`, environment `Z`, `κ`, and `z`. -/
theorem eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_dummy_eq_of_le_one {n : ℕ}
    (hn : n ≤ 1) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n)))
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
        (dummyAdversary n _ _) Cset Z κ z).eval =
      (exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) Cset Z κ z).eval := by
  rw [maliciousGMWCircuitFamilyProtocolOfBCBitOT, maliciousGMWCircuitFamilyComposeProtocol,
    exec_compose_dummy, eval_exec_authGMWWordOfBCBitOT_dummy_eq_of_le_one hn,
    ← eval_exec_compose_hybridSim, maliciousGMWCircuitFamilySimOfBCBitOT,
    maliciousGMWCircuitFamilyComposeSim]
  exact eval_exec_maliciousGMWCircuitFamily_compSim_eq n wIn wOut C _ Cset Z κ z

/-- Intermediate step of `#1212` (same synchronous-barrier and local-hybrid model boundary as
`advantage_maliciousGMWCircuitFamilyOfBCBitOT_dummy_le`; not ITM UC [Canetti2020]): for `n ≤ 1`
(`n = 0` or `n = 1`, where `pairCount n = 0`), simulation of any (possibly unbounded) adversary `A`
by `compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A` is exact for every arbitrary
circuit family `C`, corruption set `Cset`, environment `Z`, `κ`, and `z`. -/
theorem eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_eq_of_le_one {n : ℕ}
    (hn : n ≤ 1) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A) Cset Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compSim]
  exact eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_dummy_eq_of_le_one hn wIn wOut C Cset
    (absorbAdversary Cset A Z) κ z

/-! ### Uniform strict PPT for the composed protocol and simulators -/

section Uniform

variable (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfBCBitOTRealQ n) (Unit ⊕ AuthGMWOfBCBitOTRealR n) AdvQ AdvR}
include hwIn hC

/-- `maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C` is uniform strict PPT for every fixed
`n ≥ 1`, unary-to-unary polynomial-time `wIn`, and polynomial-time computable circuit family `C`
(word-port model, not ITM UC [Canetti2020]). -/
theorem maliciousGMWCircuitFamilyProtocolOfBCBitOT_isPPT :
    (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C).IsPPT
      (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfBCBitOTRealNetPort n)) :=
  maliciousGMWCircuitFamilyComposeProtocol_isPPT n C hwIn hC
    (authGMWWordProtocolOfBCBitOT_isPPT n
      (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC))

/-- `maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C` is uniform strict PPT over
`sfeFamilyIdealNetPort n` and `maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n` for every fixed
`n ≥ 1`, unary-to-unary polynomial-time `wIn`, and polynomial-time computable circuit family `C`
(word-port model, not ITM UC [Canetti2020]). -/
theorem maliciousGMWCircuitFamilySimOfBCBitOT_isPPT :
    (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C).IsPPT
      (sfeFamilyIdealNetPort n) (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n) :=
  maliciousGMWCircuitFamilyComposeSim_isPPT n C hwIn hC
    (authGMWWordSimOfBCBitOT_isPPT n (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC))

/-- Every `SteadyAdversaryAdmissible` real-world adversary `A` (`#5293`) compiles to the uniform
strict-PPT simulator `compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A` over
`sfeFamilyIdealNetPort n`. -/
theorem isPPT_compSim_maliciousGMWCircuitFamilySimOfBCBitOT
    (hA : SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n) ctl A) :
    (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A).IsPPT
      (sfeFamilyIdealNetPort n) ctl :=
  hA.isPPT_compSim (maliciousGMWCircuitFamilySimOfBCBitOT_isPPT n C hwIn hC)

/-! ### Uncapped external-call-indexed concrete and asymptotic emulation -/

variable (ctl)

/-- Intermediate synchronous-barrier step of `#1212` over two separate local `fMultiBCWord`
instances and local bidirectional `fot Bool` (threshold-free static corruption,
`SteadyAdversaryAdmissible` source `#5293`, external-call index when `Cset` is not downward closed,
uncapped target `#10521`; neither `Computational.Realizes` nor `Computational.BoundedEmulation` nor
ITM UC [Canetti2020]): external-call-indexed `Computational.ConcreteWitness` pairing every eligible
`A` with `compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A` against
`fsfeCircuitFamily`. -/
theorem maliciousGMWCircuitFamilyOfBCBitOT_concreteWitness_of_syncBarrier
    (hA : (maliciousGMWCircuitFamilyOfBCBitOTSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyOfBCBitOTCallSource n ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A)
      (fun _ q => q) (fun κ q => authGMWOfBCBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
        (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q)) where
  eligible := ⟨isPPT_compSim_maliciousGMWCircuitFamilySimOfBCBitOT n C hwIn hC hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hdown => (advantage_maliciousGMWCircuitFamilyOfBCBitOT_compSim_le_of_exact
        n wIn wOut C A hdown Z κ z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_maliciousGMWCircuitFamilyOfBCBitOT_compSim_le
        n wIn wOut C A Cset Z κ q z (hq z hz)

/-- Intermediate synchronous-barrier step of `#1212` (same model boundary as
`maliciousGMWCircuitFamilyOfBCBitOT_concreteWitness_of_syncBarrier`, with no
`SteadyAdversaryAdmissible` premise; not ITM UC [Canetti2020]): external-call-indexed
`Computational.ConcreteWitness` pairing `dummyAdversary` directly with
`maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C`. -/
theorem maliciousGMWCircuitFamilyOfBCBitOT_dummy_concreteWitness_of_syncBarrier :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyOfBCBitOTCallSource n
        (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n))
      (maliciousGMWCircuitFamilyCallTarget n (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n))
      (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C)
      (fun _ q => q) (fun κ q => authGMWOfBCBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
        (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q)) :=
  have w := maliciousGMWCircuitFamilyOfBCBitOT_concreteWitness_of_syncBarrier n C hwIn hC _
    (maliciousGMWCircuitFamilyOfBCBitOTSource_eligible_dummy n)
  ⟨⟨maliciousGMWCircuitFamilySimOfBCBitOT_isPPT n C hwIn hC, trivial⟩,
    fun _ _ _ _ _ _ => trivial, fun κ q Cset Z draw h => by
      simpa only [Computational.sampled, exec_compSim, absorbAdversary_dummy] using
        w.bound κ q Cset Z draw h⟩

/-- Intermediate synchronous-barrier step of `#1212` over two separate local `fMultiBCWord`
instances and local bidirectional `fot Bool` (threshold-free static corruption,
`SteadyAdversaryAdmissible` source `#5293`, external-call index when `Cset` is not downward closed,
uncapped target `#10521`; neither `Computational.Realizes` nor `Computational.BoundedEmulation` nor
ITM UC [Canetti2020]): external-call-indexed `Computational.ConcreteEmulates` of `fsfeCircuitFamily`
with adversary-uniform error `authGMWOfBCBitOTErr` at `gmwCircuitFamilyCap` and
`maliciousGMWCircuitFamilyComposeCalls`. -/
theorem maliciousGMWCircuitFamilyOfBCBitOT_concreteEmulates_of_syncBarrier :
    Computational.ConcreteEmulates
      (maliciousGMWCircuitFamilyOfBCBitOTCallSource n ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (fun _ q => q) (fun κ q => authGMWOfBCBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
        (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q)) :=
  fun _ hA => ⟨_,
    maliciousGMWCircuitFamilyOfBCBitOT_concreteWitness_of_syncBarrier n C hwIn hC ctl hA⟩

/-- Intermediate synchronous-barrier step of `#1212` (same model boundary as
`maliciousGMWCircuitFamilyOfBCBitOT_concreteWitness_of_syncBarrier`; uncapped target `#10521`, not
ITM UC [Canetti2020]): asymptotic `Computational.Witness` pairing every eligible `A` with
`compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A`. -/
theorem maliciousGMWCircuitFamilyOfBCBitOT_witness_of_syncBarrier
    (hA : (maliciousGMWCircuitFamilyOfBCBitOTSource n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfBCBitOTSource n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A) :=
  have w := maliciousGMWCircuitFamilyOfBCBitOT_concreteWitness_of_syncBarrier n C hwIn hC ctl hA
  have hcap := polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC
  ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => hZ.2.elim
    (fun hdown => negligible_of_le
      (negligible_authGMWOfBCBitOTErr n hcap
        (polynomiallyBounded_maliciousGMWCircuitFamilyComposeCalls n C hcap (.const 0)))
      fun κ => w.bound κ 0 Cset Z draw (.inl hdown))
    fun ⟨pZ, hpZ⟩ => negligible_of_le
      (negligible_authGMWOfBCBitOTErr n hcap
        (polynomiallyBounded_maliciousGMWCircuitFamilyComposeCalls n C hcap
          (q := fun κ => pZ.eval κ) (by fun_prop)))
      fun κ => w.bound κ (pZ.eval κ) Cset Z draw (.inr fun z _ => hpZ κ z)⟩

/-- Intermediate synchronous-barrier step of `#1212` (same model boundary as
`maliciousGMWCircuitFamilyOfBCBitOT_witness_of_syncBarrier`, with no `SteadyAdversaryAdmissible`
premise; not ITM UC [Canetti2020]): asymptotic `Computational.Witness` pairing `dummyAdversary`
directly with `maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C`. -/
theorem maliciousGMWCircuitFamilyOfBCBitOT_dummy_witness_of_syncBarrier :
    Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n)
      (maliciousGMWCircuitFamilyOfBCBitOTSource n (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n))
      (maliciousGMWCircuitFamilyTarget n _ _)
      (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) :=
  have w := maliciousGMWCircuitFamilyOfBCBitOT_witness_of_syncBarrier n C hwIn hC _
    (maliciousGMWCircuitFamilyOfBCBitOTSource_eligible_dummy n)
  ⟨⟨maliciousGMWCircuitFamilySimOfBCBitOT_isPPT n C hwIn hC, trivial⟩,
    fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ =>
      (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun _ _ => by
        rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Intermediate synchronous-barrier step of `#1212` over two separate local `fMultiBCWord`
instances and local bidirectional `fot Bool` (threshold-free static corruption,
`SteadyAdversaryAdmissible` source `#5293`, polynomial external-call bound when `Cset` is not
downward closed, uncapped target `#10521`; neither `Computational.Realizes`,
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): asymptotic uniform strict-PPT
`Computational.EmulatesOn` of `fsfeCircuitFamily` for every fixed `n ≥ 1` and uniform circuit
family `(hwIn, hC)`. -/
theorem maliciousGMWCircuitFamilyOfBCBitOT_emulatesOn_admissible_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfBCBitOTSource n ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  fun _ hA => ⟨_, maliciousGMWCircuitFamilyOfBCBitOT_witness_of_syncBarrier n C hwIn hC ctl hA⟩

/-! ### `Profile.execCut` emulation, execution caps, and closed execution PPT -/

/-- Intermediate synchronous-barrier step of `#1212` over two separate local `fMultiBCWord`
instances and local bidirectional `fot Bool` (threshold-free static corruption,
`SteadyAdversaryAdmissible` source `#5293`, `HasPolyRequestCost` environments, and external-call
index when `Cset` is not downward closed `#10521`; neither `Computational.Realizes`,
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): external-call-indexed
`Computational.ConcreteWitness` into `maliciousGMWCircuitFamilyExecCutCallTarget` pairing every
eligible `A` with `compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A`. -/
theorem maliciousGMWCircuitFamilyOfBCBitOT_execCut_concreteWitness_of_syncBarrier
    (hA : (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyOfBCBitOTExecCutCallSource n ctl)
      (maliciousGMWCircuitFamilyExecCutCallTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A)
      (fun _ q => q) (fun κ q => authGMWOfBCBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
        (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q)) :=
  have w := maliciousGMWCircuitFamilyOfBCBitOT_concreteWitness_of_syncBarrier n C hwIn hC ctl hA
  { eligible := w.eligible
    carry := fun _ _ Cset _ _ ⟨⟨hZ, hcost⟩, _⟩ =>
      ⟨hZ, execCap_fsfeCircuitFamily_of_cost n C (polynomiallyBounded_gmwCircuitFamily_wOut n hC)
        w.eligible.1 Cset hcost⟩
    bound := fun κ q Cset Z draw ⟨_, hq⟩ => w.bound κ q Cset Z draw hq }

/-- Intermediate synchronous-barrier step of `#1212` over two separate local `fMultiBCWord`
instances and local bidirectional `fot Bool` (same model boundary as
`maliciousGMWCircuitFamilyOfBCBitOT_execCut_concreteWitness_of_syncBarrier`; neither
`Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]):
external-call-indexed `Computational.ConcreteEmulates` of `fsfeCircuitFamily` into
`maliciousGMWCircuitFamilyExecCutCallTarget` with adversary-uniform error `authGMWOfBCBitOTErr` at
`gmwCircuitFamilyCap` and `maliciousGMWCircuitFamilyComposeCalls`. -/
theorem maliciousGMWCircuitFamilyOfBCBitOT_execCut_concreteEmulates_of_syncBarrier :
    Computational.ConcreteEmulates
      (maliciousGMWCircuitFamilyOfBCBitOTExecCutCallSource n ctl)
      (maliciousGMWCircuitFamilyExecCutCallTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (fun _ q => q) (fun κ q => authGMWOfBCBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
        (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q)) :=
  fun _ hA => ⟨_,
    maliciousGMWCircuitFamilyOfBCBitOT_execCut_concreteWitness_of_syncBarrier n C hwIn hC ctl hA⟩

/-- Intermediate synchronous-barrier step of `#1212` over two separate local `fMultiBCWord`
instances and local bidirectional `fot Bool` (threshold-free static corruption,
`SteadyAdversaryAdmissible` source `#5293`, `HasPolyRequestCost` environments with no separate
call-bound clause `#10521`; neither `Computational.Realizes`, `Computational.BoundedEmulation`, nor
ITM UC [Canetti2020]): asymptotic `Computational.Witness` pairing every eligible `A` with
`compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A` into
`maliciousGMWCircuitFamilyExecCutTarget`. -/
theorem maliciousGMWCircuitFamilyOfBCBitOT_execCut_admissible_witness_of_syncBarrier
    (hA : (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A) := by
  have w := maliciousGMWCircuitFamilyOfBCBitOT_execCut_concreteWitness_of_syncBarrier
    n C hwIn hC ctl hA
  have hcap := polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC
  refine maliciousGMWCircuitFamily_execCut_of_witness n
    (polynomiallyBounded_gmwCircuitFamily_wOut n hC)
    (src := maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n ctl)
    ⟨w.eligible, fun _ _ hZ => ⟨hZ.1, trivial⟩, fun Cset Z hZ draw hdraw => ?_⟩
    fun _ _ h => ⟨h, h⟩
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n) ctl
      hA.2.requestCostBounded Cset Z hZ.2) hdraw
  exact negligible_of_le (negligible_authGMWOfBCBitOTErr n hcap
    (polynomiallyBounded_maliciousGMWCircuitFamilyComposeCalls n C hcap hq))
    fun κ => w.bound κ (q κ) Cset Z draw ⟨hZ, .inr (hcalls κ)⟩

/-- Intermediate synchronous-barrier step of `#1212` (same model boundary as
`maliciousGMWCircuitFamilyOfBCBitOT_execCut_admissible_witness_of_syncBarrier`, with no
`SteadyAdversaryAdmissible` premise and no separate call-bound clause; not ITM UC [Canetti2020]):
`maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C` directly simulates `dummyAdversary` into
`maliciousGMWCircuitFamilyExecCutTarget` (`#10521`). -/
theorem maliciousGMWCircuitFamilyOfBCBitOT_execCut_dummy_witness_of_syncBarrier :
    Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n)
      (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n
        (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n))
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C
        (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n))
      (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) :=
  have w := maliciousGMWCircuitFamilyOfBCBitOT_execCut_admissible_witness_of_syncBarrier
    n C hwIn hC _ (maliciousGMWCircuitFamilyOfBCBitOTSource_eligible_dummy n)
  maliciousGMWCircuitFamily_execCut_of_witness n (polynomiallyBounded_gmwCircuitFamily_wOut n hC)
    (src := maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n _)
    ⟨⟨maliciousGMWCircuitFamilySimOfBCBitOT_isPPT n C hwIn hC, trivial⟩,
      fun _ _ hZ => ⟨hZ.1, trivial⟩, fun Cset Z hZ =>
        (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun _ _ => by
          rw [exec_compSim, absorbAdversary_dummy])⟩
    fun _ _ h => ⟨h, h⟩

/-- Intermediate synchronous-barrier step of `#1212` over two separate local `fMultiBCWord`
instances and local bidirectional `fot Bool` (threshold-free static corruption,
`SteadyAdversaryAdmissible` source `#5293`, `HasPolyRequestCost` environments with no separate
call-bound clause; neither `Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC
[Canetti2020]): uniform strict-PPT `Computational.EmulatesOn` of `fsfeCircuitFamily` into
`maliciousGMWCircuitFamilyExecCutTarget`, whose tests require the untruncated ideal execution to
stay within `Computational.ExecCap` (`#10521`). -/
theorem maliciousGMWCircuitFamilyOfBCBitOT_emulatesOn_execCut_admissible_of_syncBarrier :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfBCBitOTExecCutSource n ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  fun _ hA => ⟨_,
    maliciousGMWCircuitFamilyOfBCBitOT_execCut_admissible_witness_of_syncBarrier n C hwIn hC ctl hA⟩

variable {ctl}
  (hA : A.IsPPT (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n) ctl)
  (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfBCBitOTRealNetPort n) ctl A)
  (Cset : Finset (Fin n))
  {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
include hA hcostA

/-- Real-side `Computational.ExecCap` of `maliciousGMWCircuitFamilyProtocolOfBCBitOT` for every
static corruption set `Cset`, every strict-PPT `AdversaryRequestCostBounded` adversary `A`
(`SteadyAdversaryAdmissible` is not needed), and every `HasPolyRequestCost` environment `Z` (neither
`Environment.IsPPT` nor a call bound is needed; `#10521`). Assumes `(hwIn, hC)` to reuse
`execCap_sfeFamily_of_cost`. The ideal-side counterpart is `execCap_fsfeCircuitFamily_of_cost`. -/
theorem execCap_maliciousGMWCircuitFamilyProtocolOfBCBitOT_of_cost
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfBCBitOTRealNetPort n))
      ctl (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C) A Cset Z :=
  execCap_sfeFamily_of_cost n
    (maliciousGMWCircuitFamilyProtocolOfBCBitOT_isPPT n C hwIn hC) hA hcostA Cset hZ

variable (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
  (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z)
include hZ hcostZ

/-- The untruncated ideal execution of `fsfeCircuitFamily` with
`compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A` has a uniform strict-PPT output law
in `(1^κ, z)` for every static corruption set `Cset`, every strict-PPT `AdversaryRequestCostBounded`
adversary `A`, and every strict-PPT `HasPolyRequestCost` environment `Z` (`#10521`; word-port model,
not ITM UC [Canetti2020]). Neither `SteadyAdversaryAdmissible` nor a call bound is needed: `A` is
absorbed into `Z` via `exec_compSim`. -/
theorem isPPT_ideal_exec_maliciousGMWCircuitFamilyOfBCBitOT_of_cost :
    IsPPT encBool (fun κ z => exec (fsfeCircuitFamily n wIn wOut C).toProtocol
      (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) A) Cset Z κ z) :=
  isPPT_ideal_exec_fsfeCircuitFamily_compSim_of_cost n C
    (ComputableInPolyTime.unary_to_binary.comp hwIn) hC
    (maliciousGMWCircuitFamilySimOfBCBitOT_isPPT n C hwIn hC) hA hcostA Cset hZ hcostZ

/-- The untruncated real execution of `maliciousGMWCircuitFamilyProtocolOfBCBitOT` has a uniform
strict-PPT output law in `(1^κ, z)` for every static corruption set `Cset`, every strict-PPT
`AdversaryRequestCostBounded` adversary `A`, and every strict-PPT `HasPolyRequestCost` environment
`Z` (`#10521`; word-port model, not ITM UC [Canetti2020]). Neither `SteadyAdversaryAdmissible` nor a
call bound is needed. -/
theorem isPPT_real_exec_maliciousGMWCircuitFamilyOfBCBitOT_of_cost :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C) A Cset Z κ z) :=
  isPPT_real_exec_sfeFamily_of_cost n
    (maliciousGMWCircuitFamilyProtocolOfBCBitOT_isPPT n C hwIn hC) hA hcostA Cset hZ hcostZ

end Uniform

end Cslib.Crypto.Protocols.UC

end
