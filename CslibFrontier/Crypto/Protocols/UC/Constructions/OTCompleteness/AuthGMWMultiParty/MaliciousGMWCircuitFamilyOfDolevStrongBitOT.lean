/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfDolevStrongBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Compose
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Uniform Circuit-Family `n`-Party Malicious GMW over Dolev–Strong and Bit OT

Intermediate step toward `#1212`, `#5285`, and `#10521` (original library composition, not a
registered textbook endpoint; falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, a point-to-point-channel realization, and interactive Turing
machine UC [Canetti2020]; `#1212`, `#5285`, `#5293`, and `#10521` remain open).

This module composes the uniform circuit-family `fAuthGMWWord`-hybrid protocol
`maliciousGMWCircuitFamilyHybrid` with `authGMWWordProtocolOfDolevStrongBitOT` at the
circuit-family wire capacity `gmwCircuitFamilyCap`, reusing the shared builders of
`MaliciousGMW.CircuitFamily.Compose`. The resulting computable protocol
`maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT` emulates `fsfeCircuitFamily` for static
corruption sets satisfying `Cset.card ≤ t ∨ Cset = Finset.univ` using only two separate local
instances of `DolevStrong.fMultiSyncSigWord` and local bidirectional 1-out-of-2 bit OT `fot Bool` as
ideal subroutines. No `fAuthGMWWord`, no `fMultiBCWord`, no shared broadcast transcript
(`AuthGMWWordState.HybridState.pub` or `MultiHComHybridWordState.pub`), and no `fMultiHComWord`,
`fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or `fMulOTWord` remains.

Every strict-PPT, execution-cap, output-law, and emulation theorem holds uniformly for a
polynomial-time computable Boolean circuit family
`C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)` (from unary `κ` to
`Boolean.encCode`, with unary-to-unary polynomial-time input width `wIn`), so the circuit, its
input and output widths, and the subroutine wire capacities may all grow with `κ`. The
unary-to-unary capacity premise of `authGMWWordProtocolOfDolevStrongBitOT_isPPT` and
`authGMWWordSimOfDolevStrongBitOT_isPPT` is discharged by
`computableInPolyTime_gmwCircuitFamilyCap_unary`, with no separate premise on `wOut` or
`gmwCircuitFamilyCap`.

## Statistical error, external-call budgets, and boundary cases

Because the outer `maliciousGMWCircuitFamilyHybrid` step to `fsfeCircuitFamily` is exact
(`advantage_maliciousGMWCircuitFamilyCompose_dummy_eq`) and both Dolev–Strong slots add zero error
when `Cset.card ≤ t ∨ Cset = Finset.univ`, the composed error does not depend on `t`:

* **General threshold-admissible corruption sets.** When `Cset.card ≤ t ∨ Cset = Finset.univ` and
  `absorbAdversary Cset A Z κ z` makes at most `q` external calls
  (`ProbOracleComp.IsQueryBounded`, private coins uncharged), coin fixing
  (`exists_isQueryBounded_env_advantage_le`) yields a deterministic-coin program with at most `q`
  total calls (`OracleComp.IsQueryBounded`). Absorbing the outer hybrid via
  `isQueryBounded_absorbHybrid_maliciousGMWCircuitFamilyHybrid` produces at most
  `maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q` calls entering
  `authGMWWordProtocolOfDolevStrongBitOT`, giving the bound
  `maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n wIn wOut C κ q`.
* **Downward-closed corruption sets.** When `Cset.card ≤ t ∨ Cset = Finset.univ` and
  `∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset`, the string-OT error vanishes and the
  call-independent bound `authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ` holds for
  arbitrary (possibly unbounded) adversaries and environments.
* **Empty and full corruption sets.** When `Cset = ∅ ∨ Cset = Finset.univ`, no threshold premise on
  `t` and no call bound are needed: only `pairCount n` copies of the committed-AND soundness term
  `mulExtCap (authGMWPairCap (gmwCircuitFamilyCap n wIn wOut C)) κ * 2⁻¹ ^ κ` remain. For `n ≥ 2`,
  exact simulation is not claimed at `Cset = ∅` or `Cset = Finset.univ`.
* **At most one party (`n ≤ 1`).** For `n = 0` and `n = 1` (where `pairCount n = 0`), simulation is
  exact (`ProbComp.eval` equality) for every `t`, corruption set, arbitrary circuit family,
  adversary, environment, `κ`, and `z` (even though `authGMWOfBitOTBaseErr 1` stays strictly
  positive whenever `gmwCircuitFamilyCap` is positive).

Concrete emulation is indexed by the external-call count `q : ℕ` (`ProbOracleComp.IsQueryBounded`,
reusing `maliciousGMWCircuitFamilyCallTarget`) rather than `Computational.RuntimeBudget`, because
`Computational.RuntimeBudget` does not bound untruncated calls at non-downward-closed corruption
sets (`#10521`).

## Execution caps and removal of the call bound

`maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource` strengthens
`maliciousGMWCircuitFamilySteadyExecCutSource` via `Computational.Profile.andTester` with
`Cset.card ≤ t ∨ Cset = Finset.univ`, so its tester is
`HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z ∧ (Cset.card ≤ t ∨ Cset = Finset.univ)` (with no
`z`-uniform polynomial call bound, and independent of the adversary, circuit family, protocol, and
simulator). Against any uniform strict-PPT auxiliary-input sampler,
`hasPolyRequestCost_absorbAdversary` and `exists_polynomiallyBounded_calls_of_requestCost` yield a
polynomially bounded external-call schedule over the sampler's support, discharging the concrete
witness bound directly; `maliciousGMWCircuitFamily_execCut_of_witness` lifts the resulting witness
into `maliciousGMWCircuitFamilyExecCutTarget`. At non-downward-closed corruption sets within the
threshold, the uncapped and execution-capped source profiles are incomparable: the former admits
reply-feedback environments with polynomially many external calls, while the latter admits
strict-PPT environments whose call count grows polynomially with `z.length`.

Real-side `Computational.ExecCap`
(`execCap_maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_of_cost`) and both untruncated closed
strict-PPT output laws (`isPPT_ideal_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_of_cost` and
`isPPT_real_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_of_cost`) delegate to
`execCap_sfeFamily_of_cost`, `isPPT_ideal_exec_fsfeCircuitFamily_compSim_of_cost`, and
`isPPT_real_exec_sfeFamily_of_cost`. They hold for every threshold `t` and every static corruption
set (no threshold premise and no call bound), requiring only `Adversary.IsPPT` and
`AdversaryRequestCostBounded` on the adversary (not `SteadyAdversaryAdmissible`); the real-side cap
also omits `Environment.IsPPT`. Ideal-side `Computational.ExecCap` reuses
`execCap_fsfeCircuitFamily_of_cost` directly.

## Model boundary

Every result holds in this library's constant-party, single-session, static-corruption, pull-based,
monolithic-state, uniform strict-PPT word-port UC model, with zero computational hardness
assumptions. Neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor equivalence
with interactive Turing machine UC [Canetti2020] is claimed. The suffix
`_of_syncBarrier_of_card_le` marks both the retained synchronous barriers and the
corruption-threshold restriction.

* **No broadcast or commitment hybrids; synchronous barriers remain (`#1212`).** Neither
  `fMultiBCWord` nor either shared broadcast transcript remains. However, `authGMWHybridWordOfBC`
  retains monolithic synchronous `AuthGMWNetQ.finalizeWire` (branching directly on `i ∈ Cset`,
  implicitly relaying the input owner's `mpGMWPairLinIn` check, and updating all honest parties via
  `AuthGMWWordState.HybridState.setReadyAll`) and `Finset.Nonempty`-gated synchronous
  `AuthGMWNetQ.abort` (`AuthGMWWordState.HybridState.setAbortAll`, a no-op when `Cset = ∅`). Inside
  slot `1`, `multiHComHybridWordOfBC` retains `Finset.Nonempty`-gated synchronous
  `MultiHComNetQ.abort` (`MultiHComHybridWordState.setAbortAll`, a no-op when `Cset = ∅`). None of
  these barriers is derived from Dolev–Strong broadcast.
* **Local ideal hybrids and inline channels (`#1212`).** By
  `eval_exec_maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_eq_compose`, writing
  `cap := gmwCircuitFamilyCap n wIn wOut C`, both `DolevStrong.multiDSWordProtocol` slots expand
  into two separate local (non-global, simulator-emulated, not joint-state-merged) instances of
  `DolevStrong.fMultiSyncSigWord` with `t + 1` synchronous rounds and 1-bit payload cap
  (`multiBCBitMsgCap` and `multiHComBCMsgCap`): outer slot `0` at capacity `authGMWBCCap n cap`,
  and slot `1`'s inner slot `0` at capacity `multiHComBCCap n (authGMWMultiCap n cap)`. All
  remaining ideal subroutines (in `multiHComPairSubsOfBitOT` and `hComMulWordProtocolOfBitOT`) are
  local `fot Bool` in nested dynamic-SID sessions beneath each unordered pair `(pair0 e, pair1 e)`,
  in both directions (`pair0 e → pair1 e`, and party-swapped `pair1 e → pair0 e` via
  `hCom2BitOTWordProtocol`, with no OT reversal; `pair0 e → pair1 e` in `dynStringOTWordProtocol`).
  Authenticated point-to-point channels in `hComHybrid0Word`, `stringOTHybrid`, and
  `comAndHybridWord` are modeled inline, and challenge deliveries of `comAndHybridWord` and
  `hComMulHybridWord` accept adversary-supplied bit lists.
* **Fixed `(n, t)`, threshold, and constants (`#1212`, `#5285`).** `n` and `t` are fixed constants,
  not functions of `κ`. Closeness requires `Cset.card ≤ t ∨ Cset = Finset.univ` (at `t = n - 1` for
  `n ≥ 1`, `DolevStrong.card_le_pred_or_eq_univ` covers every corruption set). Implicit strict-PPT
  constants are exponential in `n * (t + 2)` via `DolevStrong.dsGrowthConst`, because
  `DolevStrong.dsHybrid` omits the two-value relay cap and per-round deduplication of
  [DolevStrong1983], §4, Theorem 3; no quadratic communication bound is claimed. Ports, profiles,
  strict-PPT certificates, execution caps, output laws, and emulation theorems require `[NeZero n]`
  (at `n = 0`, `Fin 0 × SFEInput (List Bool)` and `AuthGMWOfDolevStrongBitOTSubBackQ 0 0` are empty,
  so no total `WordPort` exists). The dual-slot expansion, pointwise bounds, `n ≤ 1` exactness, and
  negligibility hold for every `n : ℕ` (including `n = 0` and `n = 1`) and arbitrary (possibly
  non-uniform) circuit families.
* **Adversaries (`#5293`).** The three source profiles restrict general adversaries to
  `SteadyAdversaryAdmissible` so that `compSim` preserves `Adversary.IsPPT`; `dummyAdversary` is
  eligible and receives direct witnesses without a `SteadyAdversaryAdmissible` premise. Pointwise
  bounds, the dual-slot expansion, and `n ≤ 1` exactness hold for all (possibly unbounded)
  adversaries. Real-side `Computational.ExecCap` and both closed output laws require only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded`.
* **Environments and auxiliary input (`#10521`).** `maliciousGMWCircuitFamilyTarget` and
  `maliciousGMWCircuitFamilyCallTarget` impose no `Computational.ExecCap`. `HasPolyRequestCost`
  bounds total `WordInterface.requestCost` over all reply sequences, not only reachable ones,
  excluding reply-feedback environments. `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice, while pointwise bounds hold for every
  `z : List Bool`.
* **Computability and imports.** `maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT`,
  `maliciousGMWCircuitFamilySimOfDolevStrongBitOT`, and
  `maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource` are computable Lean definitions
  (not marked `noncomputable`). `maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort`,
  `maliciousGMWCircuitFamilyOfDolevStrongBitOTErr`, and the two `Computational.Profile` definitions
  are `noncomputable`, inheriting from `authGMWOfDolevStrongBitOTRealNetPort` and `ℝ≥0`. This module
  uses no `import all` and does not import (directly or transitively) the fixed-circuit
  `MaliciousGMW.Certificates`, `MaliciousGMW.SimStep`, or `MaliciousGMW.Realize`.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort`: statically routed real-world network
  word port (`n ≥ 1`, independent of `t`).
* `maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT`: computable composed protocol over two
  separate local `DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool`.
* `maliciousGMWCircuitFamilySimOfDolevStrongBitOT`: computable composed straight-line
  dummy-adversary simulator, fixed from `(n, t, wIn, wOut, C)` before the control port, adversary,
  corruption set, environment, and auxiliary-input sampler.
* `maliciousGMWCircuitFamilyOfDolevStrongBitOTErr`: external-call-indexed statistical error
  (independent of `t`).
* `maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource`,
  `maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource`,
  `maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource`: uncapped asymptotic,
  external-call-indexed, and request-cost-bounded execution-cut threshold-`t` source profiles
  (reusing `maliciousGMWCircuitFamilyTarget`, `maliciousGMWCircuitFamilyCallTarget`, and
  `maliciousGMWCircuitFamilyExecCutTarget` as targets).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource_eligible_dummy`: `dummyAdversary`
  eligibility.
* `eval_exec_maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_eq_compose`: exact dual-slot
  execution expansion into `DolevStrong.multiDSHybrid` over `DolevStrong.fMultiSyncSigWord`.
* `advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le`,
  `advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le_of_exact`,
  `advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le_of_empty_or_univ`,
  `advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_compSim_le`,
  `advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_compSim_le_of_exact`,
  `advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_compSim_le_of_empty_or_univ`,
  `eval_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_eq_of_le_one`,
  `eval_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_eq_of_le_one`,
  `negligible_maliciousGMWCircuitFamilyOfDolevStrongBitOTErr`: pointwise bounds, exact `n ≤ 1`
  execution equalities, and negligibility (all `n : ℕ`, including `n = 0`).
* `maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_isPPT`,
  `maliciousGMWCircuitFamilySimOfDolevStrongBitOT_isPPT`,
  `isPPT_compSim_maliciousGMWCircuitFamilySimOfDolevStrongBitOT`: uniform strict-PPT certificates
  for the protocol, simulator, and composition with `SteadyAdversaryAdmissible` adversaries.
* `maliciousGMWCircuitFamilyOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le`,
  `maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_concreteWitness_of_syncBarrier_of_card_le`,
  `maliciousGMWCircuitFamilyOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le`,
  `maliciousGMWCircuitFamilyOfDolevStrongBitOT_witness_of_syncBarrier_of_card_le`,
  `maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_witness_of_syncBarrier_of_card_le`,
  `maliciousGMWCircuitFamilyOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le`: uncapped
  external-call-indexed concrete and asymptotic emulation of `fsfeCircuitFamily`.
* `maliciousGMWCircuitFamilyOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le`,
  `maliciousGMWCircuitFamilyOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le`,
  `maliciousGMWCircuitFamilyOfDolevStrongBitOT_emulatesOn_execCut_of_syncBarrier_of_card_le`,
  `execCap_maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_of_cost`,
  `isPPT_ideal_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_of_cost`,
  `isPPT_real_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_of_cost`: emulation into
  `maliciousGMWCircuitFamilyExecCutTarget` without a call-bound clause, plus steadiness-free and
  threshold-free real-side `Computational.ExecCap` and closed strict-PPT output laws.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22): UC
  emulation and hybrid composition framework context, adapted to this library's word-port model.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party Boolean-circuit
  evaluation background.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3–7.5.4 (pp. 708–728) treat malicious multi-party security
  with abort via the GMW zero-knowledge compiler (this construction instead uses committed
  authenticated shares).
* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Port, composed protocol, simulator, error bound, and threshold UC profiles -/

/-- Statically routed real-world network word port of
`maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT` (`n ≥ 1`, independent of `t`), pairing
`sfeFamilyPartyPort n` with the outer `Unit` hybrid channel and
`authGMWOfDolevStrongBitOTRealNetPort n`. -/
noncomputable abbrev maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort (n : ℕ) [NeZero n] :=
  maliciousGMWCircuitFamilyComposeRealNetPort n (authGMWOfDolevStrongBitOTRealNetPort n)

section Compose

variable (n t : ℕ) (wIn wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))

/-- Library construction (no cited definition; intermediate step of `#1212`): computable uniform
circuit-family `n`-party malicious GMW protocol composing
`maliciousGMWCircuitFamilyHybrid n wIn wOut C` with
`authGMWWordProtocolOfDolevStrongBitOT n t (gmwCircuitFamilyCap n wIn wOut C)`. Its only ideal
subroutines are two separate local instances of `DolevStrong.fMultiSyncSigWord` and local
bidirectional `fot Bool`; no `fMultiBCWord`, shared broadcast transcript, `fMultiHComWord`,
`fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or `fMulOTWord` remains. Retains the synchronous
`AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` barriers. -/
@[expose] def maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT :
    Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) :=
  maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C
    (authGMWWordProtocolOfDolevStrongBitOT n t)

/-- Library construction (no cited definition; intermediate step of `#1212`): computable
straight-line dummy-adversary simulator for `maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT`
against `fsfeCircuitFamily`, layering `maliciousGMWCircuitFamilySim` over `hybridSim` of
`authGMWWordSimOfDolevStrongBitOT n t` at capacity `gmwCircuitFamilyCap n wIn wOut C`. Fixed before
the control port, adversary, corruption set, environment, and auxiliary-input sampler. -/
@[expose] def maliciousGMWCircuitFamilySimOfDolevStrongBitOT :
    Adversary n (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n))
      (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n) :=
  maliciousGMWCircuitFamilyComposeSim n wIn wOut C (authGMWWordSimOfDolevStrongBitOT n t)

/-- Statistical error of `maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C`
against `fsfeCircuitFamily n wIn wOut C` when `q` external calls enter the composition (independent
of `t`, since both Dolev–Strong slots add zero error): `authGMWOfDolevStrongBitOTErr` at capacity
`gmwCircuitFamilyCap n wIn wOut C` and absorbed call count
`maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q`. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfDolevStrongBitOTErr (κ q : ℕ) : ℝ≥0 :=
  authGMWOfDolevStrongBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
    (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ q)

/-- Library construction (no cited definition; intermediate step of `#1212`): uncapped threshold-`t`
asymptotic source profile of `maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT` over control port
`ctl`. Adversaries are `SteadyAdversaryAdmissible` (`#5293`), static corruption sets satisfy
`Cset.card ≤ t ∨ Cset = Finset.univ`, and when `Cset` is not downward closed,
`absorbAdversary Cset A Z` must obey a `z`-uniform polynomial external-call bound
(`ProbOracleComp.IsQueryBounded`, private coins uncharged; `#10521`). -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR :=
  { maliciousGMWCircuitFamilySteadySource n (authGMWOfDolevStrongBitOTRealNetPort n) ctl with
    tester := fun A Cset Z => (Cset.card ≤ t ∨ Cset = Finset.univ) ∧
      ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
        ∃ pZ : Polynomial ℕ, ∀ κ z,
          ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) (pZ.eval κ)) }

/-- Library construction (no cited definition): computable form of
`maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource n t ctl` indexed by the external-call
count `q : ℕ` (`ProbOracleComp.IsQueryBounded`, private coins uncharged) of
`absorbAdversary Cset A Z` when `Cset` is not downward closed (`#10521`). -/
@[expose] def maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR ℕ where
  adversary := (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource n t ctl).Eligible ctl
  tester κ q A Cset Z draw := (Cset.card ≤ t ∨ Cset = Finset.univ) ∧
    ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
      ∀ z ∈ (draw κ).eval.support,
        ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q)

/-- Library construction (no cited definition; `#1212`, `#5293`, `#10521`): execution-capped
threshold-`t` source profile for `maliciousGMWCircuitFamilyExecCutTarget`, conjoining
`Cset.card ≤ t ∨ Cset = Finset.univ` onto `maliciousGMWCircuitFamilySteadyExecCutSource` via
`Computational.Profile.andTester`. Its tester is
`HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z ∧ (Cset.card ≤ t ∨ Cset = Finset.univ)`, with no
separate call-bound clause for any corruption set. -/
@[expose] noncomputable def maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource
    [NeZero n] {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR :=
  (maliciousGMWCircuitFamilySteadyExecCutSource n
    (authGMWOfDolevStrongBitOTRealNetPort n) ctl).andTester
    fun _ Cset _ => Cset.card ≤ t ∨ Cset = Finset.univ

/-- `dummyAdversary` is eligible in `maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource`
(and definitionally in `maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource`) over
`maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n`. -/
theorem maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource_eligible_dummy [NeZero n] :
    (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource n t
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n)).Eligible
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n) (dummyAdversary n _ _) :=
  maliciousGMWCircuitFamilySteadySource_eligible_dummy n (authGMWOfDolevStrongBitOTRealNetPort n)

/-! ### Dual-slot expansion, pointwise statistical bounds, and boundary cases -/

/-- Exact execution-law equality expanding both `DolevStrong.multiDSWordProtocol` instances (outer
slot `0` and slot `1`'s inner slot `0`) of
`maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C` into
`DolevStrong.multiDSHybrid` composed with separate local ideal `DolevStrong.fMultiSyncSigWord`
instances. Together with `multiHComPairSubsOfBitOT` and `hComMulWordProtocolOfBitOT` (composed over
`fot Bool`), only `DolevStrong.fMultiSyncSigWord` and `fot Bool` remain as ideal subroutines. Holds
for every `n : ℕ` (including `n = 0` and `n = 1`), `t`, arbitrary (possibly non-uniform) circuit
family `C`, adversary `A`, static corruption set `Cset` (no threshold premise), environment `Z`,
`κ`, and `z`. -/
theorem eval_exec_maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_eq_compose
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    let cap := gmwCircuitFamilyCap n wIn wOut C
    (exec (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C) A Cset Z κ z).eval =
      (exec (compose (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
        (composeHetFamily (authGMWHybridWordOfBC n cap)
          (singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
            (compose (multiDSHybrid n t (authGMWBCCap n cap) multiBCBitMsgCap)
              (fMultiSyncSigWord n (t + 1) (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol)
            (singleSlotProto (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
              (composeHetFamily (multiHComHybridWordOfBC n (authGMWMultiCap n cap))
                (singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
                  (compose (multiDSHybrid n t (multiHComBCCap n (authGMWMultiCap n cap))
                      multiHComBCMsgCap)
                    (fMultiSyncSigWord n (t + 1) (multiHComBCCap n (authGMWMultiCap n cap))
                      multiHComBCMsgCap).toProtocol)
                  (multiHComPairSubsOfBitOT n (authGMWMultiCap n cap))))
              fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
                (pair0 e) (pair1 e) (pair0_ne_pair1 e))))) A Cset Z κ z).eval := by
  dsimp only
  rw [exec_eq_exec_dummy, maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT,
    maliciousGMWCircuitFamilyComposeProtocol, exec_compose_dummy,
    eval_exec_authGMWWordProtocolOfDolevStrongBitOT_eq_compose, ← exec_compose_dummy,
    ← exec_eq_exec_dummy]

/-- Intermediate step of `#1212` (retains synchronous `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` barriers over two separate local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool`; pull-based word-port
model, not ITM UC [Canetti2020], and neither `Computational.Realizes` nor
`Computational.BoundedEmulation`): for every `n : ℕ` (including `n = 0`), `t`, arbitrary circuit
family `C`, static corruption set with `Cset.card ≤ t ∨ Cset = Finset.univ`, and environment `Z`
making at most `q` external calls (`ProbOracleComp.IsQueryBounded`, private coins uncharged), the
dummy-adversary distinguishing advantage against `fsfeCircuitFamily` is at most
`maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n wIn wOut C κ q`. -/
theorem advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le
    {Cset : Finset (Fin n)} (hC : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)))
    (κ q : ℕ) (z : List Bool) (hq : ProbOracleComp.IsQueryBounded (Z κ z) q) :
    advantage (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol (dummyAdversary n _ _)
        (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) Cset Z κ z ≤
      maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n wIn wOut C κ q := by
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ Cset Z hq
  have habs := isQueryBounded_absorbHybrid_maliciousGMWCircuitFamilyHybrid n wIn wOut C Cset
    (Z := fun _ _ => prog) (κ := κ) (z := z) hprog
  refine hle.trans ((advantage_maliciousGMWCircuitFamilyCompose_dummy_eq n wIn wOut C _ _ Cset
    (fun _ _ => prog) κ z).trans_le ?_)
  refine advantage_authGMWWordOfDolevStrongBitOT_compSim_le t _ (dummyAdversary n _ _) hC _ κ _ z ?_
  rw [absorbAdversary_dummy]
  exact habs.of_le fun op => by cases op <;> simp

/-- Intermediate step of `#1212` (same synchronous-barrier and local-hybrid model boundary as
`advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le`; not ITM UC [Canetti2020]): when
`Cset.card ≤ t ∨ Cset = Finset.univ` and `Cset` is downward closed, the string-OT error vanishes and
the dummy-adversary advantage is at most
`authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ` for every `n : ℕ` (including `n = 0`)
and every (possibly unbounded) environment `Z`, with no call bound. -/
theorem advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le_of_exact
    {Cset : Finset (Fin n)} (hC : Cset.card ≤ t ∨ Cset = Finset.univ)
    (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol (dummyAdversary n _ _)
        (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ :=
  (advantage_maliciousGMWCircuitFamilyCompose_dummy_eq n wIn wOut C _ _ Cset Z κ z).trans_le
    (advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_exact t _ (dummyAdversary n _ _) hC
      hdown _ κ z)

/-- Intermediate step of `#1212` (same synchronous-barrier and local-hybrid model boundary as
`advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le`; not ITM UC [Canetti2020]): when
`Cset = ∅ ∨ Cset = Finset.univ`, for every `n : ℕ` (including `n = 0`), every `t` (no threshold
premise), and every (possibly unbounded) environment `Z` (no call bound), only the `pairCount n`
committed-AND soundness terms remain. Exact simulation is not claimed for `n ≥ 2`. -/
theorem advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le_of_empty_or_univ
    {Cset : Finset (Fin n)} (hC : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol (dummyAdversary n _ _)
        (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) Cset Z κ z ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap n wIn wOut C)) κ : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ κ) :=
  (advantage_maliciousGMWCircuitFamilyCompose_dummy_eq n wIn wOut C _ _ Cset Z κ z).trans_le
    (advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_empty_or_univ t _ (dummyAdversary n _ _)
      hC _ κ z)

variable {AdvQ AdvR : Type}
  (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) AdvQ AdvR)

/-- Intermediate step of `#1212` (same synchronous-barrier and local-hybrid model boundary as
`advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le`; not ITM UC [Canetti2020]): general
(possibly unbounded) adversary `A` with simulator
`compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A`, when
`Cset.card ≤ t ∨ Cset = Finset.univ` and `absorbAdversary Cset A Z κ z` makes at most `q` external
calls (`ProbOracleComp.IsQueryBounded`, private coins uncharged). -/
theorem advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_compSim_le
    {Cset : Finset (Fin n)} (hC : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ q : ℕ) (z : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A) Cset Z κ z ≤
      maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n wIn wOut C κ q :=
  (advantage_compSim ..).trans_le
    (advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le n t wIn wOut C hC _ κ q z hq)

/-- Intermediate step of `#1212` (same synchronous-barrier and local-hybrid model boundary as
`advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le`; not ITM UC [Canetti2020]):
call-independent bound for an arbitrary (possibly unbounded) adversary `A` and environment `Z` when
`Cset.card ≤ t ∨ Cset = Finset.univ` and `Cset` is downward closed. -/
theorem advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_compSim_le_of_exact
    {Cset : Finset (Fin n)} (hC : Cset.card ≤ t ∨ Cset = Finset.univ)
    (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ :=
  (advantage_compSim ..).trans_le
    (advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le_of_exact n t wIn wOut C hC hdown
      _ κ z)

/-- Intermediate step of `#1212` (same synchronous-barrier and local-hybrid model boundary as
`advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le`; not ITM UC [Canetti2020]):
threshold-free, call-independent committed-AND bound for an arbitrary (possibly unbounded)
adversary `A` and environment `Z` when `Cset = ∅ ∨ Cset = Finset.univ`. Exact simulation is not
claimed for `n ≥ 2`. -/
theorem advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_compSim_le_of_empty_or_univ
    {Cset : Finset (Fin n)} (hC : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A) Cset Z κ z ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap n wIn wOut C)) κ : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ κ) :=
  (advantage_compSim ..).trans_le
    (advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le_of_empty_or_univ n t wIn wOut C
      hC _ κ z)

end Compose

/-- Intermediate step of `#1212` (same synchronous-barrier and local-hybrid model boundary as
`advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le`; not ITM UC [Canetti2020]): for
`n ≤ 1` (`n = 0` or `n = 1`, where `pairCount n = 0`), simulation of `dummyAdversary` by
`maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C` is exact for every `t`, arbitrary
circuit family `C`, corruption set `Cset`, environment `Z`, `κ`, and `z`. -/
theorem eval_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_eq_of_le_one {n : ℕ}
    (hn : n ≤ 1) (t : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)))
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
        (dummyAdversary n _ _) Cset Z κ z).eval =
      (exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) Cset Z κ z).eval := by
  rw [maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT,
    maliciousGMWCircuitFamilyComposeProtocol, exec_compose_dummy,
    eval_exec_authGMWWordOfDolevStrongBitOT_dummy_eq_of_le_one hn,
    ← eval_exec_compose_hybridSim,
    maliciousGMWCircuitFamilySimOfDolevStrongBitOT, maliciousGMWCircuitFamilyComposeSim]
  exact eval_exec_maliciousGMWCircuitFamily_compSim_eq n wIn wOut C _ Cset Z κ z

/-- Intermediate step of `#1212` (same synchronous-barrier and local-hybrid model boundary as
`advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le`; not ITM UC [Canetti2020]): for
`n ≤ 1` (`n = 0` or `n = 1`, where `pairCount n = 0`), simulation of any (possibly unbounded)
adversary `A` by `compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A` is
exact for every `t`, arbitrary circuit family `C`, corruption set `Cset`, environment `Z`, `κ`, and
`z`. -/
theorem eval_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_eq_of_le_one {n : ℕ}
    (hn : n ≤ 1) (t : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
        A Cset Z κ z).eval =
      (exec (fsfeCircuitFamily n wIn wOut C).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A)
        Cset Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compSim]
  exact eval_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_eq_of_le_one hn t wIn wOut C
    Cset (absorbAdversary Cset A Z) κ z

/-- `maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n wIn wOut C κ (q κ)` is negligible for every
`n : ℕ` (including `n = 0`) whenever the wire capacity and external-call schedule `q` are
polynomially bounded. No separate hypothesis on `wOut` is needed because `n * wOut κ` is bounded by
`gmwCircuitFamilyCap n wIn wOut C κ`. -/
theorem negligible_maliciousGMWCircuitFamilyOfDolevStrongBitOTErr (n : ℕ) {wIn wOut q : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap n wIn wOut C))
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n wIn wOut C κ (q κ)) :=
  negligible_authGMWOfDolevStrongBitOTErr n hcap
    (polynomiallyBounded_maliciousGMWCircuitFamilyComposeCalls n C hcap hq)

/-! ### Uniform strict PPT for the composed protocol and simulators -/

section Uniform

variable (n t : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) AdvQ AdvR}
include hwIn hC

/-- `maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C` is uniform strict PPT for
every fixed `n ≥ 1`, `t : ℕ`, unary-to-unary polynomial-time `wIn`, and polynomial-time computable
circuit family `C` (with implicit constants exponential in `n * (t + 2)` from
`DolevStrong.dsGrowthConst`; word-port model, not ITM UC [Canetti2020]). -/
theorem maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_isPPT :
    (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C).IsPPT
      (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfDolevStrongBitOTRealNetPort n)) :=
  maliciousGMWCircuitFamilyComposeProtocol_isPPT n C hwIn hC
    (authGMWWordProtocolOfDolevStrongBitOT_isPPT n t
      (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC))

/-- `maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C` is uniform strict PPT over
`sfeFamilyIdealNetPort n` and `maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n` for every
fixed `n ≥ 1`, `t : ℕ`, unary-to-unary polynomial-time `wIn`, and polynomial-time computable circuit
family `C` (with implicit constants exponential in `n * (t + 2)` from
`DolevStrong.dsGrowthConst`; word-port model, not ITM UC [Canetti2020]). -/
theorem maliciousGMWCircuitFamilySimOfDolevStrongBitOT_isPPT :
    (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C).IsPPT
      (sfeFamilyIdealNetPort n) (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n) :=
  maliciousGMWCircuitFamilyComposeSim_isPPT n C hwIn hC
    (authGMWWordSimOfDolevStrongBitOT_isPPT n t
      (computableInPolyTime_gmwCircuitFamilyCap_unary n hwIn hC))

/-- Every `SteadyAdversaryAdmissible` real-world adversary `A` (`#5293`) compiles to the uniform
strict-PPT simulator `compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A`
over `sfeFamilyIdealNetPort n`. -/
theorem isPPT_compSim_maliciousGMWCircuitFamilySimOfDolevStrongBitOT
    (hA : SteadyAdversaryAdmissible
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n) ctl A) :
    (compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A).IsPPT
      (sfeFamilyIdealNetPort n) ctl :=
  hA.isPPT_compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT_isPPT n t C hwIn hC)

/-! ### Uncapped external-call-indexed concrete and asymptotic emulation -/

variable (ctl)

/-- Intermediate synchronous-barrier step of `#1212` over two separate local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (threshold
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` source `#5293`, external-call
index when `Cset` is not downward closed, uncapped target `#10521`; neither `Computational.Realizes`
nor `Computational.BoundedEmulation` nor ITM UC [Canetti2020]): external-call-indexed
`Computational.ConcreteWitness` pairing every eligible `A` with
`compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A` against
`fsfeCircuitFamily`. -/
theorem maliciousGMWCircuitFamilyOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
    (hA : (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource n t ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource n t ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A)
      (fun _ q => q) (maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n wIn wOut C) where
  eligible := ⟨isPPT_compSim_maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t C hwIn hC hA.2,
    trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q _ Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.2.elim
      (fun hdown => (advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_compSim_le_of_exact
        n t wIn wOut C A h.1 hdown Z κ z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_compSim_le
        n t wIn wOut C A h.1 Z κ q z (hq z hz)

/-- Intermediate synchronous-barrier step of `#1212` (same model boundary as
`maliciousGMWCircuitFamilyOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le`, with no
`SteadyAdversaryAdmissible` premise; not ITM UC [Canetti2020]): external-call-indexed
`Computational.ConcreteWitness` pairing `dummyAdversary` directly with
`maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C`. -/
theorem maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_concreteWitness_of_syncBarrier_of_card_le
    : Computational.ConcreteWitness
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource n t
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n))
      (maliciousGMWCircuitFamilyCallTarget n
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n))
      (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C)
      (fun _ q => q) (maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n wIn wOut C) :=
  have w := maliciousGMWCircuitFamilyOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
    n t C hwIn hC _
    (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource_eligible_dummy n t)
  ⟨⟨maliciousGMWCircuitFamilySimOfDolevStrongBitOT_isPPT n t C hwIn hC, trivial⟩,
    fun _ _ _ _ _ _ => trivial, fun κ q Cset Z draw h => by
      simpa only [Computational.sampled, exec_compSim, absorbAdversary_dummy] using
        w.bound κ q Cset Z draw h⟩

/-- Intermediate synchronous-barrier step of `#1212` over two separate local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (threshold
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` source `#5293`, external-call
index when `Cset` is not downward closed, uncapped target `#10521`; neither `Computational.Realizes`
nor `Computational.BoundedEmulation` nor ITM UC [Canetti2020]): external-call-indexed
`Computational.ConcreteEmulates` of `fsfeCircuitFamily` with adversary-uniform error
`maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n wIn wOut C`. -/
theorem maliciousGMWCircuitFamilyOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le :
    Computational.ConcreteEmulates
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource n t ctl)
      (maliciousGMWCircuitFamilyCallTarget n ctl)
      (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (fun _ q => q) (maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n wIn wOut C) :=
  fun _ hA => ⟨_,
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
      n t C hwIn hC ctl hA⟩

/-- Intermediate synchronous-barrier step of `#1212` (same model boundary as
`maliciousGMWCircuitFamilyOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le`; uncapped
target `#10521`, not ITM UC [Canetti2020]): asymptotic `Computational.Witness` pairing every
eligible `A` with `compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A`. -/
theorem maliciousGMWCircuitFamilyOfDolevStrongBitOT_witness_of_syncBarrier_of_card_le
    (hA : (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource n t ctl).Eligible ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A) :=
  have w := maliciousGMWCircuitFamilyOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
    n t C hwIn hC ctl hA
  have hcap := polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC
  ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => hZ.2.2.elim
    (fun hdown => negligible_of_le
      (negligible_maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n C hcap (.const 0))
      fun κ => w.bound κ 0 Cset Z draw ⟨hZ.2.1, .inl hdown⟩)
    fun ⟨pZ, hpZ⟩ => negligible_of_le
      (negligible_maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n C hcap (by fun_prop))
      fun κ => w.bound κ (pZ.eval κ) Cset Z draw ⟨hZ.2.1, .inr fun z _ => hpZ κ z⟩⟩

/-- Intermediate synchronous-barrier step of `#1212` (same model boundary as
`maliciousGMWCircuitFamilyOfDolevStrongBitOT_witness_of_syncBarrier_of_card_le`, with no
`SteadyAdversaryAdmissible` premise; not ITM UC [Canetti2020]): asymptotic `Computational.Witness`
pairing `dummyAdversary` directly with
`maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C`. -/
theorem maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_witness_of_syncBarrier_of_card_le :
    Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n)
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource n t
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n))
      (maliciousGMWCircuitFamilyTarget n _ _)
      (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) :=
  have w := maliciousGMWCircuitFamilyOfDolevStrongBitOT_witness_of_syncBarrier_of_card_le
    n t C hwIn hC _
    (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource_eligible_dummy n t)
  ⟨⟨maliciousGMWCircuitFamilySimOfDolevStrongBitOT_isPPT n t C hwIn hC, trivial⟩,
    fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ =>
      (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun _ _ => by
        rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Intermediate synchronous-barrier step of `#1212` over two separate local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (threshold
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` source `#5293`, polynomial
external-call bound when `Cset` is not downward closed, uncapped target `#10521`; neither
`Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): asymptotic
uniform strict-PPT `Computational.EmulatesOn` of `fsfeCircuitFamily` for every fixed `n ≥ 1`,
`t : ℕ`, and uniform circuit family `(hwIn, hC)`. -/
theorem maliciousGMWCircuitFamilyOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR)
      (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  fun _ hA => ⟨_,
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_witness_of_syncBarrier_of_card_le
      n t C hwIn hC ctl hA⟩

/-! ### `Profile.execCut` emulation, execution caps, and closed execution PPT -/

/-- Intermediate synchronous-barrier step of `#1212` over two separate local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (threshold
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` source `#5293`,
`HasPolyRequestCost` environments with no separate call-bound clause `#10521`; neither
`Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): asymptotic
`Computational.Witness` pairing every eligible `A` with
`compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A` into
`maliciousGMWCircuitFamilyExecCutTarget`. -/
theorem maliciousGMWCircuitFamilyOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le
    (hA : (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource n t ctl).Eligible
      ctl A) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      A (compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A) := by
  have w := maliciousGMWCircuitFamilyOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
    n t C hwIn hC ctl hA
  refine maliciousGMWCircuitFamily_execCut_of_witness n
    (polynomiallyBounded_gmwCircuitFamily_wOut n hC)
    (src := maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource n t ctl)
    ⟨w.eligible, fun _ _ hZ => ⟨hZ.1, trivial⟩, fun Cset Z hZ draw hdraw => ?_⟩
    fun _ _ h => ⟨h, h.1⟩
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n) ctl
      hA.2.requestCostBounded Cset Z hZ.2.1) hdraw
  exact negligible_of_le (negligible_maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n C
    (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC) hq)
    fun κ => w.bound κ (q κ) Cset Z draw ⟨hZ.2.2, .inr (hcalls κ)⟩

/-- Intermediate synchronous-barrier step of `#1212` (same model boundary as
`maliciousGMWCircuitFamilyOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le`, with no
`SteadyAdversaryAdmissible` premise and no separate call-bound clause; not ITM UC [Canetti2020]):
`maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C` directly simulates `dummyAdversary`
into `maliciousGMWCircuitFamilyExecCutTarget` (`#10521`). -/
theorem maliciousGMWCircuitFamilyOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le
    : Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n)
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource n t
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n))
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n))
      (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) :=
  have w := maliciousGMWCircuitFamilyOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le
    n t C hwIn hC _
    (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource_eligible_dummy n t)
  maliciousGMWCircuitFamily_execCut_of_witness n (polynomiallyBounded_gmwCircuitFamily_wOut n hC)
    (src := maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource n t _)
    ⟨⟨maliciousGMWCircuitFamilySimOfDolevStrongBitOT_isPPT n t C hwIn hC, trivial⟩,
      fun _ _ hZ => ⟨hZ.1, trivial⟩, fun Cset Z hZ =>
        (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun _ _ => by
          rw [exec_compSim, absorbAdversary_dummy])⟩
    fun _ _ h => ⟨h, h.1⟩

/-- Intermediate synchronous-barrier step of `#1212` over two separate local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (threshold
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` source `#5293`,
`HasPolyRequestCost` environments with no separate call-bound clause; neither
`Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): uniform
strict-PPT `Computational.EmulatesOn` of `fsfeCircuitFamily` into
`maliciousGMWCircuitFamilyExecCutTarget`, whose tests require the untruncated ideal execution to
stay within `Computational.ExecCap` (`#10521`). -/
theorem maliciousGMWCircuitFamilyOfDolevStrongBitOT_emulatesOn_execCut_of_syncBarrier_of_card_le :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource n t ctl)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol :=
  fun _ hA => ⟨_,
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le
      n t C hwIn hC ctl hA⟩

variable {ctl}
  (hA : A.IsPPT (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n) ctl)
  (hcostA : AdversaryRequestCostBounded
    (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n) ctl A)
  (Cset : Finset (Fin n))
  {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
include hA hcostA

/-- Real-side `Computational.ExecCap` of `maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT` for
every threshold `t` and every static corruption set `Cset` (no threshold premise), every strict-PPT
`AdversaryRequestCostBounded` adversary `A` (`SteadyAdversaryAdmissible` is not needed), and every
`HasPolyRequestCost` environment `Z` (neither `Environment.IsPPT` nor a call bound is needed;
`#10521`). Assumes `(hwIn, hC)` to reuse `execCap_sfeFamily_of_cost`. The ideal-side counterpart is
`execCap_fsfeCircuitFamily_of_cost`. -/
theorem execCap_maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_of_cost
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z) :
    Computational.ExecCap (sfeFamilyPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfDolevStrongBitOTRealNetPort n))
      ctl (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C) A Cset Z :=
  execCap_sfeFamily_of_cost n
    (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_isPPT n t C hwIn hC) hA hcostA Cset hZ

variable (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
  (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z)
include hZ hcostZ

/-- The untruncated ideal execution of `fsfeCircuitFamily` with
`compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A` has a uniform strict-PPT
output law in `(1^κ, z)` for every threshold `t` and every static corruption set `Cset` (no
threshold premise), every strict-PPT `AdversaryRequestCostBounded` adversary `A`, and every
strict-PPT `HasPolyRequestCost` environment `Z` (`#10521`; word-port model, not ITM UC
[Canetti2020]). Neither `SteadyAdversaryAdmissible` nor a call bound is needed: `A` is absorbed into
`Z` via `exec_compSim`. -/
theorem isPPT_ideal_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_of_cost :
    IsPPT encBool (fun κ z => exec (fsfeCircuitFamily n wIn wOut C).toProtocol
      (compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A) Cset Z κ z) :=
  isPPT_ideal_exec_fsfeCircuitFamily_compSim_of_cost n C
    (ComputableInPolyTime.unary_to_binary.comp hwIn) hC
    (maliciousGMWCircuitFamilySimOfDolevStrongBitOT_isPPT n t C hwIn hC) hA hcostA Cset hZ hcostZ

/-- The untruncated real execution of `maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT` has a
uniform strict-PPT output law in `(1^κ, z)` for every threshold `t` and every static corruption set
`Cset` (no threshold premise), every strict-PPT `AdversaryRequestCostBounded` adversary `A`, and
every strict-PPT `HasPolyRequestCost` environment `Z` (`#10521`; word-port model, not ITM UC
[Canetti2020]). Neither `SteadyAdversaryAdmissible` nor a call bound is needed. -/
theorem isPPT_real_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_of_cost :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C) A Cset Z κ z) :=
  isPPT_real_exec_sfeFamily_of_cost n
    (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_isPPT n t C hwIn hC) hA hcostA Cset hZ
    hcostZ

end Uniform

end Cslib.Crypto.Protocols.UC

end
