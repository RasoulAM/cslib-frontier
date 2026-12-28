/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfDolevStrong
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Realize
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Broadcast-Free `n`-Party Malicious GMW over Dolev–Strong

Intermediate step toward `#1212` and `#10521` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, uniform `poly(n, wIn, wOut, |C|)` circuit-family security `#5285`,
a point-to-point-channel realization, and interactive Turing machine UC [Canetti2020]; `#1212`,
`#5285`, `#5293`, and `#10521` remain open).

The outer malicious-GMW hybrid `maliciousGMWAuthHybrid n wIn wOut C` evaluates a fixed Boolean
circuit `C` among `n` parties by calling `fAuthGMWWord`. This module answers those calls with
`authGMWWordProtocolOfDolevStrong n t (gmwCap n wIn wOut C)` — replacing the explicit slot-`0`
ideal broadcast functionality `fMultiBCWord` of `authGMWWordProtocolOfBC` with the multi-session,
multi-sender, bounded-payload Dolev–Strong protocol
`DolevStrong.multiDSWordProtocol n t (authGMWBCCap n (gmwCap n wIn wOut C)) multiBCBitMsgCap` — and
proves that the composite `maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C` emulates
`fsfe (MPC.circuitFunctionality n wIn wOut C)` for static corruption sets satisfying
`Cset.card ≤ t ∨ Cset = Finset.univ`, both into the uncapped target `maliciousGMWAuthTarget` and
into the `Computational.Profile.execCut` target `maliciousGMWAuthExecCutTarget`, with closed
strict-PPT output laws for both untruncated executions.

Neither `fMultiBCWord` nor the shared broadcast transcript `AuthGMWWordState.HybridState.pub`
remains: all three one-bit authenticated-GMW broadcast message kinds (`AuthGMWBCKey.syncChallenge`,
`AuthGMWBCKey.syncResponse`, `AuthGMWBCKey.openReady`) travel through
`DolevStrong.multiDSWordProtocol` in slot `0`. By
`eval_exec_maliciousGMWWordProtocolOfDolevStrong_eq_compose`, slot `0` is execution-equal to
`DolevStrong.multiDSHybrid` composed with local ideal `DolevStrong.fMultiSyncSigWord` (at `t + 1`
synchronous rounds per broadcast session and payload bit-length cap `1`), while slot `1` remains
local ideal `fMultiHComWord` and tail slots `e + 2` remain pairwise-embedded local ideal
`fHComMulWord` sessions.

The straight-line simulator `maliciousGMWWordSimOfDolevStrong n t wIn wOut C` lifts
`authGMWWordSimOfDolevStrong n t (gmwCap n wIn wOut C)` past the outer network via `hybridSim` and
runs it beneath `maliciousGMWAuthSim n wIn wOut C`. It is fixed by `(n, t, wIn, wOut, C)` before and
independently of the control port, the adversary, the corruption set `Cset`, the environment `Z`,
and the auxiliary-input sampler `draw`.

## Statistical error and exact zero-error boundaries

Because the outer `maliciousGMWAuthProtocol`-to-`fsfe` step is exact
(`eval_exec_compSim_maliciousGMWAuthSim_hybridSim_eq`) and the Dolev–Strong slot-`0` replacement is
exact whenever `Cset.card ≤ t ∨ Cset = Finset.univ`, composing the layers adds no extra error term:

* `advantage_maliciousGMWWordOfDolevStrong_dummy_le` and
  `advantage_maliciousGMWWordOfDolevStrong_compSim_le` inherit the exact pointwise bound of
  `advantage_authGMWWordOfDolevStrong_compSim_le`, namely
  `gmwCapVal n wIn wOut C * (Cset.card * (n - Cset.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`, for every
  `n : ℕ` (including `n = 0` and `n = 1`), `t : ℕ`, `Cset` with
  `Cset.card ≤ t ∨ Cset = Finset.univ`, `z : List Bool`, and every (possibly unbounded) adversary
  `A` and environment `Z`, with no call bound.
* Whenever `Cset = ∅ ∨ Cset = Finset.univ` (so `Cset.card ≤ t ∨ Cset = Finset.univ` holds for every
  `t : ℕ`, including `t = 0`) — and in particular for every `Cset : Finset (Fin 1)` at `n = 1`,
  where `authGMWSimWordOfBC 1` uses `AuthGMWBCRelay.peekSim` and `AuthGMWBCRelay.relayOne` — the
  pointwise bound vanishes and `eval_exec_maliciousGMWWordOfDolevStrong_eq_of_empty_or_univ` /
  `eval_exec_maliciousGMWWordOfDolevStrong_one_eq` give exact distributional equality between the
  real and ideal executions without any threshold premise.
* The concrete `Computational.RuntimeBudget` theorems reuse the `Cset`-independent error
  `authGMWWordErr n (gmwCap n wIn wOut C) κ`, which vanishes identically at `n = 1` and is
  negligible for every fixed `(n, wIn, wOut, C)` without any capacity hypothesis (since
  `gmwCap n wIn wOut C` is constant in `κ`).

## Execution caps and closed strict-PPT output laws

`maliciousGMWWordOfDolevStrongExecCutThresholdSource` strengthens
`maliciousGMWWordOfDolevStrongThresholdSource` via `Computational.Profile.andTester` with a
polynomial-time computable unary bound on total per-run `WordInterface.requestCost` over every reply
sequence (definitionally equal to `HasPolyRequestCost`, written inline so
`CslibFrontier.Crypto.Protocols.UC.PPT.Concrete` stays a private import, matching
`execCap_fsfe_circuitFunctionality_of_cost` and `execCap_sfeProtocol_of_cost`). The added condition
mentions neither the adversary, the simulator, the protocol, nor the corruption set:

* **Ideal `Computational.ExecCap`:** `fsfe` replies have constant bounded length at fixed
  `(n, wIn, wOut, C)`, so `execCap_fsfe_circuitFunctionality_of_cost` supplies ideal-side
  `Computational.ExecCap` for every strict-PPT simulator and request-cost-bounded environment.
* **Real `Computational.ExecCap` and closed `IsPPT` laws without steadiness or threshold:**
  `execCap_maliciousGMWWordProtocolOfDolevStrong_of_cost`,
  `isPPT_ideal_exec_maliciousGMWWordOfDolevStrong_of_cost`, and
  `isPPT_real_exec_maliciousGMWWordOfDolevStrong_of_cost` hold for every threshold `t` and every
  static corruption set `Cset` (the condition `Cset.card ≤ t ∨ Cset = Finset.univ` is used only for
  closeness), requiring only `Adversary.IsPPT` and `AdversaryRequestCostBounded` on `A` (plus
  `Environment.IsPPT` for the two output laws) and the inline unary `WordInterface.requestCost`
  bound on `Z` — never `SteadyAdversaryAdmissible`. On the ideal side, `exec_compSim` absorbs `A`
  into `Z` via `Environment.IsPPT.absorbAdversary_of_reachable` and
  `hasPolyRequestCost_absorbAdversary`. Every `SteadyAdversaryAdmissible` adversary (including
  `dummyAdversary`) satisfies `AdversaryRequestCostBounded` via
  `SteadyAdversaryAdmissible.requestCostBounded`.

## Model boundary

Every result is an intermediate step toward `#1212` (not a registered textbook endpoint), neither
unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation`, in this library's
constant-party, fixed-circuit, single-session, static-corruption, pull-based, monolithic-state,
uniform strict-PPT word-port UC model, with zero computational hardness assumptions. No equivalence
with interactive Turing machine UC [Canetti2020] is claimed. The `_of_syncBarrier_of_card_le` suffix
marks both the retained synchronous barriers (stronger than abort alone) and the
corruption-threshold restriction.

* **No broadcast stand-in; synchronous barriers remain (`#1212`).** Neither
  `AuthGMWWordState.HybridState.pub` nor `fMultiBCWord` remains, because all three broadcast message
  kinds travel through `DolevStrong.multiDSWordProtocol` in slot `0`. However,
  `authGMWHybridWordOfBC` still retains the monolithic synchronous `AuthGMWNetQ.finalizeWire`
  barrier — checking every honest party in one activation, branching directly on `i ∈ Cset`,
  implicitly relaying the input owner's `mpGMWPairLinIn` check, and updating all honest parties'
  `ready` flags via `AuthGMWWordState.HybridState.setReadyAll` — and the `Finset.Nonempty`-gated
  synchronous `AuthGMWNetQ.abort` barrier across all honest parties via
  `AuthGMWWordState.HybridState.setAbortAll` (a no-op when `Cset = ∅`), not derived from
  Dolev–Strong broadcast.
* **Remaining local ideal hybrids (`#1212`).** Slot `0` runs the paired-state
  `DolevStrong.multiDSWordProtocol`, execution-equal to `DolevStrong.multiDSHybrid` composed with
  local (simulator-emulated, non-global) ideal
  `DolevStrong.fMultiSyncSigWord n (t + 1) (authGMWBCCap n (gmwCap n wIn wOut C)) multiBCBitMsgCap`
  (multiplexing `SyncSigWordState` of `fSyncSigWord` by `MultiBCSid n`). Slot `1` remains local
  ideal `fMultiHComWord n (authGMWMultiCap n (gmwCap n wIn wOut C))` (whose abort is
  `Finset.Nonempty`-gated), and tail slots `e + 2` remain the `pairCount n` pairwise-embedded local
  ideal `fHComMulWord (authGMWPairCap (gmwCap n wIn wOut C))` sessions (at `n = 1`,
  `pairCount 1 = 0`, leaving only slots `0` and `1`). Realizing `DolevStrong.fMultiSyncSigWord` from
  cryptographic signatures and PKI, realizing `fMultiHComWord` from pairwise commitments, and
  realizing pairwise `fHComMulWord` from bit OT are outside this module.
* **Fixed `(n, t, wIn, wOut, C)`, threshold, and padding constant (`#5285`).**
  `(n, t, wIn, wOut, C)` and constant `gmwCap n wIn wOut C` are fixed outside `Protocol.IsPPT`,
  `Adversary.IsPPT`, and `IsPPT`. The outer hybrid and simulator certificates use fixed-instance
  `IsOraclePPTOn.finite_cases` witnesses (`_of_fixedFinite`), so no running time uniform in `|C|` is
  claimed. Inheriting `DolevStrong.dsGrowthConst n t` (because `DolevStrong.dsHybrid` omits the
  two-value relay cap and per-round deduplication of [DolevStrong1983], §4, Theorem 3), the implicit
  strict-PPT constants are also exponential in `n * (t + 2)`, and Theorem 3's `O(n²)` communication
  bound is not claimed. Closeness holds whenever `Cset.card ≤ t ∨ Cset = Finset.univ`, matching
  `DolevStrong.multiDSWordThresholdSource` (for `n ≥ 1` at `t = n - 1`, `n` rounds,
  `DolevStrong.card_le_pred_or_eq_univ` covers every `Cset : Finset (Fin n)`). Ports, profiles,
  strict-PPT certificates, execution caps, emulation theorems, and output laws require `[NeZero n]`
  (at `n = 0`, the party port and `AuthGMWOfDolevStrongSubBackQ 0 0` are empty, so no total
  `WordPort` exists). The slot-`0` expansion, pointwise bounds, and exact-boundary equalities hold
  for all `n : ℕ` (including `n = 0` and `n = 1`).
* **Adversaries (`#5293`).** The four source profiles restrict general adversaries to
  `SteadyAdversaryAdmissible` so `compSim` preserves `Adversary.IsPPT` for target eligibility;
  `dummyAdversary` satisfies this restriction, and the dummy witnesses pair `dummyAdversary`
  directly with `maliciousGMWWordSimOfDolevStrong` without a `SteadyAdversaryAdmissible` premise.
  `execCap_maliciousGMWWordProtocolOfDolevStrong_of_cost` and both closed output laws drop
  `SteadyAdversaryAdmissible` in favor of `AdversaryRequestCostBounded`. The slot-`0` expansion and
  pointwise bounds hold for arbitrary (possibly unbounded) adversaries.
* **Environments and targets (`#10521`).** `maliciousGMWWordOfDolevStrongThresholdSource` imposes
  only `Cset.card ≤ t ∨ Cset = Finset.univ` beyond strict PPT, targeting the uncapped
  `maliciousGMWAuthTarget`. `maliciousGMWWordOfDolevStrongExecCutThresholdSource` adds the unary
  `WordInterface.requestCost` bound over every reply sequence (not only reachable ones, excluding
  iterated echo-feedback environments), targeting `maliciousGMWAuthExecCutTarget`.
  `Computational.RuntimeBudget` bounds only `(Z, draw)` with reply-cap floor `0`.
* **Computability and auxiliary input.** `maliciousGMWWordProtocolOfDolevStrong` and
  `maliciousGMWWordSimOfDolevStrong` are computable; the ports and four source profiles are
  `noncomputable` (inheriting from `authGMWOfDolevStrongRealNetPort`). `Computational.Close`
  quantifies over uniform strict-PPT auxiliary-input samplers rather than non-uniform advice, while
  pointwise bounds hold for every `z : List Bool`.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `maliciousGMWWordOfDolevStrongNetPort`, `maliciousGMWWordOfDolevStrongRealNetPort`: unrouted and
  statically routed network word ports for `maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C`
  (`n ≥ 1`, independent of `t`).
* `maliciousGMWWordProtocolOfDolevStrong`: composed broadcast-free `n`-party malicious GMW
  word-state protocol over `(DolevStrong.fMultiSyncSigWord, fMultiHComWord, fHComMulWord)`.
* `maliciousGMWWordSimOfDolevStrong`: composed straight-line dummy-adversary simulator against
  `fsfe (MPC.circuitFunctionality n wIn wOut C)`.
* `maliciousGMWWordOfDolevStrongThresholdSource`,
  `maliciousGMWWordOfDolevStrongThresholdRuntimeSource`,
  `maliciousGMWWordOfDolevStrongExecCutThresholdSource`,
  `maliciousGMWWordOfDolevStrongExecCutThresholdRuntimeSource`: asymptotic and
  `Computational.RuntimeBudget`-indexed uncapped and execution-capped threshold-`t` source profiles
  (reusing `maliciousGMWAuthTarget` and `maliciousGMWAuthExecCutTarget` as targets).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `maliciousGMWWordOfDolevStrongThresholdSource_eligible_dummy`: `dummyAdversary` is eligible for
  `maliciousGMWWordOfDolevStrongThresholdSource` (and definitionally for
  `maliciousGMWWordOfDolevStrongExecCutThresholdSource`).
* `maliciousGMWWordProtocolOfDolevStrong_isPPT_of_fixedFinite`,
  `maliciousGMWWordSimOfDolevStrong_isPPT_of_fixedFinite`,
  `isPPT_compSim_maliciousGMWWordSimOfDolevStrong_of_fixedFinite`: fixed-instance uniform strict-PPT
  protocol and simulator certificates.
* `eval_exec_maliciousGMWWordProtocolOfDolevStrong_eq_compose`: exact execution equality expanding
  slot `0` into `DolevStrong.multiDSHybrid` composed with `DolevStrong.fMultiSyncSigWord`.
* `advantage_maliciousGMWWordOfDolevStrong_dummy_le`,
  `advantage_maliciousGMWWordOfDolevStrong_compSim_le`,
  `eval_exec_maliciousGMWWordOfDolevStrong_eq_of_empty_or_univ`,
  `eval_exec_maliciousGMWWordOfDolevStrong_one_eq`: pointwise distinguishing advantage bounds (for
  `Cset.card ≤ t ∨ Cset = Finset.univ`) and exact zero-error equalities for `Cset = ∅`,
  `Cset = Finset.univ`, and all `n = 1` corruption sets (for every `t`).
* `maliciousGMWWordOfDolevStrong_dummy_concreteWitness_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrongDummyWitness_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrongWitness_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrong_emulatesOn_admissible_of_syncBarrier_of_card_le`: concrete
  `Computational.RuntimeBudget`-indexed and asymptotic emulation into `maliciousGMWAuthTarget`.
* `execCap_maliciousGMWWordProtocolOfDolevStrong_of_cost`,
  `maliciousGMWWordOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrong_execCut_dummy_witness_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrong_execCut_admissible_witness_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrong_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le`: real-side
  `Computational.ExecCap` and concrete/asymptotic emulation into `maliciousGMWAuthExecCutTarget`.
* `isPPT_ideal_exec_maliciousGMWWordOfDolevStrong_of_cost`,
  `isPPT_real_exec_maliciousGMWWordOfDolevStrong_of_cost`: closed strict-PPT output laws of the
  untruncated ideal and real executions under `AdversaryRequestCostBounded` (for all `t` and
  `Cset`).

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22):
  static-corruption UC realization and hybrid composition, adapted here to this library's
  word-port framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3–7.5.4 (pp. 708–728) treat malicious multi-party security
  with abort via the GMW zero-knowledge compiler (this construction instead evaluates Boolean
  circuits on committed authenticated shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, and threshold source profiles -/

/-- Unrouted network word port of `maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C`
(`[NeZero n]`, independent of `t`): the trivial `Unit` network port of `maliciousGMWAuthHybrid`
beside `authGMWOfDolevStrongRealNetPort n`. -/
noncomputable abbrev maliciousGMWWordOfDolevStrongNetPort (n : ℕ) [NeZero n] :
    WordPort (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfDolevStrongRealNetPort n)

/-- Statically routed real-world network word port of
`maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C` (`[NeZero n]`, independent of `t`). -/
noncomputable abbrev maliciousGMWWordOfDolevStrongRealNetPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfDolevStrongRealR n)) :=
  WordPort.sum (sfePartyPort n wIn wOut) (maliciousGMWWordOfDolevStrongNetPort n)

/-- Library construction (no cited definition): intermediate fixed-circuit (`C`), static-corruption,
broadcast-free `n`-party malicious GMW word-state protocol composing
`maliciousGMWAuthHybrid n wIn wOut C` with
`authGMWWordProtocolOfDolevStrong n t (gmwCap n wIn wOut C)`. Slot `0` runs
`DolevStrong.multiDSWordProtocol` (execution-equal to `DolevStrong.multiDSHybrid` over local ideal
`DolevStrong.fMultiSyncSigWord`), slot `1` is local ideal `fMultiHComWord`, and tail slots `e + 2`
are pairwise-embedded local ideal `fHComMulWord` sessions. Retains the monolithic synchronous
`AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers of
`authGMWHybridWordOfBC` (`#1212`, `#5285`). -/
@[expose] def maliciousGMWWordProtocolOfDolevStrong (n t wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Protocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) :=
  compose (maliciousGMWAuthHybrid n wIn wOut C)
    (authGMWWordProtocolOfDolevStrong n t (gmwCap n wIn wOut C))

/-- Library construction (no cited definition): composed straight-line dummy-adversary simulator for
`maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`, fixed before the control port, adversary,
corruption set, environment, and auxiliary-input sampler. -/
@[expose] def maliciousGMWWordSimOfDolevStrong (n t wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Adversary n
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfDolevStrongRealR n))
      (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut) :=
  compSim (maliciousGMWAuthSim n wIn wOut C)
    (hybridSim (authGMWWordSimOfDolevStrong n t (gmwCap n wIn wOut C)))

/-- Library construction (no cited definition): threshold-`t` real-world computational UC profile
for `maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C` over control port `control`. Restricts
adversaries to `SteadyAdversaryAdmissible` (`#5293`) and static corruption sets to
`Cset.card ≤ t ∨ Cset = Finset.univ` (matching `authGMWOfDolevStrongThresholdSource`), with no extra
restriction on strict-PPT environments. -/
@[expose] noncomputable def maliciousGMWWordOfDolevStrongThresholdSource (n t wIn wOut : ℕ)
    [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R where
  network := maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut
  adversary :=
    SteadyAdversaryAdmissible (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut) control
  tester _ Cset _ := Cset.card ≤ t ∨ Cset = Finset.univ

/-- Concrete `Computational.RuntimeBudget`-indexed form of
`maliciousGMWWordOfDolevStrongThresholdSource` with reply-cap floor `0` (`#1212`, `#5293`,
`#10521`). -/
@[expose] noncomputable def maliciousGMWWordOfDolevStrongThresholdRuntimeSource (n t wIn wOut : ℕ)
    [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
    (maliciousGMWWordOfDolevStrongThresholdSource n t wIn wOut control) (fun _ => 0)

/-- Library construction (no cited definition):
`maliciousGMWWordOfDolevStrongThresholdSource n t wIn wOut control` strengthened via
`Computational.Profile.andTester` to environments whose total `WordInterface.requestCost` is bounded
by a polynomial-time computable unary function of `(1^κ, z)` over every reply sequence (`#10521`,
definitionally equal to `HasPolyRequestCost`). The added condition mentions neither the adversary,
the simulator, the protocol, nor the corruption set. -/
@[expose] noncomputable def maliciousGMWWordOfDolevStrongExecCutThresholdSource (n t wIn wOut : ℕ)
    [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R :=
  (maliciousGMWWordOfDolevStrongThresholdSource n t wIn wOut control).andTester fun _ _ Z =>
    ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z))

/-- Concrete `Computational.RuntimeBudget`-indexed form of
`maliciousGMWWordOfDolevStrongExecCutThresholdSource` with reply-cap floor `0` (`#1212`, `#5293`,
`#10521`). -/
@[expose] noncomputable def maliciousGMWWordOfDolevStrongExecCutThresholdRuntimeSource
    (n t wIn wOut : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
    (maliciousGMWWordOfDolevStrongExecCutThresholdSource n t wIn wOut control) (fun _ => 0)

/-- `dummyAdversary` is eligible for `maliciousGMWWordOfDolevStrongThresholdSource` (and
definitionally for `maliciousGMWWordOfDolevStrongExecCutThresholdSource`) over
`maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut`. -/
theorem maliciousGMWWordOfDolevStrongThresholdSource_eligible_dummy (n t wIn wOut : ℕ) [NeZero n] :
    (maliciousGMWWordOfDolevStrongThresholdSource n t wIn wOut
        (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut)).Eligible
      (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut),
    steadyAdversaryAdmissible_dummy n (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut)⟩

/-! ### Fixed-instance protocol and simulator strict-PPT certificates -/

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(n, t, wIn, wOut, |C|)` strict PPT across growing circuit families because
`(n, t, wIn, wOut, C)` and constant `gmwCap n wIn wOut C` are fixed outside `Protocol.IsPPT`, with
implicit constant exponential in `n * (t + 2)` inherited from `DolevStrong.dsGrowthConst`; not ITM
UC [Canetti2020]): `maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C` satisfies `Protocol.IsPPT`
over `(sfePartyPort n wIn wOut, maliciousGMWWordOfDolevStrongNetPort n)` for every fixed `n ≥ 1` and
`t : ℕ`. -/
theorem maliciousGMWWordProtocolOfDolevStrong_isPPT_of_fixedFinite (n t wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C).IsPPT
      (sfePartyPort n wIn wOut) (maliciousGMWWordOfDolevStrongNetPort n) :=
  maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite n wIn wOut C
    (authGMWWordProtocolOfDolevStrong_isPPT n t (.const (gmwCapVal n wIn wOut C)))

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(n, t, wIn, wOut, |C|)` strict PPT across growing circuit families because
`(n, t, wIn, wOut, C)` and constant `gmwCap n wIn wOut C` are fixed outside `Adversary.IsPPT`, with
implicit constant exponential in `n * (t + 2)` inherited from `DolevStrong.dsGrowthConst`; not ITM
UC [Canetti2020]): `maliciousGMWWordSimOfDolevStrong n t wIn wOut C` satisfies `Adversary.IsPPT`
over `(gmwAuthIdealNetPort n wIn wOut, maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut)` for
every fixed `n ≥ 1` (including `n = 1` via `AuthGMWBCRelay.peekSim` and `AuthGMWBCRelay.relayOne`)
and `t : ℕ`. -/
theorem maliciousGMWWordSimOfDolevStrong_isPPT_of_fixedFinite (n t wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordSimOfDolevStrong n t wIn wOut C).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut) :=
  isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite n wIn wOut C
    (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut)
    (Adversary.IsPPT.hybridSim (sfePartyPort n wIn wOut)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWWordSimOfDolevStrong_isPPT n t (cap := gmwCap n wIn wOut C)
        (.const (gmwCapVal n wIn wOut C))))

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` / `#5293` (not ITM
UC [Canetti2020]): every `SteadyAdversaryAdmissible` adversary `A` over
`maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut` compiles via
`maliciousGMWWordSimOfDolevStrong n t wIn wOut C` to a uniform strict-PPT simulator against
`gmwAuthIdealNetPort n wIn wOut`. -/
theorem isPPT_compSim_maliciousGMWWordSimOfDolevStrong_of_fixedFinite (n t wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R}
    (hA : SteadyAdversaryAdmissible
      (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut) control A) :
    (compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) control :=
  hA.isPPT_compSim (maliciousGMWWordSimOfDolevStrong_isPPT_of_fixedFinite n t wIn wOut C)

/-! ### Slot-`0` expansion, pointwise statistical bounds, and exact zero-error boundaries -/

/-- Exact execution-law equality expanding the paired-state `DolevStrong.multiDSWordProtocol` in
slot `0` of `maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C` into `DolevStrong.multiDSHybrid`
composed with the local ideal `DolevStrong.fMultiSyncSigWord` hybrid, leaving only local ideal
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord` as ideal
subroutines. Holds for every `n` (including `n = 0` and `n = 1`), `t`, `wIn`, `wOut`, `C`,
adversary `A`, static corruption set `Cset` (no threshold premise), environment `Z`, `κ`, and `z`.
-/
theorem eval_exec_maliciousGMWWordProtocolOfDolevStrong_eq_compose (n t wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    let cap := gmwCap n wIn wOut C
    (exec (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C) A Cset Z κ z).eval =
      (exec (compose (maliciousGMWAuthHybrid n wIn wOut C)
        (composeHetFamily (authGMWHybridWordOfBC n cap)
          (singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
            (compose (multiDSHybrid n t (authGMWBCCap n cap) multiBCBitMsgCap)
              (fMultiSyncSigWord n (t + 1) (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol)
            (authGMWSubFamilyWord n cap)))) A Cset Z κ z).eval := by
  dsimp only
  rw [exec_eq_exec_dummy, maliciousGMWWordProtocolOfDolevStrong, exec_compose_dummy,
    eval_exec_authGMWWordProtocolOfDolevStrong_eq_compose, ← exec_compose_dummy,
    ← exec_eq_exec_dummy]

/-- Intermediate `#1212` step (no broadcast stand-in; retains monolithic synchronous
`AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers over local ideal
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord` hybrids; pull-based
word-port model, not ITM UC [Canetti2020]): whenever `Cset.card ≤ t ∨ Cset = Finset.univ`, the dummy
adversary's distinguishing advantage between `maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C`
and `fsfe (MPC.circuitFunctionality n wIn wOut C)` with simulator
`maliciousGMWWordSimOfDolevStrong n t wIn wOut C` is at most
`gmwCapVal n wIn wOut C * (Cset.card * (n - Cset.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`, for every
`n : ℕ` (including `n = 0` and `n = 1`), `t`, `wIn`, `wOut`, `C`, `Z`, `κ`, and `z`. -/
theorem advantage_maliciousGMWWordOfDolevStrong_dummy_le (n t wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Cset : Finset (Fin n)} (hC : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfDolevStrongRealR n)))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (dummyAdversary n _ _) (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) Cset Z κ z ≤
      (gmwCapVal n wIn wOut C : ℝ≥0) *
        ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [advantage, maliciousGMWWordProtocolOfDolevStrong, exec_compose_dummy,
    maliciousGMWWordSimOfDolevStrong, eval_exec_compSim_maliciousGMWAuthSim_hybridSim_eq,
    ← advantage, ← advantage_compSim_dummy]
  exact advantage_authGMWWordOfDolevStrong_compSim_le t (gmwCap n wIn wOut C) _ hC _ κ z

/-- Intermediate `#1212` step (same model boundary as
`advantage_maliciousGMWWordOfDolevStrong_dummy_le`): whenever `Cset.card ≤ t ∨ Cset = Finset.univ`,
the pointwise distinguishing bound holds for every (possibly unbounded) adversary `A` paired with
`compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A`, with no call or runtime premise. -/
theorem advantage_maliciousGMWWordOfDolevStrong_compSim_le (n t wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R)
    {Cset : Finset (Fin n)} (hC : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A) Cset Z κ z ≤
      (gmwCapVal n wIn wOut C : ℝ≥0) *
        ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [advantage_compSim]
  exact advantage_maliciousGMWWordOfDolevStrong_dummy_le n t wIn wOut C hC
    (absorbAdversary Cset A Z) κ z

/-- Exact zero-error boundary (`#1212`, same model boundary as
`advantage_maliciousGMWWordOfDolevStrong_compSim_le`): whenever `Cset = ∅` or `Cset = Finset.univ`
(in particular for every `n ≤ 1`), `maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C` under any
adversary `A` and `fsfe (MPC.circuitFunctionality n wIn wOut C)` under
`compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A` have identical execution
distributions for every threshold `t : ℕ` (including `t = 0`). -/
theorem eval_exec_maliciousGMWWordOfDolevStrong_eq_of_empty_or_univ (n t wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R)
    {Cset : Finset (Fin n)} (hC : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A) Cset Z κ z).eval := by
  have hCt : Cset.card ≤ t ∨ Cset = Finset.univ :=
    hC.imp (fun h => by simp [h]) id
  have hle := advantage_maliciousGMWWordOfDolevStrong_compSim_le n t wIn wOut C A hCt Z κ z
  have hzero : Cset.card * (n - Cset.card) = 0 := by
    rcases hC with rfl | rfl <;> simp
  rw [hzero, zero_mul, Nat.cast_zero, mul_zero, zero_mul] at hle
  exact Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hle)

/-- Single-party exactness (`#1212`, matching the `AuthGMWBCRelay.peekSim` /
`AuthGMWBCRelay.relayOne` branch of `authGMWSimWordOfBC 1`): at `n = 1`,
`maliciousGMWWordProtocolOfDolevStrong 1 t wIn wOut C` and
`fsfe (MPC.circuitFunctionality 1 wIn wOut C)` under
`compSim (maliciousGMWWordSimOfDolevStrong 1 t wIn wOut C) A` induce the exact same execution
distribution for every threshold `t : ℕ`, static corruption set `Cset : Finset (Fin 1)`, adversary
`A`, environment `Z`, `κ`, and `z`. -/
theorem eval_exec_maliciousGMWWordOfDolevStrong_one_eq (t wIn wOut : ℕ)
    (C : Circuit Boolean.signature (1 * wIn) (1 * wOut)) {Q R : Type}
    (A : ExecAdversary 1 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ 1) (Unit ⊕ AuthGMWOfDolevStrongRealR 1) Q R)
    (Cset : Finset (Fin 1))
    (Z : Environment 1 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWWordProtocolOfDolevStrong 1 t wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality 1 wIn wOut C)).toProtocol
        (compSim (maliciousGMWWordSimOfDolevStrong 1 t wIn wOut C) A) Cset Z κ z).eval :=
  eval_exec_maliciousGMWWordOfDolevStrong_eq_of_empty_or_univ 1 t wIn wOut C A
    ((card_le_pred_or_eq_univ Cset).imp_left fun h =>
      Finset.card_eq_zero.mp (Nat.le_zero.mp h)) Z κ z

private theorem sampled_advantage_le_global {n t wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R}
    {S : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) Q R}
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (draw : Computational.Sampler) (κ : ℕ)
    (h : ∀ z, advantage (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A S Cset Z κ z ≤
      (gmwCapVal n wIn wOut C : ℝ≥0) *
        ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :
    Game.advantage
      (Computational.sampled
        (exec (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C) A Cset Z) draw κ)
      (Computational.sampled
        (exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol S Cset Z) draw κ) ≤
      authGMWWordErr n (gmwCap n wIn wOut C) κ :=
  Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (h z).trans (corruptErr_le_authGMWWordErr (gmwCap n wIn wOut C) Cset κ)

/-! ### Concrete `RuntimeBudget`-indexed and asymptotic emulation into `maliciousGMWAuthTarget` -/

/-- Synchronous-barrier, threshold-`t` step of `#1212` (no broadcast stand-in; local ideal
`(DolevStrong.fMultiSyncSigWord, fMultiHComWord, fHComMulWord)` hybrids, fixed
`(n, t, wIn, wOut, C)` `#5285`, `Cset.card ≤ t ∨ Cset = Finset.univ`, uncapped target `#10521`;
neither `Computational.Realizes` nor ITM UC [Canetti2020]): `Computational.RuntimeBudget`-indexed
`Computational.ConcreteWitness` pairing `dummyAdversary` directly with
`maliciousGMWWordSimOfDolevStrong n t wIn wOut C` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`, with identity budget map and statistical error
`authGMWWordErr n (gmwCap n wIn wOut C) κ`. No `SteadyAdversaryAdmissible` premise is required. -/
theorem maliciousGMWWordOfDolevStrong_dummy_concreteWitness_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.ConcreteWitness
      (maliciousGMWWordOfDolevStrongThresholdRuntimeSource n t wIn wOut
        (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut))
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut)
        (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut)
        (maliciousGMWAuthTarget n wIn wOut
          (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
          (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfDolevStrongRealR n)))
        (fun _ => 0))
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordSimOfDolevStrong n t wIn wOut C)
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) where
  eligible := ⟨maliciousGMWWordSimOfDolevStrong_isPPT_of_fixedFinite n t wIn wOut C, trivial⟩
  carry _ _ _ _ _ h := ⟨trivial, h.2⟩
  bound κ _ Cset Z draw h :=
    sampled_advantage_le_global C Cset Z draw κ
      (advantage_maliciousGMWWordOfDolevStrong_dummy_le n t wIn wOut C h.1 Z κ)

/-- Synchronous-barrier, threshold-`t` step of `#1212` (no broadcast stand-in; local ideal
`(DolevStrong.fMultiSyncSigWord, fMultiHComWord, fHComMulWord)` hybrids, fixed
`(n, t, wIn, wOut, C)` `#5285`, `Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible`
`#5293`, uncapped target `#10521`; neither `Computational.Realizes` nor ITM UC [Canetti2020]):
`Computational.RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing any eligible adversary
`A` with `compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`, with identity budget map and statistical error
`authGMWWordErr n (gmwCap n wIn wOut C) κ`. -/
theorem maliciousGMWWordOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R}
    (hA : (maliciousGMWWordOfDolevStrongThresholdSource n t wIn wOut control).Eligible control A) :
    Computational.ConcreteWitness
      (maliciousGMWWordOfDolevStrongThresholdRuntimeSource n t wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthTarget n wIn wOut Q R) (fun _ => 0))
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A)
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) where
  eligible :=
    ⟨isPPT_compSim_maliciousGMWWordSimOfDolevStrong_of_fixedFinite n t wIn wOut C hA.2, trivial⟩
  carry _ _ _ _ _ h := ⟨trivial, h.2⟩
  bound κ _ Cset Z draw h :=
    sampled_advantage_le_global C Cset Z draw κ
      (advantage_maliciousGMWWordOfDolevStrong_compSim_le n t wIn wOut C A h.1 Z κ)

/-- Synchronous-barrier, threshold-`t` step of `#1212` (restrictions as in
`maliciousGMWWordOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le`; not ITM UC
[Canetti2020]): `Computational.RuntimeBudget`-indexed concrete emulation of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` by
`maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C` over any control port `control`, with
identity budget map and statistical error `authGMWWordErr n (gmwCap n wIn wOut C) κ`. -/
theorem maliciousGMWWordOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMWWordOfDolevStrongThresholdRuntimeSource n t wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthTarget n wIn wOut Q R) (fun _ => 0))
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) :=
  fun _ hA => ⟨_,
    maliciousGMWWordOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
      n t wIn wOut C control hA⟩

/-- Synchronous-barrier, threshold-`t` step of `#1212` (no broadcast stand-in; local ideal
`(DolevStrong.fMultiSyncSigWord, fMultiHComWord, fHComMulWord)` hybrids, fixed
`(n, t, wIn, wOut, C)` `#5285`, `Cset.card ≤ t ∨ Cset = Finset.univ`, uncapped target `#10521`,
uniform strict-PPT auxiliary-input samplers; not ITM UC [Canetti2020]): asymptotic uniform
strict-PPT `Computational.Witness` pairing `dummyAdversary` directly with
`maliciousGMWWordSimOfDolevStrong n t wIn wOut C` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`. No `SteadyAdversaryAdmissible` premise is
required. -/
theorem maliciousGMWWordOfDolevStrongDummyWitness_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.Witness (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut)
      (maliciousGMWWordOfDolevStrongThresholdSource n t wIn wOut
        (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut))
      (maliciousGMWAuthTarget n wIn wOut
        (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
        (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfDolevStrongRealR n)))
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) :=
  (maliciousGMWWordOfDolevStrong_dummy_concreteWitness_of_syncBarrier_of_card_le
    n t wIn wOut C).toWitness_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (.const (gmwCapVal n wIn wOut C))

/-- Synchronous-barrier, threshold-`t` step of `#1212` (no broadcast stand-in; local ideal
`(DolevStrong.fMultiSyncSigWord, fMultiHComWord, fHComMulWord)` hybrids, fixed
`(n, t, wIn, wOut, C)` `#5285`, `Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible`
`#5293`, uncapped target `#10521`, uniform strict-PPT auxiliary-input samplers; not ITM UC
[Canetti2020]): asymptotic uniform strict-PPT `Computational.Witness` pairing any eligible adversary
`A` with `compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)` over any control port `control`. -/
theorem maliciousGMWWordOfDolevStrongWitness_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R}
    (hA : (maliciousGMWWordOfDolevStrongThresholdSource n t wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfDolevStrongThresholdSource n t wIn wOut control)
      (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A) :=
  (maliciousGMWWordOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
    n t wIn wOut C control hA).toWitness_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (.const (gmwCapVal n wIn wOut C))

/-- Synchronous-barrier, threshold-`t` step of `#1212` (no broadcast stand-in; local ideal
`(DolevStrong.fMultiSyncSigWord, fMultiHComWord, fHComMulWord)` hybrids, fixed
`(n, t, wIn, wOut, C)` `#5285`, `Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible`
`#5293`, uncapped target `#10521`, uniform strict-PPT auxiliary-input samplers; neither unrestricted
`Computational.Realizes` nor ITM UC [Canetti2020]): asymptotic uniform strict-PPT
`Computational.EmulatesOn` of `fsfe (MPC.circuitFunctionality n wIn wOut C)` by
`maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C` over every control port `control`. -/
theorem maliciousGMWWordOfDolevStrong_emulatesOn_admissible_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfDolevStrongThresholdSource n t wIn wOut control)
      (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  (maliciousGMWWordOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le
    n t wIn wOut C control).toEmulatesOn_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (.const (gmwCapVal n wIn wOut C))

/-! ### Execution-capped (`Profile.execCut`) emulation and closed strict-PPT output laws -/

/-- For a strict-PPT, `AdversaryRequestCostBounded` adversary `A` and an environment of polynomially
bounded unary `WordInterface.requestCost`, the untruncated real execution of
`maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C` at fixed `(n, t, wIn, wOut, C)` carries the
full `Computational.ExecCap` (`#10521`, `#5285`) for every threshold `t` and every static corruption
set `Cset`. Neither `SteadyAdversaryAdmissible`, nor `Environment.IsPPT`, nor a corruption-threshold
bound is required. -/
theorem execCap_maliciousGMWWordProtocolOfDolevStrong_of_cost (n t wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut) control A) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (sfePartyPort n wIn wOut) (maliciousGMWWordOfDolevStrongNetPort n) control
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C) A Cset Z :=
  execCap_sfeProtocol_of_cost n wIn wOut
    (maliciousGMWWordProtocolOfDolevStrong_isPPT_of_fixedFinite n t wIn wOut C)
    hA hcostA Cset Z hcost

/-- Synchronous-barrier, threshold-`t` step of `#1212` / `#10521` (no broadcast stand-in; local
ideal `(DolevStrong.fMultiSyncSigWord, fMultiHComWord, fHComMulWord)` hybrids, fixed
`(n, t, wIn, wOut, C)` `#5285`, `Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible`
`#5293`, request-cost-bounded environments; neither `Computational.BoundedEmulation` nor ITM UC
[Canetti2020]): `Computational.RuntimeBudget`-indexed `Computational.ConcreteWitness` into the
`Computational.Profile.execCut` target `maliciousGMWAuthExecCutTarget`, with identity budget map and
statistical error `authGMWWordErr n (gmwCap n wIn wOut C) κ`. -/
theorem maliciousGMWWordOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R}
    (hA : (maliciousGMWWordOfDolevStrongExecCutThresholdSource n t wIn wOut control).Eligible
      control A) :
    Computational.ConcreteWitness
      (maliciousGMWWordOfDolevStrongExecCutThresholdRuntimeSource n t wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthExecCutTarget n wIn wOut C control) (fun _ => 0))
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A)
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) where
  eligible :=
    ⟨isPPT_compSim_maliciousGMWWordSimOfDolevStrong_of_fixedFinite n t wIn wOut C hA.2, trivial⟩
  carry _ _ Cset Z _ := fun ⟨⟨_, hcost⟩, hrun⟩ =>
    ⟨execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C
      (isPPT_compSim_maliciousGMWWordSimOfDolevStrong_of_fixedFinite n t wIn wOut C hA.2)
      Cset Z hcost, hrun⟩
  bound κ b Cset Z draw := fun ⟨⟨hC, _⟩, hrun⟩ =>
    (maliciousGMWWordOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
      n t wIn wOut C control hA).bound κ b Cset Z draw ⟨hC, hrun⟩

/-- Synchronous-barrier, threshold-`t` step of `#1212` / `#10521` (restrictions as in
`maliciousGMWWordOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le`; not ITM UC
[Canetti2020]): `Computational.RuntimeBudget`-indexed concrete emulation into
`maliciousGMWAuthExecCutTarget` over any control port `control`, with identity budget map and
statistical error `authGMWWordErr n (gmwCap n wIn wOut C) κ`. -/
theorem maliciousGMWWordOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMWWordOfDolevStrongExecCutThresholdRuntimeSource n t wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthExecCutTarget n wIn wOut C control) (fun _ => 0))
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) :=
  fun _ hA => ⟨_,
    maliciousGMWWordOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
      n t wIn wOut C control hA⟩

/-- Synchronous-barrier, threshold-`t` step of `#1212` / `#10521` (no broadcast stand-in; local
ideal `(DolevStrong.fMultiSyncSigWord, fMultiHComWord, fHComMulWord)` hybrids, fixed
`(n, t, wIn, wOut, C)` `#5285`, `Cset.card ≤ t ∨ Cset = Finset.univ`, request-cost-bounded
environments; neither `Computational.BoundedEmulation` nor ITM UC [Canetti2020]):
`maliciousGMWWordSimOfDolevStrong n t wIn wOut C` simulates `dummyAdversary` directly and carries
the full `Computational.ExecCap` against `fsfe (MPC.circuitFunctionality n wIn wOut C)`. No
`SteadyAdversaryAdmissible` premise is required. -/
theorem maliciousGMWWordOfDolevStrong_execCut_dummy_witness_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.Witness (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut)
      (maliciousGMWWordOfDolevStrongExecCutThresholdSource n t wIn wOut
        (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut))
      (maliciousGMWAuthExecCutTarget n wIn wOut C
        (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut))
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) where
  eligible := ⟨maliciousGMWWordSimOfDolevStrong_isPPT_of_fixedFinite n t wIn wOut C, trivial⟩
  carry Cset Z := fun ⟨hZ, _, hcost⟩ => ⟨hZ, execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C
    (maliciousGMWWordSimOfDolevStrong_isPPT_of_fixedFinite n t wIn wOut C) Cset Z hcost⟩
  close Cset Z := fun ⟨hZ, hC, _⟩ =>
    (maliciousGMWWordOfDolevStrongDummyWitness_of_syncBarrier_of_card_le
      n t wIn wOut C).close Cset Z ⟨hZ, hC⟩

/-- Synchronous-barrier, threshold-`t` step of `#1212` / `#10521` (restrictions as in
`maliciousGMWWordOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le`; not ITM UC
[Canetti2020]): asymptotic `Computational.Witness` pairing any eligible adversary `A` with
`compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A` into
`maliciousGMWAuthExecCutTarget`. -/
theorem maliciousGMWWordOfDolevStrong_execCut_admissible_witness_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R}
    (hA : (maliciousGMWWordOfDolevStrongExecCutThresholdSource n t wIn wOut control).Eligible
      control A) :
    Computational.Witness (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfDolevStrongExecCutThresholdSource n t wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A) :=
  (maliciousGMWWordOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
    n t wIn wOut C control hA).toWitness_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (.const (gmwCapVal n wIn wOut C))

/-- Synchronous-barrier, threshold-`t` step of `#1212` / `#10521` (no broadcast stand-in; local
ideal `(DolevStrong.fMultiSyncSigWord, fMultiHComWord, fHComMulWord)` hybrids, fixed
`(n, t, wIn, wOut, C)` `#5285`, `Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible`
`#5293`, request-cost-bounded environments; neither `Computational.BoundedEmulation` nor ITM UC
[Canetti2020]): asymptotic uniform strict-PPT `Computational.EmulatesOn` into
`maliciousGMWAuthExecCutTarget` over every control port `control`. -/
theorem maliciousGMWWordOfDolevStrong_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfDolevStrongExecCutThresholdSource n t wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  (maliciousGMWWordOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le
    n t wIn wOut C control).toEmulatesOn_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (.const (gmwCapVal n wIn wOut C))

/-- For a strict-PPT, `AdversaryRequestCostBounded` adversary `A` and a strict-PPT environment `Z`
of polynomially bounded unary `WordInterface.requestCost`, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated ideal execution of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` with
`compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A`, at fixed `(n, t, wIn, wOut, C)`
(`#10521`, `#5285`), for every threshold `t` and every static corruption set `Cset`. Neither
`SteadyAdversaryAdmissible` nor a corruption-threshold bound is required because `A` is absorbed
into `Z` along `exec_compSim`; in particular this covers every test accepted by
`maliciousGMWWordOfDolevStrongExecCutThresholdSource` via
`SteadyAdversaryAdmissible.requestCostBounded`. -/
theorem isPPT_ideal_exec_maliciousGMWWordOfDolevStrong_of_cost (n t wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut) control A) (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : Z.IsPPT (sfePartyPort n wIn wOut) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A) Cset Z κ z) := by
  have hS := maliciousGMWWordSimOfDolevStrong_isPPT_of_fixedFinite n t wIn wOut C
  have hcaps := execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C hS Cset
    (absorbAdversary Cset A Z)
    (hasPolyRequestCost_absorbAdversary (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut) control hcostA Cset Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (fsfe_circuitFunctionality_isPPT_of_fixedFinite n wIn wOut C).toProtocol hS
    (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := sfePartyPort n wIn wOut)).replyCapOn_of_cost Cset Z hcost))
    Cset hcaps.1 hcaps.2

/-- For a strict-PPT, `AdversaryRequestCostBounded` adversary `A` and a strict-PPT environment `Z`
of polynomially bounded unary `WordInterface.requestCost`, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated real execution of
`maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C` with `A`, at fixed `(n, t, wIn, wOut, C)`
(`#10521`, `#5285`), for every threshold `t` and every static corruption set `Cset`. Neither
`SteadyAdversaryAdmissible` nor a corruption-threshold bound is required, so this covers every test
accepted by `maliciousGMWWordOfDolevStrongExecCutThresholdSource` via
`SteadyAdversaryAdmissible.requestCostBounded`. -/
theorem isPPT_real_exec_maliciousGMWWordOfDolevStrong_of_cost (n t wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMWWordOfDolevStrongRealNetPort n wIn wOut) control A) (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : Z.IsPPT (sfePartyPort n wIn wOut) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n wIn wOut) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C) A Cset Z κ z) :=
  have hcaps :=
    execCap_maliciousGMWWordProtocolOfDolevStrong_of_cost n t wIn wOut C hA hcostA Cset Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (maliciousGMWWordProtocolOfDolevStrong_isPPT_of_fixedFinite n t wIn wOut C)
    hA hZ Cset hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
