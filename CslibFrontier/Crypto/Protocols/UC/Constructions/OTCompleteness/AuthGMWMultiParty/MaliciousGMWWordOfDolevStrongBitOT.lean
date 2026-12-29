/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfDolevStrongBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Realize
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Broadcast-Free, Commitment-Free `n`-Party Malicious GMW over Dolev–Strong and Bit OT

Intermediate step toward `#1212` and `#10521` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, uniform `poly(n, t, wIn, wOut, |C|)` circuit-family security
`#5285`, a point-to-point-channel realization, and interactive Turing machine UC [Canetti2020];
`#1212`, `#5285`, `#5293`, and `#10521` remain open).

The outer malicious-GMW hybrid `maliciousGMWAuthHybrid n wIn wOut C` evaluates a fixed Boolean
circuit `C` among `n` parties by calling `fAuthGMWWord`. This module answers those calls with
`authGMWWordProtocolOfDolevStrongBitOT n t (gmwCap n wIn wOut C)` and proves that the composite
`maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C` emulates
`fsfe (MPC.circuitFunctionality n wIn wOut C)` for static corruption sets satisfying
`Cset.card ≤ t ∨ Cset = Finset.univ`, both into the uncapped targets `maliciousGMWAuthTarget` /
`maliciousGMWWordCallTarget` and into the `Computational.Profile.execCut` targets
`maliciousGMWAuthExecCutTarget` / `maliciousGMWAuthExecCutCallTarget`, with steadiness-free and
threshold-free real-side `Computational.ExecCap` and closed strict-PPT output laws for both
untruncated executions.

No `fMultiBCWord`, no shared broadcast transcript (`AuthGMWWordState.HybridState.pub` or
`MultiHComHybridWordState.pub`), and no `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`,
`fHCom2Word`, or `fMulOTWord` remains. By
`eval_exec_maliciousGMWWordProtocolOfDolevStrongBitOT_eq_compose`, the only remaining ideal
subroutines are two separate local instances of `DolevStrong.fMultiSyncSigWord` (at `t + 1`
synchronous rounds and payload bit-length cap `1`) and local bidirectional 1-out-of-2 bit OT
`fot Bool`.

The straight-line simulator `maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C` lifts
`authGMWWordSimOfDolevStrongBitOT n t (gmwCap n wIn wOut C)` past the outer network via `hybridSim`
and runs it beneath `maliciousGMWAuthSim n wIn wOut C`. It is fixed by `(n, t, wIn, wOut, C)`
before and independently of the control port, the adversary, the corruption set `Cset`, the
environment `Z`, and the auxiliary-input sampler `draw`.

## Proof outline and error bounds

Because the outer `maliciousGMWAuthProtocol`-to-`fsfe` step is exact
(`eval_exec_compSim_maliciousGMWAuthSim_hybridSim_eq`), composing the layers adds no extra error
term beyond absorbing `maliciousGMWAuthHybrid` (constant per-activation call budget
`gmwHybridBudget n wIn wOut C`):

* **General corruption sets with `Cset.card ≤ t ∨ Cset = Finset.univ`.** Coin fixing
  (`exists_isQueryBounded_env_advantage_le`) converts an external-call bound `q`
  (`ProbOracleComp.IsQueryBounded`, private coins uncharged) on `absorbAdversary Cset A Z κ z` into
  an all-call bound before `isQueryBounded_absorbHybrid_maliciousGMWAuthHybrid` yields
  `ucAbsorbBound q (gmwHybridBudget n wIn wOut C)` calls entering
  `authGMWWordProtocolOfDolevStrongBitOT`, giving
  `maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C κ q` for every `n : ℕ` (including `n = 0` and
  `n = 1`), `t`, `wIn`, `wOut`, `C`, `z`, and every (possibly unbounded) adversary `A` and
  environment `Z`.
* **Downward-closed corruption sets.** Whenever `Cset.card ≤ t ∨ Cset = Finset.univ` and
  `∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset`, the string-OT call-dependent term vanishes and
  `advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le_of_exact` gives the call-independent
  bound `authGMWOfBitOTBaseErr n (gmwCap n wIn wOut C) κ` (zero at `n = 0`, strictly positive for
  `n ≥ 1` because `gmwCapVal n wIn wOut C ≥ 2`).
* **Empty, full, and `n ≤ 1` boundaries.** Whenever `Cset = ∅ ∨ Cset = Finset.univ` (no threshold
  premise, including `t = 0`), only `pairCount n` copies of the committed-AND soundness term
  `mulExtCap (authGMWPairCap (gmwCap n wIn wOut C)) κ * 2⁻¹ ^ κ` remain, with no call bound. At
  `n ≤ 1` (`pairCount n = 0`), `eval_exec_maliciousGMWWordOfDolevStrongBitOT_eq_of_le_one` gives
  exact distributional equality for every `t`, `Cset`, adversary `A`, environment `Z`, `κ`, and `z`
  (with `eval_exec_maliciousGMWWordOfDolevStrongBitOT_dummy_eq_of_le_one` for `dummyAdversary`).

## Execution caps and closed strict-PPT output laws

`maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource` replaces the `z`-uniform external-call
clause of `maliciousGMWWordOfDolevStrongBitOTThresholdSource` with
`HasPolyRequestCost (sfePartyPort n wIn wOut) control Z` (a uniform polynomial-time computable unary
bound on total per-run `WordInterface.requestCost` over every reply sequence), via
`Computational.Profile.andTester`. The added condition mentions neither the adversary, the
simulator, the protocol, the circuit, nor the corruption set. In the asymptotic `execCut` witness
theorem, `exists_polynomiallyBounded_calls_of_requestCost` derives the external-call schedule from
`hasPolyRequestCost_absorbAdversary` and the strict-PPT sampler `draw`, so no separate call-bound
clause is needed:

* **Ideal `Computational.ExecCap`:** `fsfe` replies have constant bounded length at fixed
  `(n, wIn, wOut, C)`, so `execCap_fsfe_circuitFunctionality_of_cost` supplies ideal-side
  `Computational.ExecCap` for every strict-PPT simulator and `HasPolyRequestCost` environment.
* **Real `Computational.ExecCap` and closed `IsPPT` laws without steadiness or threshold:**
  `execCap_maliciousGMWWordProtocolOfDolevStrongBitOT_of_cost` delegates to
  `execCap_sfeProtocol_of_cost`; `isPPT_real_exec_maliciousGMWWordOfDolevStrongBitOT_of_cost`
  delegates to `isPPT_exec_of_cost`; and
  `isPPT_ideal_exec_maliciousGMWWordOfDolevStrongBitOT_of_cost` absorbs `A` into `Z` along
  `exec_compSim` via `Environment.IsPPT.absorbAdversary_of_reachable` and
  `hasPolyRequestCost_absorbAdversary`. All three hold for every threshold `t` and every static
  corruption set `Cset`, requiring only `Adversary.IsPPT` and `AdversaryRequestCostBounded` on `A`
  (plus `Environment.IsPPT` for the two output laws) and `HasPolyRequestCost` on `Z` — never
  `SteadyAdversaryAdmissible`. Every `SteadyAdversaryAdmissible` adversary (including
  `dummyAdversary`) satisfies `AdversaryRequestCostBounded` via
  `SteadyAdversaryAdmissible.requestCostBounded`.

## Model boundary

Every result is an intermediate step toward `#1212` and `#10521` (not a registered textbook
endpoint), neither unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation`, in
this library's constant-party, fixed-circuit, single-session, static-corruption, pull-based,
monolithic-state, uniform strict-PPT word-port UC model, with zero computational hardness
assumptions. No equivalence with interactive Turing machine UC [Canetti2020] is claimed. The
`_of_syncBarrier_of_card_le` suffix marks both the retained synchronous barriers (stronger than
abort alone) and the corruption-threshold restriction.

* **Synchronous barriers remain (`#1212`).** Neither `fMultiBCWord` nor either shared broadcast
  transcript remains. However, `authGMWHybridWordOfBC` retains monolithic synchronous
  `AuthGMWNetQ.finalizeWire` (branching directly on `i ∈ Cset`, implicitly relaying the input
  owner's `mpGMWPairLinIn` check, and updating all honest parties via
  `AuthGMWWordState.HybridState.setReadyAll`) and `Finset.Nonempty`-gated synchronous
  `AuthGMWNetQ.abort` (`AuthGMWWordState.HybridState.setAbortAll`, a no-op when `Cset = ∅`). Inside
  slot `1`, `multiHComHybridWordOfBC` retains `Finset.Nonempty`-gated synchronous
  `MultiHComNetQ.abort` (`MultiHComHybridWordState.setAbortAll`, a no-op when `Cset = ∅`). None of
  these barriers is derived from Dolev–Strong broadcast.
* **Local ideal hybrids and inline channels (`#1212`).** By
  `eval_exec_maliciousGMWWordProtocolOfDolevStrongBitOT_eq_compose`, both
  `DolevStrong.multiDSWordProtocol` slots expand into separate local (non-global,
  simulator-emulated, not joint-state-merged) instances of `DolevStrong.fMultiSyncSigWord` at
  `t + 1` synchronous rounds and 1-bit payload cap (`multiBCBitMsgCap` at capacity
  `authGMWBCCap n (gmwCap n wIn wOut C)`, and `multiHComBCMsgCap` at capacity
  `multiHComBCCap n (authGMWMultiCap n (gmwCap n wIn wOut C))`). All remaining ideal subroutines are
  local `fot Bool` in nested dynamic-SID sessions beneath each unordered pair `(pair0 e, pair1 e)`
  in both directions (`pair0 e → pair1 e`, and party-swapped `pair1 e → pair0 e` via
  `hCom2BitOTWordProtocol`, with no OT reversal; `pair0 e → pair1 e` in `dynStringOTWordProtocol`).
  Authenticated point-to-point channels in `hComHybrid0Word`, `stringOTHybrid`, and
  `comAndHybridWord` are modeled inline, and challenge deliveries of `comAndHybridWord` and
  `hComMulHybridWord` accept adversary-supplied bit lists. Realizing `DolevStrong.fMultiSyncSigWord`
  from cryptographic signatures and PKI is outside this module.
* **Fixed `(n, t, wIn, wOut, C)`, threshold, and constants (`#5285`).** `(n, t, wIn, wOut, C)` and
  constant `gmwCap n wIn wOut C` are fixed outside `Protocol.IsPPT`, `Adversary.IsPPT`, and `IsPPT`.
  The outer hybrid and simulator certificates use fixed-instance `IsOraclePPTOn.finite_cases`
  witnesses (`_of_fixedFinite`), so no running time uniform in `|C|` is claimed. Inheriting
  `DolevStrong.dsGrowthConst n t` (because `DolevStrong.dsHybrid` omits the two-value relay cap and
  per-round deduplication of [DolevStrong1983], §4, Theorem 3), the implicit strict-PPT constants
  are also exponential in `n * (t + 2)`, and Theorem 3's `O(n²)` communication bound is not claimed.
  Closeness requires `Cset.card ≤ t ∨ Cset = Finset.univ` (at `t = n - 1` for `n ≥ 1`,
  `DolevStrong.card_le_pred_or_eq_univ` covers every `Cset : Finset (Fin n)`). Ports, profiles,
  strict-PPT certificates, execution caps, emulation theorems, and output laws require `[NeZero n]`
  (at `n = 0`, the party port and `AuthGMWOfDolevStrongBitOTSubBackQ 0 0` are empty, so no total
  `WordPort` exists). The dual-slot expansion, pointwise bounds, exact boundaries, and negligibility
  hold for all `n : ℕ` (including `n = 0` and `n = 1`).
* **Adversaries (`#5293`).** The four source profiles restrict general adversaries to
  `SteadyAdversaryAdmissible` so `compSim` preserves `Adversary.IsPPT` for target eligibility;
  `dummyAdversary` satisfies this restriction, and the dummy witnesses pair `dummyAdversary`
  directly with `maliciousGMWWordSimOfDolevStrongBitOT` without a `SteadyAdversaryAdmissible`
  premise. `execCap_maliciousGMWWordProtocolOfDolevStrongBitOT_of_cost` and both closed output laws
  drop `SteadyAdversaryAdmissible` in favor of `AdversaryRequestCostBounded`. The dual-slot
  expansion and pointwise bounds hold for arbitrary (possibly unbounded) adversaries.
* **Environments, concrete index, and targets (`#10521`).** Concrete emulation is indexed by the
  external-call count `q : ℕ` (`ProbOracleComp.IsQueryBounded`) rather than
  `Computational.RuntimeBudget`, because `Computational.RuntimeBudget` does not bound untruncated
  calls at non-downward-closed `Cset`. `maliciousGMWAuthTarget` and `maliciousGMWWordCallTarget`
  impose no `Computational.ExecCap`. `maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource`
  enforces `HasPolyRequestCost` over every reply sequence (not only reachable ones, excluding
  reply-feedback environments while admitting environments whose call count grows polynomially with
  `z.length`); for non-downward-closed `Cset` it is incomparable with
  `maliciousGMWWordOfDolevStrongBitOTThresholdSource`.
* **Computability and auxiliary input.** `maliciousGMWWordProtocolOfDolevStrongBitOT`,
  `maliciousGMWWordSimOfDolevStrongBitOT`, both call-indexed `Computational.ConcreteProfile` source
  profiles, and `maliciousGMWAuthExecCutCallTarget` are computable Lean definitions (not marked
  `noncomputable`). The word ports, error function, and both `Computational.Profile` source profiles
  are `noncomputable` (inheriting from `authGMWOfDolevStrongBitOTRealNetPort` and `ℝ≥0`).
  `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers rather than
  non-uniform advice, while pointwise bounds hold for every `z : List Bool`.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `maliciousGMWWordOfDolevStrongBitOTNetPort`, `maliciousGMWWordOfDolevStrongBitOTRealNetPort`:
  unrouted and statically routed network word ports (`n ≥ 1`, independent of `t`).
* `maliciousGMWWordProtocolOfDolevStrongBitOT`: composed broadcast-free, pairwise-commitment-free
  `n`-party malicious GMW word-state protocol over two local `DolevStrong.fMultiSyncSigWord`
  instances and local bidirectional `fot Bool`.
* `maliciousGMWWordSimOfDolevStrongBitOT`: composed straight-line dummy-adversary simulator against
  `fsfe (MPC.circuitFunctionality n wIn wOut C)`.
* `maliciousGMWWordOfDolevStrongBitOTErr`: call-indexed statistical error atop
  `authGMWOfDolevStrongBitOTErr`.
* `maliciousGMWWordOfDolevStrongBitOTThresholdSource`,
  `maliciousGMWWordOfDolevStrongBitOTThresholdCallSource`,
  `maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource`,
  `maliciousGMWWordOfDolevStrongBitOTExecCutThresholdCallSource`,
  `maliciousGMWAuthExecCutCallTarget`: uncapped and execution-capped threshold-`t` source profiles
  and call-indexed execution-capped target profile (reusing `maliciousGMWAuthTarget`,
  `maliciousGMWWordCallTarget`, and `maliciousGMWAuthExecCutTarget`).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `maliciousGMWWordOfDolevStrongBitOTThresholdSource_eligible_dummy`: `dummyAdversary` eligibility.
* `maliciousGMWWordProtocolOfDolevStrongBitOT_isPPT_of_fixedFinite`,
  `maliciousGMWWordSimOfDolevStrongBitOT_isPPT_of_fixedFinite`,
  `isPPT_compSim_maliciousGMWWordSimOfDolevStrongBitOT_of_fixedFinite`: fixed-instance uniform
  strict-PPT protocol and simulator certificates.
* `eval_exec_maliciousGMWWordProtocolOfDolevStrongBitOT_eq_compose`: exact execution equality
  expanding both Dolev–Strong slots into `DolevStrong.multiDSHybrid` composed with local ideal
  `DolevStrong.fMultiSyncSigWord`.
* `advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le`,
  `advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le_of_exact`,
  `advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le_of_empty_or_univ`,
  `eval_exec_maliciousGMWWordOfDolevStrongBitOT_eq_of_le_one`,
  `eval_exec_maliciousGMWWordOfDolevStrongBitOT_dummy_eq_of_le_one`,
  `negligible_maliciousGMWWordOfDolevStrongBitOTErr`: pointwise bounds, exact `n ≤ 1` equalities,
  and negligibility.
* `maliciousGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrongBitOT_dummyWitness_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrongBitOT_emulatesOn_admissible_of_syncBarrier_of_card_le`: uncapped
  call-indexed concrete and asymptotic emulation into `maliciousGMWWordCallTarget` and
  `maliciousGMWAuthTarget`.
* `execCap_maliciousGMWWordProtocolOfDolevStrongBitOT_of_cost`,
  `maliciousGMWWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrongBitOT_execCut_concreteEmulates_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le`,
  `maliciousGMWWordOfDolevStrongBitOT_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le`:
  steadiness-free, threshold-free real-side `Computational.ExecCap` and call-indexed concrete /
  asymptotic emulation into `maliciousGMWAuthExecCutCallTarget` and
  `maliciousGMWAuthExecCutTarget`.
* `isPPT_ideal_exec_maliciousGMWWordOfDolevStrongBitOT_of_cost`,
  `isPPT_real_exec_maliciousGMWWordOfDolevStrongBitOT_of_cost`: steadiness-free, threshold-free
  closed strict-PPT output laws of the untruncated ideal and real executions.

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
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface context.
* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, error bound, and profiles -/

/-- Unrouted network word port of `maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C`
(`[NeZero n]`, independent of `t`): the trivial `Unit` network port of `maliciousGMWAuthHybrid`
beside `authGMWOfDolevStrongBitOTRealNetPort n`. -/
noncomputable abbrev maliciousGMWWordOfDolevStrongBitOTNetPort (n : ℕ) [NeZero n] :
    WordPort (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n)
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (authGMWOfDolevStrongBitOTRealNetPort n)

/-- Statically routed real-world network word port of
`maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C` (`[NeZero n]`, independent of `t`). -/
noncomputable abbrev maliciousGMWWordOfDolevStrongBitOTRealNetPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)) :=
  WordPort.sum (sfePartyPort n wIn wOut) (maliciousGMWWordOfDolevStrongBitOTNetPort n)

/-- Library construction (no cited definition): intermediate fixed-circuit (`C`), static-corruption,
broadcast-free, pairwise-commitment-free `n`-party malicious GMW word-state protocol composing
`maliciousGMWAuthHybrid n wIn wOut C` with
`authGMWWordProtocolOfDolevStrongBitOT n t (gmwCap n wIn wOut C)`. Its only ideal subroutines are
two separate local instances of `DolevStrong.fMultiSyncSigWord` and local bidirectional `fot Bool`.
Retains the synchronous `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and slot-`1`
`MultiHComNetQ.abort` barriers (`#1212`, `#5285`). -/
@[expose] def maliciousGMWWordProtocolOfDolevStrongBitOT (n t wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Protocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) :=
  compose (maliciousGMWAuthHybrid n wIn wOut C)
    (authGMWWordProtocolOfDolevStrongBitOT n t (gmwCap n wIn wOut C))

/-- Library construction (no cited definition): composed straight-line dummy-adversary simulator for
`maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`, fixed before the control port, adversary,
corruption set, environment, and auxiliary-input sampler. -/
@[expose] def maliciousGMWWordSimOfDolevStrongBitOT (n t wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Adversary n
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n))
      (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut) :=
  compSim (maliciousGMWAuthSim n wIn wOut C)
    (hybridSim (authGMWWordSimOfDolevStrongBitOT n t (gmwCap n wIn wOut C)))

/-- Statistical error of `maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C` when `q`
external calls enter the composition: `authGMWOfDolevStrongBitOTErr` at capacity
`gmwCap n wIn wOut C`, after absorbing `maliciousGMWAuthHybrid` (constant call budget
`gmwHybridBudget n wIn wOut C`). -/
@[expose] noncomputable def maliciousGMWWordOfDolevStrongBitOTErr (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ q : ℕ) : ℝ≥0 :=
  authGMWOfDolevStrongBitOTErr n (gmwCap n wIn wOut C) κ
    (ucAbsorbBound q (gmwHybridBudget n wIn wOut C))

/-- Library construction (no cited definition): uncapped threshold-`t` real-world computational UC
profile for `maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C` over control port
`control`. Restricts adversaries to `SteadyAdversaryAdmissible` (`#5293`), static corruption sets to
`Cset.card ≤ t ∨ Cset = Finset.univ`, and non-downward-closed corruption sets to environments with a
`z`-uniform polynomial external-call bound on `absorbAdversary Cset A Z`
(`ProbOracleComp.IsQueryBounded`, `#10521`). -/
@[expose] noncomputable def maliciousGMWWordOfDolevStrongBitOTThresholdSource (n t wIn wOut : ℕ)
    [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R where
  network := maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut
  adversary :=
    SteadyAdversaryAdmissible (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut) control
  tester A Cset Z := (Cset.card ≤ t ∨ Cset = Finset.univ) ∧
    ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
      ∃ pZ : Polynomial ℕ, ∀ κ z,
        ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) (pZ.eval κ))

/-- `maliciousGMWWordOfDolevStrongBitOTThresholdSource n t wIn wOut control` indexed by the
external-call count `q : ℕ` (`ProbOracleComp.IsQueryBounded`, private coins uncharged) of
`absorbAdversary Cset A Z` when `Cset` is not downward closed. Pairs with
`maliciousGMWWordCallTarget n wIn wOut control`. -/
@[expose] def maliciousGMWWordOfDolevStrongBitOTThresholdCallSource (n t wIn wOut : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      Q R ℕ where
  adversary := (maliciousGMWWordOfDolevStrongBitOTThresholdSource n t wIn wOut control).Eligible
    control
  tester κ q A Cset Z draw := (Cset.card ≤ t ∨ Cset = Finset.univ) ∧
    ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
      ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q)

/-- Library construction (no cited definition): execution-capped threshold-`t` source profile for
`maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C` (`#1212`, `#5293`, `#10521`), built via
`Computational.Profile.andTester`. Keeps `SteadyAdversaryAdmissible` and
`Cset.card ≤ t ∨ Cset = Finset.univ`, replaces the `z`-uniform call-bound clause by
`HasPolyRequestCost (sfePartyPort n wIn wOut) control Z` on the environment alone (over all reply
sequences), and mentions neither the adversary, simulator, protocol, circuit, nor corruption set in
the added clause. -/
@[expose] noncomputable def maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource
    (n t wIn wOut : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R :=
  Computational.Profile.andTester
    { maliciousGMWWordOfDolevStrongBitOTThresholdSource n t wIn wOut control with
      tester := fun _ Cset _ => Cset.card ≤ t ∨ Cset = Finset.univ }
    fun _ _ Z => HasPolyRequestCost (sfePartyPort n wIn wOut) control Z

/-- `maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource` indexed by the external-call count
`q : ℕ` (`ProbOracleComp.IsQueryBounded`, private coins uncharged) of `absorbAdversary Cset A Z`
when `Cset` is not downward closed (`#10521`, `#5293`). -/
@[expose] def maliciousGMWWordOfDolevStrongBitOTExecCutThresholdCallSource (n t wIn wOut : ℕ)
    [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
      Q R ℕ where
  adversary := (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource n t wIn wOut
    control).Eligible control
  tester κ q A Cset Z draw :=
    (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource n t wIn wOut control).Tests
        (sfePartyPort n wIn wOut) control A Cset Z ∧
      ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
        ∀ z ∈ (draw κ).eval.support,
          ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q)

/-- Library definition (no cited definition): `maliciousGMWAuthExecCutTarget n wIn wOut C control`
with a trivial call index `ℕ`, for call-indexed concrete emulation into the execution-capped SFE
target (`#10521`), mirroring `authGMWExecCutCallTarget`. -/
@[expose] def maliciousGMWAuthExecCutCallTarget (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) Q R ℕ where
  adversary := (maliciousGMWAuthExecCutTarget n wIn wOut C control).Eligible control
  tester _ _ S Cset Z _ :=
    (maliciousGMWAuthExecCutTarget n wIn wOut C control).Tests (sfePartyPort n wIn wOut) control
      S Cset Z

/-- `dummyAdversary` is eligible for `maliciousGMWWordOfDolevStrongBitOTThresholdSource` (and
definitionally for `maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource`) over
`maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut`. -/
theorem maliciousGMWWordOfDolevStrongBitOTThresholdSource_eligible_dummy (n t wIn wOut : ℕ)
    [NeZero n] :
    (maliciousGMWWordOfDolevStrongBitOTThresholdSource n t wIn wOut
        (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut)).Eligible
      (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut),
    steadyAdversaryAdmissible_dummy n (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut)⟩

/-! ### Fixed-instance protocol and simulator strict-PPT certificates -/

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(n, t, wIn, wOut, |C|)` strict PPT across growing circuit families because
`(n, t, wIn, wOut, C)` and constant `gmwCap n wIn wOut C` are fixed outside `Protocol.IsPPT`, with
implicit constant exponential in `n * (t + 2)` inherited from `DolevStrong.dsGrowthConst`; not ITM
UC [Canetti2020]): `maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C` satisfies
`Protocol.IsPPT` over `(sfePartyPort n wIn wOut, maliciousGMWWordOfDolevStrongBitOTNetPort n)` for
every fixed `n ≥ 1` and `t : ℕ`. -/
theorem maliciousGMWWordProtocolOfDolevStrongBitOT_isPPT_of_fixedFinite (n t wIn wOut : ℕ)
    [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C).IsPPT
      (sfePartyPort n wIn wOut) (maliciousGMWWordOfDolevStrongBitOTNetPort n) :=
  maliciousGMWAuthHybrid_isPPT_compose_of_fixedFinite n wIn wOut C
    (authGMWWordProtocolOfDolevStrongBitOT_isPPT n t (.const (gmwCapVal n wIn wOut C)))

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(n, t, wIn, wOut, |C|)` strict PPT across growing circuit families because
`(n, t, wIn, wOut, C)` and constant `gmwCap n wIn wOut C` are fixed outside `Adversary.IsPPT`, with
implicit constant exponential in `n * (t + 2)` inherited from `DolevStrong.dsGrowthConst`; not ITM
UC [Canetti2020]): `maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C` satisfies
`Adversary.IsPPT` over
`(gmwAuthIdealNetPort n wIn wOut, maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut)` for
every fixed `n ≥ 1` and `t : ℕ`. -/
theorem maliciousGMWWordSimOfDolevStrongBitOT_isPPT_of_fixedFinite (n t wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C).IsPPT
      (gmwAuthIdealNetPort n wIn wOut)
      (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut) :=
  isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite n wIn wOut C
    (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut)
    (Adversary.IsPPT.hybridSim (sfePartyPort n wIn wOut)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWWordSimOfDolevStrongBitOT_isPPT n t (cap := gmwCap n wIn wOut C)
        (.const (gmwCapVal n wIn wOut C))))

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` / `#5293` (not ITM
UC [Canetti2020]): every `SteadyAdversaryAdmissible` adversary `A` over
`maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut` compiles via
`maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C` to a uniform strict-PPT simulator against
`gmwAuthIdealNetPort n wIn wOut`. -/
theorem isPPT_compSim_maliciousGMWWordSimOfDolevStrongBitOT_of_fixedFinite (n t wIn wOut : ℕ)
    [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R}
    (hA : SteadyAdversaryAdmissible
      (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut) control A) :
    (compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) control :=
  hA.isPPT_compSim (maliciousGMWWordSimOfDolevStrongBitOT_isPPT_of_fixedFinite n t wIn wOut C)

/-! ### Dual-slot expansion, pointwise statistical bounds, and exact zero-error boundaries -/

/-- Exact execution-law equality expanding both `DolevStrong.multiDSWordProtocol` instances (outer
slot `0` and slot `1`'s inner slot `0`) of
`maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C` into `DolevStrong.multiDSHybrid`
composed with separate local ideal `DolevStrong.fMultiSyncSigWord` instances. Together with
`multiHComPairSubsOfBitOT` and `hComMulWordProtocolOfBitOT` (over `fot Bool`), only
`DolevStrong.fMultiSyncSigWord` and `fot Bool` remain as ideal subroutines. Holds for every `n`
(including `n = 0` and `n = 1`), `t`, `wIn`, `wOut`, `C`, adversary `A`, static corruption set
`Cset` (no threshold premise), environment `Z`, `κ`, and `z`. -/
theorem eval_exec_maliciousGMWWordProtocolOfDolevStrongBitOT_eq_compose (n t wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    let cap := gmwCap n wIn wOut C
    (exec (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C) A Cset Z κ z).eval =
      (exec (compose (maliciousGMWAuthHybrid n wIn wOut C)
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
  rw [exec_eq_exec_dummy, maliciousGMWWordProtocolOfDolevStrongBitOT, exec_compose_dummy,
    eval_exec_authGMWWordProtocolOfDolevStrongBitOT_eq_compose, ← exec_compose_dummy,
    ← exec_eq_exec_dummy]

private theorem advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_eq (n t wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A) Cset Z κ z =
      advantage (authGMWWordProtocolOfDolevStrongBitOT n t (gmwCap n wIn wOut C))
        (fAuthGMWWord n (gmwCap n wIn wOut C)).toProtocol (dummyAdversary n _ _)
        (compSim (authGMWWordSimOfDolevStrongBitOT n t (gmwCap n wIn wOut C))
          (dummyAdversary n _ _)) Cset
        (absorbHybrid Cset (maliciousGMWAuthHybrid n wIn wOut C) (absorbAdversary Cset A Z))
        κ z := by
  rw [advantage_compSim, advantage_compSim_dummy, advantage, advantage,
    maliciousGMWWordProtocolOfDolevStrongBitOT, exec_compose_dummy,
    maliciousGMWWordSimOfDolevStrongBitOT, eval_exec_compSim_maliciousGMWAuthSim_hybridSim_eq]

/-- Intermediate `#1212` step (synchronous barriers `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and `MultiHComNetQ.abort` retained; two local `DolevStrong.fMultiSyncSigWord`
instances and local bidirectional `fot Bool`; pull-based word-port model, not ITM UC [Canetti2020],
and neither `Computational.Realizes` nor `Computational.BoundedEmulation`): for every `n`
(including `n = 0` and `n = 1`), `t`, `wIn`, `wOut`, `C`, (possibly unbounded) adversary `A`, static
corruption set `Cset` with `Cset.card ≤ t ∨ Cset = Finset.univ`, and environment `Z` such that
`absorbAdversary Cset A Z κ z` makes at most `q` external calls (`ProbOracleComp.IsQueryBounded`,
private coins uncharged), the distinguishing advantage is at most
`maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C κ q`. -/
theorem advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le (n t wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R)
    {Cset : Finset (Fin n)} (hC : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ q : ℕ) (z : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A) Cset Z κ z ≤
      maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C κ q := by
  rw [advantage_compSim]
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ Cset _ hq
  refine hle.trans ?_
  rw [← advantage_compSim_dummy, advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_eq]
  refine advantage_authGMWWordOfDolevStrongBitOT_compSim_le t (gmwCap n wIn wOut C) _ hC _ κ _ z ?_
  rw [absorbAdversary_dummy, absorbAdversary_dummy]
  exact (isQueryBounded_absorbHybrid_maliciousGMWAuthHybrid n wIn wOut C Cset (fun _ _ => prog)
    hprog).of_le fun op => by cases op <;> simp

/-- Intermediate `#1212` step (same model boundary as
`advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le`): when
`Cset.card ≤ t ∨ Cset = Finset.univ` and `Cset` is downward closed
(`∀ i j, i < j → j ∈ Cset → i ∈ Cset`), the string-OT error vanishes and the call-independent bound
`authGMWOfBitOTBaseErr n (gmwCap n wIn wOut C) κ` holds for every (possibly unbounded) adversary and
environment. That base bound is `0` at `n = 0` and strictly positive for every `n ≥ 1`. -/
theorem advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le_of_exact (n t wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R)
    {Cset : Finset (Fin n)} (hC : Cset.card ≤ t ∨ Cset = Finset.univ)
    (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (gmwCap n wIn wOut C) κ := by
  rw [advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_eq]
  exact advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_exact t (gmwCap n wIn wOut C) _ hC
    hdown _ κ z

/-- Intermediate `#1212` step (same model boundary as
`advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le`): when `Cset = ∅ ∨ Cset = Finset.univ`,
for every `n` (including `n = 0` and `n = 1`), `t` (no threshold premise), `wIn`, `wOut`, `C`, and
unbounded `A`, `Z`, only the `pairCount n` committed-AND soundness terms
`mulExtCap (authGMWPairCap (gmwCap n wIn wOut C)) κ * 2⁻¹ ^ κ` remain, with no call bound. -/
theorem advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le_of_empty_or_univ (n t wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R)
    {Cset : Finset (Fin n)} (hC : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A) Cset Z κ z ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (gmwCap n wIn wOut C)) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  rw [advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_eq]
  exact advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_empty_or_univ t (gmwCap n wIn wOut C)
    _ hC _ κ z

/-- Exact `n ≤ 1` boundary (`#1212`, same model boundary as
`advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le`): for `n ≤ 1` (`n = 0` or `n = 1`, where
`pairCount n = 0`), `maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C` under any adversary
`A` and `fsfe (MPC.circuitFunctionality n wIn wOut C)` under
`compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A` have identical execution
distributions for every threshold `t : ℕ` (including `t = 0`), corruption set `Cset`, environment
`Z`, `κ`, and `z`. -/
theorem eval_exec_maliciousGMWWordOfDolevStrongBitOT_eq_of_le_one {n : ℕ} (hn : n ≤ 1)
    (t wIn wOut : ℕ) (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A) Cset Z κ z).eval := by
  have hC : Cset = ∅ ∨ Cset = Finset.univ := by
    rcases Cset.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · exact .inl h
    · exact .inr (Finset.eq_univ_of_forall fun j => (Fin.ext (by omega) : j = i) ▸ hi)
  have hp : pairCount n = 0 := by rcases n with _ | _ | _ <;> first | decide | omega
  have hle := advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le_of_empty_or_univ n t wIn wOut
    C A hC Z κ z
  rw [hp, Nat.cast_zero, zero_mul] at hle
  exact Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hle)

/-- Exact `n ≤ 1` dummy-adversary boundary (`#1212`, same model boundary as
`advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le`): for `n ≤ 1`, simulation of
`dummyAdversary` by `maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C` is exact for every `t`,
`wIn`, `wOut`, `C`, `Cset`, `Z`, `κ`, and `z`. -/
theorem eval_exec_maliciousGMWWordOfDolevStrongBitOT_dummy_eq_of_le_one {n : ℕ} (hn : n ≤ 1)
    (t wIn wOut : ℕ) (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)))
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C) (dummyAdversary n _ _) Cset Z
        κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) Cset Z κ z).eval := by
  simpa only [exec_compSim, absorbAdversary_dummy] using
    eval_exec_maliciousGMWWordOfDolevStrongBitOT_eq_of_le_one hn t wIn wOut C
      (dummyAdversary n _ _) Cset Z κ z

/-- `maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C κ (q κ)` is negligible for every fixed
`(n, wIn, wOut, C)` (including `n = 0`) and every polynomially bounded external-call schedule `q`.
-/
theorem negligible_maliciousGMWWordOfDolevStrongBitOTErr (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {q : ℕ → ℕ}
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C κ (q κ)) :=
  negligible_authGMWOfDolevStrongBitOTErr n (.const (gmwCapVal n wIn wOut C))
    (by
      unfold ucAbsorbBound
      fun_prop)

/-! ### Uncapped concrete and asymptotic emulation steps -/

/-- Synchronous-barrier, threshold-`t` step of `#1212` over two local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (restrictions as in the
module docstring, including fixed `(n, t, wIn, wOut, C)` `#5285`,
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` `#5293`, external-call index when
`Cset` is not downward closed, and uncapped target `#10521`; not ITM UC [Canetti2020]):
call-indexed `Computational.ConcreteWitness` pairing every eligible `A` with
`compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A` and error
`maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C`. -/
theorem maliciousGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R}
    (hA : (maliciousGMWWordOfDolevStrongBitOTThresholdSource n t wIn wOut control).Eligible
      control A) :
    Computational.ConcreteWitness
      (maliciousGMWWordOfDolevStrongBitOTThresholdCallSource n t wIn wOut control)
      (maliciousGMWWordCallTarget n wIn wOut control)
      (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A) (fun _ q => q)
      (maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C) where
  eligible := ⟨isPPT_compSim_maliciousGMWWordSimOfDolevStrongBitOT_of_fixedFinite n t wIn wOut C
    hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q _ Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.2.elim
      (fun hdown => (advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le_of_exact n t wIn wOut
        C A h.1 hdown Z κ z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le n t wIn wOut C A h.1 Z κ q
        z (hq z hz)

/-- Synchronous-barrier, threshold-`t` step of `#1212` over two local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (restrictions as in
`maliciousGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le`; neither
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): call-indexed
`Computational.ConcreteEmulates` into `maliciousGMWWordCallTarget n wIn wOut control` with
adversary-uniform error `maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C`. -/
theorem maliciousGMWWordOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMWWordOfDolevStrongBitOTThresholdCallSource n t wIn wOut control)
      (maliciousGMWWordCallTarget n wIn wOut control)
      (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol (fun _ q => q)
      (maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C) :=
  fun _ hA => ⟨_, maliciousGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
    n t wIn wOut C control hA⟩

/-- Synchronous-barrier, threshold-`t` step of `#1212` over two local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (restrictions as in
`maliciousGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le`; not ITM UC
[Canetti2020]): asymptotic `Computational.Witness` pairing every eligible `A` with
`compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A` into
`maliciousGMWAuthTarget n wIn wOut Q R`. -/
theorem maliciousGMWWordOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R}
    (hA : (maliciousGMWWordOfDolevStrongBitOTThresholdSource n t wIn wOut control).Eligible
      control A) :
    Computational.Witness (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfDolevStrongBitOTThresholdSource n t wIn wOut control)
      (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A) := by
  have w := maliciousGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le n t wIn
    wOut C control hA
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ draw _ => ?_⟩
  obtain hdown | ⟨pZ, hpZ⟩ := hZ.2.2
  · exact negligible_of_le (negligible_maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C
      (.const 0)) fun κ => w.bound κ 0 Cset Z draw ⟨hZ.2.1, .inl hdown⟩
  · exact negligible_of_le (negligible_maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C
      (by fun_prop)) fun κ => w.bound κ (pZ.eval κ) Cset Z draw ⟨hZ.2.1, .inr fun z _ => hpZ κ z⟩

/-- Synchronous-barrier, threshold-`t` step of `#1212` over two local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (restrictions as in the
module docstring, including `Cset.card ≤ t ∨ Cset = Finset.univ` and uncapped target `#10521`; not
ITM UC [Canetti2020]): `maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C` directly simulates
`dummyAdversary` with no `SteadyAdversaryAdmissible` premise. -/
theorem maliciousGMWWordOfDolevStrongBitOT_dummyWitness_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.Witness (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut)
      (maliciousGMWWordOfDolevStrongBitOTThresholdSource n t wIn wOut
        (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut))
      (maliciousGMWAuthTarget n wIn wOut
        (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n))
        (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)))
      (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) :=
  have w := maliciousGMWWordOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le n t wIn
    wOut C (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut)
    (maliciousGMWWordOfDolevStrongBitOTThresholdSource_eligible_dummy n t wIn wOut)
  ⟨⟨maliciousGMWWordSimOfDolevStrongBitOT_isPPT_of_fixedFinite n t wIn wOut C, trivial⟩,
    fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z hZ =>
      (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
        rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Synchronous-barrier, threshold-`t` step of `#1212` over two local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (restrictions as in
`maliciousGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le`; neither
`Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): asymptotic
uniform strict-PPT `Computational.EmulatesOn` of `fsfe (MPC.circuitFunctionality n wIn wOut C)` by
`maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C` into
`maliciousGMWAuthTarget n wIn wOut Q R`. -/
theorem maliciousGMWWordOfDolevStrongBitOT_emulatesOn_admissible_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfDolevStrongBitOTThresholdSource n t wIn wOut control)
      (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun _ hA => ⟨_, maliciousGMWWordOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le
    n t wIn wOut C control hA⟩

/-! ### Execution caps, `Profile.execCut` emulation, and closed strict-PPT output laws -/

/-- For a strict-PPT, `AdversaryRequestCostBounded` adversary `A` and a `HasPolyRequestCost`
environment `Z`, the untruncated real execution of
`maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C` at fixed `(n, t, wIn, wOut, C)` carries
the full `Computational.ExecCap` (`#10521`, `#5285`) for every threshold `t` and every static
corruption set `Cset`. Requires neither `SteadyAdversaryAdmissible`, nor `Environment.IsPPT`, nor a
corruption-threshold bound, nor a call bound. -/
theorem execCap_maliciousGMWWordProtocolOfDolevStrongBitOT_of_cost (n t wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut) control A) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (hcost : HasPolyRequestCost (sfePartyPort n wIn wOut) control Z) :
    Computational.ExecCap (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfDolevStrongBitOTNetPort n) control
      (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C) A Cset Z :=
  execCap_sfeProtocol_of_cost n wIn wOut
    (maliciousGMWWordProtocolOfDolevStrongBitOT_isPPT_of_fixedFinite n t wIn wOut C)
    hA hcostA Cset Z hcost

/-- Synchronous-barrier, threshold-`t` step of `#1212` / `#10521` over two local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (restrictions as in the
module docstring, including fixed `(n, t, wIn, wOut, C)` `#5285`,
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` `#5293`, `HasPolyRequestCost`, and
external-call index when `Cset` is not downward closed; not ITM UC [Canetti2020]): call-indexed
`Computational.ConcreteWitness` into `maliciousGMWAuthExecCutCallTarget n wIn wOut C control` with
error `maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C`. -/
theorem maliciousGMWWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R}
    (hA : (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource n t wIn wOut
      control).Eligible control A) :
    Computational.ConcreteWitness
      (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdCallSource n t wIn wOut control)
      (maliciousGMWAuthExecCutCallTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A) (fun _ q => q)
      (maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C) where
  eligible := ⟨isPPT_compSim_maliciousGMWWordSimOfDolevStrongBitOT_of_fixedFinite n t wIn wOut C
    hA.2, trivial⟩
  carry
    | _, _, Cset, Z, _, ⟨⟨hZ, _, hcost⟩, _⟩ => ⟨hZ, execCap_fsfe_circuitFunctionality_of_cost n wIn
        wOut C (isPPT_compSim_maliciousGMWWordSimOfDolevStrongBitOT_of_fixedFinite n t wIn wOut C
          hA.2) Cset Z hcost⟩
  bound
    | κ, q, Cset, Z, draw, ⟨⟨_, hC, _⟩, hq⟩ =>
        (maliciousGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le n t wIn wOut C
          control hA).bound κ q Cset Z draw ⟨hC, hq⟩

/-- Synchronous-barrier, threshold-`t` step of `#1212` / `#10521` over two local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (restrictions as in
`maliciousGMWWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncBarrier_of_card_le`; neither
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): call-indexed
`Computational.ConcreteEmulates` into `maliciousGMWAuthExecCutCallTarget n wIn wOut C control` with
adversary-uniform error `maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C`. -/
theorem maliciousGMWWordOfDolevStrongBitOT_execCut_concreteEmulates_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdCallSource n t wIn wOut control)
      (maliciousGMWAuthExecCutCallTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol (fun _ q => q)
      (maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C) :=
  fun _ hA =>
    ⟨_, maliciousGMWWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncBarrier_of_card_le
      n t wIn wOut C control hA⟩

/-- Synchronous-barrier, threshold-`t` step of `#1212` / `#10521` over two local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (restrictions as in the
module docstring, including `Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible`
`#5293`, and `HasPolyRequestCost`; not ITM UC [Canetti2020]): asymptotic `Computational.Witness`
pairing every eligible `A` with `compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A`
into `maliciousGMWAuthExecCutTarget n wIn wOut C control`, with no separate call-bound clause for
non-downward-closed `Cset`. -/
theorem maliciousGMWWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R}
    (hA : (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource n t wIn wOut
      control).Eligible control A) :
    Computational.Witness (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource n t wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A) := by
  have w := maliciousGMWWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncBarrier_of_card_le
    n t wIn wOut C control hA
  refine ⟨w.eligible, fun Cset Z hZ => ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost n wIn wOut
      C w.eligible.1 Cset Z hZ.2.2⟩, fun Cset Z hZ draw hdraw => ?_⟩
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut) control hA.2.requestCostBounded
      Cset Z hZ.2.2) hdraw
  exact negligible_of_le (negligible_maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C hq)
    fun κ => w.bound κ (q κ) Cset Z draw ⟨hZ, .inr (hcalls κ)⟩

/-- Synchronous-barrier, threshold-`t` step of `#1212` / `#10521` over two local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (restrictions as in the
module docstring, including `Cset.card ≤ t ∨ Cset = Finset.univ` and `HasPolyRequestCost`; not ITM
UC [Canetti2020]): `maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C` directly simulates
`dummyAdversary` into `maliciousGMWAuthExecCutTarget`, with no `SteadyAdversaryAdmissible` premise
and no separate call-bound clause. -/
theorem maliciousGMWWordOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.Witness (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut)
      (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource n t wIn wOut
        (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut))
      (maliciousGMWAuthExecCutTarget n wIn wOut C
        (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut))
      (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) :=
  have hS := maliciousGMWWordSimOfDolevStrongBitOT_isPPT_of_fixedFinite n t wIn wOut C
  have w := maliciousGMWWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le
    n t wIn wOut C (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut)
    (maliciousGMWWordOfDolevStrongBitOTThresholdSource_eligible_dummy n t wIn wOut)
  ⟨⟨hS, trivial⟩, fun Cset Z hZ => ⟨hZ.1, execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C hS
      Cset Z hZ.2.2⟩,
    fun Cset Z hZ => (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Synchronous-barrier, threshold-`t` step of `#1212` / `#10521` over two local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (restrictions as in the
module docstring; neither `Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC
[Canetti2020]): uniform strict-PPT `Computational.EmulatesOn` of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` by
`maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C` into the execution-capped target
`maliciousGMWAuthExecCutTarget n wIn wOut C control`, for every fixed `n ≥ 1`, `t`, `wIn`, `wOut`,
and Boolean circuit `C`. -/
theorem maliciousGMWWordOfDolevStrongBitOT_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le
    (n t wIn wOut : ℕ) [NeZero n] (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource n t wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun _ hA =>
    ⟨_, maliciousGMWWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le
      n t wIn wOut C control hA⟩

/-- For a strict-PPT, `AdversaryRequestCostBounded` adversary `A` and a strict-PPT
`HasPolyRequestCost` environment `Z`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes
the output law of the untruncated ideal execution of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` with
`compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A`, at fixed `(n, t, wIn, wOut, C)`
(`#10521`, `#5285`), for every threshold `t` and every static corruption set `Cset`. Neither
`SteadyAdversaryAdmissible`, nor a corruption-threshold bound, nor a call bound is required because
`A` is absorbed into `Z` along `exec_compSim`. -/
theorem isPPT_ideal_exec_maliciousGMWWordOfDolevStrongBitOT_of_cost (n t wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut) control A) (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : Z.IsPPT (sfePartyPort n wIn wOut) control)
    (hcost : HasPolyRequestCost (sfePartyPort n wIn wOut) control Z) :
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A) Cset Z κ z) := by
  have hS := maliciousGMWWordSimOfDolevStrongBitOT_isPPT_of_fixedFinite n t wIn wOut C
  have hcaps := execCap_fsfe_circuitFunctionality_of_cost n wIn wOut C hS Cset
    (absorbAdversary Cset A Z)
    (hasPolyRequestCost_absorbAdversary (sfePartyPort n wIn wOut)
      (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut) control hcostA Cset Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (fsfe_circuitFunctionality_isPPT_of_fixedFinite n wIn wOut C).toProtocol hS
    (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := sfePartyPort n wIn wOut)).replyCapOn_of_cost Cset Z hcost))
    Cset hcaps.1 hcaps.2

/-- For a strict-PPT, `AdversaryRequestCostBounded` adversary `A` and a strict-PPT
`HasPolyRequestCost` environment `Z`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes
the output law of the untruncated real execution of
`maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C` with `A`, at fixed
`(n, t, wIn, wOut, C)` (`#10521`, `#5285`), for every threshold `t` and every static corruption set
`Cset`. Neither `SteadyAdversaryAdmissible`, nor a corruption-threshold bound, nor a call bound is
required. -/
theorem isPPT_real_exec_maliciousGMWWordOfDolevStrongBitOT_of_cost (n t wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R}
    (hA : A.IsPPT (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut) control)
    (hcostA : AdversaryRequestCostBounded
      (maliciousGMWWordOfDolevStrongBitOTRealNetPort n wIn wOut) control A) (Cset : Finset (Fin n))
    {Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R}
    (hZ : Z.IsPPT (sfePartyPort n wIn wOut) control)
    (hcost : HasPolyRequestCost (sfePartyPort n wIn wOut) control Z) :
    IsPPT encBool (fun κ z =>
      exec (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex (sfeInputPort wIn wOut))
    (maliciousGMWWordProtocolOfDolevStrongBitOT_isPPT_of_fixedFinite n t wIn wOut C)
    hA hcostA Cset hZ hcost

end Cslib.Crypto.Protocols.UC

end
