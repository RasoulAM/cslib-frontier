/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.HandlerBounds
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfDolevStrong
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfDolevStrongBitOT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.ProtocolPPT
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT `n`-Party Authenticated GMW over Dolev–Strong and Bit OT

Intermediate step of `#1212` and `#10521` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, a point-to-point-channel realization, and interactive Turing
machine UC [Canetti2020]; `#1212`, `#5293`, and `#10521` remain open).

`authGMWWordProtocolOfDolevStrong n t cap` emulates `fAuthGMWWord n cap` with
`DolevStrong.multiDSWordProtocol` in slot `0`, ideal `fMultiHComWord` in slot `1`, and
`pairCount n` pairwise-embedded ideal `fHComMulWord` sessions in slots `e + 2`. This module
replaces slot `1` by `multiHComWordProtocolOfDolevStrongBitOT n t (authGMWMultiCap n cap)` and each
pairwise slot `e + 2` by a pairwise-embedded copy of
`hComMulWordProtocolOfBitOT (authGMWPairCap cap)`. The resulting protocol
`authGMWWordProtocolOfDolevStrongBitOT n t cap` keeps only two local instances of
`DolevStrong.fMultiSyncSigWord` and local 1-out-of-2 bit OT `fot Bool` as ideal subroutines: no
`fMultiBCWord`, no shared broadcast transcript (`AuthGMWWordState.HybridState.pub` or
`MultiHComHybridWordState.pub`), and no `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`,
`fHCom2Word`, or `fMulOTWord` remains. Both uncapped emulation (into `authGMWWordTarget` and
`authGMWWordCallTarget`) and `Computational.Profile.execCut` target hardening (into
`authGMWExecCutTarget` and `authGMWExecCutCallTarget`, plus real-side `Computational.ExecCap` and
closed strict-PPT output laws) are proved here.

## Proof outline

* **Tail hop.** `authGMWWordTailSimOfDolevStrongBitOT n t cap` runs `dummyAdversary` on slot `0`,
  `multiHComWordSimOfDolevStrongBitOT` on slot `1`, and pairwise-embedded `hComMulWordSimOfBitOT` on
  each slot `e + 2`. By `advantage_composeHetFamily_le_sum`, slot `0` contributes `0`, and
  slot `1` contributes at most `multiHComErr` plus the crossing-pair bit-OT commitment error when
  `C.card ≤ t ∨ C = Finset.univ`.
* **Pairwise slots and external-call counting.** For a general corruption set, each pairwise slot
  `e + 2` uses `advantage_hComMulWordProtocolOfBitOT_dummy_le`, which counts calls at
  `pairCorrupt = {1}`. Coin fixing (`exists_isQueryBounded_env_advantage_le`) turns an external-call
  bound `q` (`ProbOracleComp.IsQueryBounded`, private coins uncharged) into an all-call bound before
  absorbing `authGMWHybridWordOfBC` (giving `ucAbsorbBound q (authGMWBCHybridBudget n)` calls).
  Because `SSP.hybridReductionDep` simulates every other slot locally via closed `ProbComp` sampling
  and forwards only the target slot, `Machine.isExtQueryBounded_link` preserves that external-call
  count with no call-budget premise on the sibling slots; a second coin-fixing step and
  `restrictPairEnv_isQueryBounded` discharge `advantage_hComMulWordProtocolOfBitOT_dummy_le`.
* **Outer hop and error.** `advantage_authGMWWordOfDolevStrong_compSim_le` adds the outer error. The
  call-independent terms sum to the existing `authGMWOfBitOTBaseErr n cap κ` (both Dolev–Strong
  slots add zero error). Whenever `C` is downward closed (`∀ i j, i < j → j ∈ C → i ∈ C`), no call
  bound is needed and the error is `authGMWOfBitOTBaseErr n cap κ`. When `C = ∅ ∨ C = Finset.univ`,
  only `pairCount n` copies of the committed-AND term
  `mulExtCap (authGMWPairCap cap) κ * 2⁻¹ ^ κ` remain; for `n ≤ 1` (`pairCount n = 0`), simulation
  against `dummyAdversary` is exact (`eval_exec_authGMWWordOfDolevStrongBitOT_dummy_eq_of_le_one`).
* **Strict PPT and execution caps.** Both simulators are `SteadyAdversaryAdmissible`, so
  `authGMWWordSimOfDolevStrongBitOT n t cap` is strict PPT and `SteadyAdversaryAdmissible` for
  outer composition. On the `Computational.Profile.execCut` side,
  `authGMWOfDolevStrongBitOTExecCutThresholdSource` combines `C.card ≤ t ∨ C = Finset.univ` with
  `HasPolyRequestCost` via `Computational.Profile.andTester`, dropping the `z`-uniform polynomial
  call bound via `exists_polynomiallyBounded_calls_of_requestCost`. Real-side
  `Computational.ExecCap` and the real closed output law call `Computational.execCap_of_cost` and
  `isPPT_exec_of_cost`; the ideal-side caps reuse `execCap_fAuthGMWWord_of_cost` and
  `execCap_fAuthGMWWord_compSim_of_cost` directly (publicly re-exported by this module), and
  the ideal closed output law calls `isPPT_ideal_exec_fAuthGMWWord_compSim_of_cost`.

## Model boundary

Every result is an intermediate step toward `#1212` (not a registered textbook endpoint) in this
library's constant-party, single-session, static-corruption, pull-based, monolithic-state, uniform
strict-PPT word-port UC model, with zero computational hardness assumptions. Neither
`Computational.Realizes`, nor `Computational.BoundedEmulation`, nor equivalence with interactive
Turing machine UC [Canetti2020] is claimed. The suffix `_of_syncBarrier_of_card_le` marks the
retained synchronous barriers and the corruption-threshold restriction.

* **Synchronous barriers remain (`#1212`).** Neither `fMultiBCWord` nor either shared broadcast
  transcript remains. However, `authGMWHybridWordOfBC` retains monolithic synchronous
  `AuthGMWNetQ.finalizeWire` (branching directly on `i ∈ C`, implicitly relaying the input owner's
  `mpGMWPairLinIn` check, and updating all honest parties via
  `AuthGMWWordState.HybridState.setReadyAll`) and `Finset.Nonempty`-gated synchronous
  `AuthGMWNetQ.abort` (`AuthGMWWordState.HybridState.setAbortAll`, a no-op when `C = ∅`). Inside
  slot `1`, `multiHComHybridWordOfBC` retains `Finset.Nonempty`-gated synchronous
  `MultiHComNetQ.abort` (`MultiHComHybridWordState.setAbortAll`, a no-op when `C = ∅`). None of
  these barriers is derived from Dolev–Strong broadcast.
* **Local ideal hybrids and inline channels (`#1212`).** By
  `eval_exec_authGMWWordProtocolOfDolevStrongBitOT_eq_compose`, the two
  `DolevStrong.multiDSWordProtocol` slots expand into two separate local (non-global,
  simulator-emulated, not joint-state-merged) instances of `DolevStrong.fMultiSyncSigWord` with
  `t + 1` synchronous rounds and 1-bit payload cap (`multiBCBitMsgCap` and `multiHComBCMsgCap`):
  outer slot `0` at capacity `authGMWBCCap n cap`, and slot `1`'s inner slot `0` at capacity
  `multiHComBCCap n (authGMWMultiCap n cap)`. All remaining ideal subroutines are local `fot Bool`
  in nested dynamic-SID sessions beneath each unordered pair `(pair0 e, pair1 e)`, in both
  directions (`pair0 e → pair1 e`, and party-swapped `pair1 e → pair0 e` via
  `hCom2BitOTWordProtocol`, with no OT reversal; `pair0 e → pair1 e` in `dynStringOTWordProtocol`).
  Authenticated point-to-point channels in `hComHybrid0Word`, `stringOTHybrid`, and
  `comAndHybridWord` are modeled inline, and challenge deliveries of `comAndHybridWord` and
  `hComMulHybridWord` accept adversary-supplied bit lists.
* **Fixed `(n, t)`, threshold, and constants.** `n` and `t` are fixed constants, not functions of
  `κ`. Closeness requires `C.card ≤ t ∨ C = Finset.univ` (at `t = n - 1` for `n ≥ 1`,
  `DolevStrong.card_le_pred_or_eq_univ` covers every `C`). Implicit strict-PPT constants are
  exponential in `n * (t + 2)` via `DolevStrong.dsGrowthConst`, because `DolevStrong.dsHybrid` omits
  the two-value relay cap and per-round deduplication of [DolevStrong1983], §4, Theorem 3; no
  quadratic communication bound is claimed.
* **Boundary cases (`n = 0, 1`, `C = ∅`, `C = Finset.univ`).** The expansion equality and pointwise
  bounds hold for every `n : ℕ` (including `n = 0` and `n = 1`) and arbitrary `cap`;
  `negligible_authGMWOfDolevStrongBitOTErr` holds for every `n : ℕ` and polynomially bounded `cap`
  and `q`. Ports, profiles, strict-PPT certificates, execution caps,
  output laws, and emulation theorems require `[NeZero n]` (at `n = 0`, `Fin 0 × AuthGMWInput 0` and
  `AuthGMWOfDolevStrongBitOTSubBackQ 0 0` are empty, so no total `WordPort` exists). For `n ≤ 1`,
  `pairCount n = 0` and simulation is exact for all `t` and `C` (though the uniform bound
  `authGMWOfBitOTBaseErr 1 cap κ` retains `authGMWMultiCap 1 cap κ * 2⁻¹ ^ (κ + 1)` when
  `cap κ > 0`). For `n ≥ 2` and `C = ∅` or `C = Finset.univ`, exact simulation is not claimed: only
  the committed-AND bound `pairCount n * (mulExtCap (authGMWPairCap cap) κ * 2⁻¹ ^ κ)` remains.
* **Adversaries (`#5293`).** Source profiles restrict general adversaries to
  `SteadyAdversaryAdmissible`; dummy witnesses take no such premise, and the real-side
  `Computational.ExecCap` and both closed output laws require only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded`, for every `t` and every `C` (with no threshold or call bound).
* **Environments, concrete index, and targets (`#10521`).** Concrete emulation is indexed by the
  external-call count `q : ℕ` (`ProbOracleComp.IsQueryBounded`) rather than
  `Computational.RuntimeBudget`, because `Computational.RuntimeBudget` does not bound untruncated
  calls at non-downward-closed `C`. `authGMWWordTarget` and `authGMWWordCallTarget` impose no
  `Computational.ExecCap`. `authGMWOfDolevStrongBitOTExecCutThresholdSource` enforces
  `HasPolyRequestCost` over all reply sequences (not only reachable ones), excluding reply-feedback
  environments while admitting environments whose call count grows polynomially with `z.length`; for
  non-downward-closed `C` it is incomparable with `authGMWOfDolevStrongBitOTThresholdSource`.
* **Capacity, auxiliary input, and ideal endpoint.** Strict-PPT, execution-cap, output-law, and
  emulation theorems assume `ComputableInPolyTime cap encUnary encUnary` (which implies
  `PolynomiallyBounded cap`), because `hCom2BitOTWordProtocol` exchanges strings of length growing
  with `cap κ`. `Computational.Close` quantifies over uniform strict-PPT samplers rather than
  non-uniform advice. Only the word-state `fAuthGMWWord n cap` is targeted (its execution law equals
  `fAuthGMW n cap` by `eval_exec_fAuthGMWWord_eq`).
* **Computability.** `authGMWWordProtocolOfDolevStrongBitOT`,
  `authGMWWordTailSimOfDolevStrongBitOT`, `authGMWWordSimOfDolevStrongBitOT`, and the three
  `Computational.ConcreteProfile` definitions are computable Lean definitions (not marked
  `noncomputable`). The three word ports, the two `Computational.Profile` definitions, and
  `authGMWOfDolevStrongBitOTErr` are `noncomputable` (the ports inherit `noncomputable` from the
  imported `WordPort`s, and the error takes values in `ℝ≥0`).

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `AuthGMWOfDolevStrongBitOTSubBackQ`, `AuthGMWOfDolevStrongBitOTSubBackR`,
  `AuthGMWOfDolevStrongBitOTCompNetQ`, `AuthGMWOfDolevStrongBitOTCompNetR`,
  `AuthGMWOfDolevStrongBitOTRealQ`, `AuthGMWOfDolevStrongBitOTRealR`: slot, composed, and statically
  routed network wire types.
* `authGMWOfDolevStrongBitOTSubBackPort`, `authGMWOfDolevStrongBitOTCompNetPort`,
  `authGMWOfDolevStrongBitOTRealNetPort`: certified binary word ports (`n ≥ 1`).
* `authGMWWordProtocolOfDolevStrongBitOT`: the composed protocol.
* `authGMWWordTailSimOfDolevStrongBitOT`, `authGMWWordSimOfDolevStrongBitOT`: simulators against
  `authGMWWordProtocolOfDolevStrong` and `fAuthGMWWord`.
* `authGMWOfDolevStrongBitOTErr`: call-indexed statistical error atop `authGMWOfBitOTBaseErr`.
* `authGMWOfDolevStrongBitOTThresholdSource`, `authGMWOfDolevStrongBitOTThresholdCallSource`,
  `authGMWOfDolevStrongBitOTExecCutThresholdSource`,
  `authGMWOfDolevStrongBitOTExecCutThresholdCallSource`, `authGMWExecCutCallTarget`: uncapped and
  execution-capped source profiles and call-indexed execution-capped target profile.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `authGMWWordProtocolOfDolevStrongBitOT_isPPT`,
  `steadyAdversaryAdmissible_authGMWWordTailSimOfDolevStrongBitOT`,
  `steadyAdversaryAdmissible_authGMWWordSimOfDolevStrongBitOT`,
  `authGMWWordSimOfDolevStrongBitOT_isPPT`, `isPPT_compSim_authGMWWordSimOfDolevStrongBitOT`:
  uniform strict-PPT and steadiness certificates.
* `eval_exec_authGMWWordProtocolOfDolevStrongBitOT_eq_compose`: expands both Dolev–Strong slots into
  `DolevStrong.multiDSHybrid` over `DolevStrong.fMultiSyncSigWord`.
* `advantage_authGMWWordOfDolevStrongBitOT_tail_le`,
  `advantage_authGMWWordOfDolevStrongBitOT_compSim_le`,
  `advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_exact`,
  `advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_empty_or_univ`,
  `eval_exec_authGMWWordOfDolevStrongBitOT_dummy_eq_of_le_one`,
  `negligible_authGMWOfDolevStrongBitOTErr`: pointwise bounds, `n ≤ 1` exactness, and negligibility.
* `authGMWOfDolevStrongBitOTThresholdSource_eligible_dummy`: `dummyAdversary` eligibility.
* `authGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le`,
  `authGMWWordOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le`,
  `authGMWWordOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le`,
  `authGMWWordOfDolevStrongBitOT_dummyWitness_of_syncBarrier_of_card_le`,
  `authGMWWordOfDolevStrongBitOT_emulatesOn_admissible_of_syncBarrier_of_card_le`: uncapped concrete
  and asymptotic emulation steps.
* `execCap_authGMWWordProtocolOfDolevStrongBitOT_of_cost`: steadiness-free, threshold-free real-side
  `Computational.ExecCap`.
* `authGMWWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncBarrier_of_card_le`,
  `authGMWWordOfDolevStrongBitOT_execCut_concreteEmulates_of_syncBarrier_of_card_le`,
  `authGMWWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le`,
  `authGMWWordOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le`,
  `authGMWWordOfDolevStrongBitOT_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le`:
  execution-capped concrete and asymptotic emulation steps.
* `isPPT_ideal_exec_authGMWWordOfDolevStrongBitOT_of_cost`,
  `isPPT_real_exec_authGMWWordOfDolevStrongBitOT_of_cost`: steadiness-free, threshold-free closed
  strict-PPT output laws of both untruncated executions.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22): UC
  emulation and composition in the hybrid model, adapted here to this library's word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): multi-party Boolean-circuit evaluation
  background.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface context.
* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Wire types, word ports, composed protocol, simulators, and error bound -/

/-- Backdoor query types of the subroutine slots of `authGMWWordProtocolOfDolevStrongBitOT`:
`DolevStrong.MultiDSFullNetQ n` at slot `0`, `MultiHComOfDolevStrongBitOTCompNetQ n` at slot `1`,
and `HComMulOfBitOTCompNetQ` at each pairwise slot `e + 2`. -/
abbrev AuthGMWOfDolevStrongBitOTSubBackQ (n : ℕ) : Fin (pairCount n + 2) → Type :=
  Fin.cases (MultiDSFullNetQ n)
    (Fin.cases (MultiHComOfDolevStrongBitOTCompNetQ n) fun _ => HComMulOfBitOTCompNetQ)

/-- Backdoor reply types of the subroutine slots of `authGMWWordProtocolOfDolevStrongBitOT`. -/
abbrev AuthGMWOfDolevStrongBitOTSubBackR (n : ℕ) : Fin (pairCount n + 2) → Type :=
  Fin.cases (DSFullNetR n (List Bool))
    (Fin.cases (MultiHComOfDolevStrongBitOTCompNetR n) fun _ => HComMulOfBitOTCompNetR)

/-- Unrouted composed network query type of `authGMWWordProtocolOfDolevStrongBitOT n t cap`. -/
abbrev AuthGMWOfDolevStrongBitOTCompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 2) (AuthGMWBCNetQ n) fun j =>
    RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfDolevStrongBitOTSubBackQ n j)

/-- Unrouted composed network reply type of `authGMWWordProtocolOfDolevStrongBitOT n t cap`. -/
abbrev AuthGMWOfDolevStrongBitOTCompNetR (n : ℕ) : Type :=
  AuthGMWNetR ⊕ ((j : Fin (pairCount n + 2)) ×
    RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWOfDolevStrongBitOTSubBackR n j))

/-- Statically routed real-network query type of `authGMWWordProtocolOfDolevStrongBitOT n t cap`. -/
abbrev AuthGMWOfDolevStrongBitOTRealQ (n : ℕ) : Type :=
  RoutedNetQ n (AuthGMWInput n) (AuthGMWOfDolevStrongBitOTCompNetQ n)

/-- Statically routed real-network reply type of `authGMWWordProtocolOfDolevStrongBitOT n t cap`. -/
abbrev AuthGMWOfDolevStrongBitOTRealR (n : ℕ) : Type :=
  RoutedNetR AuthGMWOutput (AuthGMWOfDolevStrongBitOTCompNetR n)

/-- Backdoor word ports of the subroutine slots (`n ≥ 1`): `DolevStrong.multiDSFullNetPort n` at
slot `0`, `multiHComOfDolevStrongBitOTCompNetPort n` at slot `1`, and `hComMulOfBitOTCompNetPort`
at each pairwise slot `e + 2`. -/
@[expose] noncomputable def authGMWOfDolevStrongBitOTSubBackPort (n : ℕ) [NeZero n] :
    (j : Fin (pairCount n + 2)) →
      WordPort (AuthGMWOfDolevStrongBitOTSubBackQ n j) (AuthGMWOfDolevStrongBitOTSubBackR n j) :=
  singleSlotPort (multiDSFullNetPort n)
    (singleSlotPort (multiHComOfDolevStrongBitOTCompNetPort n) fun _ => hComMulOfBitOTCompNetPort)

/-- Word port of the unrouted composed network of `authGMWWordProtocolOfDolevStrongBitOT n t cap`
(`n ≥ 1`). -/
@[expose] noncomputable def authGMWOfDolevStrongBitOTCompNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) :=
  (authGMWBCNetPort n).hetMultiNet fun j =>
    (authGMWBCSubPartyPort n j).sum (authGMWOfDolevStrongBitOTSubBackPort n j)

/-- Word port of the statically routed real network of
`authGMWWordProtocolOfDolevStrongBitOT n t cap` (`n ≥ 1`). -/
noncomputable abbrev authGMWOfDolevStrongBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n) :=
  WordPort.sum (authGMWPartyPort n) (authGMWOfDolevStrongBitOTCompNetPort n)

/-- Library construction (intermediate step of `#1212`): `authGMWHybridWordOfBC n cap` composed with
`DolevStrong.multiDSWordProtocol` in slot `0`,
`multiHComWordProtocolOfDolevStrongBitOT n t (authGMWMultiCap n cap)` in slot `1`, and
pairwise-embedded `hComMulWordProtocolOfBitOT (authGMWPairCap cap)` in each slot `e + 2`. Its
only ideal subroutines are two separate local instances of `DolevStrong.fMultiSyncSigWord` and
local bidirectional `fot Bool`. The synchronous `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` barriers remain. -/
@[expose] def authGMWWordProtocolOfDolevStrongBitOT (n t : ℕ) (cap : ℕ → ℕ) :
    Protocol n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) :=
  composeHetFamily (authGMWHybridWordOfBC n cap)
    (singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
      (multiDSWordProtocol n t (authGMWBCCap n cap) multiBCBitMsgCap)
      (singleSlotProto (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
        (multiHComWordProtocolOfDolevStrongBitOT n t (authGMWMultiCap n cap))
        fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
          (pair0 e) (pair1 e) (pair0_ne_pair1 e)))

/-- Straight-line simulator translating `authGMWWordProtocolOfDolevStrongBitOT n t cap` to
`authGMWWordProtocolOfDolevStrong n t cap`: `dummyAdversary` on slot `0`,
`multiHComWordSimOfDolevStrongBitOT` on slot `1`, and pairwise-embedded `hComMulWordSimOfBitOT` on
each slot `e + 2`. -/
@[expose] def authGMWWordTailSimOfDolevStrongBitOT (n t : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n)
      (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n) :=
  hetMultiHybridSim (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
    (NQ₁ := AuthGMWOfDolevStrongBitOTSubBackQ n) (NR₁ := AuthGMWOfDolevStrongBitOTSubBackR n)
    (NQ₂ := AuthGMWOfDolevStrongSubBackQ n) (NR₂ := AuthGMWOfDolevStrongSubBackR n)
    (Fin.cases (dummyAdversary n _ _)
      (Fin.cases (multiHComWordSimOfDolevStrongBitOT n t (authGMWMultiCap n cap))
        fun e => embedDummySim (pair0 e) (pair1 e) (pair0_ne_pair1 e)
          (hComMulWordSimOfBitOT (authGMWPairCap cap))))

/-- Library construction (intermediate step of `#1212`): straight-line dummy-adversary simulator for
`authGMWWordProtocolOfDolevStrongBitOT n t cap` against `(fAuthGMWWord n cap).toProtocol`, fixed
before the corruption set, environment, and auxiliary-input sampler. -/
@[expose] def authGMWWordSimOfDolevStrongBitOT (n t : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n)
      (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n) :=
  compSim (authGMWWordSimOfDolevStrong n t cap) (authGMWWordTailSimOfDolevStrongBitOT n t cap)

/-- Total statistical error of `authGMWWordProtocolOfDolevStrongBitOT n t cap` against
`fAuthGMWWord n cap` when `q` external calls enter the composition: `authGMWOfBitOTBaseErr` plus
`pairCount n` copies of `hComMulBitOTOTErr` at `ucAbsorbBound q (authGMWBCHybridBudget n)`. -/
@[expose] noncomputable def authGMWOfDolevStrongBitOTErr (n : ℕ) (cap : ℕ → ℕ) (κ q : ℕ) : ℝ≥0 :=
  authGMWOfBitOTBaseErr n cap κ +
    (pairCount n : ℝ≥0) * hComMulBitOTOTErr κ (ucAbsorbBound q (authGMWBCHybridBudget n))

/-! ### Uniform strict-PPT and steadiness certificates -/

private theorem computable_caps_unary (n : ℕ) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime (authGMWMultiCap n cap) encUnary encUnary ∧
      ComputableInPolyTime (authGMWPairCap cap) encUnary encUnary :=
  ⟨by realize_ppt [authGMWMultiCap, mpGMWMultiStride],
    by realize_ppt [authGMWPairCap, mpGMWPairStride]⟩

/-- For every fixed `n ≥ 1`, `t : ℕ`, and `cap` computable in polynomial time from unary `κ` to
unary `cap κ`, `authGMWWordProtocolOfDolevStrongBitOT n t cap` is uniform strict PPT (with implicit
constants exponential in `n * (t + 2)` from `DolevStrong.dsGrowthConst`). -/
theorem authGMWWordProtocolOfDolevStrongBitOT_isPPT (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (authGMWWordProtocolOfDolevStrongBitOT n t cap).IsPPT
      (authGMWPartyPort n) (authGMWOfDolevStrongBitOTCompNetPort n) := by
  have hbin := ComputableInPolyTime.unary_to_binary.comp hcap
  obtain ⟨hmulti, hpair⟩ := computable_caps_unary n hcap
  obtain ⟨certMul⟩ := hComMulWordProtocolOfBitOT_isPPT hpair
  exact composeHetFamily_isPPT_of_steady
    (Fin.cases (WordPort.computable_partyIndex (multiBCInputPort n))
      (Fin.cases (WordPort.computable_partyIndex (multiHComIn n)) fun _ =>
        WordPort.computable_partyIndex hcomMulIn))
    (authGMWHybridWordOfBCCert n hbin) (authGMWHybridWordOfBCCert_growth_replyBound n hbin)
    (authGMWHybridWordOfBCBudget n cap) (computable_authGMWHybridWordOfBCBudget n hbin)
    (isCostBounded_authGMWHybridWordOfBC cap)
    (Fin.cases
      (multiDSWordProtocol_isPPT n t (computable_authGMWBCCap n hbin)
        (msgCap := multiBCBitMsgCap) (.const 1))
      (Fin.cases (multiHComWordProtocolOfDolevStrongBitOT_isPPT n t hmulti) fun e =>
        ⟨certMul.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)⟩))

/-- `authGMWWordTailSimOfDolevStrongBitOT n t cap` is `SteadyAdversaryAdmissible` against
`authGMWOfDolevStrongRealNetPort n` for every fixed `n ≥ 1`, `t : ℕ`, and `cap` computable in
polynomial time from unary `κ` to unary `cap κ`. -/
theorem steadyAdversaryAdmissible_authGMWWordTailSimOfDolevStrongBitOT (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    SteadyAdversaryAdmissible (authGMWOfDolevStrongRealNetPort n)
      (authGMWOfDolevStrongBitOTRealNetPort n)
      (authGMWWordTailSimOfDolevStrongBitOT n t cap) := by
  obtain ⟨hmulti, hpair⟩ := computable_caps_unary n hcap
  exact .hetMultiHybridSim (authGMWPartyPort n) (authGMWBCNetPort n)
    (authGMWBCSubPartyPort n) (authGMWOfDolevStrongBitOTSubBackPort n)
    (authGMWOfDolevStrongSubBackPort n)
    (Fin.cases (steadyAdversaryAdmissible_dummy n (multiDSRoutedNetPort n))
      (Fin.cases (steadyAdversaryAdmissible_multiHComWordSimOfDolevStrongBitOT n t hmulti) fun e =>
        (steadyAdversaryAdmissible_hComMulWordSimOfBitOT hpair).embedDummySim
          hcomMulIn (pair0 e) (pair1 e) (pair0_ne_pair1 e)))

/-- `authGMWWordSimOfDolevStrongBitOT n t cap` is `SteadyAdversaryAdmissible` against
`authGMWIdealNetPort n` for every fixed `n ≥ 1`, `t : ℕ`, and `cap` computable in polynomial time
from unary `κ` to unary `cap κ`, so outer protocols calling `fAuthGMWWord n cap` can compose with
it (`#1212`, `#5293`). -/
theorem steadyAdversaryAdmissible_authGMWWordSimOfDolevStrongBitOT (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    SteadyAdversaryAdmissible (authGMWIdealNetPort n) (authGMWOfDolevStrongBitOTRealNetPort n)
      (authGMWWordSimOfDolevStrongBitOT n t cap) :=
  (steadyAdversaryAdmissible_authGMWWordTailSimOfDolevStrongBitOT n t hcap).compSim
    (steadyAdversaryAdmissible_authGMWWordSimOfDolevStrong n t
      (ComputableInPolyTime.unary_to_binary.comp hcap))

/-- `authGMWWordSimOfDolevStrongBitOT n t cap` is uniform strict PPT for every fixed `n ≥ 1`,
`t : ℕ`, and `cap` computable in polynomial time from unary `κ` to unary `cap κ`. -/
theorem authGMWWordSimOfDolevStrongBitOT_isPPT (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (authGMWWordSimOfDolevStrongBitOT n t cap).IsPPT
      (authGMWIdealNetPort n) (authGMWOfDolevStrongBitOTRealNetPort n) :=
  (steadyAdversaryAdmissible_authGMWWordTailSimOfDolevStrongBitOT n t hcap).isPPT_compSim
    (authGMWWordSimOfDolevStrong_isPPT n t (ComputableInPolyTime.unary_to_binary.comp hcap))

/-- Composing `authGMWWordSimOfDolevStrongBitOT n t cap` with any `SteadyAdversaryAdmissible`
real-world adversary (`#5293`) yields a uniform strict-PPT ideal-world adversary against
`fAuthGMWWord n cap`. -/
theorem isPPT_compSim_authGMWWordSimOfDolevStrongBitOT (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R}
    (hA : SteadyAdversaryAdmissible (authGMWOfDolevStrongBitOTRealNetPort n) control A) :
    (compSim (authGMWWordSimOfDolevStrongBitOT n t cap) A).IsPPT (authGMWIdealNetPort n) control :=
  hA.isPPT_compSim (authGMWWordSimOfDolevStrongBitOT_isPPT n t hcap)

/-! ### Exact execution expansion and pointwise statistical bounds -/

/-- Exact execution-law equality expanding both `DolevStrong.multiDSWordProtocol` instances (outer
slot `0` and slot `1`'s inner slot `0`) of `authGMWWordProtocolOfDolevStrongBitOT n t cap` into
`DolevStrong.multiDSHybrid` composed with separate local ideal `DolevStrong.fMultiSyncSigWord`
instances. Together with `multiHComPairSubsOfBitOT` and `hComMulWordProtocolOfBitOT` (composed over
`fot Bool`), only `DolevStrong.fMultiSyncSigWord` and `fot Bool` remain as ideal subroutines. Holds
for every `n` (including `n = 0`), `t`, `cap`, adversary, static corruption set (no threshold
premise), environment, `κ`, and `z`. -/
theorem eval_exec_authGMWWordProtocolOfDolevStrongBitOT_eq_compose {n : ℕ} (t : ℕ) (cap : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (authGMWWordProtocolOfDolevStrongBitOT n t cap) A C Z κ z).eval =
      (exec (composeHetFamily (authGMWHybridWordOfBC n cap)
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
              (pair0 e) (pair1 e) (pair0_ne_pair1 e)))) A C Z κ z).eval :=
  eval_exec_composeHetFamily_congr (authGMWHybridWordOfBC n cap)
    (Fin.cases
      (fun D => congrArg ProbComp.eval
        (exec_multiDSWordProtocol_eq_compose t (authGMWBCCap n cap) multiBCBitMsgCap
          (dummyAdversary n _ _) C D κ []))
      (Fin.cases
        (fun D => eval_exec_multiHComWordProtocolOfDolevStrongBitOT_eq_compose t
          (authGMWMultiCap n cap) (dummyAdversary n _ _) C D κ [])
        fun _ _ => rfl)) A Z z

private abbrev subFamily (n t : ℕ) (cap : ℕ → ℕ) :=
  singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
    (multiDSWordProtocol n t (authGMWBCCap n cap) multiBCBitMsgCap)
    (singleSlotProto (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
      (multiHComWordProtocolOfDolevStrongBitOT n t (authGMWMultiCap n cap))
      fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
        (pair0 e) (pair1 e) (pair0_ne_pair1 e))

private abbrev tailSimFamily (n t : ℕ) (cap : ℕ → ℕ) :
    (j : Fin (pairCount n + 2)) →
      Adversary n
        (RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfDolevStrongBitOTSubBackQ n j))
        (RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWOfDolevStrongBitOTSubBackR n j))
        (RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfDolevStrongSubBackQ n j))
        (RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWOfDolevStrongSubBackR n j)) :=
  Fin.cases (dummyAdversary n _ _)
    (Fin.cases (multiHComWordSimOfDolevStrongBitOT n t (authGMWMultiCap n cap))
      fun e => embedDummySim (pair0 e) (pair1 e) (pair0_ne_pair1 e)
        (hComMulWordSimOfBitOT (authGMWPairCap cap)))

private theorem isExtQueryBounded_hybridDistinguisherDep {m : ℕ} {ι : Fin m → Type}
    {E : (j : Fin m) → ι j → Type}
    (real ideal : (j : Fin m) → Machine OracleSpec.empty (E j))
    {A : ProbOracleComp (SSP.depSessionSpec E) Bool} (j₀ : Fin m) {q : ℕ}
    (hA : ProbOracleComp.IsQueryBounded A q) :
    ProbOracleComp.IsQueryBounded (SSP.hybridDistinguisherDep real ideal A j₀) q := by
  have hred : (SSP.hybridReductionDep j₀ fun i =>
      Game.hybridFamily real ideal j₀.val i.val).IsExtQueryBounded 1 := by
    rintro ⟨j, e⟩ r
    dsimp only [SSP.hybridReductionDep, StateT.run]
    by_cases h : j = j₀
    · subst h
      simp only [↓reduceDIte]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query e)
    · simp only [h, ↓reduceDIte]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1))
  rw [SSP.hybridDistinguisherDep]
  simpa only [Nat.one_mul] using Machine.isExtQueryBounded_link hred hA

private theorem advantage_tail_le_of_pair {n : ℕ} (t : ℕ) (cap : ℕ → ℕ) {C : Finset (Fin n)}
    (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
    (κ : ℕ) (z : List Bool) {b : ℝ≥0}
    (hpair : ∀ (e : Fin (pairCount n))
      (Ze : Environment n HComMulInput HComMulOutput
        (RoutedNetQ n HComMulInput HComMulOfBitOTCompNetQ)
        (RoutedNetR HComMulOutput HComMulOfBitOTCompNetR)),
      Ze = hetSessionHopEnv C (authGMWHybridWordOfBC n cap) (subFamily n t cap)
        (authGMWOfDolevStrongSubFamily n t cap) (tailSimFamily n t cap) Z e.succ.succ →
      advantage
        ((hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
          (pair0 e) (pair1 e) (pair0_ne_pair1 e))
        ((fHComMulWord (authGMWPairCap cap)).toProtocol.embedPair
          (pair0 e) (pair1 e) (pair0_ne_pair1 e))
        (dummyAdversary n _ _)
        (embedDummySim (pair0 e) (pair1 e) (pair0_ne_pair1 e)
          (hComMulWordSimOfBitOT (authGMWPairCap cap))) C Ze κ z ≤ b) :
    advantage (authGMWWordProtocolOfDolevStrongBitOT n t cap)
        (authGMWWordProtocolOfDolevStrong n t cap) (dummyAdversary n _ _)
        (authGMWWordTailSimOfDolevStrongBitOT n t cap) C Z κ z ≤
      multiHComErr n (authGMWMultiCap n cap) C κ +
        ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ +
        (pairCount n : ℝ≥0) * b := by
  refine (advantage_composeHetFamily_le_sum (authGMWHybridWordOfBC n cap) (subFamily n t cap)
    (authGMWOfDolevStrongSubFamily n t cap) (tailSimFamily n t cap) C Z κ z).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  let Z₁ : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongBitOTRealQ n) (MultiHComOfDolevStrongBitOTRealR n) :=
    hetSessionHopEnv C (authGMWHybridWordOfBC n cap) (subFamily n t cap)
      (authGMWOfDolevStrongSubFamily n t cap) (tailSimFamily n t cap) Z
      (0 : Fin (pairCount n + 1)).succ
  have h1 : advantage (multiHComWordProtocolOfDolevStrongBitOT n t (authGMWMultiCap n cap))
      (fMultiHComWord n (authGMWMultiCap n cap)).toProtocol (dummyAdversary n _ _)
      (multiHComWordSimOfDolevStrongBitOT n t (authGMWMultiCap n cap)) C Z₁ κ z ≤
      multiHComErr n (authGMWMultiCap n cap) C κ +
        ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
    rw [← advantage_compSim_dummy]
    exact advantage_multiHComWordOfDolevStrongBitOT_compSim_le t (authGMWMultiCap n cap)
      (dummyAdversary n _ _) hC Z₁ κ z
  refine (add_le_add (Game.advantage_self _).le
    (add_le_add h1 (Finset.sum_le_sum fun e _ => hpair e _ rfl))).trans_eq ?_
  simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem base_err_eq (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) :
    multiHComWordOfBitOTErr n (authGMWMultiCap n cap) κ +
        (pairCount n : ℝ≥0) * hComMulOfBitOTErr (authGMWPairCap cap) κ +
        authGMWWordErr n cap κ =
      authGMWOfBitOTBaseErr n cap κ := by
  simp only [multiHComWordOfBitOTErr, hComMulOfBitOTErr, authGMWOfBitOTBaseErr,
    authGMWBitOTComErr, authGMWOfHCom2OTBaseErr]
  push_cast
  ring

private theorem advantage_compSim_le_of_tail {n : ℕ} (t : ℕ) (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R)
    {C : Finset (Fin n)} (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R) (κ : ℕ) (z : List Bool) {ε : ℝ≥0}
    (htail : advantage (authGMWWordProtocolOfDolevStrongBitOT n t cap)
        (authGMWWordProtocolOfDolevStrong n t cap) (dummyAdversary n _ _)
        (authGMWWordTailSimOfDolevStrongBitOT n t cap) C (absorbAdversary C A Z) κ z ≤
      multiHComErr n (authGMWMultiCap n cap) C κ +
        ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ +
        (pairCount n : ℝ≥0) * (hComMulOfBitOTErr (authGMWPairCap cap) κ + ε)) :
    advantage (authGMWWordProtocolOfDolevStrongBitOT n t cap) (fAuthGMWWord n cap).toProtocol A
        (compSim (authGMWWordSimOfDolevStrongBitOT n t cap) A) C Z κ z ≤
      authGMWOfBitOTBaseErr n cap κ + (pairCount n : ℝ≥0) * ε := by
  rw [advantage_compSim]
  have hmh : multiHComErr n (authGMWMultiCap n cap) C κ +
      ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ ≤
      multiHComWordOfBitOTErr n (authGMWMultiCap n cap) κ :=
    add_le_add (multiHComErr_le_global n (authGMWMultiCap n cap) C κ)
      (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (card_mul_sub_le_pairCount C))) zero_le)
  have hout := (advantage_authGMWWordOfDolevStrong_compSim_le t cap
    (authGMWWordTailSimOfDolevStrongBitOT n t cap) hC (absorbAdversary C A Z) κ z).trans
    (corruptErr_le_authGMWWordErr cap C κ)
  refine ((advantage_triangle _ (authGMWWordProtocolOfDolevStrong n t cap) _ _
    (authGMWWordTailSimOfDolevStrongBitOT n t cap) _ C _ κ z).trans
      (add_le_add (htail.trans (add_le_add_left hmh _)) hout)).trans_eq ?_
  rw [← base_err_eq]
  ring

/-- Tail hop: replacing slot `1` (`fMultiHComWord`) by `multiHComWordProtocolOfDolevStrongBitOT` and
each pairwise slot `e + 2` (`fHComMulWord`) by `hComMulWordProtocolOfBitOT` against any
environment making at most `q` external calls (`ProbOracleComp.IsQueryBounded`, private coins
uncharged). Holds for every `n` (including `n = 0`), `t`, `cap`, `C` with
`C.card ≤ t ∨ C = Finset.univ`, `κ`, and `z`, with no runtime or hardness premise. -/
theorem advantage_authGMWWordOfDolevStrongBitOT_tail_le {n : ℕ} (t : ℕ) (cap : ℕ → ℕ)
    {C : Finset (Fin n)} (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
    (κ q : ℕ) (z : List Bool) (hq : ProbOracleComp.IsQueryBounded (Z κ z) q) :
    advantage (authGMWWordProtocolOfDolevStrongBitOT n t cap)
        (authGMWWordProtocolOfDolevStrong n t cap) (dummyAdversary n _ _)
        (authGMWWordTailSimOfDolevStrongBitOT n t cap) C Z κ z ≤
      multiHComErr n (authGMWMultiCap n cap) C κ +
        ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ +
        (pairCount n : ℝ≥0) * hComMulOfBitOTTotalErr (authGMWPairCap cap) κ
          (ucAbsorbBound q (authGMWBCHybridBudget n)) := by
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ C Z hq
  have habs : ProbOracleComp.IsQueryBounded
      (absorbHetMultiHybrid C (authGMWHybridWordOfBC n cap) (fun _ _ => prog) κ z)
      (ucAbsorbBound q (authGMWBCHybridBudget n)) := by
    have h := absorbHetMultiHybrid_polyBounded C (authGMWHybridWordOfBC_polyBounded n cap)
      (Z := fun _ _ => prog) (pZ := Polynomial.C q) (fun _ _ => by simpa using hprog) κ z
    rw [eval_absorbPoly, Polynomial.eval_C, Polynomial.eval_C] at h
    exact h.of_le fun op => by cases op <;> simp
  refine hle.trans (advantage_tail_le_of_pair t cap hC (fun _ _ => prog) κ z fun e Ze hZe => ?_)
  have hhop : ProbOracleComp.IsQueryBounded (Ze κ z)
      (ucAbsorbBound q (authGMWBCHybridBudget n)) := by
    have h := isExtQueryBounded_hybridDistinguisherDep
      (fun j => corruptRouter C (subFamily n t cap j κ C))
      (fun j => execMachine (authGMWOfDolevStrongSubFamily n t cap j)
        (tailSimFamily n t cap j) κ C) e.succ.succ habs
    rw [← hetSessionHopEnv_apply] at h
    rw [hZe]
    exact h
  obtain ⟨dprog, hdprog, hdle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ C Ze hhop
  refine hdle.trans ?_
  rw [advantage, exec_embedPair_dummy, exec_embedPair_sim]
  exact advantage_hComMulWordProtocolOfBitOT_dummy_le (authGMWPairCap cap) _ _ κ _ z
    (restrictPairEnv_isQueryBounded (pair0 e) (pair1 e) (pair0_ne_pair1 e) hdprog)

/-- Intermediate step of `#1212` (synchronous barriers `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and `MultiHComNetQ.abort` retained; two local `DolevStrong.fMultiSyncSigWord`
instances and local `fot Bool`; pull-based word-port model, not ITM UC [Canetti2020], and neither
`Computational.Realizes` nor `Computational.BoundedEmulation`): for every `n` (including `n = 0`),
`t`, `cap`, adversary `A`, static corruption set with `C.card ≤ t ∨ C = Finset.univ`, and
environment `Z` making together at most `q` external calls (`ProbOracleComp.IsQueryBounded`, private
coins uncharged), the distinguishing advantage is at most
`authGMWOfDolevStrongBitOTErr n cap κ q`. -/
theorem advantage_authGMWWordOfDolevStrongBitOT_compSim_le {n : ℕ} (t : ℕ) (cap : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R)
    {C : Finset (Fin n)} (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R) (κ q : ℕ) (z : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q) :
    advantage (authGMWWordProtocolOfDolevStrongBitOT n t cap) (fAuthGMWWord n cap).toProtocol A
        (compSim (authGMWWordSimOfDolevStrongBitOT n t cap) A) C Z κ z ≤
      authGMWOfDolevStrongBitOTErr n cap κ q :=
  advantage_compSim_le_of_tail t cap A hC Z κ z
    (advantage_authGMWWordOfDolevStrongBitOT_tail_le t cap hC (absorbAdversary C A Z) κ q z hq)

/-- Intermediate step of `#1212` (same model boundary as
`advantage_authGMWWordOfDolevStrongBitOT_compSim_le`): when `C.card ≤ t ∨ C = Finset.univ` and `C`
is downward closed (`∀ i j, i < j → j ∈ C → i ∈ C`), the string-OT error vanishes and the
call-independent bound `authGMWOfBitOTBaseErr n cap κ` holds for every (possibly unbounded)
adversary and environment. -/
theorem advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_exact {n : ℕ} (t : ℕ) (cap : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R)
    {C : Finset (Fin n)} (hC : C.card ≤ t ∨ C = Finset.univ)
    (hdown : ∀ i j : Fin n, i < j → j ∈ C → i ∈ C)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R) (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfDolevStrongBitOT n t cap) (fAuthGMWWord n cap).toProtocol A
        (compSim (authGMWWordSimOfDolevStrongBitOT n t cap) A) C Z κ z ≤
      authGMWOfBitOTBaseErr n cap κ := by
  refine (advantage_compSim_le_of_tail (ε := 0) t cap A hC Z κ z ?_).trans_eq (by simp)
  rw [add_zero]
  refine advantage_tail_le_of_pair t cap hC (absorbAdversary C A Z) κ z fun e _ _ => ?_
  have he : (0 : Fin 2) ∈ pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C ∨
      (1 : Fin 2) ∉ pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C := by
    simp only [mem_pairCorrupt, pairEmb_zero, pairEmb_one]
    exact (em (pair1 e ∈ C)).elim (fun h1 => .inl (hdown _ _ (pair0_lt_pair1 e) h1)) .inr
  rw [advantage, exec_embedPair_dummy, exec_embedPair_sim, ← advantage, ← advantage_compSim_dummy]
  exact advantage_hComMulWordProtocolOfBitOT_compSim_le_of_exact (authGMWPairCap cap)
    (dummyAdversary 2 _ _) he _ κ z

/-- Intermediate step of `#1212` (same model boundary as
`advantage_authGMWWordOfDolevStrongBitOT_compSim_le`): when no party or every party is corrupted
(`C = ∅ ∨ C = Finset.univ`), for every `n`, `t` (no threshold premise), `cap`, and unbounded `A`,
`Z`, only the `pairCount n` committed-AND soundness terms
`mulExtCap (authGMWPairCap cap) κ * 2⁻¹ ^ κ` remain, with no call bound. -/
theorem advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_empty_or_univ {n : ℕ} (t : ℕ)
    (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R)
    {C : Finset (Fin n)} (hC : C = ∅ ∨ C = Finset.univ)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R) (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfDolevStrongBitOT n t cap) (fAuthGMWWord n cap).toProtocol A
        (compSim (authGMWWordSimOfDolevStrongBitOT n t cap) A) C Z κ z ≤
      (pairCount n : ℝ≥0) * ((mulExtCap (authGMWPairCap cap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  have hCt : C.card ≤ t ∨ C = Finset.univ := hC.imp_left fun h => by simp [h]
  rw [advantage_compSim]
  have htail := advantage_tail_le_of_pair t cap hCt (absorbAdversary C A Z) κ z
    (b := (mulExtCap (authGMWPairCap cap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) fun e _ _ => by
      have he : (0 : Fin 2) ∈ pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C ↔
          (1 : Fin 2) ∈ pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C := by
        rcases hC with rfl | rfl <;> simp [mem_pairCorrupt]
      rw [advantage, exec_embedPair_dummy, exec_embedPair_sim, ← advantage,
        ← advantage_compSim_dummy]
      exact advantage_hComMulWordProtocolOfBitOT_compSim_le_of_iff (authGMWPairCap cap)
        (dummyAdversary 2 _ _) he _ κ z
  refine ((advantage_triangle _ (authGMWWordProtocolOfDolevStrong n t cap) _ _
    (authGMWWordTailSimOfDolevStrongBitOT n t cap) _ C _ κ z).trans
      (add_le_add htail (advantage_authGMWWordOfDolevStrong_compSim_le t cap
        (authGMWWordTailSimOfDolevStrongBitOT n t cap) hCt _ κ z))).trans_eq ?_
  rcases hC with rfl | rfl <;> simp

/-- Intermediate step of `#1212` (same model boundary as
`advantage_authGMWWordOfDolevStrongBitOT_compSim_le`): for `n ≤ 1` (`n = 0` or `n = 1`, where
`pairCount n = 0`), simulation of `dummyAdversary` by `authGMWWordSimOfDolevStrongBitOT n t cap` is
exact for every `t`, `cap`, `C`, `Z`, `κ`, and `z`. -/
theorem eval_exec_authGMWWordOfDolevStrongBitOT_dummy_eq_of_le_one {n : ℕ} (hn : n ≤ 1) (t : ℕ)
    (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (authGMWWordProtocolOfDolevStrongBitOT n t cap) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (fAuthGMWWord n cap).toProtocol (authGMWWordSimOfDolevStrongBitOT n t cap)
        C Z κ z).eval := by
  have hC : C = ∅ ∨ C = Finset.univ := by
    rcases C.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · exact .inl h
    · exact .inr (Finset.eq_univ_of_forall fun j => (Fin.ext (by omega) : j = i) ▸ hi)
  have hp : pairCount n = 0 := by
    rcases n with _ | _ | _ <;> first | decide | omega
  rw [← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
  change advantage _ _ (dummyAdversary n _ _) _ C Z κ z ≤ 0
  rw [← advantage_compSim_dummy]
  exact (advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_empty_or_univ t cap
    (dummyAdversary n _ _) hC Z κ z).trans_eq (by simp [hp])

/-- `authGMWOfDolevStrongBitOTErr n cap κ (q κ)` is negligible for every fixed `n : ℕ` (including
`n = 0`) and polynomially bounded capacity and external-call schedules `cap`, `q`. -/
theorem negligible_authGMWOfDolevStrongBitOTErr (n : ℕ) {cap q : ℕ → ℕ}
    (hcapPoly : PolynomiallyBounded cap) (hq : PolynomiallyBounded q) :
    Negligible (fun κ => authGMWOfDolevStrongBitOTErr n cap κ (q κ)) := by
  have hq' : PolynomiallyBounded (fun κ => ucAbsorbBound (q κ) (authGMWBCHybridBudget n)) := by
    unfold ucAbsorbBound
    fun_prop
  have hmh := negligible_multiHComWordOfBitOTErr n (authGMWMultiCap_polynomiallyBounded n hcapPoly)
  have hmul := negligible_hComMulOfBitOTTotalErr (authGMWPairCap_polynomiallyBounded hcapPoly) hq'
  have hag := negligible_authGMWWordErr n hcapPoly
  have heq : (fun κ => authGMWOfDolevStrongBitOTErr n cap κ (q κ)) = fun κ =>
      multiHComWordOfBitOTErr n (authGMWMultiCap n cap) κ +
        (pairCount n : ℝ≥0) * hComMulOfBitOTTotalErr (authGMWPairCap cap) κ
          (ucAbsorbBound (q κ) (authGMWBCHybridBudget n)) +
        authGMWWordErr n cap κ := by
    funext κ
    simp only [authGMWOfDolevStrongBitOTErr, ← base_err_eq, hComMulOfBitOTTotalErr]
    ring
  rw [heq]
  negligible

/-! ### Source and target profiles -/

/-- Library construction (intermediate step of `#1212`): uncapped threshold-`t` real-world
computational UC profile for `authGMWWordProtocolOfDolevStrongBitOT n t cap`. Adversaries are
`SteadyAdversaryAdmissible` (`#5293`), static corruption sets satisfy
`C.card ≤ t ∨ C = Finset.univ`, and when `C` is not downward closed, `absorbAdversary C A Z` must
satisfy a `z`-uniform polynomial external-call bound (`ProbOracleComp.IsQueryBounded`, `#10521`). -/
@[expose] noncomputable def authGMWOfDolevStrongBitOTThresholdSource (n t : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R where
  network := authGMWOfDolevStrongBitOTRealNetPort n
  adversary A := SteadyAdversaryAdmissible (authGMWOfDolevStrongBitOTRealNetPort n) control A
  tester A C Z := (C.card ≤ t ∨ C = Finset.univ) ∧
    ((∀ i j : Fin n, i < j → j ∈ C → i ∈ C) ∨
      ∃ pZ : Polynomial ℕ, ∀ κ z,
        ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) (pZ.eval κ))

/-- `authGMWOfDolevStrongBitOTThresholdSource n t control` indexed by the external-call count
`q : ℕ` (`ProbOracleComp.IsQueryBounded`, private coins uncharged) of `absorbAdversary C A Z` when
`C` is not downward closed. Pairs with `authGMWWordCallTarget n control`. -/
@[expose] def authGMWOfDolevStrongBitOTThresholdCallSource (n t : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R ℕ where
  adversary := (authGMWOfDolevStrongBitOTThresholdSource n t control).Eligible control
  tester κ q A C Z draw := (C.card ≤ t ∨ C = Finset.univ) ∧
    ((∀ i j : Fin n, i < j → j ∈ C → i ∈ C) ∨
      ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q)

/-- Library definition (no cited definition): execution-capped threshold-`t` source profile for
`authGMWWordProtocolOfDolevStrongBitOT n t cap` (`#1212`, `#5293`, `#10521`), built via
`Computational.Profile.andTester`. Keeps `SteadyAdversaryAdmissible` and
`C.card ≤ t ∨ C = Finset.univ`, replaces the `z`-uniform call-bound clause by `HasPolyRequestCost`
on the environment alone (over all reply sequences), and does not mention the adversary, simulator,
protocol, or capacity in its tester. -/
@[expose] noncomputable def authGMWOfDolevStrongBitOTExecCutThresholdSource (n t : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R :=
  Computational.Profile.andTester
    { authGMWOfDolevStrongBitOTThresholdSource n t control with
      tester := fun _ C _ => C.card ≤ t ∨ C = Finset.univ }
    fun _ _ Z => HasPolyRequestCost (authGMWPartyPort n) control Z

/-- Library definition (no cited definition): `authGMWOfDolevStrongBitOTExecCutThresholdSource`
indexed by the external-call count `q : ℕ` (`ProbOracleComp.IsQueryBounded`, private coins
uncharged) of `absorbAdversary C A Z` when `C` is not downward closed (`#10521`, `#5293`). -/
@[expose] def authGMWOfDolevStrongBitOTExecCutThresholdCallSource (n t : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R ℕ where
  adversary := (authGMWOfDolevStrongBitOTExecCutThresholdSource n t control).Eligible control
  tester κ q A C Z draw :=
    (authGMWOfDolevStrongBitOTExecCutThresholdSource n t control).Tests
        (authGMWPartyPort n) control A C Z ∧
      ((∀ i j : Fin n, i < j → j ∈ C → i ∈ C) ∨
        ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q)

/-- Library definition (no cited definition): `authGMWExecCutTarget n cap control` with a trivial
call index `ℕ`, for call-indexed concrete emulation into the execution-capped target (`#10521`),
mirroring `hComMulExecCutCallTarget`. -/
@[expose] def authGMWExecCutCallTarget (n : ℕ) [NeZero n] (cap : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n) Q R ℕ where
  adversary := (authGMWExecCutTarget n cap control).Eligible control
  tester _ _ S C Z _ :=
    (authGMWExecCutTarget n cap control).Tests (authGMWPartyPort n) control S C Z

/-- `dummyAdversary` is eligible for `authGMWOfDolevStrongBitOTThresholdSource` (and definitionally
for `authGMWOfDolevStrongBitOTExecCutThresholdSource`) over
`authGMWOfDolevStrongBitOTRealNetPort n`. -/
theorem authGMWOfDolevStrongBitOTThresholdSource_eligible_dummy (n t : ℕ) [NeZero n] :
    (authGMWOfDolevStrongBitOTThresholdSource n t
      (authGMWOfDolevStrongBitOTRealNetPort n)).Eligible
      (authGMWOfDolevStrongBitOTRealNetPort n)
      (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (authGMWOfDolevStrongBitOTRealNetPort n),
    steadyAdversaryAdmissible_dummy n (authGMWOfDolevStrongBitOTRealNetPort n)⟩

/-! ### Uncapped concrete and asymptotic emulation steps -/

/-- Synchronous-barrier step of `#1212` over two local `DolevStrong.fMultiSyncSigWord` instances and
local `fot Bool` (restrictions as in the module docstring, including
`C.card ≤ t ∨ C = Finset.univ`, `SteadyAdversaryAdmissible` `#5293`, external-call index when `C`
is not downward closed, and uncapped target `#10521`; not ITM UC [Canetti2020]): call-indexed
`Computational.ConcreteWitness` pairing every eligible `A` with
`compSim (authGMWWordSimOfDolevStrongBitOT n t cap) A` and error
`authGMWOfDolevStrongBitOTErr n cap`. -/
theorem authGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R}
    (hA : (authGMWOfDolevStrongBitOTThresholdSource n t control).Eligible control A) :
    Computational.ConcreteWitness
      (authGMWOfDolevStrongBitOTThresholdCallSource n t control) (authGMWWordCallTarget n control)
      (authGMWWordProtocolOfDolevStrongBitOT n t cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWWordSimOfDolevStrongBitOT n t cap) A) (fun _ q => q)
      (authGMWOfDolevStrongBitOTErr n cap) where
  eligible := ⟨isPPT_compSim_authGMWWordSimOfDolevStrongBitOT n t hcap hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q _ Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.2.elim
      (fun hdown => (advantage_authGMWWordOfDolevStrongBitOT_compSim_le_of_exact t cap A h.1 hdown
        Z κ z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_authGMWWordOfDolevStrongBitOT_compSim_le t cap A h.1 Z κ q z (hq z hz)

/-- Synchronous-barrier step of `#1212` over two local `DolevStrong.fMultiSyncSigWord` instances and
local `fot Bool` (restrictions as in
`authGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le`; neither
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): call-indexed
`Computational.ConcreteEmulates` into `authGMWWordCallTarget n control` with adversary-uniform
error `authGMWOfDolevStrongBitOTErr n cap`. -/
theorem authGMWWordOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (authGMWOfDolevStrongBitOTThresholdCallSource n t control) (authGMWWordCallTarget n control)
      (authGMWWordProtocolOfDolevStrongBitOT n t cap) (fAuthGMWWord n cap).toProtocol
      (fun _ q => q) (authGMWOfDolevStrongBitOTErr n cap) :=
  fun _ hA =>
    ⟨_, authGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le n t hcap control hA⟩

/-- Synchronous-barrier step of `#1212` over two local `DolevStrong.fMultiSyncSigWord` instances and
local `fot Bool` (restrictions as in
`authGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le`; not ITM UC
[Canetti2020]): asymptotic `Computational.Witness` pairing every eligible `A` with
`compSim (authGMWWordSimOfDolevStrongBitOT n t cap) A` into `authGMWWordTarget n Q R`. -/
theorem authGMWWordOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R}
    (hA : (authGMWOfDolevStrongBitOTThresholdSource n t control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWOfDolevStrongBitOTThresholdSource n t control) (authGMWWordTarget n Q R)
      (authGMWWordProtocolOfDolevStrongBitOT n t cap) (fAuthGMWWord n cap).toProtocol
      A (compSim (authGMWWordSimOfDolevStrongBitOT n t cap) A) := by
  have w := authGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le n t hcap
    control hA
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun C Z hZ draw _ => ?_⟩
  obtain hdown | ⟨pZ, hpZ⟩ := hZ.2.2
  · exact negligible_of_le
      (negligible_authGMWOfDolevStrongBitOTErr n hcap.polynomiallyBounded (.const 0))
      fun κ => w.bound κ 0 C Z draw ⟨hZ.2.1, .inl hdown⟩
  · exact negligible_of_le
      (negligible_authGMWOfDolevStrongBitOTErr n hcap.polynomiallyBounded (by fun_prop))
      fun κ => w.bound κ (pZ.eval κ) C Z draw ⟨hZ.2.1, .inr fun z _ => hpZ κ z⟩

/-- Synchronous-barrier step of `#1212` over two local `DolevStrong.fMultiSyncSigWord` instances and
local `fot Bool` (restrictions as in the module docstring, including `C.card ≤ t ∨ C = Finset.univ`
and uncapped target `#10521`; not ITM UC [Canetti2020]): `authGMWWordSimOfDolevStrongBitOT n t cap`
directly simulates `dummyAdversary` with no `SteadyAdversaryAdmissible` premise. -/
theorem authGMWWordOfDolevStrongBitOT_dummyWitness_of_syncBarrier_of_card_le (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness (authGMWPartyPort n) (authGMWOfDolevStrongBitOTRealNetPort n)
      (authGMWOfDolevStrongBitOTThresholdSource n t (authGMWOfDolevStrongBitOTRealNetPort n))
      (authGMWWordTarget n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
      (authGMWWordProtocolOfDolevStrongBitOT n t cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
      (authGMWWordSimOfDolevStrongBitOT n t cap) :=
  have w := authGMWWordOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le n t hcap
    (authGMWOfDolevStrongBitOTRealNetPort n)
    (authGMWOfDolevStrongBitOTThresholdSource_eligible_dummy n t)
  ⟨⟨authGMWWordSimOfDolevStrongBitOT_isPPT n t hcap, trivial⟩, fun _ _ h => ⟨h.1, trivial⟩,
    fun C Z hZ => (w.close C Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Synchronous-barrier step of `#1212` over two local `DolevStrong.fMultiSyncSigWord` instances and
local `fot Bool` (restrictions as in
`authGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le`; neither
`Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): asymptotic
uniform strict-PPT `Computational.EmulatesOn` of `fAuthGMWWord n cap` into
`authGMWWordTarget n Q R`. -/
theorem authGMWWordOfDolevStrongBitOT_emulatesOn_admissible_of_syncBarrier_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWOfDolevStrongBitOTThresholdSource n t control) (authGMWWordTarget n Q R)
      (authGMWWordProtocolOfDolevStrongBitOT n t cap) (fAuthGMWWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, authGMWWordOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le n t hcap control
      hA⟩

/-! ### Execution caps, `Profile.execCut` emulation, and closed strict-PPT output laws -/

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` and any `HasPolyRequestCost`
environment `Z`, the untruncated real execution of `authGMWWordProtocolOfDolevStrongBitOT n t cap`
carries full `Computational.ExecCap` (`#10521`) for every threshold `t` and every static corruption
set `C`. Requires neither `SteadyAdversaryAdmissible`, nor `Environment.IsPPT`, nor a call bound.
Ideal-side counterparts are `execCap_fAuthGMWWord_of_cost` and
`execCap_fAuthGMWWord_compSim_of_cost`. -/
theorem execCap_authGMWWordProtocolOfDolevStrongBitOT_of_cost (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfDolevStrongBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfDolevStrongBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (hcost : HasPolyRequestCost (authGMWPartyPort n) control Z) :
    Computational.ExecCap (authGMWPartyPort n) (authGMWOfDolevStrongBitOTCompNetPort n) control
      (authGMWWordProtocolOfDolevStrongBitOT n t cap) A C Z :=
  Computational.execCap_of_cost (authGMWPartyPort n) (authGMWOfDolevStrongBitOTCompNetPort n)
    control (WordPort.computable_partyIndex (authGMWInputPort n))
    (authGMWWordProtocolOfDolevStrongBitOT_isPPT n t hcap) hA hcostA C Z hcost

/-- Synchronous-barrier step of `#1212` over two local `DolevStrong.fMultiSyncSigWord` instances and
local `fot Bool` (restrictions as in the module docstring, including `C.card ≤ t ∨ C = Finset.univ`,
`SteadyAdversaryAdmissible` `#5293`, `HasPolyRequestCost`, and external-call index when `C` is not
downward closed `#10521`; not ITM UC [Canetti2020]): call-indexed `Computational.ConcreteWitness`
into `authGMWExecCutCallTarget n cap control` with error `authGMWOfDolevStrongBitOTErr n cap`. -/
theorem authGMWWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncBarrier_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R}
    (hA : (authGMWOfDolevStrongBitOTExecCutThresholdSource n t control).Eligible control A) :
    Computational.ConcreteWitness
      (authGMWOfDolevStrongBitOTExecCutThresholdCallSource n t control)
      (authGMWExecCutCallTarget n cap control)
      (authGMWWordProtocolOfDolevStrongBitOT n t cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWWordSimOfDolevStrongBitOT n t cap) A) (fun _ q => q)
      (authGMWOfDolevStrongBitOTErr n cap) where
  eligible := ⟨isPPT_compSim_authGMWWordSimOfDolevStrongBitOT n t hcap hA.2, trivial⟩
  carry
    | _, _, C, Z, _, ⟨⟨hZ, _, hcost⟩, _⟩ => ⟨hZ, execCap_fAuthGMWWord_compSim_of_cost n cap
        (authGMWWordSimOfDolevStrongBitOT_isPPT n t hcap) hA.1 hA.2.requestCostBounded C Z hcost⟩
  bound
    | κ, q, C, Z, draw, ⟨⟨_, hC, _⟩, hq⟩ =>
        (authGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le n t hcap control
          hA).bound κ q C Z draw ⟨hC, hq⟩

/-- Synchronous-barrier step of `#1212` over two local `DolevStrong.fMultiSyncSigWord` instances and
local `fot Bool` (restrictions as in
`authGMWWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncBarrier_of_card_le`; neither
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): call-indexed
`Computational.ConcreteEmulates` into `authGMWExecCutCallTarget n cap control` with
adversary-uniform error `authGMWOfDolevStrongBitOTErr n cap`. -/
theorem authGMWWordOfDolevStrongBitOT_execCut_concreteEmulates_of_syncBarrier_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (authGMWOfDolevStrongBitOTExecCutThresholdCallSource n t control)
      (authGMWExecCutCallTarget n cap control)
      (authGMWWordProtocolOfDolevStrongBitOT n t cap) (fAuthGMWWord n cap).toProtocol
      (fun _ q => q) (authGMWOfDolevStrongBitOTErr n cap) :=
  fun _ hA =>
    ⟨_, authGMWWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncBarrier_of_card_le n t hcap
      control hA⟩

/-- Synchronous-barrier step of `#1212` over two local `DolevStrong.fMultiSyncSigWord` instances and
local `fot Bool` (restrictions as in the module docstring, including `C.card ≤ t ∨ C = Finset.univ`,
`SteadyAdversaryAdmissible` `#5293`, and `HasPolyRequestCost` `#10521`; not ITM UC [Canetti2020]):
asymptotic `Computational.Witness` pairing every eligible `A` with
`compSim (authGMWWordSimOfDolevStrongBitOT n t cap) A` into `authGMWExecCutTarget n cap control`,
with no separate call-bound clause for non-downward-closed `C`. -/
theorem authGMWWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le
    (n t : ℕ) [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R}
    (hA : (authGMWOfDolevStrongBitOTExecCutThresholdSource n t control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWOfDolevStrongBitOTExecCutThresholdSource n t control)
      (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfDolevStrongBitOT n t cap) (fAuthGMWWord n cap).toProtocol
      A (compSim (authGMWWordSimOfDolevStrongBitOT n t cap) A) := by
  have w := authGMWWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncBarrier_of_card_le n t hcap
    control hA
  refine ⟨w.eligible, fun C Z hZ => ⟨hZ.1, execCap_fAuthGMWWord_of_cost n cap w.eligible.1 C Z
      hZ.2.2⟩, fun C Z hZ draw hdraw => ?_⟩
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (authGMWPartyPort n)
      (authGMWOfDolevStrongBitOTRealNetPort n) control hA.2.requestCostBounded C Z hZ.2.2) hdraw
  exact negligible_of_le (negligible_authGMWOfDolevStrongBitOTErr n hcap.polynomiallyBounded hq)
    fun κ => w.bound κ (q κ) C Z draw ⟨hZ, .inr (hcalls κ)⟩

/-- Synchronous-barrier step of `#1212` over two local `DolevStrong.fMultiSyncSigWord` instances and
local `fot Bool` (restrictions as in the module docstring, including `C.card ≤ t ∨ C = Finset.univ`
and `HasPolyRequestCost` `#10521`; not ITM UC [Canetti2020]):
`authGMWWordSimOfDolevStrongBitOT n t cap` directly simulates `dummyAdversary` into
`authGMWExecCutTarget`, with no `SteadyAdversaryAdmissible` premise and no separate call-bound
clause. -/
theorem authGMWWordOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le (n t : ℕ)
    [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness (authGMWPartyPort n) (authGMWOfDolevStrongBitOTRealNetPort n)
      (authGMWOfDolevStrongBitOTExecCutThresholdSource n t
        (authGMWOfDolevStrongBitOTRealNetPort n))
      (authGMWExecCutTarget n cap (authGMWOfDolevStrongBitOTRealNetPort n))
      (authGMWWordProtocolOfDolevStrongBitOT n t cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWOfDolevStrongBitOTRealQ n) (AuthGMWOfDolevStrongBitOTRealR n))
      (authGMWWordSimOfDolevStrongBitOT n t cap) :=
  have hS := authGMWWordSimOfDolevStrongBitOT_isPPT n t hcap
  have w := authGMWWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le n t
    hcap (authGMWOfDolevStrongBitOTRealNetPort n)
    (authGMWOfDolevStrongBitOTThresholdSource_eligible_dummy n t)
  ⟨⟨hS, trivial⟩, fun C Z hZ => ⟨hZ.1, execCap_fAuthGMWWord_of_cost n cap hS C Z hZ.2.2⟩,
    fun C Z hZ => (w.close C Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Synchronous-barrier step of `#1212` over two local `DolevStrong.fMultiSyncSigWord` instances and
local `fot Bool` (restrictions as in the module docstring; neither `Computational.Realizes`,
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): uniform strict-PPT
`Computational.EmulatesOn` of `fAuthGMWWord n cap` into the execution-capped target
`authGMWExecCutTarget n cap control` (`#10521`), for every fixed `n ≥ 1`, `t : ℕ`,
`C.card ≤ t ∨ C = Finset.univ`, and `cap` computable in polynomial time from unary `κ` to unary
`cap κ`. -/
theorem authGMWWordOfDolevStrongBitOT_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le
    (n t : ℕ) [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWOfDolevStrongBitOTExecCutThresholdSource n t control)
      (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfDolevStrongBitOT n t cap) (fAuthGMWWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, authGMWWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le n t hcap
      control hA⟩

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` and any strict-PPT
`HasPolyRequestCost` environment `Z`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes
the output law of the untruncated ideal execution of `fAuthGMWWord n cap` with
`compSim (authGMWWordSimOfDolevStrongBitOT n t cap) A` (`#10521`), for every threshold `t` and every
static corruption set `C`. Neither `SteadyAdversaryAdmissible` nor a call bound is required. -/
theorem isPPT_ideal_exec_authGMWWordOfDolevStrongBitOT_of_cost (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfDolevStrongBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfDolevStrongBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : HasPolyRequestCost (authGMWPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (fAuthGMWWord n cap).toProtocol
      (compSim (authGMWWordSimOfDolevStrongBitOT n t cap) A) C Z κ z) :=
  isPPT_ideal_exec_fAuthGMWWord_compSim_of_cost n (ComputableInPolyTime.unary_to_binary.comp hcap)
    (authGMWWordSimOfDolevStrongBitOT_isPPT n t hcap) hA hcostA C hZ hcost

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` and any strict-PPT
`HasPolyRequestCost` environment `Z`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes
the output law of the untruncated real execution of `authGMWWordProtocolOfDolevStrongBitOT n t cap`
with `A` (`#10521`), for every threshold `t` and every static corruption set `C`. Neither
`SteadyAdversaryAdmissible` nor a call bound is required. -/
theorem isPPT_real_exec_authGMWWordOfDolevStrongBitOT_of_cost (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongBitOTCompNetQ n) (AuthGMWOfDolevStrongBitOTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfDolevStrongBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfDolevStrongBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : HasPolyRequestCost (authGMWPartyPort n) control Z) :
    IsPPT encBool
      (fun κ z => exec (authGMWWordProtocolOfDolevStrongBitOT n t cap) A C Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex (authGMWInputPort n))
    (authGMWWordProtocolOfDolevStrongBitOT_isPPT n t hcap) hA hcostA C hZ hcost

end Cslib.Crypto.Protocols.UC

end
