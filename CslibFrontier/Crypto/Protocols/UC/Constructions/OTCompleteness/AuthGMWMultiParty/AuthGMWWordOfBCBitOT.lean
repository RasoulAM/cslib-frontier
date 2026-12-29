/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.HandlerBounds
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Relay
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBCBitOT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.SSP.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.Negligible

/-!
# Strict-PPT `n`-Party Authenticated GMW over Explicit Broadcast and Bit OT

Intermediate step of `#1212` and `#10521` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, a point-to-point-channel realization, and interactive Turing
machine UC [Canetti2020]; `#1212`, `#5293`, and `#10521` remain open).

`authGMWWordProtocolOfBC n cap` emulates `fAuthGMWWord n cap` with explicit ideal broadcast
`fMultiBCWord` in slot `0`, ideal `fMultiHComWord` in slot `1`, and `pairCount n` pairwise-embedded
ideal `fHComMulWord` sessions in slots `e + 2`. This module replaces slot `1` by
`multiHComWordProtocolOfBCBitOT n (authGMWMultiCap n cap)` and each pairwise slot `e + 2` by a
pairwise-embedded copy of `hComMulWordProtocolOfBitOT (authGMWPairCap cap)`. The resulting protocol
`authGMWWordProtocolOfBCBitOT n cap` keeps only two separate local instances of `fMultiBCWord` and
local 1-out-of-2 bit OT `fot Bool` as ideal subroutines: no shared broadcast transcript
(`AuthGMWWordState.HybridState.pub` or `MultiHComHybridWordState.pub`) and no `fMultiHComWord`,
`fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or `fMulOTWord` remains. Emulation holds for every
static corruption set, without a corruption threshold. Both uncapped emulation (into
`authGMWWordTarget` and `authGMWWordCallTarget`) and `Computational.Profile.execCut` target
hardening (into `authGMWExecCutTarget` and `authGMWExecCutCallTarget`, plus real-side
`Computational.ExecCap` and closed strict-PPT output laws) are proved here.

## Proof outline

* **Tail hop.** `authGMWWordTailSimOfBCBitOT n cap` runs `dummyAdversary` on slot `0`,
  `multiHComWordSimOfBCBitOT` on slot `1`, and pairwise-embedded `hComMulWordSimOfBitOT` on each
  slot `e + 2`. By `advantage_composeHetFamily_le_sum`, slot `0` contributes `0`, and slot `1`
  contributes at most `multiHComErr` plus the crossing-pair bit-OT commitment error for every static
  corruption set `C`.
* **Pairwise slots and external-call counting.** For a general corruption set, each pairwise slot
  `e + 2` uses `advantage_hComMulWordProtocolOfBitOT_dummy_le`, which counts calls at
  `pairCorrupt = {1}`. Coin fixing (`exists_isQueryBounded_env_advantage_le`) turns an external-call
  bound `q` (`ProbOracleComp.IsQueryBounded`, private coins uncharged) into an all-call bound before
  absorbing `authGMWHybridWordOfBC` (giving `ucAbsorbBound q (authGMWBCHybridBudget n)` calls).
  Because `SSP.hybridReductionDep` simulates every other slot locally via closed `ProbComp` sampling
  and forwards only the target slot, `SSP.isExtQueryBounded_hybridDistinguisherDep` preserves that
  external-call count with no call-budget premise on the sibling slots; a second coin-fixing step
  and `restrictPairEnv_isQueryBounded` discharge `advantage_hComMulWordProtocolOfBitOT_dummy_le`.
* **Outer hop and error.** `advantage_authGMWWordOfBC_compSim_le` adds the outer error, and
  `multiHComErr_add_crossing_le_global` bounds the slot-`1` error uniformly in `C`. The
  call-independent terms sum to `authGMWOfBitOTBaseErr n cap κ`. Whenever `C` is downward closed
  (`∀ i j, i < j → j ∈ C → i ∈ C`), no call bound is needed and the error is
  `authGMWOfBitOTBaseErr n cap κ`. When `C = ∅ ∨ C = Finset.univ`, only `pairCount n` copies of the
  committed-AND term `mulExtCap (authGMWPairCap cap) κ * 2⁻¹ ^ κ` remain; for `n ≤ 1`
  (`pairCount n = 0`), simulation against `dummyAdversary` is exact
  (`eval_exec_authGMWWordOfBCBitOT_dummy_eq_of_le_one`).
* **Strict PPT and execution caps.** Both simulators are `SteadyAdversaryAdmissible`, so
  `authGMWWordSimOfBCBitOT n cap` is strict PPT and `SteadyAdversaryAdmissible` for outer
  composition. On the `Computational.Profile.execCut` side, `authGMWOfBCBitOTExecCutSource` requires
  only `HasPolyRequestCost` on the environment, dropping the `z`-uniform polynomial call bound via
  `exists_polynomiallyBounded_calls_of_requestCost`. Real-side `Computational.ExecCap` and the real
  closed output law call `Computational.execCap_of_cost` and `isPPT_exec_of_cost`; ideal-side caps
  reuse `execCap_fAuthGMWWord_of_cost` and `execCap_fAuthGMWWord_compSim_of_cost` (publicly
  re-exported via `AuthGMWExecCut`), and the ideal closed output law calls
  `isPPT_ideal_exec_fAuthGMWWord_compSim_of_cost`.

## Model boundary

Every result is an intermediate step toward `#1212` (not a registered textbook endpoint) in this
library's constant-party, single-session, static-corruption, pull-based, monolithic-state, uniform
strict-PPT word-port UC model, with zero computational hardness assumptions. Neither
`Computational.Realizes`, nor `Computational.BoundedEmulation`, nor equivalence with interactive
Turing machine UC [Canetti2020] is claimed. The suffix `_of_syncBarrier` marks the retained
synchronous barriers.

* **Synchronous barriers remain (`#1212`).** Neither shared broadcast transcript remains
  (`authGMWHybridWordOfBC` stores per-party views in `AuthGMWBCWordState.view`, and
  `multiHComHybridWordOfBC` likewise stores per-party views). However, `authGMWHybridWordOfBC`
  retains monolithic synchronous `AuthGMWNetQ.finalizeWire` (branching directly on `i ∈ C`,
  implicitly relaying the input owner's `mpGMWPairLinIn` check, and updating all honest parties via
  `AuthGMWWordState.HybridState.setReadyAll`) and `Finset.Nonempty`-gated synchronous
  `AuthGMWNetQ.abort` (`AuthGMWWordState.HybridState.setAbortAll`, a no-op when `C = ∅`). Inside
  slot `1`, `multiHComHybridWordOfBC` retains `Finset.Nonempty`-gated synchronous
  `MultiHComNetQ.abort` (`MultiHComHybridWordState.setAbortAll`, a no-op when `C = ∅`). None of
  these barriers is derived from `fMultiBCWord`.
* **Local ideal hybrids and inline channels (`#1212`).** The protocol contains two separate local
  (non-global, not joint-state-merged) instances of `fMultiBCWord` with 1-bit payload caps
  (`multiBCBitMsgCap` and `multiHComBCMsgCap`): outer slot `0` at capacity `authGMWBCCap n cap`,
  and slot `1`'s inner slot `0` at capacity `multiHComBCCap n (authGMWMultiCap n cap)`. Broadcast is
  not realized here from point-to-point channels. All remaining ideal subroutines are local
  `fot Bool` in nested dynamic-SID sessions beneath each unordered pair `(pair0 e, pair1 e)`, in
  both directions (`pair0 e → pair1 e`, and party-swapped `pair1 e → pair0 e` via
  `hCom2BitOTWordProtocol`, with no OT reversal; `pair0 e → pair1 e` in `dynStringOTWordProtocol`).
  Authenticated point-to-point channels in `hComHybrid0Word`, `stringOTHybrid`, and
  `comAndHybridWord` are modeled inline, and challenge deliveries of `comAndHybridWord` and
  `hComMulHybridWord` accept adversary-supplied bit lists.
* **Party count and boundary cases (`n = 0, 1`, `C = ∅`, `C = Finset.univ`).** `n` is a fixed
  constant, not a function of `κ`, and no corruption threshold is imposed on `C`. Pointwise bounds
  hold for every `n : ℕ` (including `n = 0` and `n = 1`) and arbitrary `cap`;
  `negligible_authGMWOfBCBitOTErr` holds for every `n : ℕ` and polynomially bounded `cap` and `q`.
  Ports, profiles, strict-PPT certificates, execution caps, output laws, and emulation theorems
  require `[NeZero n]` (at `n = 0`, `Fin 0 × AuthGMWInput 0` and `AuthGMWOfBCBitOTSubBackQ 0 0` are
  empty, so no total `WordPort` exists). For `n ≤ 1`, `pairCount n = 0` and simulation against
  `dummyAdversary` is exact for all `C` (though the uniform bound `authGMWOfBitOTBaseErr 1 cap κ`
  retains `authGMWMultiCap 1 cap κ * 2⁻¹ ^ (κ + 1)` when `cap κ > 0`). For `n ≥ 2` and `C = ∅` or
  `C = Finset.univ`, exact simulation is not claimed: only the committed-AND bound
  `pairCount n * (mulExtCap (authGMWPairCap cap) κ * 2⁻¹ ^ κ)` remains.
* **Adversaries (`#5293`).** Source profiles restrict general adversaries to
  `SteadyAdversaryAdmissible`; dummy witnesses take no such premise, and the real-side
  `Computational.ExecCap` and both closed output laws require only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded` (with no call bound).
* **Environments, concrete index, and targets (`#10521`).** Concrete emulation is indexed by the
  external-call count `q : ℕ` (`ProbOracleComp.IsQueryBounded`) rather than
  `Computational.RuntimeBudget`, because `Computational.RuntimeBudget` does not bound untruncated
  calls at non-downward-closed `C`. `authGMWWordTarget` and `authGMWWordCallTarget` impose no
  `Computational.ExecCap`. `authGMWOfBCBitOTExecCutSource` enforces `HasPolyRequestCost` over all
  reply sequences (not only reachable ones), excluding reply-feedback environments while admitting
  environments whose call count grows polynomially with `z.length`; for non-downward-closed `C` it
  is incomparable with `authGMWOfBCBitOTSource`. The call-indexed execution-capped concrete theorems
  reuse `authGMWExecCutCallTarget` from `AuthGMWExecCut`.
* **Capacity, auxiliary input, and ideal endpoint.** Strict-PPT, execution-cap, output-law, and
  emulation theorems assume `ComputableInPolyTime cap encUnary encUnary` (which implies
  `PolynomiallyBounded cap`), because `hCom2BitOTWordProtocol` exchanges strings of length growing
  with `cap κ`. `Computational.Close` quantifies over uniform strict-PPT samplers rather than
  non-uniform advice. Only the word-state `fAuthGMWWord n cap` is targeted (its execution law equals
  `fAuthGMW n cap` by `eval_exec_fAuthGMWWord_eq`).
* **Computability.** `authGMWWordProtocolOfBCBitOT`, `authGMWWordTailSimOfBCBitOT`,
  `authGMWWordSimOfBCBitOT`, `authGMWOfBCBitOTCallSource`, and `authGMWOfBCBitOTExecCutCallSource`
  are computable Lean definitions (not marked `noncomputable`). The three word ports, the two
  `Computational.Profile` definitions, and `authGMWOfBCBitOTErr` are `noncomputable` (the ports
  inherit `noncomputable` from the imported `WordPort`s, and the error takes values in `ℝ≥0`).

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `AuthGMWOfBCBitOTSubBackQ`, `AuthGMWOfBCBitOTSubBackR`, `AuthGMWOfBCBitOTCompNetQ`,
  `AuthGMWOfBCBitOTCompNetR`, `AuthGMWOfBCBitOTRealQ`, `AuthGMWOfBCBitOTRealR`: slot, composed, and
  statically routed network wire types.
* `authGMWOfBCBitOTSubBackPort`, `authGMWOfBCBitOTCompNetPort`, `authGMWOfBCBitOTRealNetPort`:
  certified binary word ports (`n ≥ 1`).
* `authGMWWordProtocolOfBCBitOT`: the composed protocol over `fMultiBCWord` and `fot Bool`.
* `authGMWWordTailSimOfBCBitOT`, `authGMWWordSimOfBCBitOT`: simulators against
  `authGMWWordProtocolOfBC` and `fAuthGMWWord`.
* `authGMWOfBCBitOTErr`: call-indexed statistical error atop `authGMWOfBitOTBaseErr`.
* `authGMWOfBCBitOTSource`, `authGMWOfBCBitOTCallSource`, `authGMWOfBCBitOTExecCutSource`,
  `authGMWOfBCBitOTExecCutCallSource`: uncapped and execution-capped source profiles.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `authGMWWordProtocolOfBCBitOT_isPPT`, `steadyAdversaryAdmissible_authGMWWordTailSimOfBCBitOT`,
  `steadyAdversaryAdmissible_authGMWWordSimOfBCBitOT`, `authGMWWordSimOfBCBitOT_isPPT`,
  `isPPT_compSim_authGMWWordSimOfBCBitOT`: uniform strict-PPT and steadiness certificates.
* `advantage_authGMWWordOfBCBitOT_tail_le`, `advantage_authGMWWordOfBCBitOT_compSim_le`,
  `advantage_authGMWWordOfBCBitOT_compSim_le_of_exact`,
  `advantage_authGMWWordOfBCBitOT_compSim_le_of_empty_or_univ`,
  `eval_exec_authGMWWordOfBCBitOT_dummy_eq_of_le_one`, `negligible_authGMWOfBCBitOTErr`: pointwise
  bounds, `n ≤ 1` exactness, and negligibility.
* `authGMWOfBCBitOTSource_eligible_dummy`: `dummyAdversary` eligibility.
* `authGMWWordOfBCBitOT_concreteWitness_of_syncBarrier`,
  `authGMWWordOfBCBitOT_concreteEmulates_of_syncBarrier`,
  `authGMWWordOfBCBitOT_admissibleWitness_of_syncBarrier`,
  `authGMWWordOfBCBitOT_dummyWitness_of_syncBarrier`,
  `authGMWWordOfBCBitOT_emulatesOn_admissible_of_syncBarrier`: uncapped concrete and asymptotic
  emulation steps.
* `execCap_authGMWWordProtocolOfBCBitOT_of_cost`: steadiness-free real-side `Computational.ExecCap`.
* `authGMWWordOfBCBitOT_execCut_concreteWitness_of_syncBarrier`,
  `authGMWWordOfBCBitOT_execCut_concreteEmulates_of_syncBarrier`,
  `authGMWWordOfBCBitOT_execCut_admissible_witness_of_syncBarrier`,
  `authGMWWordOfBCBitOT_execCut_dummy_witness_of_syncBarrier`,
  `authGMWWordOfBCBitOT_emulatesOn_execCut_admissible_of_syncBarrier`: execution-capped concrete
  and asymptotic emulation steps.
* `isPPT_ideal_exec_authGMWWordOfBCBitOT_of_cost`, `isPPT_real_exec_authGMWWordOfBCBitOT_of_cost`:
  steadiness-free closed strict-PPT output laws of both untruncated executions.

## References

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

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Wire types, word ports, composed protocol, simulators, and error bound -/

/-- Backdoor query types of the subroutine slots of `authGMWWordProtocolOfBCBitOT`:
`MultiBCBackQ n` at slot `0`, `MultiHComOfBCBitOTCompNetQ n` at slot `1`, and
`HComMulOfBitOTCompNetQ` at each pairwise slot `e + 2`. -/
abbrev AuthGMWOfBCBitOTSubBackQ (n : ℕ) : Fin (pairCount n + 2) → Type :=
  Fin.cases (MultiBCBackQ n)
    (Fin.cases (MultiHComOfBCBitOTCompNetQ n) fun _ => HComMulOfBitOTCompNetQ)

/-- Backdoor reply types of the subroutine slots of `authGMWWordProtocolOfBCBitOT`. -/
abbrev AuthGMWOfBCBitOTSubBackR (n : ℕ) : Fin (pairCount n + 2) → Type :=
  Fin.cases (BroadcastBackR n (List Bool))
    (Fin.cases (MultiHComOfBCBitOTCompNetR n) fun _ => HComMulOfBitOTCompNetR)

/-- Unrouted composed network query type of `authGMWWordProtocolOfBCBitOT n cap`. -/
abbrev AuthGMWOfBCBitOTCompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 2) (AuthGMWBCNetQ n) fun j =>
    RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfBCBitOTSubBackQ n j)

/-- Unrouted composed network reply type of `authGMWWordProtocolOfBCBitOT n cap`. -/
abbrev AuthGMWOfBCBitOTCompNetR (n : ℕ) : Type :=
  AuthGMWNetR ⊕ ((j : Fin (pairCount n + 2)) ×
    RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWOfBCBitOTSubBackR n j))

/-- Statically routed real-network query type of `authGMWWordProtocolOfBCBitOT n cap`. -/
abbrev AuthGMWOfBCBitOTRealQ (n : ℕ) : Type :=
  RoutedNetQ n (AuthGMWInput n) (AuthGMWOfBCBitOTCompNetQ n)

/-- Statically routed real-network reply type of `authGMWWordProtocolOfBCBitOT n cap`. -/
abbrev AuthGMWOfBCBitOTRealR (n : ℕ) : Type :=
  RoutedNetR AuthGMWOutput (AuthGMWOfBCBitOTCompNetR n)

/-- Backdoor word ports of the subroutine slots (`n ≥ 1`): `multiBCBackPort n` at slot `0`,
`multiHComOfBCBitOTCompNetPort n` at slot `1`, and `hComMulOfBitOTCompNetPort` at each pairwise
slot `e + 2`. -/
@[expose] noncomputable def authGMWOfBCBitOTSubBackPort (n : ℕ) [NeZero n] :
    (j : Fin (pairCount n + 2)) →
      WordPort (AuthGMWOfBCBitOTSubBackQ n j) (AuthGMWOfBCBitOTSubBackR n j) :=
  singleSlotPort (multiBCBackPort n)
    (singleSlotPort (multiHComOfBCBitOTCompNetPort n) fun _ => hComMulOfBitOTCompNetPort)

/-- Word port of the unrouted composed network of `authGMWWordProtocolOfBCBitOT n cap` (`n ≥ 1`). -/
@[expose] noncomputable def authGMWOfBCBitOTCompNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) :=
  (authGMWBCNetPort n).hetMultiNet fun j =>
    (authGMWBCSubPartyPort n j).sum (authGMWOfBCBitOTSubBackPort n j)

/-- Word port of the statically routed real network of `authGMWWordProtocolOfBCBitOT n cap`
(`n ≥ 1`). -/
noncomputable abbrev authGMWOfBCBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n) :=
  WordPort.sum (authGMWPartyPort n) (authGMWOfBCBitOTCompNetPort n)

/-- Library construction (intermediate step of `#1212`): `authGMWHybridWordOfBC n cap` composed with
`fMultiBCWord` in slot `0`, `multiHComWordProtocolOfBCBitOT n (authGMWMultiCap n cap)` in slot `1`,
and pairwise-embedded `hComMulWordProtocolOfBitOT (authGMWPairCap cap)` in each slot `e + 2`. Its
only ideal subroutines are two separate local instances of `fMultiBCWord` and local bidirectional
`fot Bool`. The synchronous `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and slot-`1`
`MultiHComNetQ.abort` barriers remain. -/
@[expose] def authGMWWordProtocolOfBCBitOT (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) :=
  composeHetFamily (authGMWHybridWordOfBC n cap)
    (singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
      (fMultiBCWord n (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol
      (singleSlotProto (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
        (multiHComWordProtocolOfBCBitOT n (authGMWMultiCap n cap))
        fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
          (pair0 e) (pair1 e) (pair0_ne_pair1 e)))

/-- Straight-line simulator translating `authGMWWordProtocolOfBCBitOT n cap` to
`authGMWWordProtocolOfBC n cap`: `dummyAdversary` on slot `0`, `multiHComWordSimOfBCBitOT` on slot
`1`, and pairwise-embedded `hComMulWordSimOfBitOT` on each slot `e + 2`. -/
@[expose] def authGMWWordTailSimOfBCBitOT (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n)
      (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n) :=
  hetMultiHybridSim (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
    (NQ₁ := AuthGMWOfBCBitOTSubBackQ n) (NR₁ := AuthGMWOfBCBitOTSubBackR n)
    (NQ₂ := AuthGMWBCSubBackQ n) (NR₂ := AuthGMWBCSubBackR n)
    (Fin.cases (dummyAdversary n _ _)
      (Fin.cases (multiHComWordSimOfBCBitOT n (authGMWMultiCap n cap))
        fun e => embedDummySim (pair0 e) (pair1 e) (pair0_ne_pair1 e)
          (hComMulWordSimOfBitOT (authGMWPairCap cap))))

/-- Library construction (intermediate step of `#1212`): straight-line dummy-adversary simulator for
`authGMWWordProtocolOfBCBitOT n cap` against `(fAuthGMWWord n cap).toProtocol`, fixed before the
corruption set, environment, and auxiliary-input sampler. -/
@[expose] def authGMWWordSimOfBCBitOT (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n)
      (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n) :=
  compSim (authGMWSimWordOfBC n cap) (authGMWWordTailSimOfBCBitOT n cap)

/-- Total statistical error of `authGMWWordProtocolOfBCBitOT n cap` against `fAuthGMWWord n cap`
when `q` external calls enter the composition: `authGMWOfBitOTBaseErr` plus `pairCount n` copies of
`hComMulBitOTOTErr` at `ucAbsorbBound q (authGMWBCHybridBudget n)`. -/
@[expose] noncomputable def authGMWOfBCBitOTErr (n : ℕ) (cap : ℕ → ℕ) (κ q : ℕ) : ℝ≥0 :=
  authGMWOfBitOTBaseErr n cap κ +
    (pairCount n : ℝ≥0) * hComMulBitOTOTErr κ (ucAbsorbBound q (authGMWBCHybridBudget n))

/-! ### Uniform strict-PPT and steadiness certificates -/

/-- For every fixed `n ≥ 1` and `cap` computable in polynomial time from unary `κ` to unary `cap κ`,
`authGMWWordProtocolOfBCBitOT n cap` is uniform strict PPT. -/
theorem authGMWWordProtocolOfBCBitOT_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (authGMWWordProtocolOfBCBitOT n cap).IsPPT
      (authGMWPartyPort n) (authGMWOfBCBitOTCompNetPort n) := by
  have hbin := ComputableInPolyTime.unary_to_binary.comp hcap
  obtain ⟨hmulti, hpair, -⟩ := computable_authGMWCaps_unary n hcap
  obtain ⟨certMul⟩ := hComMulWordProtocolOfBitOT_isPPT hpair
  exact composeHetFamily_isPPT_of_steady
    (Fin.cases (WordPort.computable_partyIndex (multiBCInputPort n))
      (Fin.cases (WordPort.computable_partyIndex (multiHComIn n)) fun _ =>
        WordPort.computable_partyIndex hcomMulIn))
    (authGMWHybridWordOfBCCert n hbin) (authGMWHybridWordOfBCCert_growth_replyBound n hbin)
    (authGMWHybridWordOfBCBudget n cap) (computable_authGMWHybridWordOfBCBudget n hbin)
    (isCostBounded_authGMWHybridWordOfBC cap)
    (Fin.cases (authGMWBCSubFamily_isPPT n hbin 0)
      (Fin.cases (multiHComWordProtocolOfBCBitOT_isPPT n hmulti) fun e =>
        ⟨certMul.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)⟩))

/-- `authGMWWordTailSimOfBCBitOT n cap` is `SteadyAdversaryAdmissible` against
`authGMWBCRealNetPort n` for every fixed `n ≥ 1` and `cap` computable in polynomial time from unary
`κ` to unary `cap κ`. -/
theorem steadyAdversaryAdmissible_authGMWWordTailSimOfBCBitOT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    SteadyAdversaryAdmissible (authGMWBCRealNetPort n) (authGMWOfBCBitOTRealNetPort n)
      (authGMWWordTailSimOfBCBitOT n cap) := by
  obtain ⟨hmulti, hpair, -⟩ := computable_authGMWCaps_unary n hcap
  exact .hetMultiHybridSim (authGMWPartyPort n) (authGMWBCNetPort n)
    (authGMWBCSubPartyPort n) (authGMWOfBCBitOTSubBackPort n) (authGMWBCSubBackPort n)
    (Fin.cases (steadyAdversaryAdmissible_dummy n (multiBCNetPort n))
      (Fin.cases (steadyAdversaryAdmissible_multiHComWordSimOfBCBitOT n hmulti) fun e =>
        (steadyAdversaryAdmissible_hComMulWordSimOfBitOT hpair).embedDummySim
          hcomMulIn (pair0 e) (pair1 e) (pair0_ne_pair1 e)))

/-- `authGMWWordSimOfBCBitOT n cap` is `SteadyAdversaryAdmissible` against `authGMWIdealNetPort n`
for every fixed `n ≥ 1` and `cap` computable in polynomial time from unary `κ` to unary `cap κ`, so
outer protocols calling `fAuthGMWWord n cap` can compose with it (`#1212`, `#5293`). -/
theorem steadyAdversaryAdmissible_authGMWWordSimOfBCBitOT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    SteadyAdversaryAdmissible (authGMWIdealNetPort n) (authGMWOfBCBitOTRealNetPort n)
      (authGMWWordSimOfBCBitOT n cap) :=
  (steadyAdversaryAdmissible_authGMWWordTailSimOfBCBitOT n hcap).compSim
    (steadyAdversaryAdmissible_authGMWSimWordOfBC n
      (ComputableInPolyTime.unary_to_binary.comp hcap))

/-- `authGMWWordSimOfBCBitOT n cap` is uniform strict PPT for every fixed `n ≥ 1` and `cap`
computable in polynomial time from unary `κ` to unary `cap κ`. -/
theorem authGMWWordSimOfBCBitOT_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (authGMWWordSimOfBCBitOT n cap).IsPPT (authGMWIdealNetPort n) (authGMWOfBCBitOTRealNetPort n) :=
  isPPT_compSim_authGMWSimWordOfBC n (ComputableInPolyTime.unary_to_binary.comp hcap)
    (steadyAdversaryAdmissible_authGMWWordTailSimOfBCBitOT n hcap)

/-- Composing `authGMWWordSimOfBCBitOT n cap` with any `SteadyAdversaryAdmissible` real-world
adversary (`#5293`) yields a uniform strict-PPT ideal-world adversary against
`fAuthGMWWord n cap`. -/
theorem isPPT_compSim_authGMWWordSimOfBCBitOT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R}
    (hA : SteadyAdversaryAdmissible (authGMWOfBCBitOTRealNetPort n) control A) :
    (compSim (authGMWWordSimOfBCBitOT n cap) A).IsPPT (authGMWIdealNetPort n) control :=
  hA.isPPT_compSim (authGMWWordSimOfBCBitOT_isPPT n hcap)

/-! ### Pointwise statistical bounds -/

private abbrev subFamily (n : ℕ) (cap : ℕ → ℕ) :=
  singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
    (fMultiBCWord n (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol
    (singleSlotProto (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
      (multiHComWordProtocolOfBCBitOT n (authGMWMultiCap n cap))
      fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
        (pair0 e) (pair1 e) (pair0_ne_pair1 e))

private abbrev tailSimFamily (n : ℕ) (cap : ℕ → ℕ) :
    (j : Fin (pairCount n + 2)) →
      Adversary n
        (RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfBCBitOTSubBackQ n j))
        (RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWOfBCBitOTSubBackR n j))
        (RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWBCSubBackQ n j))
        (RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWBCSubBackR n j)) :=
  Fin.cases (dummyAdversary n _ _)
    (Fin.cases (multiHComWordSimOfBCBitOT n (authGMWMultiCap n cap))
      fun e => embedDummySim (pair0 e) (pair1 e) (pair0_ne_pair1 e)
        (hComMulWordSimOfBitOT (authGMWPairCap cap)))

private theorem advantage_tail_le_of_pair {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
    (κ : ℕ) (z : List Bool) {b : ℝ≥0}
    (hpair : ∀ (e : Fin (pairCount n))
      (Ze : Environment n HComMulInput HComMulOutput
        (RoutedNetQ n HComMulInput HComMulOfBitOTCompNetQ)
        (RoutedNetR HComMulOutput HComMulOfBitOTCompNetR)),
      Ze = hetSessionHopEnv C (authGMWHybridWordOfBC n cap) (subFamily n cap)
        (authGMWBCSubFamily n cap) (tailSimFamily n cap) Z e.succ.succ →
      advantage
        ((hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
          (pair0 e) (pair1 e) (pair0_ne_pair1 e))
        ((fHComMulWord (authGMWPairCap cap)).toProtocol.embedPair
          (pair0 e) (pair1 e) (pair0_ne_pair1 e))
        (dummyAdversary n _ _)
        (embedDummySim (pair0 e) (pair1 e) (pair0_ne_pair1 e)
          (hComMulWordSimOfBitOT (authGMWPairCap cap))) C Ze κ z ≤ b) :
    advantage (authGMWWordProtocolOfBCBitOT n cap) (authGMWWordProtocolOfBC n cap)
        (dummyAdversary n _ _) (authGMWWordTailSimOfBCBitOT n cap) C Z κ z ≤
      multiHComErr n (authGMWMultiCap n cap) C κ +
        ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ +
        (pairCount n : ℝ≥0) * b := by
  refine (advantage_composeHetFamily_le_sum (authGMWHybridWordOfBC n cap) (subFamily n cap)
    (authGMWBCSubFamily n cap) (tailSimFamily n cap) C Z κ z).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  let Z₁ : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfBCBitOTRealQ n) (MultiHComOfBCBitOTRealR n) :=
    hetSessionHopEnv C (authGMWHybridWordOfBC n cap) (subFamily n cap)
      (authGMWBCSubFamily n cap) (tailSimFamily n cap) Z (0 : Fin (pairCount n + 1)).succ
  have h1 : advantage (multiHComWordProtocolOfBCBitOT n (authGMWMultiCap n cap))
      (fMultiHComWord n (authGMWMultiCap n cap)).toProtocol (dummyAdversary n _ _)
      (multiHComWordSimOfBCBitOT n (authGMWMultiCap n cap)) C Z₁ κ z ≤
      multiHComErr n (authGMWMultiCap n cap) C κ +
        ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
    rw [← advantage_compSim_dummy]
    exact advantage_multiHComWordOfBCBitOT_compSim_le (authGMWMultiCap n cap)
      (dummyAdversary n _ _) C Z₁ κ z
  refine (add_le_add (Game.advantage_self _).le
    (add_le_add h1 (Finset.sum_le_sum fun e _ => hpair e _ rfl))).trans_eq ?_
  simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem advantage_compSim_le_of_tail {n : ℕ} (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) {ε : ℝ≥0}
    (htail : advantage (authGMWWordProtocolOfBCBitOT n cap) (authGMWWordProtocolOfBC n cap)
        (dummyAdversary n _ _) (authGMWWordTailSimOfBCBitOT n cap) C (absorbAdversary C A Z) κ z ≤
      multiHComErr n (authGMWMultiCap n cap) C κ +
        ((C.card * (n - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ +
        (pairCount n : ℝ≥0) * (hComMulOfBitOTErr (authGMWPairCap cap) κ + ε)) :
    advantage (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol A
        (compSim (authGMWWordSimOfBCBitOT n cap) A) C Z κ z ≤
      authGMWOfBitOTBaseErr n cap κ + (pairCount n : ℝ≥0) * ε := by
  rw [advantage_compSim]
  have hmh := multiHComErr_add_crossing_le_global n (authGMWMultiCap n cap) C κ
  have hout := (advantage_authGMWWordOfBC_compSim_le n cap
    (authGMWWordTailSimOfBCBitOT n cap) C (absorbAdversary C A Z) κ z).trans
    (corruptErr_le_authGMWWordErr cap C κ)
  refine ((advantage_triangle _ (authGMWWordProtocolOfBC n cap) _ _
    (authGMWWordTailSimOfBCBitOT n cap) _ C _ κ z).trans
      (add_le_add (htail.trans (add_le_add_left hmh _)) hout)).trans_eq ?_
  rw [authGMWOfBitOTBaseErr_eq]
  ring

/-- Tail hop: replacing slot `1` (`fMultiHComWord`) by `multiHComWordProtocolOfBCBitOT` and each
pairwise slot `e + 2` (`fHComMulWord`) by `hComMulWordProtocolOfBitOT` against any environment
making at most `q` external calls (`ProbOracleComp.IsQueryBounded`, private coins uncharged). Holds
for every `n` (including `n = 0`), `cap`, static corruption set `C`, `κ`, and `z`, with no runtime
or hardness premise. -/
theorem advantage_authGMWWordOfBCBitOT_tail_le {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
    (κ q : ℕ) (z : List Bool) (hq : ProbOracleComp.IsQueryBounded (Z κ z) q) :
    advantage (authGMWWordProtocolOfBCBitOT n cap) (authGMWWordProtocolOfBC n cap)
        (dummyAdversary n _ _) (authGMWWordTailSimOfBCBitOT n cap) C Z κ z ≤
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
  refine hle.trans (advantage_tail_le_of_pair cap C (fun _ _ => prog) κ z fun e Ze hZe => ?_)
  have hhop : ProbOracleComp.IsQueryBounded (Ze κ z)
      (ucAbsorbBound q (authGMWBCHybridBudget n)) := by
    have h := SSP.isExtQueryBounded_hybridDistinguisherDep
      (fun j => corruptRouter C (subFamily n cap j κ C))
      (fun j => execMachine (authGMWBCSubFamily n cap j) (tailSimFamily n cap j) κ C)
      e.succ.succ habs
    rw [← hetSessionHopEnv_apply] at h
    rw [hZe]
    exact h
  obtain ⟨dprog, hdprog, hdle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ C Ze hhop
  refine hdle.trans ?_
  rw [advantage, exec_embedPair_dummy, exec_embedPair_sim]
  exact advantage_hComMulWordProtocolOfBitOT_dummy_le (authGMWPairCap cap) _ _ κ _ z
    (restrictPairEnv_isQueryBounded (pair0 e) (pair1 e) (pair0_ne_pair1 e) hdprog)

/-- Intermediate step of `#1212` (synchronous barriers `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and `MultiHComNetQ.abort` retained; two local `fMultiBCWord` instances and
local `fot Bool`; pull-based word-port model, not ITM UC [Canetti2020], and neither
`Computational.Realizes` nor `Computational.BoundedEmulation`): for every `n` (including `n = 0`),
`cap`, adversary `A`, static corruption set `C`, and environment `Z` making together at most `q`
external calls (`ProbOracleComp.IsQueryBounded`, private coins uncharged), the distinguishing
advantage is at most `authGMWOfBCBitOTErr n cap κ q`. -/
theorem advantage_authGMWWordOfBCBitOT_compSim_le {n : ℕ} (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (κ q : ℕ) (z : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q) :
    advantage (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol A
        (compSim (authGMWWordSimOfBCBitOT n cap) A) C Z κ z ≤
      authGMWOfBCBitOTErr n cap κ q :=
  advantage_compSim_le_of_tail cap A C Z κ z
    (advantage_authGMWWordOfBCBitOT_tail_le cap C (absorbAdversary C A Z) κ q z hq)

/-- Intermediate step of `#1212` (same model boundary as
`advantage_authGMWWordOfBCBitOT_compSim_le`): when `C` is downward closed
(`∀ i j, i < j → j ∈ C → i ∈ C`), the string-OT error vanishes and the call-independent bound
`authGMWOfBitOTBaseErr n cap κ` holds for every (possibly unbounded) adversary and environment. -/
theorem advantage_authGMWWordOfBCBitOT_compSim_le_of_exact {n : ℕ} (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R)
    {C : Finset (Fin n)} (hdown : ∀ i j : Fin n, i < j → j ∈ C → i ∈ C)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R) (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol A
        (compSim (authGMWWordSimOfBCBitOT n cap) A) C Z κ z ≤
      authGMWOfBitOTBaseErr n cap κ := by
  refine (advantage_compSim_le_of_tail (ε := 0) cap A C Z κ z ?_).trans_eq (by simp)
  rw [add_zero]
  refine advantage_tail_le_of_pair cap C (absorbAdversary C A Z) κ z fun e _ _ => ?_
  have he : (0 : Fin 2) ∈ pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C ∨
      (1 : Fin 2) ∉ pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C := by
    simp only [mem_pairCorrupt, pairEmb_zero, pairEmb_one]
    exact (em (pair1 e ∈ C)).elim (fun h1 => .inl (hdown _ _ (pair0_lt_pair1 e) h1)) .inr
  rw [advantage, exec_embedPair_dummy, exec_embedPair_sim, ← advantage, ← advantage_compSim_dummy]
  exact advantage_hComMulWordProtocolOfBitOT_compSim_le_of_exact (authGMWPairCap cap)
    (dummyAdversary 2 _ _) he _ κ z

/-- Intermediate step of `#1212` (same model boundary as
`advantage_authGMWWordOfBCBitOT_compSim_le`): when no party or every party is corrupted
(`C = ∅ ∨ C = Finset.univ`), for every `n`, `cap`, and unbounded `A`, `Z`, only the `pairCount n`
committed-AND soundness terms `mulExtCap (authGMWPairCap cap) κ * 2⁻¹ ^ κ` remain, with no call
bound. -/
theorem advantage_authGMWWordOfBCBitOT_compSim_le_of_empty_or_univ {n : ℕ} (cap : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R)
    {C : Finset (Fin n)} (hC : C = ∅ ∨ C = Finset.univ)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R) (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol A
        (compSim (authGMWWordSimOfBCBitOT n cap) A) C Z κ z ≤
      (pairCount n : ℝ≥0) * ((mulExtCap (authGMWPairCap cap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  rw [advantage_compSim]
  have htail := advantage_tail_le_of_pair cap C (absorbAdversary C A Z) κ z
    (b := (mulExtCap (authGMWPairCap cap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) fun e _ _ => by
      have he : (0 : Fin 2) ∈ pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C ↔
          (1 : Fin 2) ∈ pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C := by
        rcases hC with rfl | rfl <;> simp [mem_pairCorrupt]
      rw [advantage, exec_embedPair_dummy, exec_embedPair_sim, ← advantage,
        ← advantage_compSim_dummy]
      exact advantage_hComMulWordProtocolOfBitOT_compSim_le_of_iff (authGMWPairCap cap)
        (dummyAdversary 2 _ _) he _ κ z
  refine ((advantage_triangle _ (authGMWWordProtocolOfBC n cap) _ _
    (authGMWWordTailSimOfBCBitOT n cap) _ C _ κ z).trans
      (add_le_add htail (advantage_authGMWWordOfBC_compSim_le n cap
        (authGMWWordTailSimOfBCBitOT n cap) C _ κ z))).trans_eq ?_
  rcases hC with rfl | rfl <;> simp

/-- Intermediate step of `#1212` (same model boundary as
`advantage_authGMWWordOfBCBitOT_compSim_le`): for `n ≤ 1` (`n = 0` or `n = 1`, where
`pairCount n = 0`), simulation of `dummyAdversary` by `authGMWWordSimOfBCBitOT n cap` is exact for
every `cap`, `C`, `Z`, `κ`, and `z`. -/
theorem eval_exec_authGMWWordOfBCBitOT_dummy_eq_of_le_one {n : ℕ} (hn : n ≤ 1) (cap : ℕ → ℕ)
    (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (authGMWWordProtocolOfBCBitOT n cap) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (fAuthGMWWord n cap).toProtocol (authGMWWordSimOfBCBitOT n cap) C Z κ z).eval := by
  have hC : C = ∅ ∨ C = Finset.univ := by
    rcases C.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · exact .inl h
    · exact .inr (Finset.eq_univ_of_forall fun j => (Fin.ext (by omega) : j = i) ▸ hi)
  have hp : pairCount n = 0 := by
    rcases n with _ | _ | _ <;> first | decide | omega
  rw [← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
  change advantage _ _ (dummyAdversary n _ _) _ C Z κ z ≤ 0
  rw [← advantage_compSim_dummy]
  exact (advantage_authGMWWordOfBCBitOT_compSim_le_of_empty_or_univ cap
    (dummyAdversary n _ _) hC Z κ z).trans_eq (by simp [hp])

/-- `authGMWOfBCBitOTErr n cap κ (q κ)` is negligible for every fixed `n : ℕ` (including `n = 0`)
and polynomially bounded capacity and external-call schedules `cap`, `q`. -/
theorem negligible_authGMWOfBCBitOTErr (n : ℕ) {cap q : ℕ → ℕ}
    (hcapPoly : PolynomiallyBounded cap) (hq : PolynomiallyBounded q) :
    Negligible (fun κ => authGMWOfBCBitOTErr n cap κ (q κ)) := by
  have hq' : PolynomiallyBounded (fun κ => ucAbsorbBound (q κ) (authGMWBCHybridBudget n)) := by
    unfold ucAbsorbBound
    fun_prop
  have hmh := negligible_multiHComWordOfBitOTErr n (authGMWMultiCap_polynomiallyBounded n hcapPoly)
  have hmul := negligible_hComMulOfBitOTTotalErr (authGMWPairCap_polynomiallyBounded hcapPoly) hq'
  have hag := negligible_authGMWWordErr n hcapPoly
  have heq : (fun κ => authGMWOfBCBitOTErr n cap κ (q κ)) = fun κ =>
      multiHComWordOfBitOTErr n (authGMWMultiCap n cap) κ +
        (pairCount n : ℝ≥0) * hComMulOfBitOTTotalErr (authGMWPairCap cap) κ
          (ucAbsorbBound (q κ) (authGMWBCHybridBudget n)) +
        authGMWWordErr n cap κ := by
    funext κ
    simp only [authGMWOfBCBitOTErr, authGMWOfBitOTBaseErr_eq, hComMulOfBitOTTotalErr]
    ring
  rw [heq]
  negligible

/-! ### Source profiles -/

/-- Library construction (intermediate step of `#1212`): uncapped real-world computational UC
profile for `authGMWWordProtocolOfBCBitOT n cap`. Adversaries are `SteadyAdversaryAdmissible`
(`#5293`), no corruption threshold is imposed, and when `C` is not downward closed,
`absorbAdversary C A Z` must satisfy a `z`-uniform polynomial external-call bound
(`ProbOracleComp.IsQueryBounded`, `#10521`). -/
@[expose] noncomputable def authGMWOfBCBitOTSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R where
  network := authGMWOfBCBitOTRealNetPort n
  adversary A := SteadyAdversaryAdmissible (authGMWOfBCBitOTRealNetPort n) control A
  tester A C Z := (∀ i j : Fin n, i < j → j ∈ C → i ∈ C) ∨
    ∃ pZ : Polynomial ℕ, ∀ κ z,
      ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) (pZ.eval κ)

/-- `authGMWOfBCBitOTSource n control` indexed by the external-call count `q : ℕ`
(`ProbOracleComp.IsQueryBounded`, private coins uncharged) of `absorbAdversary C A Z` when `C` is
not downward closed. Pairs with `authGMWWordCallTarget n control`. -/
@[expose] def authGMWOfBCBitOTCallSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R ℕ where
  adversary := (authGMWOfBCBitOTSource n control).Eligible control
  tester κ q A C Z draw := (∀ i j : Fin n, i < j → j ∈ C → i ∈ C) ∨
    ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q

/-- Library definition (no cited definition): execution-capped source profile for
`authGMWWordProtocolOfBCBitOT n cap` (`#1212`, `#5293`, `#10521`). Keeps `SteadyAdversaryAdmissible`
from `authGMWOfBCBitOTSource` and replaces the `z`-uniform call-bound clause by `HasPolyRequestCost`
on the environment alone (over all reply sequences). The tester mentions neither the adversary,
simulator, protocol, capacity, nor corruption set. -/
@[expose] noncomputable def authGMWOfBCBitOTExecCutSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R :=
  { authGMWOfBCBitOTSource n control with
    tester := fun _ _ Z => HasPolyRequestCost (authGMWPartyPort n) control Z }

/-- Library definition (no cited definition): `authGMWOfBCBitOTExecCutSource` indexed by the
external-call count `q : ℕ` (`ProbOracleComp.IsQueryBounded`, private coins uncharged) of
`absorbAdversary C A Z` when `C` is not downward closed (`#10521`, `#5293`). -/
@[expose] def authGMWOfBCBitOTExecCutCallSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R ℕ where
  adversary := (authGMWOfBCBitOTExecCutSource n control).Eligible control
  tester κ q A C Z draw :=
    (authGMWOfBCBitOTExecCutSource n control).Tests (authGMWPartyPort n) control A C Z ∧
      ((∀ i j : Fin n, i < j → j ∈ C → i ∈ C) ∨
        ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q)

/-- `dummyAdversary` is eligible for `authGMWOfBCBitOTSource` (and definitionally for
`authGMWOfBCBitOTExecCutSource`) over `authGMWOfBCBitOTRealNetPort n`. -/
theorem authGMWOfBCBitOTSource_eligible_dummy (n : ℕ) [NeZero n] :
    (authGMWOfBCBitOTSource n (authGMWOfBCBitOTRealNetPort n)).Eligible
      (authGMWOfBCBitOTRealNetPort n)
      (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (authGMWOfBCBitOTRealNetPort n),
    steadyAdversaryAdmissible_dummy n (authGMWOfBCBitOTRealNetPort n)⟩

/-! ### Uncapped concrete and asymptotic emulation steps -/

/-- Synchronous-barrier step of `#1212` over two local `fMultiBCWord` instances and local `fot Bool`
(restrictions as in the module docstring, including `SteadyAdversaryAdmissible` `#5293`,
external-call index when `C` is not downward closed, and uncapped target `#10521`; not ITM UC
[Canetti2020]): call-indexed `Computational.ConcreteWitness` pairing every eligible `A` with
`compSim (authGMWWordSimOfBCBitOT n cap) A` and error `authGMWOfBCBitOTErr n cap`. -/
theorem authGMWWordOfBCBitOT_concreteWitness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R}
    (hA : (authGMWOfBCBitOTSource n control).Eligible control A) :
    Computational.ConcreteWitness
      (authGMWOfBCBitOTCallSource n control) (authGMWWordCallTarget n control)
      (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWWordSimOfBCBitOT n cap) A) (fun _ q => q)
      (authGMWOfBCBitOTErr n cap) where
  eligible := ⟨isPPT_compSim_authGMWWordSimOfBCBitOT n hcap hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q C Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hdown => (advantage_authGMWWordOfBCBitOT_compSim_le_of_exact cap A hdown Z κ z).trans
        (le_add_of_nonneg_right zero_le))
      fun hq => advantage_authGMWWordOfBCBitOT_compSim_le cap A C Z κ q z (hq z hz)

/-- Synchronous-barrier step of `#1212` over two local `fMultiBCWord` instances and local `fot Bool`
(restrictions as in `authGMWWordOfBCBitOT_concreteWitness_of_syncBarrier`; neither
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): call-indexed
`Computational.ConcreteEmulates` into `authGMWWordCallTarget n control` with adversary-uniform
error `authGMWOfBCBitOTErr n cap`. -/
theorem authGMWWordOfBCBitOT_concreteEmulates_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (authGMWOfBCBitOTCallSource n control) (authGMWWordCallTarget n control)
      (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol
      (fun _ q => q) (authGMWOfBCBitOTErr n cap) :=
  fun _ hA => ⟨_, authGMWWordOfBCBitOT_concreteWitness_of_syncBarrier n hcap control hA⟩

/-- Synchronous-barrier step of `#1212` over two local `fMultiBCWord` instances and local `fot Bool`
(restrictions as in `authGMWWordOfBCBitOT_concreteWitness_of_syncBarrier`; not ITM UC
[Canetti2020]): asymptotic `Computational.Witness` pairing every eligible `A` with
`compSim (authGMWWordSimOfBCBitOT n cap) A` into `authGMWWordTarget n Q R`. -/
theorem authGMWWordOfBCBitOT_admissibleWitness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R}
    (hA : (authGMWOfBCBitOTSource n control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWOfBCBitOTSource n control) (authGMWWordTarget n Q R)
      (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol
      A (compSim (authGMWWordSimOfBCBitOT n cap) A) := by
  have w := authGMWWordOfBCBitOT_concreteWitness_of_syncBarrier n hcap control hA
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun C Z hZ draw _ => ?_⟩
  obtain hdown | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le
      (negligible_authGMWOfBCBitOTErr n hcap.polynomiallyBounded (.const 0))
      fun κ => w.bound κ 0 C Z draw (.inl hdown)
  · exact negligible_of_le
      (negligible_authGMWOfBCBitOTErr n hcap.polynomiallyBounded (by fun_prop))
      fun κ => w.bound κ (pZ.eval κ) C Z draw (.inr fun z _ => hpZ κ z)

/-- Synchronous-barrier step of `#1212` over two local `fMultiBCWord` instances and local `fot Bool`
(restrictions as in the module docstring, including the uncapped target `#10521`; not ITM UC
[Canetti2020]): `authGMWWordSimOfBCBitOT n cap` directly simulates `dummyAdversary` with no
`SteadyAdversaryAdmissible` premise. -/
theorem authGMWWordOfBCBitOT_dummyWitness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness (authGMWPartyPort n) (authGMWOfBCBitOTRealNetPort n)
      (authGMWOfBCBitOTSource n (authGMWOfBCBitOTRealNetPort n))
      (authGMWWordTarget n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
      (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
      (authGMWWordSimOfBCBitOT n cap) :=
  have w := authGMWWordOfBCBitOT_admissibleWitness_of_syncBarrier n hcap
    (authGMWOfBCBitOTRealNetPort n) (authGMWOfBCBitOTSource_eligible_dummy n)
  ⟨⟨authGMWWordSimOfBCBitOT_isPPT n hcap, trivial⟩, fun _ _ h => ⟨h.1, trivial⟩,
    fun C Z hZ => (w.close C Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Synchronous-barrier step of `#1212` over two local `fMultiBCWord` instances and local `fot Bool`
(restrictions as in `authGMWWordOfBCBitOT_concreteWitness_of_syncBarrier`; neither
`Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): asymptotic
uniform strict-PPT `Computational.EmulatesOn` of `fAuthGMWWord n cap` into
`authGMWWordTarget n Q R`, for every fixed `n ≥ 1` and every static corruption set. -/
theorem authGMWWordOfBCBitOT_emulatesOn_admissible_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWOfBCBitOTSource n control) (authGMWWordTarget n Q R)
      (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol :=
  fun _ hA => ⟨_, authGMWWordOfBCBitOT_admissibleWitness_of_syncBarrier n hcap control hA⟩

/-! ### Execution caps, `Profile.execCut` emulation, and closed strict-PPT output laws -/

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` and any `HasPolyRequestCost`
environment `Z`, the untruncated real execution of `authGMWWordProtocolOfBCBitOT n cap` carries full
`Computational.ExecCap` (`#10521`) for every static corruption set `C`. Requires neither
`SteadyAdversaryAdmissible`, nor `Environment.IsPPT`, nor a call bound. Ideal-side counterparts are
`execCap_fAuthGMWWord_of_cost` and `execCap_fAuthGMWWord_compSim_of_cost`. -/
theorem execCap_authGMWWordProtocolOfBCBitOT_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfBCBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfBCBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (hcost : HasPolyRequestCost (authGMWPartyPort n) control Z) :
    Computational.ExecCap (authGMWPartyPort n) (authGMWOfBCBitOTCompNetPort n) control
      (authGMWWordProtocolOfBCBitOT n cap) A C Z :=
  Computational.execCap_of_cost (authGMWPartyPort n) (authGMWOfBCBitOTCompNetPort n) control
    (WordPort.computable_partyIndex (authGMWInputPort n))
    (authGMWWordProtocolOfBCBitOT_isPPT n hcap) hA hcostA C Z hcost

/-- Synchronous-barrier step of `#1212` over two local `fMultiBCWord` instances and local `fot Bool`
(restrictions as in the module docstring, including `SteadyAdversaryAdmissible` `#5293`,
`HasPolyRequestCost`, and external-call index when `C` is not downward closed `#10521`; not ITM UC
[Canetti2020]): call-indexed `Computational.ConcreteWitness` into
`authGMWExecCutCallTarget n cap control` with error `authGMWOfBCBitOTErr n cap`. -/
theorem authGMWWordOfBCBitOT_execCut_concreteWitness_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R}
    (hA : (authGMWOfBCBitOTExecCutSource n control).Eligible control A) :
    Computational.ConcreteWitness
      (authGMWOfBCBitOTExecCutCallSource n control)
      (authGMWExecCutCallTarget n cap control)
      (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWWordSimOfBCBitOT n cap) A) (fun _ q => q)
      (authGMWOfBCBitOTErr n cap) where
  eligible := ⟨isPPT_compSim_authGMWWordSimOfBCBitOT n hcap hA.2, trivial⟩
  carry
    | _, _, C, Z, _, ⟨⟨hZ, hcost⟩, _⟩ => ⟨hZ, execCap_fAuthGMWWord_compSim_of_cost n cap
        (authGMWWordSimOfBCBitOT_isPPT n hcap) hA.1 hA.2.requestCostBounded C Z hcost⟩
  bound
    | κ, q, C, Z, draw, ⟨_, hq⟩ =>
        (authGMWWordOfBCBitOT_concreteWitness_of_syncBarrier n hcap control hA).bound
          κ q C Z draw hq

/-- Synchronous-barrier step of `#1212` over two local `fMultiBCWord` instances and local `fot Bool`
(restrictions as in `authGMWWordOfBCBitOT_execCut_concreteWitness_of_syncBarrier`; neither
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): call-indexed
`Computational.ConcreteEmulates` into `authGMWExecCutCallTarget n cap control` with
adversary-uniform error `authGMWOfBCBitOTErr n cap`. -/
theorem authGMWWordOfBCBitOT_execCut_concreteEmulates_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (authGMWOfBCBitOTExecCutCallSource n control)
      (authGMWExecCutCallTarget n cap control)
      (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol
      (fun _ q => q) (authGMWOfBCBitOTErr n cap) :=
  fun _ hA => ⟨_, authGMWWordOfBCBitOT_execCut_concreteWitness_of_syncBarrier n hcap control hA⟩

/-- Synchronous-barrier step of `#1212` over two local `fMultiBCWord` instances and local `fot Bool`
(restrictions as in the module docstring, including `SteadyAdversaryAdmissible` `#5293` and
`HasPolyRequestCost` `#10521`; not ITM UC [Canetti2020]): asymptotic `Computational.Witness` pairing
every eligible `A` with `compSim (authGMWWordSimOfBCBitOT n cap) A` into
`authGMWExecCutTarget n cap control`, with no separate call-bound clause for non-downward-closed
`C`. -/
theorem authGMWWordOfBCBitOT_execCut_admissible_witness_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R}
    (hA : (authGMWOfBCBitOTExecCutSource n control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWOfBCBitOTExecCutSource n control) (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol
      A (compSim (authGMWWordSimOfBCBitOT n cap) A) := by
  have w := authGMWWordOfBCBitOT_execCut_concreteWitness_of_syncBarrier n hcap control hA
  refine ⟨w.eligible, fun C Z hZ => ⟨hZ.1, execCap_fAuthGMWWord_of_cost n cap w.eligible.1 C Z
      hZ.2⟩, fun C Z hZ draw hdraw => ?_⟩
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (authGMWPartyPort n) (authGMWOfBCBitOTRealNetPort n)
      control hA.2.requestCostBounded C Z hZ.2) hdraw
  exact negligible_of_le (negligible_authGMWOfBCBitOTErr n hcap.polynomiallyBounded hq)
    fun κ => w.bound κ (q κ) C Z draw ⟨hZ, .inr (hcalls κ)⟩

/-- Synchronous-barrier step of `#1212` over two local `fMultiBCWord` instances and local `fot Bool`
(restrictions as in the module docstring, including `HasPolyRequestCost` `#10521`; not ITM UC
[Canetti2020]): `authGMWWordSimOfBCBitOT n cap` directly simulates `dummyAdversary` into
`authGMWExecCutTarget`, with no `SteadyAdversaryAdmissible` premise and no separate call-bound
clause. -/
theorem authGMWWordOfBCBitOT_execCut_dummy_witness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness (authGMWPartyPort n) (authGMWOfBCBitOTRealNetPort n)
      (authGMWOfBCBitOTExecCutSource n (authGMWOfBCBitOTRealNetPort n))
      (authGMWExecCutTarget n cap (authGMWOfBCBitOTRealNetPort n))
      (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWOfBCBitOTRealQ n) (AuthGMWOfBCBitOTRealR n))
      (authGMWWordSimOfBCBitOT n cap) :=
  have hS := authGMWWordSimOfBCBitOT_isPPT n hcap
  have w := authGMWWordOfBCBitOT_execCut_admissible_witness_of_syncBarrier n hcap
    (authGMWOfBCBitOTRealNetPort n) (authGMWOfBCBitOTSource_eligible_dummy n)
  ⟨⟨hS, trivial⟩, fun C Z hZ => ⟨hZ.1, execCap_fAuthGMWWord_of_cost n cap hS C Z hZ.2⟩,
    fun C Z hZ => (w.close C Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Synchronous-barrier step of `#1212` over two local `fMultiBCWord` instances and local `fot Bool`
(restrictions as in the module docstring; neither `Computational.Realizes`,
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): uniform strict-PPT
`Computational.EmulatesOn` of `fAuthGMWWord n cap` into the execution-capped target
`authGMWExecCutTarget n cap control` (`#10521`), for every fixed `n ≥ 1`, every static corruption
set, and every `cap` computable in polynomial time from unary `κ` to unary `cap κ`. -/
theorem authGMWWordOfBCBitOT_emulatesOn_execCut_admissible_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWOfBCBitOTExecCutSource n control) (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol :=
  fun _ hA => ⟨_, authGMWWordOfBCBitOT_execCut_admissible_witness_of_syncBarrier n hcap control hA⟩

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` and any strict-PPT
`HasPolyRequestCost` environment `Z`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes
the output law of the untruncated ideal execution of `fAuthGMWWord n cap` with
`compSim (authGMWWordSimOfBCBitOT n cap) A` (`#10521`), for every static corruption set `C`. Neither
`SteadyAdversaryAdmissible` nor a call bound is required. -/
theorem isPPT_ideal_exec_authGMWWordOfBCBitOT_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfBCBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfBCBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : HasPolyRequestCost (authGMWPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (fAuthGMWWord n cap).toProtocol
      (compSim (authGMWWordSimOfBCBitOT n cap) A) C Z κ z) :=
  isPPT_ideal_exec_fAuthGMWWord_compSim_of_cost n (ComputableInPolyTime.unary_to_binary.comp hcap)
    (authGMWWordSimOfBCBitOT_isPPT n hcap) hA hcostA C hZ hcost

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` and any strict-PPT
`HasPolyRequestCost` environment `Z`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes
the output law of the untruncated real execution of `authGMWWordProtocolOfBCBitOT n cap` with `A`
(`#10521`), for every static corruption set `C`. Neither `SteadyAdversaryAdmissible` nor a call
bound is required. -/
theorem isPPT_real_exec_authGMWWordOfBCBitOT_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBCBitOTCompNetQ n) (AuthGMWOfBCBitOTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfBCBitOTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfBCBitOTRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : HasPolyRequestCost (authGMWPartyPort n) control Z) :
    IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfBCBitOT n cap) A C Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex (authGMWInputPort n))
    (authGMWWordProtocolOfBCBitOT_isPPT n hcap) hA hcostA C hZ hcost

end Cslib.Crypto.Protocols.UC

end
