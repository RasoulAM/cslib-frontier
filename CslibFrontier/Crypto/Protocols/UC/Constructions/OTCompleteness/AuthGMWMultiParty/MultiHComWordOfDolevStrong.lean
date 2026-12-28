/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.HetTwoSlot
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Strict-PPT Multi-Party Commitment over Dolev–Strong and Pairwise Commitment

Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, a point-to-point-channel realization, and interactive Turing
machine UC [Canetti2020]: `multiHComHybridWordOfBC` still retains `C.Nonempty`-gated synchronous
abort via `MultiHComNetQ.abort` / `MultiHComHybridWordState.setAbortAll`, keeps local ideal
`DolevStrong.fMultiSyncSigWord` and pairwise `fHCom2Word` hybrids for fixed `(n, t)` with
`C.card ≤ t ∨ C = Finset.univ`, restricts general adversaries to `SteadyAdversaryAdmissible`
(`#5293`), and targets the uncapped profile `multiHComTarget` without `Computational.ExecCap`
(`#10521`); `#1212`, `#5293`, and `#10521` remain open).

This module replaces slot `0` (the explicit ideal broadcast functionality `fMultiBCWord`) of
`multiHComWordProtocolOfBC n cap` with the multi-session, multi-sender, bounded-payload
Dolev–Strong broadcast protocol
`DolevStrong.multiDSWordProtocol n t (multiHComBCCap n cap) multiHComBCMsgCap`, leaving the
`pairCount n` pairwise `fHCom2Word (multiHComPairCap n cap)` sessions (`multiHComPairSubsWord`) on
slots `e.succ`. No ideal broadcast functionality and no shared broadcast transcript
(`MultiHComHybridWordState.pub`) remains. By
`eval_exec_multiHComWordProtocolOfDolevStrong_eq_compose`, slot `0` is execution-equal to
`compose (DolevStrong.multiDSHybrid ...) (DolevStrong.fMultiSyncSigWord n (t + 1) ...).toProtocol`,
so the only remaining ideal functionalities are local `DolevStrong.fMultiSyncSigWord` (the
multi-session, bounded-payload counterpart of `fSyncSigWord`) and pairwise
`fHCom2Word`.

The slot simulator `multiHComWordSlotSimOfDolevStrong n t cap` lifts `DolevStrong.multiDSWordSim`
into slot `0` via `singleSlotSim`, and `multiHComWordSimOfDolevStrong n t cap` runs it on top of
`multiHComSimWordOfBC n cap` via `compSim`. Both are straight-line and fixed before the corruption
set, the environment, and the auxiliary-input sampler. Because `multiHComBCMsgCap` is the constant
`1`,
`DolevStrong.steadyAdversaryAdmissible_multiDSWordSim` applies without `PolynomiallyBounded cap`,
making `multiHComWordSimOfDolevStrong n t cap` both uniform strict PPT (via
`isPPT_compSim_singleSlotSim_multiHComSimWordOfBC`) and `SteadyAdversaryAdmissible` (so outer
protocols calling `fMultiHComWord` can compose with it). For every static corruption set with
`C.card ≤ t ∨ C = Finset.univ`, `advantage_composeHetFamily_singleSlot_le` and
`DolevStrong.eval_exec_multiDSWordProtocol_eq_ideal` yield exact zero-error execution equality with
`multiHComWordProtocolOfBC n cap` (`eval_exec_multiHComWordProtocolOfDolevStrong_eq_ofBC`), so
`advantage_multiHComWordOfBC_compSim_le` carries over with the unchanged statistical error
`multiHComErr n cap C κ` (and global bound `negligible_multiHCom_global_err`).

## Model boundary

Every result is an intermediate step toward `#1212` (not a registered textbook endpoint and not an
unqualified UC realization) in this library's constant-party, single-session, static-corruption,
pull-based, monolithic-state, uniform strict-PPT word-port UC model, with zero computational
hardness assumptions. Neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor
equivalence with interactive Turing machine UC [Canetti2020] is proved. The
`_of_syncAbort_of_card_le` suffix marks both the retained synchronous-abort step and the
corruption-threshold restriction.

* **No broadcast stand-in; synchronous abort remains (`#1212`).** Neither
  `MultiHComHybridWordState.pub` nor `fMultiBCWord` remains: all four one-bit consistency-check
  phases (`ackMask`, `challenge`, `response`, `pubVer`) travel through
  `DolevStrong.multiDSWordProtocol` in slot `0`. However, `MultiHComNetQ.abort` still marks the
  sender aborted for every honest party at once (`MultiHComHybridWordState.setAbortAll`) when
  `C.Nonempty` (no-op when `C = ∅`), matching the `canAbort`-gated `abort` of `fMultiHCom` and
  `fMultiHComWord`; abort is not derived from Dolev-Strong broadcast.
* **Remaining ideal hybrids (`#1212`).** Slot `0` runs the paired-state
  `DolevStrong.multiDSWordProtocol`, execution-equal to `DolevStrong.multiDSHybrid` composed with
  the local (simulator-emulated, non-global) ideal
  `DolevStrong.fMultiSyncSigWord n (t + 1) (multiHComBCCap n cap) multiHComBCMsgCap` (`t + 1`
  synchronous rounds per broadcast session, payload bit-length cap `1`, multiplexing
  `SyncSigWordState` of `fSyncSigWord` by `MultiBCSid n`). Slots `e.succ` remain local ideal
  pairwise `fHCom2Word (multiHComPairCap n cap)` sessions, including their sender-identity guards.
  Realizing
  `DolevStrong.fMultiSyncSigWord` from cryptographic signatures and PKI, and realizing pairwise
  `fHCom2Word` from bit OT, are outside this module.
* **Fixed `(n, t)`, threshold, and padding constant.** `n` and `t` are fixed constants, not
  functions of `κ`. Simulation holds whenever `C.card ≤ t ∨ C = Finset.univ`, matching
  `DolevStrong.multiDSWordThresholdSource` (for `n ≥ 1` at `t = n - 1`, `n` rounds,
  `DolevStrong.card_le_pred_or_eq_univ` covers every `C : Finset (Fin n)`). Inheriting
  `DolevStrong.dsGrowthConst n t` (because `DolevStrong.dsHybrid` omits the two-value relay cap and
  per-round deduplication of [DolevStrong1983], §4, Theorem 3), the implicit strict-PPT constants
  are exponential in `n * (t + 2)`; strict PPT holds in `κ`, `replyBound`, request length, and state
  length for each fixed `(n, t)`, and Theorem 3's `O(n²)` communication bound is not claimed.
* **Adversary class (`#5293`).** `multiHComOfDolevStrongThresholdSource` restricts general
  adversaries to `SteadyAdversaryAdmissible`;
  `multiHComWordOfDolevStrongDummyWitness_of_syncAbort_of_card_le` pairs `dummyAdversary` directly
  with `multiHComWordSimOfDolevStrong n t cap` without a `SteadyAdversaryAdmissible` premise.
  Strict-PPT environments carry no restriction beyond `C.card ≤ t ∨ C = Finset.univ`.
* **Uncapped target (`#10521`).** `multiHComTarget` and `multiHComRuntimeTarget` (from
  `MultiHComWordRealize`) impose no `Computational.ExecCap` on the untruncated ideal execution;
  `multiHComOfDolevStrongThresholdRuntimeSource` uses reply-cap floor `0` and bounds only
  `(Z, draw)`. No global `Machine.IsReplyBounded` bound is claimed.
* **Party count, capacity, error, and auxiliary input.** The execution equalities and
  `advantage_multiHComWordOfDolevStrong_compSim_le` hold for every `n : ℕ` (including `n = 0`),
  `t : ℕ`, `cap : ℕ → ℕ`, every (possibly unbounded) `A` and `Z`, and every `z : List Bool`, with
  sharp error `multiHComErr n cap C κ` (vanishing when `C = ∅`, `C = Finset.univ`,
  `(Finset.univ \ C).card ≤ 1`, or `n ≤ 2`). Ports, profiles, strict-PPT certificates, and emulation
  theorems require `[NeZero n]` (no total `WordPort` exists at `n = 0`) and
  `ComputableInPolyTime cap encUnary encNat` (unary `κ` to binary `encNat`). Concrete theorems need
  no `PolynomiallyBounded cap` and use the `C`-independent global bound
  `((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)` (`multiHComErr_le_global`), matching
  `MultiHComWordOfBC`. Asymptotic theorems add `PolynomiallyBounded cap` (reusing
  `negligible_multiHCom_global_err`) and quantify over uniform strict-PPT auxiliary-input samplers
  rather than non-uniform advice.
* **Computability and endpoint efficiency.** `multiHComOfDolevStrongSubBackPort`,
  `multiHComOfDolevStrongSubNetPort`, `multiHComOfDolevStrongSubFamily`,
  `multiHComWordProtocolOfDolevStrong`, `multiHComWordSlotSimOfDolevStrong`, and
  `multiHComWordSimOfDolevStrong` are computable; `multiHComOfDolevStrongCompNetPort`,
  `multiHComOfDolevStrongRealNetPort`, `multiHComOfDolevStrongThresholdSource`, and
  `multiHComOfDolevStrongThresholdRuntimeSource` are `noncomputable` (inheriting from
  `WordPort.hetMultiNet`). Both endpoints are certified uniform strict PPT under
  `ComputableInPolyTime cap encUnary encNat` (`multiHComWordProtocolOfDolevStrong_isPPT` and
  `fMultiHComWord_isPPT`).

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `MultiHComOfDolevStrongSubBackQ`, `MultiHComOfDolevStrongSubBackR`,
  `MultiHComOfDolevStrongCompNetQ`, `MultiHComOfDolevStrongCompNetR`,
  `MultiHComOfDolevStrongRealQ`, `MultiHComOfDolevStrongRealR`: slot, composed, and statically
  routed network wire types.
* `multiHComOfDolevStrongSubBackPort`, `multiHComOfDolevStrongSubNetPort`,
  `multiHComOfDolevStrongCompNetPort`, `multiHComOfDolevStrongRealNetPort`: certified binary word
  ports (`n ≥ 1`).
* `multiHComOfDolevStrongSubFamily`, `multiHComWordProtocolOfDolevStrong`: subroutine family and
  composed `n`-party protocol.
* `multiHComWordSlotSimOfDolevStrong`, `multiHComWordSimOfDolevStrong`: slot-`0` simulator against
  `multiHComWordProtocolOfBC` and full straight-line simulator against `fMultiHComWord`.
* `multiHComOfDolevStrongThresholdSource`, `multiHComOfDolevStrongThresholdRuntimeSource`:
  asymptotic and `Computational.RuntimeBudget`-indexed threshold-`t` source profiles over
  `multiHComOfDolevStrongRealNetPort n`.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `multiHComWordProtocolOfDolevStrong_isPPT`,
  `steadyAdversaryAdmissible_multiHComWordSimOfDolevStrong`,
  `multiHComWordSimOfDolevStrong_isPPT`, `isPPT_compSim_multiHComWordSimOfDolevStrong`: uniform
  strict-PPT and `SteadyAdversaryAdmissible` certificates.
* `multiHComOfDolevStrongThresholdSource_eligible_dummy`: `dummyAdversary` eligibility.
* `eval_exec_multiHComWordProtocolOfDolevStrong_eq_compose`: exact execution equality expanding
  slot `0` into `DolevStrong.multiDSHybrid` composed with `DolevStrong.fMultiSyncSigWord`.
* `eval_exec_multiHComWordProtocolOfDolevStrong_eq_ofBC`: exact zero-error execution equality
  against `multiHComWordProtocolOfBC` via `multiHComWordSlotSimOfDolevStrong` when
  `C.card ≤ t ∨ C = Finset.univ`.
* `advantage_multiHComWordOfDolevStrong_compSim_le`: pointwise distinguishing advantage at most
  `multiHComErr n cap C κ` when `C.card ≤ t ∨ C = Finset.univ`.
* `multiHComWordOfDolevStrong_concreteWitness_of_syncAbort_of_card_le`,
  `multiHComWordOfDolevStrong_concreteEmulates_of_syncAbort_of_card_le`:
  `Computational.RuntimeBudget`-indexed concrete witness and emulation step with error
  `((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`.
* `multiHComWordOfDolevStrongDummyWitness_of_syncAbort_of_card_le`,
  `multiHComWordOfDolevStrongWitness_of_syncAbort_of_card_le`,
  `multiHComWordOfDolevStrong_emulatesOn_fMultiHComWord_admissible_of_syncAbort_of_card_le`:
  asymptotic uniform strict-PPT `Computational.Witness` and `Computational.EmulatesOn` steps.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22): UC
  emulation and composition in the hybrid model, adapted here to this library's static-corruption
  pull-based word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized by `fMultiHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Wire types, word ports, composed protocol, and simulators -/

/-- Backdoor query types of the subroutine slots of `multiHComWordProtocolOfDolevStrong`:
`DolevStrong.MultiDSFullNetQ n` at slot `0`, and `HCom2Backdoor` at each tail slot `e.succ`. -/
abbrev MultiHComOfDolevStrongSubBackQ (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiDSFullNetQ n) fun _ => HCom2Backdoor

/-- Backdoor reply types of the subroutine slots of `multiHComWordProtocolOfDolevStrong`:
`DolevStrong.DSFullNetR n (List Bool)` at slot `0`, and `Option HComOutput` at each tail slot
`e.succ`. -/
abbrev MultiHComOfDolevStrongSubBackR (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (DSFullNetR n (List Bool)) fun _ => Option HComOutput

/-- Unrouted composed network query type of `multiHComWordProtocolOfDolevStrong n t cap`. -/
abbrev MultiHComOfDolevStrongCompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 1) (MultiHComBCNetQ n) fun j =>
    RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComOfDolevStrongSubBackQ n j)

/-- Unrouted composed network reply type of `multiHComWordProtocolOfDolevStrong n t cap`. -/
abbrev MultiHComOfDolevStrongCompNetR (n : ℕ) : Type :=
  MultiHComNetR ⊕ ((j : Fin (pairCount n + 1)) ×
    RoutedNetR (MultiHComBCSubOut n j) (MultiHComOfDolevStrongSubBackR n j))

/-- Statically routed real-network query type of `multiHComWordProtocolOfDolevStrong n t cap`. -/
abbrev MultiHComOfDolevStrongRealQ (n : ℕ) : Type :=
  RoutedNetQ n (MultiHComInput n) (MultiHComOfDolevStrongCompNetQ n)

/-- Statically routed real-network reply type of `multiHComWordProtocolOfDolevStrong n t cap`. -/
abbrev MultiHComOfDolevStrongRealR (n : ℕ) : Type :=
  RoutedNetR (MultiHComOutput n) (MultiHComOfDolevStrongCompNetR n)

/-- Backdoor word ports of the subroutine slots (`n ≥ 1`): `DolevStrong.multiDSFullNetPort n` at
slot `0`, and `hcom2BackPort` at each tail slot `e.succ`. -/
@[expose] def multiHComOfDolevStrongSubBackPort (n : ℕ) [NeZero n] :
    (j : Fin (pairCount n + 1)) →
      WordPort (MultiHComOfDolevStrongSubBackQ n j) (MultiHComOfDolevStrongSubBackR n j) :=
  singleSlotPort (multiDSFullNetPort n) fun _ => hcom2BackPort

/-- Statically routed network word ports of the subroutine slots (`n ≥ 1`). -/
abbrev multiHComOfDolevStrongSubNetPort (n : ℕ) [NeZero n] (j : Fin (pairCount n + 1)) :
    WordPort (RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComOfDolevStrongSubBackQ n j))
      (RoutedNetR (MultiHComBCSubOut n j) (MultiHComOfDolevStrongSubBackR n j)) :=
  WordPort.sum (multiHComBCSubPartyPort n j) (multiHComOfDolevStrongSubBackPort n j)

/-- Word port of the unrouted composed network of `multiHComWordProtocolOfDolevStrong n t cap`
(`n ≥ 1`). -/
@[expose] noncomputable def multiHComOfDolevStrongCompNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) :=
  (multiHComBCNetPort n).hetMultiNet (multiHComOfDolevStrongSubNetPort n)

/-- Word port of the statically routed real network of `multiHComWordProtocolOfDolevStrong n t cap`
(`n ≥ 1`). -/
noncomputable abbrev multiHComOfDolevStrongRealNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n) :=
  WordPort.sum (multiHComPartyPort n) (multiHComOfDolevStrongCompNetPort n)

/-- Subroutine family replacing slot `0` of `multiHComBCSubFamily n cap` with
`DolevStrong.multiDSWordProtocol n t (multiHComBCCap n cap) multiHComBCMsgCap` while retaining the
pairwise `fHCom2Word` sessions `multiHComPairSubsWord n cap` on slots `e.succ`. -/
@[expose] def multiHComOfDolevStrongSubFamily (n t : ℕ) (cap : ℕ → ℕ) :
    (j : Fin (pairCount n + 1)) →
      Protocol n (MultiHComBCSubIn n j) (MultiHComBCSubOut n j)
        (MultiHComOfDolevStrongSubBackQ n j) (MultiHComOfDolevStrongSubBackR n j) :=
  singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
    (multiDSWordProtocol n t (multiHComBCCap n cap) multiHComBCMsgCap)
    (multiHComPairSubsWord n cap)

/-- Library construction (intermediate step of `#1212`): `multiHComHybridWordOfBC n cap` composed
with `DolevStrong.multiDSWordProtocol` in slot `0` (execution-equal to `DolevStrong.multiDSHybrid`
over local ideal `DolevStrong.fMultiSyncSigWord`) and pairwise ideal `fHCom2Word` sessions on slots
`e.succ`. No ideal broadcast functionality or shared broadcast transcript remains; the
`C.Nonempty`-gated synchronous abort of `MultiHComNetQ.abort`
(`MultiHComHybridWordState.setAbortAll`, no-op when `C = ∅`) remains. -/
@[expose] def multiHComWordProtocolOfDolevStrong (n t : ℕ) (cap : ℕ → ℕ) :
    Protocol n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) :=
  composeHetFamily (multiHComHybridWordOfBC n cap) (multiHComOfDolevStrongSubFamily n t cap)

/-- Single-slot straight-line simulator lifting
`DolevStrong.multiDSWordSim n t (multiHComBCCap n cap) multiHComBCMsgCap` onto slot `0`,
translating `multiHComWordProtocolOfDolevStrong n t cap` to `multiHComWordProtocolOfBC n cap`. -/
@[expose] def multiHComWordSlotSimOfDolevStrong (n t : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n)
      (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n) :=
  singleSlotSim (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
    (TailNQ := fun _ => HCom2Backdoor) (TailNR := fun _ => Option HComOutput)
    (MultiHComInput n) (MultiHComOutput n) (MultiHComBCNetQ n) MultiHComNetR
    (multiDSWordSim n t (multiHComBCCap n cap) multiHComBCMsgCap)

/-- Library construction (intermediate step of `#1212`): straight-line dummy-adversary simulator for
`multiHComWordProtocolOfDolevStrong n t cap` against `(fMultiHComWord n cap).toProtocol`, fixed
before the corruption set, environment, and auxiliary-input sampler. Runs
`multiHComWordSlotSimOfDolevStrong n t cap` on top of `multiHComSimWordOfBC n cap`. -/
@[expose] def multiHComWordSimOfDolevStrong (n t : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n))
      (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n) :=
  compSim (multiHComSimWordOfBC n cap) (multiHComWordSlotSimOfDolevStrong n t cap)

/-! ### Uniform strict-PPT and steadiness certificates -/

private theorem steadyAdversaryAdmissible_dsSlot (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible (multiBCNetPort n) (multiDSRoutedNetPort n)
      (multiDSWordSim n t (multiHComBCCap n cap) multiHComBCMsgCap) :=
  steadyAdversaryAdmissible_multiDSWordSim n t (computable_multiHComBCCap n hcap)
    (msgCap := multiHComBCMsgCap) (.const 1) (.const 1)

/-- For every fixed `n ≥ 1`, `t : ℕ`, and `cap` computable in polynomial time from unary `κ` to
binary `encNat`, `multiHComWordProtocolOfDolevStrong n t cap` is uniform strict PPT (implicit
constant exponential in `n * (t + 2)`, inherited from `DolevStrong.dsGrowthConst`; no
`PolynomiallyBounded cap` needed; word-port model, not ITM UC [Canetti2020]). -/
theorem multiHComWordProtocolOfDolevStrong_isPPT (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (multiHComWordProtocolOfDolevStrong n t cap).IsPPT
      (multiHComPartyPort n) (multiHComOfDolevStrongCompNetPort n) :=
  composeHetFamily_isPPT_of_steady
    (Fin.cases (WordPort.computable_partyIndex (multiBCInputPort n)) fun _ =>
      WordPort.computable_partyIndex hcomIn)
    (multiHComHybridWordOfBCCert n hcap)
    (multiHComHybridWordOfBCCert_growth_replyBound n hcap)
    (multiHComHybridWordOfBCBudget n)
    (computable_multiHComHybridWordOfBCBudget n)
    (isCostBounded_multiHComHybridWordOfBC cap)
    (Fin.cases
      (multiDSWordProtocol_isPPT n t (computable_multiHComBCCap n hcap)
        (msgCap := multiHComBCMsgCap) (.const 1))
      fun e => multiHComBCSubFamily_isPPT n hcap e.succ)

/-- `multiHComWordSimOfDolevStrong n t cap` is `SteadyAdversaryAdmissible` for every fixed `n ≥ 1`,
`t : ℕ`, and `cap` computable in polynomial time from unary `κ` to binary `encNat`, so an outer
protocol calling `fMultiHComWord n cap` can compose its simulator with it via `compSim` (`#1212`,
`#5293`). -/
theorem steadyAdversaryAdmissible_multiHComWordSimOfDolevStrong (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible (multiHComIdealNetPort n) (multiHComOfDolevStrongRealNetPort n)
      (multiHComWordSimOfDolevStrong n t cap) :=
  (SteadyAdversaryAdmissible.singleSlotSim (multiHComPartyPort n) (multiHComBCNetPort n)
    (multiHComBCSubPartyPort n) (multiDSFullNetPort n) (multiBCBackPort n)
    (fun _ => hcom2BackPort) (steadyAdversaryAdmissible_dsSlot n t hcap)).compSim
    (steadyAdversaryAdmissible_multiHComSimWordOfBC n hcap)

/-- `multiHComWordSimOfDolevStrong n t cap` is uniform strict PPT for every fixed `n ≥ 1`, `t : ℕ`,
and `cap` computable in polynomial time from unary `κ` to binary `encNat` (implicit constant
exponential in `n * (t + 2)`, inherited from `DolevStrong.dsGrowthConst`; no
`PolynomiallyBounded cap` needed; word-port model, not ITM UC [Canetti2020]). -/
theorem multiHComWordSimOfDolevStrong_isPPT (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (multiHComWordSimOfDolevStrong n t cap).IsPPT
      (multiHComIdealNetPort n) (multiHComOfDolevStrongRealNetPort n) :=
  isPPT_compSim_singleSlotSim_multiHComSimWordOfBC n hcap (multiDSFullNetPort n)
    (steadyAdversaryAdmissible_dsSlot n t hcap)

/-- Composing `multiHComWordSimOfDolevStrong n t cap` with any `SteadyAdversaryAdmissible`
real-world adversary yields a uniform strict-PPT ideal-world adversary against
`fMultiHComWord n cap` (fixed `(n, t)` with `n ≥ 1`; `#5293`). -/
theorem isPPT_compSim_multiHComWordSimOfDolevStrong (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R}
    (hA : SteadyAdversaryAdmissible (multiHComOfDolevStrongRealNetPort n) control A) :
    (compSim (multiHComWordSimOfDolevStrong n t cap) A).IsPPT (multiHComIdealNetPort n) control :=
  hA.isPPT_compSim (multiHComWordSimOfDolevStrong_isPPT n t hcap)

/-! ### Threshold source profiles -/

/-- Library construction (intermediate step of `#1212`): threshold-`t` real-world computational UC
profile over `multiHComOfDolevStrongRealNetPort n` for
`multiHComWordProtocolOfDolevStrong n t cap`, restricting adversaries to
`SteadyAdversaryAdmissible` (`#5293`) and static corruption sets to
`C.card ≤ t ∨ C = Finset.univ` (matching `DolevStrong.multiDSWordThresholdSource`), with no extra
restriction on strict-PPT environments. -/
@[expose] noncomputable def multiHComOfDolevStrongThresholdSource (n t : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R where
  network := multiHComOfDolevStrongRealNetPort n
  adversary A := SteadyAdversaryAdmissible (multiHComOfDolevStrongRealNetPort n) control A
  tester _ C _ := C.card ≤ t ∨ C = Finset.univ

/-- `Computational.RuntimeBudget`-indexed form of `multiHComOfDolevStrongThresholdSource` with
reply-cap floor `0` (`#1212`, `#5293`, `#10521`). -/
@[expose] noncomputable def multiHComOfDolevStrongThresholdRuntimeSource (n t : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiHComPartyPort n) control
    (multiHComOfDolevStrongThresholdSource n t control) (fun _ => 0)

/-- The dummy adversary is eligible for `multiHComOfDolevStrongThresholdSource` over
`multiHComOfDolevStrongRealNetPort n`. -/
theorem multiHComOfDolevStrongThresholdSource_eligible_dummy (n t : ℕ) [NeZero n] :
    (multiHComOfDolevStrongThresholdSource n t (multiHComOfDolevStrongRealNetPort n)).Eligible
      (multiHComOfDolevStrongRealNetPort n)
      (dummyAdversary n (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (multiHComOfDolevStrongRealNetPort n),
    steadyAdversaryAdmissible_dummy n (multiHComOfDolevStrongRealNetPort n)⟩

/-! ### Exact execution equalities and concrete statistical simulation -/

/-- Exact execution-law equality expanding the paired-state `DolevStrong.multiDSWordProtocol` in
slot `0` of `multiHComWordProtocolOfDolevStrong n t cap` into `DolevStrong.multiDSHybrid` composed
with the local ideal `DolevStrong.fMultiSyncSigWord` hybrid, leaving only
`DolevStrong.fMultiSyncSigWord` and pairwise `fHCom2Word` as ideal subroutines. Holds for every
`n` (including `n = 0`), `t`, `cap`, adversary `A`, static corruption set `C`, environment `Z`,
`κ`, and `z`. -/
theorem eval_exec_multiHComWordProtocolOfDolevStrong_eq_compose {n : ℕ} (t : ℕ) (cap : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (multiHComWordProtocolOfDolevStrong n t cap) A C Z κ z).eval =
      (exec (composeHetFamily (multiHComHybridWordOfBC n cap)
        (singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
          (compose (multiDSHybrid n t (multiHComBCCap n cap) multiHComBCMsgCap)
            (fMultiSyncSigWord n (t + 1) (multiHComBCCap n cap) multiHComBCMsgCap).toProtocol)
          (multiHComPairSubsWord n cap))) A C Z κ z).eval :=
  eval_exec_composeHetFamily_congr (multiHComHybridWordOfBC n cap)
    (Fin.cases
      (fun D => congrArg ProbComp.eval
        (exec_multiDSWordProtocol_eq_compose t (multiHComBCCap n cap) multiHComBCMsgCap
          (dummyAdversary n _ _) C D κ []))
      fun _ _ => rfl) A Z z

/-- Exact zero-error execution equality replacing slot `0` (`DolevStrong.multiDSWordProtocol`) of
`multiHComWordProtocolOfDolevStrong n t cap` with ideal `fMultiBCWord`
(`multiHComWordProtocolOfBC n cap`) under `multiHComWordSlotSimOfDolevStrong n t cap`, for every
`n` (including `n = 0`), `t`, `cap`, static corruption set `C` with `C.card ≤ t ∨ C = Finset.univ`,
(possibly unbounded) environment `Z`, `κ`, and `z` (word-port model, not ITM UC [Canetti2020];
`#1212`). -/
theorem eval_exec_multiHComWordProtocolOfDolevStrong_eq_ofBC {n : ℕ} (t : ℕ) (cap : ℕ → ℕ)
    {C : Finset (Fin n)} (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (multiHComWordProtocolOfDolevStrong n t cap)
        (dummyAdversary n (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n))
        C Z κ z).eval =
      (exec (multiHComWordProtocolOfBC n cap)
        (multiHComWordSlotSimOfDolevStrong n t cap) C Z κ z).eval := by
  refine Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp ?_)
  refine (advantage_composeHetFamily_singleSlot_le (multiHComHybridWordOfBC n cap)
    (multiDSWordProtocol n t (multiHComBCCap n cap) multiHComBCMsgCap)
    (fMultiBCWord n (multiHComBCCap n cap) multiHComBCMsgCap).toProtocol
    (multiHComPairSubsWord n cap)
    (multiDSWordSim n t (multiHComBCCap n cap) multiHComBCMsgCap) C Z κ z).trans_eq ?_
  exact Game.advantage_eq_zero_iff.mpr
    (eval_exec_multiDSWordProtocol_eq_ideal t (multiHComBCCap n cap) multiHComBCMsgCap C hC _ κ z)

private theorem advantage_multiHComWordOfDolevStrong_dummy_le {n : ℕ} (t : ℕ) (cap : ℕ → ℕ)
    {C : Finset (Fin n)} (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n))
    (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n))
      (multiHComWordSimOfDolevStrong n t cap) C Z κ z ≤ multiHComErr n cap C κ := by
  dsimp only [advantage]
  rw [eval_exec_multiHComWordProtocolOfDolevStrong_eq_ofBC t cap hC]
  exact advantage_multiHComWordOfBC_compSim_le cap
    (multiHComWordSlotSimOfDolevStrong n t cap) C Z κ z

private theorem sampled_advantage_le_global {n : ℕ} (t : ℕ) (cap : ℕ → ℕ) {Q R : Type}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R}
    {S : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) Q R}
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (draw : Computational.Sampler) (κ : ℕ)
    (h : ∀ z, advantage (multiHComWordProtocolOfDolevStrong n t cap)
      (fMultiHComWord n cap).toProtocol A S C Z κ z ≤ multiHComErr n cap C κ) :
    Game.advantage
      (Computational.sampled (exec (multiHComWordProtocolOfDolevStrong n t cap) A C Z) draw κ)
      (Computational.sampled (exec (fMultiHComWord n cap).toProtocol S C Z) draw κ) ≤
      ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (h z).trans (multiHComErr_le_global n cap C κ)

/-- Intermediate step of `#1212` (no broadcast stand-in; retains `C.Nonempty`-gated synchronous
abort `MultiHComHybridWordState.setAbortAll` and local ideal `DolevStrong.fMultiSyncSigWord` plus
pairwise `fHCom2Word (multiHComPairCap n cap)` hybrids; pull-based word-port model, not ITM UC
[Canetti2020], and neither `Computational.Realizes` nor `Computational.BoundedEmulation`; `#1212`
remains open): for every `n : ℕ` (including `n = 0`), threshold `t : ℕ`, capacity schedule `cap`,
adversary `A`, static corruption set `C` with `C.card ≤ t ∨ C = Finset.univ`, environment `Z`,
security parameter `κ`, and auxiliary input `z`, `multiHComWordProtocolOfDolevStrong n t cap` under
`A` is within `multiHComErr n cap C κ` of `(fMultiHComWord n cap).toProtocol` under
`compSim (multiHComWordSimOfDolevStrong n t cap) A`. No runtime or hardness premise is needed. -/
theorem advantage_multiHComWordOfDolevStrong_compSim_le {n : ℕ} (t : ℕ) (cap : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R)
    {C : Finset (Fin n)} (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol A
      (compSim (multiHComWordSimOfDolevStrong n t cap) A) C Z κ z ≤ multiHComErr n cap C κ := by
  rw [advantage_compSim]
  exact advantage_multiHComWordOfDolevStrong_dummy_le t cap hC (absorbAdversary C A Z) κ z

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: no broadcast stand-in, but retains
`C.Nonempty`-gated synchronous abort `MultiHComHybridWordState.setAbortAll` over local ideal
`DolevStrong.fMultiSyncSigWord` and pairwise `fHCom2Word (multiHComPairCap n cap)` hybrids for
fixed `(n, t)` with `n ≥ 1` and `C.card ≤ t ∨ C = Finset.univ`, restricts general adversaries to
`SteadyAdversaryAdmissible` `#5293`, and leaves `multiHComTarget` uncapped without
`Computational.ExecCap` `#10521`; `#1212` remains open): `Computational.RuntimeBudget`-indexed
`Computational.ConcreteWitness` pairing an eligible adversary `A` with
`compSim (multiHComWordSimOfDolevStrong n t cap) A` for `multiHComWordProtocolOfDolevStrong n t cap`
targeting `(fMultiHComWord n cap).toProtocol`, with identity budget map and global statistical error
`((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`. Only `ComputableInPolyTime cap encUnary encNat`
is assumed (`cap` need not be polynomially bounded). -/
theorem multiHComWordOfDolevStrong_concreteWitness_of_syncAbort_of_card_le (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R}
    (hA : (multiHComOfDolevStrongThresholdSource n t control).Eligible control A) :
    Computational.ConcreteWitness
      (multiHComOfDolevStrongThresholdRuntimeSource n t control) (multiHComRuntimeTarget n control)
      (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol A
      (compSim (multiHComWordSimOfDolevStrong n t cap) A) (fun _ b => b)
      (fun κ _ => ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) where
  eligible := ⟨isPPT_compSim_multiHComWordSimOfDolevStrong n t hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := ⟨trivial, h.2⟩
  bound κ _ C Z draw h :=
    sampled_advantage_le_global t cap C Z draw κ
      (advantage_multiHComWordOfDolevStrong_compSim_le t cap A h.1 Z κ)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: no broadcast stand-in, but retains
`C.Nonempty`-gated synchronous abort `MultiHComHybridWordState.setAbortAll` over local ideal
`DolevStrong.fMultiSyncSigWord` and pairwise `fHCom2Word (multiHComPairCap n cap)` hybrids for
fixed `(n, t)` with `n ≥ 1` and `C.card ≤ t ∨ C = Finset.univ`, restricts general adversaries to
`SteadyAdversaryAdmissible` `#5293`, and leaves `multiHComTarget` uncapped without
`Computational.ExecCap` `#10521`; `#1212` remains open): `Computational.RuntimeBudget`-indexed
`Computational.ConcreteEmulates` step for `multiHComWordProtocolOfDolevStrong n t cap` targeting
`(fMultiHComWord n cap).toProtocol` over any control port `control`, with identity budget map and
global statistical error `((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`. `cap` need not be
polynomially bounded. -/
theorem multiHComWordOfDolevStrong_concreteEmulates_of_syncAbort_of_card_le (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (multiHComOfDolevStrongThresholdRuntimeSource n t control) (multiHComRuntimeTarget n control)
      (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol (fun _ b => b)
      (fun κ _ => ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  fun _ hA => ⟨compSim (multiHComWordSimOfDolevStrong n t cap) _,
    multiHComWordOfDolevStrong_concreteWitness_of_syncAbort_of_card_le n t hcap control hA⟩

/-! ### Asymptotic emulation steps -/

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: no broadcast stand-in, but retains
`C.Nonempty`-gated synchronous abort `MultiHComHybridWordState.setAbortAll` over local ideal
`DolevStrong.fMultiSyncSigWord` and pairwise `fHCom2Word (multiHComPairCap n cap)` hybrids for
fixed `(n, t)` with `n ≥ 1` and `C.card ≤ t ∨ C = Finset.univ`, and leaves `multiHComTarget`
uncapped without `Computational.ExecCap` `#10521`; uniform strict-PPT auxiliary-input samplers;
`#1212` remains open): asymptotic uniform strict-PPT `Computational.Witness` pairing
`dummyAdversary` directly with `multiHComWordSimOfDolevStrong n t cap` over
`multiHComOfDolevStrongRealNetPort n`. No `SteadyAdversaryAdmissible` premise is required. -/
theorem multiHComWordOfDolevStrongDummyWitness_of_syncAbort_of_card_le (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness (multiHComPartyPort n) (multiHComOfDolevStrongRealNetPort n)
      (multiHComOfDolevStrongThresholdSource n t (multiHComOfDolevStrongRealNetPort n))
      (multiHComTarget n (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n))
      (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComOfDolevStrongRealQ n) (MultiHComOfDolevStrongRealR n))
      (multiHComWordSimOfDolevStrong n t cap) where
  eligible := ⟨multiHComWordSimOfDolevStrong_isPPT n t hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z hZ draw _ := negligible_of_le (negligible_multiHCom_global_err n hcapPoly) fun κ =>
    sampled_advantage_le_global t cap C Z draw κ
      (advantage_multiHComWordOfDolevStrong_dummy_le t cap hZ.2 Z κ)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: no broadcast stand-in, but retains
`C.Nonempty`-gated synchronous abort `MultiHComHybridWordState.setAbortAll` over local ideal
`DolevStrong.fMultiSyncSigWord` and pairwise `fHCom2Word (multiHComPairCap n cap)` hybrids for
fixed `(n, t)` with `n ≥ 1` and `C.card ≤ t ∨ C = Finset.univ`, restricts general adversaries to
`SteadyAdversaryAdmissible` `#5293`, and leaves `multiHComTarget` uncapped without
`Computational.ExecCap` `#10521`; uniform strict-PPT auxiliary-input samplers; `#1212` remains
open): asymptotic uniform strict-PPT `Computational.Witness` pairing any
`multiHComOfDolevStrongThresholdSource`-eligible adversary `A` with
`compSim (multiHComWordSimOfDolevStrong n t cap) A` over any control port `control`. -/
theorem multiHComWordOfDolevStrongWitness_of_syncAbort_of_card_le (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComOfDolevStrongCompNetQ n) (MultiHComOfDolevStrongCompNetR n) Q R}
    (hA : (multiHComOfDolevStrongThresholdSource n t control).Eligible control A) :
    Computational.Witness (multiHComPartyPort n) control
      (multiHComOfDolevStrongThresholdSource n t control) (multiHComTarget n Q R)
      (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol
      A (compSim (multiHComWordSimOfDolevStrong n t cap) A) :=
  (multiHComWordOfDolevStrong_concreteWitness_of_syncAbort_of_card_le n t hcap control
    hA).toWitness_runtime (.const 0) fun _ _ => negligible_multiHCom_global_err n hcapPoly

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: no broadcast stand-in, but retains
`C.Nonempty`-gated synchronous abort `MultiHComHybridWordState.setAbortAll` over local ideal
`DolevStrong.fMultiSyncSigWord` and pairwise `fHCom2Word (multiHComPairCap n cap)` hybrids for
fixed `(n, t)` with `n ≥ 1` and `C.card ≤ t ∨ C = Finset.univ`, restricts general adversaries to
`SteadyAdversaryAdmissible` `#5293`, and leaves `multiHComTarget` uncapped without
`Computational.ExecCap` `#10521`; uniform strict-PPT auxiliary-input samplers; `#1212` remains
open): asymptotic uniform strict-PPT `Computational.EmulatesOn` step for
`multiHComWordProtocolOfDolevStrong n t cap` targeting `(fMultiHComWord n cap).toProtocol` over
`multiHComOfDolevStrongThresholdSource n t control` and `multiHComTarget n Q R`, for every fixed
`n ≥ 1`, `t : ℕ`, and every polynomially bounded, polynomial-time computable (`encUnary` to binary
`encNat`) `cap`, with no computational hardness assumption. -/
theorem multiHComWordOfDolevStrong_emulatesOn_fMultiHComWord_admissible_of_syncAbort_of_card_le
    (n t : ℕ) [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComOfDolevStrongThresholdSource n t control) (multiHComTarget n Q R)
      (multiHComWordProtocolOfDolevStrong n t cap) (fMultiHComWord n cap).toProtocol :=
  (multiHComWordOfDolevStrong_concreteEmulates_of_syncAbort_of_card_le n t hcap
    control).toEmulatesOn_runtime (.const 0) fun _ _ => negligible_multiHCom_global_err n hcapPoly

end Cslib.Crypto.Protocols.UC

end
