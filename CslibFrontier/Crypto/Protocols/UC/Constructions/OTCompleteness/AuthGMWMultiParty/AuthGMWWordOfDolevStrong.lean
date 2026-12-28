/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordSim
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Relay
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordRealize
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.HetTwoSlot
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition

/-!
# Strict-PPT `n`-Party Authenticated GMW over Dolev–Strong Broadcast

Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, a point-to-point-channel realization, and interactive Turing
machine UC [Canetti2020]: `authGMWHybridWordOfBC` still retains the monolithic synchronous
`AuthGMWNetQ.finalizeWire` barrier — including direct `i ∈ C` branching and implicit relay of the
input owner's `mpGMWPairLinIn` check — and the `Finset.Nonempty`-gated synchronous
`AuthGMWNetQ.abort` barrier, keeps local ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`,
and pairwise `fHComMulWord` hybrids for fixed `(n, t)` with `C.card ≤ t ∨ C = Finset.univ`,
restricts general adversaries to `SteadyAdversaryAdmissible` (`#5293`), and targets the uncapped
profile `authGMWWordTarget` without `Computational.ExecCap` (`#10521`); `#1212`, `#5293`, and
`#10521` remain open).

This module replaces slot `0` (the explicit ideal broadcast functionality `fMultiBCWord`) of
`authGMWWordProtocolOfBC n cap` with the multi-session, multi-sender, bounded-payload
Dolev–Strong broadcast protocol
`DolevStrong.multiDSWordProtocol n t (authGMWBCCap n cap) multiBCBitMsgCap`, leaving
`authGMWSubFamilyWord n cap` on the remaining slots: `fMultiHComWord n (authGMWMultiCap n cap)` at
slot `1` and the `pairCount n` pairwise-embedded `fHComMulWord (authGMWPairCap cap)` sessions at
slots `e + 2`. No ideal broadcast functionality and no shared broadcast transcript
(`AuthGMWWordState.HybridState.pub`) remains. By
`eval_exec_authGMWWordProtocolOfDolevStrong_eq_compose`, slot `0` is execution-equal to
`compose (DolevStrong.multiDSHybrid ...) (DolevStrong.fMultiSyncSigWord n (t + 1) ...).toProtocol`,
so the only remaining ideal functionalities are local `DolevStrong.fMultiSyncSigWord` (the
multi-session, bounded-payload counterpart of `fSyncSigWord`), `fMultiHComWord`, and pairwise
`fHComMulWord`.

The slot simulator `authGMWWordSlotSimOfDolevStrong n t cap` lifts `DolevStrong.multiDSWordSim`
into slot `0` via `singleSlotSim`, and `authGMWWordSimOfDolevStrong n t cap` runs it on top of
`authGMWSimWordOfBC n cap` via `compSim`. Both are straight-line and fixed before the corruption
set, the environment, and the auxiliary-input sampler. Because `multiBCBitMsgCap` is the constant
`1`, `DolevStrong.steadyAdversaryAdmissible_multiDSWordSim` applies without
`PolynomiallyBounded cap`, making `authGMWWordSimOfDolevStrong n t cap` both uniform strict PPT (via
`isPPT_compSim_singleSlotSim_authGMWSimWordOfBC`) and `SteadyAdversaryAdmissible` (so outer
protocols calling `fAuthGMWWord` can compose with it). For every static corruption set with
`C.card ≤ t ∨ C = Finset.univ`, `advantage_composeHetFamily_singleSlot_le` and
`DolevStrong.eval_exec_multiDSWordProtocol_eq_ideal` yield exact zero-error execution equality with
`authGMWWordProtocolOfBC n cap` (`eval_exec_authGMWWordProtocolOfDolevStrong_eq_ofBC`), so
`advantage_authGMWWordOfBC_compSim_le` carries over with the unchanged pointwise statistical error
`cap κ * (C.card * (n - C.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)` and global bound
`authGMWWordErr n cap κ` (with `negligible_authGMWWordErr`).

## Model boundary

Every result is an intermediate step toward `#1212` (not a registered textbook endpoint and not an
unqualified UC realization) in this library's constant-party, single-session, static-corruption,
pull-based, monolithic-state, uniform strict-PPT word-port UC model, with zero computational
hardness assumptions. Neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor
equivalence with interactive Turing machine UC [Canetti2020] is proved. The
`_of_syncBarrier_of_card_le` suffix marks both the retained synchronous barriers (stronger than
abort alone) and the corruption-threshold restriction.

* **No broadcast stand-in; synchronous barriers remain (`#1212`).** Neither
  `AuthGMWWordState.HybridState.pub` nor `fMultiBCWord` remains: all three one-bit broadcast message
  kinds (`AuthGMWBCKey.syncChallenge`, `AuthGMWBCKey.syncResponse`, `AuthGMWBCKey.openReady`) travel
  through `DolevStrong.multiDSWordProtocol` in slot `0`. However, `AuthGMWNetQ.finalizeWire` still
  checks all honest parties in one activation (branching directly on `i ∈ C` and implicitly relaying
  the input owner's `mpGMWPairLinIn` check) and updates every honest party's `ready` flag via
  `AuthGMWWordState.HybridState.setReadyAll`. `AuthGMWNetQ.abort` remains a `Finset.Nonempty`-gated
  synchronous abort across all honest parties via `AuthGMWWordState.HybridState.setAbortAll` (a
  no-op when `C = ∅`), not derived from Dolev–Strong broadcast.
* **Remaining ideal hybrids (`#1212`).** Slot `0` runs the paired-state
  `DolevStrong.multiDSWordProtocol`, execution-equal to `DolevStrong.multiDSHybrid` composed with
  the local (simulator-emulated, non-global) ideal
  `DolevStrong.fMultiSyncSigWord n (t + 1) (authGMWBCCap n cap) multiBCBitMsgCap` (`t + 1`
  synchronous rounds per broadcast session, payload bit-length cap `1`, multiplexing
  `SyncSigWordState` of `fSyncSigWord` by `MultiBCSid n`). Slot `1` remains local ideal
  `fMultiHComWord n (authGMWMultiCap n cap)` (whose abort is `Finset.Nonempty`-gated), and slots
  `e + 2` remain local ideal pairwise-embedded `fHComMulWord (authGMWPairCap cap)` sessions.
  Realizing `DolevStrong.fMultiSyncSigWord` from cryptographic signatures and PKI, realizing
  `fMultiHComWord` without ideal multi-party commitment, and realizing pairwise `fHComMulWord` from
  bit OT are outside this module.
* **Fixed `(n, t)`, threshold, and padding constant.** `n` and `t` are fixed constants, not
  functions of `κ`. Simulation holds whenever `C.card ≤ t ∨ C = Finset.univ`, matching
  `DolevStrong.multiDSWordThresholdSource` (for `n ≥ 1` at `t = n - 1`, `n` rounds,
  `DolevStrong.card_le_pred_or_eq_univ` covers every `C : Finset (Fin n)`). Inheriting
  `DolevStrong.dsGrowthConst n t` (because `DolevStrong.dsHybrid` omits the two-value relay cap and
  per-round deduplication of [DolevStrong1983], §4, Theorem 3), the implicit strict-PPT constants
  are exponential in `n * (t + 2)`; strict PPT holds in `κ`, `replyBound`, request length, and state
  length for each fixed `(n, t)`, and Theorem 3's `O(n²)` communication bound is not claimed.
* **Single-party boundary (`n = 1`).** At `n = 1` (`pairCount 1 = 0`), only slots `0` and `1`
  exist; `authGMWSimWordOfBC 1 cap` uses `AuthGMWBCRelay.peekSim` and `AuthGMWBCRelay.relayOne`
  (reading `AuthGMWBackQ.queryWire` and `AuthGMWBackQ.queryOpen` from `fAuthGMWWord 1 cap`), every
  `C : Finset (Fin 1)` satisfies `C.card ≤ t ∨ C = Finset.univ` for all `t : ℕ`, and the statistical
  error vanishes identically (`authGMWWordErr 1 cap κ = 0`).
* **Adversary class (`#5293`).** `authGMWOfDolevStrongThresholdSource` restricts general adversaries
  to `SteadyAdversaryAdmissible`;
  `authGMWWordOfDolevStrongDummyWitness_of_syncBarrier_of_card_le` pairs `dummyAdversary` directly
  with `authGMWWordSimOfDolevStrong n t cap` without a `SteadyAdversaryAdmissible` premise.
  Strict-PPT environments carry no restriction beyond `C.card ≤ t ∨ C = Finset.univ`.
* **Uncapped target (`#10521`).** `authGMWWordTarget` and `authGMWWordRuntimeTarget` (reused from
  `AuthGMWWordRealize`) impose no `Computational.ExecCap` on the untruncated ideal execution;
  `authGMWOfDolevStrongThresholdRuntimeSource` uses reply-cap floor `0` and bounds only `(Z, draw)`.
  No global `Machine.IsReplyBounded` bound is claimed.
* **Party count, capacity, error, and auxiliary input.** The execution equalities and
  `advantage_authGMWWordOfDolevStrong_compSim_le` hold for every `n : ℕ` (including `n = 0` and
  `n = 1`), `t : ℕ`, arbitrary `cap : ℕ → ℕ`, every (possibly unbounded) `A` and `Z`, and every
  `z : List Bool`, with pointwise error
  `cap κ * (C.card * (n - C.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)` (vanishing when `C = ∅` or
  `C = Finset.univ`, hence for all `n ≤ 1`). Ports, profiles, strict-PPT certificates, and emulation
  theorems require `[NeZero n]` (at `n = 0`, the party port and `AuthGMWOfDolevStrongSubBackQ 0 0`
  are empty, so no total `WordPort` exists). Strict-PPT certificates and emulation theorems require
  `ComputableInPolyTime cap encUnary encNat` (unary `κ` to binary `encNat`). Concrete theorems need
  no `PolynomiallyBounded cap` (so `cap κ = 2 ^ κ` is admitted, though the resulting bound exceeds
  `1` for `n ≥ 2`) and use the `C`-independent global bound `authGMWWordErr n cap κ`
  (`corruptErr_le_authGMWWordErr`). Asymptotic theorems add `PolynomiallyBounded cap` (reusing
  `negligible_authGMWWordErr`) and quantify over uniform strict-PPT auxiliary-input samplers rather
  than non-uniform advice.
* **Computability and endpoint efficiency.** `authGMWOfDolevStrongSubBackPort`,
  `authGMWOfDolevStrongSubNetPort`, `authGMWOfDolevStrongSubFamily`,
  `authGMWWordProtocolOfDolevStrong`, `authGMWWordSlotSimOfDolevStrong`, and
  `authGMWWordSimOfDolevStrong` are computable; `authGMWOfDolevStrongCompNetPort`,
  `authGMWOfDolevStrongRealNetPort`, `authGMWOfDolevStrongThresholdSource`, and
  `authGMWOfDolevStrongThresholdRuntimeSource` are `noncomputable` (inheriting from
  `WordPort.hetMultiNet`). Both endpoints are certified uniform strict PPT under
  `ComputableInPolyTime cap encUnary encNat` (`authGMWWordProtocolOfDolevStrong_isPPT` and
  `fAuthGMWWord_isPPT`).

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `AuthGMWOfDolevStrongSubBackQ`, `AuthGMWOfDolevStrongSubBackR`,
  `AuthGMWOfDolevStrongCompNetQ`, `AuthGMWOfDolevStrongCompNetR`,
  `AuthGMWOfDolevStrongRealQ`, `AuthGMWOfDolevStrongRealR`: slot, composed, and statically routed
  network wire types.
* `authGMWOfDolevStrongSubBackPort`, `authGMWOfDolevStrongSubNetPort`,
  `authGMWOfDolevStrongCompNetPort`, `authGMWOfDolevStrongRealNetPort`: certified binary word ports
  (`n ≥ 1`).
* `authGMWOfDolevStrongSubFamily`, `authGMWWordProtocolOfDolevStrong`: subroutine family and
  composed `n`-party protocol.
* `authGMWWordSlotSimOfDolevStrong`, `authGMWWordSimOfDolevStrong`: slot-`0` simulator against
  `authGMWWordProtocolOfBC` and full straight-line simulator against `fAuthGMWWord`.
* `authGMWOfDolevStrongThresholdSource`, `authGMWOfDolevStrongThresholdRuntimeSource`: asymptotic
  and `Computational.RuntimeBudget`-indexed threshold-`t` source profiles over
  `authGMWOfDolevStrongRealNetPort n`.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `authGMWWordProtocolOfDolevStrong_isPPT`,
  `steadyAdversaryAdmissible_authGMWWordSimOfDolevStrong`,
  `authGMWWordSimOfDolevStrong_isPPT`, `isPPT_compSim_authGMWWordSimOfDolevStrong`: uniform
  strict-PPT and `SteadyAdversaryAdmissible` certificates.
* `authGMWOfDolevStrongThresholdSource_eligible_dummy`: `dummyAdversary` eligibility.
* `eval_exec_authGMWWordProtocolOfDolevStrong_eq_compose`: exact execution equality expanding slot
  `0` into `DolevStrong.multiDSHybrid` composed with `DolevStrong.fMultiSyncSigWord`.
* `eval_exec_authGMWWordProtocolOfDolevStrong_eq_ofBC`: exact zero-error execution equality against
  `authGMWWordProtocolOfBC` via `authGMWWordSlotSimOfDolevStrong` when
  `C.card ≤ t ∨ C = Finset.univ`.
* `advantage_authGMWWordOfDolevStrong_compSim_le`: pointwise distinguishing advantage at most
  `cap κ * (C.card * (n - C.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)` when `C.card ≤ t ∨ C = Finset.univ`.
* `authGMWWordOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le`,
  `authGMWWordOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le`:
  `Computational.RuntimeBudget`-indexed concrete witness and emulation step with error
  `authGMWWordErr n cap κ`.
* `authGMWWordOfDolevStrongDummyWitness_of_syncBarrier_of_card_le`,
  `authGMWWordOfDolevStrongWitness_of_syncBarrier_of_card_le`,
  `authGMWWordOfDolevStrong_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier_of_card_le`:
  asymptotic uniform strict-PPT `Computational.Witness` and `Computational.EmulatesOn` steps.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22): UC
  emulation and composition in the hybrid model, adapted here to this library's static-corruption
  pull-based word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3–7.5.4 (pp. 708–728) treat malicious multi-party security
  with abort via the GMW zero-knowledge compiler (this construction instead authenticates shares via
  committed homomorphic correlations).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Wire types, word ports, composed protocol, and simulators -/

/-- Backdoor query types of the subroutine slots of `authGMWWordProtocolOfDolevStrong`:
`DolevStrong.MultiDSFullNetQ n` at slot `0`, and `AuthGMWSubBackQ n` (`MultiHComBackdoor n` at
slot `1` and `HComMulBackdoor` at slots `e + 2`) on the tail. -/
abbrev AuthGMWOfDolevStrongSubBackQ (n : ℕ) : Fin (pairCount n + 2) → Type :=
  Fin.cases (MultiDSFullNetQ n) (AuthGMWSubBackQ n)

/-- Backdoor reply types of the subroutine slots of `authGMWWordProtocolOfDolevStrong`:
`DolevStrong.DSFullNetR n (List Bool)` at slot `0`, and `AuthGMWSubBackR n`
(`Option (MultiHComOutput n)` at slot `1` and `HComMulBackR` at slots `e + 2`) on the tail. -/
abbrev AuthGMWOfDolevStrongSubBackR (n : ℕ) : Fin (pairCount n + 2) → Type :=
  Fin.cases (DSFullNetR n (List Bool)) (AuthGMWSubBackR n)

/-- Unrouted composed network query type of `authGMWWordProtocolOfDolevStrong n t cap`. -/
abbrev AuthGMWOfDolevStrongCompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 2) (AuthGMWBCNetQ n) fun j =>
    RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfDolevStrongSubBackQ n j)

/-- Unrouted composed network reply type of `authGMWWordProtocolOfDolevStrong n t cap`. -/
abbrev AuthGMWOfDolevStrongCompNetR (n : ℕ) : Type :=
  AuthGMWNetR ⊕ ((j : Fin (pairCount n + 2)) ×
    RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWOfDolevStrongSubBackR n j))

/-- Statically routed real-network query type of `authGMWWordProtocolOfDolevStrong n t cap`. -/
abbrev AuthGMWOfDolevStrongRealQ (n : ℕ) : Type :=
  RoutedNetQ n (AuthGMWInput n) (AuthGMWOfDolevStrongCompNetQ n)

/-- Statically routed real-network reply type of `authGMWWordProtocolOfDolevStrong n t cap`. -/
abbrev AuthGMWOfDolevStrongRealR (n : ℕ) : Type :=
  RoutedNetR AuthGMWOutput (AuthGMWOfDolevStrongCompNetR n)

/-- Backdoor word ports of the subroutine slots (`n ≥ 1`): `DolevStrong.multiDSFullNetPort n` at
slot `0`, and `authGMWSubBackPort n` (`multiHComBackPort n` at slot `1` and `hcomMulBackPort` at
slots `e + 2`) on the tail. -/
@[expose] def authGMWOfDolevStrongSubBackPort (n : ℕ) [NeZero n] :
    (j : Fin (pairCount n + 2)) →
      WordPort (AuthGMWOfDolevStrongSubBackQ n j) (AuthGMWOfDolevStrongSubBackR n j) :=
  singleSlotPort (multiDSFullNetPort n) (authGMWSubBackPort n)

/-- Statically routed network word ports of the subroutine slots (`n ≥ 1`). -/
abbrev authGMWOfDolevStrongSubNetPort (n : ℕ) [NeZero n] (j : Fin (pairCount n + 2)) :
    WordPort (RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfDolevStrongSubBackQ n j))
      (RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWOfDolevStrongSubBackR n j)) :=
  WordPort.sum (authGMWBCSubPartyPort n j) (authGMWOfDolevStrongSubBackPort n j)

/-- Word port of the unrouted composed network of `authGMWWordProtocolOfDolevStrong n t cap`
(`n ≥ 1`). -/
@[expose] noncomputable def authGMWOfDolevStrongCompNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) :=
  (authGMWBCNetPort n).hetMultiNet (authGMWOfDolevStrongSubNetPort n)

/-- Word port of the statically routed real network of `authGMWWordProtocolOfDolevStrong n t cap`
(`n ≥ 1`). -/
noncomputable abbrev authGMWOfDolevStrongRealNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWOfDolevStrongRealQ n) (AuthGMWOfDolevStrongRealR n) :=
  WordPort.sum (authGMWPartyPort n) (authGMWOfDolevStrongCompNetPort n)

/-- Subroutine family replacing slot `0` of `authGMWBCSubFamily n cap` with
`DolevStrong.multiDSWordProtocol n t (authGMWBCCap n cap) multiBCBitMsgCap` while retaining
`authGMWSubFamilyWord n cap` (`fMultiHComWord` at slot `1` and pairwise-embedded `fHComMulWord` at
slots `e + 2`) on the tail. -/
@[expose] def authGMWOfDolevStrongSubFamily (n t : ℕ) (cap : ℕ → ℕ) :
    (j : Fin (pairCount n + 2)) →
      Protocol n (AuthGMWBCSubIn n j) (AuthGMWBCSubOut n j)
        (AuthGMWOfDolevStrongSubBackQ n j) (AuthGMWOfDolevStrongSubBackR n j) :=
  singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
    (multiDSWordProtocol n t (authGMWBCCap n cap) multiBCBitMsgCap)
    (authGMWSubFamilyWord n cap)

/-- Library construction (intermediate step of `#1212`): `authGMWHybridWordOfBC n cap` composed
with `DolevStrong.multiDSWordProtocol` in slot `0` (execution-equal to `DolevStrong.multiDSHybrid`
over local ideal `DolevStrong.fMultiSyncSigWord`), local ideal `fMultiHComWord` in slot `1`, and
pairwise-embedded local ideal `fHComMulWord` sessions in slots `e + 2`. No ideal broadcast
functionality or shared broadcast transcript remains; the monolithic synchronous
`AuthGMWNetQ.finalizeWire` barrier (with direct `i ∈ C` branching and implicit input-owner
`mpGMWPairLinIn` relay) and the `Finset.Nonempty`-gated synchronous `AuthGMWNetQ.abort` barrier
(no-op when `C = ∅`) remain. -/
@[expose] def authGMWWordProtocolOfDolevStrong (n t : ℕ) (cap : ℕ → ℕ) :
    Protocol n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) :=
  composeHetFamily (authGMWHybridWordOfBC n cap) (authGMWOfDolevStrongSubFamily n t cap)

/-- Single-slot straight-line simulator lifting
`DolevStrong.multiDSWordSim n t (authGMWBCCap n cap) multiBCBitMsgCap` onto slot `0`, translating
`authGMWWordProtocolOfDolevStrong n t cap` to `authGMWWordProtocolOfBC n cap`. -/
@[expose] def authGMWWordSlotSimOfDolevStrong (n t : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n)
      (AuthGMWOfDolevStrongRealQ n) (AuthGMWOfDolevStrongRealR n) :=
  singleSlotSim (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
    (TailNQ := AuthGMWSubBackQ n) (TailNR := AuthGMWSubBackR n)
    (AuthGMWInput n) AuthGMWOutput (AuthGMWBCNetQ n) AuthGMWNetR
    (multiDSWordSim n t (authGMWBCCap n cap) multiBCBitMsgCap)

/-- Library construction (intermediate step of `#1212`): straight-line dummy-adversary simulator for
`authGMWWordProtocolOfDolevStrong n t cap` against `(fAuthGMWWord n cap).toProtocol`, fixed before
the corruption set, environment, and auxiliary-input sampler. Runs
`authGMWWordSlotSimOfDolevStrong n t cap` on top of `authGMWSimWordOfBC n cap` (which uses
`AuthGMWBCRelay.peekSim` and `AuthGMWBCRelay.relayOne` at `n = 1`). -/
@[expose] def authGMWWordSimOfDolevStrong (n t : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n)
      (AuthGMWOfDolevStrongRealQ n) (AuthGMWOfDolevStrongRealR n) :=
  compSim (authGMWSimWordOfBC n cap) (authGMWWordSlotSimOfDolevStrong n t cap)

/-! ### Uniform strict-PPT and steadiness certificates -/

private theorem steadyAdversaryAdmissible_dsSlot (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible (multiBCNetPort n) (multiDSRoutedNetPort n)
      (multiDSWordSim n t (authGMWBCCap n cap) multiBCBitMsgCap) :=
  steadyAdversaryAdmissible_multiDSWordSim n t (computable_authGMWBCCap n hcap)
    (msgCap := multiBCBitMsgCap) (.const 1) (.const 1)

/-- For every fixed `n ≥ 1`, `t : ℕ`, and `cap` computable in polynomial time from unary `κ` to
binary `encNat`, `authGMWWordProtocolOfDolevStrong n t cap` is uniform strict PPT (implicit constant
exponential in `n * (t + 2)`, inherited from `DolevStrong.dsGrowthConst`; no
`PolynomiallyBounded cap` needed; word-port model, not ITM UC [Canetti2020]). -/
theorem authGMWWordProtocolOfDolevStrong_isPPT (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMWWordProtocolOfDolevStrong n t cap).IsPPT
      (authGMWPartyPort n) (authGMWOfDolevStrongCompNetPort n) :=
  composeHetFamily_isPPT_of_steady
    (Fin.cases (WordPort.computable_partyIndex (multiBCInputPort n))
      (Fin.cases (WordPort.computable_partyIndex (multiHComIn n)) fun _ =>
        WordPort.computable_partyIndex hcomMulIn))
    (authGMWHybridWordOfBCCert n hcap)
    (authGMWHybridWordOfBCCert_growth_replyBound n hcap)
    (authGMWHybridWordOfBCBudget n cap)
    (computable_authGMWHybridWordOfBCBudget n hcap)
    (isCostBounded_authGMWHybridWordOfBC cap)
    (Fin.cases
      (multiDSWordProtocol_isPPT n t (computable_authGMWBCCap n hcap)
        (msgCap := multiBCBitMsgCap) (.const 1))
      fun j => authGMWBCSubFamily_isPPT n hcap j.succ)

/-- `authGMWWordSimOfDolevStrong n t cap` is `SteadyAdversaryAdmissible` for every fixed `n ≥ 1`
(including `n = 1`), `t : ℕ`, and `cap` computable in polynomial time from unary `κ` to binary
`encNat`, so an outer protocol calling `fAuthGMWWord n cap` can compose its simulator with it via
`compSim` (`#1212`, `#5293`). -/
theorem steadyAdversaryAdmissible_authGMWWordSimOfDolevStrong (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible (authGMWIdealNetPort n) (authGMWOfDolevStrongRealNetPort n)
      (authGMWWordSimOfDolevStrong n t cap) :=
  (SteadyAdversaryAdmissible.singleSlotSim (authGMWPartyPort n) (authGMWBCNetPort n)
    (authGMWBCSubPartyPort n) (multiDSFullNetPort n) (multiBCBackPort n)
    (authGMWSubBackPort n) (steadyAdversaryAdmissible_dsSlot n t hcap)).compSim
    (steadyAdversaryAdmissible_authGMWSimWordOfBC n hcap)

/-- `authGMWWordSimOfDolevStrong n t cap` is uniform strict PPT for every fixed `n ≥ 1` (including
`n = 1`), `t : ℕ`, and `cap` computable in polynomial time from unary `κ` to binary `encNat`
(implicit constant exponential in `n * (t + 2)`, inherited from `DolevStrong.dsGrowthConst`; no
`PolynomiallyBounded cap` needed; word-port model, not ITM UC [Canetti2020]). -/
theorem authGMWWordSimOfDolevStrong_isPPT (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMWWordSimOfDolevStrong n t cap).IsPPT
      (authGMWIdealNetPort n) (authGMWOfDolevStrongRealNetPort n) :=
  isPPT_compSim_singleSlotSim_authGMWSimWordOfBC n hcap (multiDSFullNetPort n)
    (steadyAdversaryAdmissible_dsSlot n t hcap)

/-- Composing `authGMWWordSimOfDolevStrong n t cap` with any `SteadyAdversaryAdmissible` real-world
adversary yields a uniform strict-PPT ideal-world adversary against `fAuthGMWWord n cap` (fixed
`(n, t)` with `n ≥ 1`; `#5293`). -/
theorem isPPT_compSim_authGMWWordSimOfDolevStrong (n t : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) Q R}
    (hA : SteadyAdversaryAdmissible (authGMWOfDolevStrongRealNetPort n) control A) :
    (compSim (authGMWWordSimOfDolevStrong n t cap) A).IsPPT (authGMWIdealNetPort n) control :=
  hA.isPPT_compSim (authGMWWordSimOfDolevStrong_isPPT n t hcap)

/-! ### Threshold source profiles -/

/-- Library construction (intermediate step of `#1212`): threshold-`t` real-world computational UC
profile over `authGMWOfDolevStrongRealNetPort n` for `authGMWWordProtocolOfDolevStrong n t cap`,
restricting adversaries to `SteadyAdversaryAdmissible` (`#5293`) and static corruption sets to
`C.card ≤ t ∨ C = Finset.univ` (matching `DolevStrong.multiDSWordThresholdSource`), with no extra
restriction on strict-PPT environments. -/
@[expose] noncomputable def authGMWOfDolevStrongThresholdSource (n t : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) Q R where
  network := authGMWOfDolevStrongRealNetPort n
  adversary A := SteadyAdversaryAdmissible (authGMWOfDolevStrongRealNetPort n) control A
  tester _ C _ := C.card ≤ t ∨ C = Finset.univ

/-- `Computational.RuntimeBudget`-indexed form of `authGMWOfDolevStrongThresholdSource` with
reply-cap floor `0` (`#1212`, `#5293`, `#10521`). -/
@[expose] noncomputable def authGMWOfDolevStrongThresholdRuntimeSource (n t : ℕ) [NeZero n]
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (authGMWPartyPort n) control
    (authGMWOfDolevStrongThresholdSource n t control) (fun _ => 0)

/-- The dummy adversary is eligible for `authGMWOfDolevStrongThresholdSource` over
`authGMWOfDolevStrongRealNetPort n`. -/
theorem authGMWOfDolevStrongThresholdSource_eligible_dummy (n t : ℕ) [NeZero n] :
    (authGMWOfDolevStrongThresholdSource n t (authGMWOfDolevStrongRealNetPort n)).Eligible
      (authGMWOfDolevStrongRealNetPort n)
      (dummyAdversary n (AuthGMWOfDolevStrongRealQ n) (AuthGMWOfDolevStrongRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (authGMWOfDolevStrongRealNetPort n),
    steadyAdversaryAdmissible_dummy n (authGMWOfDolevStrongRealNetPort n)⟩

/-! ### Exact execution equalities and concrete statistical simulation -/

/-- Exact execution-law equality expanding the paired-state `DolevStrong.multiDSWordProtocol` in
slot `0` of `authGMWWordProtocolOfDolevStrong n t cap` into `DolevStrong.multiDSHybrid` composed
with the local ideal `DolevStrong.fMultiSyncSigWord` hybrid, leaving only
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord` as ideal
subroutines. Holds for every `n` (including `n = 0` and `n = 1`), `t`, arbitrary `cap`, adversary
`A`, static corruption set `C`, environment `Z`, `κ`, and `z`. -/
theorem eval_exec_authGMWWordProtocolOfDolevStrong_eq_compose {n : ℕ} (t : ℕ) (cap : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (authGMWWordProtocolOfDolevStrong n t cap) A C Z κ z).eval =
      (exec (composeHetFamily (authGMWHybridWordOfBC n cap)
        (singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
          (compose (multiDSHybrid n t (authGMWBCCap n cap) multiBCBitMsgCap)
            (fMultiSyncSigWord n (t + 1) (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol)
          (authGMWSubFamilyWord n cap))) A C Z κ z).eval :=
  eval_exec_composeHetFamily_congr (authGMWHybridWordOfBC n cap)
    (Fin.cases
      (fun D => congrArg ProbComp.eval
        (exec_multiDSWordProtocol_eq_compose t (authGMWBCCap n cap) multiBCBitMsgCap
          (dummyAdversary n _ _) C D κ []))
      fun _ _ => rfl) A Z z

/-- Exact zero-error execution equality replacing slot `0` (`DolevStrong.multiDSWordProtocol`) of
`authGMWWordProtocolOfDolevStrong n t cap` with ideal `fMultiBCWord`
(`authGMWWordProtocolOfBC n cap`) under `authGMWWordSlotSimOfDolevStrong n t cap`, for every `n`
(including `n = 0` and `n = 1`), `t`, arbitrary `cap`, static corruption set `C` with
`C.card ≤ t ∨ C = Finset.univ`, (possibly unbounded) environment `Z`, `κ`, and `z` (word-port
model, not ITM UC [Canetti2020]; `#1212`). -/
theorem eval_exec_authGMWWordProtocolOfDolevStrong_eq_ofBC {n : ℕ} (t : ℕ) (cap : ℕ → ℕ)
    {C : Finset (Fin n)} (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongRealQ n) (AuthGMWOfDolevStrongRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (authGMWWordProtocolOfDolevStrong n t cap)
        (dummyAdversary n (AuthGMWOfDolevStrongRealQ n) (AuthGMWOfDolevStrongRealR n))
        C Z κ z).eval =
      (exec (authGMWWordProtocolOfBC n cap)
        (authGMWWordSlotSimOfDolevStrong n t cap) C Z κ z).eval := by
  refine Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp ?_)
  refine (advantage_composeHetFamily_singleSlot_le (authGMWHybridWordOfBC n cap)
    (multiDSWordProtocol n t (authGMWBCCap n cap) multiBCBitMsgCap)
    (fMultiBCWord n (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol
    (authGMWSubFamilyWord n cap)
    (multiDSWordSim n t (authGMWBCCap n cap) multiBCBitMsgCap) C Z κ z).trans_eq ?_
  exact Game.advantage_eq_zero_iff.mpr
    (eval_exec_multiDSWordProtocol_eq_ideal t (authGMWBCCap n cap) multiBCBitMsgCap C hC _ κ z)

private theorem advantage_authGMWWordOfDolevStrong_dummy_le {n : ℕ} (t : ℕ) (cap : ℕ → ℕ)
    {C : Finset (Fin n)} (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongRealQ n) (AuthGMWOfDolevStrongRealR n))
    (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfDolevStrong n t cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWOfDolevStrongRealQ n) (AuthGMWOfDolevStrongRealR n))
      (authGMWWordSimOfDolevStrong n t cap) C Z κ z ≤
      (cap κ : ℝ≥0) * ((C.card * (n - C.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  dsimp only [advantage]
  rw [eval_exec_authGMWWordProtocolOfDolevStrong_eq_ofBC t cap hC]
  exact advantage_authGMWWordOfBC_compSim_le n cap
    (authGMWWordSlotSimOfDolevStrong n t cap) C Z κ z

private theorem sampled_advantage_le_global {n : ℕ} (t : ℕ) (cap : ℕ → ℕ) {Q R : Type}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) Q R}
    {S : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n) Q R}
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (draw : Computational.Sampler) (κ : ℕ)
    (h : ∀ z, advantage (authGMWWordProtocolOfDolevStrong n t cap)
      (fAuthGMWWord n cap).toProtocol A S C Z κ z ≤
      (cap κ : ℝ≥0) * ((C.card * (n - C.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :
    Game.advantage
      (Computational.sampled (exec (authGMWWordProtocolOfDolevStrong n t cap) A C Z) draw κ)
      (Computational.sampled (exec (fAuthGMWWord n cap).toProtocol S C Z) draw κ) ≤
      authGMWWordErr n cap κ :=
  Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (h z).trans (corruptErr_le_authGMWWordErr cap C κ)

/-- Intermediate step of `#1212` (no broadcast stand-in; retains monolithic synchronous
`AuthGMWNetQ.finalizeWire` with direct `i ∈ C` branching and implicit input-owner `mpGMWPairLinIn`
relay, `Finset.Nonempty`-gated synchronous `AuthGMWNetQ.abort`, and local ideal
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord` hybrids; pull-based
word-port model, not ITM UC [Canetti2020], and neither `Computational.Realizes` nor
`Computational.BoundedEmulation`; `#1212` remains open): for every `n : ℕ` (including `n = 0` and
`n = 1`), threshold `t : ℕ`, arbitrary capacity schedule `cap`, adversary `A`, static corruption set
`C` with `C.card ≤ t ∨ C = Finset.univ`, environment `Z`, security parameter `κ`, and auxiliary
input `z`, `authGMWWordProtocolOfDolevStrong n t cap` under `A` is within
`cap κ * (C.card * (n - C.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)` of `(fAuthGMWWord n cap).toProtocol`
under `compSim (authGMWWordSimOfDolevStrong n t cap) A`. No runtime or hardness premise is
needed. -/
theorem advantage_authGMWWordOfDolevStrong_compSim_le {n : ℕ} (t : ℕ) (cap : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) Q R)
    {C : Finset (Fin n)} (hC : C.card ≤ t ∨ C = Finset.univ)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfDolevStrong n t cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWWordSimOfDolevStrong n t cap) A) C Z κ z ≤
      (cap κ : ℝ≥0) * ((C.card * (n - C.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [advantage_compSim]
  exact advantage_authGMWWordOfDolevStrong_dummy_le t cap hC (absorbAdversary C A Z) κ z

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: no broadcast stand-in, but retains
monolithic synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort`
barriers over local ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise
`fHComMulWord` hybrids for fixed `(n, t)` with `n ≥ 1` and `C.card ≤ t ∨ C = Finset.univ`, restricts
general adversaries to `SteadyAdversaryAdmissible` `#5293`, and leaves `authGMWWordTarget` uncapped
without `Computational.ExecCap` `#10521`; `#1212` remains open):
`Computational.RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing an eligible adversary
`A` with `compSim (authGMWWordSimOfDolevStrong n t cap) A` for
`authGMWWordProtocolOfDolevStrong n t cap` targeting `(fAuthGMWWord n cap).toProtocol`, with
identity budget map and global statistical error `authGMWWordErr n cap κ`. Only
`ComputableInPolyTime cap encUnary encNat` is assumed (`PolynomiallyBounded cap` is not
required). -/
theorem authGMWWordOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) Q R}
    (hA : (authGMWOfDolevStrongThresholdSource n t control).Eligible control A) :
    Computational.ConcreteWitness
      (authGMWOfDolevStrongThresholdRuntimeSource n t control) (authGMWWordRuntimeTarget n control)
      (authGMWWordProtocolOfDolevStrong n t cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWWordSimOfDolevStrong n t cap) A) (fun _ b => b)
      (fun κ _ => authGMWWordErr n cap κ) where
  eligible := ⟨isPPT_compSim_authGMWWordSimOfDolevStrong n t hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := ⟨trivial, h.2⟩
  bound κ _ C Z draw h :=
    sampled_advantage_le_global t cap C Z draw κ
      (advantage_authGMWWordOfDolevStrong_compSim_le t cap A h.1 Z κ)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: no broadcast stand-in, but retains
monolithic synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort`
barriers over local ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise
`fHComMulWord` hybrids for fixed `(n, t)` with `n ≥ 1` and `C.card ≤ t ∨ C = Finset.univ`, restricts
general adversaries to `SteadyAdversaryAdmissible` `#5293`, and leaves `authGMWWordTarget` uncapped
without `Computational.ExecCap` `#10521`; `#1212` remains open):
`Computational.RuntimeBudget`-indexed `Computational.ConcreteEmulates` step for
`authGMWWordProtocolOfDolevStrong n t cap` targeting `(fAuthGMWWord n cap).toProtocol` over any
control port `control`, with identity budget map and global statistical error
`authGMWWordErr n cap κ`. `PolynomiallyBounded cap` is not required. -/
theorem authGMWWordOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (authGMWOfDolevStrongThresholdRuntimeSource n t control) (authGMWWordRuntimeTarget n control)
      (authGMWWordProtocolOfDolevStrong n t cap) (fAuthGMWWord n cap).toProtocol (fun _ b => b)
      (fun κ _ => authGMWWordErr n cap κ) :=
  fun _ hA => ⟨compSim (authGMWWordSimOfDolevStrong n t cap) _,
    authGMWWordOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le n t hcap control hA⟩

/-! ### Asymptotic emulation steps -/

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: no broadcast stand-in, but retains
monolithic synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort`
barriers over local ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise
`fHComMulWord` hybrids for fixed `(n, t)` with `n ≥ 1` and `C.card ≤ t ∨ C = Finset.univ`, and
leaves `authGMWWordTarget` uncapped without `Computational.ExecCap` `#10521`; uniform strict-PPT
auxiliary-input samplers; `#1212` remains open): asymptotic uniform strict-PPT
`Computational.Witness` pairing `dummyAdversary` directly with
`authGMWWordSimOfDolevStrong n t cap` over `authGMWOfDolevStrongRealNetPort n`. No
`SteadyAdversaryAdmissible` premise is required. -/
theorem authGMWWordOfDolevStrongDummyWitness_of_syncBarrier_of_card_le (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) :
    Computational.Witness (authGMWPartyPort n) (authGMWOfDolevStrongRealNetPort n)
      (authGMWOfDolevStrongThresholdSource n t (authGMWOfDolevStrongRealNetPort n))
      (authGMWWordTarget n (AuthGMWOfDolevStrongRealQ n) (AuthGMWOfDolevStrongRealR n))
      (authGMWWordProtocolOfDolevStrong n t cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWOfDolevStrongRealQ n) (AuthGMWOfDolevStrongRealR n))
      (authGMWWordSimOfDolevStrong n t cap) where
  eligible := ⟨authGMWWordSimOfDolevStrong_isPPT n t hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z hZ draw _ := negligible_of_le (negligible_authGMWWordErr n hpoly) fun κ =>
    sampled_advantage_le_global t cap C Z draw κ
      (advantage_authGMWWordOfDolevStrong_dummy_le t cap hZ.2 Z κ)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: no broadcast stand-in, but retains
monolithic synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort`
barriers over local ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise
`fHComMulWord` hybrids for fixed `(n, t)` with `n ≥ 1` and `C.card ≤ t ∨ C = Finset.univ`, restricts
general adversaries to `SteadyAdversaryAdmissible` `#5293`, and leaves `authGMWWordTarget` uncapped
without `Computational.ExecCap` `#10521`; uniform strict-PPT auxiliary-input samplers; `#1212`
remains open): asymptotic uniform strict-PPT `Computational.Witness` pairing any
`authGMWOfDolevStrongThresholdSource`-eligible adversary `A` with
`compSim (authGMWWordSimOfDolevStrong n t cap) A` over any control port `control`. -/
theorem authGMWWordOfDolevStrongWitness_of_syncBarrier_of_card_le (n t : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfDolevStrongCompNetQ n) (AuthGMWOfDolevStrongCompNetR n) Q R}
    (hA : (authGMWOfDolevStrongThresholdSource n t control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWOfDolevStrongThresholdSource n t control) (authGMWWordTarget n Q R)
      (authGMWWordProtocolOfDolevStrong n t cap) (fAuthGMWWord n cap).toProtocol
      A (compSim (authGMWWordSimOfDolevStrong n t cap) A) :=
  (authGMWWordOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le n t hcap control
    hA).toWitness_runtime (.const 0) fun _ _ => negligible_authGMWWordErr n hpoly

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: no broadcast stand-in, but retains
monolithic synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort`
barriers over local ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise
`fHComMulWord` hybrids for fixed `(n, t)` with `n ≥ 1` and `C.card ≤ t ∨ C = Finset.univ`, restricts
general adversaries to `SteadyAdversaryAdmissible` `#5293`, and leaves `authGMWWordTarget` uncapped
without `Computational.ExecCap` `#10521`; uniform strict-PPT auxiliary-input samplers; `#1212`
remains open): asymptotic uniform strict-PPT `Computational.EmulatesOn` step for
`authGMWWordProtocolOfDolevStrong n t cap` targeting `(fAuthGMWWord n cap).toProtocol` over
`authGMWOfDolevStrongThresholdSource n t control` and `authGMWWordTarget n Q R`, for every fixed
`n ≥ 1`, `t : ℕ`, and every polynomially bounded, polynomial-time computable (`encUnary` to binary
`encNat`) `cap`, with no computational hardness assumption. -/
theorem authGMWWordOfDolevStrong_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier_of_card_le
    (n t : ℕ) [NeZero n] {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWOfDolevStrongThresholdSource n t control) (authGMWWordTarget n Q R)
      (authGMWWordProtocolOfDolevStrong n t cap) (fAuthGMWWord n cap).toProtocol :=
  (authGMWWordOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le n t hcap
    control).toEmulatesOn_runtime (.const 0) fun _ _ => negligible_authGMWWordErr n hpoly

end Cslib.Crypto.Protocols.UC

end
