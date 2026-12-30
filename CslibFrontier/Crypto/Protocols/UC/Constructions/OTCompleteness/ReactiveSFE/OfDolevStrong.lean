/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfDolevStrong
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Realize
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Simulation
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Synchronous-Barrier Multi-Round Reactive `n`-Party SFE over Threshold Dolev–Strong

Original intermediate step toward `#1212`, `#5285`, and `#10521` (not a cited external theorem;
falls short of unrestricted `Computational.Realizes`, `Computational.BoundedEmulation`, an OT-only
or point-to-point-channel realization, and interactive Turing machine UC [Canetti2020]; `#1212`,
`#5285`, `#5293`, and `#10521` remain open).

This module composes `reactiveSFEHybrid` with `authGMWWordProtocolOfDolevStrong` at total wire
capacity `reactiveSFECap n cfg C`. The resulting computable protocol
`reactiveSFEProtocolOfDolevStrong n t cfg C` eliminates explicit ideal broadcast (`fMultiBCWord`)
and the shared broadcast transcript (`AuthGMWWordState.HybridState.pub`) via
`DolevStrong.multiDSWordProtocol` in slot `0`, while retaining the monolithic synchronous
`AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers. Expanding slot
`0` (`eval_exec_reactiveSFEProtocolOfDolevStrong_eq_compose`) leaves only local ideal
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord` as subroutines.
Relative to this local ideal hybrid model, it achieves profile-restricted `Computational.EmulatesOn`
of `fReactiveSFE n cfg F` (and `fReactiveSFECircuitFamily n cfg C` definitionally via
`reactiveSFECircuitFamily_eval_eq`) for fixed `n ≥ 1` and `t`, `SteadyAdversaryAdmissible` general
adversaries, static corruption sets with `Cset.card ≤ t ∨ Cset = Finset.univ` (plus
`HasPolyRequestCost` for `Computational.Profile.execCut`), zero computational hardness assumptions,
and zero uncertified reductions.

Because `reactiveSFEHybrid` is simulated with zero error and `fMultiHComWord` and `fHComMulWord`
remain ideal, the pointwise statistical error
`reactiveSFECap n cfg C κ * (Cset.card * (n - Cset.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)` and its
`Cset`-independent upper bound `authGMWWordErr n (reactiveSFECap n cfg C) κ` (reused directly with
`corruptErr_le_authGMWWordErr`, and negligible via `negligible_authGMWWordErr` whenever
`PolynomiallyBounded (reactiveSFECap n cfg C)`) are completely call-independent:
unlike `ReactiveSFE.OfBitOT`, no `ProbOracleComp.IsQueryBounded` or `Environment.PolyBounded`
premise is needed, and concrete emulation is indexed by `Computational.RuntimeBudget` via
`Computational.ConcreteProfile.ofRuntime` (matching `AuthGMWWordOfDolevStrong`,
`MaliciousGMWCircuitFamilyOfDolevStrong`, `RandSFE.OfDolevStrong`, and `ReactiveSFE.Realize`).

## Model boundary

Every result holds in this library's constant-party, single-session, static-corruption, pull-based,
monolithic-state, uniform strict-PPT word-port UC model, with zero computational hardness
assumptions. Neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor
equivalence with interactive Turing machine UC [Canetti2020] is proved. The
`_of_syncBarrier_of_card_le` suffix marks both the retained synchronous barriers and the
corruption-threshold restriction on the witness, emulation, and compilation theorems (while
`advantage_reactiveSFEOfDolevStrong_compSim_le` states the threshold premise directly on the
concrete protocol).

* **No broadcast stand-in; synchronous barriers remain (`#1212`).** Neither `fMultiBCWord` nor
  `AuthGMWWordState.HybridState.pub` remains: all three one-bit broadcast message kinds
  (`AuthGMWBCKey.syncChallenge`, `AuthGMWBCKey.syncResponse`, `AuthGMWBCKey.openReady`) travel
  through `DolevStrong.multiDSWordProtocol` in slot `0`. However, `authGMWHybridWordOfBC` retains
  the monolithic synchronous `AuthGMWNetQ.finalizeWire` barrier (checking all honest parties in one
  activation, branching directly on `i ∈ Cset`, implicitly relaying the input owner's
  `mpGMWPairLinIn` check, and updating every honest party's `ready` flag via
  `AuthGMWWordState.HybridState.setReadyAll`) and the `Finset.Nonempty`-gated synchronous
  `AuthGMWNetQ.abort` barrier (updating all honest parties via
  `AuthGMWWordState.HybridState.setAbortAll`, a no-op when `Cset = ∅`, not derived from
  Dolev–Strong broadcast). The ideal target `fReactiveSFE` likewise uses corruption-gated abort
  (already-delivered round outputs persist after a later abort) and round-prefix-gated delivery.
* **Non-global local ideal subroutines (`#1212`).** All remaining ideal subroutines are local
  (simulator-emulated, not global). Slot `0` runs the paired-state
  `DolevStrong.multiDSWordProtocol`, execution-equal to `DolevStrong.multiDSHybrid` composed with
  `DolevStrong.fMultiSyncSigWord n (t + 1) (authGMWBCCap n cap) multiBCBitMsgCap` (`t + 1`
  synchronous rounds per broadcast session, payload bit-length cap `1`, multiplexing
  `SyncSigWordState` of `fSyncSigWord` by `MultiBCSid n`). Slot `1` remains local ideal
  `fMultiHComWord n (authGMWMultiCap n cap)` (whose abort is `Finset.Nonempty`-gated), and slots
  `e + 2` remain the `pairCount n` local ideal pairwise-embedded
  `fHComMulWord (authGMWPairCap cap)` sessions. Realizing `DolevStrong.fMultiSyncSigWord` from
  cryptographic signatures and PKI, realizing `fMultiHComWord` and pairwise `fHComMulWord` from
  ideal bit OT, and modeling explicit point-to-point channels are outside this module.
* **Deterministic transitions, fixed `(n, t)`, threshold, and constants (`#1212`, `#5285`).**
  Transitions are deterministic (not randomized), and `n` and `t` are fixed constants, not
  functions of `κ`. Closeness and emulation require `Cset.card ≤ t ∨ Cset = Finset.univ` (matching
  `authGMWOfDolevStrongThresholdSource` and `DolevStrong.multiDSWordThresholdSource`; for `n ≥ 1` at
  `t = n - 1`, `DolevStrong.card_le_pred_or_eq_univ` covers every `Cset : Finset (Fin n)`). Because
  `DolevStrong.dsHybrid` omits the two-value relay cap and per-round deduplication of
  [DolevStrong1983], §4, Theorem 3, implicit strict-PPT constants can be exponential in
  `n * (t + 2)` via `DolevStrong.dsGrowthConst`, and Theorem 3's `O(n²)` communication bound is not
  claimed.
* **Exactness and `n = 0` / `n = 1` boundaries.** Slot-`0` expansion, pointwise advantage bounds,
  and exactness hold for every `n : ℕ` (including `n = 0` and `n = 1`), every `t : ℕ`, arbitrary
  (possibly non-uniform) circuit families, arbitrary (possibly unbounded) `A` and `Z`, and every
  `z : List Bool`. Simulation is exact (`ProbComp.eval` equality, advantage `0`) whenever
  `Cset = ∅ ∨ Cset = Finset.univ` (for all `n` and `t`), hence for every `Cset` when `n ≤ 1`;
  `authGMWWordErr` also vanishes at `n ≤ 1` and whenever `cfg.maxRounds κ = 0`. Word ports,
  profiles, strict-PPT certificates, execution caps, closed output laws, and emulation theorems
  require `[NeZero n]` (at `n = 0`, the party port and `AuthGMWOfDolevStrongSubBackQ 0 0` are empty,
  so no total `WordPort` exists).
* **Source-profile vs. target-profile restrictions (`#5293`, `#10521`).**
  * *Source profiles:* Both `reactiveSFEOfDolevStrongThresholdSource` and
    `reactiveSFEOfDolevStrongExecCutThresholdSource` restrict general adversaries to
    `SteadyAdversaryAdmissible` (so `compSim` with `reactiveSFESimOfDolevStrong` is strict PPT;
    `dummyAdversary` is eligible, and the two direct dummy witnesses require no
    `SteadyAdversaryAdmissible` premise) and restrict static corruption sets to
    `Cset.card ≤ t ∨ Cset = Finset.univ`. `reactiveSFEOfDolevStrongThresholdSource` imposes no
    further restriction on strict-PPT environments.
    `reactiveSFEOfDolevStrongExecCutThresholdSource` additionally requires `HasPolyRequestCost`
    (a unary polynomial-time computable bound on total `WordInterface.requestCost` over *all* reply
    sequences, not only reachable ones, excluding reply-feedback environments such as
    `dynFeedbackEnv`).
  * *Target profiles:* Neither target restricts ideal-world adversaries beyond `Adversary.IsPPT` or
    restricts `Cset`. The uncapped target `Computational.Profile.all (reactiveSFEIdealNetPort n)`
    imposes no `Computational.ExecCap` on the untruncated ideal execution. The capped target
    `Computational.Profile.execCut` requires `Computational.ExecCap` on the untruncated ideal
    execution (and does not itself require `HasPolyRequestCost`; `carry` derives `ExecCap` from the
    source's `HasPolyRequestCost`). `Computational.ConcreteProfile.ofRuntime` uses reply-cap floor
    `0` and bounds only `(Z, draw)`, not the adversary or simulator. No global
    `Machine.IsReplyBounded` bound is claimed for `reactiveSFEProtocolOfDolevStrong` or
    `reactiveSFESimOfDolevStrong`.
  * *Steadiness-free, threshold-free efficiency laws:* Real-side and ideal-side
    `Computational.ExecCap` and both untruncated closed `IsPPT encBool` output laws require only
    `Adversary.IsPPT` and `AdversaryRequestCostBounded` on the adversary (dropping both
    `SteadyAdversaryAdmissible` and the corruption threshold), alongside `[NeZero n]`,
    `HasPolyRequestCost` on the environment, and the polynomial-time parameter and circuit-code
    premises below (plus `Environment.IsPPT` for the closed output laws and pointwise circuit
    correctness for the ideal output law), holding for every `t` and every `Cset`.
  * *Auxiliary input:* `Computational.Close` quantifies over uniform strict-PPT auxiliary-input
    samplers rather than non-uniform advice; pointwise bounds hold for every `z : List Bool`.
* **Uniformity premises and computability.** `reactiveSFEProtocolOfDolevStrong_isPPT`,
  `execCap_reactiveSFEProtocolOfDolevStrong_of_cost`, and
  `isPPT_real_exec_reactiveSFEOfDolevStrong_of_cost` require only binary-output `cfg.maxRounds`
  (`encUnary` to `encNat`, admitting e.g. `2 ^ κ`), unary `cfg.wState` and `cfg.wIn`, and
  polynomial-time `κ ↦ (C κ).code` (no `cfg.wOut` premise). Simulator strict PPT, ideal
  `Computational.ExecCap`, ideal closed `IsPPT`, and all emulation theorems require unary-output
  `cfg.maxRounds` (`encUnary` to `encUnary`) because `reactiveSFESim` maintains a
  `reactiveSFECap`-row `DenseAuthState`; this also gives
  `PolynomiallyBounded (reactiveSFECap n cfg C)` for `negligible_authGMWWordErr`. Only
  `exists_reactiveSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le` takes unary `cfg.wOut` and
  polynomial-time `F`, compiling a single circuit family `C` once before `t`, `ctl`, `A`, `Cset`,
  `Z`, and `draw`. Both `reactiveSFEProtocolOfDolevStrong` and `reactiveSFESimOfDolevStrong` are
  computable; `reactiveSFEOfDolevStrongRealNetPort` and both source profiles are `noncomputable`
  (inheriting from `authGMWOfDolevStrongCompNetPort` and `WordPort.hetMultiNet`), as is the reused
  `authGMWWordErr`.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `reactiveSFEOfDolevStrongRealNetPort`: statically routed real-world network word port (`n ≥ 1`).
* `reactiveSFEProtocolOfDolevStrong`, `reactiveSFESimOfDolevStrong`: computable composed reactive
  SFE protocol and straight-line dummy-adversary simulator.
* `reactiveSFEOfDolevStrongThresholdSource`, `reactiveSFEOfDolevStrongExecCutThresholdSource`:
  uncapped and `HasPolyRequestCost`-restricted threshold-`t` source profiles (`n ≥ 1`).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`.

* `reactiveSFEOfDolevStrongThresholdSource_eligible_dummy`,
  `reactiveSFEProtocolOfDolevStrong_isPPT`, `reactiveSFESimOfDolevStrong_isPPT`,
  `isPPT_compSim_reactiveSFESimOfDolevStrong`: dummy eligibility and uniform strict-PPT
  certificates.
* `eval_exec_reactiveSFEProtocolOfDolevStrong_eq_compose`: exact slot-`0` expansion exposing local
  `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord` (all `n`, `t`,
  `Cset`).
* `advantage_reactiveSFEOfDolevStrong_compSim_le`,
  `eval_exec_reactiveSFEOfDolevStrong_eq_of_empty_or_univ`,
  `eval_exec_reactiveSFEOfDolevStrong_eq_of_le_one`: call-independent pointwise advantage bound
  (all `n`) and exact simulation at `Cset = ∅ ∨ Cset = Finset.univ` and `n ≤ 1`.
* `execCap_reactiveSFEProtocolOfDolevStrong_of_cost`,
  `execCap_ideal_reactiveSFEOfDolevStrong_of_cost`,
  `isPPT_real_exec_reactiveSFEOfDolevStrong_of_cost`,
  `isPPT_ideal_exec_reactiveSFEOfDolevStrong_of_cost`: steadiness-free, threshold-free real and
  ideal `Computational.ExecCap` and untruncated closed strict-PPT output laws.
* `reactiveSFEOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le`,
  `reactiveSFEOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le`,
  `reactiveSFEOfDolevStrong_dummy_witness_of_syncBarrier_of_card_le`,
  `reactiveSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le`: `Computational.RuntimeBudget`
  concrete and asymptotic emulation into uncapped `Computational.Profile.all`.
* `reactiveSFEOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le`,
  `reactiveSFEOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le`,
  `reactiveSFEOfDolevStrong_execCut_dummy_witness_of_syncBarrier_of_card_le`,
  `reactiveSFEOfDolevStrong_execCut_witness_of_syncBarrier_of_card_le`,
  `reactiveSFEOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le`: concrete and asymptotic
  emulation into `Computational.Profile.execCut`.
* `exists_reactiveSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le`: single outermost
  compilation of every deterministic polynomial-time transition `F` (one circuit family `C` shared
  across all `t`, `ctl`, `A`, `Cset`, `Z`, and `draw`; strict-PPT certificates are per fixed `t`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22): UC
  emulation and composition background (no equivalence with ITM UC is claimed).
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663): authenticated broadcast background.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–706, Construction 7.5.10) and Sections 7.5.3–7.5.4 (pp. 708–728):
  multi-party Boolean-circuit evaluation background (this construction authenticates shares via
  committed homomorphic correlations rather than the GMW zero-knowledge compiler).
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to play ANY mental game*][GoldreichMicaliWigderson1987]: multi-party circuit evaluation
  background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Port, protocol, simulator, and threshold source profiles -/

/-- Statically routed real-world network word port of `reactiveSFEProtocolOfDolevStrong`
(`n ≥ 1`). -/
noncomputable abbrev reactiveSFEOfDolevStrongRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongRealR n)) :=
  WordPort.sum (reactiveSFEPartyPort n)
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWOfDolevStrongRealNetPort n))

/-- Library construction (intermediate step of `#1212`): computable multi-round reactive `n`-party
SFE protocol composing `reactiveSFEHybrid` with `authGMWWordProtocolOfDolevStrong` at total wire
capacity `reactiveSFECap n cfg C`. No `fMultiBCWord` or shared broadcast transcript remains; local
ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord` plus the
synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers
remain. -/
@[expose] def reactiveSFEProtocolOfDolevStrong (n t : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) :=
  compose (reactiveSFEHybrid n cfg C)
    (authGMWWordProtocolOfDolevStrong n t (reactiveSFECap n cfg C))

/-- Library construction (intermediate step of `#1212`): computable straight-line dummy-adversary
simulator for `reactiveSFEProtocolOfDolevStrong` against `fReactiveSFE`, fixed before the corruption
set, environment, and auxiliary-input sampler. Layers `reactiveSFESim` over `hybridSim` of
`authGMWWordSimOfDolevStrong`. -/
@[expose] def reactiveSFESimOfDolevStrong (n t : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) :
    Adversary n
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongRealR n))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  compSim (reactiveSFESim n cfg C)
    (hybridSim (authGMWWordSimOfDolevStrong n t (reactiveSFECap n cfg C)))

/-- Uncapped threshold-`t` source profile for `reactiveSFEProtocolOfDolevStrong`: restricts general
adversaries to `SteadyAdversaryAdmissible` (`#5293`) and static corruption sets to
`Cset.card ≤ t ∨ Cset = Finset.univ`, with no extra restriction on strict-PPT environments. -/
@[expose] noncomputable def reactiveSFEOfDolevStrongThresholdSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) AdvQ AdvR where
  network := reactiveSFEOfDolevStrongRealNetPort n
  adversary := SteadyAdversaryAdmissible (reactiveSFEOfDolevStrongRealNetPort n) ctl
  tester _ Cset _ := Cset.card ≤ t ∨ Cset = Finset.univ

/-- Request-cost-bounded threshold-`t` source profile for `reactiveSFEProtocolOfDolevStrong`,
strengthening `reactiveSFEOfDolevStrongThresholdSource` with `HasPolyRequestCost` over all reply
sequences for emulation into `Computational.Profile.execCut` (`#5293`, `#10521`). -/
@[expose] noncomputable def reactiveSFEOfDolevStrongExecCutThresholdSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) AdvQ AdvR :=
  (reactiveSFEOfDolevStrongThresholdSource n t ctl).andTester fun _ _ Z =>
    HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z

/-- `dummyAdversary` is eligible in `reactiveSFEOfDolevStrongThresholdSource` (and definitionally in
`reactiveSFEOfDolevStrongExecCutThresholdSource`) over `reactiveSFEOfDolevStrongRealNetPort n`,
including at `t = 0`. -/
theorem reactiveSFEOfDolevStrongThresholdSource_eligible_dummy (n t : ℕ) [NeZero n] :
    (reactiveSFEOfDolevStrongThresholdSource n t (reactiveSFEOfDolevStrongRealNetPort n)).Eligible
      (reactiveSFEOfDolevStrongRealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### Uniform strict-PPT certificates -/

/-- `reactiveSFEProtocolOfDolevStrong n t cfg C` is uniform strict PPT for fixed `n ≥ 1` and `t`,
requiring only binary-output `cfg.maxRounds` (`encUnary` to `encNat`). Implicit constants can be
exponential in `n * (t + 2)` via `DolevStrong.dsGrowthConst`; word-port model, not ITM UC
[Canetti2020]. -/
theorem reactiveSFEProtocolOfDolevStrong_isPPT (n t : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (reactiveSFEProtocolOfDolevStrong n t cfg C).IsPPT (reactiveSFEPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfDolevStrongRealNetPort n)) :=
  reactiveSFEHybrid_isPPT_compose n C hR hwS hwI hC
    (authGMWWordProtocolOfDolevStrong_isPPT n t (by
      have _ := computableInPolyTime_reactiveSFECodeStride n hwS hwI hC
      realize_ppt [reactiveSFECap]))

/-- `reactiveSFESimOfDolevStrong n t cfg C` is uniform strict PPT for fixed `n ≥ 1` and `t` without
a corruption-threshold premise (unary-output `cfg.maxRounds` for `reactiveSFESim`'s
`DenseAuthState`; implicit constants can be exponential in `n * (t + 2)` via
`DolevStrong.dsGrowthConst`). -/
theorem reactiveSFESimOfDolevStrong_isPPT (n t : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (reactiveSFESimOfDolevStrong n t cfg C).IsPPT
      (reactiveSFEIdealNetPort n) (reactiveSFEOfDolevStrongRealNetPort n) :=
  isPPT_compSim_reactiveSFESim n C hR hwS hwI hC _
    ((authGMWWordSimOfDolevStrong_isPPT n t
      (ComputableInPolyTime.unary_to_binary.comp
        (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC))).hybridSim
      (reactiveSFEPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit))

/-- Every `SteadyAdversaryAdmissible` adversary `A` composes with `reactiveSFESimOfDolevStrong` to a
uniform strict-PPT simulator over `reactiveSFEIdealNetPort n` (`#5293`). -/
theorem isPPT_compSim_reactiveSFESimOfDolevStrong (n t : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible (reactiveSFEOfDolevStrongRealNetPort n) ctl A) :
    (compSim (reactiveSFESimOfDolevStrong n t cfg C) A).IsPPT (reactiveSFEIdealNetPort n) ctl :=
  hA.isPPT_compSim (reactiveSFESimOfDolevStrong_isPPT n t C hR hwS hwI hC)

/-! ### Exact slot-`0` expansion, pointwise advantage bound, and exactness -/

section Pointwise

variable (n t : ℕ) (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg)
  {AdvQ AdvR : Type}
  (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) AdvQ AdvR)

/-- Exact execution-law equality expanding slot `0` (`DolevStrong.multiDSWordProtocol`) into
`DolevStrong.multiDSHybrid` composed with local ideal `DolevStrong.fMultiSyncSigWord`, leaving only
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord` as ideal
subroutines. Holds for all `n` (including `0`), `t`, `Cset` (even above threshold), `cfg`, `C`,
`A`, `Z`, `κ`, and `z`. -/
theorem eval_exec_reactiveSFEProtocolOfDolevStrong_eq_compose
    (Cset : Finset (Fin n)) (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    let cap := reactiveSFECap n cfg C
    (exec (reactiveSFEProtocolOfDolevStrong n t cfg C) A Cset Z κ z).eval =
      (exec (compose (reactiveSFEHybrid n cfg C)
        (composeHetFamily (authGMWHybridWordOfBC n cap)
          (singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
            (compose (multiDSHybrid n t (authGMWBCCap n cap) multiBCBitMsgCap)
              (fMultiSyncSigWord n (t + 1) (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol)
            (authGMWSubFamilyWord n cap)))) A Cset Z κ z).eval := by
  dsimp only
  rw [exec_eq_exec_dummy, reactiveSFEProtocolOfDolevStrong, exec_compose_dummy,
    eval_exec_authGMWWordProtocolOfDolevStrong_eq_compose, ← exec_compose_dummy,
    ← exec_eq_exec_dummy]

private theorem advantage_reactiveSFEOfDolevStrong_dummy_le
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongRealR n)))
    (z : List Bool) :
    advantage (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfDolevStrong n t cfg C) Cset Z κ z ≤
      (reactiveSFECap n cfg C κ : ℝ≥0) *
        ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  have heq : advantage (reactiveSFEProtocolOfDolevStrong n t cfg C)
        (fReactiveSFE n cfg F).toProtocol (dummyAdversary n _ _)
        (reactiveSFESimOfDolevStrong n t cfg C) Cset Z κ z =
      advantage (authGMWWordProtocolOfDolevStrong n t (reactiveSFECap n cfg C))
        (fAuthGMWWord n (reactiveSFECap n cfg C)).toProtocol (dummyAdversary n _ _)
        (compSim (authGMWWordSimOfDolevStrong n t (reactiveSFECap n cfg C)) (dummyAdversary n _ _))
        Cset (absorbHybrid Cset (reactiveSFEHybrid n cfg C) Z) κ z := by
    rw [advantage_compSim_dummy, ← advantage_compose, advantage, advantage,
      reactiveSFESimOfDolevStrong, ← eval_exec_reactiveSFE_compSim_eq n cfg C κ hCeval]
    rfl
  exact heq.trans_le
    (advantage_authGMWWordOfDolevStrong_compSim_le t _ (dummyAdversary n _ _) hCset _ κ z)

/-- Intermediate step of `#1212` (falls short of `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: no broadcast stand-in, retains
synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` over local
ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord`; `#1212` stays
open): call-independent pointwise advantage bound for all `n : ℕ` (including `0` and `1`), `t`,
arbitrary `C` computing `F (κ, ·)`, unbounded `A` and `Z`, `Cset.card ≤ t ∨ Cset = Finset.univ`,
and `z`. -/
theorem advantage_reactiveSFEOfDolevStrong_compSim_le
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol A
        (compSim (reactiveSFESimOfDolevStrong n t cfg C) A) Cset Z κ z ≤
      (reactiveSFECap n cfg C κ : ℝ≥0) *
        ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  (advantage_compSim ..).trans_le
    (advantage_reactiveSFEOfDolevStrong_dummy_le n t cfg C κ hCeval hCset _ z)

/-- Exact zero-error simulation when `Cset = ∅ ∨ Cset = Finset.univ` (no honest-corrupt pair), for
all `n : ℕ` (including `0`), all `t`, arbitrary `C` computing `F (κ, ·)`, `A`, `Z`, and `z`. -/
theorem eval_exec_reactiveSFEOfDolevStrong_eq_of_empty_or_univ
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin n)} (hCset : Cset = ∅ ∨ Cset = Finset.univ)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (exec (reactiveSFEProtocolOfDolevStrong n t cfg C) A Cset Z κ z).eval =
      (exec (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfDolevStrong n t cfg C) A) Cset Z κ z).eval := by
  have h := advantage_reactiveSFEOfDolevStrong_compSim_le n t cfg C A κ hCeval
    (hCset.imp_left fun h0 => by simp [h0]) Z z
  refine Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (h.trans ?_))
  rcases hCset with rfl | rfl
  · simp
  · simp

/-- Exact zero-error simulation for `n ≤ 1` (`n = 0` or `n = 1`), for every `t`, every `Cset`,
arbitrary `C` computing `F (κ, ·)`, `A`, `Z`, and `z`. -/
theorem eval_exec_reactiveSFEOfDolevStrong_eq_of_le_one (hn : n ≤ 1)
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n)) (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) :
    (exec (reactiveSFEProtocolOfDolevStrong n t cfg C) A Cset Z κ z).eval =
      (exec (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfDolevStrong n t cfg C) A) Cset Z κ z).eval :=
  eval_exec_reactiveSFEOfDolevStrong_eq_of_empty_or_univ n t cfg C A κ hCeval
    ((card_le_pred_or_eq_univ Cset).imp_left fun h => Finset.card_eq_zero.mp (by omega)) Z z

end Pointwise

/-! ### Steadiness-free execution caps and closed strict-PPT output laws -/

section RealExecCaps

variable (n t : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) AdvQ AdvR}
  (hA : A.IsPPT (reactiveSFEOfDolevStrongRealNetPort n) ctl)
  (hcostA : AdversaryRequestCostBounded (reactiveSFEOfDolevStrongRealNetPort n) ctl A)
  (Cset : Finset (Fin n)) {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}

include hR hwS hwI hC hA hcostA

/-- Real-side `Computational.ExecCap` of `reactiveSFEProtocolOfDolevStrong` for every `t` and
`Cset`, requiring only binary-output `cfg.maxRounds`, `A.IsPPT`, `AdversaryRequestCostBounded`, and
`HasPolyRequestCost` (no steadiness, threshold, or `Environment.IsPPT` premise; `#10521`). -/
theorem execCap_reactiveSFEProtocolOfDolevStrong_of_cost
    (hZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfDolevStrongRealNetPort n))
      ctl (reactiveSFEProtocolOfDolevStrong n t cfg C) A Cset Z :=
  Computational.execCap_of_cost _ _ _ (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveSFEProtocolOfDolevStrong_isPPT n t C hR hwS hwI hC) hA hcostA Cset Z hZ

/-- Uniform closed strict-PPT output law for the untruncated real execution of
`reactiveSFEProtocolOfDolevStrong n t cfg C`, for every `t` and `Cset`, requiring only
binary-output `cfg.maxRounds` (no steadiness or threshold premise; `#10521`). -/
theorem isPPT_real_exec_reactiveSFEOfDolevStrong_of_cost
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (reactiveSFEProtocolOfDolevStrong n t cfg C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveSFEProtocolOfDolevStrong_isPPT n t C hR hwS hwI hC) hA hcostA Cset hZ hcostZ

end RealExecCaps

section IdealExecCaps

variable (n t : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) AdvQ AdvR}
  (hA : A.IsPPT (reactiveSFEOfDolevStrongRealNetPort n) ctl)
  (hcostA : AdversaryRequestCostBounded (reactiveSFEOfDolevStrongRealNetPort n) ctl A)
  (Cset : Finset (Fin n)) {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}

include hR hwS hwI hC hA hcostA

/-- Steadiness-free ideal-side `Computational.ExecCap` of `fReactiveSFE n cfg F` with
`compSim (reactiveSFESimOfDolevStrong n t cfg C) A` for every `t`, `Cset`, and `F` (no steadiness,
threshold, circuit-correctness, `F`-computability, or `Environment.IsPPT` premise; `#5293`,
`#10521`). -/
theorem execCap_ideal_reactiveSFEOfDolevStrong_of_cost (F : ℕ × List Bool → List Bool)
    (hZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
      (fReactiveSFE n cfg F).toProtocol
      (compSim (reactiveSFESimOfDolevStrong n t cfg C) A) Cset Z :=
  ⟨Computational.adversaryCap_compSim_of_cost (reactiveSFEPartyPort n)
      (reactiveSFEOfDolevStrongRealNetPort n) (reactiveSFEIdealNetPort n) ctl
      (reactiveSFESimOfDolevStrong_isPPT n t C hR hwS hwI hC) hA hcostA Cset Z hZ,
    fReactiveSFE_replyCap n cfg F
      (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded Cset _⟩

/-- Uniform closed strict-PPT output law for the untruncated ideal execution of
`fReactiveSFE n cfg F` with `compSim (reactiveSFESimOfDolevStrong n t cfg C) A`, for every `t` and
`Cset`, absorbing `A` into `Z` (no steadiness, threshold, or separate `F`-computability premise;
`#5293`, `#10521`). -/
theorem isPPT_ideal_exec_reactiveSFEOfDolevStrong_of_cost {F : ℕ × List Bool → List Bool}
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
      (compSim (reactiveSFESimOfDolevStrong n t cfg C) A) Cset Z κ z) := by
  have hS := reactiveSFESimOfDolevStrong_isPPT n t C hR hwS hwI hC
  have hcaps := execCap_fReactiveSFE_of_cost n cfg
    (fun p => Cslib.Complexity.evalCircuitOutputs (C p.1).code p.2)
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded hS Cset
    (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
      (reactiveSFEOfDolevStrongRealNetPort n) ctl hcostA Cset Z hcostZ)
  refine (isPPT_exec_of_reachable (WordPort.computable_partyIndex reactiveSFEInputPort)
    (fReactiveSFECircuitFamily_isPPT n C (by realize_ppt) hwS (by realize_ppt) hC).toProtocol
    hS (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := reactiveSFEPartyPort n)).replyCapOn_of_cost Cset Z hcostZ))
    Cset hcaps.1 hcaps.2).congr fun κ z => ?_
  rw [← exec_compSim]
  exact eval_exec_fReactiveSFECircuitFamily_eq_fReactiveSFE (C := C) κ (hCeval κ) _ Cset Z z

end IdealExecCaps

/-! ### Concrete and asymptotic emulation (uncapped and `Profile.execCut`) -/

section Emulation

variable (n t : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  {F : ℕ × List Bool → List Bool}
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
    (F (κ, List.ofFn x)).getD j.val false)
  {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
  {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) AdvQ AdvR}

omit [NeZero n] in
include hR hwS hwI hC in
private theorem negligible_reactiveSFECap_err :
    Negligible (authGMWWordErr n (reactiveSFECap n cfg C)) :=
  negligible_authGMWWordErr n
    (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC).polynomiallyBounded

include hR hwS hwI hC hCeval

/-- Intermediate step of `#1212` (falls short of `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: retains synchronous
`AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers over local
ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord`,
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` `#5293`, uncapped target
`#10521`): `Computational.RuntimeBudget`-indexed `Computational.ConcreteWitness` (reply-cap floor
`0`, identity budget map, bounding only `(Z, draw)`) with call-independent error
`authGMWWordErr n (reactiveSFECap n cfg C) κ`. -/
theorem reactiveSFEOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
    (hA : (reactiveSFEOfDolevStrongThresholdSource n t ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (reactiveSFEOfDolevStrongThresholdSource n t ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (Computational.Profile.all (reactiveSFEIdealNetPort n)) (fun _ => 0))
      (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfDolevStrong n t cfg C) A)
      (fun _ b => b) (fun κ _ => authGMWWordErr n (reactiveSFECap n cfg C) κ) where
  eligible := ⟨isPPT_compSim_reactiveSFESimOfDolevStrong n t C hR hwS hwI hC hA.2, trivial⟩
  carry _ _ _ _ _ h := ⟨trivial, h.2⟩
  bound κ _ Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_reactiveSFEOfDolevStrong_compSim_le n t cfg C A κ (hCeval κ) h.1 Z z).trans
      (corruptErr_le_authGMWWordErr _ Cset κ)

/-- Intermediate step of `#1212` (falls short of `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]; same synchronous-barrier, local-hybrid,
threshold, `SteadyAdversaryAdmissible` `#5293`, and uncapped-target `#10521` restrictions as
`reactiveSFEOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le`):
`Computational.RuntimeBudget`-indexed `Computational.ConcreteEmulates` into uncapped
`Computational.Profile.all`. -/
theorem reactiveSFEOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (reactiveSFEOfDolevStrongThresholdSource n t ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (Computational.Profile.all (reactiveSFEIdealNetPort n)) (fun _ => 0))
      (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr n (reactiveSFECap n cfg C) κ) :=
  fun _ hA => ⟨_, reactiveSFEOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
    n t C hR hwS hwI hC hCeval ctl hA⟩

/-- Intermediate step of `#1212` (falls short of `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: synchronous barriers, local ideal
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord`,
`Cset.card ≤ t ∨ Cset = Finset.univ`, uncapped target `#10521`, uniform strict-PPT samplers):
asymptotic `Computational.Witness` pairing `dummyAdversary` directly with
`reactiveSFESimOfDolevStrong n t cfg C` (no `SteadyAdversaryAdmissible` premise). -/
theorem reactiveSFEOfDolevStrong_dummy_witness_of_syncBarrier_of_card_le :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfDolevStrongRealNetPort n)
      (reactiveSFEOfDolevStrongThresholdSource n t (reactiveSFEOfDolevStrongRealNetPort n))
      (Computational.Profile.all (reactiveSFEIdealNetPort n))
      (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol
      (dummyAdversary n _ _) (reactiveSFESimOfDolevStrong n t cfg C) where
  eligible := ⟨reactiveSFESimOfDolevStrong_isPPT n t C hR hwS hwI hC, trivial⟩
  carry _ _ hZ := ⟨hZ.1, trivial⟩
  close Cset Z hZ draw _ :=
    negligible_of_le (negligible_reactiveSFECap_err n C hR hwS hwI hC) fun κ =>
      Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
        (advantage_reactiveSFEOfDolevStrong_dummy_le n t cfg C κ (hCeval κ) hZ.2 Z z).trans
          (corruptErr_le_authGMWWordErr _ Cset κ)

/-- Intermediate step of `#1212` (falls short of `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: synchronous barriers, local ideal
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord`,
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` `#5293`, uncapped target
`#10521`, uniform strict-PPT samplers): asymptotic `Computational.EmulatesOn` of
`fReactiveSFE n cfg F` into uncapped `Computational.Profile.all`. -/
theorem reactiveSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfDolevStrongThresholdSource n t ctl)
      (Computational.Profile.all (reactiveSFEIdealNetPort n))
      (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol :=
  (reactiveSFEOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le
    n t C hR hwS hwI hC hCeval ctl).toEmulatesOn_runtime (.const 0) fun _ _ =>
      negligible_reactiveSFECap_err n C hR hwS hwI hC

/-- Intermediate step of `#1212` and `#10521` (falls short of `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: synchronous barriers, local ideal
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord`,
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` `#5293`, `HasPolyRequestCost`
source environments): `Computational.RuntimeBudget`-indexed `Computational.ConcreteWitness` into
`Computational.Profile.execCut` of `fReactiveSFE n cfg F` (reply-cap floor `0`, identity budget map,
call-independent error `authGMWWordErr n (reactiveSFECap n cfg C) κ`). -/
theorem reactiveSFEOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
    (hA : (reactiveSFEOfDolevStrongExecCutThresholdSource n t ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (reactiveSFEOfDolevStrongExecCutThresholdSource n t ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
          (fReactiveSFE n cfg F).toProtocol) (fun _ => 0))
      (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfDolevStrong n t cfg C) A)
      (fun _ b => b) (fun κ _ => authGMWWordErr n (reactiveSFECap n cfg C) κ) := by
  have w := reactiveSFEOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
    n t C hR hwS hwI hC hCeval ctl hA
  exact ⟨w.eligible, fun _ _ Cset _ _ ⟨⟨_, hcost⟩, hr⟩ =>
    ⟨execCap_fReactiveSFE_of_cost n cfg F
      (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded w.eligible.1 Cset hcost,
      hr⟩,
    fun κ b Cset Z draw ⟨⟨hCset, _⟩, hr⟩ => w.bound κ b Cset Z draw ⟨hCset, hr⟩⟩

/-- Intermediate step of `#1212` and `#10521` (falls short of `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]; same restrictions as
`reactiveSFEOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le`):
`Computational.RuntimeBudget`-indexed `Computational.ConcreteEmulates` into
`Computational.Profile.execCut` of `fReactiveSFE n cfg F`. -/
theorem reactiveSFEOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (reactiveSFEOfDolevStrongExecCutThresholdSource n t ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
          (fReactiveSFE n cfg F).toProtocol) (fun _ => 0))
      (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr n (reactiveSFECap n cfg C) κ) :=
  fun _ hA => ⟨_, reactiveSFEOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
    n t C hR hwS hwI hC hCeval ctl hA⟩

/-- Intermediate step of `#1212` and `#10521` (falls short of `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: synchronous barriers, local ideal
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord`,
`Cset.card ≤ t ∨ Cset = Finset.univ`, `HasPolyRequestCost` source environments, uniform strict-PPT
samplers): asymptotic `Computational.Witness` pairing `dummyAdversary` directly with
`reactiveSFESimOfDolevStrong n t cfg C` into `Computational.Profile.execCut` (no
`SteadyAdversaryAdmissible` premise). -/
theorem reactiveSFEOfDolevStrong_execCut_dummy_witness_of_syncBarrier_of_card_le :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfDolevStrongRealNetPort n)
      (reactiveSFEOfDolevStrongExecCutThresholdSource n t (reactiveSFEOfDolevStrongRealNetPort n))
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
        (reactiveSFEOfDolevStrongRealNetPort n) (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol
      (dummyAdversary n _ _) (reactiveSFESimOfDolevStrong n t cfg C) := by
  have w := reactiveSFEOfDolevStrong_dummy_witness_of_syncBarrier_of_card_le
    n t C hR hwS hwI hC hCeval
  exact ⟨w.eligible, fun Cset _ ⟨hZ, _, hcost⟩ =>
    ⟨hZ, execCap_fReactiveSFE_of_cost n cfg F
      (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded w.eligible.1 Cset hcost⟩,
    fun Cset Z ⟨hZ, hCset, _⟩ => w.close Cset Z ⟨hZ, hCset⟩⟩

/-- Intermediate step of `#1212` and `#10521` (falls short of `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: synchronous barriers, local ideal
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord`,
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` `#5293`, `HasPolyRequestCost`
source environments, uniform strict-PPT samplers): designated asymptotic `Computational.Witness`
pairing every eligible `A` with `compSim (reactiveSFESimOfDolevStrong n t cfg C) A` into
`Computational.Profile.execCut`. -/
theorem reactiveSFEOfDolevStrong_execCut_witness_of_syncBarrier_of_card_le
    (hA : (reactiveSFEOfDolevStrongExecCutThresholdSource n t ctl).Eligible ctl A) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfDolevStrongExecCutThresholdSource n t ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfDolevStrong n t cfg C) A) :=
  (reactiveSFEOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
    n t C hR hwS hwI hC hCeval ctl hA).toWitness_runtime (.const 0) fun _ _ =>
      negligible_reactiveSFECap_err n C hR hwS hwI hC

/-- Intermediate step of `#1212` and `#10521` (falls short of `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: synchronous barriers, local ideal
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord`,
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` `#5293`, `HasPolyRequestCost`
source environments, uniform strict-PPT samplers): asymptotic `Computational.EmulatesOn` of
`fReactiveSFE n cfg F` into `Computational.Profile.execCut`. -/
theorem reactiveSFEOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfDolevStrongExecCutThresholdSource n t ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol :=
  fun _ hA => ⟨_, reactiveSFEOfDolevStrong_execCut_witness_of_syncBarrier_of_card_le
    n t C hR hwS hwI hC hCeval ctl hA⟩

end Emulation

/-! ### Single outermost compilation for polynomial-time reactive transitions -/

/-- Intermediate step of `#1212`, `#5285`, and `#10521` (falls short of unrestricted
`Computational.Realizes`, `Computational.BoundedEmulation`, an OT-only or point-to-point-channel
realization, and ITM UC [Canetti2020]: no `fMultiBCWord` or shared broadcast transcript, but retains
monolithic synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort`
barriers over local non-global ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise
`fHComMulWord`, deterministic transition `F`, fixed `n ≥ 1` and per-`t` strict-PPT constants
potentially exponential in `n * (t + 2)`, static corruption with
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` adversaries `#5293`,
`HasPolyRequestCost` environments for the `Profile.execCut` source and no restriction beyond
`Environment.IsPPT` for the uncapped `Profile.all` source `#10521`, uniform strict-PPT samplers,
zero hardness assumptions relative to the local ideal hybrids; `#1212`, `#5285`, `#5293`, and
`#10521` remain open).

Compiles `F` once (via `exists_reactiveSFECircuitFamily`) into a single uniform transition-circuit
family `C` chosen before `t`, `ctl`, `A`, `Cset`, `Z`, and `draw`, supplying pointwise correctness
(linking `fReactiveSFECircuitFamily n cfg C` to `fReactiveSFE n cfg F` via
`eval_exec_fReactiveSFECircuitFamily_eq_fReactiveSFE`), negligible `authGMWWordErr`, and for every
threshold `t : ℕ`: uniform strict PPT of `reactiveSFEProtocolOfDolevStrong n t cfg C`, the direct
dummy witness into `Profile.execCut`, uncapped and `Profile.execCut` asymptotic `EmulatesOn`, both
`RuntimeBudget`-indexed `ConcreteWitness`es, and uniform closed strict-PPT real and ideal output
laws. -/
theorem exists_reactiveSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le (n : ℕ) [NeZero n]
    {cfg : ReactiveSFEParams} {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : ReactiveSFECircuitFamily n cfg,
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      Negligible (authGMWWordErr n (reactiveSFECap n cfg C)) ∧
      ∀ t : ℕ,
        (reactiveSFEProtocolOfDolevStrong n t cfg C).IsPPT (reactiveSFEPartyPort n)
          (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
            (authGMWOfDolevStrongRealNetPort n)) ∧
        Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfDolevStrongRealNetPort n)
          (reactiveSFEOfDolevStrongExecCutThresholdSource n t
            (reactiveSFEOfDolevStrongRealNetPort n))
          (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
            (reactiveSFEOfDolevStrongRealNetPort n) (fReactiveSFE n cfg F).toProtocol)
          (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol
          (dummyAdversary n _ _) (reactiveSFESimOfDolevStrong n t cfg C) ∧
        ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
          Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
            (reactiveSFEOfDolevStrongThresholdSource n t ctl)
            (Computational.Profile.all (reactiveSFEIdealNetPort n))
            (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol ∧
          Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
            (reactiveSFEOfDolevStrongExecCutThresholdSource n t ctl)
            (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
              (fReactiveSFE n cfg F).toProtocol)
            (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol ∧
          ∀ A, (reactiveSFEOfDolevStrongThresholdSource n t ctl).Eligible ctl A →
            Computational.ConcreteWitness
              (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
                (reactiveSFEOfDolevStrongThresholdSource n t ctl) (fun _ => 0))
              (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
                (Computational.Profile.all (reactiveSFEIdealNetPort n)) (fun _ => 0))
              (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol
              A (compSim (reactiveSFESimOfDolevStrong n t cfg C) A)
              (fun _ b => b) (fun κ _ => authGMWWordErr n (reactiveSFECap n cfg C) κ) ∧
            Computational.ConcreteWitness
              (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
                (reactiveSFEOfDolevStrongExecCutThresholdSource n t ctl) (fun _ => 0))
              (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
                (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
                  (fReactiveSFE n cfg F).toProtocol) (fun _ => 0))
              (reactiveSFEProtocolOfDolevStrong n t cfg C) (fReactiveSFE n cfg F).toProtocol
              A (compSim (reactiveSFESimOfDolevStrong n t cfg C) A)
              (fun _ b => b) (fun κ _ => authGMWWordErr n (reactiveSFECap n cfg C) κ) ∧
            ∀ Cset Z, (reactiveSFEOfDolevStrongExecCutThresholdSource n t ctl).Tests
                (reactiveSFEPartyPort n) ctl A Cset Z →
              IsPPT encBool (fun κ z =>
                exec (reactiveSFEProtocolOfDolevStrong n t cfg C) A Cset Z κ z) ∧
              IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
                (compSim (reactiveSFESimOfDolevStrong n t cfg C) A) Cset Z κ z) := by
  obtain ⟨C, hcode, hCeval⟩ := exists_reactiveSFECircuitFamily n hwS hwI hwO hF
  have hRB := ComputableInPolyTime.unary_to_binary.comp hR
  refine ⟨C, hcode, hCeval, negligible_reactiveSFECap_err n C hR hwS hwI hcode, fun t => ?_⟩
  refine ⟨reactiveSFEProtocolOfDolevStrong_isPPT n t C hRB hwS hwI hcode,
    reactiveSFEOfDolevStrong_execCut_dummy_witness_of_syncBarrier_of_card_le
      n t C hR hwS hwI hcode hCeval, fun ctl => ?_⟩
  refine ⟨reactiveSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le
      n t C hR hwS hwI hcode hCeval ctl,
    reactiveSFEOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le
      n t C hR hwS hwI hcode hCeval ctl, fun _ ⟨hA, hstA⟩ => ?_⟩
  exact ⟨reactiveSFEOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
      n t C hR hwS hwI hcode hCeval ctl ⟨hA, hstA⟩,
    reactiveSFEOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
      n t C hR hwS hwI hcode hCeval ctl ⟨hA, hstA⟩,
    fun Cset _ ⟨hZ, _, hcostZ⟩ =>
      ⟨isPPT_real_exec_reactiveSFEOfDolevStrong_of_cost n t C hRB hwS hwI hcode hA
          hstA.requestCostBounded Cset hZ hcostZ,
        isPPT_ideal_exec_reactiveSFEOfDolevStrong_of_cost n t C hR hwS hwI hcode hA
          hstA.requestCostBounded Cset hCeval hZ hcostZ⟩⟩

/-! ### Inline non-vacuity, boundary, and `#10521` separation witnesses -/

/-- Non-vacuity and threshold-guard boundary at `n = 3, t = 1` (and full coverage at `t = 2`) for a
non-trivial 1-query, `z`-reading strict-PPT environment: `{1}` and `Finset.univ` pass, `{0, 1}` is
rejected at `t = 1` and admitted at `t = 2`. -/
private example :
    let pp := reactiveSFEPartyPort 3
    let np := reactiveSFEOfDolevStrongRealNetPort 3
    let D := dummyAdversary 3 _ _
    let Z : Environment 3 ReactiveSFEInput (SFEOutput (List Bool)) _ _ := fun _ z => do
      let o ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inl (0, .query 0))
      pure (o.isSome || z.headD false)
    (reactiveSFEOfDolevStrongExecCutThresholdSource 3 1 np).Eligible np D ∧
    (reactiveSFEOfDolevStrongExecCutThresholdSource 3 1 np).Tests pp np D {1} Z ∧
    (reactiveSFEOfDolevStrongExecCutThresholdSource 3 1 np).Tests pp np D Finset.univ Z ∧
    ¬ (reactiveSFEOfDolevStrongThresholdSource 3 1 np).Tests pp np D {0, 1} Z ∧
    ∀ Cset, (reactiveSFEOfDolevStrongExecCutThresholdSource 3 2 np).Tests pp np D Cset Z := by
  intro pp np D Z
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have _ := pp.replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      (pp.replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  have hZ : Z.IsPPT pp np :=
    ((IsOraclePPTOn.query_take (Operation := (WordInterface.exec pp np).Channel) (.inl ())
      (.const (pp.query (0, .query 0))) hlim).map_with
      (f := fun e u => (pp.replyDecoder.decode u).isSome || e.aux.headD false) hfin).of_eq
      fun _ => by
        simp only [Z, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, map_eq_bind_pure_comp,
          bind_assoc, pure_bind, Function.comp_def, WordInterface.lowerQuery]
        rfl
  have hcost : HasPolyRequestCost pp np Z :=
    ⟨fun _ => 0 + (WordInterface.exec pp np).requestCost (.inr (.inl (0, .query 0))),
      .const _, fun _ _ => .liftBind _ _ 0 fun _ => .pure _ 0⟩
  exact ⟨reactiveSFEOfDolevStrongThresholdSource_eligible_dummy 3 1,
    ⟨hZ, .inl (by decide), hcost⟩, ⟨hZ, .inr rfl, hcost⟩,
    fun ⟨_, ht⟩ => ht.elim (by decide) (by decide),
    fun Cset => ⟨hZ, card_le_pred_or_eq_univ Cset, hcost⟩⟩

/-- Concrete 3-party, 2-round stateful AND-latch (`n = 3, t = 1`): `0 < ε < 1` at `κ = 12`,
`Profile.execCut` emulation of `fReactiveSFECircuitFamily`, above-threshold ideal `ExecCap` at
`{0, 1}`, and exponential-round real `IsPPT` (`maxRounds κ = 2 ^ κ`). -/
private example :
    let cfg : ReactiveSFEParams := ⟨fun _ => 2, fun _ => 1, fun _ => 1, fun _ => 1⟩
    let c : Circuit Boolean.signature (1 + 3 * 1) (1 + 3 * 1) :=
      { size := 1, program := .gate .empty ⟨.and, fun | 0 => .input 1 | 1 => .input 2⟩
        outputs := fun j => if j.val = 0 then .gate 0 else .input 0 }
    let C : ReactiveSFECircuitFamily 3 cfg := fun _ => c
    let pp := reactiveSFEPartyPort 3
    let np := reactiveSFEOfDolevStrongRealNetPort 3
    let idC := (fReactiveSFECircuitFamily 3 cfg C).toProtocol
    let expCfg : ReactiveSFEParams := { cfg with maxRounds := fun κ => 2 ^ κ }
    (0 < authGMWWordErr 3 (reactiveSFECap 3 cfg C) 12 ∧
      authGMWWordErr 3 (reactiveSFECap 3 cfg C) 12 < 1) ∧
    Computational.EmulatesOn pp np (reactiveSFEOfDolevStrongExecCutThresholdSource 3 1 np)
      (Computational.Profile.execCut pp (reactiveSFEBackPort 3) np idC)
      (reactiveSFEProtocolOfDolevStrong 3 1 cfg C) idC ∧
    Computational.ExecCap pp (reactiveSFEBackPort 3) np idC
      (compSim (reactiveSFESimOfDolevStrong 3 1 cfg C) (dummyAdversary 3 _ _)) {0, 1}
      (fun _ _ => pure true) ∧
    (reactiveSFEProtocolOfDolevStrong 3 1 expCfg C).IsPPT pp
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfDolevStrongRealNetPort 3)) := by
  intro cfg c C pp np idC expCfg
  have hcap : reactiveSFECap 3 cfg C 12 = 34 := by
    simp only [reactiveSFECap, cfg, C, reactiveSFECodeStride_eq c, c]
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have ⟨hD, hstD⟩ := reactiveSFEOfDolevStrongThresholdSource_eligible_dummy 3 1
  refine ⟨?_, reactiveSFEOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le 3 1 C (.const 2)
      h1 h1 (.const c.code) (reactiveSFECircuitFamily_eval_eq C) np,
    execCap_ideal_reactiveSFEOfDolevStrong_of_cost 3 1 C (.const 2) h1 h1 (.const c.code) hD
      hstD.requestCostBounded {0, 1} _ ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩,
    reactiveSFEProtocolOfDolevStrong_isPPT 3 1 (cfg := expCfg) C .binary_two_pow h1 h1
      (.const c.code)⟩
  rw [authGMWWordErr, hcap]
  norm_num

/-- Single-compilation instantiation of
`exists_reactiveSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le` at `n = 3` for the identity
transition `Prod.snd` with growing round count `maxRounds = id`. -/
private example :
    let cfg : ReactiveSFEParams := ⟨id, fun _ => 1, fun _ => 1, fun _ => 1⟩
    let pp := reactiveSFEPartyPort 3
    let np := reactiveSFEOfDolevStrongRealNetPort 3
    ∃ C : ReactiveSFECircuitFamily 3 cfg,
      Negligible (authGMWWordErr 3 (reactiveSFECap 3 cfg C)) ∧
      Computational.EmulatesOn pp np (reactiveSFEOfDolevStrongExecCutThresholdSource 3 1 np)
        (Computational.Profile.execCut pp (reactiveSFEBackPort 3) np
          (fReactiveSFE 3 cfg Prod.snd).toProtocol)
        (reactiveSFEProtocolOfDolevStrong 3 1 cfg C)
        (fReactiveSFE 3 cfg Prod.snd).toProtocol := by
  intro cfg pp np
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  obtain ⟨C, _, _, hneg, ht⟩ :=
    exists_reactiveSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le
      3 (cfg := cfg) .id' h1 h1 h1 (.snd encUnary encBits)
  obtain ⟨_, _, hctl⟩ := ht 1
  obtain ⟨_, hem, _⟩ := hctl np
  exact ⟨C, hneg, hem⟩

/-- Boundary `n = 0` (and zero-round `maxRounds = 0` at `n = 3, t = 1`): exact simulation, zero
`authGMWWordErr`, and negligible error for all `t`, `Cset`, `A`, `Z`, `κ`, and `z`. -/
private example (t κ : ℕ) (Cset : Finset (Fin 0)) (z : List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 0 ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ 0) (Unit ⊕ AuthGMWOfDolevStrongRealR 0) AdvQ AdvR)
    (Z : Environment 0 ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) :
    let cfg : ReactiveSFEParams := ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1⟩
    let C0 : ReactiveSFECircuitFamily 0 cfg := fun _ =>
      { size := 0, program := .empty, outputs := fun j => .input j }
    let zCfg : ReactiveSFEParams := { cfg with maxRounds := fun _ => 0 }
    let C3 : ReactiveSFECircuitFamily 3 zCfg := fun _ =>
      { size := 0, program := .empty, outputs := fun j => .input j }
    (exec (reactiveSFEProtocolOfDolevStrong 0 t cfg C0) A Cset Z κ z).eval =
      (exec (fReactiveSFECircuitFamily 0 cfg C0).toProtocol
        (compSim (reactiveSFESimOfDolevStrong 0 t cfg C0) A) Cset Z κ z).eval ∧
    authGMWWordErr 0 (reactiveSFECap 0 cfg C0) κ = 0 ∧
    Negligible (authGMWWordErr 0 (reactiveSFECap 0 cfg C0)) ∧
    authGMWWordErr 3 (reactiveSFECap 3 zCfg C3) κ = 0 := by
  intro cfg C0 zCfg C3
  exact ⟨eval_exec_reactiveSFEOfDolevStrong_eq_of_le_one 0 t cfg C0 A (Nat.zero_le 1) κ
      (reactiveSFECircuitFamily_eval_eq C0 κ) Cset Z z,
    by simp [authGMWWordErr],
    negligible_reactiveSFECap_err 0 C0 (.const 1) (.const 1) (.const 1) (.const (C0 0).code),
    by simp [authGMWWordErr, reactiveSFECap, zCfg]⟩

/-- Boundary `n = 1` at `t = 0`: exact simulation for every `Cset : Finset (Fin 1)` (including
`{0} = Finset.univ` despite `t = 0`), vanishing `authGMWWordErr`, and `Profile.execCut` emulation
of `fReactiveSFECircuitFamily`. -/
private example (κ : ℕ) (Cset : Finset (Fin 1)) (z : List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 1 ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ 1) (Unit ⊕ AuthGMWOfDolevStrongRealR 1) AdvQ AdvR)
    (Z : Environment 1 ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) :
    let cfg : ReactiveSFEParams := ⟨fun _ => 2, fun _ => 1, fun _ => 1, fun _ => 1⟩
    let c1 : Circuit Boolean.signature (1 + 1 * 1) (1 + 1 * 1) :=
      { size := 0, program := .empty, outputs := fun j => .input j }
    let C1 : ReactiveSFECircuitFamily 1 cfg := fun _ => c1
    let pp := reactiveSFEPartyPort 1
    let np := reactiveSFEOfDolevStrongRealNetPort 1
    (exec (reactiveSFEProtocolOfDolevStrong 1 0 cfg C1) A Cset Z κ z).eval =
      (exec (fReactiveSFECircuitFamily 1 cfg C1).toProtocol
        (compSim (reactiveSFESimOfDolevStrong 1 0 cfg C1) A) Cset Z κ z).eval ∧
    authGMWWordErr 1 (reactiveSFECap 1 cfg C1) κ = 0 ∧
    (reactiveSFEOfDolevStrongThresholdSource 1 0 np).tester (dummyAdversary 1 _ _) {0}
      (fun _ _ => pure true) ∧
    Computational.EmulatesOn pp np (reactiveSFEOfDolevStrongExecCutThresholdSource 1 0 np)
      (Computational.Profile.execCut pp (reactiveSFEBackPort 1) np
        (fReactiveSFECircuitFamily 1 cfg C1).toProtocol)
      (reactiveSFEProtocolOfDolevStrong 1 0 cfg C1)
      (fReactiveSFECircuitFamily 1 cfg C1).toProtocol := by
  intro cfg c1 C1 pp np
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  exact ⟨eval_exec_reactiveSFEOfDolevStrong_eq_of_le_one 1 0 cfg C1 A le_rfl κ
      (reactiveSFECircuitFamily_eval_eq C1 κ) Cset Z z,
    by simp [authGMWWordErr], .inr (by decide),
    reactiveSFEOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le 1 0 C1 (.const 2) h1 h1
      (.const c1.code) (reactiveSFECircuitFamily_eval_eq C1) np⟩

/-- `#10521` echo-doubling separation reusing `DynamicMultiSessionExecCut.Separations`:
`(dynDoublingAdv, dynFeedbackEnv)` is admitted by `reactiveSFEOfDolevStrongThresholdSource`, yet
fails `HasPolyRequestCost`, real `ExecCap`, `reactiveSFEOfDolevStrongExecCutThresholdSource`, and
ideal `Profile.execCut` under `compSim (reactiveSFESimOfDolevStrong ...)`, ruling out any
`Computational.Witness` from the uncapped threshold source into `Profile.execCut` for `(A, S)`. -/
private example (n t : ℕ) [NeZero n] (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg)
    (F : ℕ × List Bool → List Bool) {Cset : Finset (Fin n)}
    (hCset : Cset.card ≤ t ∨ Cset = Finset.univ) :
    let pp := reactiveSFEPartyPort n
    let src := reactiveSFEOfDolevStrongThresholdSource n t dynEchoBitsPort
    let ecSrc := reactiveSFEOfDolevStrongExecCutThresholdSource n t dynEchoBitsPort
    let A := dynDoublingAdv n (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongRealR n))
    let Z := dynFeedbackEnv n ReactiveSFEInput (SFEOutput (List Bool))
    let S := compSim (reactiveSFESimOfDolevStrong n t cfg C) A
    let idF := (fReactiveSFE n cfg F).toProtocol
    let tgt := Computational.Profile.execCut pp (reactiveSFEBackPort n) dynEchoBitsPort idF
    src.Eligible dynEchoBitsPort A ∧ src.Tests pp dynEchoBitsPort A Cset Z ∧
    ¬ HasPolyRequestCost pp dynEchoBitsPort Z ∧ ¬ ecSrc.Tests pp dynEchoBitsPort A Cset Z ∧
    ¬ Computational.ExecCap pp (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfDolevStrongRealNetPort n)) dynEchoBitsPort
        (reactiveSFEProtocolOfDolevStrong n t cfg C) A Cset Z ∧
    ¬ tgt.Tests pp dynEchoBitsPort S Cset Z ∧
    ¬ Nonempty (Computational.Witness pp dynEchoBitsPort src tgt
        (reactiveSFEProtocolOfDolevStrong n t cfg C) idF A S) := by
  intro pp src ecSrc A Z S idF tgt
  have hA := dynDoublingAdv_isPPT n (reactiveSFEOfDolevStrongRealNetPort n)
  have hnoA := not_adversaryCap_dynFeedbackEnv pp (reactiveSFEOfDolevStrongRealNetPort n)
    (T := A) Cset fun _ _ _ => ⟨_, rfl⟩
  have hnoS := not_adversaryCap_dynFeedbackEnv pp (reactiveSFEIdealNetPort n)
    (T := S) Cset fun _ _ ⟨⟨⟩, sD⟩ => ⟨(PUnit.unit, sD), rfl⟩
  have hZ := dynFeedbackEnv_isPPT pp
  have hnoC : ¬ HasPolyRequestCost pp dynEchoBitsPort Z :=
    fun hc => hnoA ((hA.liftAdversary (party := pp)).replyCapOn_of_cost Cset Z hc)
  exact ⟨⟨hA, dynDoublingAdv_steady n _⟩, ⟨hZ, hCset⟩, hnoC, fun ⟨_, _, hc⟩ => hnoC hc,
    fun ⟨hc, _⟩ => hnoA hc, fun ⟨_, hc, _⟩ => hnoS hc,
    fun ⟨w⟩ => match w.carry Cset Z ⟨hZ, hCset⟩ with | ⟨_, hc, _⟩ => hnoS hc⟩

end Cslib.Crypto.Protocols.UC

end
