/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfDolevStrong
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Compose
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Broadcast-Free Randomized Multi-Round Reactive `n`-Party SFE over Threshold Dolev–Strong

*(No `fMultiBCWord` or shared `pub` transcript; monolithic synchronous `finalizeWire`/`abort`
barriers remain.)*

Original library composition (no cited external theorem; synchronous-barrier intermediate step)
composing the per-round XOR coin-sharing hybrid `reactiveRandHybrid` with
`reactiveSFEProtocolOfDolevStrong` (`ReactiveSFE.OfDolevStrong`) on the deterministic coin-XOR
transition `reactiveRandDetF n cfg wRand F`. Reusing the generic `reactiveRandCompose*`
infrastructure of `ReactiveSFE.Randomized.Compose`, the resulting computable protocol
`reactiveRandProtocolOfDolevStrong n t cfg wRand C` eliminates explicit ideal broadcast
(`fMultiBCWord`) and the shared broadcast transcript (`AuthGMWWordState.HybridState.pub`) via
`DolevStrong.multiDSWordProtocol` in slot `0`, realizing `fReactiveRandSFE n cfg wRand F` for
fixed `n ≥ 1` and `t`, `SteadyAdversaryAdmissible` adversaries, and static corruption sets with
`Cset.card ≤ t ∨ Cset = Finset.univ`, with zero computational hardness assumptions relative to the
local ideal `(DolevStrong.fMultiSyncSigWord, fMultiHComWord, fHComMulWord)` hybrid model.

Because `reactiveRandHybrid` and `reactiveSFEHybrid` both contribute zero statistical error and
`fMultiHComWord` and `fHComMulWord` remain ideal, the pointwise statistical error
`(reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ) * (Cset.card * (n - Cset.card) * (κ + 5)) *
2⁻¹ ^ (κ + 1)` and its `Cset`-independent upper bound
`authGMWWordErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ` are completely
call-independent: no external-call bound is needed, and concrete emulation is indexed by
`Computational.RuntimeBudget` via `Computational.ConcreteProfile.ofRuntime` for both uncapped and
`Computational.Profile.execCut` targets. Wrapping the honest-party simulator in `fullCorruptionSim`
via `reactiveRandComposeSim` makes `Cset = Finset.univ` exact (`ProbComp.eval` equality) for all
`n : ℕ` without `hCeval`, and `Cset = ∅` (hence all `n ≤ 1`) is also exact.

## Model boundary

Every result holds in this library's constant-party, single-session, static-corruption, pull-based,
monolithic-state, uniform strict-PPT word-port UC model with zero computational hardness
assumptions. Neither unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation` nor
equivalence with interactive Turing machine UC [Canetti2020] is claimed. The
`_of_syncBarrier_of_card_le` suffix marks both the retained synchronous barriers and the
corruption-threshold restriction.

* **No broadcast stand-in; synchronous barriers remain.** Neither `fMultiBCWord` nor
  `AuthGMWWordState.HybridState.pub` remains. Expanding slot `0`
  (`eval_exec_reactiveRandProtocolOfDolevStrong_eq_compose`) leaves only local (non-global,
  simulator-emulated) `DolevStrong.fMultiSyncSigWord` (`t + 1` synchronous rounds, 1-bit payload
  cap), `fMultiHComWord` (`Finset.Nonempty`-gated abort), and pairwise `fHComMulWord` as ideal
  subroutines. However, `authGMWHybridWordOfBC` retains monolithic synchronous
  `AuthGMWNetQ.finalizeWire` (direct `i ∈ Cset` branching, implicit `mpGMWPairLinIn` relay,
  `setReadyAll`) and `Finset.Nonempty`-gated synchronous `AuthGMWNetQ.abort` (`setAbortAll`, a
  no-op when `Cset = ∅`), neither of which is derived from Dolev–Strong broadcast.
* **Per-round uniform tapes, fixed `(n, t)`, and constants.** Each completed
  round `r < cfg.maxRounds κ` draws a fresh exact fixed-length uniform tape
  `BitString.uniformBits (wRand κ)`; other distributions are not treated. Both `n` and `t` are
  fixed constants, not functions of `κ`. Closeness and emulation require
  `Cset.card ≤ t ∨ Cset = Finset.univ` (`t = n - 1` covers every subset via
  `DolevStrong.card_le_pred_or_eq_univ`), and implicit strict-PPT constants can be exponential in
  `n * (t + 2)` via `DolevStrong.dsGrowthConst` (no `O(n²)` communication bound is claimed).
  Slot-`0` expansion, pointwise bounds, and exactness hold for all `n : ℕ` (including `0`) and
  arbitrary circuit families; word ports, profiles, strict-PPT certificates, execution caps, output
  laws, and emulation require `[NeZero n]`.
* **Uniformity, profiles, and targets.** `reactiveRandProtocolOfDolevStrong_isPPT` needs
  only binary-output `cfg.maxRounds` (`encUnary` to `encNat`); simulator strict PPT, execution caps,
  closed output laws, and emulation need unary-output `cfg.maxRounds` (`encUnary` to `encUnary`).
  Both threshold source profiles restrict general adversaries to `SteadyAdversaryAdmissible`
  (`dummyAdversary` is eligible via `reactiveRandComposeSource_eligible_dummy`) and corruption sets
  to `Cset.card ≤ t ∨ Cset = Finset.univ`. `reactiveRandOfDolevStrongThresholdSource` imposes no
  extra restriction on strict-PPT environments and targets uncapped
  `Computational.Profile.all (reactiveSFEIdealNetPort n)` / `reactiveSFERuntimeTarget`.
  `reactiveRandOfDolevStrongExecCutThresholdSource` adds `HasPolyRequestCost` over all reply
  sequences and targets `reactiveRandExecCutTarget` (`Computational.Profile.execCut`).
  `Computational.ConcreteProfile.ofRuntime` uses reply-cap floor `0` and bounds only `(Z, draw)`.
  Real-side `Computational.ExecCap` and closed strict-PPT real and ideal output laws drop both
  steadiness and the corruption threshold. `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers.
* **Computability.** `reactiveRandProtocolOfDolevStrong` and `reactiveRandSimOfDolevStrong` are
  computable; both threshold source profiles, the reused word ports, and `authGMWWordErr` are
  `noncomputable`.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `reactiveRandProtocolOfDolevStrong`, `reactiveRandSimOfDolevStrong`: computable composed protocol
  and straight-line simulator (built via `reactiveRandComposeSim`).
* `reactiveRandOfDolevStrongThresholdSource`, `reactiveRandOfDolevStrongExecCutThresholdSource`:
  uncapped and `HasPolyRequestCost`-restricted threshold-`t` source profiles (built over
  `reactiveRandComposeSource`).

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `eval_exec_reactiveRandProtocolOfDolevStrong_eq_compose`,
  `eval_exec_reactiveRandOfDolevStrong_eq_of_univ`,
  `advantage_reactiveRandOfDolevStrong_compSim_le`,
  `eval_exec_reactiveRandOfDolevStrong_eq_of_empty`,
  `eval_exec_reactiveRandOfDolevStrong_eq_of_le_one`: slot-`0` expansion, call-independent
  pointwise bound, and exactness (all `n`).
* `reactiveRandProtocolOfDolevStrong_isPPT`, `reactiveRandSimOfDolevStrong_isPPT`: strict-PPT
  certificates (binary `cfg.maxRounds` suffices for the protocol).
* `execCap_and_isPPT_exec_reactiveRandOfDolevStrong_of_cost`: steadiness-free, threshold-free
  real-side `ExecCap` and closed strict-PPT real and ideal output laws.
* `reactiveRandOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le`,
  `reactiveRandOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le`,
  `reactiveRandOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le`: `RuntimeBudget` concrete and
  asymptotic emulation into uncapped `Profile.all`.
* `reactiveRandOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le`,
  `reactiveRandOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le`,
  `reactiveRandOfDolevStrong_execCut_dummy_witness_of_syncBarrier_of_card_le`,
  `reactiveRandOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le`: `RuntimeBudget`
  concrete and asymptotic emulation into `reactiveRandExecCutTarget`.
* `exists_reactiveRandSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le`: single outermost
  compilation of every randomized polynomial-time reactive transition `F`, shared across all `t`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1–6.3: UC context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663): authenticated broadcast background.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin XOR.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Protocol, simulator, and threshold source profiles -/

/-- Library construction (synchronous-barrier intermediate step): computable randomized multi-round
reactive `n`-party SFE protocol composing `reactiveRandHybrid` with
`reactiveSFEProtocolOfDolevStrong` on `reactiveRandDetCfg cfg wRand`. No `fMultiBCWord` or shared
broadcast transcript remains; local ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and
pairwise `fHComMulWord` plus the synchronous `AuthGMWNetQ.finalizeWire` and `AuthGMWNetQ.abort`
barriers remain. -/
@[expose] def reactiveRandProtocolOfDolevStrong (n t : ℕ) (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
      (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfDolevStrongRealR n)) :=
  compose (reactiveRandHybrid n wRand)
    (reactiveSFEProtocolOfDolevStrong n t (reactiveRandDetCfg cfg wRand) C)

/-- Library construction (synchronous-barrier intermediate step): computable straight-line
dummy-adversary simulator for `reactiveRandProtocolOfDolevStrong` against `fReactiveRandSFE`, built
via `reactiveRandComposeSim` (`reactiveRandHonestSim` over `reactiveSFESimOfDolevStrong` when some
party is honest, and `fullCorruptionSim` when all parties are corrupted). -/
@[expose] def reactiveRandSimOfDolevStrong (n t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) :
    Adversary n
      (RoutedNetQ n ReactiveSFEInput
        (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfDolevStrongRealQ n)))
      (RoutedNetR (SFEOutput (List Bool))
        (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfDolevStrongRealR n)))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  reactiveRandComposeSim n cfg wRand
    (reactiveSFEProtocolOfDolevStrong n t (reactiveRandDetCfg cfg wRand) C)
    (reactiveSFESimOfDolevStrong n t (reactiveRandDetCfg cfg wRand) C)

/-- Uncapped threshold-`t` source profile for `reactiveRandProtocolOfDolevStrong`:
`SteadyAdversaryAdmissible` adversaries and static corruption sets
`Cset.card ≤ t ∨ Cset = Finset.univ`, with no extra restriction on strict-PPT environments. -/
@[expose] noncomputable def reactiveRandOfDolevStrongThresholdSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
      (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfDolevStrongRealR n)) AdvQ AdvR :=
  { reactiveRandComposeSource n
      (reactiveSFEComposeNetPort n (authGMWOfDolevStrongCompNetPort n)) ctl with
    tester := fun _ Cset _ => Cset.card ≤ t ∨ Cset = Finset.univ }

/-- Request-cost-bounded threshold-`t` source profile for `reactiveRandProtocolOfDolevStrong`,
strengthening `reactiveRandOfDolevStrongThresholdSource` with `HasPolyRequestCost` over all reply
sequences for emulation into `reactiveRandExecCutTarget`. -/
@[expose] noncomputable def reactiveRandOfDolevStrongExecCutThresholdSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
      (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfDolevStrongRealR n)) AdvQ AdvR :=
  (reactiveRandOfDolevStrongThresholdSource n t ctl).andTester fun _ _ Z =>
    HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z

/-! ### Slot-`0` expansion, call-independent pointwise bound, and exactness (all `n : ℕ`) -/

section Pointwise

variable (n t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) {F : ℕ × List Bool → List Bool}
  {AdvQ AdvR : Type}
  (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
    (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfDolevStrongRealR n)) AdvQ AdvR)

/-- Exact slot-`0` expansion exposing local `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and
pairwise `fHComMulWord` beneath `reactiveRandHybrid` and `reactiveSFEHybrid` (all `n : ℕ`, `t`,
and `Cset`, even above threshold). -/
theorem eval_exec_reactiveRandProtocolOfDolevStrong_eq_compose (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    let detCfg := reactiveRandDetCfg cfg wRand
    let cap := reactiveSFECap n detCfg C
    (exec (reactiveRandProtocolOfDolevStrong n t cfg wRand C) A Cset Z κ z).eval =
      (exec (compose (reactiveRandHybrid n wRand)
        (compose (reactiveSFEHybrid n detCfg C)
          (composeHetFamily (authGMWHybridWordOfBC n cap)
            (singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
              (compose (multiDSHybrid n t (authGMWBCCap n cap) multiBCBitMsgCap)
                (fMultiSyncSigWord n (t + 1) (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol)
              (authGMWSubFamilyWord n cap))))) A Cset Z κ z).eval := by
  intro detCfg cap
  have h1 := eval_exec_reactiveSFEProtocolOfDolevStrong_eq_compose n t detCfg C
    (dummyAdversary n _ _) Cset
    (absorbHybrid Cset (reactiveRandHybrid n wRand) (absorbAdversary Cset A Z)) κ z
  rw [reactiveRandProtocolOfDolevStrong, exec_eq_exec_dummy, exec_compose_dummy, h1,
    ← exec_compose_dummy, ← exec_eq_exec_dummy]

/-- Exact full-corruption simulation (`Cset = Finset.univ`) for every `n : ℕ` (including `n ≥ 2`),
every `t`, and arbitrary `C`, `F`, `A`, and `Z` (no `hCeval` needed), via `fullCorruptionSim`
inside `reactiveRandComposeSim`. -/
theorem eval_exec_reactiveRandOfDolevStrong_eq_of_univ (F : ℕ × List Bool → List Bool)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (reactiveRandProtocolOfDolevStrong n t cfg wRand C) A Finset.univ Z κ z).eval =
      (exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfDolevStrong n t cfg wRand C) A) Finset.univ Z κ z).eval :=
  eval_exec_reactiveRandCompose_eq A Finset.univ Z κ z fun h => absurd rfl h

/-- Synchronous-barrier intermediate step (no broadcast stand-in, retaining synchronous
`AuthGMWNetQ.finalizeWire` and `AuthGMWNetQ.abort` over local ideal `DolevStrong.fMultiSyncSigWord`,
`fMultiHComWord`, and pairwise `fHComMulWord`; neither `Computational.Realizes` nor
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): call-independent pointwise advantage
bound for `Cset.card ≤ t ∨ Cset = Finset.univ` (all `n : ℕ`, unbounded `A` and `Z`). -/
theorem advantage_reactiveRandOfDolevStrong_compSim_le (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (reactiveRandProtocolOfDolevStrong n t cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfDolevStrong n t cfg wRand C) A) Cset Z κ z ≤
      (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ : ℝ≥0) *
        ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) :=
  advantage_reactiveRandCompose_compSim_le A Cset Z κ z fun _ =>
    (advantage_compSim_dummy ..).symm.trans_le
      (advantage_reactiveSFEOfDolevStrong_compSim_le n t _ C (dummyAdversary n _ _) κ hCeval
        hCset _ z)

/-- Exact zero-error simulation when `Cset = ∅`, for every `n : ℕ` (including `0`), every `t`,
arbitrary `C` computing `reactiveRandDetF`, `A`, `Z`, `κ`, and `z`. -/
theorem eval_exec_reactiveRandOfDolevStrong_eq_of_empty (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (exec (reactiveRandProtocolOfDolevStrong n t cfg wRand C) A ∅ Z κ z).eval =
      (exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfDolevStrong n t cfg wRand C) A) ∅ Z κ z).eval :=
  eval_exec_reactiveRandCompose_eq A ∅ Z κ z fun _ => by
    simpa only [exec_compSim, absorbAdversary_dummy] using
      eval_exec_reactiveSFEOfDolevStrong_eq_of_empty_or_univ n t _ C (dummyAdversary n _ _) κ
        hCeval (.inl rfl) _ z

/-- Exact zero-error simulation for `n ≤ 1` (`n = 0` or `n = 1`), for every `t`, every `Cset`,
arbitrary `C` computing `reactiveRandDetF`, `A`, `Z`, `κ`, and `z`. -/
theorem eval_exec_reactiveRandOfDolevStrong_eq_of_le_one {n : ℕ} (hn : n ≤ 1) (t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
      (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfDolevStrongRealR n)) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (exec (reactiveRandProtocolOfDolevStrong n t cfg wRand C) A Cset Z κ z).eval =
      (exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfDolevStrong n t cfg wRand C) A) Cset Z κ z).eval :=
  (corruptSet_empty_or_univ_of_le_one hn Cset).elim
    (fun h0 => h0 ▸ eval_exec_reactiveRandOfDolevStrong_eq_of_empty n t cfg wRand C A κ hCeval Z z)
    fun hu => hu ▸ eval_exec_reactiveRandOfDolevStrong_eq_of_univ n t cfg wRand C A F Z κ z

end Pointwise

/-! ### Uniform strict PPT, concrete and asymptotic emulation, and closed output laws -/

section Emulation

variable (n t : ℕ) [NeZero n] {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) {F : ℕ × List Bool → List Bool}

/-- `reactiveRandProtocolOfDolevStrong` is uniform strict PPT for fixed `n ≥ 1` and `t`, requiring
only binary-output `cfg.maxRounds` (`encUnary` to `encNat`). -/
theorem reactiveRandProtocolOfDolevStrong_isPPT
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    (reactiveRandProtocolOfDolevStrong n t cfg wRand C).IsPPT (reactiveSFEPartyPort n)
      (reactiveRandComposeNetPort n
        (reactiveSFEComposeNetPort n (authGMWOfDolevStrongCompNetPort n))) :=
  reactiveRandHybrid_isPPT_compose n hwR
    (reactiveSFEProtocolOfDolevStrong_isPPT n t (cfg := reactiveRandDetCfg cfg wRand) C hR hwS
      (hwI.unary_add' hwR) hC)

variable (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hwR : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
include hR hwS hwI hwR hC

/-- `reactiveRandSimOfDolevStrong` is uniform strict PPT for fixed `n ≥ 1` and `t` without a
corruption-threshold premise. -/
theorem reactiveRandSimOfDolevStrong_isPPT :
    (reactiveRandSimOfDolevStrong n t cfg wRand C).IsPPT (reactiveSFEIdealNetPort n)
      (reactiveRandComposeRealNetPort n
        (reactiveSFEComposeNetPort n (authGMWOfDolevStrongCompNetPort n))) :=
  reactiveRandComposeSim_isPPT hwI hwR
    (reactiveSFEProtocolOfDolevStrong_isPPT n t C (by polytime) hwS (hwI.unary_add' hwR) hC)
    (reactiveSFESimOfDolevStrong_isPPT n t C hR hwS (hwI.unary_add' hwR) hC)

/-- Steadiness-free, threshold-free real-side `Computational.ExecCap` and closed strict-PPT real
and ideal output laws of the untruncated executions of `reactiveRandProtocolOfDolevStrong`. -/
theorem execCap_and_isPPT_exec_reactiveRandOfDolevStrong_of_cost
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
      (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfDolevStrongRealR n)) AdvQ AdvR}
    (hA : A.IsPPT (reactiveRandComposeRealNetPort n
      (reactiveSFEComposeNetPort n (authGMWOfDolevStrongCompNetPort n))) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveRandComposeRealNetPort n
      (reactiveSFEComposeNetPort n (authGMWOfDolevStrongCompNetPort n))) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n) (reactiveRandComposeNetPort n
          (reactiveSFEComposeNetPort n (authGMWOfDolevStrongCompNetPort n))) ctl
        (reactiveRandProtocolOfDolevStrong n t cfg wRand C) A Cset Z ∧
      IsPPT encBool (fun κ z =>
        exec (reactiveRandProtocolOfDolevStrong n t cfg wRand C) A Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfDolevStrong n t cfg wRand C) A) Cset Z κ z) :=
  execCap_and_isPPT_exec_reactiveRandCompose_of_cost hwI hwR
    (reactiveSFEProtocolOfDolevStrong_isPPT n t C (by polytime) hwS (hwI.unary_add' hwR) hC)
    (reactiveSFESimOfDolevStrong_isPPT n t C hR hwS (hwI.unary_add' hwR) hC)
    hR hwS (computable_reactiveSFE_wOut_of_code n (cfg := reactiveRandDetCfg cfg wRand) hwS hC)
    hF hA hcostA Cset hZ hcostZ

variable (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
  (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
include hCeval

/-- Synchronous-barrier intermediate step (falls short of `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: no broadcast stand-in, retains
synchronous `AuthGMWNetQ.finalizeWire` and `AuthGMWNetQ.abort` over local ideal
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord`,
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible`, uncapped target):
`Computational.RuntimeBudget`-indexed `ConcreteWitness` (reply-cap floor `0`, identity budget map,
call-independent error `authGMWWordErr`). -/
theorem reactiveRandOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
      (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfDolevStrongRealR n)) AdvQ AdvR}
    (hA : (reactiveRandOfDolevStrongThresholdSource n t ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (reactiveRandOfDolevStrongThresholdSource n t ctl) (fun _ => 0))
      (reactiveSFERuntimeTarget n ctl)
      (reactiveRandProtocolOfDolevStrong n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol
      A (compSim (reactiveRandSimOfDolevStrong n t cfg wRand C) A) (fun _ b => b)
      (fun κ _ => authGMWWordErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ) where
  eligible := ⟨hA.2.isPPT_compSim
    (reactiveRandSimOfDolevStrong_isPPT n t C hR hwS hwI hwR hC), trivial⟩
  carry _ _ _ _ _ h := ⟨trivial, h.2⟩
  bound κ _ Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_reactiveRandOfDolevStrong_compSim_le n t cfg wRand C A κ (hCeval κ) h.1 Z z).trans
      (corruptErr_le_authGMWWordErr _ Cset κ)

/-- Synchronous-barrier intermediate step (same restrictions as
`reactiveRandOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le`, not ITM UC [Canetti2020]):
`Computational.RuntimeBudget`-indexed `ConcreteEmulates` into uncapped
`reactiveSFERuntimeTarget`. -/
theorem reactiveRandOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (reactiveRandOfDolevStrongThresholdSource n t ctl) (fun _ => 0))
      (reactiveSFERuntimeTarget n ctl)
      (reactiveRandProtocolOfDolevStrong n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol
      (fun _ b => b)
      (fun κ _ => authGMWWordErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ) :=
  fun _ hA => ⟨_, reactiveRandOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le n t C
    hR hwS hwI hwR hC hCeval ctl hA⟩

/-- Synchronous-barrier intermediate step (same restrictions as
`reactiveRandOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le`, not ITM UC [Canetti2020]):
asymptotic `Computational.EmulatesOn` into uncapped
`Computational.Profile.all (reactiveSFEIdealNetPort n)`. -/
theorem reactiveRandOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveRandOfDolevStrongThresholdSource n t ctl)
      (Computational.Profile.all (reactiveSFEIdealNetPort n))
      (reactiveRandProtocolOfDolevStrong n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol :=
  (reactiveRandOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le n t C hR hwS hwI hwR hC
    hCeval ctl).toEmulatesOn_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (computableInPolyTime_reactiveSFECap_unary n
        (cfg := reactiveRandDetCfg cfg wRand) hR hwS (hwI.unary_add' hwR) hC).polynomiallyBounded

/-- Synchronous-barrier intermediate step (falls short of `Computational.Realizes`,
`Computational.BoundedEmulation`, and ITM UC [Canetti2020]: no broadcast stand-in, retains
synchronous `AuthGMWNetQ.finalizeWire` and `AuthGMWNetQ.abort` over local ideal
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord`,
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible`, `HasPolyRequestCost`
source environments): `Computational.RuntimeBudget`-indexed `ConcreteWitness` into
`reactiveRandExecCutTarget`. -/
theorem reactiveRandOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfDolevStrongRealQ n))
      (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfDolevStrongRealR n)) AdvQ AdvR}
    (hA : (reactiveRandOfDolevStrongExecCutThresholdSource n t ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (reactiveRandOfDolevStrongExecCutThresholdSource n t ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (reactiveRandExecCutTarget n cfg wRand F ctl) (fun _ => 0))
      (reactiveRandProtocolOfDolevStrong n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol
      A (compSim (reactiveRandSimOfDolevStrong n t cfg wRand C) A) (fun _ b => b)
      (fun κ _ => authGMWWordErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ) :=
  have w := reactiveRandOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le n t C
    hR hwS hwI hwR hC hCeval ctl hA
  ⟨w.eligible, fun _ _ Cset _ _ ⟨⟨_, hcost⟩, hr⟩ =>
      ⟨execCap_fReactiveRandSFE_of_cost n cfg wRand F
        (computable_reactiveSFE_wOut_of_code n (cfg := reactiveRandDetCfg cfg wRand) hwS
          hC).polynomiallyBounded w.eligible.1 Cset hcost, hr⟩,
    fun κ b Cset Z draw ⟨⟨hCset, _⟩, hr⟩ => w.bound κ b Cset Z draw ⟨hCset, hr⟩⟩

/-- Synchronous-barrier intermediate step (same restrictions as
`reactiveRandOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le`, not ITM UC
[Canetti2020]): `Computational.RuntimeBudget`-indexed `ConcreteEmulates` into
`reactiveRandExecCutTarget`. -/
theorem reactiveRandOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (reactiveRandOfDolevStrongExecCutThresholdSource n t ctl) (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
        (reactiveRandExecCutTarget n cfg wRand F ctl) (fun _ => 0))
      (reactiveRandProtocolOfDolevStrong n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol
      (fun _ b => b)
      (fun κ _ => authGMWWordErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ) :=
  fun _ hA => ⟨_, reactiveRandOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le n t C
    hR hwS hwI hwR hC hCeval ctl hA⟩

/-- Synchronous-barrier intermediate step (same restrictions as
`reactiveRandOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le`, with no
`SteadyAdversaryAdmissible` premise, not ITM UC [Canetti2020]): direct asymptotic
`Computational.Witness` pairing `dummyAdversary` with `reactiveRandSimOfDolevStrong n t cfg wRand C`
into `reactiveRandExecCutTarget`. -/
theorem reactiveRandOfDolevStrong_execCut_dummy_witness_of_syncBarrier_of_card_le :
    let net := reactiveSFEComposeNetPort n (authGMWOfDolevStrongCompNetPort n)
    let real := reactiveRandComposeRealNetPort n net
    Computational.Witness (reactiveSFEPartyPort n) real
      (reactiveRandOfDolevStrongExecCutThresholdSource n t real)
      (reactiveRandExecCutTarget n cfg wRand F real)
      (reactiveRandProtocolOfDolevStrong n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol
      (dummyAdversary n _ _) (reactiveRandSimOfDolevStrong n t cfg wRand C) := by
  intro net real
  have hS := reactiveRandSimOfDolevStrong_isPPT n t C hR hwS hwI hwR hC
  have hw := (reactiveRandOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le n t C
      hR hwS hwI hwR hC hCeval real
      (reactiveRandComposeSource_eligible_dummy n net)).toWitness_runtime (.const 0) fun _ _ =>
    negligible_authGMWWordErr n (computableInPolyTime_reactiveSFECap_unary n
      (cfg := reactiveRandDetCfg cfg wRand) hR hwS (hwI.unary_add' hwR) hC).polynomiallyBounded
  exact ⟨⟨hS, trivial⟩, fun Cset _ ⟨hZ, _, hcost⟩ => ⟨hZ, execCap_fReactiveRandSFE_of_cost n cfg
      wRand F (computable_reactiveSFE_wOut_of_code n (cfg := reactiveRandDetCfg cfg wRand) hwS
        hC).polynomiallyBounded hS Cset hcost⟩,
    fun Cset Z hZ => (hw.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun _ _ => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Synchronous-barrier intermediate step (same restrictions as
`reactiveRandOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le`, not ITM UC
[Canetti2020]): asymptotic `Computational.EmulatesOn` into `reactiveRandExecCutTarget`. -/
theorem reactiveRandOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveRandOfDolevStrongExecCutThresholdSource n t ctl)
      (reactiveRandExecCutTarget n cfg wRand F ctl)
      (reactiveRandProtocolOfDolevStrong n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol :=
  (reactiveRandOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le n t C hR hwS hwI
    hwR hC hCeval ctl).toEmulatesOn_runtime (.const 0) fun _ _ =>
      negligible_authGMWWordErr n (computableInPolyTime_reactiveSFECap_unary n
        (cfg := reactiveRandDetCfg cfg wRand) hR hwS (hwI.unary_add' hwR) hC).polynomiallyBounded

end Emulation

/-! ### Single outermost compilation for randomized polynomial-time reactive transitions -/

/-- Synchronous-barrier intermediate step (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, an OT-only or point-to-point-channel realization, and ITM UC
[Canetti2020]): **broadcast-free randomized multi-round reactive polynomial-time `n`-party SFE over
threshold Dolev–Strong**, eliminating `fMultiBCWord` and the shared broadcast transcript while
retaining monolithic synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated
`AuthGMWNetQ.abort` barriers over local non-global ideal `DolevStrong.fMultiSyncSigWord`,
`fMultiHComWord`, and pairwise `fHComMulWord`, with fresh uniform per-round tapes
`BitString.uniformBits (wRand κ)`, fixed `n ≥ 1`, per-`t` strict-PPT constants potentially
exponential in `n * (t + 2)`, static corruption `Cset.card ≤ t ∨ Cset = Finset.univ`,
`SteadyAdversaryAdmissible` adversaries, `HasPolyRequestCost` environments for `Profile.execCut`,
and zero computational hardness assumptions.

Compiles `reactiveRandDetF n cfg wRand F` **once** (via `exists_reactiveSFECircuitFamily`) into a
single uniform circuit family `C` shared across all `t`, `ctl`, `A`, `Cset`, `Z`, and `draw`. -/
theorem exists_reactiveRandSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le (n : ℕ) [NeZero n]
    {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand),
      let pp := reactiveSFEPartyPort n
      let net := reactiveSFEComposeNetPort n (authGMWOfDolevStrongCompNetPort n)
      let real := reactiveRandComposeRealNetPort n net
      let ideal := (fReactiveRandSFE n cfg wRand F).toProtocol
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false) ∧
      Negligible (authGMWWordErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C)) ∧
      ∀ t : ℕ,
        let π := reactiveRandProtocolOfDolevStrong n t cfg wRand C
        let D := reactiveRandSimOfDolevStrong n t cfg wRand C
        π.IsPPT pp (reactiveRandComposeNetPort n net) ∧
        D.IsPPT (reactiveSFEIdealNetPort n) real ∧
        Computational.Witness pp real (reactiveRandOfDolevStrongExecCutThresholdSource n t real)
          (reactiveRandExecCutTarget n cfg wRand F real) π ideal (dummyAdversary n _ _) D ∧
        ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
          Computational.EmulatesOn pp ctl (reactiveRandOfDolevStrongThresholdSource n t ctl)
            (Computational.Profile.all (reactiveSFEIdealNetPort n)) π ideal ∧
          Computational.EmulatesOn pp ctl (reactiveRandOfDolevStrongExecCutThresholdSource n t ctl)
            (reactiveRandExecCutTarget n cfg wRand F ctl) π ideal ∧
          (∀ A, (reactiveRandOfDolevStrongThresholdSource n t ctl).Eligible ctl A →
            Computational.ConcreteWitness
              (Computational.ConcreteProfile.ofRuntime pp ctl
                (reactiveRandOfDolevStrongThresholdSource n t ctl) (fun _ => 0))
              (reactiveSFERuntimeTarget n ctl) π ideal A (compSim D A) (fun _ b => b)
              (fun κ _ => authGMWWordErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ) ∧
            Computational.ConcreteWitness
              (Computational.ConcreteProfile.ofRuntime pp ctl
                (reactiveRandOfDolevStrongExecCutThresholdSource n t ctl) (fun _ => 0))
              (Computational.ConcreteProfile.ofRuntime pp ctl
                (reactiveRandExecCutTarget n cfg wRand F ctl) (fun _ => 0))
              π ideal A (compSim D A) (fun _ b => b)
              (fun κ _ => authGMWWordErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ)) ∧
          ∀ A, A.IsPPT real ctl → AdversaryRequestCostBounded real ctl A →
            ∀ Cset Z, Z.IsPPT pp ctl → HasPolyRequestCost pp ctl Z →
              Computational.ExecCap pp (reactiveRandComposeNetPort n net) ctl π A Cset Z ∧
              IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
              IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  have hwI' := hwI.unary_add' hwR
  obtain ⟨C, hcode, hCeval⟩ :=
    exists_reactiveSFECircuitFamily n (cfg := reactiveRandDetCfg cfg wRand)
      hwS hwI' hwO (computable_reactiveRandDetF n hwS hwI hwR hF)
  have hRB : ComputableInPolyTime cfg.maxRounds encUnary encNat := by polytime
  have hneg := negligible_authGMWWordErr n (computableInPolyTime_reactiveSFECap_unary n
    (cfg := reactiveRandDetCfg cfg wRand) hR hwS hwI' hcode).polynomiallyBounded
  exact ⟨C, hcode, hCeval, hneg, fun t =>
    ⟨reactiveRandProtocolOfDolevStrong_isPPT n t C hRB hwS hwI hwR hcode,
      reactiveRandSimOfDolevStrong_isPPT n t C hR hwS hwI hwR hcode,
      reactiveRandOfDolevStrong_execCut_dummy_witness_of_syncBarrier_of_card_le n t C
        hR hwS hwI hwR hcode hCeval,
      fun ctl =>
        ⟨reactiveRandOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le n t C hR hwS hwI hwR
            hcode hCeval ctl,
          reactiveRandOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le n t C hR hwS hwI
            hwR hcode hCeval ctl,
          fun _ hA => ⟨reactiveRandOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le n t C
              hR hwS hwI hwR hcode hCeval ctl hA,
            reactiveRandOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le n t C
              hR hwS hwI hwR hcode hCeval ctl hA⟩,
          fun _ hA hcostA Cset _ hZ hcostZ =>
            execCap_and_isPPT_exec_reactiveRandOfDolevStrong_of_cost n t C hR hwS hwI hwR hcode
              hF hA hcostA Cset hZ hcostZ⟩⟩⟩

/-! ### Inline non-vacuity, boundary, and echo-doubling separation witnesses -/

/-- Threshold-guard boundary at `n = 3`: for an interactive `z`-reading `HasPolyRequestCost`
environment, `t = 1` admits `{1}` and `Finset.univ` and rejects `{0, 1}`, while `t = 2` admits
every subset. -/
private example :
    let pp := reactiveSFEPartyPort 3
    let np := reactiveRandComposeRealNetPort 3
      (reactiveSFEComposeNetPort 3 (authGMWOfDolevStrongCompNetPort 3))
    let Z : Environment 3 ReactiveSFEInput (SFEOutput (List Bool)) _ _ := fun _ z =>
      (fun o => o.isSome || z.headD false) <$> queryParty 0 (.query 0)
    (reactiveRandOfDolevStrongExecCutThresholdSource 3 1 np).Tests pp np
      (dummyAdversary 3 _ _) {1} Z ∧
    (reactiveRandOfDolevStrongExecCutThresholdSource 3 1 np).Tests pp np
      (dummyAdversary 3 _ _) Finset.univ Z ∧
    ¬ (reactiveRandOfDolevStrongThresholdSource 3 1 np).Tests pp np
      (dummyAdversary 3 _ _) {0, 1} Z ∧
    ∀ Cset, (reactiveRandOfDolevStrongExecCutThresholdSource 3 2 np).Tests pp np
      (dummyAdversary 3 _ _) Cset Z := by
  intro pp np Z
  have _ := pp.replyDecoder.computableInPolyTime
  have hZ : Z.IsPPT pp np := ((IsOraclePPTOn.query_take (Operation := Unit ⊕ Unit) (.inl ())
    (.const (pp.query (0, .query 0)))
    (by fun_prop : ComputableInPolyTime EnvParam.replyBound _ _)).map_with
    (f := fun e u => (pp.replyDecoder.decode u).isSome || e.aux.headD false)
    (by realize_ppt)).of_eq fun _ => rfl
  have hcost : HasPolyRequestCost pp np Z := ⟨fun _ => (pp.query (0, .query 0)).length + 1,
    .const _, fun _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩
  exact ⟨⟨hZ, .inl (by decide), hcost⟩, ⟨hZ, .inr rfl, hcost⟩,
    fun ⟨_, ht1⟩ => ht1.elim (by decide) (by decide),
    fun Cset => ⟨hZ, card_le_pred_or_eq_univ Cset, hcost⟩⟩

/-- Non-vacuity witness on a 3-party growing-round stateful XOR-latch (`maxRounds κ = κ + 1`,
`wRand = 1`): single-compilation `Profile.execCut` emulation at `t = 1` plus threshold-free
real/ideal `IsPPT` output laws at above-threshold `{0, 1}`. -/
private example :
    let cfg : ReactiveSFEParams := ⟨(· + 1), fun _ => 1, fun _ => 1, fun _ => 1⟩
    let F : ℕ × List Bool → List Bool := fun p => [xor (p.2.getD 0 false) (p.2.getD 4 false)]
    let net := reactiveSFEComposeNetPort 3 (authGMWOfDolevStrongCompNetPort 3)
    let np := reactiveRandComposeRealNetPort 3 net
    let Z : Environment 3 ReactiveSFEInput (SFEOutput (List Bool)) _ _ := fun _ _ => pure true
    ∃ C, let π := reactiveRandProtocolOfDolevStrong 3 1 cfg (fun _ => 1) C
      let D := compSim (reactiveRandSimOfDolevStrong 3 1 cfg (fun _ => 1) C) (dummyAdversary 3 _ _)
      Computational.EmulatesOn (reactiveSFEPartyPort 3) np
        (reactiveRandOfDolevStrongExecCutThresholdSource 3 1 np)
        (reactiveRandExecCutTarget 3 cfg (fun _ => 1) F np) π
        (fReactiveRandSFE 3 cfg (fun _ => 1) F).toProtocol ∧
      IsPPT encBool (fun κ z => exec π (dummyAdversary 3 _ _) {0, 1} Z κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (fReactiveRandSFE 3 cfg (fun _ => 1) F).toProtocol D {0, 1} Z κ z) := by
  intro cfg F net np Z
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hb := ComputableInPolyTime.snd encUnary encBits
  obtain ⟨C, _, _, _, ht⟩ :=
    exists_reactiveRandSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le 3 (cfg := cfg)
      (wRand := fun _ => 1) (by realize_ppt [cfg]) h1 h1 h1 h1
      ((ComputableInPolyTime.bool_xor.comp ((hb.bitsGetDWithInput (.const 0) false).prod
        (hb.bitsGetDWithInput (.const 4) false))).of_enc_eq (encD := encBits) fun _ => rfl)
  obtain ⟨_, _, _, hctl⟩ := ht 1
  obtain ⟨_, hEm, _, hLaws⟩ := hctl np
  obtain ⟨hA, hst⟩ := reactiveRandComposeSource_eligible_dummy 3 net
  exact ⟨C, hEm, (hLaws _ hA hst.requestCostBounded {0, 1} Z
    (ComputableInPolyTime.const true).isOraclePPTOn
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩).2⟩

/-- Boundary and quantitative witness: `n = 1` (`t = 0`) and `n = 3` (`Finset.univ`, no `hCeval`)
exactness, non-vacuous error `0 < authGMWWordErr 3 ... 12 < 1`, and binary-`maxRounds`
(`2 ^ κ`) real protocol strict PPT. -/
private example (κ : ℕ) (Cset1 : Finset (Fin 1)) (z : List Bool) :
    let cfg : ReactiveSFEParams := ⟨fun _ => 2, fun _ => 1, fun _ => 1, fun _ => 1⟩
    let expCfg : ReactiveSFEParams := { cfg with maxRounds := fun κ => 2 ^ κ }
    let F1 : ℕ × List Bool → List Bool := fun p => [p.2.getD 0 false, p.2.getD 0 false]
    let C1 : ReactiveSFECircuitFamily 1 (reactiveRandDetCfg cfg (fun _ => 1)) := fun _ =>
      ⟨.empty, fun _ => .input ⟨0, Nat.succ_pos _⟩⟩
    let C3 : ReactiveSFECircuitFamily 3 (reactiveRandDetCfg cfg (fun _ => 1)) := fun _ =>
      ⟨.empty, fun _ => .input ⟨0, Nat.succ_pos _⟩⟩
    (exec (reactiveRandProtocolOfDolevStrong 1 0 cfg (fun _ => 1) C1) (dummyAdversary 1 _ _) Cset1
        (fun _ _ => pure true) κ z).eval =
      (exec (fReactiveRandSFE 1 cfg (fun _ => 1) F1).toProtocol
        (compSim (reactiveRandSimOfDolevStrong 1 0 cfg (fun _ => 1) C1)
          (dummyAdversary 1 _ _)) Cset1 (fun _ _ => pure true) κ z).eval ∧
    (exec (reactiveRandProtocolOfDolevStrong 3 1 cfg (fun _ => 1) C3) (dummyAdversary 3 _ _)
        Finset.univ (fun _ _ => pure true) κ z).eval =
      (exec (fReactiveRandSFE 3 cfg (fun _ => 1) Prod.snd).toProtocol
        (compSim (reactiveRandSimOfDolevStrong 3 1 cfg (fun _ => 1) C3) (dummyAdversary 3 _ _))
        Finset.univ (fun _ _ => pure true) κ z).eval ∧
    (0 < authGMWWordErr 3 (reactiveSFECap 3 (reactiveRandDetCfg cfg (fun _ => 1)) C3) 12 ∧
      authGMWWordErr 3 (reactiveSFECap 3 (reactiveRandDetCfg cfg (fun _ => 1)) C3) 12 < 1) ∧
    (reactiveRandProtocolOfDolevStrong 3 1 expCfg (fun _ => 1) C3).IsPPT (reactiveSFEPartyPort 3)
      (reactiveRandComposeNetPort 3
        (reactiveSFEComposeNetPort 3 (authGMWOfDolevStrongCompNetPort 3))) := by
  intro cfg expCfg F1 C1 C3
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  refine ⟨eval_exec_reactiveRandOfDolevStrong_eq_of_le_one le_rfl 0 cfg _ C1 κ
      (fun _ j => by fin_cases j <;> rfl) (dummyAdversary 1 _ _) Cset1 _ z,
    eval_exec_reactiveRandOfDolevStrong_eq_of_univ 3 1 cfg _ C3 _ Prod.snd _ κ z, ?_,
    reactiveRandProtocolOfDolevStrong_isPPT 3 1 (cfg := expCfg) C3 .binary_two_pow h1 h1 h1
      (.const (C3 0).code)⟩
  rw [authGMWWordErr, reactiveSFECap, reactiveSFECodeStride_eq]
  simp only [reactiveRandDetCfg, cfg, C3]
  norm_num

/-- Echo-doubling separation: `(dynDoublingAdv, dynFeedbackEnv)` is admitted by uncapped
`reactiveRandOfDolevStrongThresholdSource`, yet fails `HasPolyRequestCost`,
`reactiveRandOfDolevStrongExecCutThresholdSource`, real `ExecCap`, `reactiveRandExecCutTarget`,
and any `Computational.Witness` from the uncapped threshold source into
`reactiveRandExecCutTarget`. -/
private example (n t : ℕ) [NeZero n] (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (F : ℕ × List Bool → List Bool) {Cset : Finset (Fin n)}
    (hCset : Cset.card ≤ t ∨ Cset = Finset.univ) :
    let pp := reactiveSFEPartyPort n
    let net := reactiveSFEComposeNetPort n (authGMWOfDolevStrongCompNetPort n)
    let src := reactiveRandOfDolevStrongThresholdSource n t dynEchoBitsPort
    let ecSrc := reactiveRandOfDolevStrongExecCutThresholdSource n t dynEchoBitsPort
    let π := reactiveRandProtocolOfDolevStrong n t cfg wRand C
    let A := dynDoublingAdv n
      (RoutedNetQ n ReactiveSFEInput
        (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfDolevStrongRealQ n)))
      (RoutedNetR (SFEOutput (List Bool))
        (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfDolevStrongRealR n)))
    let Z := dynFeedbackEnv n ReactiveSFEInput (SFEOutput (List Bool))
    let S := compSim (reactiveRandSimOfDolevStrong n t cfg wRand C) A
    let tgt := reactiveRandExecCutTarget n cfg wRand F dynEchoBitsPort
    src.Eligible dynEchoBitsPort A ∧ src.Tests pp dynEchoBitsPort A Cset Z ∧
    ¬ HasPolyRequestCost pp dynEchoBitsPort Z ∧ ¬ ecSrc.Tests pp dynEchoBitsPort A Cset Z ∧
    ¬ Computational.ExecCap pp (reactiveRandComposeNetPort n net) dynEchoBitsPort π A Cset Z ∧
    ¬ tgt.Tests pp dynEchoBitsPort S Cset Z ∧
    ¬ Nonempty (Computational.Witness pp dynEchoBitsPort src tgt π
        (fReactiveRandSFE n cfg wRand F).toProtocol A S) := by
  intro pp net src ecSrc π A Z S tgt
  have hA := dynDoublingAdv_isPPT n (reactiveRandComposeRealNetPort n net)
  have hnoA := not_adversaryCap_dynFeedbackEnv pp (reactiveRandComposeRealNetPort n net)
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
