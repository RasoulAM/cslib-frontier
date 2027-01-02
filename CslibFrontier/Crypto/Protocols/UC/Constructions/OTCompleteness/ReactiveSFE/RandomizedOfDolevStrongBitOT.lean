/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfDolevStrongBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Functionality
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Simulation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Broadcast-Free Randomized Multi-Round Reactive `n`-Party SFE over Dolev-Strong and Bit OT

*(No `fMultiBCWord` or shared `pub` transcripts; monolithic synchronous `finalizeWire`/`abort`
barriers remain.)*

Original library composition (no cited external theorem; intermediate step toward `#1212`, `#5285`,
and `#10521`) composing `reactiveRandHybrid` (`ReactiveSFE.Randomized`) with
`reactiveSFEProtocolOfDolevStrongBitOT` (`ReactiveSFE.OfDolevStrongBitOT`) for the coin-XOR
transition `reactiveRandDetF n cfg wRand F`. For fixed `n ≥ 1` and `t`, the computable protocol
`reactiveRandProtocolOfDolevStrongBitOT` realizes arbitrary randomized reactive polynomial-time
functionalities `fReactiveRandSFE n cfg wRand F` under profile-restricted `Computational.EmulatesOn`
for `SteadyAdversaryAdmissible` adversaries, static `Cset.card ≤ t ∨ Cset = Finset.univ`, and either
downward-closed `Cset` / `z`-uniform polynomial call bounds (`Profile.all`) or `HasPolyRequestCost`
environments (`Profile.execCut`), with zero hardness assumptions relative to the local ideal
`(DolevStrong.fMultiSyncSigWord, fot Bool)` hybrid model. Expanding both
`DolevStrong.multiDSWordProtocol` slots
(`eval_exec_reactiveRandProtocolOfDolevStrongBitOT_eq_compose`) leaves only two local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` (no `fMultiBCWord`,
shared broadcast transcript, `fAuthGMWWord`, `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`,
`fHCom2Word`, or `fMulOTWord`). Because `reactiveRandHybrid` makes `≤ 1` external query per
activation (`ProbOracleComp.IsQueryBounded`, private coins uncharged),
`reactiveRandOfDolevStrongBitOTErr` adds zero call overhead, and `fullCorruptionSim` makes
`Cset = Finset.univ` exact (`ProbComp.eval` equality) for all `n : ℕ` without `hCeval`.

## Model boundary

Intermediate step toward `#1212` (neither unrestricted `Computational.Realizes` nor
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]) in this library's constant-party,
single-session, static-corruption, pull-based, monolithic-state, uniform strict-PPT word-port UC
model. The suffix `_of_syncBarrier_of_card_le` marks retained synchronous barriers and threshold.

* **Synchronous barriers and local hybrids (`#1212`).** `authGMWHybridWordOfBC` retains monolithic
  `AuthGMWNetQ.finalizeWire` (`i ∈ Cset` branching, implicit `mpGMWPairLinIn` relay, `setReadyAll`)
  and `Finset.Nonempty`-gated `AuthGMWNetQ.abort`; slot `1` retains `Finset.Nonempty`-gated
  `MultiHComNetQ.abort`. Both `DolevStrong.fMultiSyncSigWord` instances (`t + 1` rounds, 1-bit cap)
  and pairwise bidirectional `fot Bool` sessions are local (non-global, simulator-emulated),
  authenticated channels are inline, and challenge deliveries accept adversary-supplied bit lists.
* **Uniform tapes, `(n, t)`, uniformity, and boundaries (`#1212`, `#5285`).** Each completed round
  draws `BitString.uniformBits (wRand κ)` (no non-dyadic distributions). `n` and `t` are fixed
  constants; closeness requires `Cset.card ≤ t ∨ Cset = Finset.univ` (`t = n - 1` covers all
  subsets via `DolevStrong.card_le_pred_or_eq_univ`), and strict-PPT constants can be exponential in
  `n * (t + 2)` (`DolevStrong.dsGrowthConst`). Strict-PPT, execution-cap, output-law, and emulation
  theorems require unary `cfg.maxRounds` (`encUnary` to `encUnary`) because
  `authGMWWordProtocolOfDolevStrongBitOT` (unary `reactiveSFECap`) and `fReactiveRandSFE_isPPT`
  (pre-allocated tape placeholders) scale linearly in `cfg.maxRounds κ`; fixed-`C` theorems derive
  `cfg.wOut` uniformity from `hwS` and `hC`. Expansion, pointwise bounds, `Finset.univ` / `n ≤ 1`
  exactness, and negligibility hold for all `n : ℕ` (including `0`); word-port, strict-PPT, and
  emulation theorems need `[NeZero n]`. At `Cset = ∅` (`n ≥ 2`), `pairCount n` committed-AND terms
  remain.
* **Profiles and computability (`#5293`, `#10521`).** Source profiles require
  `SteadyAdversaryAdmissible` (`dummyAdversary` is eligible). Uncapped `Profile.all` /
  `reactiveSFECallTarget` sources require downward-closed `Cset` or `ProbOracleComp.IsQueryBounded`;
  `ExecCutSource` uses `HasPolyRequestCost` (excluding reply-feedback environments) into
  `reactiveRandExecCutTarget` (`Profile.execCut`). Real-side `ExecCap` and closed `IsPPT encBool`
  output laws drop steadiness and threshold (needing `hF` for the ideal law). `Computational.Close`
  quantifies over uniform strict-PPT samplers. Protocol, simulator, and `CallSource` are computable;
  ports, error, and `Profile`s are `noncomputable`.

## Main definitions

In `Cslib.Crypto.Protocols.UC`: `ReactiveRandOfDolevStrongBitOTNetQ`,
`ReactiveRandOfDolevStrongBitOTNetR`, `reactiveRandOfDolevStrongBitOTNetPort`,
`reactiveRandOfDolevStrongBitOTRealNetPort`, `reactiveRandProtocolOfDolevStrongBitOT`,
`reactiveRandSimOfDolevStrongBitOT`, `reactiveRandOfDolevStrongBitOTErr`,
`reactiveRandOfDolevStrongBitOTSource`, `reactiveRandOfDolevStrongBitOTCallSource`, and
`reactiveRandOfDolevStrongBitOTExecCutSource`.

## Main results

In `Cslib.Crypto.Protocols.UC`: `reactiveRandOfDolevStrongBitOTExecCutSource_eligible_dummy`,
`reactiveRandProtocolOfDolevStrongBitOT_isPPT`, `reactiveRandSimOfDolevStrongBitOT_isPPT`,
`eval_exec_reactiveRandProtocolOfDolevStrongBitOT_eq_compose`,
`eval_exec_reactiveRandOfDolevStrongBitOT_eq_of_univ`,
`advantage_reactiveRandOfDolevStrongBitOT_compSim_le`,
`advantage_reactiveRandOfDolevStrongBitOT_compSim_le_of_exact`,
`advantage_reactiveRandOfDolevStrongBitOT_compSim_le_of_empty`,
`eval_exec_reactiveRandOfDolevStrongBitOT_eq_of_le_one`,
`negligible_reactiveRandOfDolevStrongBitOTErr`,
`reactiveRandOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le`,
`reactiveRandOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le`,
`reactiveRandOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le`,
`execCap_reactiveRandProtocolOfDolevStrongBitOT_of_cost`,
`reactiveRandOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le`,
`reactiveRandOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le`,
`reactiveRandOfDolevStrongBitOT_emulatesOn_execCut_of_syncBarrier_of_card_le`,
`isPPT_real_exec_reactiveRandOfDolevStrongBitOT_of_cost`,
`isPPT_ideal_exec_reactiveRandOfDolevStrongBitOT_of_cost`, and
`exists_reactiveRandSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le`.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1–6.3: UC context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707).
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Wire types, ports, protocol, simulator, error bound, and source profiles -/

/-- Raw network queries of `reactiveRandProtocolOfDolevStrongBitOT`. -/
abbrev ReactiveRandOfDolevStrongBitOTNetQ (n : ℕ) : Type :=
  Unit ⊕ RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n)

/-- Raw network replies of `reactiveRandProtocolOfDolevStrongBitOT`. -/
abbrev ReactiveRandOfDolevStrongBitOTNetR (n : ℕ) : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)

/-- Raw network word port of `reactiveRandProtocolOfDolevStrongBitOT` (`n ≥ 1`, `t`-free). -/
noncomputable abbrev reactiveRandOfDolevStrongBitOTNetPort (n : ℕ) [NeZero n] :
    WordPort (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (reactiveSFEOfDolevStrongBitOTRealNetPort n)

/-- Statically routed real-world network word port of `reactiveRandProtocolOfDolevStrongBitOT`
(`n ≥ 1`, independent of `t`). -/
noncomputable abbrev reactiveRandOfDolevStrongBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n ReactiveSFEInput (ReactiveRandOfDolevStrongBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfDolevStrongBitOTNetR n)) :=
  WordPort.sum (reactiveSFEPartyPort n) (reactiveRandOfDolevStrongBitOTNetPort n)

/-- Computable randomized multi-round reactive `n`-party SFE protocol over two separate local
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool`, composing
`reactiveRandHybrid n wRand` with `reactiveSFEProtocolOfDolevStrongBitOT` (retains synchronous
barriers of `ReactiveSFE.OfDolevStrongBitOT`; no broadcast stand-in). -/
@[expose] def reactiveRandProtocolOfDolevStrongBitOT (n t : ℕ) (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) :=
  compose (reactiveRandHybrid n wRand)
    (reactiveSFEProtocolOfDolevStrongBitOT n t (reactiveRandDetCfg cfg wRand) C)

/-- Computable straight-line dummy-adversary simulator for `reactiveRandProtocolOfDolevStrongBitOT`
against `fReactiveRandSFE` (`reactiveRandHonestSim` over `reactiveSFESimOfDolevStrongBitOT` when
some party is honest; `fullCorruptionSim` at `Finset.univ`). -/
@[expose] def reactiveRandSimOfDolevStrongBitOT (n t : ℕ) (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) :
    Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveRandOfDolevStrongBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfDolevStrongBitOTNetR n))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  fullCorruptionSim (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
    (compSim (reactiveRandHonestSim n cfg wRand)
      (hybridSim (reactiveSFESimOfDolevStrongBitOT n t (reactiveRandDetCfg cfg wRand) C)))

/-- External-call-indexed statistical error of `reactiveRandProtocolOfDolevStrongBitOT` at `q`
external calls (independent of `t`, zero call overhead from `reactiveRandHybrid`). -/
@[expose] noncomputable def reactiveRandOfDolevStrongBitOTErr (n : ℕ) (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (κ q : ℕ) : ℝ≥0 :=
  reactiveSFEOfDolevStrongBitOTErr n (reactiveRandDetCfg cfg wRand) C κ q

/-- Uncapped threshold-`t` asymptotic source profile: `SteadyAdversaryAdmissible` adversaries
(`#5293`), `Cset.card ≤ t ∨ Cset = Finset.univ`, and downward-closed `Cset` or a `z`-uniform
polynomial external-call bound on `absorbAdversary Cset A Z` (`ProbOracleComp.IsQueryBounded`). -/
@[expose] noncomputable def reactiveRandOfDolevStrongBitOTSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n)
      AdvQ AdvR where
  network := reactiveRandOfDolevStrongBitOTRealNetPort n
  adversary := SteadyAdversaryAdmissible (reactiveRandOfDolevStrongBitOTRealNetPort n) ctl
  tester A Cset Z := (Cset.card ≤ t ∨ Cset = Finset.univ) ∧
    ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
      ∃ pZ : Polynomial ℕ, ∀ κ z,
        ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) (pZ.eval κ))

/-- Computable external-call-indexed concrete source profile: `SteadyAdversaryAdmissible`
adversaries, `Cset.card ≤ t ∨ Cset = Finset.univ`, and downward-closed `Cset` or `q` external calls
of `absorbAdversary Cset A Z` on the support of `draw κ`. -/
@[expose] def reactiveRandOfDolevStrongBitOTCallSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n)
      AdvQ AdvR ℕ where
  adversary := (reactiveRandOfDolevStrongBitOTSource n t ctl).Eligible ctl
  tester κ q A Cset Z draw := (Cset.card ≤ t ∨ Cset = Finset.univ) ∧
    ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) ∨
      ∀ z ∈ (draw κ).eval.support,
        ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q)

/-- Execution-capped threshold-`t` source profile: `SteadyAdversaryAdmissible` (`#5293`),
`HasPolyRequestCost` (`#10521`), and `Cset.card ≤ t ∨ Cset = Finset.univ`. -/
@[expose] noncomputable def reactiveRandOfDolevStrongBitOTExecCutSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n)
      AdvQ AdvR :=
  { reactiveRandOfDolevStrongBitOTSource n t ctl with
    tester := fun _ Cset Z =>
      HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z ∧ (Cset.card ≤ t ∨ Cset = Finset.univ) }

/-- `dummyAdversary` is eligible in `reactiveRandOfDolevStrongBitOTExecCutSource` (and
definitionally in `Source` and `CallSource`) over `reactiveRandOfDolevStrongBitOTRealNetPort n`. -/
theorem reactiveRandOfDolevStrongBitOTExecCutSource_eligible_dummy (n t : ℕ) [NeZero n] :
    (reactiveRandOfDolevStrongBitOTExecCutSource n t
      (reactiveRandOfDolevStrongBitOTRealNetPort n)).Eligible
      (reactiveRandOfDolevStrongBitOTRealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### Dual-slot expansion, pointwise bounds, exactness, and negligibility (all `n : ℕ`) -/

private theorem isExtQueryBounded_absorbHybrid_reactiveRandHybrid (n : ℕ) (wRand : ℕ → ℕ)
    {NQ NR : Type} (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ RoutedNetQ n ReactiveSFEInput NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) NR))}
    {κ q : ℕ} {z : List Bool} (hq : ProbOracleComp.IsQueryBounded (Z κ z) q) :
    ProbOracleComp.IsQueryBounded (absorbHybrid Cset (reactiveRandHybrid n wRand) Z κ z) q := by
  let P := hybridWrap (NQ := RoutedNetQ n ReactiveSFEInput NQ)
    (NR := RoutedNetR (SFEOutput (List Bool)) NR) (reactiveRandHybrid n wRand κ Cset)
  have hparty (i : Fin n) (x : ReactiveSFEInput) (s : P.State) :
      ProbOracleComp.IsQueryBounded ((P.handle (.inl (i, x))).run s) 1 := by
    refine (hybridWrap_handle_inl _ (i, x) s).symm ▸ (?_ : ProbOracleComp.IsQueryBounded
      (((reactiveRandHybrid n wRand κ Cset).handle (.inl (i, x))).run s) 1).interpret fun
        | .inl _ => OracleComp.IsCostBounded.query _
        | .inr _ => ProbOracleComp.IsQueryBounded.query _
    change ProbOracleComp.IsQueryBounded
      (((reactiveRandHybrid n wRand κ Cset).handle (.inl (i, x))).run PUnit.unit) 1
    cases x with
    | input r v =>
      rw [show ((reactiveRandHybrid n wRand κ Cset).handle
          (.inl (i, ReactiveSFEInput.input r v))).run PUnit.unit = _ from StateT.run_lift _ _]
      exact ((ProbOracleComp.IsQueryBounded.sample _).bind fun t =>
        ProbOracleComp.IsQueryBounded.query (spec := partySpec n _ _)
          (i, ReactiveSFEInput.input r (v ++ t))).bind fun _ => .pure _ 0
    | query r =>
      rw [show ((reactiveRandHybrid n wRand κ Cset).handle
          (.inl (i, ReactiveSFEInput.query r))).run PUnit.unit = _ from StateT.run_lift _ _]
      exact (ProbOracleComp.IsQueryBounded.query (spec := partySpec n _ _)
        (i, ReactiveSFEInput.query r)).bind fun _ => .pure _ 0
  have hM : (routeCorrupt Cset P).IsExtQueryBounded 1 := by
    rintro (⟨i, x⟩ | ⟨i, x⟩ | ⟨⟩ | sq) s
    · refine (routeCorrupt_handle_inl Cset P i x s).symm ▸ ?_
      split_ifs
      · exact .pure _ _
      · exact hparty i x s
    · refine (routeCorrupt_handle_inr_inl Cset P i x s).symm ▸ ?_
      split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hparty i x s)
      · exact .pure _ _
    · exact (routeCorrupt_handle_inr_inr Cset P (.inl ()) s).symm ▸
        (OracleComp.isCostBounded_map_iff _ _ _).mpr ((hybridWrap_handle_inr_inl _ () s).symm ▸
          (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _))
    · exact (routeCorrupt_handle_inr_inr Cset P (.inr sq) s).symm ▸
        (OracleComp.isCostBounded_map_iff _ _ _).mpr ((hybridWrap_handle_inr_inr _ sq s).symm ▸
          (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
  simpa only [absorbHybrid, Nat.one_mul] using Machine.isExtQueryBounded_link hM hq

section Pointwise

variable (n t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))

/-- Exact dual-slot expansion exposing both local `DolevStrong.fMultiSyncSigWord` slots alongside
`multiHComPairSubsOfBitOT` and `hComMulWordProtocolOfBitOT` (over local `fot Bool`) beneath
`reactiveRandHybrid` and `reactiveSFEHybrid` (all `n : ℕ`, no threshold premise). -/
theorem eval_exec_reactiveRandProtocolOfDolevStrongBitOT_eq_compose {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    let detCfg := reactiveRandDetCfg cfg wRand
    let cap := reactiveSFECap n detCfg C
    (exec (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C) A Cset Z κ z).eval =
      (exec (compose (reactiveRandHybrid n wRand)
        (compose (reactiveSFEHybrid n detCfg C)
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
                  (pair0 e) (pair1 e) (pair0_ne_pair1 e)))))) A Cset Z κ z).eval := by
  intro detCfg cap
  have h1 := eval_exec_reactiveSFEProtocolOfDolevStrongBitOT_eq_compose n t detCfg C
    (dummyAdversary n _ _) Cset
    (absorbHybrid Cset (reactiveRandHybrid n wRand) (absorbAdversary Cset A Z)) κ z
  rw [reactiveRandProtocolOfDolevStrongBitOT, exec_eq_exec_dummy, exec_compose_dummy, h1,
    ← exec_compose_dummy, ← exec_eq_exec_dummy]

/-- Exact simulation under full corruption (`Finset.univ`) for every `n : ℕ` (including `n ≥ 2`),
`t`, and arbitrary `C`, `F`, `A`, and `Z` (without `hCeval`), via `fullCorruptionSim`. -/
theorem eval_exec_reactiveRandOfDolevStrongBitOT_eq_of_univ (F : ℕ × List Bool → List Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C) A Finset.univ Z κ z).eval =
      (exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A)
        Finset.univ Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compSim, reactiveRandSimOfDolevStrongBitOT,
    eval_exec_fullCorruptionSim_univ]

private theorem advantage_reactiveRandOfDolevStrongBitOT_aux {F : ℕ × List Bool → List Bool}
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {ε : ℝ≥0}
    (h : Cset ≠ Finset.univ →
      advantage (reactiveSFEProtocolOfDolevStrongBitOT n t (reactiveRandDetCfg cfg wRand) C)
        (fReactiveSFE n (reactiveRandDetCfg cfg wRand) (reactiveRandDetF n cfg wRand F)).toProtocol
        (dummyAdversary n _ _)
        (compSim (reactiveSFESimOfDolevStrongBitOT n t (reactiveRandDetCfg cfg wRand) C)
          (dummyAdversary n _ _))
        Cset (absorbHybrid Cset (reactiveRandHybrid n wRand) (absorbAdversary Cset A Z)) κ z ≤ ε) :
    advantage (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) Cset Z κ z ≤ ε := by
  by_cases hCset : Cset = Finset.univ
  · subst hCset
    rw [advantage, eval_exec_reactiveRandOfDolevStrongBitOT_eq_of_univ, Game.advantage_self]
    exact zero_le
  · refine (le_of_eq ?_).trans (h hCset)
    rw [advantage_compSim, reactiveRandProtocolOfDolevStrongBitOT,
      reactiveRandSimOfDolevStrongBitOT, advantage_compSim_dummy, ← advantage_compose,
      advantage, advantage, exec_fullCorruptionSim_of_ne _ _ _ hCset, exec_compSim,
      ← eval_exec_reactiveRandHonestSim_eq n cfg wRand F hCset,
      ← exec_eq_exec_dummy (reactiveRandProtocol n cfg wRand F)]
    rfl

/-- Pointwise bound under `Cset.card ≤ t ∨ Cset = Finset.univ` and `ProbOracleComp.IsQueryBounded`
(all `n : ℕ`; synchronous-barrier model, not ITM UC [Canetti2020]). -/
theorem advantage_reactiveRandOfDolevStrongBitOT_compSim_le {F : ℕ × List Bool → List Bool}
    (κ q : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) Cset Z κ z ≤
      reactiveRandOfDolevStrongBitOTErr n cfg wRand C κ q :=
  advantage_reactiveRandOfDolevStrongBitOT_aux n t cfg wRand C A Cset Z κ z fun _ =>
    advantage_reactiveSFEOfDolevStrongBitOT_compSim_le n t (reactiveRandDetCfg cfg wRand) C κ q
      hCeval (dummyAdversary n _ _) hCset _ z (by
        rw [absorbAdversary_dummy]
        exact isExtQueryBounded_absorbHybrid_reactiveRandHybrid n wRand Cset hq)

/-- Call-independent pointwise bound for downward-closed `Cset` satisfying
`Cset.card ≤ t ∨ Cset = Finset.univ` (all `n : ℕ`, arbitrary adversary and environment). -/
theorem advantage_reactiveRandOfDolevStrongBitOT_compSim_le_of_exact
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR)
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ :=
  advantage_reactiveRandOfDolevStrongBitOT_aux n t cfg wRand C A Cset Z κ z fun _ =>
    advantage_reactiveSFEOfDolevStrongBitOT_compSim_le_of_exact n t (reactiveRandDetCfg cfg wRand)
      C κ hCeval (dummyAdversary n _ _) hCset hdown _ z

/-- Threshold-free, call-independent committed-AND bound at `Cset = ∅` (all `n : ℕ`, every `t`;
exact simulation is not claimed at `Cset = ∅` for `n ≥ 2`). -/
theorem advantage_reactiveRandOfDolevStrongBitOT_compSim_le_of_empty
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) ∅ Z κ z ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C)) κ : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ κ) :=
  advantage_reactiveRandOfDolevStrongBitOT_aux n t cfg wRand C A ∅ Z κ z fun _ =>
    advantage_reactiveSFEOfDolevStrongBitOT_compSim_le_of_empty_or_univ n t
      (reactiveRandDetCfg cfg wRand) C κ hCeval (dummyAdversary n _ _) (.inl rfl) _ z

end Pointwise

/-- Exact `ProbComp.eval` simulation for `n ≤ 1` (`pairCount n = 0`), for all `t`, `Cset`, `C`,
`A`, `Z`, `κ`, and `z`. -/
theorem eval_exec_reactiveRandOfDolevStrongBitOT_eq_of_le_one {n : ℕ} (hn : n ≤ 1) (t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (exec (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C) A Cset Z κ z).eval =
      (exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) Cset Z κ z).eval := by
  rcases Cset.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · have hp : pairCount n = 0 := by
      rcases n with _ | _ | _ <;> first | decide | omega
    rw [← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
    exact (advantage_reactiveRandOfDolevStrongBitOT_compSim_le_of_empty n t cfg wRand C κ hCeval
      A Z z).trans_eq (by simp [hp])
  · rw [Finset.eq_univ_of_forall (s := Cset) fun j => (Fin.ext (by omega) : j = i) ▸ hi]
    exact eval_exec_reactiveRandOfDolevStrongBitOT_eq_of_univ n t cfg wRand C F A Z κ z

/-- `reactiveRandOfDolevStrongBitOTErr n cfg wRand C κ (q κ)` is negligible for every `n : ℕ`
(including `n = 0`) whenever `reactiveSFECap` and `q` are `PolynomiallyBounded`. -/
theorem negligible_reactiveRandOfDolevStrongBitOTErr (n : ℕ) {cfg : ReactiveSFEParams}
    {wRand q : ℕ → ℕ} (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (hcap : PolynomiallyBounded (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C))
    (hq : PolynomiallyBounded q) :
    Negligible (fun κ => reactiveRandOfDolevStrongBitOTErr n cfg wRand C κ (q κ)) :=
  negligible_reactiveSFEOfDolevStrongBitOTErr n C hcap hq

/-! ### Uniform strict-PPT certificates, emulation, and closed output laws -/

private theorem close_reactiveRandOfDolevStrongBitOT_of_cost (n t : ℕ) [NeZero n]
    {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    {F : ℕ × List Bool → List Bool}
    (hcap : PolynomiallyBounded (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C))
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR}
    (hcostA : AdversaryRequestCostBounded (reactiveRandOfDolevStrongBitOTRealNetPort n) ctl A)
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.Close
      (exec (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C) A Cset Z)
      (exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) Cset Z) := by
  intro draw hdraw
  obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
    (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
      (reactiveRandOfDolevStrongBitOTRealNetPort n) ctl hcostA Cset Z hcostZ) hdraw
  exact negligible_of_le (negligible_reactiveRandOfDolevStrongBitOTErr n C hcap hq) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
      advantage_reactiveRandOfDolevStrongBitOT_compSim_le n t cfg wRand C κ (q κ) (hCeval κ) A
        hCset Z z (hcalls κ z hz)

section Emulation

variable (n t : ℕ) [NeZero n] {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
  {F : ℕ × List Bool → List Bool}
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hwR : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)

include hR hwS hwI hwR hC

/-- `reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C` is uniform strict PPT for fixed
`n ≥ 1` and `t` (constants may be exponential in `n * (t + 2)` via `DolevStrong.dsGrowthConst`). -/
theorem reactiveRandProtocolOfDolevStrongBitOT_isPPT :
    (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C).IsPPT
      (reactiveSFEPartyPort n) (reactiveRandOfDolevStrongBitOTNetPort n) :=
  reactiveRandHybrid_isPPT_compose n hwR
    (reactiveSFEProtocolOfDolevStrongBitOT_isPPT n t (cfg := reactiveRandDetCfg cfg wRand) C
      hR hwS (hwI.unary_add' hwR) hC)

/-- `reactiveRandSimOfDolevStrongBitOT n t cfg wRand C` is uniform strict PPT for fixed `n ≥ 1`
and `t` (no corruption-threshold premise). -/
theorem reactiveRandSimOfDolevStrongBitOT_isPPT :
    (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C).IsPPT
      (reactiveSFEIdealNetPort n) (reactiveRandOfDolevStrongBitOTRealNetPort n) :=
  Adversary.IsPPT.fullCorruptionSim
    (Machine.IsPPTFamily.comp_of_replyBounded_subsingleton
      ((reactiveSFESimOfDolevStrongBitOT_isPPT n t (cfg := reactiveRandDetCfg cfg wRand) C hR hwS
        (hwI.unary_add' hwR) hC).hybridSim (reactiveSFEPartyPort n)
          (WordPort.ofDecoder Decoder.unit Decoder.unit))
      (reactiveRandHonestSim_isPPT n hwI hwR)
      (reactiveRandHonestSim_isReplyBounded n cfg wRand)
      fun _ _ => inferInstanceAs (Subsingleton PUnit))
    (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveRandProtocolOfDolevStrongBitOT_isPPT n t C hR hwS hwI hwR hC)

/-- Call-indexed `Computational.ConcreteWitness` into uncapped `reactiveSFECallTarget`
(synchronous-barrier model, `Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible`
`#5293`, not ITM UC [Canetti2020]). -/
theorem reactiveRandOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR}
    (hA : (reactiveRandOfDolevStrongBitOTSource n t ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (reactiveRandOfDolevStrongBitOTCallSource n t ctl) (reactiveSFECallTarget n ctl)
      (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol
      A (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A)
      (fun _ q => q) (reactiveRandOfDolevStrongBitOTErr n cfg wRand C) where
  eligible := ⟨hA.2.isPPT_compSim
    (reactiveRandSimOfDolevStrongBitOT_isPPT n t C hR hwS hwI hwR hC), trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q _ Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    let ⟨hCset, hrest⟩ := h
    hrest.elim
      (fun hdown => (advantage_reactiveRandOfDolevStrongBitOT_compSim_le_of_exact n t cfg wRand C
        κ (hCeval κ) A hCset hdown Z z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_reactiveRandOfDolevStrongBitOT_compSim_le n t cfg wRand C κ q (hCeval κ)
        A hCset Z z (hq z hz)

/-- Call-indexed `Computational.ConcreteEmulates` into uncapped `reactiveSFECallTarget`
(synchronous-barrier model, `Cset.card ≤ t ∨ Cset = Finset.univ`, not ITM UC [Canetti2020]). -/
theorem reactiveRandOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (reactiveRandOfDolevStrongBitOTCallSource n t ctl) (reactiveSFECallTarget n ctl)
      (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol
      (fun _ q => q) (reactiveRandOfDolevStrongBitOTErr n cfg wRand C) :=
  fun _ hA => ⟨_, reactiveRandOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le n t C
    hR hwS hwI hwR hC hCeval ctl hA⟩

/-- Asymptotic `Computational.EmulatesOn` into uncapped `Profile.all (reactiveSFEIdealNetPort n)`
(synchronous-barrier model, `Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible`
`#5293`, neither `BoundedEmulation` nor ITM UC [Canetti2020]). -/
theorem reactiveRandOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveRandOfDolevStrongBitOTSource n t ctl)
      (Computational.Profile.all (reactiveSFEIdealNetPort n))
      (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol :=
  fun _ hA =>
    have w := reactiveRandOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le n t C
      hR hwS hwI hwR hC hCeval ctl hA
    have hcap := (computableInPolyTime_reactiveSFECap_unary n (cfg := reactiveRandDetCfg cfg wRand)
      hR hwS (hwI.unary_add' hwR) hC).polynomiallyBounded
    ⟨_, w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun Cset Z ⟨_, hCset, hrest⟩ draw _ =>
      hrest.elim
        (fun hdown => negligible_of_le
          (negligible_reactiveRandOfDolevStrongBitOTErr n C hcap (.const 0))
          fun κ => w.bound κ 0 Cset Z draw ⟨hCset, .inl hdown⟩)
        fun ⟨pZ, hpZ⟩ => negligible_of_le
          (negligible_reactiveRandOfDolevStrongBitOTErr n C hcap (by fun_prop))
          fun κ => w.bound κ (pZ.eval κ) Cset Z draw ⟨hCset, .inr fun z _ => hpZ κ z⟩⟩

/-- Real-side `Computational.ExecCap` of `reactiveRandProtocolOfDolevStrongBitOT` (steadiness-free,
threshold-free; `#10521`). -/
theorem execCap_reactiveRandProtocolOfDolevStrongBitOT_of_cost
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveRandOfDolevStrongBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveRandOfDolevStrongBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n) (reactiveRandOfDolevStrongBitOTNetPort n) ctl
      (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C) A Cset Z :=
  Computational.execCap_of_cost _ _ _ (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveRandProtocolOfDolevStrongBitOT_isPPT n t C hR hwS hwI hwR hC) hA hcostA Cset Z hZ

/-- Direct dummy-adversary `Computational.Witness` into `Profile.execCut` of `fReactiveRandSFE`
(synchronous-barrier model, `Cset.card ≤ t ∨ Cset = Finset.univ`, `HasPolyRequestCost`, `#10521`,
not ITM UC [Canetti2020]). -/
theorem reactiveRandOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false) :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveRandOfDolevStrongBitOTRealNetPort n)
      (reactiveRandOfDolevStrongBitOTExecCutSource n t
        (reactiveRandOfDolevStrongBitOTRealNetPort n))
      (reactiveRandExecCutTarget n cfg wRand F (reactiveRandOfDolevStrongBitOTRealNetPort n))
      (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol
      (dummyAdversary n _ _) (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) where
  eligible := ⟨reactiveRandSimOfDolevStrongBitOT_isPPT n t C hR hwS hwI hwR hC, trivial⟩
  carry Cset _ hZ :=
    let ⟨hZppt, hcost, _⟩ := hZ
    ⟨hZppt, execCap_fReactiveRandSFE_of_cost n cfg wRand F
      (computable_reactiveSFE_wOut_of_code n (cfg := reactiveRandDetCfg cfg wRand) hwS
        hC).polynomiallyBounded
      (reactiveRandSimOfDolevStrongBitOT_isPPT n t C hR hwS hwI hwR hC) Cset hcost⟩
  close Cset _ hZ :=
    let ⟨_, hcost, hCset⟩ := hZ
    (close_reactiveRandOfDolevStrongBitOT_of_cost n t C
      (computableInPolyTime_reactiveSFECap_unary n (cfg := reactiveRandDetCfg cfg wRand) hR hwS
        (hwI.unary_add' hwR) hC).polynomiallyBounded
      hCeval (reactiveRandOfDolevStrongBitOTExecCutSource_eligible_dummy n t).2.requestCostBounded
      hCset hcost).trans
      (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])

/-- Designated `Computational.Witness` pairing `SteadyAdversaryAdmissible` `A` with
`compSim (reactiveRandSimOfDolevStrongBitOT …) A` into `Profile.execCut` of `fReactiveRandSFE`
(synchronous-barrier model, `Cset.card ≤ t ∨ Cset = Finset.univ`, `#5293`, `#10521`, not ITM UC
[Canetti2020]). -/
theorem reactiveRandOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR}
    (hA : (reactiveRandOfDolevStrongBitOTExecCutSource n t ctl).Eligible ctl A) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (reactiveRandOfDolevStrongBitOTExecCutSource n t ctl)
      (reactiveRandExecCutTarget n cfg wRand F ctl)
      (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol
      A (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) where
  eligible := ⟨hA.2.isPPT_compSim
    (reactiveRandSimOfDolevStrongBitOT_isPPT n t C hR hwS hwI hwR hC), trivial⟩
  carry Cset _ hZ :=
    let ⟨hZppt, hcost, _⟩ := hZ
    ⟨hZppt, execCap_fReactiveRandSFE_of_cost n cfg wRand F
      (computable_reactiveSFE_wOut_of_code n (cfg := reactiveRandDetCfg cfg wRand) hwS
        hC).polynomiallyBounded
      (hA.2.isPPT_compSim (reactiveRandSimOfDolevStrongBitOT_isPPT n t C hR hwS hwI hwR hC))
      Cset hcost⟩
  close _ _ hZ :=
    let ⟨_, hcost, hCset⟩ := hZ
    close_reactiveRandOfDolevStrongBitOT_of_cost n t C
      (computableInPolyTime_reactiveSFECap_unary n (cfg := reactiveRandDetCfg cfg wRand) hR hwS
        (hwI.unary_add' hwR) hC).polynomiallyBounded
      hCeval hA.2.requestCostBounded hCset hcost

/-- Asymptotic `Computational.EmulatesOn` of `fReactiveRandSFE` into `Profile.execCut` over two
local `DolevStrong.fMultiSyncSigWord` instances and local `fot Bool` (synchronous-barrier model,
`Cset.card ≤ t ∨ Cset = Finset.univ`, `#5293`, `#10521`, neither `BoundedEmulation` nor ITM UC
[Canetti2020]). -/
theorem reactiveRandOfDolevStrongBitOT_emulatesOn_execCut_of_syncBarrier_of_card_le
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveRandOfDolevStrongBitOTExecCutSource n t ctl)
      (reactiveRandExecCutTarget n cfg wRand F ctl)
      (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol :=
  fun _ hA => ⟨_,
    reactiveRandOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le
      n t C hR hwS hwI hwR hC hCeval ctl hA⟩

/-- Uniform closed strict-PPT output law for the untruncated real execution of
`reactiveRandProtocolOfDolevStrongBitOT` (steadiness-free, threshold-free; `#10521`). -/
theorem isPPT_real_exec_reactiveRandOfDolevStrongBitOT_of_cost
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveRandOfDolevStrongBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveRandOfDolevStrongBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z =>
      exec (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveRandProtocolOfDolevStrongBitOT_isPPT n t C hR hwS hwI hwR hC) hA hcostA Cset hZ
    hcostZ

/-- Uniform closed strict-PPT output law for the untruncated ideal execution of
`fReactiveRandSFE` with `compSim (reactiveRandSimOfDolevStrongBitOT …) A` (steadiness-free,
threshold-free; `#10521`). -/
theorem isPPT_ideal_exec_reactiveRandOfDolevStrongBitOT_of_cost
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR}
    (hA : A.IsPPT (reactiveRandOfDolevStrongBitOTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveRandOfDolevStrongBitOTRealNetPort n) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveRandSFE n cfg wRand F).toProtocol
      (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) Cset Z κ z) :=
  have hwO := computable_reactiveSFE_wOut_of_code n (cfg := reactiveRandDetCfg cfg wRand) hwS hC
  have hS := reactiveRandSimOfDolevStrongBitOT_isPPT n t C hR hwS hwI hwR hC
  have ⟨hAdvCap, hProtCap⟩ := execCap_fReactiveRandSFE_of_cost n cfg wRand F hwO.polynomiallyBounded
    hS Cset (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
      (reactiveRandOfDolevStrongBitOTRealNetPort n) ctl hcostA Cset Z hcostZ)
  (isPPT_exec_of_reachable (WordPort.computable_partyIndex reactiveSFEInputPort)
    (fReactiveRandSFE_isPPT n hR hwS (ComputableInPolyTime.unary_to_binary.comp hwI) hwR hwO
      hF).toProtocol
    hS (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := reactiveSFEPartyPort n)).replyCapOn_of_cost Cset Z hcostZ))
    Cset hAdvCap hProtCap).congr fun _ _ => by rw [exec_compSim]

end Emulation

/-! ### Headline existential theorem for randomized poly-time reactive transitions -/

/-- **Broadcast-free randomized multi-round reactive polynomial-time `n`-party SFE over
Dolev-Strong and bit OT** (intermediate step toward `#1212`, `#5285`, and `#10521`; synchronous
barriers retained, two local `DolevStrong.fMultiSyncSigWord` instances and local bidirectional
`fot Bool` with inline authenticated channels, uniform tapes `BitString.uniformBits (wRand κ)`,
fixed `n ≥ 1`, static corruption `Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible`
`#5293`, `HasPolyRequestCost` `#10521` on `Profile.execCut`, zero hardness assumptions; neither
`Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]).

Compiles `reactiveRandDetF n cfg wRand F` **once** (via `exists_reactiveSFECircuitFamily`) before
quantifying over `t`, `ctl`, `A`, `Cset`, `Z`, and `draw`. -/
theorem exists_reactiveRandSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le (n : ℕ)
    [NeZero n] {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand),
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false) ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => reactiveRandOfDolevStrongBitOTErr n cfg wRand C κ (q κ)) ∧
      ∀ t : ℕ,
        (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C).IsPPT
          (reactiveSFEPartyPort n) (reactiveRandOfDolevStrongBitOTNetPort n) ∧
        Computational.Witness (reactiveSFEPartyPort n) (reactiveRandOfDolevStrongBitOTRealNetPort n)
          (reactiveRandOfDolevStrongBitOTExecCutSource n t
            (reactiveRandOfDolevStrongBitOTRealNetPort n))
          (reactiveRandExecCutTarget n cfg wRand F (reactiveRandOfDolevStrongBitOTRealNetPort n))
          (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
          (fReactiveRandSFE n cfg wRand F).toProtocol
          (dummyAdversary n _ _) (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) ∧
        ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
          Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
            (reactiveRandOfDolevStrongBitOTExecCutSource n t ctl)
            (reactiveRandExecCutTarget n cfg wRand F ctl)
            (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
            (fReactiveRandSFE n cfg wRand F).toProtocol ∧
          Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
            (reactiveRandOfDolevStrongBitOTSource n t ctl)
            (Computational.Profile.all (reactiveSFEIdealNetPort n))
            (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
            (fReactiveRandSFE n cfg wRand F).toProtocol ∧
          (∀ A, (reactiveRandOfDolevStrongBitOTExecCutSource n t ctl).Eligible ctl A →
            Computational.ConcreteWitness (reactiveRandOfDolevStrongBitOTCallSource n t ctl)
              (reactiveSFECallTarget n ctl)
              (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
              (fReactiveRandSFE n cfg wRand F).toProtocol
              A (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) (fun _ q => q)
              (reactiveRandOfDolevStrongBitOTErr n cfg wRand C)) ∧
          ∀ A, A.IsPPT (reactiveRandOfDolevStrongBitOTRealNetPort n) ctl →
            AdversaryRequestCostBounded (reactiveRandOfDolevStrongBitOTRealNetPort n) ctl A →
            ∀ Cset Z, Z.IsPPT (reactiveSFEPartyPort n) ctl →
              HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z →
              IsPPT encBool (fun κ z =>
                exec (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C) A Cset Z κ z) ∧
              IsPPT encBool (fun κ z => exec (fReactiveRandSFE n cfg wRand F).toProtocol
                (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) Cset Z κ z) := by
  obtain ⟨C, hcode, hCeval⟩ :=
    exists_reactiveSFECircuitFamily n (cfg := reactiveRandDetCfg cfg wRand)
      hwS (hwI.unary_add' hwR) hwO (computable_reactiveRandDetF n hwS hwI hwR hF)
  have hcap := (computableInPolyTime_reactiveSFECap_unary n (cfg := reactiveRandDetCfg cfg wRand)
    hR hwS (hwI.unary_add' hwR) hcode).polynomiallyBounded
  exact ⟨C, hcode, hCeval, fun _ hq => negligible_reactiveRandOfDolevStrongBitOTErr n C hcap hq,
    fun t => ⟨reactiveRandProtocolOfDolevStrongBitOT_isPPT n t C hR hwS hwI hwR hcode,
      reactiveRandOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le n t C
        hR hwS hwI hwR hcode hCeval,
      fun ctl =>
        ⟨reactiveRandOfDolevStrongBitOT_emulatesOn_execCut_of_syncBarrier_of_card_le n t C
            hR hwS hwI hwR hcode hCeval ctl,
          reactiveRandOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le n t C
            hR hwS hwI hwR hcode hCeval ctl,
          fun _ hA => reactiveRandOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
            n t C hR hwS hwI hwR hcode hCeval ctl hA,
          fun _ hA hcostA Cset _ hZ hcostZ =>
            ⟨isPPT_real_exec_reactiveRandOfDolevStrongBitOT_of_cost n t C hR hwS hwI hwR hcode
                hA hcostA Cset hZ hcostZ,
              isPPT_ideal_exec_reactiveRandOfDolevStrongBitOT_of_cost n t C hR hwS hwI hwR hcode
                hF hA hcostA Cset hZ hcostZ⟩⟩⟩⟩

/-! ### Inline non-vacuity, threshold-boundary, and `#10521` separation witnesses -/

/-- Non-vacuity witness on a 3-party, 2-round randomized stateful XOR-latch (`wRand = 1`):
`Profile.execCut` emulation at `t = 1` and threshold-free real/ideal `IsPPT` output laws against an
interactive `z`-reading `HasPolyRequestCost` environment at `{0, 1}`. -/
private example :
    let cfg : ReactiveSFEParams := ⟨fun _ => 2, fun _ => 1, fun _ => 1, fun _ => 1⟩
    let wR : ℕ → ℕ := fun _ => 1
    let F : ℕ × List Bool → List Bool := fun p => [xor (p.2.getD 0 false) (p.2.getD 4 false)]
    let pp := reactiveSFEPartyPort 3
    let np := reactiveRandOfDolevStrongBitOTRealNetPort 3
    let Z : Environment 3 _ _ _ _ := fun _ z => (fun o : Option _ => o.isSome || z.headD false)
      <$> ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inl (0, .input 0 [true]))
    ∃ C, Computational.EmulatesOn pp np (reactiveRandOfDolevStrongBitOTExecCutSource 3 1 np)
        (reactiveRandExecCutTarget 3 cfg wR F np)
        (reactiveRandProtocolOfDolevStrongBitOT 3 1 cfg wR C)
        (fReactiveRandSFE 3 cfg wR F).toProtocol ∧
      IsPPT encBool (fun κ z => exec (reactiveRandProtocolOfDolevStrongBitOT 3 1 cfg wR C)
        (dummyAdversary 3 _ _) {0, 1} Z κ z) ∧
      IsPPT encBool (fun κ z => exec (fReactiveRandSFE 3 cfg wR F).toProtocol
        (compSim (reactiveRandSimOfDolevStrongBitOT 3 1 cfg wR C) (dummyAdversary 3 _ _))
        {0, 1} Z κ z) := by
  intro cfg wR F pp np Z
  have _ := pp.replyDecoder.computableInPolyTime
  have hZ : Z.IsPPT pp np := ((IsOraclePPTOn.query_take (.inl () : Unit ⊕ Unit) (.const (pp.query
    (0, .input 0 [true]))) (by fun_prop : ComputableInPolyTime EnvParam.replyBound _ _)).map_with
    (f := fun e u => (pp.replyDecoder.decode u).isSome || e.aux.headD false) (by realize_ppt)
    ).of_eq fun _ => by simp [Z, ProbOracleComp.lowerWith, WordInterface.lowerQuery,
      WordInterface.exec, WordInterface.sum, WordInterface.net, map_eq_bind_pure_comp]
  have hb := ComputableInPolyTime.snd encUnary encBits
  obtain ⟨C, _, _, _, ht⟩ :=
    exists_reactiveRandSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le 3 (cfg := cfg)
      (wRand := wR) (.const 2) (.const 1) (.const 1) (.const 1) (.const 1)
      ((ComputableInPolyTime.bool_xor.comp ((hb.bitsGetDWithInput (.const 0) false).prod
        (hb.bitsGetDWithInput (.const 4) false))).of_enc_eq (encD := encBits) fun _ => rfl)
  obtain ⟨_, _, hctl⟩ := ht 1
  obtain ⟨hEm, _, _, hOut⟩ := hctl np
  exact ⟨C, hEm, hOut _ (Adversary.isPPT_dummyAdversary 3 _)
    (steadyAdversaryAdmissible_dummy 3 _).requestCostBounded {0, 1} Z hZ
    ⟨_, .const _, fun _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩⟩

/-- Threshold-guard and boundary witness: `{1}` passes `t = 1`, `{0, 1}` fails `t = 1` and passes
`t = 2`; `n = 1` (`t = 0`) and `n = 3` at `Finset.univ` (no `hCeval`) simulate exactly. -/
private example (κ : ℕ) (Cset1 : Finset (Fin 1)) (z : List Bool) :
    let pp := reactiveSFEPartyPort 3
    let np := reactiveRandOfDolevStrongBitOTRealNetPort 3
    let D := dummyAdversary 3 _ _
    let cfg1 : ReactiveSFEParams := ⟨fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 1⟩
    let C1 : ReactiveSFECircuitFamily 1 (reactiveRandDetCfg cfg1 (fun _ => 1)) := fun _ =>
      { size := 0, program := .empty, outputs := fun _ => .input ⟨0, by simp [reactiveRandDetCfg]⟩ }
    let C3 : ReactiveSFECircuitFamily 3 (reactiveRandDetCfg cfg1 (fun _ => 1)) := fun _ =>
      { size := 0, program := .empty, outputs := fun _ => .input ⟨0, by simp [reactiveRandDetCfg]⟩ }
    let Z0 : Environment 3 ReactiveSFEInput (SFEOutput (List Bool)) _ _ := fun _ _ => pure true
    (reactiveRandOfDolevStrongBitOTExecCutSource 3 1 np).Tests pp np D {1} Z0 ∧
    ¬ (reactiveRandOfDolevStrongBitOTExecCutSource 3 1 np).Tests pp np D {0, 1} Z0 ∧
    (∀ Cset, (reactiveRandOfDolevStrongBitOTExecCutSource 3 2 np).Tests pp np D Cset Z0) ∧
    (exec (reactiveRandProtocolOfDolevStrongBitOT 1 0 cfg1 (fun _ => 1) C1)
        (dummyAdversary 1 _ _) Cset1 (fun _ _ => pure true) κ z).eval =
      (exec (fReactiveRandSFE 1 cfg1 (fun _ => 1) (fun p => [p.2.getD 0 false])).toProtocol
        (compSim (reactiveRandSimOfDolevStrongBitOT 1 0 cfg1 (fun _ => 1) C1)
          (dummyAdversary 1 _ _)) Cset1 (fun _ _ => pure true) κ z).eval ∧
    (exec (reactiveRandProtocolOfDolevStrongBitOT 3 1 cfg1 (fun _ => 1) C3) D Finset.univ Z0
        κ z).eval =
      (exec (fReactiveRandSFE 3 cfg1 (fun _ => 1) Prod.snd).toProtocol
        (compSim (reactiveRandSimOfDolevStrongBitOT 3 1 cfg1 (fun _ => 1) C3) D) Finset.univ Z0
        κ z).eval := by
  intro pp np D cfg1 C1 C3 Z0
  have hZ0 : Z0.IsPPT pp np := (ComputableInPolyTime.const true).isOraclePPTOn
  have hc0 : HasPolyRequestCost pp np Z0 := ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  exact ⟨⟨hZ0, hc0, .inl (by decide)⟩, fun ⟨_, _, h⟩ => h.elim (by decide) (by decide),
    fun Cset => ⟨hZ0, hc0, card_le_pred_or_eq_univ Cset⟩,
    eval_exec_reactiveRandOfDolevStrongBitOT_eq_of_le_one le_rfl 0 cfg1 _ C1 κ (fun x j => by
      dsimp only [reactiveRandDetCfg, cfg1] at x j ⊢
      fin_cases j
      simp only [C1, Circuit.eval, reactiveRandDetF, BitString.listXor]
      rfl) (dummyAdversary 1 _ _) Cset1 _ z,
    eval_exec_reactiveRandOfDolevStrongBitOT_eq_of_univ 3 1 cfg1 _ C3 Prod.snd D Z0 κ z⟩

/-- Sharp `#10521` echo-doubling separation: `(dynDoublingAdv, dynFeedbackEnv)` at `Cset = ∅` is
admitted by both uncapped sources yet fails `HasPolyRequestCost`, `ExecCutSource`, real `ExecCap`,
ideal `Profile.execCut`, and any `Witness` from the uncapped source into `Profile.execCut`. -/
private example (n t : ℕ) [NeZero n] (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (F : ℕ × List Bool → List Bool) :
    let pp := reactiveSFEPartyPort n
    let ctl := dynEchoBitsPort
    let src := reactiveRandOfDolevStrongBitOTSource n t ctl
    let tgt := reactiveRandExecCutTarget n cfg wRand F ctl
    let P := reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C
    let A := dynDoublingAdv n
      (RoutedNetQ n ReactiveSFEInput (ReactiveRandOfDolevStrongBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfDolevStrongBitOTNetR n))
    let Z := dynFeedbackEnv n ReactiveSFEInput (SFEOutput (List Bool))
    let S := compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A
    src.Eligible ctl A ∧ src.Tests pp ctl A ∅ Z ∧
    (reactiveRandOfDolevStrongBitOTCallSource n t ctl).tester 0 0 A ∅ Z (fun _ => pure []) ∧
    ¬ HasPolyRequestCost pp ctl Z ∧
    ¬ (reactiveRandOfDolevStrongBitOTExecCutSource n t ctl).Tests pp ctl A ∅ Z ∧
    ¬ Computational.ExecCap pp (reactiveRandOfDolevStrongBitOTNetPort n) ctl P A ∅ Z ∧
    ¬ tgt.Tests pp ctl S ∅ Z ∧
    ¬ Nonempty (Computational.Witness pp ctl src tgt P
        (fReactiveRandSFE n cfg wRand F).toProtocol A S) := by
  intro pp ctl src tgt P A Z S
  have hA := dynDoublingAdv_isPPT n (reactiveRandOfDolevStrongBitOTRealNetPort n)
  have hnoA := not_adversaryCap_dynFeedbackEnv pp (reactiveRandOfDolevStrongBitOTRealNetPort n)
    (T := A) ∅ fun _ _ _ => ⟨_, rfl⟩
  have hnoS := not_adversaryCap_dynFeedbackEnv pp (reactiveSFEIdealNetPort n)
    (T := S) ∅ fun _ _ ⟨⟨⟩, sD⟩ => ⟨(PUnit.unit, sD), rfl⟩
  have hnoC : ¬ HasPolyRequestCost pp ctl Z :=
    fun hc => hnoA ((hA.liftAdversary (party := pp)).replyCapOn_of_cost ∅ Z hc)
  have hT : src.Tests pp ctl A ∅ Z :=
    ⟨dynFeedbackEnv_isPPT pp, .inl (Nat.zero_le t), .inl fun _ _ _ h => nomatch h⟩
  exact ⟨⟨hA, dynDoublingAdv_steady n _⟩, hT, ⟨.inl (Nat.zero_le t), .inl fun _ _ _ h => nomatch h⟩,
    hnoC, fun ⟨_, hc, _⟩ => hnoC hc, fun ⟨hc, _⟩ => hnoA hc, fun ⟨_, hc, _⟩ => hnoS hc,
    fun ⟨w⟩ => match w.carry ∅ Z hT with | ⟨_, hc, _⟩ => hnoS hc⟩

end Cslib.Crypto.Protocols.UC

end
