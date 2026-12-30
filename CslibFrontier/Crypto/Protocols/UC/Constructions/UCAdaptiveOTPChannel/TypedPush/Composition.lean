/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingPPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSampling
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingExecCut.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSamplingComposition
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSamplingRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.TypedPush.Budgets

/-!
# Single-Session Erasing Composition of `bhOTPChannelSampled` in `UC.TypedPush`

Original formalization (no cited theorem) lifting the single-session adaptive composition theorems
of `UCAdaptiveOTPChannel.ErasingSamplingComposition` and
`UCAdaptiveOTPChannel.ErasingExecCut.Composition` into the statically typed snapshot-adaptive
pull-to-push bridge `UC.TypedPush.adaptiveTypedPushSystem` (`UC.TypedPush.Adaptive.PullBridge`).

## Model and scope

* **Monolithic `.proto` embedding of `composeAdaptive`:** Each theorem embeds
  `composeAdaptive ρ (bhOTPChannelSampled F d)` and `composeAdaptive ρ (fsmtGroupAdaptive F d)` as
  a single `adaptiveProtoComp` node inside `adaptiveTypedPushSystem` (not a multi-node push-level
  subroutine split, not arbitrary native `PushComponent` adversaries/environments, and not
  [Canetti2020] ITM UC or Theorem 3). Hence `ρ`'s internal subroutine calls run inside one `.proto`
  activation and do not increase `ucPullBridgeFuel` (they do enter the all-fuel sampling-call budget
  `isQueryBounded_run_adaptiveTypedPushSystem_compose_bhOTPSampled` in
  `UCAdaptiveOTPChannel.TypedPush.Budgets`).
* **Tight `5 * tA` ideal-side factor without `CorruptSync`:** Reusing
  `isExtQueryBounded_adaptiveHybridSim_bhOTPSimSampled` (`5`, not `6`, since `bhOTPSimSampled`
  makes at most `4` external queries on `.corrupt i`), the composed simulator
  `compAdaptiveSim (adaptiveHybridSim .adaptive A.initial (bhOTPSimSampled F d A.initial)) A` runs
  within `ucPullBridgeFuel bZ (5 * tA)` without modifying `bhOTPSimSampled` or assuming all-states
  `AdaptiveAdversary.CorruptSync`.
* **Efficiency and `AdaptiveProfile.execCut`:** External-query budgets are explicit hypotheses, not
  derived from strict PPT. `Computational.Close` quantifies over uniform strict-PPT auxiliary-input
  samplers (not non-uniform advice). `adaptiveTypedPush_compose_bhOTPChannelSampled_close_of_ddh`
  requires no computability of `d` or `A.initial` (assuming global `Machine.IsReplyBounded` on `ρ`),
  while the `execCut` and `IsPPT encBool` theorems assume polynomial-time computable `d` and only
  `AdaptiveHybridProtocol.IsReachableReplyBounded` on `ρ`, with no `AdaptiveAdversary.IsSteady` or
  request-cost restriction on `A`. `IsPPT encBool` certifies closed output laws only, not a
  running-time bound for the `TypedPush` scheduler. No concrete runtime-indexed DDH transfer,
  multi-session composition, or non-erasing security is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.adaptiveTypedPush_compose_bhOTPChannelSampled_advantage_le`: pointwise
  zero-timeout completion and unified `DDH + 5 / 2 ^ κ` / `4 / 2 ^ κ` bound for view-stable `ρ`.
* `Cslib.Crypto.Protocols.UC.adaptiveTypedPush_compose_bhOTPChannelSampled_execCut_concrete_ddh`:
  concrete composed `AdaptiveProfile.execCut` DDH reduction lemma (fixed and sampled auxiliary
  input, budgets on `(draw κ).eval.support`).
* `Cslib.Crypto.Protocols.UC.adaptiveTypedPush_compose_bhOTPChannelSampled_close_of_ddh`: composed
  `Computational.Close` under `PrimeOrderGroupFamily.DDH` without computability of `d` or
  `A.initial`.
* `Cslib.Crypto.Protocols.UC.adaptiveTypedPush_compose_bhOTPChannelSampled_execCut_of_ddh`: bundled
  composed `AdaptiveProfile.execCut` asymptotic realization under `PrimeOrderGroupFamily.DDH`.
* `Cslib.Crypto.Protocols.UC.isPPT_adaptiveTypedPush_compose_bhOTPChannelSampled`: DDH-free closed
  `IsPPT encBool` output laws for both composed runs in `.adaptive` mode.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 (Attack Game 10.6, Definition 10.8, DDH, pp. 410–411).
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 3.1.2, 7.1.1, and 7.2: model context only (no equivalence claimed).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability Turing.MultiTapeTM
open Computational
open scoped NNReal

section Compose

variable {In Out NetQ NetR Viewρ AdvQ AdvR : Type}
  {ρ : AdaptiveHybridProtocol 2 In Out NetQ NetR SmtInput (List Bool) Viewρ}
  {party : WordPort (Fin 2 × In) (Option Out)} {raw : WordPort NetQ NetR}
  {encVρ : Viewρ ↪ List Bool} {dVρ : Decoder encVρ}

private theorem compHybridSim_bhOTP_ext (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {A : AdaptiveAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ)
      (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView Viewρ BHView) AdvQ AdvR}
    {κ tA : ℕ} (hA : (A.machine κ).IsExtQueryBounded tA) :
    ((compAdaptiveSim (adaptiveHybridSim .adaptive A.initial
      (bhOTPSimSampled F d A.initial)) A).machine κ).IsExtQueryBounded (5 * tA) :=
  Nat.mul_comm tA 5 ▸ hA.comp (isExtQueryBounded_adaptiveHybridSim_bhOTPSimSampled
    (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
    .adaptive F d A.initial κ)

private theorem close_push_compose (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {A : AdaptiveAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ)
      (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView Viewρ BHView) AdvQ AdvR}
    {Z : AdaptiveEnvironment 2 In Out AdvQ AdvR}
    (hcl : Close (adaptiveExec .adaptive (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z)
      (adaptiveExec .adaptive (composeAdaptive ρ (fsmtGroupAdaptive F d))
        (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial
          (bhOTPSimSampled F d A.initial)) A) Z))
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hf₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hf₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (5 * tA κ) ≤ fuel₂ κ z) :
    Close
      (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive
        (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z κ) z (fuel₁ κ z))
      (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive
        (composeAdaptive ρ (fsmtGroupAdaptive F d))
        (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial
          (bhOTPSimSampled F d A.initial)) A) Z κ) z (fuel₂ κ z)) :=
  (Close.of_eval_eq fun κ z =>
    eval_exec_adaptiveTypedPushSystem .adaptive _ A Z κ z (hZ κ z) (hA κ) (hf₁ κ z)).trans
    (hcl.trans (Close.of_eval_eq fun κ z =>
      (eval_exec_adaptiveTypedPushSystem .adaptive _ _ Z κ z (hZ κ z)
        (compHybridSim_bhOTP_ext F d (hA κ)) (hf₂ κ z)).symm))

/-- Pointwise single-session composed `UC.TypedPush` zero-timeout completion and unified DDH /
nonempty-corruption bound for any view-stable outer hybrid caller `ρ` (monolithic `.proto`
embedding of `composeAdaptive`; no call bound on `ρ`, no `CorruptSync`, no PPT, and tight `5 * tA`
ideal-side external-query factor). -/
theorem adaptiveTypedPush_compose_bhOTPChannelSampled_advantage_le
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (hview : ρ.ViewStableOnCorrupt)
    (A : AdaptiveAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ)
      (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView Viewρ BHView) AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hA : (A.machine κ).IsExtQueryBounded tA) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (5 * tA) ≤ fuel₂) :
    let S := compAdaptiveSim (adaptiveHybridSim .adaptive A.initial
      (bhOTPSimSampled F d A.initial)) A
    let D := bhDDHDistinguisher F A.initial
      (absorbAdaptiveHybrid .adaptive A.initial ρ (absorbAdaptiveAdversary A Z)) z
    (TypedPush.run (adaptiveTypedPushSystem .adaptive
        (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z κ) z fuel₁).eval none = 0 ∧
    (TypedPush.run (adaptiveTypedPushSystem .adaptive
        (composeAdaptive ρ (fsmtGroupAdaptive F d)) S Z κ) z fuel₂).eval none = 0 ∧
    Game.advantage
        (TypedPush.exec (adaptiveTypedPushSystem .adaptive
          (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z κ) z fuel₁).eval
        (TypedPush.exec (adaptiveTypedPushSystem .adaptive
          (composeAdaptive ρ (fsmtGroupAdaptive F d)) S Z κ) z fuel₂).eval ≤
      if A.initial κ = ∅ then
        Game.advantage (F.ddhRealGame (fun n => PMF.pure (d n)) D κ)
          (F.ddhRandomGame (fun n => PMF.pure (d n)) D κ) + (5 : ℝ≥0) / 2 ^ κ
      else (4 : ℝ≥0) / 2 ^ κ := by
  have hS := compHybridSim_bhOTP_ext F d hA
  refine ⟨eval_run_adaptiveTypedPushSystem_none_eq_zero _ _ A Z κ z hZ hA hfuel₁,
    eval_run_adaptiveTypedPushSystem_none_eq_zero _ _ _ Z κ z hZ hS hfuel₂, ?_⟩
  rw [eval_exec_adaptiveTypedPushSystem _ _ A Z κ z hZ hA hfuel₁,
    eval_exec_adaptiveTypedPushSystem _ _ _ Z κ z hZ hS hfuel₂]
  split_ifs with h0
  · exact advantage_composeAdaptive_bhOTPChannelSampled_fsmt_le_ddh F d hview
  · rw [adaptiveExec_eq_adaptiveExec_dummy .adaptive (composeAdaptive ρ _) A Z,
      adaptiveExec_compose_dummy .adaptive A.initial ρ _ hview (.of_erasing rfl),
      adaptiveExec_compAdaptiveSim,
      eval_adaptiveExec_compose_fsmt_bhOTPSimSampled F d A.initial hview]
    have hb := advantage_bhOTPChannelSampled_fsmt_of_nonempty F d
      (adaptiveDummyAdversary A.initial BHNetQ BHNetR)
      (absorbAdaptiveHybrid .adaptive A.initial ρ (absorbAdaptiveAdversary A Z)) κ h0 z
    simp only [adaptiveAdvantage, adaptiveExec_compAdaptiveSim, absorbAdaptiveAdversary_dummy] at hb
    exact hb

/-- Concrete composed `AdaptiveProfile.execCut` DDH reduction lemma lifted to
`adaptiveTypedPushSystem` (not a runtime-indexed security theorem) for any `.erasing`, strict-PPT,
reachably reply-bounded outer hybrid caller `ρ` and any `execCut`-eligible outer adversary `A` (no
steadiness restriction), at tight ideal-side factor `5 * tA`. -/
theorem adaptiveTypedPush_compose_bhOTPChannelSampled_execCut_concrete_ddh
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) (control : WordPort AdvQ AdvR)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)))
    (hρ : ρ.IsPPT party raw smtParty dVρ) (hρE : ρ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw smtParty encVρ)
    {A : AdaptiveAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ)
      (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView Viewρ BHView) AdvQ AdvR}
    (hA : (AdaptiveProfile.execCut .adaptive party
      (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
      (adaptiveHybridViewDecoder dVρ bhViewDecoder) control
      (composeAdaptive ρ (bhOTPChannelSampled F d))).Eligible control A) :
    let p := AdaptiveProfile.execCut .adaptive party
      (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
      (adaptiveHybridViewDecoder dVρ bhViewDecoder) control
      (composeAdaptive ρ (bhOTPChannelSampled F d))
    let t := AdaptiveProfile.execCut .adaptive party
      (WordPort.sum raw (WordPort.sum smtParty smtBack))
      (adaptiveHybridViewDecoder dVρ (Decoder.option Decoder.bits)) control
      (composeAdaptive ρ (fsmtGroupAdaptive F d))
    let S := compAdaptiveSim
      (adaptiveHybridSim .adaptive A.initial (bhOTPSimSampled F d A.initial)) A
    let setup : ℕ → PMF F.Desc := fun n => PMF.pure (d n)
    t.Eligible control S ∧
      ∀ Z, p.Tests party control A Z →
        let E := adaptiveInnerTester .adaptive ρ A Z
        t.Tests party control S Z ∧
        (∀ z : List Bool, (bhDDHDistinguisher F A.initial E z).IsPPT ∧
          ∀ (κ bZ tA fuel₁ fuel₂ : ℕ),
            (A.machine κ).IsExtQueryBounded tA → ProbOracleComp.IsQueryBounded (Z κ z) bZ →
            ucPullBridgeFuel bZ tA ≤ fuel₁ → ucPullBridgeFuel bZ (5 * tA) ≤ fuel₂ →
            Game.advantage
                (TypedPush.exec (adaptiveTypedPushSystem .adaptive
                  (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z κ) z fuel₁).eval
                (TypedPush.exec (adaptiveTypedPushSystem .adaptive
                  (composeAdaptive ρ (fsmtGroupAdaptive F d)) S Z κ) z fuel₂).eval ≤
              Game.advantage (F.ddhRealGame setup (bhDDHDistinguisher F A.initial E z) κ)
                (F.ddhRandomGame setup (bhDDHDistinguisher F A.initial E z) κ) +
                (5 : ℝ≥0) / 2 ^ κ) ∧
        (∀ draw : Computational.Sampler, IsPPTOn encUnary encBits draw →
          (bhDDHDistinguisherSampled F A.initial E draw).IsPPT ∧
          ∀ (κ tA : ℕ) (bZ fuel₁ fuel₂ : List Bool → ℕ),
            (A.machine κ).IsExtQueryBounded tA →
            (∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z)) →
            (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ z) →
            (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) (5 * tA) ≤ fuel₂ z) →
            Game.advantage
                (sampled (fun κ' z => TypedPush.exec (adaptiveTypedPushSystem .adaptive
                  (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z κ') z (fuel₁ z)) draw κ)
                (sampled (fun κ' z => TypedPush.exec (adaptiveTypedPushSystem .adaptive
                  (composeAdaptive ρ (fsmtGroupAdaptive F d)) S Z κ') z (fuel₂ z)) draw κ) ≤
              Game.advantage (F.ddhRealGame setup (bhDDHDistinguisherSampled F A.initial E draw) κ)
                (F.ddhRandomGame setup (bhDDHDistinguisherSampled F A.initial E draw) κ) +
                (5 : ℝ≥0) / 2 ^ κ) := by
  obtain ⟨hSelig, htests⟩ := composeAdaptive_bhOTPChannelSampled_execCut_concrete_ddh
    F hd control hparty hρ hρE hρR hA
  refine ⟨hSelig, fun Z hZ => ?_⟩
  obtain ⟨hStest, hfix, hsamp⟩ := htests Z hZ
  refine ⟨hStest, fun z => ⟨(hfix z).1, fun κ _ _ _ _ htA hbZ hf₁ hf₂ => ?_⟩,
    fun draw hdraw => ⟨(hsamp draw hdraw).1, fun κ _ _ fuel₁ fuel₂ htA hbZ hf₁ hf₂ => ?_⟩⟩
  · rw [eval_exec_adaptiveTypedPushSystem _ _ A Z κ z hbZ htA hf₁,
      eval_exec_adaptiveTypedPushSystem _ _ _ Z κ z hbZ (compHybridSim_bhOTP_ext F d htA) hf₂]
    exact (hfix z).2 κ
  · have hR : sampled (fun κ' z => TypedPush.exec (adaptiveTypedPushSystem .adaptive
        (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z κ') z (fuel₁ z)) draw κ =
        sampled (adaptiveExec .adaptive (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z) draw κ :=
      PMF.bind_congr_on_support _ _ _ fun z hz =>
        eval_exec_adaptiveTypedPushSystem .adaptive _ A Z κ z (hbZ z hz) htA (hf₁ z hz)
    have hI : sampled (fun κ' z => TypedPush.exec (adaptiveTypedPushSystem .adaptive
        (composeAdaptive ρ (fsmtGroupAdaptive F d))
        (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial
          (bhOTPSimSampled F d A.initial)) A) Z κ') z (fuel₂ z)) draw κ =
        sampled (adaptiveExec .adaptive (composeAdaptive ρ (fsmtGroupAdaptive F d))
          (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial
            (bhOTPSimSampled F d A.initial)) A) Z) draw κ :=
      PMF.bind_congr_on_support _ _ _ fun z hz =>
        eval_exec_adaptiveTypedPushSystem .adaptive _ _ Z κ z (hbZ z hz)
          (compHybridSim_bhOTP_ext F d htA) (hf₂ z hz)
    rw [hR, hI]
    exact (hsamp draw hdraw).2 κ

/-- Composed asymptotic `Computational.Close` in `UC.TypedPush` under `PrimeOrderGroupFamily.DDH`
for an `.erasing`, globally reply-bounded strict-PPT hybrid caller `ρ`, lifting
`close_composeAdaptive_bhOTPChannelSampled_fsmt_of_ddh` with no computability assumption on `d` or
`A.initial`. -/
theorem adaptiveTypedPush_compose_bhOTPChannelSampled_close_of_ddh
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {control : WordPort AdvQ AdvR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)))
    (herase : ρ.memory = .erasing) (hρ : ρ.IsPPT party raw smtParty dVρ)
    (hρR : Machine.IsReplyBounded (n := 0) (fun κ _ => ρ.machine κ)
      (WordInterface.net smtParty) (WordInterface.protocol party raw))
    {A : AdaptiveAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ)
      (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView Viewρ BHView) AdvQ AdvR}
    {Z : AdaptiveEnvironment 2 In Out AdvQ AdvR}
    (hA : A.IsPPT (WordPort.adaptiveNet party (raw.sum (smtParty.sum bhNetPort))
      (adaptiveHybridViewDecoder dVρ bhViewDecoder)) control)
    (hZ : Z.IsPPT party control)
    (hcap : ReplyCapOn (n := 0) (fun κ _ => liftAdaptiveAdversary (A.machine κ))
      (WordInterface.adaptiveExec party (WordPort.adaptiveNet party
        (raw.sum (smtParty.sum bhNetPort)) (adaptiveHybridViewDecoder dVρ bhViewDecoder)))
      (WordInterface.adaptiveExec party control) ∅ Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (htA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (5 * tA κ) ≤ fuel₂ κ z) :
    Close
      (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive
        (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z κ) z (fuel₁ κ z))
      (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive
        (composeAdaptive ρ (fsmtGroupAdaptive F d))
        (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial
          (bhOTPSimSampled F d A.initial)) A) Z κ) z (fuel₂ κ z)) :=
  close_push_compose F d
    (close_composeAdaptive_bhOTPChannelSampled_fsmt_of_ddh F hddh hparty herase hρ hρR hA hZ hcap)
    hbZ htA hfuel₁ hfuel₂

/-- Bundled composed `AdaptiveProfile.execCut` asymptotic `UC.TypedPush` realization under
`PrimeOrderGroupFamily.DDH` for any `.erasing`, strict-PPT, reachably reply-bounded outer hybrid
caller `ρ` (no steadiness restriction on `A`, tight `5 * tA` ideal-side factor). -/
theorem adaptiveTypedPush_compose_bhOTPChannelSampled_execCut_of_ddh
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (control : WordPort AdvQ AdvR)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)))
    (hρ : ρ.IsPPT party raw smtParty dVρ) (hρE : ρ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw smtParty encVρ)
    {A : AdaptiveAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ)
      (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView Viewρ BHView) AdvQ AdvR}
    (hA : (AdaptiveProfile.execCut .adaptive party
      (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
      (adaptiveHybridViewDecoder dVρ bhViewDecoder) control
      (composeAdaptive ρ (bhOTPChannelSampled F d))).Eligible control A)
    {Z : AdaptiveEnvironment 2 In Out AdvQ AdvR}
    (hZ : (AdaptiveProfile.execCut .adaptive party
      (WordPort.sum raw (WordPort.sum smtParty bhNetPort))
      (adaptiveHybridViewDecoder dVρ bhViewDecoder) control
      (composeAdaptive ρ (bhOTPChannelSampled F d))).Tests party control A Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (htA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (5 * tA κ) ≤ fuel₂ κ z) :
    let t := AdaptiveProfile.execCut .adaptive party
      (WordPort.sum raw (WordPort.sum smtParty smtBack))
      (adaptiveHybridViewDecoder dVρ (Decoder.option Decoder.bits)) control
      (composeAdaptive ρ (fsmtGroupAdaptive F d))
    let S := compAdaptiveSim
      (adaptiveHybridSim .adaptive A.initial (bhOTPSimSampled F d A.initial)) A
    t.Eligible control S ∧ t.Tests party control S Z ∧
      Close
        (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive
          (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z κ) z (fuel₁ κ z))
        (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive
          (composeAdaptive ρ (fsmtGroupAdaptive F d)) S Z κ) z (fuel₂ κ z)) :=
  let hw := composeAdaptive_bhOTPChannelSampled_execCut_witness_of_ddh
    F hd hddh control hparty hρ hρE hρR hA
  ⟨hw.eligible, hw.carry Z hZ, close_push_compose F d (hw.close Z hZ) hbZ htA hfuel₁ hfuel₂⟩

/-- DDH-free, steadiness-free closed uniform strict-PPT output laws (`IsPPT encBool`) for both the
real and simulated ideal composed `adaptiveTypedPushSystem` runs in `.adaptive` mode (output laws
only; no running-time certificate for the `TypedPush` scheduler). -/
theorem isPPT_adaptiveTypedPush_compose_bhOTPChannelSampled
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) (control : WordPort AdvQ AdvR)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)))
    (hρ : ρ.IsPPT party raw smtParty dVρ) (hρE : ρ.memory = .erasing)
    (hρR : ρ.IsReachableReplyBounded party raw smtParty encVρ)
    {A : AdaptiveAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ)
      (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView Viewρ BHView) AdvQ AdvR}
    (hA : A.IsPPT (adaptiveOuterNetPort party raw smtParty bhNetPort dVρ bhViewDecoder) control)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin 2))))
    {Z : AdaptiveEnvironment 2 In Out AdvQ AdvR} (hZ : Z.IsPPT party control)
    (hcap : AdaptiveAdversaryCap party
      (adaptiveOuterNetPort party raw smtParty bhNetPort dVρ bhViewDecoder) control A Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (htA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (5 * tA κ) ≤ fuel₂ κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive
        (composeAdaptive ρ (bhOTPChannelSampled F d)) A Z κ) z (fuel₁ κ z)) ∧
      IsPPT encBool (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive
        (composeAdaptive ρ (fsmtGroupAdaptive F d))
        (compAdaptiveSim (adaptiveHybridSim .adaptive A.initial
          (bhOTPSimSampled F d A.initial)) A) Z κ) z (fuel₂ κ z)) :=
  ⟨(isPPT_adaptiveExec_composeAdaptive_bhOTPChannelSampled .adaptive F hd control
      hparty hρ hρE hρR hA hAinit hZ hcap).congr fun κ z =>
      (eval_exec_adaptiveTypedPushSystem .adaptive _ A Z κ z
        (hbZ κ z) (htA κ) (hfuel₁ κ z)).symm,
    (isPPT_adaptiveExec_composeAdaptive_fsmtGroupAdaptive_bhOTPSimSampled F hd control
      hparty hρ hρE hρR hA hAinit hZ hcap).congr fun κ z =>
      (eval_exec_adaptiveTypedPushSystem .adaptive _ _ Z κ z
        (hbZ κ z) (compHybridSim_bhOTP_ext F d (htA κ)) (hfuel₂ κ z)).symm⟩

end Compose

/-! ### Inline closed composition non-vacuity witness -/

/- Closed witness on the order-`11` Schnorr group (`C₁ = {0}`, `κ = 3`): the erasing forwarding
hybrid caller `ρ` achieves zero timeout and advantage `< 1` at `(5, 13)` in
`adaptiveTypedPushSystem`, with explicit composed reachable-run sampling-call budgets. -/
private example :
    let F := schnorrDecodableGroups
    let d23 : F.Desc := ⟨23, 11, 2, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
    let d : ℕ → F.Desc := fun _ => d23
    let C₁ : ℕ → Finset (Fin 2) := fun _ => {0}
    let ρ : AdaptiveHybridProtocol 2 SmtInput (List Bool) Unit Unit SmtInput (List Bool) Unit :=
      { machine := fun _ => { State := PUnit, init := pure PUnit.unit, handle := fun
          | .inl q => fun _ => (·, PUnit.unit) <$>
              ProbOracleComp.query (spec := partySpec 2 SmtInput (List Bool)) q
          | .inr _ => fun _ => pure ((), PUnit.unit) }
        view := fun _ _ _ => (), onCorrupt := fun _ _ s => s, memory := .erasing }
    let Do := adaptiveDummyAdversary (In := SmtInput) (Out := List Bool)
      (View := AdaptiveHybridView Unit BHView) C₁
      (Unit ⊕ RoutedNetQ 2 SmtInput BHNetQ) (Unit ⊕ RoutedNetR (List Bool) BHNetR)
    let So := compAdaptiveSim (adaptiveHybridSim .adaptive C₁ (bhOTPSimSampled F d C₁)) Do
    let oSpec := adaptiveExecSpec 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput (Unit ⊕ RoutedNetQ 2 SmtInput BHNetQ))
      (AdaptiveNetR (List Bool) (Unit ⊕ RoutedNetR (List Bool) BHNetR)
        (AdaptiveHybridView Unit BHView))
    let Zo : AdaptiveEnvironment 2 SmtInput (List Bool)
        (AdaptiveNetQ 2 SmtInput (Unit ⊕ RoutedNetQ 2 SmtInput BHNetQ))
        (AdaptiveNetR (List Bool) (Unit ⊕ RoutedNetR (List Bool) BHNetR)
          (AdaptiveHybridView Unit BHView)) := fun _ _ => do
      let r ← ProbOracleComp.query (spec := oSpec) (Sum.inr (.corrupt 1))
      return match r with | .corrupt (some _) => true | _ => false
    (TypedPush.run (adaptiveTypedPushSystem .adaptive
        (composeAdaptive ρ (bhOTPChannelSampled F d)) Do Zo 3) [] 5).eval none = 0 ∧
      (TypedPush.run (adaptiveTypedPushSystem .adaptive
        (composeAdaptive ρ (fsmtGroupAdaptive F d)) So Zo 3) [] 13).eval none = 0 ∧
      Game.advantage
        (TypedPush.exec (adaptiveTypedPushSystem .adaptive
          (composeAdaptive ρ (bhOTPChannelSampled F d)) Do Zo 3) [] 5).eval
        (TypedPush.exec (adaptiveTypedPushSystem .adaptive
          (composeAdaptive ρ (fsmtGroupAdaptive F d)) So Zo 3) [] 13).eval < 1 ∧
      (TypedPush.run (adaptiveTypedPushSystem .adaptive
        (composeAdaptive ρ (bhOTPChannelSampled F d)) Do Zo 3) [] 5).IsQueryBounded 49 := by
  intro F d23 d C₁ ρ Do So oSpec Zo
  have hZo : OracleComp.IsQueryBounded (Zo 3 []) 1 :=
    (OracleComp.IsCostBounded.query (spec := probOracleSpec oSpec) (cost := fun _ => 1)
      (Sum.inr (Sum.inr (.corrupt 1)))).bind fun _ => .pure _ 0
  have hρb : (ρ.machine 3).IsBounded 1 := ⟨.pure _ 1, fun q _ => by
    rcases q with _ | _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    · exact .pure _ 1⟩
  obtain ⟨h0R, h0I, hcomp⟩ := adaptiveTypedPush_compose_bhOTPChannelSampled_advantage_le
    (ρ := ρ) (fuel₁ := 5) (fuel₂ := 13) F d (.of_erasing rfl) Do Zo 3 []
    (Machine.isExtQueryBounded_id _) (hZo.of_le fun q => by cases q <;> simp)
    (by decide) (by decide)
  rw [show Do.initial = C₁ from rfl] at h0I hcomp
  rw [ite_eq_right (Finset.singleton_nonempty (0 : Fin 2)).ne_empty] at hcomp
  have hrun := (isQueryBounded_run_adaptiveTypedPushSystem_compose_bhOTPSampled (z := []) .adaptive
    F d ρ Do Zo hρb (Machine.isBounded_id _) hZo 5 13).1
  have hL : (encNat (F.order (d 3))).length = 4 := by decide
  rw [hL, show 1 + adaptiveCompSimBound (3 + 4) 1 +
      5 * max 1 (max 1 (adaptiveCompSimBound (3 + 4) 1)) = 49 by decide] at hrun
  dsimp only [So]
  exact ⟨h0R, h0I, lt_of_le_of_lt hcomp (by norm_num), hrun⟩

end Cslib.Crypto.Protocols.UC
