/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingPPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.TypedPush.Budgets
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.RouterBurst
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingComposition
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingExecCut.FsmtPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSamplingRealize
import CslibFrontier.Probability.PMF.Option.Compare
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Statically Typed Push-Semantics (`UC.TypedPush`) Lift of the Sampled Erasing DH-OTP Channel

Original formalization (no cited theorem) lifting the fair-coin sampled Beaver–Haber erasing
adaptive DH-OTP channel `bhOTPChannelSampled` and simulator `bhOTPSimSampled`
(`UCAdaptiveOTPChannel.ErasingSampling`, `ErasingSamplingRealize`, `ErasingExecCut`,
`ErasingExecCut.FsmtPPT`) into the statically typed snapshot-adaptive push runtime
`UC.TypedPush.adaptiveTypedPushSystem` (`UC.TypedPush.Adaptive.PullBridge`) and the modularly
routed two-node `plugSystem` over `adaptiveRouterCtx` and `adaptiveInnerSub`
(`UC.TypedPush.Adaptive.RouterBurst`). Per-activation and reachable-run budgets live in
`UCAdaptiveOTPChannel.TypedPush.Budgets`; single-session erasing `composeAdaptive` lifts live in
`UCAdaptiveOTPChannel.TypedPush.Composition`.

## Model and scope

* **Pull-bridge embedding, not native push or ITM UC:** Every execution theorem quantifies over
  embedded pull-model wrappers (`adaptiveProtoComp`, `adaptiveAdvComp`, `adaptiveEnvComp`, and
  `adaptiveInnerSub` behind `adaptiveRouterCtx` inside `protoHoleCtx`) with explicit external-query
  budgets (`ProbOracleComp.IsQueryBounded` / `Machine.IsExtQueryBounded`, private coins free) and
  scheduler fuel `ucPullBridgeFuel bZ tA := 2 * bZ * (tA + 1) + 1` (scaled by `3` for the separated
  `adaptiveRouterCtx` + `adaptiveInnerSub` subsystem), using the tight simulator factor `5 * tA`
  from `isExtQueryBounded_bhOTPSimSampled`. Arbitrary native `PushComponent` adversaries and
  `EnvComponent` environments are outside scope (though
  `support_runFull_adaptiveProtoComp_corrupted` and
  `support_runFull_plugSystem_adaptiveRouter_corrupted` apply directly to the protocol node),
  and no equivalence is claimed to Canetti's ITM UC model or Section 7.1.1 write-once non-erasing
  storage and coin exposure ([Canetti2020]).
* **Channel and corruption model:** Fixed-two-party (`Fin 2`), single-session, single-message,
  snapshot erasing adaptive-corruption, uniform strict-PPT word-port model over a
  `DecodablePrimeOrderGroupFamily` with deterministic schedule `d : ℕ → F.Desc`, inlined
  authenticated slots, and fair-coin exponent sampling (`PrimeOrderGroupFamily.sampleExp`).
  Security holds in `CorruptionMode.adaptive` only;
  `adaptiveTypedPush_bhOTPChannelSampled_static_separation` gives advantage `1` in `.static` mode
  whenever some party `i ∉ C₀ κ` is initially honest.
* **Efficiency and `AdaptiveProfile.execCut`:** External-query budgets are explicit hypotheses, not
  derived from strict PPT. `Computational.Close` quantifies over uniform strict-PPT auxiliary-input
  samplers (not non-uniform advice); `adaptiveTypedPush_bhOTPChannelSampled_close_of_ddh` and
  `plugSystem_adaptiveRouter_bhOTPChannelSampled_close_of_ddh` assume neither
  `ComputableInPolyTime d` nor computability of `A.initial`. The `execCut` theorems assume
  polynomial-time computable `d` and `AdaptiveProfile.execCut` (no `AdaptiveAdversary.IsSteady` or
  request-cost restriction; not static `Realizes`/`BoundedEmulation` and not
  `AdaptiveBoundedEmulation`). `isPPT_adaptiveTypedPush_bhOTPChannelSampled` certifies closed output
  laws only, not a running-time bound on the `TypedPush` scheduler. No concrete runtime-indexed DDH
  transfer is claimed.
* **Fuel sharpness:** On `bhCorruptProbeEnv i` (`i ∉ C₀ κ`, `bZ = 1`), the real run with
  `adaptiveDummyAdversary` has exact threshold `4 < 5 = ucPullBridgeFuel 1 1`, while the ideal run
  with `compAdaptiveSim (bhOTPSimSampled F d C₀) D` has exact threshold `6 < 7` (so shared fuel
  `5` and `6` yield timeout-induced `Game.advantage = 1`, while `ucPullBridgeFuel 1 5 = 13` is a
  sufficient worst-case bound reflecting the tight per-activation budget `5`). These gaps are
  scheduler timeouts, not protocol attacks.

## Main results

* **Standalone and modularly routed security:**
  `Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPChannelSampled_advantage_le`,
  `Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPChannelSampled_concrete_bound`,
  `Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPSampled_nonempty_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPChannelSampled_close_of_nonempty`,
  `Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPChannelSampled_execCut_concrete_ddh`,
  `Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPChannelSampled_close_of_ddh`,
  `Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPChannelSampled_execCut_of_ddh`,
  `Cslib.Crypto.Protocols.UC.isPPT_adaptiveTypedPush_bhOTPChannelSampled`,
  `Cslib.Crypto.Protocols.UC.plugSystem_adaptiveRouter_bhOTPChannelSampled_concrete_bound`,
  `Cslib.Crypto.Protocols.UC.plugSystem_adaptiveRouter_bhOTPChannelSampled_close_of_ddh`.
* **Honest completion, fuel sharpness, and mode separation:**
  `Cslib.Crypto.Protocols.UC.eval_run_adaptiveTypedPushSystem_bhOTPChannelSampled_honest_complete`,
  `Cslib.Crypto.Protocols.UC.eval_run_plugSystem_bhOTPChannelSampled_honest_complete`,
  `Cslib.Crypto.Protocols.UC.eval_run_adaptiveTypedPushSystem_bhOTP_corruptProbe_threshold`,
  `Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPChannelSampled_static_separation`.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993: erasing DH-OTP
  protocol context.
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

/-! ### 1. Standalone and modularly routed `UC.TypedPush` security -/

section Standalone

private theorem compSim_bhOTP_ext (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {AdvQ AdvR : Type}
    {A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR} {κ tA : ℕ}
    (hA : (A.machine κ).IsExtQueryBounded tA) :
    ((compAdaptiveSim (bhOTPSimSampled F d A.initial) A).machine κ).IsExtQueryBounded (5 * tA) :=
  Nat.mul_comm tA 5 ▸ hA.comp (isExtQueryBounded_bhOTPSimSampled F d A.initial κ)

private theorem sampled_push_eq {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
    (mode : CorruptionMode) (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (draw : Computational.Sampler) (κ : ℕ)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuel : List Bool → ℕ}
    (hA : (A.machine κ).IsExtQueryBounded tA)
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hf : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel z) :
    sampled (fun κ' z => TypedPush.exec (adaptiveTypedPushSystem mode P A Z κ') z (fuel z)) draw κ =
      sampled (adaptiveExec mode P A Z) draw κ :=
  PMF.bind_congr_on_support _ _ _ fun z hz =>
    eval_exec_adaptiveTypedPushSystem mode P A Z κ z (hZ z hz) hA (hf z hz)

private theorem close_push_bhOTP (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {AdvQ AdvR : Type}
    {A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR}
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR}
    (hcl : Close (adaptiveExec .adaptive (bhOTPChannelSampled F d) A Z)
      (adaptiveExec .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) Z))
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hf₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hf₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (5 * tA κ) ≤ fuel₂ κ z) :
    Close
      (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive (bhOTPChannelSampled F d)
        A Z κ) z (fuel₁ κ z))
      (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) Z κ) z (fuel₂ κ z)) :=
  (Close.of_eval_eq fun κ z =>
    eval_exec_adaptiveTypedPushSystem .adaptive _ A Z κ z (hZ κ z) (hA κ) (hf₁ κ z)).trans
    (hcl.trans (Close.of_eval_eq fun κ z =>
      (eval_exec_adaptiveTypedPushSystem .adaptive _ _ Z κ z (hZ κ z)
        (compSim_bhOTP_ext F d (hA κ)) (hf₂ κ z)).symm))

private theorem sampled_bhOTP_advantage_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) :
    let D := bhDDHDistinguisherSampled F A.initial (absorbAdaptiveAdversary A Z) draw
    Game.advantage
        (sampled (adaptiveExec .adaptive (bhOTPChannelSampled F d) A Z) draw κ)
        (sampled (adaptiveExec .adaptive (fsmtGroupAdaptive F d)
          (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) Z) draw κ) ≤
      if A.initial κ = ∅ then
        Game.advantage (F.ddhRealGame (fun n => PMF.pure (d n)) D κ)
          (F.ddhRandomGame (fun n => PMF.pure (d n)) D κ) + (5 : ℝ≥0) / 2 ^ κ
      else (4 : ℝ≥0) / 2 ^ κ := by
  intro D
  split_ifs with h0
  · simpa only [sampled, adaptiveExec_eq_adaptiveExec_dummy .adaptive
        (bhOTPChannelSampled F d) A Z, adaptiveExec_compAdaptiveSim] using
      advantage_bhOTPChannelSampled_fsmt_sampled_le_ddh F d A.initial
        (absorbAdaptiveAdversary A Z) draw κ
  · exact Game.closeTo_iff_advantage_le.mp <| CloseTo.bind_right (draw κ).eval fun z _ =>
      Game.closeTo_iff_advantage_le.mpr
        (advantage_bhOTPChannelSampled_fsmt_of_nonempty F d A Z κ h0 z)

/-- Pointwise fixed-auxiliary-input concrete `UC.TypedPush` bound for `bhOTPChannelSampled` in
`.adaptive` mode (no PPT, computability, or DDH hypothesis): at `ucPullBridgeFuel bZ tA ≤ fuel₁` and
`ucPullBridgeFuel bZ (5 * tA) ≤ fuel₂`, the advantage is at most `DDH + 5 / 2 ^ κ` when
`A.initial κ = ∅` and `4 / 2 ^ κ` (DDH-free) when `A.initial κ ≠ ∅`. -/
theorem adaptiveTypedPush_bhOTPChannelSampled_advantage_le
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hA : (A.machine κ).IsExtQueryBounded tA) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (5 * tA) ≤ fuel₂) :
    let D := bhDDHDistinguisher F A.initial (absorbAdaptiveAdversary A Z) z
    Game.advantage
        (TypedPush.exec (adaptiveTypedPushSystem .adaptive (bhOTPChannelSampled F d) A Z κ)
          z fuel₁).eval
        (TypedPush.exec (adaptiveTypedPushSystem .adaptive (fsmtGroupAdaptive F d)
          (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) Z κ) z fuel₂).eval ≤
      if A.initial κ = ∅ then
        Game.advantage (F.ddhRealGame (fun n => PMF.pure (d n)) D κ)
          (F.ddhRandomGame (fun n => PMF.pure (d n)) D κ) + (5 : ℝ≥0) / 2 ^ κ
      else (4 : ℝ≥0) / 2 ^ κ := by
  rw [eval_exec_adaptiveTypedPushSystem _ _ A Z κ z hZ hA hfuel₁,
    eval_exec_adaptiveTypedPushSystem _ _ _ Z κ z hZ (compSim_bhOTP_ext F d hA) hfuel₂]
  split_ifs with h0
  · exact advantage_bhOTPChannelSampled_fsmt_compAdaptiveSim_le_ddh F d A Z κ z
  · exact advantage_bhOTPChannelSampled_fsmt_of_nonempty F d A Z κ h0 z

/-- Concrete sampled-auxiliary-input `UC.TypedPush` zero-timeout completion and unified DDH /
nonempty-corruption bound for `bhOTPChannelSampled` in `.adaptive` mode, requiring the query and
fuel budgets only on `(draw κ).eval.support` (no PPT, computability, or DDH hypothesis). -/
theorem adaptiveTypedPush_bhOTPChannelSampled_concrete_bound
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) {bZ : List Bool → ℕ} {tA : ℕ}
    {fuel₁ fuel₂ : List Bool → ℕ} (hA : (A.machine κ).IsExtQueryBounded tA)
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) (5 * tA) ≤ fuel₂ z) :
    let S := compAdaptiveSim (bhOTPSimSampled F d A.initial) A
    let D := bhDDHDistinguisherSampled F A.initial (absorbAdaptiveAdversary A Z) draw
    (∀ z ∈ (draw κ).eval.support,
      (TypedPush.run (adaptiveTypedPushSystem .adaptive (bhOTPChannelSampled F d) A Z κ)
        z (fuel₁ z)).eval none = 0 ∧
      (TypedPush.run (adaptiveTypedPushSystem .adaptive (fsmtGroupAdaptive F d) S Z κ)
        z (fuel₂ z)).eval none = 0) ∧
    Game.advantage
        (sampled (fun κ' z => TypedPush.exec
          (adaptiveTypedPushSystem .adaptive (bhOTPChannelSampled F d) A Z κ') z (fuel₁ z)) draw κ)
        (sampled (fun κ' z => TypedPush.exec
          (adaptiveTypedPushSystem .adaptive (fsmtGroupAdaptive F d) S Z κ') z (fuel₂ z)) draw κ) ≤
      if A.initial κ = ∅ then
        Game.advantage (F.ddhRealGame (fun n => PMF.pure (d n)) D κ)
          (F.ddhRandomGame (fun n => PMF.pure (d n)) D κ) + (5 : ℝ≥0) / 2 ^ κ
      else (4 : ℝ≥0) / 2 ^ κ := by
  have hS := compSim_bhOTP_ext F d hA
  refine ⟨fun z hz =>
    ⟨eval_run_adaptiveTypedPushSystem_none_eq_zero _ _ A Z κ z (hZ z hz) hA (hfuel₁ z hz),
      eval_run_adaptiveTypedPushSystem_none_eq_zero _ _ _ Z κ z (hZ z hz) hS (hfuel₂ z hz)⟩, ?_⟩
  rw [sampled_push_eq .adaptive (bhOTPChannelSampled F d) A Z draw κ hA hZ hfuel₁,
    sampled_push_eq .adaptive (fsmtGroupAdaptive F d) _ Z draw κ hS hZ hfuel₂]
  exact sampled_bhOTP_advantage_le F d A Z draw κ

/-- DDH-free concrete `Game.IndistinguishableWithin` in `UC.TypedPush` at error `4 / 2 ^ κ` whenever
`∀ κ, A.initial κ ≠ ∅`, over any `{Resource : Type*}` and `Within` supplying sufficient
external-query and `ucPullBridgeFuel` budgets. -/
theorem adaptiveTypedPush_bhOTPSampled_nonempty_indistinguishableWithin
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (hne : ∀ κ, A.initial κ ≠ ∅) {Resource : Type*}
    {Within : ℕ → Resource → AdaptiveTest 2 SmtInput (List Bool) AdvQ AdvR → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A.machine κ).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (5 * tA) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (fun test κ => typedPushGame
        (adaptiveTypedPushSystem .adaptive (bhOTPChannelSampled F d) A test.env κ)
        test.aux (fuel₁ κ test.aux))
      (fun test κ => typedPushGame
        (adaptiveTypedPushSystem .adaptive (fsmtGroupAdaptive F d)
          (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) test.env κ)
        test.aux (fuel₂ κ test.aux))
      Within (fun κ _ => (4 : ℝ≥0) / 2 ^ κ) := by
  intro κ r test hw
  obtain ⟨_, _, hZ, hA, hf₁, hf₂⟩ := hsuff κ r test hw
  dsimp only [typedPushGame]
  rw [eval_exec_adaptiveTypedPushSystem _ _ A test.env κ test.aux hZ hA hf₁,
    eval_exec_adaptiveTypedPushSystem _ _ _ test.env κ test.aux hZ (compSim_bhOTP_ext F d hA) hf₂]
  exact bhOTPChannelSampled_fsmt_indistinguishableWithin_of_nonempty F d A hne Within κ r test hw

/-- DDH-free asymptotic `Computational.Close` in `UC.TypedPush` whenever `∀ κ, A.initial κ ≠ ∅` (no
PPT or computability hypotheses). -/
theorem adaptiveTypedPush_bhOTPChannelSampled_close_of_nonempty
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (hne : ∀ κ, A.initial κ ≠ ∅) (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (5 * tA κ) ≤ fuel₂ κ z) :
    Close
      (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive (bhOTPChannelSampled F d)
        A Z κ) z (fuel₁ κ z))
      (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) Z κ) z (fuel₂ κ z)) :=
  close_push_bhOTP F d (close_bhOTPChannelSampled_fsmt_of_nonempty F d A hne Z) hZ hA hfuel₁ hfuel₂

/-- Concrete `AdaptiveProfile.execCut` DDH reduction lemma lifted to `adaptiveTypedPushSystem` (not
a runtime-indexed security theorem): for polynomial-time computable `d` and every
`execCut`-eligible adaptive adversary `A` (no steadiness restriction),
`S = compAdaptiveSim (bhOTPSimSampled F d A.initial) A` is ideal `execCut`-eligible, carries every
admitted real test `Z`, and pairs strict-PPT `bhDDHDistinguisher` and `bhDDHDistinguisherSampled`
with the `DDH + 5 / 2 ^ κ` typed-push advantage bounds (budgets required only on
`(draw κ).eval.support` in the sampled clause). -/
theorem adaptiveTypedPush_bhOTPChannelSampled_execCut_concrete_ddh
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR}
    (hA : (AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder control
      (bhOTPChannelSampled F d)).Eligible control A) :
    let p := AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder control
      (bhOTPChannelSampled F d)
    let t := AdaptiveProfile.execCut .adaptive smtParty smtBack (Decoder.option Decoder.bits)
      control (fsmtGroupAdaptive F d)
    let S := compAdaptiveSim (bhOTPSimSampled F d A.initial) A
    let setup : ℕ → PMF F.Desc := fun n => PMF.pure (d n)
    t.Eligible control S ∧
      ∀ Z, p.Tests smtParty control A Z →
        let E := absorbAdaptiveAdversary A Z
        t.Tests smtParty control S Z ∧
        (∀ z : List Bool, (bhDDHDistinguisher F A.initial E z).IsPPT ∧
          ∀ (κ bZ tA fuel₁ fuel₂ : ℕ),
            (A.machine κ).IsExtQueryBounded tA → ProbOracleComp.IsQueryBounded (Z κ z) bZ →
            ucPullBridgeFuel bZ tA ≤ fuel₁ → ucPullBridgeFuel bZ (5 * tA) ≤ fuel₂ →
            Game.advantage
                (TypedPush.exec (adaptiveTypedPushSystem .adaptive (bhOTPChannelSampled F d) A Z κ)
                  z fuel₁).eval
                (TypedPush.exec (adaptiveTypedPushSystem .adaptive (fsmtGroupAdaptive F d) S Z κ)
                  z fuel₂).eval ≤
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
                  (bhOTPChannelSampled F d) A Z κ') z (fuel₁ z)) draw κ)
                (sampled (fun κ' z => TypedPush.exec (adaptiveTypedPushSystem .adaptive
                  (fsmtGroupAdaptive F d) S Z κ') z (fuel₂ z)) draw κ) ≤
              Game.advantage (F.ddhRealGame setup (bhDDHDistinguisherSampled F A.initial E draw) κ)
                (F.ddhRandomGame setup (bhDDHDistinguisherSampled F A.initial E draw) κ) +
                (5 : ℝ≥0) / 2 ^ κ) := by
  obtain ⟨hSelig, htests⟩ := bhOTPChannelSampled_execCut_concrete_ddh F hd control hA
  refine ⟨hSelig, fun Z hZ => ?_⟩
  obtain ⟨hStest, hfix, hsamp⟩ := htests Z hZ
  refine ⟨hStest, fun z => ⟨(hfix z).1, fun κ _ _ _ _ htA hbZ hf₁ hf₂ => ?_⟩,
    fun draw hdraw => ⟨(hsamp draw hdraw).1, fun κ _ _ _ _ htA hbZ hf₁ hf₂ => ?_⟩⟩
  · rw [eval_exec_adaptiveTypedPushSystem _ _ A Z κ z hbZ htA hf₁,
      eval_exec_adaptiveTypedPushSystem _ _ _ Z κ z hbZ (compSim_bhOTP_ext F d htA) hf₂]
    exact (hfix z).2 κ
  · rw [sampled_push_eq .adaptive (bhOTPChannelSampled F d) A Z draw κ htA hbZ hf₁,
      sampled_push_eq .adaptive (fsmtGroupAdaptive F d) _ Z draw κ
        (compSim_bhOTP_ext F d htA) hbZ hf₂]
    exact (hsamp draw hdraw).2 κ

/-- Asymptotic `Computational.Close` in `UC.TypedPush` from `PrimeOrderGroupFamily.DDH` for
`fun n => PMF.pure (d n)` in `.adaptive` mode, directly from strict-PPT
`absorbAdaptiveAdversary A Z` over the canonical adaptive network port (discharged from
`A.IsPPT`, `Z.IsPPT`, and `AdaptiveAdversaryCap` via
`AdaptiveEnvironment.IsPPT.absorbAdaptiveAdversary_of_reachable`). Requires neither
`ComputableInPolyTime d`, computability of `A.initial`, nor `AdaptiveAdversary.IsSteady`. -/
theorem adaptiveTypedPush_bhOTPChannelSampled_close_of_ddh
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n))) {AdvQ AdvR : Type}
    {A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR}
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR}
    (hAZ : (absorbAdaptiveAdversary A Z).IsPPT smtParty
      (WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder))
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (5 * tA κ) ≤ fuel₂ κ z) :
    Close
      (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive (bhOTPChannelSampled F d)
        A Z κ) z (fuel₁ κ z))
      (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) Z κ) z (fuel₂ κ z)) :=
  close_push_bhOTP F d
    ((Close.of_eval_eq fun _ _ => by rw [adaptiveExec_eq_adaptiveExec_dummy]).trans
      ((close_bhOTPChannelSampled_fsmt_of_ddh F hddh (ppt_bhDummyInterface hAZ)).trans
        (Close.of_eval_eq fun _ _ => by rw [adaptiveExec_compAdaptiveSim])))
    hZ hA hfuel₁ hfuel₂

/-- Bundled `AdaptiveProfile.execCut` asymptotic `UC.TypedPush` realization of `fsmtGroupAdaptive`
by `bhOTPChannelSampled` under `PrimeOrderGroupFamily.DDH` (`.adaptive` mode, no steadiness
restriction): gives ideal `execCut` eligibility of `S`, tester carry for `Z`, and typed-push
`Computational.Close` at explicit `ucPullBridgeFuel` schedules. -/
theorem adaptiveTypedPush_bhOTPChannelSampled_execCut_of_ddh
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR}
    (hA : (AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder control
      (bhOTPChannelSampled F d)).Eligible control A)
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR}
    (hZ : (AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder control
      (bhOTPChannelSampled F d)).Tests smtParty control A Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (htA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (5 * tA κ) ≤ fuel₂ κ z) :
    let t := AdaptiveProfile.execCut .adaptive smtParty smtBack (Decoder.option Decoder.bits)
      control (fsmtGroupAdaptive F d)
    let S := compAdaptiveSim (bhOTPSimSampled F d A.initial) A
    t.Eligible control S ∧ t.Tests smtParty control S Z ∧
      Close
        (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive (bhOTPChannelSampled F d)
          A Z κ) z (fuel₁ κ z))
        (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive (fsmtGroupAdaptive F d)
          S Z κ) z (fuel₂ κ z)) :=
  let hw := bhOTPChannelSampled_execCut_witness_of_ddh F hd hddh control hA
  ⟨hw.eligible, hw.carry Z hZ, close_push_bhOTP F d (hw.close Z hZ) hbZ htA hfuel₁ hfuel₂⟩

/-- DDH-free closed uniform strict-PPT output laws (`IsPPT encBool`) for both the real and simulated
ideal `adaptiveTypedPushSystem` runs in every `CorruptionMode`, on `execCut`-eligible `A` and
strict-PPT `Z` satisfying `AdaptiveAdversaryCap`. Certifies output laws only, not a running-time
bound for the `TypedPush` scheduler. -/
theorem isPPT_adaptiveTypedPush_bhOTPChannelSampled (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR}
    (hA : (AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder control
      (bhOTPChannelSampled F d)).Eligible control A)
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR} (hZ : Z.IsPPT smtParty control)
    (hcap : AdaptiveAdversaryCap smtParty (WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder)
      control A Z)
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hbZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (htA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (5 * tA κ) ≤ fuel₂ κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
        (adaptiveTypedPushSystem mode (bhOTPChannelSampled F d) A Z κ) z (fuel₁ κ z)) ∧
      IsPPT encBool (fun κ z => TypedPush.exec
        (adaptiveTypedPushSystem mode (fsmtGroupAdaptive F d)
          (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) Z κ) z (fuel₂ κ z)) := by
  have hB := polynomiallyBounded_elemLenBound F.toPrimeOrderGroupFamily hd
  have hT : (AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder control
      (bhOTPChannelSampled F d)).Tests smtParty control A Z :=
    ⟨hZ, hcap, (bhOTPChannelSampled_isReachableReplyBounded F hB).replyCapOn_router
      bhViewDecoder rfl .adaptive A.initial _⟩
  obtain ⟨⟨hSP, hSinit⟩, htests⟩ := bhOTPChannelSampled_execCut_concrete_ddh F hd control hA
  obtain ⟨⟨_, hcapS, _⟩, _, _⟩ := htests Z hT
  exact ⟨(isPPT_adaptiveExec_bhOTPChannelSampled mode F hd control hA.1 hA.2 hZ hcap).congr
      fun κ z => (eval_exec_adaptiveTypedPushSystem mode _ A Z κ z
        (hbZ κ z) (htA κ) (hfuel₁ κ z)).symm,
    (isPPT_adaptiveExec_fsmtGroupAdaptive mode F hd control hSP hSinit hZ hcapS).congr
      fun κ z => (eval_exec_adaptiveTypedPushSystem mode _ _ Z κ z
        (hbZ κ z) (compSim_bhOTP_ext F d (htA κ)) (hfuel₂ κ z)).symm⟩

private theorem eval_exec_plugRouter {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
    (mode : CorruptionMode) (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A.machine κ).IsExtQueryBounded tA)
    (hf : 3 * ucPullBridgeFuel bZ tA ≤ fuel) :
    (TypedPush.exec (plugSystem (protoHoleCtx (adaptiveAdvComp A κ) (adaptiveEnvComp Z κ))
        ((adaptiveRouterCtx mode (A.initial κ)).plugSub (adaptiveInnerSub P κ (A.initial κ))))
      z fuel).eval = (adaptiveExec mode P A Z κ z).eval := by
  rw [TypedPush.eval_exec,
    eval_run_plugSystem_adaptiveRouter_eq_adaptiveExec mode P A Z κ z hZ hA hf, PMF.map_comp]
  exact PMF.map_id _

/-- Modularly routed `plugSystem` (`adaptiveRouterCtx` + `adaptiveInnerSub` inside `protoHoleCtx`)
concrete zero-timeout completion and unified DDH / nonempty-corruption bound at factor-`3` scheduler
fuel `3 * ucPullBridgeFuel (bZ z) tA` (real) and `3 * ucPullBridgeFuel (bZ z) (5 * tA)` (ideal),
requiring budgets only on `(draw κ).eval.support`. -/
theorem plugSystem_adaptiveRouter_bhOTPChannelSampled_concrete_bound
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR)
    (draw : Computational.Sampler) (κ : ℕ) {bZ : List Bool → ℕ} {tA : ℕ}
    {fuel₁ fuel₂ : List Bool → ℕ} (hA : (A.machine κ).IsExtQueryBounded tA)
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, 3 * ucPullBridgeFuel (bZ z) tA ≤ fuel₁ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support, 3 * ucPullBridgeFuel (bZ z) (5 * tA) ≤ fuel₂ z) :
    let S := compAdaptiveSim (bhOTPSimSampled F d A.initial) A
    let sysR (κ' : ℕ) := plugSystem (protoHoleCtx (adaptiveAdvComp A κ') (adaptiveEnvComp Z κ'))
      ((adaptiveRouterCtx .adaptive (A.initial κ')).plugSub
        (adaptiveInnerSub (bhOTPChannelSampled F d) κ' (A.initial κ')))
    let sysI (κ' : ℕ) := plugSystem (protoHoleCtx (adaptiveAdvComp S κ') (adaptiveEnvComp Z κ'))
      ((adaptiveRouterCtx .adaptive (A.initial κ')).plugSub
        (adaptiveInnerSub (fsmtGroupAdaptive F d) κ' (A.initial κ')))
    let D := bhDDHDistinguisherSampled F A.initial (absorbAdaptiveAdversary A Z) draw
    (∀ z ∈ (draw κ).eval.support,
      (TypedPush.run (sysR κ) z (fuel₁ z)).eval none = 0 ∧
      (TypedPush.run (sysI κ) z (fuel₂ z)).eval none = 0) ∧
    Game.advantage
        (sampled (fun κ' z => TypedPush.exec (sysR κ') z (fuel₁ z)) draw κ)
        (sampled (fun κ' z => TypedPush.exec (sysI κ') z (fuel₂ z)) draw κ) ≤
      if A.initial κ = ∅ then
        Game.advantage (F.ddhRealGame (fun n => PMF.pure (d n)) D κ)
          (F.ddhRandomGame (fun n => PMF.pure (d n)) D κ) + (5 : ℝ≥0) / 2 ^ κ
      else (4 : ℝ≥0) / 2 ^ κ := by
  intro S sysR sysI D
  have hS := compSim_bhOTP_ext F d hA
  refine ⟨fun z hz => ⟨?_, ?_⟩, ?_⟩
  · dsimp only [sysR]
    rw [eval_run_plugSystem_adaptiveRouter_eq_adaptiveExec .adaptive _ A Z κ z
      (hZ z hz) hA (hfuel₁ z hz), PMF.map_apply]
    simp
  · have hI : (TypedPush.run (sysI κ) z (fuel₂ z)).eval =
        (adaptiveExec .adaptive (fsmtGroupAdaptive F d) S Z κ z).eval.map some :=
      eval_run_plugSystem_adaptiveRouter_eq_adaptiveExec .adaptive _ S Z κ z
        (hZ z hz) hS (hfuel₂ z hz)
    rw [hI, PMF.map_apply]
    simp
  · have hR : sampled (fun κ' z => TypedPush.exec (sysR κ') z (fuel₁ z)) draw κ =
        sampled (adaptiveExec .adaptive (bhOTPChannelSampled F d) A Z) draw κ :=
      PMF.bind_congr_on_support _ _ _ fun z hz =>
        eval_exec_plugRouter .adaptive _ A Z κ z (hZ z hz) hA (hfuel₁ z hz)
    have hI : sampled (fun κ' z => TypedPush.exec (sysI κ') z (fuel₂ z)) draw κ =
        sampled (adaptiveExec .adaptive (fsmtGroupAdaptive F d) S Z) draw κ :=
      PMF.bind_congr_on_support _ _ _ fun z hz =>
        eval_exec_plugRouter .adaptive _ S Z κ z (hZ z hz) hS (hfuel₂ z hz)
    rw [hR, hI]
    exact sampled_bhOTP_advantage_le F d A Z draw κ

/-- Asymptotic `Computational.Close` for the modularly routed `plugSystem` embedding under
`PrimeOrderGroupFamily.DDH` at factor-`3` `ucPullBridgeFuel` schedules (no computability of `d` or
`A.initial` required). -/
theorem plugSystem_adaptiveRouter_bhOTPChannelSampled_close_of_ddh
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n))) {AdvQ AdvR : Type}
    {A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR}
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR}
    (hAZ : (absorbAdaptiveAdversary A Z).IsPPT smtParty
      (WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder))
    {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ, (A.machine κ).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, 3 * ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, 3 * ucPullBridgeFuel (bZ κ z) (5 * tA κ) ≤ fuel₂ κ z) :
    let S := compAdaptiveSim (bhOTPSimSampled F d A.initial) A
    Close
      (fun κ z => TypedPush.exec
        (plugSystem (protoHoleCtx (adaptiveAdvComp A κ) (adaptiveEnvComp Z κ))
          ((adaptiveRouterCtx .adaptive (A.initial κ)).plugSub
            (adaptiveInnerSub (bhOTPChannelSampled F d) κ (A.initial κ)))) z (fuel₁ κ z))
      (fun κ z => TypedPush.exec
        (plugSystem (protoHoleCtx (adaptiveAdvComp S κ) (adaptiveEnvComp Z κ))
          ((adaptiveRouterCtx .adaptive (A.initial κ)).plugSub
            (adaptiveInnerSub (fsmtGroupAdaptive F d) κ (A.initial κ)))) z (fuel₂ κ z)) := by
  intro S
  exact (Close.of_eval_eq fun κ z =>
    (eval_exec_plugRouter .adaptive _ A Z κ z (hZ κ z) (hA κ) (hfuel₁ κ z)).trans
      (by rw [adaptiveExec_eq_adaptiveExec_dummy])).trans
    ((close_bhOTPChannelSampled_fsmt_of_ddh F hddh (ppt_bhDummyInterface hAZ)).trans
      (Close.of_eval_eq fun κ z =>
        (by rw [adaptiveExec_compAdaptiveSim] :
          (adaptiveExec .adaptive (fsmtGroupAdaptive F d) (bhOTPSimSampled F d A.initial)
            (absorbAdaptiveAdversary A Z) κ z).eval =
          (adaptiveExec .adaptive (fsmtGroupAdaptive F d) S Z κ z).eval).trans
        (eval_exec_plugRouter .adaptive _ S Z κ z (hZ κ z)
          (compSim_bhOTP_ext F d (hA κ)) (hfuel₂ κ z)).symm))

end Standalone

/-! ### 2. Honest-run completeness, tight fuel sharpness, and `.static`-mode separation -/

section CompletenessAndSharpness

/-- Exact probability-`1` honest-run completeness in `adaptiveTypedPushSystem` on `bhHonestEnv`
(`10` queries, `C₀ = ∅`) for both `bhOTPChannelSampled` (at `ucPullBridgeFuel 10 1 = 41`) and
`fsmtGroupAdaptive` with `bhOTPSimSampled` (directly and wrapped in `compAdaptiveSim` with
`adaptiveDummyAdversary`, at `ucPullBridgeFuel 10 5 = 121`). -/
theorem eval_run_adaptiveTypedPushSystem_bhOTPChannelSampled_honest_complete
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : (κ : ℕ) → F.Carrier (d κ))
    (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ}
    (hfuel₁ : ucPullBridgeFuel 10 1 ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel 10 5 ≤ fuel₂) :
    let D := adaptiveDummyAdversary (In := SmtInput) (Out := List Bool) (View := BHView)
      (fun _ => ∅) BHNetQ BHNetR
    let S := bhOTPSimSampled F d (fun _ => ∅)
    (TypedPush.run (adaptiveTypedPushSystem .adaptive (bhOTPChannelSampled F d) D
        (bhHonestEnv F d m) κ) z fuel₁).eval = PMF.pure (some true) ∧
    (TypedPush.run (adaptiveTypedPushSystem .adaptive (fsmtGroupAdaptive F d) S
        (bhHonestEnv F d m) κ) z fuel₂).eval = PMF.pure (some true) ∧
    (TypedPush.run (adaptiveTypedPushSystem .adaptive (fsmtGroupAdaptive F d)
        (compAdaptiveSim S D) (bhHonestEnv F d m) κ) z fuel₂).eval = PMF.pure (some true) := by
  intro D S
  have hZ : ProbOracleComp.IsQueryBounded (bhHonestEnv F d m κ z) 10 :=
    (isQueryBounded_bhHonestEnv F d m κ z).of_le fun q => by cases q <;> simp
  have hD : (D.machine κ).IsExtQueryBounded 1 := Machine.isExtQueryBounded_id _
  have hSD : ((compAdaptiveSim S D).machine κ).IsExtQueryBounded 5 :=
    compSim_bhOTP_ext F d hD
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_run_adaptiveTypedPushSystem .adaptive _ D _ κ z hZ hD hfuel₁,
      eval_adaptiveExec_bhOTPChannelSampled_honest_complete, PMF.pure_map]
  · rw [eval_run_adaptiveTypedPushSystem .adaptive _ S _ κ z hZ
      (isExtQueryBounded_bhOTPSimSampled F d _ κ) hfuel₂,
      eval_adaptiveExec_fsmt_bhOTPSimSampled_honest_complete, PMF.pure_map]
  · rw [eval_run_adaptiveTypedPushSystem .adaptive _ (compAdaptiveSim S D) _ κ z hZ hSD hfuel₂,
      adaptiveExec_compAdaptiveSim, absorbAdaptiveAdversary_dummy,
      eval_adaptiveExec_fsmt_bhOTPSimSampled_honest_complete, PMF.pure_map]

/-- Exact probability-`1` honest-run completeness for the modularly routed `plugSystem`
(`adaptiveRouterCtx` + `adaptiveInnerSub`) on `bhHonestEnv` at `3 * ucPullBridgeFuel 10 1 = 123`
(real) and `3 * ucPullBridgeFuel 10 5 = 363` (ideal). -/
theorem eval_run_plugSystem_bhOTPChannelSampled_honest_complete
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : (κ : ℕ) → F.Carrier (d κ))
    (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ}
    (hfuel₁ : 3 * ucPullBridgeFuel 10 1 ≤ fuel₁) (hfuel₂ : 3 * ucPullBridgeFuel 10 5 ≤ fuel₂) :
    let D := adaptiveDummyAdversary (In := SmtInput) (Out := List Bool) (View := BHView)
      (fun _ => ∅) BHNetQ BHNetR
    let S := bhOTPSimSampled F d (fun _ => ∅)
    (TypedPush.run (plugSystem
        (protoHoleCtx (adaptiveAdvComp D κ) (adaptiveEnvComp (bhHonestEnv F d m) κ))
        ((adaptiveRouterCtx .adaptive ∅).plugSub
          (adaptiveInnerSub (bhOTPChannelSampled F d) κ ∅))) z fuel₁).eval =
        PMF.pure (some true) ∧
    (TypedPush.run (plugSystem
        (protoHoleCtx (adaptiveAdvComp S κ) (adaptiveEnvComp (bhHonestEnv F d m) κ))
        ((adaptiveRouterCtx .adaptive ∅).plugSub
          (adaptiveInnerSub (fsmtGroupAdaptive F d) κ ∅))) z fuel₂).eval =
        PMF.pure (some true) := by
  intro D S
  have hZ : ProbOracleComp.IsQueryBounded (bhHonestEnv F d m κ z) 10 :=
    (isQueryBounded_bhHonestEnv F d m κ z).of_le fun q => by cases q <;> simp
  refine ⟨?_, ?_⟩
  · exact (eval_run_plugSystem_adaptiveRouter_eq_adaptiveExec .adaptive (bhOTPChannelSampled F d)
      D _ κ z hZ (Machine.isExtQueryBounded_id _) hfuel₁).trans
      (by rw [eval_adaptiveExec_bhOTPChannelSampled_honest_complete, PMF.pure_map])
  · exact (eval_run_plugSystem_adaptiveRouter_eq_adaptiveExec .adaptive (fsmtGroupAdaptive F d)
      S _ κ z hZ (isExtQueryBounded_bhOTPSimSampled F d _ κ) hfuel₂).trans
      (by rw [eval_adaptiveExec_fsmt_bhOTPSimSampled_honest_complete, PMF.pure_map])

private theorem eval_run_threshold_of_prefix {Node : Type} [DecidableEq Node] [FinEnum Node]
    {eSig : PortSig} {nSig : Node → PortSig} (S : TypedSystem eSig nSig) (z : List Bool)
    {st₀ : SystemState S} {k : ℕ} {b : Bool} (hinit : (initSystem S).eval = PMF.pure st₀)
    (hpre : ∀ f, ∃ ts st d e', ts.output = none ∧ ts.token = .env d ∧
      S.env.handle d st.env = pure (.decide b, e') ∧
      TypedPush.runFrom S (f + k) (SchedulerState.initial z) st₀ = TypedPush.runFrom S f ts st) :
    (∀ fuel ≤ k, (TypedPush.run S z fuel).eval = PMF.pure none) ∧
      (∀ fuel, k + 1 ≤ fuel → (TypedPush.run S z fuel).eval = PMF.pure (some b)) := by
  have hk : (TypedPush.run S z k).eval = PMF.pure none := by
    obtain ⟨ts, st, _, _, ho, _, _, hr⟩ := hpre 0
    rw [eval_run, hinit, PMF.pure_bind, ← Nat.zero_add k, hr, TypedPush.runFrom_zero,
      ProbComp.eval_pure, PMF.pure_map, ho]
  have hk1 : (TypedPush.run S z (k + 1)).eval = PMF.pure (some b) := by
    obtain ⟨ts, st, _, _, ho, ht, he, hr⟩ := hpre 1
    rw [eval_run, hinit, PMF.pure_bind, Nat.add_comm k 1, hr,
      runFrom_succ_env_of_pure S 0 ho ht he, TypedPush.runFrom_zero, ProbComp.eval_pure,
      PMF.pure_map]
    rfl
  exact ⟨fun fuel hf => PMF.ext_of_apply_some fun c => le_antisymm
      ((eval_run_some_mono S z hf c).trans (by simp [hk])) (by simp),
    fun fuel hf => (eval_run_eq_of_none_eq_zero S z (by simp [hk1]) hf).trans hk1⟩

private theorem eval_run_real_corruptProbe (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (κ : ℕ) (z : List Bool) {i : Fin 2} (hi : i ∉ C₀ κ) :
    let Sys := adaptiveTypedPushSystem mode (bhOTPChannelSampled F d)
      (adaptiveDummyAdversary C₀ BHNetQ BHNetR) (bhCorruptProbeEnv i) κ
    (∀ fuel ≤ 4, (TypedPush.run Sys z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 5 ≤ fuel →
        (TypedPush.run Sys z fuel).eval = PMF.pure (some (decide (mode = .adaptive)))) := by
  intro Sys
  let s₁ : BHState := { corrupted := C₀ κ }
  let rs₀ : AdaptiveRouterState BHState BHView 2 :=
    { inner := s₁, corrupted := C₀ κ, trace := fun j => [bhViewOf j s₁] }
  let st₀ : SystemState Sys :=
    SystemState.mk none fun r => PushRole.casesOn r (AdaptiveAdvState.idle PUnit.unit) rs₀
  have hinit : (initSystem Sys).eval = PMF.pure st₀ := by
    rw [eval_init_adaptiveTypedPushSystem]
    simp only [adaptiveDummyAdversary, Machine.id, adaptiveRouter, bhOTPChannelSampled,
      ProbComp.eval_pure, ProbComp.eval_bind, PMF.pure_bind, PMF.pure_map]
    have ha := applyInitialCorruptions_bhOTPChannelSampled F d κ (C₀ κ)
    exact congrArg PMF.pure (by
      change SystemState.mk (S := Sys) none
        (fun r => PushRole.casesOn r (AdaptiveAdvState.idle PUnit.unit)
          ({ inner := (bhOTPChannelSampled F d).applyInitialCorruptions κ (C₀ κ) {}
             corrupted := C₀ κ
             trace := fun j => [bhViewOf j (bhSanitizeState F (d κ)
               ((bhOTPChannelSampled F d).applyInitialCorruptions κ (C₀ κ) {}))] } :
            AdaptiveRouterState BHState BHView 2)) = st₀
      simp only [ha, bhSanitizeState_empty, st₀, rs₀, s₁])
  let rep : Option (CorruptionReport BHView) := match mode with
    | .static => none
    | .adaptive => some { current := bhViewOf i { corrupted := insert i (C₀ κ) }, history := none }
  let rs₁ : AdaptiveRouterState BHState BHView 2 := match mode with
    | .static => rs₀
    | .adaptive => { inner := { corrupted := insert i (C₀ κ) }
                     corrupted := insert i (C₀ κ), trace := rs₀.trace }
  have hproto : (Sys.comp .proto).handle ⟨.netQuery, .corrupt i⟩ rs₀ =
      pure (.emit .netReply (.corrupt rep), rs₁) := by
    cases mode <;>
      simp only [Sys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
        adaptiveClosedProtoComp, adaptiveRouter, AdaptiveProtocol.corruptionReport,
        bhOTPChannelSampled, StateT.run, rs₀, s₁, hi, ↓reduceIte, bhSanitizeState_empty,
        Machine.closeProgram_pure, pure_bind, rep, rs₁]
    rfl
  refine eval_run_threshold_of_prefix Sys z (k := 4) hinit fun f => ?_
  have hr := (runFrom_succ_env_of_pure Sys (f + 3)
    (ts := SchedulerState.initial z) (st := st₀) rfl rfl rfl)
  rw [runFrom_succ_node_of_pure Sys (f + 2) (i := .adv) rfl rfl (Finset.notMem_empty _) rfl,
    runFrom_succ_node_of_pure Sys (f + 1) (i := .proto) rfl rfl (Finset.notMem_empty _) hproto,
    runFrom_succ_node_of_pure Sys f (i := .adv) rfl rfl (Finset.notMem_empty _) rfl] at hr
  exact ⟨_, _, _, none, rfl, rfl, by cases mode <;> rfl, hr⟩

private abbrev smtStatusZero : SmtStatus :=
  { submitted := false, live := false, receiverActive := false }

private noncomputable def idealCorruptCont1 (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) (C : Finset (Fin 2)) (i : Fin 2)
    (rSt : AdaptiveNetR (List Bool) SmtStatus (Option (List Bool))) :
    ProbOracleComp FsmtNetSpec (AdaptiveNetR (List Bool) BHNetR BHView × (PUnit × BHSimState)) :=
  let sm : SmtStatus := match rSt with | .net sm => sm | _ => smtStatusZero
  bhSimSyncSenderSampled F κ desc sm { corrupted := C } >>= fun bh₁ =>
    bhSimSyncRecvSampled F κ desc sm bh₁ >>= fun bh₂ =>
      bhSimSyncDeliverSampled F κ desc sm { bh := { corrupted := C } } bh₂ >>= fun st₁ =>
        bhSimBodySampled F κ desc (.corrupt i) st₁ >>= fun p =>
          pure (p.1, (PUnit.unit, p.2))

private def idealCorruptFin (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (i : Fin 2)
    (rC : AdaptiveNetR (List Bool) SmtStatus (Option (List Bool))) :
    CorruptionReport BHView × BHSimState :=
  let bh₁ : BHState := { corrupted := insert i C }
  if i = 0 then
    let bh₂ := { bh₁ with pendingMsg := bhSanitizeOpt F desc (fsmtCorruptMsgOf rC) }
    (⟨bhViewOf 0 bh₂, none⟩, { bh := bh₂ })
  else (⟨bhViewOf 1 bh₁, none⟩, { bh := bh₁ })

private theorem fsmt_applyInit_smt (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :
    ((fsmtGroupAdaptive F d).applyInitialCorruptions κ C { smt := { secParam := κ } }).smt =
      { secParam := κ } := by
  have hfold (l : List (Fin 2)) (s : AdaptiveSmtState) (hs : s.smt = { secParam := κ }) :
      (l.foldl (fun acc j => if j ∈ C then (fsmtGroupAdaptive F d).onCorrupt κ j acc else acc)
        s).smt = { secParam := κ } := by
    induction l generalizing s with
    | nil => exact hs
    | cons _ _ ih =>
      refine ih _ ?_
      dsimp only [fsmtGroupAdaptive]
      split_ifs <;> exact hs
  exact hfold (List.finRange 2) _ rfl

private theorem idealCorrupt_adv_step1 (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2)) (κ : ℕ) (i : Fin 2) :
    let D := adaptiveDummyAdversary (In := SmtInput) (Out := List Bool) (View := BHView)
      C₀ BHNetQ BHNetR
    (adaptiveAdvComp (compAdaptiveSim (bhOTPSimSampled F d C₀) D) κ).handle
      ⟨.advQuery, .corrupt i⟩ (.idle (PUnit.unit, { bh := { corrupted := C₀ κ } })) =
      pure (.emit .netQuery (.net .status),
        .waiting (idealCorruptCont1 F κ (d κ) (C₀ κ) i)) := by
  intro D
  have hh : (((compAdaptiveSim (bhOTPSimSampled F d C₀) D).machine κ).handle (.corrupt i)).run
      (PUnit.unit, { bh := { corrupted := C₀ κ } }) =
      queryNet (.net .status) >>= idealCorruptCont1 F κ (d κ) (C₀ κ) i := by
    simp only [compAdaptiveSim, D, adaptiveDummyAdversary, Machine.comp, Machine.id,
      StateT.run_lift, StateT.run, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_pure, bhOTPSimSampled, bhSimSyncSampled, StateT.mk,
      bhSanitizeState_empty, bind_assoc, map_bind, map_pure, Equiv.prodAssoc_apply]
    rfl
  change adaptiveAdvAction <$> advance _ = _
  rw [hh]
  rfl

private theorem idealCorrupt_adv_step2 (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C) :
    idealCorruptCont1 F κ desc C i (.net smtStatusZero) =
      queryNet (.corrupt i) >>= fun rC =>
        pure (AdaptiveNetR.corrupt (some (idealCorruptFin F desc C i rC).1),
          (PUnit.unit, (idealCorruptFin F desc C i rC).2)) := by
  simp only [idealCorruptCont1, bhSimSyncSenderSampled,
    bhSimSyncRecvSampled, bhSimSyncDeliverSampled, bhSimBodySampled, hi, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
  exact bind_congr fun rC => by by_cases hi0 : i = 0 <;> simp [hi0, idealCorruptFin]

private theorem eval_run_ideal_corruptProbe (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (κ : ℕ) (z : List Bool) {i : Fin 2} (hi : i ∉ C₀ κ) :
    let D := adaptiveDummyAdversary (In := SmtInput) (Out := List Bool) (View := BHView)
      C₀ BHNetQ BHNetR
    let Sys := adaptiveTypedPushSystem mode (fsmtGroupAdaptive F d)
      (compAdaptiveSim (bhOTPSimSampled F d C₀) D) (bhCorruptProbeEnv i) κ
    (∀ fuel ≤ 6, (TypedPush.run Sys z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run Sys z fuel).eval = PMF.pure (some true)) := by
  intro D Sys
  let sA₀ : PUnit.{1} × BHSimState := (PUnit.unit, { bh := { corrupted := C₀ κ } })
  let fs₀ : AdaptiveSmtState :=
    (fsmtGroupAdaptive F d).applyInitialCorruptions κ (C₀ κ) { smt := { secParam := κ } }
  let rs₀ : AdaptiveRouterState AdaptiveSmtState (Option (List Bool)) 2 :=
    { inner := fs₀, corrupted := C₀ κ, trace := fun j => [fsmtGroupReveal κ fs₀ j] }
  let rs₁ := (fsmtGroupAdaptive F d).recordSnapshot κ fs₀ (C₀ κ) rs₀.trace
  let c1 := idealCorruptCont1 F κ (d κ) (C₀ κ) i
  let finR := idealCorruptFin F (d κ) (C₀ κ) i
  let c2 (rC) : ProbOracleComp FsmtNetSpec
      (AdaptiveNetR (List Bool) BHNetR BHView × (PUnit.{1} × BHSimState)) :=
    pure (AdaptiveNetR.corrupt (some (finR rC).1), (PUnit.unit, (finR rC).2))
  let repF : Option (CorruptionReport (Option (List Bool))) := match mode with
    | .static => none
    | .adaptive => some ((fsmtGroupAdaptive F d).corruptionReport κ i
        { inner := (fsmtGroupAdaptive F d).onCorrupt κ i fs₀
          corrupted := insert i (C₀ κ), trace := rs₁.trace })
  let rs₂ : AdaptiveRouterState AdaptiveSmtState (Option (List Bool)) 2 := match mode with
    | .static => rs₁
    | .adaptive => { inner := (fsmtGroupAdaptive F d).onCorrupt κ i fs₀
                     corrupted := insert i (C₀ κ), trace := rs₁.trace }
  have hinit : (initSystem Sys).eval = PMF.pure
      (SystemState.mk none fun r => PushRole.casesOn r (AdaptiveAdvState.idle sA₀) rs₀) := by
    rw [eval_init_adaptiveTypedPushSystem]
    simp only [compAdaptiveSim, D, adaptiveDummyAdversary, Machine.comp, Machine.id,
      bhOTPSimSampled, adaptiveRouter, fsmtGroupAdaptive, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.pure_map]
    rfl
  have ha1 : (Sys.comp .adv).handle ⟨.advQuery, .corrupt i⟩ (.idle sA₀) =
      pure (.emit .netQuery (.net .status), .waiting c1) :=
    idealCorrupt_adv_step1 F d C₀ κ i
  have hp1 : (Sys.comp .proto).handle ⟨.netQuery, .net .status⟩ rs₀ =
      pure (.emit .netReply (.net smtStatusZero), rs₁) := by
    have hsmt : fs₀.smt = { secParam := κ } := fsmt_applyInit_smt F d κ (C₀ κ)
    simp only [Sys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp, adaptiveClosedProtoComp,
      adaptiveRouter, fsmtGroupAdaptive, AdaptiveSmtState.backdoor, SmtState.backdoor, StateT.run,
      rs₀, hsmt, pure_bind, Machine.closeProgram_pure, smtStatusZero, rs₁]
    rw [← hsmt]
    rfl
  have ha2 : (Sys.comp .adv).handle ⟨.netReply, .net smtStatusZero⟩ (.waiting c1) =
      pure (.emit .netQuery (.corrupt i), .waiting c2) :=
    congrArg (fun p => adaptiveAdvAction (AdvQ := AdaptiveNetQ 2 SmtInput BHNetQ) <$> advance p)
      (idealCorrupt_adv_step2 F κ (d κ) (C₀ κ) hi)
  have hp2 : (Sys.comp .proto).handle ⟨.netQuery, .corrupt i⟩ rs₁ =
      pure (.emit .netReply (.corrupt repF), rs₂) := by
    cases mode <;>
      simp only [Sys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
        adaptiveClosedProtoComp, adaptiveRouter, AdaptiveProtocol.recordSnapshot, StateT.run,
        rs₁, hi, ↓reduceIte, Machine.closeProgram_pure, pure_bind, repF, rs₂] <;> rfl
  refine eval_run_threshold_of_prefix Sys z (k := 6) hinit fun f => ?_
  have hr := runFrom_succ_env_of_pure Sys (f + 5) (ts := SchedulerState.initial z)
    (st := SystemState.mk none fun r => PushRole.casesOn r (AdaptiveAdvState.idle sA₀) rs₀)
    rfl rfl rfl
  rw [runFrom_succ_node_of_pure Sys (f + 4) (i := .adv) rfl rfl (Finset.notMem_empty _) ha1,
    runFrom_succ_node_of_pure Sys (f + 3) (i := .proto) rfl rfl (Finset.notMem_empty _) hp1,
    runFrom_succ_node_of_pure Sys (f + 2) (i := .adv) rfl rfl (Finset.notMem_empty _) ha2,
    runFrom_succ_node_of_pure Sys (f + 1) (i := .proto) rfl rfl (Finset.notMem_empty _) hp2,
    runFrom_succ_node_of_pure Sys f (i := .adv) rfl rfl (Finset.notMem_empty _) rfl] at hr
  exact ⟨_, _, _, none, rfl, rfl, rfl, hr⟩

/-- **Exact scheduler-fuel thresholds and timeout separations on `bhCorruptProbeEnv i`
(`i ∉ C₀ κ`, `bZ = 1`):** in `.adaptive` mode, the real run with `adaptiveDummyAdversary` has exact
threshold `4 < 5 = ucPullBridgeFuel 1 1`, while the ideal run with
`compAdaptiveSim (bhOTPSimSampled F d C₀) D` has exact threshold `6 < 7` (one `.net .status` plus
one `.corrupt i` round trip). Either `fuel₁ ≤ 4` (with `7 ≤ fuel₂`) or `fuel₂ ≤ 6` (with
`5 ≤ fuel₁`, including shared fuel `5 = ucPullBridgeFuel 1 1`) incurs timeout-induced
`Game.advantage = 1`, whereas `5 ≤ fuel₁` and `7 ≤ fuel₂` give `Game.advantage = 0`. (Scheduler
timeouts, not protocol attacks; `ucPullBridgeFuel 1 5 = 13` is a sufficient worst-case bound.) -/
theorem eval_run_adaptiveTypedPushSystem_bhOTP_corruptProbe_threshold
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (κ : ℕ) (z : List Bool) {i : Fin 2} (hi : i ∉ C₀ κ) :
    let D := adaptiveDummyAdversary (In := SmtInput) (Out := List Bool) (View := BHView)
      C₀ BHNetQ BHNetR
    let sysR := adaptiveTypedPushSystem .adaptive (bhOTPChannelSampled F d) D
      (bhCorruptProbeEnv i) κ
    let sysI := adaptiveTypedPushSystem .adaptive (fsmtGroupAdaptive F d)
      (compAdaptiveSim (bhOTPSimSampled F d C₀) D) (bhCorruptProbeEnv i) κ
    (∀ fuel ≤ 4, (TypedPush.run sysR z fuel).eval = PMF.pure none) ∧
    (∀ fuel, 5 ≤ fuel → (TypedPush.run sysR z fuel).eval = PMF.pure (some true)) ∧
    (∀ fuel ≤ 6, (TypedPush.run sysI z fuel).eval = PMF.pure none) ∧
    (∀ fuel, 7 ≤ fuel → (TypedPush.run sysI z fuel).eval = PMF.pure (some true)) ∧
    (∀ fuel₁ fuel₂, fuel₁ ≤ 4 → 7 ≤ fuel₂ →
      Game.advantage (TypedPush.exec sysR z fuel₁).eval (TypedPush.exec sysI z fuel₂).eval = 1) ∧
    (∀ fuel₁ fuel₂, 5 ≤ fuel₁ → fuel₂ ≤ 6 →
      Game.advantage (TypedPush.exec sysR z fuel₁).eval (TypedPush.exec sysI z fuel₂).eval = 1) ∧
    (∀ fuel₁ fuel₂, 5 ≤ fuel₁ → 7 ≤ fuel₂ →
      Game.advantage (TypedPush.exec sysR z fuel₁).eval
        (TypedPush.exec sysI z fuel₂).eval = 0) := by
  obtain ⟨hRlo, hRhi⟩ := eval_run_real_corruptProbe .adaptive F d C₀ κ z hi
  obtain ⟨hIlo, hIhi⟩ := eval_run_ideal_corruptProbe .adaptive F d C₀ κ z hi
  simp only [decide_true] at hRhi
  refine ⟨hRlo, hRhi, hIlo, hIhi, fun f₁ f₂ h₁ h₂ => ?_, fun f₁ f₂ h₁ h₂ => ?_,
    fun f₁ f₂ h₁ h₂ => ?_⟩
  · rw [TypedPush.eval_exec, TypedPush.eval_exec, hRlo f₁ h₁, hIhi f₂ h₂, PMF.pure_map,
      PMF.pure_map]
    exact Game.advantage_pure_of_ne (by decide)
  · rw [TypedPush.eval_exec, TypedPush.eval_exec, hRhi f₁ h₁, hIlo f₂ h₂, PMF.pure_map,
      PMF.pure_map]
    exact Game.advantage_pure_of_ne (by decide)
  · rw [TypedPush.eval_exec, TypedPush.eval_exec, hRhi f₁ h₁, hIhi f₂ h₂, PMF.pure_map]
    exact Game.advantage_self _

/-- **`.static`-mode separation:** whenever `i ∉ C₀ κ`, `bhOTPSimSampled` fails to simulate
`bhOTPChannelSampled` in `CorruptionMode.static` even at arbitrarily large fuel (`5 ≤ fuel₁`,
`7 ≤ fuel₂`): `bhCorruptProbeEnv i` receives `.corrupt none` (output `false`) in the real run and
`.corrupt (some _)` (output `true`) in the ideal run, giving `Game.advantage = 1`. -/
theorem adaptiveTypedPush_bhOTPChannelSampled_static_separation
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2))
    (κ : ℕ) (z : List Bool) {i : Fin 2} (hi : i ∉ C₀ κ) {fuel₁ fuel₂ : ℕ}
    (hfuel₁ : 5 ≤ fuel₁) (hfuel₂ : 7 ≤ fuel₂) :
    let D := adaptiveDummyAdversary (In := SmtInput) (Out := List Bool) (View := BHView)
      C₀ BHNetQ BHNetR
    let sysR := adaptiveTypedPushSystem .static (bhOTPChannelSampled F d) D
      (bhCorruptProbeEnv i) κ
    let sysI := adaptiveTypedPushSystem .static (fsmtGroupAdaptive F d)
      (compAdaptiveSim (bhOTPSimSampled F d C₀) D) (bhCorruptProbeEnv i) κ
    (TypedPush.run sysR z fuel₁).eval = PMF.pure (some false) ∧
    (TypedPush.run sysI z fuel₂).eval = PMF.pure (some true) ∧
    Game.advantage (TypedPush.exec sysR z fuel₁).eval (TypedPush.exec sysI z fuel₂).eval = 1 := by
  have hR := (eval_run_real_corruptProbe .static F d C₀ κ z hi).2 fuel₁ hfuel₁
  have hI := (eval_run_ideal_corruptProbe .static F d C₀ κ z hi).2 fuel₂ hfuel₂
  simp only [show decide (CorruptionMode.static = .adaptive) = false by decide] at hR
  refine ⟨hR, hI, ?_⟩
  rw [TypedPush.eval_exec, TypedPush.eval_exec, hR, hI, PMF.pure_map, PMF.pure_map]
  exact Game.advantage_pure_of_ne (by decide)

end CompletenessAndSharpness

/-! ### 3. Inline closed non-vacuity and falsifiability witnesses -/

noncomputable section Witnesses

private def tpD23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

private abbrev tpF := schnorrDecodableGroups
private abbrev tpConstD23 : ℕ → tpF.Desc := fun _ => tpD23
private abbrev tpNet := WordPort.adaptiveNet smtParty bhNetPort bhViewDecoder
private abbrev tpReal := bhOTPChannelSampled tpF tpConstD23
private abbrev tpIdeal := fsmtGroupAdaptive tpF tpConstD23
private abbrev tpDummy (C : ℕ → Finset (Fin 2)) :=
  adaptiveDummyAdversary (In := SmtInput) (Out := List Bool) (View := BHView) C BHNetQ BHNetR
private abbrev tpProf :=
  AdaptiveProfile.execCut .adaptive smtParty bhNetPort bhViewDecoder tpNet tpReal

private theorem bhCorruptProbeEnv_isPPT (i : Fin 2) :
    (bhCorruptProbeEnv i).IsPPT smtParty tpNet := by
  let iE := WordInterface.adaptiveExec smtParty tpNet
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  refine (iE.isOraclePPTOn_lowerWith_queryBind (q := fun _ => Sum.inr (.corrupt i))
    (k := fun _ w => pure (w.headD false && (!w.tail.headD false && w.tail.tail.headD false)))
    (.const (Sum.inr ())) (.const _) hlim
    (iE.isOraclePPTOn_lowerWith_pure (by realize_ppt))).of_eq fun _ =>
      congrArg _ (bind_congr fun r => ?_)
  rcases r with _ | (_ | _) | _ <;> rfl

private theorem tpCorruptProbe_tests (C : ℕ → Finset (Fin 2)) (i : Fin 2) :
    tpProf.Tests smtParty tpNet (tpDummy C) (bhCorruptProbeEnv i) := by
  have hB := polynomiallyBounded_elemLenBound tpF.toPrimeOrderGroupFamily
    (ComputableInPolyTime.const tpD23)
  exact ⟨bhCorruptProbeEnv_isPPT i, adaptiveAdversaryCap_dummy smtParty tpNet C _,
    (bhOTPChannelSampled_isReachableReplyBounded tpF hB).replyCapOn_router
      bhViewDecoder rfl .adaptive C _⟩

/- Positive closed non-vacuity on the order-`11` Schnorr group (`tpD23`, `|encNat 11| = 4`): tight
budgets at `κ = 3`, honest completion, `execCut` admission and DDH-free `IsPPT encBool` output laws
on `bhCorruptProbeEnv 1` at `C₁ = {0}`, DDH-free `4 / 2 ^ κ` `Game.IndistinguishableWithin`,
modular-router `plugSystem` bound `< 1` on `bhZeroPadEnv`, and exact shared-fuel `5` timeout
separation (`1 > 4 / 2 ^ 3`). -/
private example :
    let C₁ : ℕ → Finset (Fin 2) := fun _ => {0}
    let D := tpDummy C₁
    let S := compAdaptiveSim (bhOTPSimSampled tpF tpConstD23 C₁) D
    let Z := bhCorruptProbeEnv 1
    let Z0 := bhZeroPadEnv tpF tpConstD23
    (tpReal.machine 3).IsBounded 7 ∧
      ((bhOTPSimSampled tpF tpConstD23 C₁).machine 3).IsExtQueryBounded 5 ∧
      ¬ ((bhOTPSimSampled tpF tpConstD23 C₁).machine 3).IsExtQueryBounded 4 ∧
      ((bhOTPSimSampled tpF tpConstD23 C₁).machine 3).IsBounded 25 ∧
      (TypedPush.run (adaptiveTypedPushSystem .adaptive tpReal (tpDummy fun _ => ∅)
        (bhHonestEnv tpF tpConstD23 fun _ => tpF.generator tpD23) 3) [] 41).eval =
        PMF.pure (some true) ∧
      (TypedPush.run (adaptiveTypedPushSystem .adaptive tpIdeal
        (bhOTPSimSampled tpF tpConstD23 fun _ => ∅)
        (bhHonestEnv tpF tpConstD23 fun _ => tpF.generator tpD23) 3) [] 121).eval =
        PMF.pure (some true) ∧
      tpProf.Eligible tpNet D ∧ tpProf.Tests smtParty tpNet D Z ∧
      IsPPT encBool (fun κ z => TypedPush.exec
        (adaptiveTypedPushSystem .adaptive tpReal D Z κ) z 5) ∧
      IsPPT encBool (fun κ z => TypedPush.exec
        (adaptiveTypedPushSystem .adaptive tpIdeal S Z κ) z 13) ∧
      Game.IndistinguishableWithin
        (fun test κ => typedPushGame
          (adaptiveTypedPushSystem .adaptive tpReal D (AdaptiveTest.env test) κ)
          (AdaptiveTest.aux test) 5)
        (fun test κ => typedPushGame
          (adaptiveTypedPushSystem .adaptive tpIdeal S (AdaptiveTest.env test) κ)
          (AdaptiveTest.aux test) 13)
        (fun κ (_ : Unit) test =>
          ProbOracleComp.IsQueryBounded (AdaptiveTest.env test κ (AdaptiveTest.aux test)) 1)
        (fun κ _ => (4 : ℝ≥0) / 2 ^ κ) ∧
      Game.advantage
        (sampled (fun k z => TypedPush.exec
          (plugSystem (protoHoleCtx (adaptiveAdvComp D k) (adaptiveEnvComp Z0 k))
            ((adaptiveRouterCtx .adaptive (C₁ k)).plugSub (adaptiveInnerSub tpReal k (C₁ k))))
          z 99) (fun _ => pure []) 3)
        (sampled (fun k z => TypedPush.exec
          (plugSystem (protoHoleCtx (adaptiveAdvComp S k) (adaptiveEnvComp Z0 k))
            ((adaptiveRouterCtx .adaptive (C₁ k)).plugSub (adaptiveInnerSub tpIdeal k (C₁ k))))
          z 291) (fun _ => pure []) 3) < 1 ∧
      Game.advantage
        (TypedPush.exec (adaptiveTypedPushSystem .adaptive tpReal D Z 3) [] 5).eval
        (TypedPush.exec (adaptiveTypedPushSystem .adaptive tpIdeal S Z 3) [] 5).eval = 1 := by
  intro C₁ D S Z Z0
  have hDi : D.initial = C₁ := rfl
  have hL : (encNat (tpF.order (tpConstD23 3))).length = 4 := by decide
  have hElig : tpProf.Eligible tpNet D := ⟨Machine.isPPTFamily_id _, .const {0}⟩
  have hTest : tpProf.Tests smtParty tpNet D Z := tpCorruptProbe_tests C₁ 1
  have hZq (κ z) : ProbOracleComp.IsQueryBounded (Z κ z) 1 :=
    (isQueryBounded_bhCorruptProbeEnv 1 κ z).of_le fun q => by cases q <;> simp
  obtain ⟨hPR, hPI⟩ := isPPT_adaptiveTypedPush_bhOTPChannelSampled .adaptive tpF (.const tpD23)
    tpNet hElig (bhCorruptProbeEnv_isPPT 1) (adaptiveAdversaryCap_dummy smtParty tpNet C₁ Z) hZq
    (fun _ => Machine.isExtQueryBounded_id _) (fuel₁ := fun _ _ => 5) (fuel₂ := fun _ _ => 13)
    (fun _ _ => by decide) (fun _ _ => by decide)
  obtain ⟨hHR, hHI, _⟩ := eval_run_adaptiveTypedPushSystem_bhOTPChannelSampled_honest_complete
    tpF tpConstD23 (fun _ => tpF.generator tpD23) 3 [] (fuel₁ := 41) (fuel₂ := 121)
    (by decide) (by decide)
  obtain ⟨_, hplug⟩ := plugSystem_adaptiveRouter_bhOTPChannelSampled_concrete_bound
    tpF tpConstD23 D Z0 (fun _ => pure []) 3 (bZ := fun _ => 8) (tA := 1)
    (fuel₁ := fun _ => 99) (fuel₂ := fun _ => 291) (Machine.isExtQueryBounded_id _)
    (fun z _ => (bhZeroPadEnv_isQueryBounded tpF tpConstD23 3 z).of_le fun q => by cases q <;> simp)
    (fun _ _ => by decide) (fun _ _ => by decide)
  have hInd := adaptiveTypedPush_bhOTPSampled_nonempty_indistinguishableWithin tpF tpConstD23 D
    (fun _ => (Finset.singleton_nonempty 0).ne_empty) (fuel₁ := fun _ _ => 5)
    (fuel₂ := fun _ _ => 13)
    (fun _ (_ : Unit) _ h => ⟨1, 1, h, Machine.isExtQueryBounded_id _, by decide, by decide⟩)
  rw [hDi] at hPI hplug hInd
  rw [ite_eq_right (Finset.singleton_nonempty (0 : Fin 2)).ne_empty] at hplug
  obtain ⟨_, _, _, _, _, hsep5, _⟩ := eval_run_adaptiveTypedPushSystem_bhOTP_corruptProbe_threshold
    tpF tpConstD23 C₁ 3 [] (i := 1) (by decide)
  have hbp := isBounded_bhOTPChannelSampled tpF tpConstD23 3
  have hbs := isBounded_bhOTPSimSampled tpF tpConstD23 C₁ 3
  rw [hL] at hbp hbs
  dsimp only [S, D, Z, Z0, tpDummy, tpReal, tpIdeal] at hPR hPI hInd hplug hHR hHI hsep5 ⊢
  exact ⟨hbp, isExtQueryBounded_bhOTPSimSampled tpF tpConstD23 C₁ 3,
    not_isExtQueryBounded_four_bhOTPSimSampled tpF tpConstD23 C₁ 3, hbs, hHR, hHI, hElig, hTest,
    hPR, hPI, hInd, lt_of_le_of_lt hplug (by norm_num), hsep5 5 5 le_rfl (by decide)⟩

/- Negative falsifiability of dropping `DDH` (or `A.initial κ ≠ ∅`) on `tpD23` at `C₀ = ∅`
(`bhZeroPadEnv`, `bZ = 8`, `10 / 121 ≤ advantage + 5 / 2 ^ κ`, refuting `Computational.Close`),
`execCut` distinguisher strict-PPT, and `.static`-mode separation (`bhCorruptProbeEnv 0`). -/
private example :
    let C₀ : ℕ → Finset (Fin 2) := fun _ => ∅
    let D := tpDummy C₀
    let S := compAdaptiveSim (bhOTPSimSampled tpF tpConstD23 C₀) D
    let Z0 := bhZeroPadEnv tpF tpConstD23
    (bhDDHDistinguisher tpF C₀ (absorbAdaptiveAdversary D (bhCorruptProbeEnv 0)) []).IsPPT ∧
      ¬ Close
        (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive tpReal D Z0 κ) z 33)
        (fun κ z => TypedPush.exec (adaptiveTypedPushSystem .adaptive tpIdeal S Z0 κ) z 97) ∧
      Game.advantage
        (TypedPush.exec (adaptiveTypedPushSystem .static tpReal D (bhCorruptProbeEnv 0) 0)
          [] 5).eval
        (TypedPush.exec (adaptiveTypedPushSystem .static tpIdeal S (bhCorruptProbeEnv 0) 0)
          [] 13).eval = 1 := by
  intro C₀ D S Z0
  obtain ⟨_, hconc⟩ := adaptiveTypedPush_bhOTPChannelSampled_execCut_concrete_ddh tpF
    (.const tpD23) tpNet (A := D) ⟨Machine.isPPTFamily_id _, .const ∅⟩
  obtain ⟨_, hfix, _⟩ := hconc (bhCorruptProbeEnv 0) (tpCorruptProbe_tests C₀ 0)
  have hfix0 := (hfix []).1
  rw [show D.initial = C₀ from rfl] at hfix0
  obtain ⟨_, _, hstat⟩ := adaptiveTypedPush_bhOTPChannelSampled_static_separation tpF tpConstD23 C₀
    0 [] (i := 0) (Finset.notMem_empty 0) (fuel₁ := 5) (fuel₂ := 13) le_rfl (by decide)
  refine ⟨hfix0, fun hcl => not_negligible_const (c := (10 : ℝ≥0) / 121) (by norm_num) ?_, by
    dsimp only [S, D, tpDummy, tpReal, tpIdeal]
    exact hstat⟩
  have hneg := hcl (fun _ => pure []) (ComputableInPolyTime.const []).isPPTOn
  have h5 := Cslib.Crypto.negligible_const_div_two_pow 5
  have hle (κ : ℕ) : (10 : ℝ≥0) / 121 ≤
      Game.advantage
        (sampled (fun k z => TypedPush.exec (adaptiveTypedPushSystem .adaptive tpReal D Z0 k)
          z 33) (fun _ => pure []) κ)
        (sampled (fun k z => TypedPush.exec (adaptiveTypedPushSystem .adaptive tpIdeal S Z0 k)
          z 97) (fun _ => pure []) κ) + (5 : ℝ≥0) / 2 ^ κ := by
    have hZ0 : ProbOracleComp.IsQueryBounded (Z0 κ []) 8 :=
      (bhZeroPadEnv_isQueryBounded tpF tpConstD23 κ []).of_le fun q => by cases q <;> simp
    have hD : (D.machine κ).IsExtQueryBounded 1 := Machine.isExtQueryBounded_id _
    have hS : (S.machine κ).IsExtQueryBounded 5 := compSim_bhOTP_ext tpF tpConstD23 hD
    have hL := Game.closeTo_iff_advantage_le.mp
      (closeTo_eval_adaptiveExec_bhOTPChannelSampled .adaptive tpF tpConstD23 D Z0 κ []).symm
    have hR := Game.closeTo_iff_advantage_le.mp
      (closeTo_eval_adaptiveExec_bhOTPSimSampled tpF tpConstD23 C₀ Z0 κ [])
    have heq := bhZeroPadEnv_fsmt_advantage_eq tpF tpConstD23 [] κ
    have h10 : ((tpF.order tpD23 - 1 : ℕ) : ℝ≥0) / (tpF.order tpD23 : ℝ≥0) ^ 2 = 10 / 121 := by
      change ((11 - 1 : ℕ) : ℝ≥0) / (11 : ℝ≥0) ^ 2 = 10 / 121
      norm_num
    have h33 : ucPullBridgeFuel 8 1 ≤ 33 := by decide
    have h97 : ucPullBridgeFuel 8 5 ≤ 97 := by decide
    simp only [sampled, ProbComp.eval_pure, PMF.pure_bind]
    rw [eval_exec_adaptiveTypedPushSystem .adaptive tpReal D Z0 κ [] hZ0 hD h33,
      eval_exec_adaptiveTypedPushSystem .adaptive tpIdeal S Z0 κ [] hZ0 hS h97]
    dsimp only [S, D, tpDummy, tpReal, tpIdeal]
    rw [adaptiveExec_compAdaptiveSim, absorbAdaptiveAdversary_dummy]
    dsimp only [adaptiveAdvantage] at heq
    rw [← h10, ← heq]
    game_trans using [hL, le_rfl, hR]
  negligible using hle

end Witnesses

end Cslib.Crypto.Protocols.UC
