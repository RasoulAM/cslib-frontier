/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticSeparation
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.ToStatic
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut.Clamp
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveToStaticExecCut.Sharpness
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.StaticBridge
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.ToStatic.Separations
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped Static-from-Adaptive Transfers, Separations, and Sharpness in `UC.TypedPush`

This module lifts the execution-capped computational static-from-adaptive theorems of
`CslibFrontier/Crypto/Protocols/UC/PPT/AdaptiveToStaticExecCut.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT/AdaptiveToStaticExecCut/Separations.lean`, and
`CslibFrontier/Crypto/Protocols/UC/PPT/AdaptiveToStaticExecCut/Sharpness.lean` into the
statically typed three-role push runtime `adaptiveTypedPushSystem` (with `withExtQueryBound`),
pairing `UC.Computational.Close` transfers with closed strict-PPT output-distribution laws
(`IsPPT encBool`: both endpoints on all full `execCut` / `steadyExecCut` / `clampStatic` witness
transfers, and the real endpoint in `adaptiveTypedPush_static_execCut_to_adversaryCap`), and reusing
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/StaticBridge.lean` for unconditional all-fuel
mode independence and static-bridge agreement.

## Model and scope

All results are original library infrastructure (no cited theorem) in the fixed-`n`,
single-session, snapshot adaptive-corruption model embedded as wrapper-only pull components
(`adaptiveEnvComp`, `adaptiveAdvComp`) inside `adaptiveTypedPushSystem`, not arbitrary native
push participants, not Canetti's PPT ITM UC model ([Canetti2020]), and not ordinary static
`UC.exec`. `IsPPT encBool` certificates describe the output distribution of the embedded push
execution when external query bounds meet `ucPullBridgeFuel`; they do not certify a PPT push
scheduler. The `2`-party `Unit`-view `.erasing` `= 1` separation uses shared protocol state
updated by `onCorrupt` rather than isolated per-party local states.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPushSampled`,
  `Cslib.Crypto.Protocols.UC.TypedPush.withExtQueryBound`: auxiliary-averaged `Game` view of
  `adaptiveTypedPushSystem` (matching `UC.Computational.sampled`) and uniform external-query-bound
  profile strengthener for existential `execCut` lifts.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPushSampled_eq_sampled`,
  `adaptiveTypedPushSampled_ofStatic_eq_ucTypedPushSampled`,
  `adaptiveTypedPushSampled_static_eq_adaptive_of_noCorrupt`,
  `isPPT_adaptiveTypedPush_of_eq`: sampled-game bridge, unconditional all-fuel `StaticBridge`
  sampled identities, and `IsPPT encBool` output-law transport.
* `Cslib.Crypto.Protocols.UC.TypedPush.sampled_advantage_adaptiveTypedPush_static_clampStatic_le`,
  `adaptiveTypedPush_static_clampStatic_of_adaptive_witness`,
  `adaptiveTypedPush_static_execCut_of_adaptive`,
  `adaptiveTypedPush_static_steadyExecCut_of_adaptive`,
  `adaptiveTypedPush_static_execCut_to_adversaryCap`: factor-1 sampled advantage transfer and
  execution-capped `execCut` / `steadyExecCut` lifts (over `withExtQueryBound` profiles, returning
  the simulator external-query bound `tS`) with `Close` and closed `IsPPT encBool` output laws on
  `adaptiveTypedPushSystem` (`to_adversaryCap` certifies the real endpoint only; all others certify
  both endpoints).
* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPush_execCut_sep_bool`,
  `adaptiveTypedPush_execCut_sep_unit`,
  `exists_adaptiveTypedPush_execCut_clampStatic_protocolCap_failure`: execution-capped `1 / 2`
  and `= 1` separations (the `= 1` witness refuting every unbounded simulator and every ideal fuel
  `fuel₂` at `9 ≤ fuel₁`, paired with `0`-error static `ucTypedPushGame` equality at every fuel)
  and `AdaptiveProtocolCap .static` sharpness under `clampStatic` (exposing
  `IsQueryBounded (Z₁ κ z) 1` and `adaptiveTypedPushSystem .static` equality at `5 ≤ fuel`, with
  the `2 ^ (κ + 1) + 2 ≤ L` lower bound internal to the upstream witness).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4.4 and 7.1: background
  context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open Turing.MultiTapeTM
open UC.Computational (AdaptiveProfile AdaptiveWitness AdaptiveEmulatesOn AdaptiveBoundedEmulation
  AdaptiveProtocolCap Close)
open scoped NNReal

/-! ### Sampled games, `StaticBridge` identities, and `IsPPT` transport -/

section SampledAndPPT
variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}

/-- Auxiliary-averaged `Game` view of `adaptiveTypedPushSystem`. -/
noncomputable abbrev adaptiveTypedPushSampled (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) (draw : UC.Computational.Sampler) (κ : ℕ) : Game :=
  UC.Computational.sampled
    (fun κ' aux => exec (adaptiveTypedPushSystem mode P A Z κ') aux (fuel κ' aux)) draw κ

/-- `adaptiveTypedPushSampled` matches `UC.Computational.sampled (UC.adaptiveExec ...)` on
auxiliary support meeting `ucPullBridgeFuel`. -/
theorem adaptiveTypedPushSampled_eq_sampled (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) (draw : UC.Computational.Sampler) {κ tA : ℕ}
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hsuff : ∀ aux ∈ (draw κ).eval.support,
      ∃ bZ, ProbOracleComp.IsQueryBounded (Z κ aux) bZ ∧ ucPullBridgeFuel bZ tA ≤ fuel κ aux) :
    adaptiveTypedPushSampled mode P A Z fuel draw κ =
      UC.Computational.sampled (UC.adaptiveExec mode P A Z) draw κ :=
  PMF.bind_congr_on_support _ _ _ fun aux haux => by
    obtain ⟨bZ, hZ, hfuel⟩ := hsuff aux haux
    exact eval_exec_adaptiveTypedPushSystem mode P A Z κ aux hZ hA hfuel

/-- Unconditional all-fuel equality between lifted static `adaptiveTypedPushSampled` and
`ucTypedPushSampled`. -/
theorem adaptiveTypedPushSampled_ofStatic_eq_ucTypedPushSampled (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : ℕ → Finset (Fin n))
    (Z : UC.Environment n In Out AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) (draw : UC.Computational.Sampler) (κ : ℕ) :
    adaptiveTypedPushSampled mode P (UC.AdaptiveAdversary.ofStatic A C) Z.toAdaptive fuel draw κ =
      ucTypedPushSampled P.toStatic A (C κ) Z fuel draw κ :=
  PMF.bind_congr_on_support _ _ _ fun aux _ =>
    eval_exec_adaptiveTypedPushSystem_ofStatic mode P A C Z κ aux (fuel κ aux)

/-- Unconditional all-fuel mode independence for `adaptiveTypedPushSampled` under `NoNewCorrupt`. -/
theorem adaptiveTypedPushSampled_static_eq_adaptive_of_noCorrupt
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (hno : A.NoNewCorrupt)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) (draw : UC.Computational.Sampler) (κ : ℕ) :
    adaptiveTypedPushSampled .static P A Z fuel draw κ =
      adaptiveTypedPushSampled .adaptive P A Z fuel draw κ :=
  PMF.bind_congr_on_support _ _ _ fun aux _ =>
    eval_exec_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt P A hno Z κ aux (fuel κ aux)

/-- Transport `IsPPT encBool` from `UC.adaptiveExec` to `exec (adaptiveTypedPushSystem ...)`. -/
theorem isPPT_adaptiveTypedPush_of_eq (mode : UC.CorruptionMode)
    {P : UC.AdaptiveProtocol n In Out NetQ NetR View}
    {A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR}
    {Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR} {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hppt : IsPPT encBool (UC.adaptiveExec mode P A Z))
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => exec (adaptiveTypedPushSystem mode P A Z κ) z (fuel κ z)) :=
  hppt.congr fun κ z =>
    (eval_exec_adaptiveTypedPushSystem mode P A Z κ z (hZ κ z) (hA κ) (hfuel κ z)).symm

private theorem close_adaptiveTypedPush_of_close {N₁ R₁ V₁ N₂ R₂ V₂ : Type}
    {m₁ m₂ : UC.CorruptionMode}
    {X : UC.AdaptiveProtocol n In Out N₁ R₁ V₁} {F : UC.AdaptiveProtocol n In Out N₂ R₂ V₂}
    {A : UC.AdaptiveAdversary n In Out N₁ R₁ V₁ AdvQ AdvR}
    {S : UC.AdaptiveAdversary n In Out N₂ R₂ V₂ AdvQ AdvR}
    {Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR}
    {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ}
    (hclose : UC.Computational.Close (UC.adaptiveExec m₁ X A Z) (UC.adaptiveExec m₂ F S Z))
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) (tA κ))
    (hS : ∀ κ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) (tS κ))
    (hf₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hf₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel₂ κ z) :
    UC.Computational.Close
      (fun κ z => exec (adaptiveTypedPushSystem m₁ X A Z κ) z (fuel₁ κ z))
      (fun κ z => exec (adaptiveTypedPushSystem m₂ F S Z κ) z (fuel₂ κ z)) := by
  intro draw hdraw
  have h1 : ∀ κ, adaptiveTypedPushSampled m₁ X A Z fuel₁ draw κ =
      UC.Computational.sampled (UC.adaptiveExec m₁ X A Z) draw κ := fun κ =>
    adaptiveTypedPushSampled_eq_sampled m₁ X A Z fuel₁ draw (hA κ) fun aux _ =>
      ⟨bZ κ aux, hZ κ aux, hf₁ κ aux⟩
  simpa only [h1, fun κ => adaptiveTypedPushSampled_eq_sampled m₂ F S Z fuel₂ draw (hS κ)
    fun aux _ => ⟨bZ κ aux, hZ κ aux, hf₂ κ aux⟩] using hclose draw hdraw
end SampledAndPPT

/-! ### Factor-1 sampled transfer and execution-capped `execCut` lifts -/

section ExecCutLifts

variable {n : ℕ} {I O N₁ R₁ V₁ N₂ R₂ V₂ Q R : Type}
  {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
  {realNet : WordPort N₁ R₁} {encV₁ : V₁ ↪ List Bool} {dV₁ : Decoder encV₁}
  {idealNet : WordPort N₂ R₂} {encV₂ : V₂ ↪ List Bool} {dV₂ : Decoder encV₂}
  {X : UC.AdaptiveProtocol n I O N₁ R₁ V₁} {F : UC.AdaptiveProtocol n I O N₂ R₂ V₂}
  {A : UC.AdaptiveAdversary n I O N₁ R₁ V₁ Q R} {S : UC.AdaptiveAdversary n I O N₂ R₂ V₂ Q R}

/-- Factor-1 concrete sampled static-from-adaptive distinguishing-advantage bound on
`adaptiveTypedPushSystem`, lifting `sampled_advantage_static_clampStatic_le` with separated
real/ideal fuels `fuel₁, fuel₂` (meeting `ucPullBridgeFuel (bZ κ z)`) and `fuel₁', fuel₂'`
(meeting `ucPullBridgeFuel (bZ κ z + 1)`). -/
theorem sampled_advantage_adaptiveTypedPush_static_clampStatic_le
    (X : UC.AdaptiveProtocol n I O N₁ R₁ V₁) (F : UC.AdaptiveProtocol n I O N₂ R₂ V₂)
    (A : UC.AdaptiveAdversary n I O N₁ R₁ V₁ Q R) (S : UC.AdaptiveAdversary n I O N₂ R₂ V₂ Q R)
    (Z : UC.AdaptiveEnvironment n I O Q R) (draw : UC.Computational.Sampler) (κ : ℕ)
    {bZ fuel₁ fuel₂ fuel₁' fuel₂' : ℕ → List Bool → ℕ} {tA tS : ℕ}
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) tS)
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ κ z) tA ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ κ z) tS ≤ fuel₂ κ z)
    (hfuel₁' : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ κ z + 1) tA ≤ fuel₁' κ z)
    (hfuel₂' : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ κ z + 1) tS ≤ fuel₂' κ z) :
    Game.advantage
        (adaptiveTypedPushSampled .static X A Z fuel₁ draw κ)
        (adaptiveTypedPushSampled .static F S.clampStatic Z fuel₂ draw κ) ≤
      max (max
        (Game.advantage
          (adaptiveTypedPushSampled .adaptive X A.clampStatic
            (UC.statusPostEnv A.initial true Z) fuel₁' draw κ)
          (adaptiveTypedPushSampled .adaptive F S
            (UC.statusPostEnv A.initial true Z) fuel₂' draw κ))
        (Game.advantage
          (adaptiveTypedPushSampled .adaptive X A.clampStatic
            (UC.statusPostEnv A.initial false Z) fuel₁' draw κ)
          (adaptiveTypedPushSampled .adaptive F S
            (UC.statusPostEnv A.initial false Z) fuel₂' draw κ)))
        (Game.advantage
          (adaptiveTypedPushSampled .adaptive X A.clampStatic
            (UC.statusProbeEnv A.initial) fuel₁' draw κ)
          (adaptiveTypedPushSampled .adaptive F S
            (UC.statusProbeEnv A.initial) fuel₂' draw κ)) := by
  have hAc := isExtQueryBounded_clampStatic hA
  have hSc := isExtQueryBounded_clampStatic hS
  rw [adaptiveTypedPushSampled_eq_sampled .static X A Z fuel₁ draw hA
      (fun z hz => ⟨bZ κ z, hZ z hz, hfuel₁ z hz⟩),
    adaptiveTypedPushSampled_eq_sampled .static F S.clampStatic Z fuel₂ draw hSc
      (fun z hz => ⟨bZ κ z, hZ z hz, hfuel₂ z hz⟩),
    adaptiveTypedPushSampled_eq_sampled .adaptive X A.clampStatic _ fuel₁' draw hAc
      (fun z hz => ⟨bZ κ z + 1, isExtQueryBounded_statusPostEnv _ true (hZ z hz), hfuel₁' z hz⟩),
    adaptiveTypedPushSampled_eq_sampled .adaptive F S _ fuel₂' draw hS
      (fun z hz => ⟨bZ κ z + 1, isExtQueryBounded_statusPostEnv _ true (hZ z hz), hfuel₂' z hz⟩),
    adaptiveTypedPushSampled_eq_sampled .adaptive X A.clampStatic _ fuel₁' draw hAc
      (fun z hz => ⟨bZ κ z + 1, isExtQueryBounded_statusPostEnv _ false (hZ z hz), hfuel₁' z hz⟩),
    adaptiveTypedPushSampled_eq_sampled .adaptive F S _ fuel₂' draw hS
      (fun z hz => ⟨bZ κ z + 1, isExtQueryBounded_statusPostEnv _ false (hZ z hz), hfuel₂' z hz⟩),
    adaptiveTypedPushSampled_eq_sampled .adaptive X A.clampStatic _ fuel₁' draw hAc
      (fun z hz => ⟨1, isExtQueryBounded_statusProbeEnv _ κ z,
        (ucPullBridgeFuel_mono (Nat.succ_le_succ (Nat.zero_le _)) le_rfl).trans (hfuel₁' z hz)⟩),
    adaptiveTypedPushSampled_eq_sampled .adaptive F S _ fuel₂' draw hS
      (fun z hz => ⟨1, isExtQueryBounded_statusProbeEnv _ κ z,
        (ucPullBridgeFuel_mono (Nat.succ_le_succ (Nat.zero_le _)) le_rfl).trans (hfuel₂' z hz)⟩)]
  exact UC.Computational.sampled_advantage_static_clampStatic_le X F A S Z draw κ

/-- Lift a matched `.adaptive` `execCut` witness for `(A.clampStatic, S)` to a matched `.static`
`execCut` witness for `(A, S.clampStatic)` together with `Close` and closed `IsPPT encBool` output
laws on `adaptiveTypedPushSystem` (for every ideal `mode : UC.CorruptionMode` via `StaticBridge`)
with separated real/ideal fuels. -/
theorem adaptiveTypedPush_static_clampStatic_of_adaptive_witness
    (mode : UC.CorruptionMode)
    (hrouting : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hX : X.IsPPT party realNet dV₁) (hF : F.IsPPT party idealNet dV₂)
    (hA : A.IsPPT (WordPort.adaptiveNet party realNet dV₁) control)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (w : AdaptiveWitness .adaptive party control
      (AdaptiveProfile.execCut .adaptive party realNet dV₁ control X)
      (AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F) X F A.clampStatic S)
    (hcapF : ∀ Z, (AdaptiveProfile.execCut .static party realNet dV₁ control X).Tests
        party control A Z → AdaptiveProtocolCap .static party idealNet dV₂ F S.clampStatic Z) :
    AdaptiveWitness .static party control
      (AdaptiveProfile.execCut .static party realNet dV₁ control X)
      (AdaptiveProfile.execCut .static party idealNet dV₂ control F) X F A S.clampStatic ∧
    ∀ Z, (AdaptiveProfile.execCut .static party realNet dV₁ control X).Tests party control A Z →
      ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ},
        (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
        (∀ κ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) (tA κ)) →
        (∀ κ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) (tS κ)) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel₂ κ z) →
        Close (fun κ z => exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z))
          (fun κ z => exec (adaptiveTypedPushSystem mode F S.clampStatic Z κ) z (fuel₂ κ z)) ∧
        IsPPT encBool (fun κ z => exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z)) ∧
        IsPPT encBool (fun κ z =>
          exec (adaptiveTypedPushSystem mode F S.clampStatic Z κ) z (fuel₂ κ z)) := by
  have wSt := w.static_of_adaptive_of_protocolCap hAinit hcapF
  refine ⟨wSt, fun Z hz {bZ fuel₁ fuel₂ tA tS} hZ hAb hSb hf₁ hf₂ => ?_⟩
  have hSc := fun κ => isExtQueryBounded_clampStatic (hSb κ)
  have hEqMode : ∀ κ z,
      (exec (adaptiveTypedPushSystem mode F S.clampStatic Z κ) z (fuel₂ κ z)).eval =
      (exec (adaptiveTypedPushSystem .static F S.clampStatic Z κ) z (fuel₂ κ z)).eval :=
    fun κ z => mode.casesOn rfl (eval_exec_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt
      F S.clampStatic S.noNewCorrupt_clampStatic Z κ z (fuel₂ κ z)).symm
  have hRppt := isPPT_adaptiveTypedPush_of_eq .static
    (UC.Computational.isPPT_adaptiveExec_of_reachable .static hrouting hX hA hAinit hz.1 hz.2)
    hZ hAb hf₁
  have hIppt := (isPPT_adaptiveTypedPush_of_eq .static
    (wSt.isPPT_ideal_exec rfl id (fun ht => ht.2) hrouting hF hz) hZ hSc hf₂).congr
    fun κ z => (hEqMode κ z).symm
  exact ⟨fun draw hdraw => by
      have he : ∀ κ, adaptiveTypedPushSampled mode F S.clampStatic Z fuel₂ draw κ =
          adaptiveTypedPushSampled .static F S.clampStatic Z fuel₂ draw κ :=
        fun κ => PMF.bind_congr_on_support _ _ _ fun z _ => hEqMode κ z
      simpa only [he] using
        close_adaptiveTypedPush_of_close (wSt.close Z hz) hZ hAb hSc hf₁ hf₂ draw hdraw,
    hRppt, hIppt⟩

/-- Strengthen an `AdaptiveProfile` by additionally requiring a uniform per-security-parameter
external-query bound `tA : ℕ → ℕ` on admissible adversaries. -/
@[expose] def withExtQueryBound
    (p : AdaptiveProfile n I O N₁ R₁ V₁ Q R) : AdaptiveProfile n I O N₁ R₁ V₁ Q R :=
  { p with
    adversary := fun A =>
      p.adversary A ∧
        ∃ tA : ℕ → ℕ, ∀ κ q s,
          ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) (tA κ) }

private theorem unpack_extQueryBounded_witness
    {p p' : AdaptiveProfile n I O N₁ R₁ V₁ Q R}
    (h : AdaptiveEmulatesOn .adaptive party control (withExtQueryBound p)
      (withExtQueryBound (AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F)) X F)
    (hA : (withExtQueryBound p).Eligible control A.clampStatic)
    (hpT : ∀ Z, p'.Tests party control A.clampStatic Z → p.Tests party control A.clampStatic Z) :
    ∃ (S : UC.AdaptiveAdversary n I O N₂ R₂ V₂ Q R) (tS : ℕ → ℕ),
      AdaptiveWitness .adaptive party control p'
        (AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F) X F A.clampStatic S ∧
      ∀ κ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) (tS κ) := by
  obtain ⟨S, w⟩ := h A.clampStatic hA
  obtain ⟨_, _, tS, hStS⟩ := w.eligible
  exact ⟨S, tS, w.mono (fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩) hpT (fun _ _ ht => ht), hStS⟩

private theorem push_execCut_conclusions
    {p : AdaptiveProfile n I O N₁ R₁ V₁ Q R} {t : AdaptiveProfile n I O N₂ R₂ V₂ Q R}
    (hrouting : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hX : X.IsPPT party realNet dV₁)
    (hA : A.IsPPT (WordPort.adaptiveNet party realNet dV₁) control)
    (hAinit : ComputableInPolyTime A.initial encUnary (encFinite (Finset (Fin n))))
    (hpT : ∀ Z, p.Tests party control A Z →
      (AdaptiveProfile.execCut .static party realNet dV₁ control X).Tests party control A Z)
    {S : UC.AdaptiveAdversary n I O N₂ R₂ V₂ Q R} {tS : ℕ → ℕ}
    (wSt : AdaptiveWitness .static party control p t X F A S)
    (hS : ∀ κ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) (tS κ))
    {Z : UC.AdaptiveEnvironment n I O Q R} (hz : p.Tests party control A Z)
    {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) (tA κ))
    (hf₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hf₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel₂ κ z) :
    Close (fun κ z => exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z))
      (fun κ z => exec (adaptiveTypedPushSystem .static F S Z κ) z (fuel₂ κ z)) ∧
    IsPPT encBool (fun κ z =>
      exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z)) := by
  have hz' := hpT Z hz
  exact ⟨close_adaptiveTypedPush_of_close (wSt.close Z hz) hZ hAb hS hf₁ hf₂,
    isPPT_adaptiveTypedPush_of_eq .static
      (UC.Computational.isPPT_adaptiveExec_of_reachable .static hrouting hX hA hAinit hz'.1 hz'.2)
      hZ hAb hf₁⟩

/-- Matched `execCut` `.adaptive`-to-`.static` transfer in `adaptiveTypedPushSystem` for `.erasing`,
`IsReachableReplyBounded` ideal protocols `F` over `withExtQueryBound` profiles, returning an
explicit simulator external-query bound `tS` and bundling `AdaptiveWitness .static` with `Close`
and real/ideal `IsPPT encBool` output laws under separated fuels. -/
theorem adaptiveTypedPush_static_execCut_of_adaptive
    (hrouting : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hX : X.IsPPT party realNet dV₁) (hF : F.IsPPT party idealNet dV₂)
    (hFE : F.memory = .erasing) (hFR : F.IsReachableReplyBounded party idealNet encV₂)
    (h : AdaptiveEmulatesOn .adaptive party control
      (withExtQueryBound (AdaptiveProfile.execCut .adaptive party realNet dV₁ control X))
      (withExtQueryBound (AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F)) X F) :
    ∀ (A : UC.AdaptiveAdversary n I O N₁ R₁ V₁ Q R),
      (withExtQueryBound
        (AdaptiveProfile.execCut .static party realNet dV₁ control X)).Eligible control A →
      ∃ (S : UC.AdaptiveAdversary n I O N₂ R₂ V₂ Q R) (tS : ℕ → ℕ),
        AdaptiveWitness .static party control
          (AdaptiveProfile.execCut .static party realNet dV₁ control X)
          (AdaptiveProfile.execCut .static party idealNet dV₂ control F) X F A S ∧
        (∀ κ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) (tS κ)) ∧
        ∀ Z, (AdaptiveProfile.execCut .static party realNet dV₁ control X).Tests party control A Z →
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel₂ κ z) →
            Close (fun κ z => exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z))
              (fun κ z => exec (adaptiveTypedPushSystem .static F S Z κ) z (fuel₂ κ z)) ∧
            IsPPT encBool (fun κ z =>
              exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z)) ∧
            IsPPT encBool (fun κ z =>
              exec (adaptiveTypedPushSystem .static F S Z κ) z (fuel₂ κ z)) := by
  intro A ⟨hA, hAinit, tA₀, hAtA⟩
  obtain ⟨S, tS, w', hStS⟩ := unpack_extQueryBounded_witness h
    ⟨UC.AdaptiveAdversary.IsPPT.clampStatic hA hAinit, hAinit, tA₀,
      fun κ => isExtQueryBounded_clampStatic (hAtA κ)⟩ (fun _ hz => hz)
  have wSt := w'.static_of_adaptive_of_erasing hAinit hFE hFR
  have hSc := fun κ => isExtQueryBounded_clampStatic (hStS κ)
  refine ⟨S.clampStatic, tS, wSt, hSc, fun Z hz _ _ _ _ hZ hAb hf₁ hf₂ => ?_⟩
  have ⟨hCl, hRp⟩ := push_execCut_conclusions hrouting hX hA hAinit (fun _ hz => hz) wSt hSc
    hz hZ hAb hf₁ hf₂
  exact ⟨hCl, hRp, isPPT_adaptiveTypedPush_of_eq .static
    (wSt.isPPT_ideal_exec rfl id (fun ht => ht.2) hrouting hF hz) hZ hSc hf₂⟩

/-- Matched `steadyExecCut → execCut` `.adaptive`-to-`.static` transfer in `adaptiveTypedPushSystem`
for `.erasing`, `IsReachableReplyBounded` ideal `F` over `withExtQueryBound` profiles, returning an
explicit simulator external-query bound `tS` and bundling `AdaptiveWitness .static` with `Close`
and real/ideal `IsPPT encBool` output laws under separated fuels. -/
theorem adaptiveTypedPush_static_steadyExecCut_of_adaptive
    (hrouting : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hX : X.IsPPT party realNet dV₁) (hF : F.IsPPT party idealNet dV₂)
    (hFE : F.memory = .erasing) (hFR : F.IsReachableReplyBounded party idealNet encV₂)
    (h : AdaptiveEmulatesOn .adaptive party control
      (withExtQueryBound (AdaptiveProfile.steadyExecCut .adaptive party realNet dV₁ control X))
      (withExtQueryBound (AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F)) X F) :
    ∀ (A : UC.AdaptiveAdversary n I O N₁ R₁ V₁ Q R),
      (withExtQueryBound
        (AdaptiveProfile.steadyExecCut .static party realNet dV₁ control X)).Eligible control A →
      ∃ (S : UC.AdaptiveAdversary n I O N₂ R₂ V₂ Q R) (tS : ℕ → ℕ),
        AdaptiveWitness .static party control
          (AdaptiveProfile.steadyExecCut .static party realNet dV₁ control X)
          (AdaptiveProfile.execCut .static party idealNet dV₂ control F) X F A S ∧
        (∀ κ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) (tS κ)) ∧
        ∀ Z, (AdaptiveProfile.steadyExecCut .static party realNet dV₁ control X).Tests
            party control A Z →
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel₂ κ z) →
            Close (fun κ z => exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z))
              (fun κ z => exec (adaptiveTypedPushSystem .static F S Z κ) z (fuel₂ κ z)) ∧
            IsPPT encBool (fun κ z =>
              exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z)) ∧
            IsPPT encBool (fun κ z =>
              exec (adaptiveTypedPushSystem .static F S Z κ) z (fuel₂ κ z)) := by
  intro A ⟨hA, ⟨hAinit, hAsteady⟩, tA₀, hAtA⟩
  obtain ⟨S, tS, w', hStS⟩ := unpack_extQueryBounded_witness
    (p' := AdaptiveProfile.execCut .adaptive party realNet dV₁ control X) h
    ⟨UC.AdaptiveAdversary.IsPPT.clampStatic hA hAinit,
      ⟨hAinit, UC.AdaptiveAdversary.IsSteady.clampStatic hAsteady hAinit⟩, tA₀,
      fun κ => isExtQueryBounded_clampStatic (hAtA κ)⟩ (fun _ hz => hz)
  have wSt : AdaptiveWitness .static party control
      (AdaptiveProfile.steadyExecCut .static party realNet dV₁ control X)
      (AdaptiveProfile.execCut .static party idealNet dV₂ control F) X F A S.clampStatic :=
    (w'.static_of_adaptive_of_erasing hAinit hFE hFR).mono id (fun _ hz => hz) (fun _ _ ht => ht)
  have hSc := fun κ => isExtQueryBounded_clampStatic (hStS κ)
  refine ⟨S.clampStatic, tS, wSt, hSc, fun Z hz _ _ _ _ hZ hAb hf₁ hf₂ => ?_⟩
  have ⟨hCl, hRp⟩ := push_execCut_conclusions
    (p := AdaptiveProfile.steadyExecCut .static party realNet dV₁ control X)
    hrouting hX hA hAinit (fun _ hz => hz) wSt hSc hz hZ hAb hf₁ hf₂
  exact ⟨hCl, hRp, isPPT_adaptiveTypedPush_of_eq .static
    (wSt.isPPT_ideal_exec rfl id (fun ht => ht.2) hrouting hF hz) hZ hSc hf₂⟩

/-- Unconditional `.adaptive`-to-`.static` `execCut` transfer for arbitrary `X` and `F` over
`withExtQueryBound` profiles (dropping ideal-side `AdaptiveProtocolCap .static`), returning an
explicit simulator external-query bound `tS` and bundling `Close` and real `IsPPT encBool` on
`adaptiveTypedPushSystem .static` with separated real/ideal fuels. -/
theorem adaptiveTypedPush_static_execCut_to_adversaryCap
    (hrouting : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hX : X.IsPPT party realNet dV₁)
    (h : AdaptiveEmulatesOn .adaptive party control
      (withExtQueryBound (AdaptiveProfile.execCut .adaptive party realNet dV₁ control X))
      (withExtQueryBound (AdaptiveProfile.execCut .adaptive party idealNet dV₂ control F)) X F)
    (A : UC.AdaptiveAdversary n I O N₁ R₁ V₁ Q R)
    (hA : (withExtQueryBound
      (AdaptiveProfile.execCut .static party realNet dV₁ control X)).Eligible control A) :
    ∃ (S : UC.AdaptiveAdversary n I O N₂ R₂ V₂ Q R) (tS : ℕ → ℕ),
      AdaptiveWitness .static party control
        (AdaptiveProfile.execCut .static party realNet dV₁ control X)
        { (AdaptiveProfile.all (WordPort.adaptiveNet party idealNet dV₂)).withAdversaryCap
            party control with
          adversary := fun S' =>
            ComputableInPolyTime S'.initial encUnary (encFinite (Finset (Fin n))) }
        X F A S ∧
      (∀ κ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) (tS κ)) ∧
      ∀ Z, (AdaptiveProfile.execCut .static party realNet dV₁ control X).Tests party control A Z →
        ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel₂ κ z) →
          Close (fun κ z => exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z))
            (fun κ z => exec (adaptiveTypedPushSystem .static F S Z κ) z (fuel₂ κ z)) ∧
          IsPPT encBool (fun κ z =>
            exec (adaptiveTypedPushSystem .static X A Z κ) z (fuel₁ κ z)) := by
  obtain ⟨hAppt, hAinit, tA₀, hAtA⟩ := hA
  obtain ⟨S, tS, w', hStS⟩ := unpack_extQueryBounded_witness h
    ⟨UC.AdaptiveAdversary.IsPPT.clampStatic hAppt hAinit, hAinit, tA₀,
      fun κ => isExtQueryBounded_clampStatic (hAtA κ)⟩ (fun _ hz => hz)
  have wSt := w'.static_of_adaptive_to_adversaryCap hAinit
  have hSc := fun κ => isExtQueryBounded_clampStatic (hStS κ)
  exact ⟨S.clampStatic, tS, wSt, hSc, fun Z hz _ _ _ _ hZ hAb hf₁ hf₂ =>
    push_execCut_conclusions hrouting hX hAppt hAinit (fun _ hz => hz) wSt hSc hz hZ hAb hf₁ hf₂⟩

end ExecCutLifts

/-! ### Execution-capped separations and `clampStatic` protocol-cap sharpness in `UC.TypedPush` -/

section ExecCutSeparations

/-- Execution-capped `1`-party `Bool`-view `.erasing` separation lifted to `UC.TypedPush`:
matched `.static` `steadyExecCut`-to-`execCut` emulation holds over every control port, while
`adaptiveTypedPushSampled .adaptive` exhibits exact advantage `1 / 2` at real fuel
`ucPullBridgeFuel 3 1 ≤ fuel₁` and ideal fuel `ucPullBridgeFuel 3 tS ≤ fuel₂` (refuting
`steadyExecCut → all` and `AdaptiveBoundedEmulation .adaptive`). -/
theorem adaptiveTypedPush_execCut_sep_bool {Q R : Type} (ctrl : WordPort Q R) :
    let uP : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
    let pP : WordPort (Fin 1 × Unit) (Option Unit) := WordPort.party uP
    let aNet := WordPort.adaptiveNet pP uP Decoder.bool
    AdaptiveEmulatesOn .static pP ctrl
      (AdaptiveProfile.steadyExecCut .static pP uP Decoder.bool ctrl UC.staticVsAdaptReal)
      (AdaptiveProfile.execCut .static pP uP Decoder.bool ctrl UC.staticVsAdaptIdeal)
      UC.staticVsAdaptReal UC.staticVsAdaptIdeal ∧
    ¬ AdaptiveEmulatesOn .adaptive pP aNet
      (AdaptiveProfile.steadyExecCut .adaptive pP uP Decoder.bool aNet UC.staticVsAdaptReal)
      (AdaptiveProfile.all aNet) UC.staticVsAdaptReal UC.staticVsAdaptIdeal ∧
    ¬ AdaptiveBoundedEmulation .adaptive pP aNet uP Decoder.bool uP Decoder.bool
      UC.staticVsAdaptReal UC.staticVsAdaptIdeal ∧
    ∀ (S : UC.AdaptiveAdversary 1 Unit Unit Unit Unit Bool
          (UC.AdaptiveNetQ 1 Unit Unit) (UC.AdaptiveNetR Unit Unit Bool))
      (draw : UC.Computational.Sampler) (κ : ℕ) {tS fuel₁ fuel₂ : ℕ},
      (∀ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) tS) →
      ucPullBridgeFuel 3 1 ≤ fuel₁ → ucPullBridgeFuel 3 tS ≤ fuel₂ →
      Game.advantage
        (adaptiveTypedPushSampled .adaptive UC.staticVsAdaptReal
          (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.sepAdaptEnv
          (fun _ _ => fuel₁) draw κ)
        (adaptiveTypedPushSampled .adaptive UC.staticVsAdaptIdeal S UC.sepAdaptEnv
          (fun _ _ => fuel₂) draw κ) = 1 / 2 := by
  refine ⟨UC.Computational.adaptiveEmulatesOn_static_steadyExecCut_sep ctrl,
    UC.Computational.not_adaptiveEmulatesOn_adaptive_sep.1,
    UC.Computational.not_adaptiveEmulatesOn_adaptive_sep.2,
    fun S draw κ tS fuel₁ fuel₂ hS hf₁ hf₂ => ?_⟩
  have hZ : ∀ z, ProbOracleComp.IsQueryBounded (UC.sepAdaptEnv κ z) 3 := fun z => by
    simpa only [Polynomial.eval_C] using
      (UC.sepAdaptEnv_polyBounded κ z).of_le fun q => by cases q <;> simp
  have hD : ∀ q s, ProbOracleComp.IsQueryBounded
      ((((UC.adaptiveDummyAdversary (n := 1) (In := Unit) (Out := Unit) (View := Bool)
        (fun _ => ∅) Unit Unit).machine κ).handle q).run s) 1 :=
    fun _ _ => (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
  rw [adaptiveTypedPushSampled_eq_sampled .adaptive UC.staticVsAdaptReal _ _ _ draw hD
      (fun z _ => ⟨3, hZ z, hf₁⟩),
    adaptiveTypedPushSampled_eq_sampled .adaptive UC.staticVsAdaptIdeal S _ _ draw hS
      (fun z _ => ⟨3, hZ z, hf₂⟩)]
  have hR : UC.Computational.sampled (UC.adaptiveExec .adaptive UC.staticVsAdaptReal
      (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.sepAdaptEnv) draw κ =
      PMF.pure true := by
    simp only [UC.Computational.sampled, UC.eval_adaptiveExec_sepAdapt_real, PMF.bind_const]
  have hI : (UC.Computational.sampled (UC.adaptiveExec .adaptive UC.staticVsAdaptIdeal S
      UC.sepAdaptEnv) draw κ) true = 1 / 2 := by
    simp only [UC.Computational.sampled, PMF.bind_apply,
      UC.eval_adaptiveExec_sepAdapt_ideal_eq_half]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, one_div]
  rw [hR, Game.advantage_pure_true_left, Game.failProbability_eq,
    (Game.succProbability_eq_iff_apply_true_eq (c := 1 / 2)).mpr (by rw [hI]; norm_num)]
  exact (eq_tsub_of_add_eq (add_halves (1 : ℝ≥0))).symm

private abbrev uPort2 : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
private abbrev bPort2 : WordPort Unit Bool := WordPort.ofDecoder Decoder.unit Decoder.bool
private abbrev p2 : WordPort (Fin 2 × Unit) (Option Bool) := WordPort.party bPort2
private noncomputable abbrev aNet2 :
    WordPort (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit) :=
  WordPort.adaptiveNet p2 uPort2 Decoder.unit

/-- Execution-capped `2`-party `Unit`-view `.erasing` separation lifted to `UC.TypedPush`:
`AdaptiveBoundedEmulation .static` holds over every control port (and `0`-error static
`ucTypedPushGame` equality holds at every fuel), while `adaptiveTypedPushSampled .adaptive` has
exact advantage `1` against **every** unbounded simulator `S` and **every** ideal fuel `fuel₂`
once `9 ≤ fuel₁` (refuting `steadyExecCut → all` and `AdaptiveBoundedEmulation .adaptive`). -/
theorem adaptiveTypedPush_execCut_sep_unit :
    let uP : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
    let bP : WordPort Unit Bool := WordPort.ofDecoder Decoder.unit Decoder.bool
    let pP : WordPort (Fin 2 × Unit) (Option Bool) := WordPort.party bP
    let aNet := WordPort.adaptiveNet pP uP Decoder.unit
    ∃ (P Q : UC.AdaptiveProtocol 2 Unit Bool Unit Unit Unit)
      (Z : UC.AdaptiveEnvironment 2 Unit Bool (UC.AdaptiveNetQ 2 Unit Unit)
        (UC.AdaptiveNetR Bool Unit Unit)),
      P.memory = .erasing ∧ Q.memory = .erasing ∧
      P.IsPPT pP uP Decoder.unit ∧ Q.IsPPT pP uP Decoder.unit ∧
      (∀ {AdvQ AdvR : Type} (ctrl : WordPort AdvQ AdvR),
        AdaptiveBoundedEmulation .static pP ctrl uP Decoder.unit uP Decoder.unit P Q) ∧
      (∀ {AdvQ AdvR : Type} (A : UC.ExecAdversary 2 Unit Bool Unit Unit AdvQ AdvR)
          (fuel : ℕ → List Bool → ℕ) (test : UC.UCTest 2 Unit Bool AdvQ AdvR) (κ : ℕ),
        ucTypedPushGame P.toStatic A fuel test κ = ucTypedPushGame Q.toStatic A fuel test κ) ∧
      Z.IsPPT pP aNet ∧
      (∀ (S : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit
            (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
        (draw : UC.Computational.Sampler) (κ : ℕ) {fuel₁ : ℕ} (fuel₂ : ℕ),
        9 ≤ fuel₁ →
        Game.advantage
          (adaptiveTypedPushSampled .adaptive P
            (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) Z (fun _ _ => fuel₁) draw κ)
          (adaptiveTypedPushSampled .adaptive Q S Z (fun _ _ => fuel₂) draw κ) = 1) ∧
      ¬ AdaptiveEmulatesOn .adaptive pP aNet
          (AdaptiveProfile.steadyExecCut .adaptive pP uP Decoder.unit aNet P)
          (AdaptiveProfile.all aNet) P Q ∧
      ¬ AdaptiveBoundedEmulation .adaptive pP aNet uP Decoder.unit uP Decoder.unit P Q := by
  have hadv : ∀ S draw κ {fuel₁ : ℕ} (fuel₂ : ℕ), 9 ≤ fuel₁ →
      Game.advantage
        (adaptiveTypedPushSampled .adaptive UC.adaptLeakReal
          (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.adaptLeakEnv
          (fun _ _ => fuel₁) draw κ)
        (adaptiveTypedPushSampled .adaptive UC.adaptLeakIdeal S UC.adaptLeakEnv
          (fun _ _ => fuel₂) draw κ) = 1 := by
    intro S draw κ fuel₁ fuel₂ hf₁
    rw [show adaptiveTypedPushSampled .adaptive UC.adaptLeakReal
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.adaptLeakEnv
        (fun _ _ => fuel₁) draw κ = PMF.pure true by
      simp only [adaptiveTypedPushSampled, UC.Computational.sampled, eval_exec,
        eval_run_adaptiveTypedPushSystem_adaptLeak_real, ite_eq_left hf₁, PMF.pure_map,
        PMF.bind_const]; rfl,
      show adaptiveTypedPushSampled .adaptive UC.adaptLeakIdeal S UC.adaptLeakEnv
        (fun _ _ => fuel₂) draw κ = PMF.pure false by
      simp only [adaptiveTypedPushSampled, UC.Computational.sampled,
        eval_exec_adaptiveTypedPushSystem_adaptLeak_ideal, PMF.bind_const],
      Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability_pure_false,
      tsub_zero]
  refine ⟨UC.adaptLeakReal, UC.adaptLeakIdeal, UC.adaptLeakEnv, rfl, rfl,
    UC.Computational.adaptLeakReal_isPPT, UC.Computational.adaptLeakIdeal_isPPT,
    fun ctrl => UC.Computational.adaptLeak_adaptiveBoundedEmulation_static ctrl,
    fun A fuel test κ => by
      dsimp only [ucTypedPushGame, typedPushGame]
      rw [eval_exec, eval_exec, eval_run_ucTypedPushSystem_adaptLeak_eq A test.corrupted test.env κ
        test.aux (fuel κ test.aux)],
    UC.Computational.adaptLeakEnv_isPPT, hadv,
    UC.Computational.not_adaptiveEmulatesOn_adaptive_adaptLeak.1,
    UC.Computational.not_adaptiveEmulatesOn_adaptive_adaptLeak.2⟩

/-- `clampStatic` protocol-cap sharpness paired with `1`-query witness bound
(`∀ κ z, IsQueryBounded (Z₁ κ z) 1`) and `adaptiveTypedPushSystem .static` execution equality at
`ucPullBridgeFuel 1 1 = 5 ≤ fuel` (the explicit `2 ^ (κ + 1) + 2 ≤ L` lower bound is internal to
the upstream sharpness proof). -/
theorem exists_adaptiveTypedPush_execCut_clampStatic_protocolCap_failure :
    let uPort : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
    let bitsP : WordPort (List Bool) (List Bool) := WordPort.ofDecoder Decoder.bits Decoder.bits
    let pP : WordPort (Fin 1 × Unit) (Option Unit) := WordPort.party uPort
    let aNet := WordPort.adaptiveNet pP bitsP Decoder.unit
    let D : UC.AdaptiveAdversary 1 Unit Unit (List Bool) (List Bool) Unit
        (UC.AdaptiveNetQ 1 Unit (List Bool)) (UC.AdaptiveNetR Unit (List Bool) Unit) :=
      UC.adaptiveDummyAdversary (fun _ => ∅) (List Bool) (List Bool)
    ∃ (P : UC.AdaptiveProtocol 1 Unit Unit (List Bool) (List Bool) Unit)
      (S : UC.AdaptiveAdversary 1 Unit Unit (List Bool) (List Bool) Unit
        (UC.AdaptiveNetQ 1 Unit (List Bool)) (UC.AdaptiveNetR Unit (List Bool) Unit))
      (Z₁ : UC.AdaptiveEnvironment 1 Unit Unit
        (UC.AdaptiveNetQ 1 Unit (List Bool)) (UC.AdaptiveNetR Unit (List Bool) Unit)),
      P.memory = .erasing ∧ P.IsPPT pP bitsP Decoder.unit ∧
      (∀ κ z, ProbOracleComp.IsQueryBounded (Z₁ κ z) 1) ∧
      (AdaptiveProfile.execCut .static pP bitsP Decoder.unit aNet P).Tests pP aNet D Z₁ ∧
      AdaptiveWitness .adaptive pP aNet
        (AdaptiveProfile.execCut .adaptive pP bitsP Decoder.unit aNet P)
        (AdaptiveProfile.execCut .adaptive pP bitsP Decoder.unit aNet P) P P D.clampStatic S ∧
      ¬ AdaptiveProtocolCap .static pP bitsP Decoder.unit P S.clampStatic Z₁ ∧
      ¬ (AdaptiveProfile.execCut .static pP bitsP Decoder.unit aNet P).Tests
          pP aNet S.clampStatic Z₁ ∧
      (∀ κ z {fuel : ℕ}, 5 ≤ fuel →
        (exec (adaptiveTypedPushSystem .static P D Z₁ κ) z fuel).eval =
          (UC.adaptiveExec .static P D Z₁ κ z).eval) := by
  obtain ⟨P, S, Z₁, hmem, hPppt, hZ1, hT, hW, hnotCap, hnotT⟩ :=
    UC.Computational.exists_adaptive_execCut_clampStatic_protocolCap_failure
  refine ⟨P, S, Z₁, hmem, hPppt, hZ1, hT, hW, hnotCap, hnotT, fun κ z fuel hf => ?_⟩
  exact eval_exec_adaptiveTypedPushSystem .static P
    (UC.adaptiveDummyAdversary (fun _ => ∅) (List Bool) (List Bool)) Z₁ κ z (hZ1 κ z)
    (fun _ _ => (OracleComp.isCostBounded_map_iff ..).mpr (.query _)) hf

end ExecCutSeparations

/-! ### Closed non-vacuous witnesses -/

private example :
    let D := UC.adaptiveDummyAdversary (n := 2) (In := Unit) (Out := Bool) (View := Unit)
      (fun _ => Finset.univ) Unit Unit
    IsPPT encBool (fun κ z =>
      exec (adaptiveTypedPushSystem .static UC.adaptLeakIdeal D UC.adaptLeakEnv κ) z 13) ∧
    IsPPT encBool (fun κ z => exec (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal
      D.clampStatic UC.adaptLeakEnv κ) z 13) ∧
    Close (fun κ z => exec (adaptiveTypedPushSystem .static UC.adaptLeakIdeal D UC.adaptLeakEnv κ)
        z 13)
      (fun κ z => exec (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal D.clampStatic
        UC.adaptLeakEnv κ) z 13) := by
  intro D
  have hD : ∀ κ q s, ProbOracleComp.IsQueryBounded (((D.machine κ).handle q).run s) 1 :=
    fun _ _ _ => (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
  have hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (UC.adaptLeakEnv κ z) 3 := fun _ _ =>
    (OracleComp.IsCostBounded.query _).bind (m := 2) fun _ =>
      (OracleComp.IsCostBounded.query _).bind (m := 1) fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  have hT : (AdaptiveProfile.execCut .static p2 uPort2 Decoder.unit aNet2
      UC.adaptLeakIdeal).Tests p2 aNet2 D UC.adaptLeakEnv :=
    ⟨UC.Computational.adaptLeakEnv_isPPT,
      UC.Computational.adaptiveAdversaryCap_dummy p2 aNet2 _ UC.adaptLeakEnv,
      (UC.Computational.adaptLeak_reachable UC.adaptLeakIdeal).replyCapOn_router
        Decoder.unit rfl .static _ _⟩
  have hDp : D.IsPPT aNet2 aNet2 := Machine.isPPTFamily_id _
  have hEq : D.clampStatic = D := by
    dsimp only [UC.AdaptiveAdversary.clampStatic]; congr 1; funext κ
    dsimp only [D, UC.adaptiveDummyAdversary, Machine.id]; congr 1; funext q s
    cases q <;> simp [UC.clampNetProgram, StateT.lift, bind_pure_comp]
  have w : AdaptiveWitness .adaptive p2 aNet2
      (AdaptiveProfile.execCut .adaptive p2 uPort2 Decoder.unit aNet2 UC.adaptLeakIdeal)
      (AdaptiveProfile.execCut .adaptive p2 uPort2 Decoder.unit aNet2 UC.adaptLeakIdeal)
      UC.adaptLeakIdeal UC.adaptLeakIdeal D.clampStatic D :=
    ⟨⟨hDp, .const Finset.univ⟩, fun _ h => by rwa [← hEq],
      fun _ _ => Close.of_eval_eq fun _ _ => by rw [hEq]⟩
  obtain ⟨_, hCl⟩ := adaptiveTypedPush_static_clampStatic_of_adaptive_witness .adaptive
    (WordPort.computable_partyIndex bPort2) UC.Computational.adaptLeakIdeal_isPPT
    UC.Computational.adaptLeakIdeal_isPPT hDp (.const Finset.univ) w (fun _ _ =>
      (UC.Computational.adaptLeak_reachable UC.adaptLeakIdeal).replyCapOn_router
        Decoder.unit rfl .static _ _)
  obtain ⟨hCl', hRppt, hIppt⟩ :=
    hCl UC.adaptLeakEnv hT hZ hD hD (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  exact ⟨hRppt, hIppt, hCl'⟩

private example :
    let D := UC.adaptiveDummyAdversary (n := 2) (In := Unit) (Out := Bool) (View := Unit)
      (fun _ => Finset.univ) Unit Unit
    ∃ (S : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit
        (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
      (fuel₂ : ℕ → List Bool → ℕ),
      Close (fun κ z => exec (adaptiveTypedPushSystem .static UC.adaptLeakIdeal D UC.adaptLeakEnv κ)
          z 13)
        (fun κ z => exec (adaptiveTypedPushSystem .static UC.adaptLeakIdeal S UC.adaptLeakEnv κ)
          z (fuel₂ κ z)) ∧
      IsPPT encBool (fun κ z =>
        exec (adaptiveTypedPushSystem .static UC.adaptLeakIdeal D UC.adaptLeakEnv κ) z 13) ∧
      IsPPT encBool (fun κ z =>
        exec (adaptiveTypedPushSystem .static UC.adaptLeakIdeal S UC.adaptLeakEnv κ)
          z (fuel₂ κ z)) := by
  intro D
  have hD : ∀ κ q s, ProbOracleComp.IsQueryBounded (((D.machine κ).handle q).run s) 1 :=
    fun _ _ _ => (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
  have hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (UC.adaptLeakEnv κ z) 3 := fun _ _ =>
    (OracleComp.IsCostBounded.query _).bind (m := 2) fun _ =>
      (OracleComp.IsCostBounded.query _).bind (m := 1) fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  have hT : (AdaptiveProfile.execCut .static p2 uPort2 Decoder.unit aNet2
      UC.adaptLeakIdeal).Tests p2 aNet2 D UC.adaptLeakEnv :=
    ⟨UC.Computational.adaptLeakEnv_isPPT,
      UC.Computational.adaptiveAdversaryCap_dummy p2 aNet2 _ UC.adaptLeakEnv,
      (UC.Computational.adaptLeak_reachable UC.adaptLeakIdeal).replyCapOn_router
        Decoder.unit rfl .static _ _⟩
  obtain ⟨S, tS, _, _, hExec⟩ := adaptiveTypedPush_static_execCut_of_adaptive
    (WordPort.computable_partyIndex bPort2)
    UC.Computational.adaptLeakIdeal_isPPT UC.Computational.adaptLeakIdeal_isPPT
    rfl (UC.Computational.adaptLeak_reachable UC.adaptLeakIdeal)
    (fun A hA => ⟨A, hA, fun _ hz => hz, fun _ _ => Close.of_eval_eq fun _ _ => rfl⟩)
    D ⟨Machine.isPPTFamily_id _, .const Finset.univ, fun _ => 1, hD⟩
  obtain ⟨hCl', hRppt, hIppt⟩ :=
    hExec UC.adaptLeakEnv hT hZ hD (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  exact ⟨S, fun κ _ => ucPullBridgeFuel 3 (tS κ), hCl', hRppt, hIppt⟩

private example :
    ∃ (P : UC.AdaptiveProtocol 1 Unit Unit (List Bool) (List Bool) Unit)
      (Z₁ : UC.AdaptiveEnvironment 1 Unit Unit
        (UC.AdaptiveNetQ 1 Unit (List Bool)) (UC.AdaptiveNetR Unit (List Bool) Unit)),
      (exec (adaptiveTypedPushSystem .static P
          (UC.adaptiveDummyAdversary (fun _ => ∅) (List Bool) (List Bool)) Z₁ 0) [] 5).eval =
        (UC.adaptiveExec .static P
          (UC.adaptiveDummyAdversary (fun _ => ∅) (List Bool) (List Bool)) Z₁ 0 []).eval :=
  let ⟨P, _, Z₁, _, _, _, _, _, _, _, heq⟩ :=
    exists_adaptiveTypedPush_execCut_clampStatic_protocolCap_failure
  ⟨P, Z₁, heq 0 [] le_rfl⟩

end Cslib.Crypto.Protocols.UC.TypedPush
