/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.StaticBridge
import CslibFrontier.Probability.PMF.Bool

/-!
# Adaptive-to-Static Emulation Transfers in `UC.TypedPush.Adaptive`

This module lifts the snapshot adaptive-to-static emulation transfers of
`CslibFrontier/Crypto/Protocols/UC/AdaptiveToStatic.lean` and
`CslibFrontier/Crypto/Protocols/UC/AdaptiveToStaticConcrete.lean` into the statically typed
three-role push runtime `adaptiveTypedPushSystem`, reusing the unconditional all-fuel lockstep
identities of `CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/StaticBridge.lean`.

Concrete static-vs-adaptive separations and exact `9`-step threshold results live in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/ToStatic/Separations.lean`, and
execution-capped computational lifts live in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/ToStatic/ExecCut.lean`.

## Model and scope

All definitions and theorems are original library infrastructure (no cited theorem) in the
statistical, unbounded-local-computation, call-bounded, fixed-`n`-party, single-token push runtime
and the snapshot adaptive-corruption model of `UC.Adaptive` (wrapper-only embedded pull components
`adaptiveEnvComp` and `adaptiveAdvComp`, not arbitrary native push participants, not Canetti's
PPT ITM UC model of [Canetti2020], and not native-push realizations). Snapshot `.static` mode still
returns corruption reports for initially corrupted parties and allows `.status` queries; it agrees
with plain static `ucTypedPushSystem` only on lifted static adversaries
(`UC.AdaptiveAdversary.ofStatic`) and status-free environments (`UC.Environment.toAdaptive`) via
`StaticBridge.lean`, or for `Unit`-view `.erasing` ideal protocols compiled with
`UC.AdaptiveAdversary.toStaticUnit`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPushGame`: concrete `Game` adapter for
  `adaptiveTypedPushSystem`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPushGame_eq_adaptiveWorld`,
  `adaptiveTypedPushGame_ofStatic_eq_ucTypedPushGame`,
  `adaptiveTypedPushGame_static_eq_adaptive_of_noCorrupt`,
  `adaptiveTypedPushGame_indistinguishableWithin_adaptiveWorld`: pull-to-push game equality and
  unconditional all-fuel `StaticBridge` identities.
* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPushAdvantage_static_clampStatic_le`,
  `adaptiveTypedPush_static_of_adaptive_of_queryBounded`: pointwise concrete and native
  `adaptiveTypedPushSystem` static-from-adaptive transfer with separated real/ideal fuels.
* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveEmulatesWithin_to_adaptiveTypedPush_static_game`,
  `adaptiveEmulatesWithin_to_ucTypedPush_game`,
  `adaptiveEmulatesWithin_to_ucTypedPush_of_unitErasing`: universe-polymorphic
  `Game.IndistinguishableWithin` transfers into `adaptiveTypedPushGame` and `ucTypedPushGame`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4.4 and 7.1–7.2:
  background context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped NNReal

/-! ### Game adapters and unconditional `StaticBridge` identities -/

section GameAdapters

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}

/-- Concrete `Game` adapter for `adaptiveTypedPushSystem mode P A`. -/
@[expose] noncomputable def adaptiveTypedPushGame (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ)
    (test : UC.AdaptiveTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  typedPushGame (adaptiveTypedPushSystem mode P A test.env κ) test.aux (fuel κ test.aux)

/-- Pointwise equality between `adaptiveTypedPushGame` and `UC.adaptiveWorld` under external
query bounds `bZ`, `tA` and sufficient scheduler fuel `ucPullBridgeFuel bZ tA ≤ fuel κ test.aux`.
-/
theorem adaptiveTypedPushGame_eq_adaptiveWorld (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ) {κ bZ tA : ℕ} {test : UC.AdaptiveTest n In Out AdvQ AdvR}
    (hZ : ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel κ test.aux) :
    adaptiveTypedPushGame mode P A fuel test κ = UC.adaptiveWorld mode P A test κ :=
  eval_exec_adaptiveTypedPushSystem mode P A test.env κ test.aux hZ hA hfuel

/-- Unconditional all-fuel game equality between lifted static `adaptiveTypedPushGame` and
`ucTypedPushGame` (reusing `eval_exec_adaptiveTypedPushSystem_ofStatic`). -/
theorem adaptiveTypedPushGame_ofStatic_eq_ucTypedPushGame (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : ℕ → Finset (Fin n))
    (fuel : ℕ → List Bool → ℕ) (test : UC.UCTest n In Out AdvQ AdvR) (κ : ℕ)
    (hC : test.corrupted = C κ) :
    adaptiveTypedPushGame mode P (UC.AdaptiveAdversary.ofStatic A C) fuel test.toAdaptive κ =
      ucTypedPushGame P.toStatic A fuel test κ := by
  dsimp only [adaptiveTypedPushGame, ucTypedPushGame, UC.UCTest.toAdaptive, typedPushGame]
  rw [hC]
  exact eval_exec_adaptiveTypedPushSystem_ofStatic mode P A C test.env κ test.aux (fuel κ test.aux)

/-- Unconditional all-fuel mode independence for `adaptiveTypedPushGame` under `A.NoNewCorrupt`
(reusing `eval_exec_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt`). -/
theorem adaptiveTypedPushGame_static_eq_adaptive_of_noCorrupt
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (hno : A.NoNewCorrupt)
    (fuel : ℕ → List Bool → ℕ) (test : UC.AdaptiveTest n In Out AdvQ AdvR) (κ : ℕ) :
    adaptiveTypedPushGame .static P A fuel test κ =
      adaptiveTypedPushGame .adaptive P A fuel test κ :=
  eval_exec_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt P A hno test.env κ test.aux
    (fuel κ test.aux)

/-- Zero-error `Game.IndistinguishableWithin` equivalence between `adaptiveTypedPushGame` and
`UC.adaptiveWorld` over arbitrary `{Resource : Type*}` and `Within`. -/
theorem adaptiveTypedPushGame_indistinguishableWithin_adaptiveWorld {Resource : Type*}
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (fuel : ℕ → List Bool → ℕ)
    {Within : ℕ → Resource → UC.AdaptiveTest n In Out AdvQ AdvR → Prop}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA) ∧
        ucPullBridgeFuel bZ tA ≤ fuel κ test.aux) :
    Game.IndistinguishableWithin (adaptiveTypedPushGame mode P A fuel)
      (UC.adaptiveWorld mode P A) Within (fun _ _ => 0) := by
  intro κ r test hw
  obtain ⟨bZ, tA, hZ, hA, hfuel⟩ := hsuff κ r test hw
  rw [adaptiveTypedPushGame_eq_adaptiveWorld mode P A fuel hZ hA hfuel, Game.advantage_self]

end GameAdapters

/-! ### Adaptive-to-static transfers in `UC.TypedPush` -/

section StaticFromAdaptive

variable {n : ℕ} {In Out NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ AdvQ AdvR : Type}

/-- External-query budget preservation for `UC.AdaptiveAdversary.clampStatic`: clamping `.corrupt`
queries to `∅` preserves any external-query bound `tA`. -/
theorem isExtQueryBounded_clampStatic {NetQ NetR View : Type}
    {A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR} {κ tA : ℕ}
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA) :
    ∀ q s, ProbOracleComp.IsQueryBounded (((A.clampStatic.machine κ).handle q).run s) tA :=
  fun q s => OracleComp.IsCostBounded.interpret (fun
    | .inl _ => OracleComp.IsCostBounded.query _
    | .inr (.corrupt i) => by
      dsimp only [OracleComp.sumHandler, Sum.elim_inr]
      split_ifs
      exacts [OracleComp.IsCostBounded.query _, (OracleComp.IsCostBounded.pure _ 0).mono (by simp)]
    | .inr (.party _ _) | .inr (.net _) => .query _) (hA q s)

/-- `UC.statusProbeEnv` makes at most `1` external query. -/
theorem isExtQueryBounded_statusProbeEnv (C₀ : ℕ → Finset (Fin n)) (κ : ℕ)
    (z : List Bool) :
    ProbOracleComp.IsQueryBounded
      (UC.statusProbeEnv (In := In) (Out := Out) (AdvQ := AdvQ) (AdvR := AdvR) C₀ κ z) 1 :=
  (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0

/-- `UC.statusPostEnv` adds at most `1` external query (the trailing `.status` probe) to a
`bZ`-external-query-bounded environment `Z`. -/
theorem isExtQueryBounded_statusPostEnv (C₀ : ℕ → Finset (Fin n)) (target : Bool)
    {Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR} {κ bZ : ℕ} {z : List Bool}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) :
    ProbOracleComp.IsQueryBounded (UC.statusPostEnv C₀ target Z κ z) (bZ + 1) :=
  hZ.bind (m := 1) fun _ =>
    (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0

private theorem toReal_sub_le_statusPost
    (P : UC.AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (Q : UC.AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂)
    (A : UC.AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
    (S : UC.AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hinit : S.initial κ = A.initial κ) (target : Bool) :
    ((UC.adaptiveExec .static P A Z κ z).eval target).toReal -
        ((UC.adaptiveExec .static Q S.clampStatic Z κ z).eval target).toReal ≤
      (UC.adaptiveAdvantage .adaptive P Q A.clampStatic S
        (UC.statusPostEnv A.initial target Z) κ z : ℝ) := by
  have hreal : (UC.adaptiveExec .adaptive P A.clampStatic
      (UC.statusPostEnv A.initial target Z) κ z).eval true =
      (UC.adaptiveExec .static P A Z κ z).eval target := by
    rw [UC.adaptiveExec_static_eq_adaptive_clampStatic]
    exact UC.apply_true_status_post_eq_noNewCorrupt P A.clampStatic A.noNewCorrupt_clampStatic
      Z κ z target
  have hideal : (UC.adaptiveExec .adaptive Q S
      (UC.statusPostEnv A.initial target Z) κ z).eval true ≤
      (UC.adaptiveExec .static Q S.clampStatic Z κ z).eval target := by
    rw [UC.adaptiveExec_static_eq_adaptive_of_noCorrupt Q S.clampStatic S.noNewCorrupt_clampStatic]
    have hcongr : UC.statusPostEnv A.initial target Z κ z =
        UC.statusPostEnv S.initial target Z κ z := by
      dsimp only [UC.statusPostEnv]
      rw [hinit]
    simpa only [UC.adaptiveExec, hcongr] using UC.apply_true_status_post_le Q S Z κ z target
  rw [UC.adaptiveAdvantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    hreal]
  linarith [le_abs_self (((UC.adaptiveExec .static P A Z κ z).eval target).toReal -
      ((UC.adaptiveExec .adaptive Q S (UC.statusPostEnv A.initial target Z) κ z).eval true).toReal),
    ENNReal.toReal_mono (PMF.apply_ne_top _ _) hideal]

/-- Pointwise concrete static-from-adaptive distinguishing-advantage transfer on
`adaptiveTypedPushSystem` with separated real/ideal fuels `fuel₁`, `fuel₂` (meeting
`ucPullBridgeFuel bZ`) and `fuel₁'`, `fuel₂'` (meeting `ucPullBridgeFuel (bZ + 1)`). -/
theorem adaptiveTypedPushAdvantage_static_clampStatic_le
    (P : UC.AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (Q : UC.AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂)
    (A : UC.AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
    (S : UC.AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA tS fuel₁ fuel₂ fuel₁' fuel₂' : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) tS)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ tS ≤ fuel₂)
    (hfuel₁' : ucPullBridgeFuel (bZ + 1) tA ≤ fuel₁')
    (hfuel₂' : ucPullBridgeFuel (bZ + 1) tS ≤ fuel₂') :
    Game.advantage
        (exec (adaptiveTypedPushSystem .static P A Z κ) z fuel₁).eval
        (exec (adaptiveTypedPushSystem .static Q S.clampStatic Z κ) z fuel₂).eval ≤
      max (max
        (Game.advantage
          (exec (adaptiveTypedPushSystem .adaptive P A.clampStatic
            (UC.statusPostEnv A.initial true Z) κ) z fuel₁').eval
          (exec (adaptiveTypedPushSystem .adaptive Q S
            (UC.statusPostEnv A.initial true Z) κ) z fuel₂').eval)
        (Game.advantage
          (exec (adaptiveTypedPushSystem .adaptive P A.clampStatic
            (UC.statusPostEnv A.initial false Z) κ) z fuel₁').eval
          (exec (adaptiveTypedPushSystem .adaptive Q S
            (UC.statusPostEnv A.initial false Z) κ) z fuel₂').eval))
        (Game.advantage
          (exec (adaptiveTypedPushSystem .adaptive P A.clampStatic
            (UC.statusProbeEnv A.initial) κ) z fuel₁').eval
          (exec (adaptiveTypedPushSystem .adaptive Q S
            (UC.statusProbeEnv A.initial) κ) z fuel₂').eval) := by
  have hAc := isExtQueryBounded_clampStatic hA
  have hSc := isExtQueryBounded_clampStatic hS
  have hfP : ucPullBridgeFuel 1 tA ≤ fuel₁' :=
    (ucPullBridgeFuel_mono (Nat.succ_le_succ (Nat.zero_le bZ)) le_rfl).trans hfuel₁'
  have hfQ : ucPullBridgeFuel 1 tS ≤ fuel₂' :=
    (ucPullBridgeFuel_mono (Nat.succ_le_succ (Nat.zero_le bZ)) le_rfl).trans hfuel₂'
  rw [eval_exec_adaptiveTypedPushSystem .static P A Z κ z hZ hA hfuel₁,
    eval_exec_adaptiveTypedPushSystem .static Q S.clampStatic Z κ z hZ hSc hfuel₂,
    eval_exec_adaptiveTypedPushSystem .adaptive P A.clampStatic _ κ z
      (isExtQueryBounded_statusPostEnv _ true hZ) hAc hfuel₁',
    eval_exec_adaptiveTypedPushSystem .adaptive Q S _ κ z
      (isExtQueryBounded_statusPostEnv _ true hZ) hS hfuel₂',
    eval_exec_adaptiveTypedPushSystem .adaptive P A.clampStatic _ κ z
      (isExtQueryBounded_statusPostEnv _ false hZ) hAc hfuel₁',
    eval_exec_adaptiveTypedPushSystem .adaptive Q S _ κ z
      (isExtQueryBounded_statusPostEnv _ false hZ) hS hfuel₂',
    eval_exec_adaptiveTypedPushSystem .adaptive P A.clampStatic _ κ z
      (isExtQueryBounded_statusProbeEnv _ κ z) hAc hfP,
    eval_exec_adaptiveTypedPushSystem .adaptive Q S _ κ z
      (isExtQueryBounded_statusProbeEnv _ κ z) hS hfQ]
  by_cases hinit : S.initial κ = A.initial κ
  · refine le_trans ?_ (le_max_left _ _)
    rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability,
      Game.coe_succProbability, NNReal.coe_max, abs_sub_le_iff]
    refine ⟨(toReal_sub_le_statusPost P Q A S Z κ z hinit true).trans (le_max_left _ _), ?_⟩
    have hf := toReal_sub_le_statusPost P Q A S Z κ z hinit false
    dsimp only [UC.adaptiveAdvantage] at hf
    linarith [le_max_right
        (Game.advantage
          (UC.adaptiveExec .adaptive P A.clampStatic (UC.statusPostEnv A.initial true Z) κ z).eval
          (UC.adaptiveExec .adaptive Q S (UC.statusPostEnv A.initial true Z) κ z).eval : ℝ)
        (Game.advantage
          (UC.adaptiveExec .adaptive P A.clampStatic (UC.statusPostEnv A.initial false Z) κ z).eval
          (UC.adaptiveExec .adaptive Q S (UC.statusPostEnv A.initial false Z) κ z).eval : ℝ),
      Cslib.Probability.PMF.toReal_true_add_toReal_false (UC.adaptiveExec .static P A Z κ z).eval,
      Cslib.Probability.PMF.toReal_true_add_toReal_false
        (UC.adaptiveExec .static Q S.clampStatic Z κ z).eval]
  · refine le_trans (Game.advantage_le_one _ _) (le_trans ?_ (le_max_right _ _))
    rw [UC.eval_adaptiveExec_statusProbeEnv, UC.eval_adaptiveExec_statusProbeEnv,
      show A.clampStatic.initial κ = A.initial κ from rfl, decide_eq_true rfl,
      decide_eq_false hinit, Game.advantage_pure_true_left, Game.failProbability_eq,
      Game.succProbability_pure_false, tsub_zero]

/-- Typed-push native static-from-adaptive transfer: if `adaptiveTypedPushSystem .adaptive` cannot
distinguish `(P, A.clampStatic, Z', fuel₁')` from `(Q, S, Z', fuel₂')` beyond `e` on
`(bZ + 1)`-bounded `Z'`, then for every `bZ`-bounded `Z` and every `mode : UC.CorruptionMode` on
the ideal side (`StaticBridge`), `adaptiveTypedPushSystem .static` `(P, A, Z, fuel₁)` and
`adaptiveTypedPushSystem mode` `(Q, S.clampStatic, Z, fuel₂)` have advantage at most `e`. -/
theorem adaptiveTypedPush_static_of_adaptive_of_queryBounded (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (Q : UC.AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂)
    (A : UC.AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
    (S : UC.AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA tS fuel₁ fuel₂ fuel₁' fuel₂' : ℕ} {e : ℝ≥0}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) tS)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ tS ≤ fuel₂)
    (hfuel₁' : ucPullBridgeFuel (bZ + 1) tA ≤ fuel₁')
    (hfuel₂' : ucPullBridgeFuel (bZ + 1) tS ≤ fuel₂')
    (hadv : ∀ Z' : UC.AdaptiveEnvironment n In Out AdvQ AdvR,
      ProbOracleComp.IsQueryBounded (Z' κ z) (bZ + 1) →
      Game.advantage
        (exec (adaptiveTypedPushSystem .adaptive P A.clampStatic Z' κ) z fuel₁').eval
        (exec (adaptiveTypedPushSystem .adaptive Q S Z' κ) z fuel₂').eval ≤ e) :
    Game.advantage
      (exec (adaptiveTypedPushSystem .static P A Z κ) z fuel₁).eval
      (exec (adaptiveTypedPushSystem mode Q S.clampStatic Z κ) z fuel₂).eval ≤ e := by
  have hm : (exec (adaptiveTypedPushSystem mode Q S.clampStatic Z κ) z fuel₂).eval =
      (exec (adaptiveTypedPushSystem .static Q S.clampStatic Z κ) z fuel₂).eval := by
    cases mode
    · rfl
    · exact (eval_exec_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt Q S.clampStatic
        S.noNewCorrupt_clampStatic Z κ z fuel₂).symm
  rw [hm]
  refine (adaptiveTypedPushAdvantage_static_clampStatic_le P Q A S Z κ z hZ hA hS
    hfuel₁ hfuel₂ hfuel₁' hfuel₂').trans ?_
  exact max_le (max_le
    (hadv _ (isExtQueryBounded_statusPostEnv _ true hZ))
    (hadv _ (isExtQueryBounded_statusPostEnv _ false hZ)))
    (hadv _ ((isExtQueryBounded_statusProbeEnv _ κ z).mono (by omega)))

/-- Universe-polymorphic (`{Resource : Type*}`) concrete `.static` transfer into
`adaptiveTypedPushGame` with separated real/ideal fuels, enforcing `S.initial = A.initial` and
`S.NoNewCorrupt` so the ideal side holds identically in every `mode : UC.CorruptionMode`
(`StaticBridge`) with zero status-probe shift. (Callers starting from
`UC.AdaptiveEmulatesWithin .adaptive` compose directly via `.static_of_adaptive`.) -/
theorem adaptiveEmulatesWithin_to_adaptiveTypedPush_static_game
    (mode : UC.CorruptionMode)
    {P : UC.AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : UC.AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : UC.AdaptiveEmulatesWithin .static P Q g ε)
    (A : UC.AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    {Resource : Type*}
    {Within : ℕ → Resource → UC.AdaptiveTest n In Out AdvQ AdvR → Prop}
    (toCalls : ℕ → Resource → ℕ)
    (hWithin : ∀ κ r test, Within κ r test → UC.AdaptiveEnvWithin κ (toCalls κ r) test)
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hfuel₁ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (toCalls κ r) (qA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (toCalls κ r) (g.eval (κ + qA κ)) ≤ fuel₂ κ test.aux) :
    ∃ S : UC.AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
      S.initial = A.initial ∧ S.NoNewCorrupt ∧
      (∀ κ, (S.machine κ).IsBounded (g.eval (κ + qA κ))) ∧
      Game.IndistinguishableWithin
        (adaptiveTypedPushGame .static P A fuel₁)
        (adaptiveTypedPushGame mode Q S fuel₂)
        Within (fun κ r => ε (Polynomial.C (qA κ)) (Polynomial.C (toCalls κ r)) κ) := by
  obtain ⟨S, hinit, hno, hS, hInd⟩ :=
    UC.adaptiveEmulatesWithin_to_static_game h A qA hA toCalls hWithin
  refine ⟨S, hinit, hno, hS, fun κ r test hw => ?_⟩
  have hZ : ProbOracleComp.IsQueryBounded (test.env κ test.aux) (toCalls κ r) :=
    (hWithin κ r test hw).of_le fun q => by cases q <;> simp
  have hm : adaptiveTypedPushGame mode Q S fuel₂ test κ =
      adaptiveTypedPushGame .static Q S fuel₂ test κ := by
    cases mode
    · rfl
    · exact (adaptiveTypedPushGame_static_eq_adaptive_of_noCorrupt Q S hno fuel₂ test κ).symm
  rw [adaptiveTypedPushGame_eq_adaptiveWorld .static P A fuel₁ hZ
      (UC.Machine.IsBounded.isExtQueryBounded (hA κ)) (hfuel₁ κ r test hw),
    hm, adaptiveTypedPushGame_eq_adaptiveWorld .static Q S fuel₂ hZ
      (UC.Machine.IsBounded.isExtQueryBounded (hS κ)) (hfuel₂ κ r test hw)]
  exact hInd κ r test hw

/-- Universe-polymorphic transfer from `UC.AdaptiveEmulatesWithin .static` to plain static
`ucTypedPushGame P.toStatic A fuel₁` against `adaptiveTypedPushGame mode Q S fuel₂` (for every
`mode : UC.CorruptionMode`, using `StaticBridge` on both sides), with zero status-probe shift and
separated real/ideal fuels. (Callers starting from `UC.AdaptiveEmulatesWithin .adaptive` compose
directly via `.static_of_adaptive`.) -/
theorem adaptiveEmulatesWithin_to_ucTypedPush_game
    (mode : UC.CorruptionMode)
    {P : UC.AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : UC.AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : UC.AdaptiveEmulatesWithin .static P Q g ε)
    (A : UC.ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (C : ℕ → Finset (Fin n)) (qA : ℕ → ℕ) (hA : ∀ κ, (A κ (C κ)).IsBounded (qA κ))
    {Resource : Type*}
    {Within : ℕ → Resource → UC.UCTest n In Out AdvQ AdvR → Prop}
    (toCalls : ℕ → Resource → ℕ)
    (hCorrupt : ∀ κ r test, Within κ r test → test.corrupted = C κ)
    (hWithin : ∀ κ r test, Within κ r test → UC.ucWithinCalls κ (toCalls κ r) test)
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hfuel₁ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (toCalls κ r) (qA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (toCalls κ r) (g.eval (κ + qA κ)) ≤ fuel₂ κ test.aux) :
    ∃ S : UC.AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR,
      S.initial = C ∧ S.NoNewCorrupt ∧
      (∀ κ, (S.machine κ).IsBounded (g.eval (κ + qA κ))) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame P.toStatic A fuel₁)
        (fun test κ => adaptiveTypedPushGame mode Q S fuel₂ test.toAdaptive κ)
        Within (fun κ r => ε (Polynomial.C (qA κ)) (Polynomial.C (toCalls κ r)) κ) := by
  let Alift : UC.AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR :=
    UC.AdaptiveAdversary.ofStatic A C
  obtain ⟨S, hinit, hno, hS, hInd⟩ := adaptiveEmulatesWithin_to_adaptiveTypedPush_static_game mode h
    Alift qA (fun κ => UC.AdaptiveAdversary.isBounded_ofStatic (hA κ))
    (Within := fun κ r test' => ∃ test, Within κ r test ∧ test' = test.toAdaptive) toCalls
    (fun κ r _ ⟨test, hw, hEq⟩ => hEq ▸ UC.isQueryBounded_liftPartyQuery (hWithin κ r test hw))
    (fuel₁ := fuel₁) (fuel₂ := fuel₂)
    (fun κ r _ ⟨test, hw, hEq⟩ => by subst hEq; exact hfuel₁ κ r test hw)
    (fun κ r _ ⟨test, hw, hEq⟩ => by subst hEq; exact hfuel₂ κ r test hw)
  refine ⟨S, hinit, hno, hS, fun κ r test hw => ?_⟩
  dsimp only
  rw [← adaptiveTypedPushGame_ofStatic_eq_ucTypedPushGame .static P A C fuel₁ test κ
    (hCorrupt κ r test hw)]
  exact hInd κ r test.toAdaptive ⟨test, hw, rfl⟩

/-- Universe-polymorphic static-to-plain-`ucTypedPushGame` transfer for `Unit`-view `.erasing`
protocols `Q`: compiles to a plain static `ExecAdversary` `S_st` over arbitrary multi-corruption
`Within` predicates (no fixed corruption schedule) with separated real/ideal fuels. -/
theorem adaptiveEmulatesWithin_to_ucTypedPush_of_unitErasing
    {P : UC.AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : UC.AdaptiveProtocol n In Out NetQ₂ NetR₂ Unit} (hmem : Q.memory = .erasing)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : UC.AdaptiveEmulatesWithin .static P Q g ε)
    (A : UC.ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {Resource : Type*}
    {Within : ℕ → Resource → UC.UCTest n In Out AdvQ AdvR → Prop}
    (toCalls : ℕ → Resource → ℕ)
    (hWithin : ∀ κ r test, Within κ r test → UC.ucWithinCalls κ (toCalls κ r) test)
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hfuel₁ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (toCalls κ r) (qA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (toCalls κ r) (g.eval (κ + qA κ)) ≤ fuel₂ κ test.aux) :
    ∃ S_st : UC.ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR,
      (∀ κ C', (S_st κ C').IsBounded (g.eval (κ + qA κ))) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame P.toStatic A fuel₁)
        (ucTypedPushGame Q.toStatic S_st fuel₂)
        Within (fun κ r => ε (Polynomial.C (qA κ)) (Polynomial.C (toCalls κ r)) κ) := by
  obtain ⟨S_st, hS, hInd⟩ :=
    UC.adaptiveEmulatesWithin_to_ucGame_of_unitErasing hmem h A qA hA toCalls hWithin
  refine ⟨S_st, hS, ucTypedPushGame_indistinguishableWithin hInd ?_ ?_⟩
  · intro κ r test hw
    exact ⟨toCalls κ r, qA κ, (hWithin κ r test hw).of_le fun q => by cases q <;> simp,
      UC.Machine.IsBounded.isExtQueryBounded (hA κ test.corrupted), hfuel₁ κ r test hw⟩
  · intro κ r test hw
    exact ⟨toCalls κ r, g.eval (κ + qA κ), (hWithin κ r test hw).of_le fun q => by cases q <;> simp,
      UC.Machine.IsBounded.isExtQueryBounded (hS κ test.corrupted), hfuel₂ κ r test hw⟩

end StaticFromAdaptive

end Cslib.Crypto.Protocols.UC.TypedPush
