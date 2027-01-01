/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Local
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.GlobalSetup.NativeBridge
import CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Emulation
import CslibFrontier.Tactic.UniformRelabel

/-!
# Bidirectional Emulation and Dummy Completeness for Adaptive Global-Setup Push UC

For routed `UC.AdaptiveGlobalProtocol`s with per-activation external setup-query bounds `qP`, `qQ`,
pull `UC.AdaptiveGEmulates` coincides with native four-role `PushGEmulates` (and
`PushGEmulatesDummy`) over all initial corruption schedules `C₀`. At each single `C₀`,
dummy-adversary completeness and asymptotic transitivity hold; over `UC.Ambient.emptySetup`,
all-schedule `PushGEmulates` matches three-role `PushEmulates`. A single `.status` query exposes any
mismatch `S.initial κ ≠ C₀ κ` with advantage `1`.

## Model and scope

Original library infrastructure (no cited theorem) in the statistical, unbounded-local-computation,
call-bounded, single-token push runtime and `UC.AdaptiveGlobalSetup`; not the PPT ITM models of
[CanettiDPW2007] or [Canetti2020].

## Main results

* `eval_gPushExec_pullToPushGEnv`, `exists_gPushAdvantage_eq_one_of_initial_ne`: single-world
  pull-environment transfer and initial-corruption mismatch separation (all native `S`, `3 ≤ fuel`).
* `pushGEmulatesWithin_of_adaptiveGEmulatesWithin`, `pushGEmulates_of_adaptiveGEmulates`,
  `adaptiveGEmulatesDummyWithin_of_pushGEmulatesDummyWithin`,
  `PushGEmulatesDummyWithin.pushGEmulatesWithin_adaptiveG`, `pushGEmulates_adaptiveG_iff_dummy`,
  `adaptiveGEmulates_iff_pushGEmulatesDummy`, `adaptiveGEmulates_iff_pushGEmulates`: bidirectional
  pull/push emulation and single-schedule dummy-adversary completeness.
* `PushGEmulates.trans_adaptiveG`, `forall_pushGEmulates_empty_iff`: single-schedule transitivity
  and empty-setup recovery.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: background for shared non-programmable global setup.
* [R. Canetti, *Universally Composable Security*][Canetti2020], §4.3 and §7.1: background only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Observing the initial corruption set and exact pull-environment transfer -/

section Status

variable {n : ℕ} {In Out NetQ NetR View NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ AdvQ AdvR ιG : Type}
  {GSpec : ιG → Type}

private def statusGEnv (κ₀ : ℕ) (D : Finset (Fin n)) :
    UC.AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec := fun κ _ =>
  if κ = κ₀ then
    ProbOracleComp.query (spec := UC.adaptiveGSpec n In Out AdvQ AdvR GSpec) (.inl .status) >>=
      fun E : Finset (Fin n) => pure (decide (E = D))
  else pure false

private theorem eval_adaptiveGExec_statusGEnv (mode : UC.CorruptionMode)
    (G : UC.GlobalSetup GSpec) (P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec)
    (B : UC.AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec)
    (κ : ℕ) (D : Finset (Fin n)) (z : List Bool) :
    (UC.adaptiveGExec mode G P B (statusGEnv κ D) κ z).eval =
      PMF.pure (decide (B.initial κ = D)) := by
  rw [UC.adaptiveGExec, UC.Machine.eval_run_eq_bind_closeEval]
  simp only [UC.Machine.comp, UC.adaptiveGLift, UC.Machine.liftRight, UC.passRight,
    UC.adaptiveGRouter, UC.adaptiveRouter, UC.AdaptiveGlobalProtocol.close, statusGEnv, ↓reduceIte,
    pmf_norm]
  drop_uniform with _sG
  drop_uniform with _sP
  drop_uniform with _sB
  exact PMF.pure_map Prod.fst _

/-- **Exact single-world transfer for `pullToPushGEnv`.** -/
theorem eval_gPushExec_pullToPushGEnv (mode : UC.CorruptionMode) (G : UC.GlobalSetup GSpec)
    (P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (C₀ : ℕ → Finset (Fin n))
    {S : GPushAdversary AdvQ AdvR (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View)
      ιG (Sigma GSpec)} {Z : UC.AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec}
    {pZ : Polynomial ℕ} {t : ℕ → ℕ} {qP κ fuel : ℕ} (dflt : AdvR) (z : List Bool)
    (hP : (P.machine κ).IsExtQueryBounded qP)
    (hS : (S κ).CascadeBounded (gPushAdvCascadeSpec ..) (t κ))
    (hZ : Z.PolyBounded pZ) (hf : gPushExecFuel (pZ.eval κ) (t κ) qP ≤ fuel) :
    (gPushExec (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀) S
        (pullToPushGEnv Z dflt pZ.eval) κ z fuel).eval =
      (UC.adaptiveGExec mode G P (pushToPullGAdv S C₀ t (·.getD dflt)) Z κ z).eval := by
  rw [eval_gPushExec_eq_adaptiveGExec mode G P κ (·.getD dflt) some S _ C₀ pZ.eval t z hP
      (pullToPushGEnv_polyBounded hZ dflt κ).2 hS (pullToPushGEnv_handle_getD Z dflt pZ.eval κ) hf,
    pushToPullGEnv_pullToPushGEnv dflt hZ]

private def pushStatusGEnv (D : Finset (Fin n)) :
    GPushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AdvQ AdvR
      ιG (Sigma GSpec) := fun _ => EnvComponent.ofPure Bool true fun
  | .start _, true => (.emit .partyQuery .status, false)
  | .deliver ⟨.partyReply, .status E⟩, false => (.decide (decide (E = D)), false)
  | _, _ => (.decide false, false)

private theorem eval_gPushExec_status (mode : UC.CorruptionMode) (G : UC.GlobalSetup GSpec)
    (P : UC.AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (C : ℕ → Finset (Fin n))
    (S : GPushAdversary AdvQ AdvR (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View)
      ιG (Sigma GSpec)) (D : Finset (Fin n)) (κ : ℕ) (aux : List Bool) {fuel : ℕ} (hf : 3 ≤ fuel) :
    (gPushExec (ucGSetupComp G) (adaptiveGPushProtocol mode P C) S (pushStatusGEnv D)
        κ aux fuel).eval = PMF.pure (decide (C κ = D)) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
  rw [gPushExec, eval_exec, eval_run, eval_init_gExecSystem]
  simp only [pushStatusGEnv, EnvComponent.ofPure, ucGSetupComp, adaptiveGPushProtocol,
    adaptiveGProtoComp, adaptiveGOpenRouter, pmf_norm, Function.comp_def]
  drop_uniform with _sG
  drop_uniform with _sP
  drop_uniform with _sS
  rw [runFrom_succ_env_of_pure _ (f + 2) rfl rfl rfl,
    runFrom_succ_node_of_pure _ (f + 1) rfl rfl (Finset.notMem_empty _) rfl,
    runFrom_succ_env_of_pure _ f rfl rfl rfl,
    runFrom_of_output_isSome _ f rfl, ProbComp.eval_pure, PMF.pure_map]
  rfl

/-- **Initial corruption schedules cannot be simulated away.** If `C₁ κ ≠ C₀ κ`, a deterministic
`1`-bounded native environment achieves advantage `1` against every (even unbounded) native
simulator `S` at every fuel `≥ 3`, with no setup-query bound on `P` or `Q`. -/
theorem exists_gPushAdvantage_eq_one_of_initial_ne (mode : UC.CorruptionMode)
    (G : UC.GlobalSetup GSpec) (P : UC.AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec)
    (Q : UC.AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec)
    {C₀ C₁ : ℕ → Finset (Fin n)} {κ : ℕ} (hne : C₁ κ ≠ C₀ κ) :
    ∃ Z : GPushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out)
        (UC.AdaptiveNetQ n In NetQ₁) (UC.AdaptiveNetR Out NetR₁ View₁) ιG (Sigma GSpec),
      Z.PolyBounded 1 ∧
        ∀ (S : GPushAdversary _ _ (UC.AdaptiveNetQ n In NetQ₂) (UC.AdaptiveNetR Out NetR₂ View₂)
            ιG (Sigma GSpec)) (aux : List Bool) {fuel : ℕ}, 3 ≤ fuel →
          gPushAdvantage (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
            (adaptiveGPushProtocol mode Q C₁) (gPushDummyAdversary _ _ _ _) S Z κ aux fuel = 1 := by
  refine ⟨pushStatusGEnv (C₀ κ), fun _ => ?_, fun S aux fuel hf => ?_⟩
  · rw [Polynomial.eval_one]
    refine ⟨(EnvComponent.isBounded_ofPure _ _ _).mono (Nat.zero_le 1),
      fun k (b : Bool) => b = true → 1 ≤ k, fun _ _ _ => le_rfl, fun {k b d o b'} hk hm => ?_⟩
    rcases d with _ | ⟨_ | _ | _, m⟩ | _ <;> cases b <;> (try cases m) <;>
      cases (PMF.mem_support_pure_iff _ _).mp hm <;> first | trivial | exact ⟨hk rfl, nofun⟩
  · rw [gPushAdvantage, eval_gPushExec_status mode G P C₀ _ (C₀ κ) κ aux hf,
      eval_gPushExec_status mode G Q C₁ S (C₀ κ) κ aux hf]
    exact advantage_pure_decide hne

end Status

/-! ### Bidirectional pull-to-push emulation, dummy completeness, and transitivity -/

section Transfer

variable {n : ℕ} {In Out NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ NetQ₃ NetR₃ View₃ AIn AOut ιG : Type}
  {GSpec : ιG → Type} {mode : UC.CorruptionMode} {G : UC.GlobalSetup GSpec}
  {P : UC.AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec}
  {Q : UC.AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec} {qP qQ : ℕ → ℕ}
  {C₀ : ℕ → Finset (Fin n)}

section Bounded

variable (hP : ∀ κ, (P.machine κ).IsExtQueryBounded (qP κ))
  (hQ : ∀ κ, (Q.machine κ).IsExtQueryBounded (qQ κ))
include hP hQ

private theorem gPushAdvantage_pullToPushGAdv_le
    {A : GPushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ₁) (UC.AdaptiveNetR Out NetR₁ View₁)
      ιG (Sigma GSpec)}
    {S : UC.AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂ AIn (Option AOut) GSpec}
    {pA pS pZ : Polynomial ℕ} (hA : A.PolyBounded pA) (hS : S.PolyBounded pS) {e : ℕ → ℝ≥0}
    (hadv : ∀ Z : UC.AdaptiveGlobalEnvironment n In Out AIn (Option AOut) GSpec,
      Z.PolyBounded (pushPullEnvPoly pZ) → ∀ κ z,
        UC.adaptiveGAdvantage mode G P Q (pushToPullGAdv A C₀ pA.eval id) S Z κ z ≤ e κ)
    {Z : GPushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AIn AOut
      ιG (Sigma GSpec)} (hZ : Z.PolyBounded pZ) (κ : ℕ) (aux : List Bool) {fuel : ℕ}
    (hf₁ : gPushExecFuel (pZ.eval κ) (pA.eval κ) (qP κ) ≤ fuel)
    (hf₂ : gPushExecFuel (pZ.eval κ) (pS.eval κ) (qQ κ) ≤ fuel) :
    gPushAdvantage (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
      (adaptiveGPushProtocol mode Q C₀) A (pullToPushGAdv S pS.eval) Z κ aux fuel ≤ e κ := by
  have hZ' := pushToPullGEnv_polyBounded hZ (R := Option AOut) id
  rw [gPushAdvantage, eval_gPushExec_eq_adaptiveGExec mode G P κ id id A Z C₀ pZ.eval pA.eval aux
      (hP κ) (hZ κ).2 (hA κ).2 (fun _ _ => rfl) hf₁,
    eval_gPushExec_eq_adaptiveGExec mode G Q κ id id _ Z C₀ pZ.eval pS.eval aux
      (hQ κ) (hZ κ).2 (pullToPushGAdv_polyBounded hS κ).2 (fun _ _ => rfl) hf₂]
  by_cases hs : C₀ κ = S.initial κ
  · rw [eval_adaptiveGExec_pushToPullGAdv_pullToPushGAdv mode G Q S (hS κ) hs]
    exact hadv _ hZ' κ aux
  by_cases h0 : (pushPullEnvPoly pZ).eval κ = 0
  · have hb : ProbOracleComp.IsQueryBounded (pushToPullGEnv Z pZ.eval id κ aux) 0 :=
      (h0 ▸ hZ' κ aux).of_le fun u => by cases u <;> simp
    exact (congrArg (Game.advantage _) (UC.Machine.eval_run_eq_of_isQueryBounded_zero
      ((UC.adaptiveGLift (pushToPullGAdv (pullToPushGAdv S pS.eval) C₀ pS.eval id) κ).comp
        (UC.adaptiveGRouter mode G Q κ (C₀ κ)))
      ((UC.adaptiveGLift (pushToPullGAdv A C₀ pA.eval id) κ).comp
        (UC.adaptiveGRouter mode G P κ (C₀ κ))) hb)).trans_le
        ((Game.advantage_self _).trans_le zero_le)
  · have hst : (statusGEnv (In := In) (Out := Out) (AdvQ := AIn) (AdvR := Option AOut)
        (GSpec := GSpec) κ (C₀ κ)).PolyBounded (pushPullEnvPoly pZ) := fun κ' _ => by
      dsimp only [statusGEnv]
      split_ifs with h
      · subst h
        exact ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
      · exact .pure _ _
    refine (Game.advantage_le_one _ _).trans (le_trans ?_ (hadv _ hst κ aux))
    rw [UC.adaptiveGAdvantage, eval_adaptiveGExec_statusGEnv, eval_adaptiveGExec_statusGEnv]
    exact (advantage_pure_decide (Ne.symm hs)).ge

private theorem adaptiveGAdvantage_dummy_le
    {S : GPushAdversary (UC.AdaptiveNetQ n In NetQ₁) (UC.AdaptiveNetR Out NetR₁ View₁)
      (UC.AdaptiveNetQ n In NetQ₂) (UC.AdaptiveNetR Out NetR₂ View₂) ιG (Sigma GSpec)}
    {pS pZ : Polynomial ℕ} (hS : S.PolyBounded pS) {e : ℕ → ℝ≥0}
    (hb : ∀ Z', Z'.PolyBounded pZ → ∀ κ z fuel, gPushExecFuel (pZ.eval κ) 0 (qP κ) ≤ fuel →
      gPushExecFuel (pZ.eval κ) (pS.eval κ) (qQ κ) ≤ fuel →
      gPushAdvantage (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
        (adaptiveGPushProtocol mode Q C₀) (gPushDummyAdversary _ _ _ _) S Z' κ z fuel ≤ e κ)
    {Z : UC.AdaptiveGlobalEnvironment n In Out (UC.AdaptiveNetQ n In NetQ₁)
      (UC.AdaptiveNetR Out NetR₁ View₁) GSpec} (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    UC.adaptiveGAdvantage mode G P Q (UC.adaptiveGDummyAdversary C₀ NetQ₁ NetR₁ GSpec)
      (pushToPullGAdv S C₀ pS.eval (·.getD (.party none))) Z κ z ≤ e κ := by
  let F := max (gPushExecFuel (pZ.eval κ) 0 (qP κ)) (gPushExecFuel (pZ.eval κ) (pS.eval κ) (qQ κ))
  refine Eq.trans_le ?_ (hb (pullToPushGEnv Z (.party none) pZ.eval)
    (pullToPushGEnv_polyBounded hZ _) κ z F (le_max_left _ _) (le_max_right _ _))
  rw [gPushAdvantage,
    eval_gPushExec_pullToPushGEnv mode G P C₀ (t := fun _ => 0) (.party none) z (hP κ)
      (cascadeBounded_gDummyAdvComp ..) hZ (le_max_left _ _),
    eval_gPushExec_pullToPushGEnv mode G Q C₀ (S := S) (t := pS.eval) (.party none) z (hQ κ)
      (hS κ).2 hZ (le_max_right _ _), eval_adaptiveGExec_pushToPullGAdv_dummy]
  rfl

/-- **Concrete lift of `UC.AdaptiveGEmulatesWithin` to native four-role push emulation.** -/
theorem pushGEmulatesWithin_of_adaptiveGEmulatesWithin
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : UC.AdaptiveGEmulatesWithin mode G P Q g ε) (C₀ : ℕ → Finset (Fin n)) :
    PushGEmulatesWithin (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
      (adaptiveGPushProtocol mode Q C₀) qP qQ
      (g.comp (Polynomial.X + pushPullAdvPoly Polynomial.X))
      (fun pA pZ => ε (pushPullAdvPoly pA) (pushPullEnvPoly pZ)) := fun _ AOut _ _ hA => by
  obtain ⟨S, pS, hS, hSg, hadv⟩ :=
    h _ _ _ _ (pushToPullGAdv_polyBounded hA C₀ (R := Option AOut) id)
  exact ⟨pullToPushGAdv S pS.eval, pS, pullToPushGAdv_polyBounded hS, simPolyBound_pushPullAdv hSg,
    fun _ _ hZ κ aux _ hf₁ hf₂ =>
      gPushAdvantage_pullToPushGAdv_le hP hQ hA hS (fun Z' hZ' => hadv Z' _ hZ') hZ κ aux hf₁ hf₂⟩

/-- **Asymptotic lift of `UC.AdaptiveGEmulates` to native four-role push emulation.** -/
theorem pushGEmulates_of_adaptiveGEmulates
    (h : UC.AdaptiveGEmulates mode G P Q) (C₀ : ℕ → Finset (Fin n)) :
    PushGEmulates (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
      (adaptiveGPushProtocol mode Q C₀) qP qQ := fun _ AOut _ _ hA => by
  obtain ⟨S, pS, hS, hadv⟩ := h _ _ _ _ (pushToPullGAdv_polyBounded hA C₀ (R := Option AOut) id)
  refine ⟨pullToPushGAdv S pS.eval, pS, pullToPushGAdv_polyBounded hS, fun pZ => ?_⟩
  obtain ⟨ν, hν, hb⟩ := hadv (pushPullEnvPoly pZ)
  exact ⟨ν, hν, fun _ hZ κ aux _ hf₁ hf₂ =>
    gPushAdvantage_pullToPushGAdv_le hP hQ hA hS hb hZ κ aux hf₁ hf₂⟩

/-- **Concrete transfer of native four-role dummy push emulation back to
`UC.AdaptiveGEmulatesDummyWithin`**, with unchanged error `ε`. -/
theorem adaptiveGEmulatesDummyWithin_of_pushGEmulatesDummyWithin
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : ∀ C₀, PushGEmulatesDummyWithin (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
      (adaptiveGPushProtocol mode Q C₀) qP qQ pD ε) :
    UC.AdaptiveGEmulatesDummyWithin mode G P Q (pushPullAdvPoly pD) ε := fun C₀ =>
  let ⟨S, hS, hadv⟩ := h C₀
  ⟨pushToPullGAdv S C₀ pD.eval (·.getD (.party none)), pushToPullGAdv_polyBounded hS C₀ _,
    fun _ pZ hZ => adaptiveGAdvantage_dummy_le hP hQ hS (fun Z' hZ' => hadv Z' pZ hZ') hZ⟩

private theorem gPushAdvantage_compSim_le
    {S_D : GPushAdversary (UC.AdaptiveNetQ n In NetQ₁) (UC.AdaptiveNetR Out NetR₁ View₁)
      (UC.AdaptiveNetQ n In NetQ₂) (UC.AdaptiveNetR Out NetR₂ View₂) ιG (Sigma GSpec)}
    {A : GPushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ₁) (UC.AdaptiveNetR Out NetR₁ View₁)
      ιG (Sigma GSpec)} {pD pA pZ : Polynomial ℕ} (hD : S_D.PolyBounded pD)
    (hA : A.PolyBounded pA) {e : ℕ → ℝ≥0}
    (hadv : let pW := UC.absorbPoly (pushPullEnvPoly pZ) (pushPullAdvPoly pA)
      ∀ Z', Z'.PolyBounded pW → ∀ κ aux fuel, gPushExecFuel (pW.eval κ) 0 (qP κ) ≤ fuel →
        gPushExecFuel (pW.eval κ) (pD.eval κ) (qQ κ) ≤ fuel →
        gPushAdvantage (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
          (adaptiveGPushProtocol mode Q C₀) (gPushDummyAdversary _ _ _ _) S_D Z' κ aux fuel ≤ e κ)
    {Z : GPushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AIn AOut
      ιG (Sigma GSpec)} (hZ : Z.PolyBounded pZ) (κ : ℕ) (aux : List Bool) {fuel : ℕ}
    (hf₁ : gPushExecFuel (pZ.eval κ) (pA.eval κ) (qP κ) ≤ fuel)
    (hf₂ : gPushExecFuel (pZ.eval κ)
      ((pushPullAdvPoly pA * (pushPullAdvPoly pD + 2) + (pushPullAdvPoly pD + 1)).eval κ)
      (qQ κ) ≤ fuel) :
    gPushAdvantage (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
      (adaptiveGPushProtocol mode Q C₀) A
      (pullToPushGAdv (UC.adaptiveGCompSim
        (pushToPullGAdv S_D C₀ pD.eval (·.getD (.party none)))
        (pushToPullGAdv A C₀ pA.eval id))
        (pushPullAdvPoly pA * (pushPullAdvPoly pD + 2) + (pushPullAdvPoly pD + 1)).eval)
      Z κ aux fuel ≤ e κ := by
  have hA' := pushToPullGAdv_polyBounded hA C₀ (R := Option AOut) id
  have hS := UC.adaptiveGCompSim_polyBounded
    (pushToPullGAdv_polyBounded hD C₀ (·.getD (.party none))) hA'
  refine gPushAdvantage_pullToPushGAdv_le hP hQ hA hS (fun W hW κ' z => ?_) hZ κ aux hf₁ hf₂
  rw [UC.adaptiveGAdvantage_compSim]
  exact adaptiveGAdvantage_dummy_le hP hQ hD hadv (UC.adaptiveGAbsorb_polyBounded hA' hW) κ' z

/-- **Concrete single-schedule dummy-adversary completeness** in the four-role push runtime. -/
theorem PushGEmulatesDummyWithin.pushGEmulatesWithin_adaptiveG
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : PushGEmulatesDummyWithin (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
      (adaptiveGPushProtocol mode Q C₀) qP qQ pD ε) :
    PushGEmulatesWithin (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
      (adaptiveGPushProtocol mode Q C₀) qP qQ
      ((Polynomial.X * (pushPullAdvPoly pD + 2) + (pushPullAdvPoly pD + 1)).comp
        (Polynomial.X + pushPullAdvPoly Polynomial.X))
      (fun pA pZ => ε (UC.absorbPoly (pushPullEnvPoly pZ) (pushPullAdvPoly pA))) := by
  obtain ⟨S_D, hD, hadv⟩ := h
  intro _ AOut _ _ hA
  have hS := UC.adaptiveGCompSim_polyBounded
    (pushToPullGAdv_polyBounded hD C₀ (·.getD (.party none)))
    (pushToPullGAdv_polyBounded hA C₀ (R := Option AOut) id)
  exact ⟨pullToPushGAdv _ _, _, pullToPushGAdv_polyBounded hS,
    simPolyBound_pushPullAdv (UC.simPolyBound_gCompSim _ _), fun _ _ hZ κ aux _ hf₁ hf₂ =>
      gPushAdvantage_compSim_le hP hQ hD hA (fun Z' hZ' => hadv Z' _ hZ') hZ κ aux hf₁ hf₂⟩

/-- **Asymptotic single-schedule dummy-adversary equivalence** in the four-role push runtime. -/
theorem pushGEmulates_adaptiveG_iff_dummy (C₀ : ℕ → Finset (Fin n)) :
    PushGEmulates (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
        (adaptiveGPushProtocol mode Q C₀) qP qQ ↔
      PushGEmulatesDummy (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
        (adaptiveGPushProtocol mode Q C₀) qP qQ := by
  refine ⟨PushGEmulates.pushGEmulatesDummy, fun ⟨S_D, pD, hD, hadv⟩ _ AOut _ pA hA => ?_⟩
  have hS := UC.adaptiveGCompSim_polyBounded
    (pushToPullGAdv_polyBounded hD C₀ (·.getD (.party none)))
    (pushToPullGAdv_polyBounded hA C₀ (R := Option AOut) id)
  refine ⟨pullToPushGAdv _ _, _, pullToPushGAdv_polyBounded hS, fun pZ => ?_⟩
  obtain ⟨ν, hν, hb⟩ := hadv (UC.absorbPoly (pushPullEnvPoly pZ) (pushPullAdvPoly pA))
  exact ⟨ν, hν, fun _ hZ κ aux _ hf₁ hf₂ =>
    gPushAdvantage_compSim_le hP hQ hD hA hb hZ κ aux hf₁ hf₂⟩

/-- **Dummy-adversary equivalence with pull `UC.AdaptiveGEmulates`.** -/
theorem adaptiveGEmulates_iff_pushGEmulatesDummy :
    UC.AdaptiveGEmulates mode G P Q ↔
      ∀ C₀, PushGEmulatesDummy (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
        (adaptiveGPushProtocol mode Q C₀) qP qQ := by
  refine ⟨fun h C₀ => (pushGEmulates_of_adaptiveGEmulates hP hQ h C₀).pushGEmulatesDummy,
    fun h => UC.adaptiveGEmulates_iff_adaptiveGEmulatesDummy.mpr fun C₀ => ?_⟩
  obtain ⟨S, pD, hS, hadv⟩ := h C₀
  refine ⟨pushToPullGAdv S C₀ pD.eval (·.getD (.party none)), pushPullAdvPoly pD,
    pushToPullGAdv_polyBounded hS C₀ _, fun pZ => ?_⟩
  obtain ⟨ν, hν, hb⟩ := hadv pZ
  exact ⟨ν, hν, fun _ hZ => adaptiveGAdvantage_dummy_le hP hQ hS hb hZ⟩

/-- **Adaptive global-setup UC emulation is native four-role push emulation** over all `C₀`. -/
theorem adaptiveGEmulates_iff_pushGEmulates :
    UC.AdaptiveGEmulates mode G P Q ↔
      ∀ C₀, PushGEmulates (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
        (adaptiveGPushProtocol mode Q C₀) qP qQ :=
  (adaptiveGEmulates_iff_pushGEmulatesDummy hP hQ).trans
    (forall_congr' fun C₀ => (pushGEmulates_adaptiveG_iff_dummy hP hQ C₀).symm)

end Bounded

/-- **Asymptotic single-schedule transitivity** of `PushGEmulates` on routed protocols. -/
theorem PushGEmulates.trans_adaptiveG
    {R : UC.AdaptiveGlobalProtocol n In Out NetQ₃ NetR₃ View₃ GSpec} {qR : ℕ → ℕ}
    (hP : ∀ κ, (P.machine κ).IsExtQueryBounded (qP κ))
    (hR : ∀ κ, (R.machine κ).IsExtQueryBounded (qR κ))
    (h₁₂ : PushGEmulates (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
      (adaptiveGPushProtocol mode Q C₀) qP qQ)
    (h₂₃ : PushGEmulates (ucGSetupComp G) (adaptiveGPushProtocol mode Q C₀)
      (adaptiveGPushProtocol mode R C₀) qQ qR) :
    PushGEmulates (ucGSetupComp G) (adaptiveGPushProtocol mode P C₀)
      (adaptiveGPushProtocol mode R C₀) qP qR := by
  intro AIn AOut A pA hA
  obtain ⟨S₂, pS₂, hS₂, hadv₁₂⟩ := h₁₂ AIn AOut A pA hA
  obtain ⟨S₃, pS₃, hS₃, hadv₂₃⟩ := h₂₃ AIn AOut S₂ pS₂ hS₂
  refine ⟨S₃, pS₃, hS₃, fun pZ => ?_⟩
  obtain ⟨ν₁₂, hν₁₂, h₁⟩ := hadv₁₂ pZ
  obtain ⟨ν₂₃, hν₂₃, h₂⟩ := hadv₂₃ pZ
  refine ⟨ν₁₂ + ν₂₃, hν₁₂.add hν₂₃, fun Z hZ κ aux fuel hf₁ hf₃ => ?_⟩
  let F := max fuel (gPushExecFuel (pZ.eval κ) (pS₂.eval κ) (qQ κ))
  have hs₁ := eval_run_gExecSystem_adaptiveG_none_eq_zero mode G P κ (C₀ κ) (A κ) (Z κ)
    (hP κ) (hZ κ).2 (hA κ).2 le_rfl aux
  have hs₃ := eval_run_gExecSystem_adaptiveG_none_eq_zero mode G R κ (C₀ κ) (S₃ κ) (Z κ)
    (hR κ) (hZ κ).2 (hS₃ κ).2 le_rfl aux
  rw [gPushAdvantage, gPushExec, gPushExec, adaptiveGPushProtocol, adaptiveGPushProtocol,
    (eval_exec_eq_of_none_eq_zero _ aux hs₁ hf₁).trans
      (eval_exec_eq_of_none_eq_zero _ aux hs₁ (hf₁.trans (le_max_left fuel _))).symm,
    (eval_exec_eq_of_none_eq_zero _ aux hs₃ hf₃).trans
      (eval_exec_eq_of_none_eq_zero _ aux hs₃ (hf₃.trans (le_max_left fuel _))).symm]
  exact (Game.advantage_triangle _
      (gPushExec (ucGSetupComp G) (adaptiveGPushProtocol mode Q C₀) S₂ Z κ aux F).eval _).trans
    (add_le_add (h₁ Z hZ κ aux F (hf₁.trans (le_max_left _ _)) (le_max_right _ _))
      (h₂ Z hZ κ aux F (le_max_right _ _) (hf₃.trans (le_max_left _ _))))

/-- **Trivial setup in push semantics.** Over `UC.Ambient.emptySetup`, all-schedule four-role
`PushGEmulates` coincides with all-schedule three-role `PushEmulates` of the closed protocols. -/
theorem forall_pushGEmulates_empty_iff (mode : UC.CorruptionMode)
    (P : UC.AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ OracleSpec.empty)
    (Q : UC.AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ OracleSpec.empty) :
    (∀ C₀, PushGEmulates (ucGSetupComp UC.Ambient.emptySetup) (adaptiveGPushProtocol mode P C₀)
        (adaptiveGPushProtocol mode Q C₀) (fun _ => 0) (fun _ => 0)) ↔
      ∀ C₀, PushEmulates (adaptivePushProtocol mode (P.close UC.Ambient.emptySetup) C₀)
        (adaptivePushProtocol mode (Q.close UC.Ambient.emptySetup) C₀) :=
  (adaptiveGEmulates_iff_pushGEmulates (fun _ => UC.Machine.isExtQueryBounded_empty _)
    (fun _ => UC.Machine.isExtQueryBounded_empty _)).symm.trans
    ((UC.adaptiveGEmulates_empty_iff mode P Q).trans (adaptiveEmulates_iff_pushEmulates mode _ _))

end Transfer

end Cslib.Crypto.Protocols.UC.TypedPush
