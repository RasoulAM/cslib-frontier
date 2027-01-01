/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.GlobalSetup.Defs
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.NativeBridge
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Emulation
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.GlobalSetup.Emulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Adaptive UC Composition and Separations with a Shared Global Setup in the Push Runtime

Single-schedule adaptive UC composition, exact fuel sharpness, and stateful non-programmability
separations in the four-role push runtime:

1. **Composition:** if `π` push-emulates `φ` with a shared live global setup `G` at an initial
   corruption schedule `C₀`, then at that same `C₀` `UC.adaptiveGCompose ρ π` push-emulates
   `UC.adaptiveGCompose ρ φ` while `Z`, `A`/`S`, `ρ`, and the subroutine share one non-programmable
   live `G`. One `.corrupt i` corrupts party `i` in `ρ` and its subroutine together, and `ρ`'s
   party-tagged setup calls in `i`'s name are refused once `i` is corrupted. Lifting goes through
   `UC.exists_adaptiveGCompose_dummy_sim` and `UC.adaptiveGCompSim` at a single `C₀`, so it applies
   even when all-schedule `UC.AdaptiveGEmulates` fails (witnessed inline below).
2. **Exact fuel (`gPushExecFuel`):** given `g₀ : ιG`, for all `mode`, `n`, `C₀`, `m`, `tA`, `qP`, a
   deterministic erasing `qP`-query-bounded protocol, `0`-sampling `tA`-cascade-bounded adversary,
   and `0`-sampling `m`-emission-bounded environment time out with probability `1` below
   `gPushExecFuel m tA qP` and `0` from there on.
3. **Stateful non-programmability and contrasts:** over `UC.flagSetup true`, `activeLatchEnv`
   queries honest party `0`, activates an arbitrary (even unbounded) native `PushComponent`
   simulator `S`, then queries `G` directly, distinguishing `UC.touchProto false` from
   `UC.touchProto true` with advantage `1` at every `fuel₁ ≥ 9` and every `fuel₂ : ℕ`
   (refuting `PushGEmulates` at `C₀ = fun _ => ∅`). The same pair satisfies three-role
   `PushEmulates` with private latch copies and four-role `PushGEmulates` at `C₀ = fun _ => {0}`.

## Model and scope

Original library infrastructure (no cited theorem) in the statistical, unbounded-local-computation,
call-bounded, single-token push runtime with static wiring and `UC.AdaptiveGlobalSetup`. Replaces
one subroutine session; requires polynomially call-bounded `ρ`, per-activation external setup-query
bounds `qπ`, `qφ` (none on `G`), and `ViewStableOnCorrupt` on `ρ`, `π.close G`, and `φ.close G`
(automatic for `.erasing`). The setup is caller-oblivious and not notified of corruptions. Fuel
counts scheduler activations, not Turing-machine or Word-RAM time; not the PPT ITM models of
[CanettiDPW2007] or [Canetti2020].

## Main definitions

* `ActiveLatchState`, `activeLatchEnv`: deterministic `0`-sampling, `3`-emission distinguisher.

## Main results

* `PushGEmulatesWithin.composeAdaptiveG`, `PushGEmulates.composeAdaptiveG`,
  `PushGEmulates.composeAdaptiveG_trans`: concrete, asymptotic, and transitive single-schedule
  adaptive composition with a shared global setup.
* `exists_eval_run_none_eq_ite_gPushExecFuel`: exactness of `gPushExecFuel`.
* `advantage_gExecSystem_latch_active_eq_one`, `not_pushGEmulates_adaptiveLatch_empty`,
  `pushEmulates_adaptiveLatch_close`, `pushGEmulates_adaptiveLatch_corrupt`: active-simulator
  stateful non-programmability separation plus local-copy and `C₀ = fun _ => {0}` contrasts.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: background for composition and non-programmable shared global setup.
* [R. Canetti, *Universally Composable Security*][Canetti2020], §6.1 and §7.1: background only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Single-schedule adaptive composition with a shared global setup -/

section Compose

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ Viewρ View₁ View₂ ιG : Type}
  {GSpec : ιG → Type} {mode : UC.CorruptionMode} {G : UC.GlobalSetup GSpec}
  {ρ : UC.AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec}
  {π : UC.AdaptiveGlobalProtocol n SubIn SubOut NQ₁ NR₁ View₁ GSpec}
  {φ : UC.AdaptiveGlobalProtocol n SubIn SubOut NQ₂ NR₂ View₂ GSpec}
  {pρ : Polynomial ℕ} {qπ qφ : ℕ → ℕ}
  (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : (π.close G).ViewStableOnCorrupt)
  (hφ_view : (φ.close G).ViewStableOnCorrupt) (hρ : ρ.PolyBounded pρ)
  (hπ : ∀ κ, (π.machine κ).IsExtQueryBounded (qπ κ))
  (hφ : ∀ κ, (φ.machine κ).IsExtQueryBounded (qφ κ))

include hρ_view hπ_view hφ_view hρ hπ hφ

private theorem exists_composeAdaptiveG_sim (C₀ : ℕ → Finset (Fin n)) {pD pA : Polynomial ℕ}
    {S_D : GPushAdversary (UC.AdaptiveNetQ n SubIn NQ₁) (UC.AdaptiveNetR SubOut NR₁ View₁)
      (UC.AdaptiveNetQ n SubIn NQ₂) (UC.AdaptiveNetR SubOut NR₂ View₂) ιG (Sigma GSpec)}
    (hD : S_D.PolyBounded pD) {AIn AOut : Type}
    {A : GPushAdversary AIn AOut (UC.AdaptiveNetQ n In (NetQ ⊕ UC.RoutedNetQ n SubIn NQ₁))
      (UC.AdaptiveNetR Out (NetR ⊕ UC.RoutedNetR SubOut NR₁) (UC.AdaptiveHybridView Viewρ View₁))
      ιG (Sigma GSpec)} (hA : A.PolyBounded pA) :
    let pS := pushPullAdvPoly pA * (pushPullAdvPoly pD + 2 + 2) + (pushPullAdvPoly pD + 2 + 1)
    ∃ S, GPushAdversary.PolyBounded S pS ∧ ∀ Z pZ, GPushEnvironment.PolyBounded Z pZ →
      ∀ κ aux fuel,
        gPushExecFuel (pZ.eval κ) (pA.eval κ)
          (adaptiveGComposeQueryBound (pρ.eval κ) (qπ κ)) ≤ fuel →
        gPushExecFuel (pZ.eval κ) (pS.eval κ)
          (adaptiveGComposeQueryBound (pρ.eval κ) (qφ κ)) ≤ fuel →
        let pZ' := UC.absorbAdaptiveCheckPoly
          (UC.absorbPoly (pushPullEnvPoly pZ) (pushPullAdvPoly pA)) pρ * 2
        let F := max (gPushExecFuel (pZ'.eval κ) 0 (qπ κ))
          (gPushExecFuel (pZ'.eval κ) (pD.eval κ) (qφ κ))
        ∃ Z', GPushEnvironment.PolyBounded Z' pZ' ∧
          gPushAdvantage (ucGSetupComp G)
              (adaptiveGPushProtocol mode (UC.adaptiveGCompose ρ π) C₀)
              (adaptiveGPushProtocol mode (UC.adaptiveGCompose ρ φ) C₀) A S Z κ aux fuel ≤
            gPushAdvantage (ucGSetupComp G) (adaptiveGPushProtocol mode π C₀)
              (adaptiveGPushProtocol mode φ C₀) (gPushDummyAdversary _ _ _ _) S_D Z' κ aux F := by
  intro pS
  let A' := pushToPullGAdv A C₀ pA.eval id
  have hA' : A'.PolyBounded _ := pushToPullGAdv_polyBounded hA C₀ id
  obtain ⟨S_H, hH₀, hH, hHle⟩ := UC.exists_adaptiveGCompose_dummy_sim (mode := mode) C₀
    hρ_view hπ_view hφ_view hρ (pushToPullGAdv_polyBounded hD C₀ (·.getD (.party none)))
  let S₂ := UC.adaptiveGCompSim S_H A'
  have hS₂ : S₂.PolyBounded pS := UC.adaptiveGCompSim_polyBounded hH hA'
  refine ⟨pullToPushGAdv S₂ pS.eval, pullToPushGAdv_polyBounded hS₂,
    fun Z pZ hZ κ aux fuel hf₁ hf₂ => ?_⟩
  intro pZ' F
  obtain ⟨W, hW, hle⟩ := hHle _
    (UC.adaptiveGAbsorb_polyBounded hA' (pushToPullGEnv_polyBounded hZ id)) κ aux
  refine ⟨pullToPushGEnv W (.party none) pZ'.eval, pullToPushGEnv_polyBounded hW _, ?_⟩
  have hρπ := isExtQueryBounded_adaptiveGCompose (hρ κ).isExtQueryBounded (hπ κ)
  have hρφ := isExtQueryBounded_adaptiveGCompose (hρ κ).isExtQueryBounded (hφ κ)
  rw [gPushAdvantage, gPushAdvantage,
    eval_gPushExec_eq_adaptiveGExec mode G _ κ id id A Z C₀ pZ.eval pA.eval aux hρπ (hZ κ).2
      (hA κ).2 (fun _ _ => rfl) hf₁,
    eval_gPushExec_eq_adaptiveGExec mode G _ κ id id _ Z C₀ pZ.eval pS.eval aux hρφ (hZ κ).2
      (pullToPushGAdv_polyBounded hS₂ κ).2 (fun _ _ => rfl) hf₂,
    eval_adaptiveGExec_pushToPullGAdv_pullToPushGAdv mode G _ S₂ (hS₂ κ) (congrFun hH₀ κ).symm,
    eval_gPushExec_pullToPushGEnv mode G π C₀ (t := fun _ => 0) (.party none) aux (hπ κ)
      (cascadeBounded_gDummyAdvComp ..) hW (le_max_left _ _),
    eval_gPushExec_pullToPushGEnv mode G φ C₀ (S := S_D) (t := pD.eval) (.party none) aux (hφ κ)
      (hD κ).2 hW (le_max_right _ _), eval_adaptiveGExec_pushToPullGAdv_dummy]
  exact (UC.adaptiveGAdvantage_compSim mode G _ _ S_H A' _ κ aux).trans_le hle

/-- **Concrete single-schedule adaptive composition with a shared global setup** in the four-role
push runtime, with composed fuel schedules `adaptiveGComposeQueryBound (pρ.eval κ) _`. -/
theorem PushGEmulatesWithin.composeAdaptiveG
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} {C₀ : ℕ → Finset (Fin n)}
    (h : PushGEmulatesWithin (ucGSetupComp G) (adaptiveGPushProtocol mode π C₀)
      (adaptiveGPushProtocol mode φ C₀) qπ qφ g ε) :
    PushGEmulatesWithin (ucGSetupComp G)
      (adaptiveGPushProtocol mode (UC.adaptiveGCompose ρ π) C₀)
      (adaptiveGPushProtocol mode (UC.adaptiveGCompose ρ φ) C₀)
      (fun κ => adaptiveGComposeQueryBound (pρ.eval κ) (qπ κ))
      (fun κ => adaptiveGComposeQueryBound (pρ.eval κ) (qφ κ))
      ((Polynomial.X * (pushPullAdvPoly g + 2 + 2) + (pushPullAdvPoly g + 2 + 1)).comp
        (Polynomial.X + pushPullAdvPoly Polynomial.X))
      (fun pA pZ => ε 0 (UC.absorbAdaptiveCheckPoly
        (UC.absorbPoly (pushPullEnvPoly pZ) (pushPullAdvPoly pA)) pρ * 2)) := by
  obtain ⟨S_D, hD, hadv⟩ := h.pushGEmulatesDummyWithin
  intro _ _ _ _ hA
  obtain ⟨S, hS, hb⟩ := exists_composeAdaptiveG_sim hρ_view hπ_view hφ_view hρ hπ hφ C₀ hD hA
  refine ⟨S, _, hS, simPolyBound_pushPullAdv (UC.simPolyBound_gCompSim _ _),
    fun Z pZ hZ κ aux fuel hf₁ hf₂ => ?_⟩
  obtain ⟨Z', hZ', hle⟩ := hb Z pZ hZ κ aux fuel hf₁ hf₂
  exact hle.trans (hadv Z' _ hZ' κ aux _ (le_max_left _ _) (le_max_right _ _))

/-- **Asymptotic single-schedule adaptive composition with a shared global setup** in the four-role
push runtime. -/
theorem PushGEmulates.composeAdaptiveG {C₀ : ℕ → Finset (Fin n)}
    (h : PushGEmulates (ucGSetupComp G) (adaptiveGPushProtocol mode π C₀)
      (adaptiveGPushProtocol mode φ C₀) qπ qφ) :
    PushGEmulates (ucGSetupComp G)
      (adaptiveGPushProtocol mode (UC.adaptiveGCompose ρ π) C₀)
      (adaptiveGPushProtocol mode (UC.adaptiveGCompose ρ φ) C₀)
      (fun κ => adaptiveGComposeQueryBound (pρ.eval κ) (qπ κ))
      (fun κ => adaptiveGComposeQueryBound (pρ.eval κ) (qφ κ)) := by
  obtain ⟨S_D, _, hD, hadv⟩ := h.pushGEmulatesDummy
  intro _ _ _ pA hA
  obtain ⟨S, hS, hb⟩ := exists_composeAdaptiveG_sim hρ_view hπ_view hφ_view hρ hπ hφ C₀ hD hA
  refine ⟨S, _, hS, fun pZ => ?_⟩
  obtain ⟨ν, hν, hν_le⟩ := hadv (UC.absorbAdaptiveCheckPoly
    (UC.absorbPoly (pushPullEnvPoly pZ) (pushPullAdvPoly pA)) pρ * 2)
  refine ⟨ν, hν, fun Z hZ κ aux fuel hf₁ hf₂ => ?_⟩
  obtain ⟨Z', hZ', hle⟩ := hb Z pZ hZ κ aux fuel hf₁ hf₂
  exact hle.trans (hν_le Z' hZ' κ aux _ (le_max_left _ _) (le_max_right _ _))

/-- **Adaptive realization through a hybrid with a shared global setup** at one schedule `C₀`. -/
theorem PushGEmulates.composeAdaptiveG_trans {NetQ' NetR' View' : Type}
    {ψ : UC.AdaptiveGlobalProtocol n In Out NetQ' NetR' View' GSpec} {qψ : ℕ → ℕ}
    (hψ_q : ∀ κ, (ψ.machine κ).IsExtQueryBounded (qψ κ)) {C₀ : ℕ → Finset (Fin n)}
    (h : PushGEmulates (ucGSetupComp G) (adaptiveGPushProtocol mode π C₀)
      (adaptiveGPushProtocol mode φ C₀) qπ qφ)
    (hψ : PushGEmulates (ucGSetupComp G)
      (adaptiveGPushProtocol mode (UC.adaptiveGCompose ρ φ) C₀)
      (adaptiveGPushProtocol mode ψ C₀)
      (fun κ => adaptiveGComposeQueryBound (pρ.eval κ) (qφ κ)) qψ) :
    PushGEmulates (ucGSetupComp G) (adaptiveGPushProtocol mode (UC.adaptiveGCompose ρ π) C₀)
      (adaptiveGPushProtocol mode ψ C₀)
      (fun κ => adaptiveGComposeQueryBound (pρ.eval κ) (qπ κ)) qψ :=
  (PushGEmulates.composeAdaptiveG hρ_view hπ_view hφ_view hρ hπ hφ h).trans_adaptiveG
    (fun κ => isExtQueryBounded_adaptiveGCompose (hρ κ).isExtQueryBounded (hπ κ)) hψ_q hψ

end Compose

/-! ### Shared invariant helper -/

private theorem runFrom_inv {Node : Type} [DecidableEq Node] {eSig : PortSig}
    {nSig : Node → PortSig} (S : TypedSystem eSig nSig) (I : ℕ → SysCfg S → Prop)
    (hstep : ∀ k x y, I (k + 1) x → y ∈ (step S x.1 x.2).eval.support → I k y) :
    ∀ f {ts st y}, y ∈ (runFrom S f ts st).eval.support → I f (ts, st) → I 0 y
  | 0, _, _, _, hm, h0 => by
    supp_cases hm [runFrom_zero]
    exact h0
  | f + 1, _, _, _, hm, h0 => by
    rw [runFrom_succ] at hm
    supp_cases hm with ⟨⟨ts₁, st₁⟩, h₁, h₂⟩
    exact runFrom_inv S I hstep f h₂ (hstep f _ _ h0 h₁)

private theorem eval_exec_gExec_pure {PIn POut AIn AOut NIn NOut GIn GOut : Type}
    {G : PushComponent (gPushSetupSig GIn GOut)}
    {P : PushComponent (gPushProtoSig PIn POut NIn NOut GIn GOut)}
    {A : PushComponent (gPushAdvSig AIn AOut NIn NOut GIn GOut)}
    {Z : EnvComponent (gPushEnvSig PIn POut AIn AOut GIn GOut)}
    {sE sG sP sA z fuel} {v : Option Bool}
    (hZ : Z.init = pure sE) (hG : G.init = pure sG) (hP : P.init = pure sP) (hA : A.init = pure sA)
    (hr : (runFrom (gExecSystem G P A Z) fuel (SchedulerState.initial z)
      ⟨sE, fun i => GPushRole.casesOn i sG sP sA⟩).eval.map (fun x => x.1.output) = PMF.pure v) :
    (exec (gExecSystem G P A Z) z fuel).eval = PMF.pure (v.getD false) := by
  have hrun : (run (gExecSystem G P A Z) z fuel).eval = PMF.pure v := by
    rw [eval_run, eval_init_gExecSystem, hZ, hG, hP, hA]
    simpa only [pmf_norm, Function.comp_def] using hr
  rw [eval_exec, hrun, PMF.pure_map]

/-! ### Exactness of `gPushExecFuel` -/

section Fuel

variable {n : ℕ} {ιG : Type} {GSpec : ιG → Type}

private abbrev FuelSched (n : ℕ) (GSpec : ιG → Type) :=
  SchedulerState (adaptiveGEnvSig n Unit Unit Unit Unit GSpec)
    (adaptiveGNodeSig n Unit Unit Unit Unit Unit Unit Unit GSpec)

private def repeatGQuery (g₀ : ιG) : ℕ → ProbOracleComp GSpec Unit
  | 0 => pure ()
  | k + 1 => ProbOracleComp.query g₀ >>= fun _ => repeatGQuery g₀ k

private def repeatGProto (n : ℕ) (g₀ : ιG) (qP : ℕ) :
    UC.AdaptiveGlobalProtocol n Unit Unit Unit Unit Unit GSpec where
  machine _ := ⟨Unit, pure (), fun
    | .inl _, s => pure (some (), s)
    | .inr (), s => (fun _ => ((), s)) <$> repeatGQuery g₀ qP⟩
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

private def maxGCascadeAdv (tA : ℕ) :
    PushComponent (adaptiveGAdvSig n Unit Unit Unit Unit Unit Unit Unit GSpec) :=
  PushComponent.ofPure ℕ 0 fun inp j => match inp, j with
    | ⟨.advQuery, _⟩, _ => (.emit .netQuery (.net ()), tA)
    | ⟨.netReply, _⟩, j + 1 => (.emit .netQuery (.net ()), j)
    | ⟨.netReply, _⟩, 0 => (.emit .advReply (), 0)
    | ⟨.globalReply, _⟩, _ => (.yield, 0)

private def maxGEmitEnv (m : ℕ) : EnvComponent (adaptiveGEnvSig n Unit Unit Unit Unit GSpec) :=
  EnvComponent.ofPure ℕ m fun _ k => match k with
    | k + 1 => (.emit .advQuery (), k) | 0 => (.decide true, 0)

private abbrev WaitingR (g₀ : ιG) (r : ℕ)
    (sP : AdaptiveGProtoState n Unit Unit Unit (UC.AdaptiveRouterState Unit Unit n) GSpec) : Prop :=
  ∃ s', sP = .waitingNet g₀ (fun _ => (fun _ => (.net (), s')) <$> repeatGQuery g₀ r)

private def GStepsLeft (g₀ : ιG) (tA qP N : ℕ) (ts : FuelSched n GSpec) (k j : ℕ)
    (sP : AdaptiveGProtoState n Unit Unit Unit (UC.AdaptiveRouterState Unit Unit n) GSpec) : Prop :=
  let rem := gPushExecFuel k tA qP
  ts.output = none ∧ ts.halted = ∅ ∧ match ts.token with
    | .env _ => (∃ s', sP = .idle s') ∧ N = rem
    | .node .adv ⟨.advQuery, _⟩ => (∃ s', sP = .idle s') ∧ N = rem + gPushBurstFuel tA qP
    | .node .proto ⟨.netQuery, .net ()⟩ =>
        (∃ s', sP = .idle s') ∧ N = rem + (2 * qP + 2) * j + 2 * qP + 2
    | .node .setup ⟨.proto, g⟩ =>
        g = g₀ ∧ ∃ r, WaitingR g₀ r sP ∧ N = rem + (2 * qP + 2) * j + 2 * r + 3
    | .node .proto ⟨.globalReply, ⟨g, _⟩⟩ =>
        g = g₀ ∧ ∃ r, WaitingR g₀ r sP ∧ N = rem + (2 * qP + 2) * j + 2 * r + 2
    | .node .adv ⟨.netReply, _⟩ => (∃ s', sP = .idle s') ∧ N = rem + (2 * qP + 2) * j + 1
    | _ => False

private theorem gStepsLeft_repeat {g₀ : ιG} {tA qP N r k j : ℕ}
    {s' : UC.AdaptiveRouterState Unit Unit n} {ts : FuelSched n GSpec} {o sP'}
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (hN : N + 1 = gPushExecFuel k tA qP + (2 * qP + 2) * j + 2 * r + 2)
    (hs : (o, sP') ∈ (adaptiveGProtoNetAction <$>
      UC.advance ((fun _ => (.net (), s')) <$> repeatGQuery (GSpec := GSpec) g₀ r)).eval.support) :
    GStepsLeft g₀ tA qP N (ts.stepNode (adaptiveGWiring ..) .proto o) k j sP' := by
  cases r with
  | zero =>
    rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hs) with ⟨rfl, rfl⟩
    exact ⟨ho, hh, ⟨s', rfl⟩, by omega⟩
  | succ r =>
    simp only [repeatGQuery, map_bind] at hs
    rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hs) with ⟨rfl, rfl⟩
    exact ⟨ho, hh, rfl, r, ⟨s', rfl⟩, by omega⟩

private noncomputable abbrev fuelSys (mode : UC.CorruptionMode) (G : UC.GlobalSetup GSpec)
    (g₀ : ιG) (κ : ℕ) (C : Finset (Fin n)) (m tA qP : ℕ) :=
  gExecSystem (ucGSetupComp G κ) (adaptiveGProtoComp mode (repeatGProto n g₀ qP) κ C)
    (maxGCascadeAdv tA) (maxGEmitEnv m)

private theorem gStepsLeft_step {mode : UC.CorruptionMode} {G : UC.GlobalSetup GSpec} {g₀ : ιG}
    {κ : ℕ} {C : Finset (Fin n)} {m tA qP N : ℕ} (hN : 1 ≤ N)
    {ts : FuelSched n GSpec} {st : SystemState (fuelSys mode G g₀ κ C m tA qP)} {y}
    (h : GStepsLeft g₀ tA qP (N + 1) ts st.env (st.node .adv) (st.node .proto))
    (hm : y ∈ (step (fuelSys mode G g₀ κ C m tA qP) ts st).eval.support) :
    GStepsLeft g₀ tA qP N y.1 y.2.env (y.2.node .adv) (y.2.node .proto) := by
  obtain ⟨ho, hh, htok⟩ := h
  rcases ht : ts.token with d | ⟨i, inp⟩ <;> rw [ht] at htok
  · supp_cases hm [step, ho, ht] with ⟨⟨o, e'⟩, hs, rfl⟩
    rcases htok with ⟨hp, heq⟩
    rcases hk : st.env with _ | k <;> rw [hk] at hs heq <;>
      rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hs) with ⟨rfl, he'⟩ <;> rw [he']
    · simp only [gPushExecFuel, reactiveGlobalFuel, zero_mul, zero_add] at heq
      omega
    · refine ⟨ho, hh, hp, ?_⟩
      simp only [gPushExecFuel, reactiveGlobalFuel, Nat.succ_mul] at heq ⊢
      omega
  · supp_cases hm [step, ho, ht, hh, Finset.notMem_empty, ↓reduceIte] with ⟨⟨o, s'⟩, hs, rfl⟩
    rcases i with _ | _ | _ <;> rcases inp with ⟨_ | _ | _, msg⟩ <;> dsimp only at htok
    · rcases htok with ⟨rfl, r, hw, heq⟩
      supp_cases hs [fuelSys, gExecSystem, ucGSetupComp] with ⟨⟨v, _⟩, _, hmk⟩
      rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
      exact ⟨ho, hh, rfl, r, hw, Nat.succ.inj heq⟩
    · rcases msg with _ | _ | ⟨⟩ <;> try exact htok.elim
      rcases htok with ⟨⟨s₀, hs₀⟩, heq⟩
      rw [show st.node .proto = .idle s₀ from hs₀] at hs
      simp only [fuelSys, gExecSystem, adaptiveGProtoComp, adaptiveGOpenRouter,
        UC.AdaptiveGlobalProtocol.step, repeatGProto, StateT.run, Functor.map_map,
        Prod.map_apply, id_eq] at hs
      exact gStepsLeft_repeat ho hh heq hs
    · rcases msg with ⟨g, v⟩
      rcases htok with ⟨rfl, r, ⟨s₀, hs₀⟩, heq⟩
      rw [show st.node .proto = _ from hs₀] at hs
      dsimp only [fuelSys, gExecSystem, adaptiveGProtoComp] at hs
      exact gStepsLeft_repeat ho hh heq ((dite_eq_left rfl) ▸ hs)
    · rcases htok with ⟨hp, heq⟩
      obtain ⟨rfl, hs'⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hs)
      rw [hs']
      dsimp only [gPushBurstFuel] at heq
      exact ⟨ho, hh, hp,
        show N = gPushExecFuel st.env tA qP + (2 * qP + 2) * tA + 2 * qP + 2 by nlinarith⟩
    · rcases htok with ⟨hp, heq⟩
      rcases hj : st.node .adv with _ | j <;> rw [hj] at hs heq <;>
        rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hs) with ⟨rfl, hs'⟩ <;> rw [hs']
      exacts [⟨ho, hh, hp, show N = gPushExecFuel st.env tA qP by omega⟩, ⟨ho, hh, hp,
        show N = gPushExecFuel st.env tA qP + (2 * qP + 2) * j + 2 * qP + 2 by nlinarith⟩]

/-- **`gPushExecFuel` is exact for every nonempty setup interface.** Given `g₀ : ιG`, some
deterministic erasing `qP`-query-bounded protocol, `0`-sampling `tA`-cascade-bounded adversary, and
`0`-sampling `m`-emission-bounded environment time out with probability `1` below
`gPushExecFuel m tA qP` and `0` from there on. -/
theorem exists_eval_run_none_eq_ite_gPushExecFuel (mode : UC.CorruptionMode)
    (G : UC.GlobalSetup GSpec) (g₀ : ιG) (C₀ : ℕ → Finset (Fin n)) (κ m tA qP : ℕ) :
    ∃ (P : UC.AdaptiveGlobalProtocol n Unit Unit Unit Unit Unit GSpec)
      (A : PushComponent (adaptiveGAdvSig n Unit Unit Unit Unit Unit Unit Unit GSpec))
      (Z : EnvComponent (adaptiveGEnvSig n Unit Unit Unit Unit GSpec)),
      (P.machine κ).IsExtQueryBounded qP ∧ A.IsBounded 0 ∧
        A.CascadeBounded (gPushAdvCascadeSpec ..) tA ∧ Z.IsBounded 0 ∧ Z.EmitBounded m ∧
        ∀ aux fuel, (run (gExecSystem (ucGSetupComp G κ) (adaptiveGProtoComp mode P κ (C₀ κ)) A Z)
          aux fuel).eval none = if fuel < gPushExecFuel m tA qP then 1 else 0 := by
  have hP : ((repeatGProto (GSpec := GSpec) n g₀ qP).machine κ).IsExtQueryBounded qP := by
    have hr : ∀ r, ProbOracleComp.IsQueryBounded (repeatGQuery (GSpec := GSpec) g₀ r) r :=
      Nat.rec (.pure _ 0) fun _ ih =>
        ((ProbOracleComp.IsQueryBounded.query g₀).bind fun _ => ih).mono (Nat.add_comm 1 _).le
    rintro (_ | ⟨⟩) _
    exacts [.pure _ _, (OracleComp.isCostBounded_map_iff _ _ _).mpr (hr qP)]
  have hA : (maxGCascadeAdv (n := n) (GSpec := GSpec) tA).CascadeBounded
      (gPushAdvCascadeSpec ..) tA :=
    ⟨fun k (j : ℕ) => j ≤ k, fun _ hs => (PMF.mem_support_pure_iff _ _).mp hs ▸ Nat.zero_le tA,
      fun {_ j inp _ _} hj hm => by
        rcases inp with ⟨_ | _ | _, _⟩ <;> cases j <;>
          cases (PMF.mem_support_pure_iff _ _).mp hm <;>
          first | exact le_rfl | exact Nat.zero_le tA | exact ⟨by omega, by omega⟩⟩
  have hZ : (maxGEmitEnv (n := n) (GSpec := GSpec) m).EmitBounded m :=
    ⟨fun k (j : ℕ) => j ≤ k, fun _ hs => (PMF.mem_support_pure_iff _ _).mp hs ▸ le_rfl,
      fun {_ j _ _ _} hj hm => by
        cases j <;> cases (PMF.mem_support_pure_iff _ _).mp hm <;>
          first | trivial | exact ⟨by omega, by omega⟩⟩
  refine ⟨repeatGProto n g₀ qP, maxGCascadeAdv tA, maxGEmitEnv m, hP,
    PushComponent.isBounded_ofPure _ _ _, hA, EnvComponent.isBounded_ofPure _ _ _, hZ,
    fun aux fuel => ?_⟩
  split_ifs with hf
  · refine (PMF.apply_eq_one_iff _ _).mpr (Set.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨PMF.support_nonempty _, fun o ho => ?_⟩)
    rw [eval_run, eval_init_gExecSystem] at ho
    supp_cases ho with ⟨_, ⟨e, he, _, _, p, hp, a, ha, rfl⟩, y, hy, rfl⟩
    cases (PMF.mem_support_pure_iff _ _).mp he
    cases (PMF.mem_support_pure_iff _ _).mp ha
    cases (PMF.mem_support_pure_iff _ _).mp hp
    exact (runFrom_inv (fuelSys mode G g₀ κ (C₀ κ) m tA qP)
      (fun k x => GStepsLeft g₀ tA qP (k + (gPushExecFuel m tA qP - fuel))
        x.1 x.2.env (x.2.node .adv) (x.2.node .proto))
      (fun _ _ _ hx hm => gStepsLeft_step (by omega)
        (by simpa only [Nat.add_right_comm] using hx) hm)
      fuel hy ⟨rfl, rfl, ⟨_, rfl⟩, Nat.add_sub_of_le hf.le⟩).1
  · exact eval_run_gExecSystem_adaptiveG_none_eq_zero mode G _ κ (C₀ κ) _ _ hP hZ hA
      (not_lt.mp hf) aux

end Fuel

/-! ### Active-simulator stateful global-setup non-programmability separation -/

/-- `UC.touchProto touch` makes at most `cond touch 1 0` setup queries per activation. -/
private theorem isExtQueryBounded_touchProto (touch : Bool) (κ : ℕ) :
    ((UC.touchProto touch).machine κ).IsExtQueryBounded (cond touch 1 0) := by
  rintro (_ | _) _ <;> cases touch
  exacts [.pure _ _, (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query ()), .pure _ _, .pure _ _]

/-- Private state of `activeLatchEnv`. -/
inductive ActiveLatchState : Type where
  | start | waitParty | waitAdv | waitGlobal | done
  deriving DecidableEq, Repr

private abbrev LatchQ := UC.AdaptiveNetQ 1 Unit Unit
private abbrev LatchR := UC.AdaptiveNetR Unit Unit Unit
private abbrev LatchSim :=
  PushComponent (adaptiveGAdvSig 1 Unit Unit Unit Unit Unit LatchQ LatchR (UC.netSpec Unit Bool))

/-- Deterministic distinguisher: queries honest party `0`, activates the adversary/simulator (so it
may query `G`, query the protocol, adaptively corrupt party `0`, yield, halt, or loop), then queries
`G` directly and outputs `!b`. -/
@[expose] def activeLatchEnv :
    EnvComponent (adaptiveGEnvSig 1 Unit Unit (UC.AdaptiveNetQ 1 Unit Unit)
      (UC.AdaptiveNetR Unit Unit Unit) (UC.netSpec Unit Bool)) :=
  EnvComponent.ofPure ActiveLatchState .start fun
    | .start _, .start => (.emit .partyQuery (.party 0 ()), .waitParty)
    | .deliver ⟨.partyReply, .party (some ())⟩, .waitParty => (.emit .advQuery (.net ()), .waitAdv)
    | .deliver ⟨.advReply, _⟩, .waitAdv | .resume, .waitAdv => (.emit .globalQuery (), .waitGlobal)
    | .deliver ⟨.globalReply, ⟨(), b⟩⟩, .waitGlobal => (.decide (!b), .done)
    | _, _ => (.decide false, .done)

/-- `activeLatchEnv` makes zero sampling calls. -/
theorem isBounded_activeLatchEnv : activeLatchEnv.IsBounded 0 :=
  EnvComponent.isBounded_ofPure _ _ _

/-- `activeLatchEnv` emits at most `3` messages per run. -/
theorem emitBounded_activeLatchEnv : activeLatchEnv.EmitBounded 3 := by
  let Inv : ℕ → ActiveLatchState → Prop
    | k, .start => k = 3 | k, .waitParty => k = 2 | k, .waitAdv => k = 1
    | k, .waitGlobal => k = 0 | _, .done => True
  refine ⟨Inv, fun _ h => by
      supp_cases h [activeLatchEnv, EnvComponent.ofPure]
      rfl, fun {_ s d _ _} hI hm => ?_⟩
  rcases d with _ | ⟨_ | _ | _, m⟩ | _ <;> cases s <;> (try rcases m with (_ | _) | _) <;>
    supp_cases hm [activeLatchEnv, EnvComponent.ofPure] <;> dsimp only [Inv] at hI ⊢ <;> omega

private noncomputable abbrev latchIdealSys (mode : UC.CorruptionMode) (κ : ℕ) (S : LatchSim) :=
  gExecSystem (ucGSetupComp (UC.flagSetup true) κ)
    (adaptiveGProtoComp mode (UC.touchProto true) κ ∅) S activeLatchEnv

private def LatchInv (mode : UC.CorruptionMode) (κ : ℕ) (S : LatchSim)
    (x : SysCfg (latchIdealSys mode κ S)) : Prop :=
  x.2.node .setup = true ∧ x.1.output ≠ some true ∧
    x.1.token ≠ .env (.deliver ⟨.globalReply, ⟨(), false⟩⟩)

private theorem latchInv_step {mode : UC.CorruptionMode} {κ : ℕ} {S : LatchSim} {x y}
    (hx : LatchInv mode κ S x)
    (hy : y ∈ (step (latchIdealSys mode κ S) x.1 x.2).eval.support) : LatchInv mode κ S y := by
  rcases x with ⟨ts, st⟩
  rcases hx with ⟨hsG, hout, htok⟩
  cases ho : ts.output with
  | some _ =>
    rcases (PMF.mem_support_pure_iff _ _).mp (by simpa [step, ho] using hy) with rfl
    exact ⟨hsG, hout, htok⟩
  | none =>
    cases ht : ts.token with
    | env d =>
      supp_cases hy [step, ho, ht] with ⟨⟨out, e'⟩, hh, rfl⟩
      rcases out with ⟨p, _⟩ | (_ | _)
      · cases p <;> exact ⟨hsG, by simp [ho], nofun⟩
      · exact ⟨hsG, nofun, htok⟩
      · have h := (PMF.mem_support_pure_iff _ _).mp hh
        rcases d with _ | ⟨_ | _ | _, m⟩ | _
        · cases he : st.env <;> rw [he] at h <;> cases h
        · rcases m with (_ | ⟨⟩) | _ <;> cases he : st.env <;> rw [he] at h <;> cases h
        · cases he : st.env <;> rw [he] at h <;> cases h
        · rcases m with ⟨⟨⟩, b⟩
          change Bool at b
          cases he : st.env <;> rw [he] at h <;> cases b <;>
            first | exact (htok ht).elim | cases h
        · cases he : st.env <;> rw [he] at h <;> cases h
    | node i inp =>
      by_cases hhal : i ∈ ts.halted
      · rcases (PMF.mem_support_pure_iff _ _).mp (by simpa [step, ho, ht, hhal] using hy) with rfl
        exact ⟨hsG, nofun, nofun⟩
      · supp_cases hy [step, ho, ht, hhal, ↓reduceIte] with ⟨⟨out, s'⟩, hh, rfl⟩
        cases i with
        | setup =>
          rcases inp with ⟨cl, ⟨⟩⟩
          rw [show st.node .setup = true from hsG] at hh
          rcases Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hh) with ⟨rfl, rfl⟩
          exact ⟨rfl, by simp [ho], fun h => by cases cl <;> cases h⟩
        | proto | adv =>
          exact ⟨hsG, by cases out <;> simp [ho],
            fun h => by rcases out with ⟨_ | _ | _, _⟩ | _ | _ <;> cases h⟩

/-- **Active-simulator stateful non-programmability separation (advantage `1`).** After party `0`
runs, even an arbitrary unbounded native `PushComponent` simulator `S` cannot clear the latch or
spoof `Z`'s direct setup reply. Holds for every `mode`, every `fuel₁ ≥ 9`, and every `fuel₂ : ℕ`. -/
theorem advantage_gExecSystem_latch_active_eq_one (mode : UC.CorruptionMode) (κ : ℕ)
    (z : List Bool) {fuel₁ : ℕ} (hf₁ : 9 ≤ fuel₁) (fuel₂ : ℕ)
    (S : PushComponent (adaptiveGAdvSig 1 Unit Unit Unit Unit Unit
      (UC.AdaptiveNetQ 1 Unit Unit) (UC.AdaptiveNetR Unit Unit Unit) (UC.netSpec Unit Bool))) :
    Game.advantage
      (exec (gExecSystem (ucGSetupComp (UC.flagSetup true) κ)
        (adaptiveGProtoComp mode (UC.touchProto false) κ ∅)
        (gDummyAdvComp _ _ _ _) activeLatchEnv) z fuel₁).eval
      (exec (gExecSystem (ucGSetupComp (UC.flagSetup true) κ)
        (adaptiveGProtoComp mode (UC.touchProto true) κ ∅)
        S activeLatchEnv) z fuel₂).eval = 1 := by
  have hreal : (exec (gExecSystem (ucGSetupComp (UC.flagSetup true) κ)
      (adaptiveGProtoComp mode (UC.touchProto false) κ ∅)
      (gDummyAdvComp _ _ _ _) activeLatchEnv) z fuel₁).eval = PMF.pure true := by
    obtain ⟨f, rfl⟩ : ∃ f, fuel₁ = f + 9 := ⟨fuel₁ - 9, by omega⟩
    exact eval_exec_gExec_pure (v := some true) rfl rfl rfl rfl <|
      runFrom_out_env rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
      runFrom_out_env rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
      runFrom_out_node rfl rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
      runFrom_out_env rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
      runFrom_out_env rfl rfl rfl <| runFrom_out_done rfl
  have hideal : (exec (gExecSystem (ucGSetupComp (UC.flagSetup true) κ)
      (adaptiveGProtoComp mode (UC.touchProto true) κ ∅)
      S activeLatchEnv) z fuel₂).eval = PMF.pure false := by
    rw [eval_exec, eval_run, eval_init_gExecSystem]
    simp only [activeLatchEnv, EnvComponent.ofPure, ucGSetupComp, UC.flagSetup,
      adaptiveGProtoComp, adaptiveGOpenRouter, UC.touchProto, pmf_norm, Function.comp_def]
    drop_uniform with sS
    rcases fuel₂ with _ | _ | _ | f
    · simp [runFrom_zero, SchedulerState.initial]
    · rw [runFrom_succ_env_of_pure _ 0 rfl rfl rfl, runFrom_zero]
      simp [SchedulerState.initial]
    · rw [runFrom_succ_env_of_pure _ 1 rfl rfl rfl,
        runFrom_succ_node_of_pure _ 0 rfl rfl (Finset.notMem_empty _) rfl, runFrom_zero]
      simp [SchedulerState.initial]
    · rw [runFrom_succ_env_of_pure _ (f + 2) rfl rfl rfl,
        runFrom_succ_node_of_pure _ (f + 1) rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ f rfl rfl (Finset.notMem_empty _) rfl]
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun x hx => ?_).trans
        (PMF.bind_const _ _)
      obtain ⟨_, hout, _⟩ := runFrom_inv (latchIdealSys mode κ S) (fun _ => LatchInv mode κ S)
        (fun _ _ _ => latchInv_step) f hx ⟨rfl, nofun, nofun⟩
      rcases ho : x.1.output with _ | (_ | _) <;> first | exact (hout ho).elim | simp [ho]
  rw [hreal, hideal, Game.advantage_pure_true_left, Game.failProbability]
  simp

/-- `UC.touchProto false` does not push-emulate `UC.touchProto true` over the shared
`UC.flagSetup true` at `C₀ = fun _ => ∅`, for any `mode` and fuel schedules `q₁, q₂`. -/
theorem not_pushGEmulates_adaptiveLatch_empty (mode : UC.CorruptionMode) (q₁ q₂ : ℕ → ℕ) :
    ¬ PushGEmulates (ucGSetupComp (UC.flagSetup true))
      (adaptiveGPushProtocol mode (UC.touchProto false) fun _ => ∅)
      (adaptiveGPushProtocol mode (UC.touchProto true) fun _ => ∅) q₁ q₂ := by
  intro h
  obtain ⟨S, pS, _, hadv⟩ := h.pushGEmulatesDummy
  obtain ⟨ν, hν, hb⟩ := hadv (Polynomial.C 3)
  have hZ : GPushEnvironment.PolyBounded (fun _ => activeLatchEnv) (Polynomial.C 3) := fun _ => by
    rw [Polynomial.eval_C]
    exact ⟨isBounded_activeLatchEnv.mono (Nat.zero_le 3), emitBounded_activeLatchEnv⟩
  refine Cslib.Crypto.not_negligible_const (c := (1 : ℝ≥0)) one_ne_zero
    (negligible_of_le hν fun κ => ?_)
  let F := max 9 (max (gPushExecFuel 3 0 (q₁ κ)) (gPushExecFuel 3 (pS.eval κ) (q₂ κ)))
  exact (advantage_gExecSystem_latch_active_eq_one mode κ [] (le_max_left 9 _) F (S κ)).ge.trans
    (hb _ hZ κ [] F
      (by simpa only [Polynomial.eval_C] using (le_max_left _ _).trans (le_max_right 9 _))
      (by simpa only [Polynomial.eval_C] using (le_max_right _ _).trans (le_max_right 9 _)))

/-- **Local-setup contrast.** With private copies of `UC.flagSetup true`, `UC.touchProto false`
push-emulates `UC.touchProto true` for every `mode` and `C₀`. -/
theorem pushEmulates_adaptiveLatch_close (mode : UC.CorruptionMode) (C₀ : ℕ → Finset (Fin 1)) :
    PushEmulates
      (adaptivePushProtocol mode ((UC.touchProto false).close (UC.flagSetup true)) C₀)
      (adaptivePushProtocol mode ((UC.touchProto true).close (UC.flagSetup true)) C₀) :=
  by
  have hd : UC.AdaptiveEmulatesDummyWithin mode
      ((UC.touchProto false).close (UC.flagSetup true))
      ((UC.touchProto true).close (UC.flagSetup true)) 1 (fun _ _ => 0) :=
    fun C => ⟨UC.adaptiveDummyAdversary C Unit Unit,
      UC.adaptiveDummyAdversary_polyBounded C Unit Unit, fun Z _ _ κ z => by
        rw [UC.adaptiveAdvantage, UC.adaptiveExec_dummyAdversary, UC.adaptiveExec_dummyAdversary]
        have heq := UC.Machine.eval_run_map_state
          (UC.adaptiveRouter mode ((UC.touchProto false).close (UC.flagSetup true))
            κ (C κ))
          (UC.adaptiveRouter mode ((UC.touchProto true).close (UC.flagSetup true))
            κ (C κ)) (fun s => { s with inner := ((), false) })
          (by simp [UC.adaptiveRouter, UC.AdaptiveProtocol.applyInitialCorruptions,
            UC.AdaptiveGlobalProtocol.close, UC.Machine.comp, UC.touchProto,
            UC.flagSetup, List.finRange_succ, PMF.pure_map])
          (fun q s => by
            rcases q with (⟨i, ⟨⟩⟩ | _) | (⟨i, ⟨⟩⟩ | i | ⟨⟩) <;> try rfl
            all_goals cases mode <;> by_cases hi : i ∈ s.corrupted <;>
              simp only [UC.adaptiveRouter, UC.AdaptiveGlobalProtocol.close, UC.Machine.comp,
                UC.AdaptiveProtocol.recordSnapshot, UC.AdaptiveProtocol.corruptionReport,
                UC.touchProto, UC.flagSetup, StateT.run, hi, ↓reduceIte] <;> rfl)
          (Z κ z)
        rw [heq, Game.advantage_self]⟩
  exact (pushEmulatesWithin_of_adaptiveEmulatesWithin hd.emulatesWithin C₀).pushEmulates
    fun _ _ => negligible_zero

/-- **Single-schedule contrast.** Over the shared `UC.flagSetup true`, at `C₀ = fun _ => {0}`,
`UC.touchProto false` *does* push-emulate `UC.touchProto true` (even though `C₀ = fun _ => ∅`
fails). -/
theorem pushGEmulates_adaptiveLatch_corrupt (mode : UC.CorruptionMode) :
    PushGEmulates (ucGSetupComp (UC.flagSetup true))
      (adaptiveGPushProtocol mode (UC.touchProto false) fun _ => {0})
      (adaptiveGPushProtocol mode (UC.touchProto true) fun _ => {0})
      (fun _ => 0) (fun _ => 1) := by
  have h0 : ∀ κ, ((UC.touchProto false).machine κ).IsExtQueryBounded 0 :=
    isExtQueryBounded_touchProto false
  have h1 : ∀ κ, ((UC.touchProto true).machine κ).IsExtQueryBounded 1 :=
    isExtQueryBounded_touchProto true
  rw [pushGEmulates_adaptiveG_iff_dummy h0 h1 (fun _ => {0})]
  let S₀ : UC.AdaptiveGlobalAdversary 1 Unit Unit Unit Unit Unit LatchQ (Option LatchR)
      (UC.netSpec Unit Bool) := ⟨fun _ => {0}, fun _ => ⟨Unit, pure (), fun q _ =>
    pure (some (match q with
      | .party _ _ => .party (some ()) | .corrupt _ => .corrupt (some ⟨(), none⟩)
      | .net _ => .net ()), ())⟩⟩
  have hS₀ : S₀.PolyBounded 0 := fun _ => ⟨.pure _ _, fun _ _ => .pure _ _⟩
  have hS := pullToPushGAdv_polyBounded hS₀
  refine ⟨pullToPushGAdv S₀ (0 : Polynomial ℕ).eval, 0, hS,
    fun pZ => ⟨0, negligible_zero, fun Z hZ κ aux fuel hf₁ hf₂ => ?_⟩⟩
  rw [gPushAdvantage,
    eval_gPushExec_eq_adaptiveGExec mode _ _ κ id id _ Z _ pZ.eval (fun _ => 0) aux (h0 κ)
      (hZ κ).2 (cascadeBounded_gDummyAdvComp ..) (fun _ _ => rfl) hf₁,
    eval_gPushExec_eq_adaptiveGExec mode _ _ κ id id _ Z _ pZ.eval (0 : Polynomial ℕ).eval aux
      (h1 κ) (hZ κ).2 (hS κ).2 (fun _ _ => rfl) hf₂,
    eval_adaptiveGExec_pushToPullGAdv_pullToPushGAdv mode _ _ S₀ (hS₀ κ) rfl]
  let D := gDummyAdvComp LatchQ LatchR Unit (Sigma (UC.netSpec Unit Bool))
  let B₁ := pushToPullGAdv (fun _ => D) (fun _ => {0}) (fun _ => 0) id
  have hB₁ (aq : LatchQ) : ((B₁.machine κ).handle aq).run ⟨(), false⟩ =
      ProbOracleComp.query (Sum.inl aq) >>= fun r => pure (some r, ⟨(), false⟩) :=
    Eq.trans (pushToPullGAdvLoop.eq_1 D id 1 ⟨.advQuery, aq⟩ ⟨(), false⟩)
      (bind_congr fun r => pushToPullGAdvLoop.eq_1 D id 0 ⟨.netReply, r⟩ ⟨(), false⟩)
  let R₁ := UC.adaptiveGRouter mode (UC.flagSetup true) (UC.touchProto false) κ {0}
  let M₁ := (UC.adaptiveGLift B₁ κ).comp R₁
  let M₂ := (UC.adaptiveGLift S₀ κ).comp
    (UC.adaptiveGRouter mode (UC.flagSetup true) (UC.touchProto true) κ {0})
  have hrun : ∀ (prog : ProbOracleComp (UC.adaptiveGSpec 1 Unit Unit LatchQ (Option LatchR)
      (UC.netSpec Unit Bool)) Bool) (b : Bool) (tr : Fin 1 → List Unit),
      Prod.fst <$> M₁.runFrom prog (⟨(), false⟩, ⟨((), b), {0}, tr⟩) =
        Prod.fst <$> M₂.runFrom prog ((), ⟨((), b), {0}, fun _ => [()]⟩) := by
    intro prog
    induction prog using OracleComp.induction with
    | pure _ => exact fun _ _ => rfl
    | query_bind u cont ih =>
      intro b tr
      rcases u with k | q
      · refine Eq.trans (congrArg (Prod.fst <$> ·) (UC.machine_runFrom_sample M₁ k cont _))
          (Eq.trans ?_ (congrArg (Prod.fst <$> ·) (UC.machine_runFrom_sample M₂ k cont _)).symm)
        exact (map_bind ..).trans ((bind_congr fun a => ih a b tr).trans (map_bind ..).symm)
      · refine Eq.trans (congrArg (Prod.fst <$> ·) (UC.Machine.runFrom_call_bind M₁ q cont _))
          (Eq.trans ?_ (congrArg (Prod.fst <$> ·) (UC.Machine.runFrom_call_bind M₂ q cont _)).symm)
        rcases q with (⟨i, ⟨⟩⟩ | _) | (aq | ⟨⟩)
        · fin_cases i
          exact ih _ b tr
        · exact ih _ b tr
        · refine Eq.trans (congrArg (fun p => Prod.fst <$> ((Equiv.prodAssoc _ _ _ <$>
              R₁.runFrom (UC.Machine.liftRightProgram _ p) ⟨((), b), {0}, tr⟩) >>=
              fun y => M₁.runFrom (cont y.1) y.2)) (hB₁ aq)) ?_
          rcases aq with ⟨i, ⟨⟩⟩ | i | _ <;> (try fin_cases i) <;> cases mode <;>
            first | exact ih _ b tr | exact ih _ b (fun j => tr j ++ [()])
        · exact ih _ true tr
  exact (congrArg (Game.advantage · _) (congrArg (fun p => (UC.Machine.closeProgram p).eval)
    (hrun _ false fun _ => [()]))).trans_le (Game.advantage_self _).le

/-! ### Closed inline non-vacuity and boundary witnesses -/

section Witnesses

private def callBothHybrid (SO : Type) :
    UC.AdaptiveGlobalHybridProtocol 1 Unit Bool Unit Unit Unit SO Unit (UC.netSpec Unit Bool) where
  machine _ := ⟨Unit, pure (), fun
    | .inl (i, ()), s => do
        let _ ← ProbOracleComp.query
          (spec := UC.partySpec 1 (Unit ⊕ Unit) (SO ⊕ Sigma (UC.netSpec Unit Bool))) (i, .inl ())
        let r ← ProbOracleComp.query
          (spec := UC.partySpec 1 (Unit ⊕ Unit) (SO ⊕ Sigma (UC.netSpec Unit Bool))) (i, .inr ())
        return (match r with | some (.inr ⟨(), b⟩) => some b | _ => none, s)
    | .inr (), s => pure ((), s)⟩
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

private theorem callBothHybrid_polyBounded (SO : Type) : (callBothHybrid SO).PolyBounded 2 :=
  fun κ => ⟨.pure _ _, fun q _ => by
    rcases q with ⟨_, ⟨⟩⟩ | ⟨⟩
    · refine OracleComp.IsCostBounded.mono ?_ (by simp : 1 + (1 + 0) ≤ (2 : Polynomial ℕ).eval κ)
      exact (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ _⟩

private def readLatchProto {NR : Type} (r : NR) :
    UC.AdaptiveGlobalProtocol 1 Unit Bool Unit NR Unit (UC.netSpec Unit Bool) where
  machine _ := ⟨Unit, pure (), fun
    | .inl _, s => (fun b => (some b, s)) <$>
        ProbOracleComp.query (spec := UC.netSpec Unit Bool) ()
    | .inr (), s => pure (r, s)⟩
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

private theorem readLatchProto_ext {NR : Type} (r : NR) (κ : ℕ) :
    ((readLatchProto r).machine κ).IsExtQueryBounded 1 := by
  rintro (_ | ⟨⟩) _
  exacts [(OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query ()),
    .pure _ _]

private def tagLatchReply : UC.AdaptiveNetR Bool Unit Unit → UC.AdaptiveNetR Bool Bool Unit
  | .party o => .party o | .corrupt c => .corrupt c | .net () => .net true

open UC in
/-- Witness 1: all-schedule composition over `UC.flagSetup true` with distinct subroutine network
reply types (`Bool` vs. `Unit`) and a hybrid calling both the subroutine and `G`. -/
private example (C₀ : ℕ → Finset (Fin 1)) :
    PushGEmulates (ucGSetupComp (flagSetup true))
      (adaptiveGPushProtocol .adaptive
        (adaptiveGCompose (callBothHybrid Bool) (readLatchProto true)) C₀)
      (adaptiveGPushProtocol .adaptive
        (adaptiveGCompose (callBothHybrid Bool) (readLatchProto ())) C₀)
      (fun κ => adaptiveGComposeQueryBound ((2 : Polynomial ℕ).eval κ) 1)
      (fun κ => adaptiveGComposeQueryBound ((2 : Polynomial ℕ).eval κ) 1) := by
  let S (C : ℕ → Finset (Fin 1)) : AdaptiveGlobalAdversary 1 Unit Bool Unit Unit Unit
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Bool Bool Unit) (netSpec Unit Bool) :=
    ⟨C, fun _ => ⟨Unit, pure (), fun q s =>
      (fun r => (tagLatchReply r, s)) <$> ProbOracleComp.query (Sum.inl q)⟩⟩
  have hd : AdaptiveGEmulatesDummyWithin .adaptive (flagSetup true)
      (readLatchProto true) (readLatchProto ()) 1 (fun _ _ => 0) := fun C =>
    ⟨S C, fun _ => ⟨.pure _ _, fun _ _ =>
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono (by simp)⟩,
      fun Z _ _ κ z => by
        rw [adaptiveGAdvantage, adaptiveGExec_dummyAdversary, adaptiveGExec,
          Machine.eval_run_map_state _ ((adaptiveGLift (S C) κ).comp
            (adaptiveGRouter .adaptive (flagSetup true) (readLatchProto ()) κ (C κ)))
            Prod.snd (by simp [Machine.comp, adaptiveGLift, Machine.liftRight, passRight,
              adaptiveGRouter, adaptiveRouter, AdaptiveProtocol.applyInitialCorruptions,
              AdaptiveGlobalProtocol.close, readLatchProto, flagSetup, S,
              List.finRange_succ, PMF.pure_map]) (fun q ⟨⟨⟩, rs⟩ => by
              rcases q with (⟨i, ⟨⟩⟩ | _) | ((⟨i, ⟨⟩⟩ | i | ⟨⟩) | ⟨⟩) <;> try rfl
              all_goals by_cases hi : i ∈ rs.corrupted <;>
                uc_norm [Machine.comp, adaptiveGLift, Machine.liftRight, passRight, adaptiveGRouter,
                  adaptiveRouter, AdaptiveGlobalProtocol.close, readLatchProto, flagSetup,
                  S, tagLatchReply, StateT.run, StateT.lift, Prod.map_apply, hi, ↓reduceIte,
                  Equiv.prodAssoc_apply]) (Z κ z), Game.advantage_self]⟩
  exact ((pushGEmulatesWithin_of_adaptiveGEmulatesWithin (readLatchProto_ext true)
    (readLatchProto_ext ()) hd.emulatesWithin C₀).composeAdaptiveG (.of_erasing rfl)
    (.of_erasing rfl) (.of_erasing rfl) (callBothHybrid_polyBounded Bool)
    (readLatchProto_ext true) (readLatchProto_ext ())).pushGEmulates fun _ _ => negligible_zero

/-- Witness 2: strictly single-schedule composition at `C₀ = fun _ => {0}` over `UC.flagSetup true`,
while all-schedule `UC.AdaptiveGEmulates` is false. -/
private example :
    ¬ UC.AdaptiveGEmulates .adaptive (UC.flagSetup true)
        (UC.touchProto false) (UC.touchProto true) ∧
      PushGEmulates (ucGSetupComp (UC.flagSetup true))
        (adaptiveGPushProtocol .adaptive
          (UC.adaptiveGCompose (callBothHybrid Unit) (UC.touchProto false)) fun _ => {0})
        (adaptiveGPushProtocol .adaptive
          (UC.adaptiveGCompose (callBothHybrid Unit) (UC.touchProto true)) fun _ => {0})
        (fun κ => adaptiveGComposeQueryBound ((2 : Polynomial ℕ).eval κ) 0)
        (fun κ => adaptiveGComposeQueryBound ((2 : Polynomial ℕ).eval κ) 1) := by
  have h0 : ∀ κ, ((UC.touchProto false).machine κ).IsExtQueryBounded 0 :=
    isExtQueryBounded_touchProto false
  have h1 : ∀ κ, ((UC.touchProto true).machine κ).IsExtQueryBounded 1 :=
    isExtQueryBounded_touchProto true
  exact ⟨fun h => not_pushGEmulates_adaptiveLatch_empty .adaptive _ _
      (pushGEmulates_of_adaptiveGEmulates h0 h1 h fun _ => ∅),
    (pushGEmulates_adaptiveLatch_corrupt .adaptive).composeAdaptiveG (.of_erasing rfl)
      (.of_erasing rfl) (.of_erasing rfl) (callBothHybrid_polyBounded Unit) h0 h1⟩

/-- Witness 3: at `gPushExecFuel 1 0 1 = 7`, `fuel = 6` truncates `UC.touchProto true`
(advantage `1`), while `fuel = 7` lets both protocols finish with `true` (advantage `0`). -/
private example (mode : UC.CorruptionMode) :
    let Z : GPushEnvironment (UC.AdaptivePartyQ 1 Unit) (AdaptivePartyR 1 Unit) LatchQ LatchR
        Unit (Sigma (UC.netSpec Unit Bool)) := fun _ => EnvComponent.stateless fun
      | .start _ => .emit .advQuery (.party 0 ())
      | .deliver ⟨.advReply, .party (some ())⟩ => .decide true
      | _ => .decide false
    let D := gPushDummyAdversary LatchQ LatchR Unit (Sigma (UC.netSpec Unit Bool))
    let G := ucGSetupComp (UC.flagSetup false)
    let P := adaptiveGPushProtocol mode (UC.touchProto false) fun _ => {0}
    let Q := adaptiveGPushProtocol mode (UC.touchProto true) fun _ => {0}
    gPushExecFuel 1 0 1 = 7 ∧
      gPushAdvantage G P Q D D Z 0 [] 6 = 1 ∧ gPushAdvantage G P Q D D Z 0 [] 7 = 0 := by
  intro Z D G P Q
  have hP (f : ℕ) : (gPushExec G P D Z 0 [] (f + 5)).eval = PMF.pure true :=
    eval_exec_gExec_pure (v := some true) rfl rfl rfl rfl <|
      runFrom_out_env rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
      runFrom_out_node rfl rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
      runFrom_out_env rfl rfl rfl <| runFrom_out_done rfl
  have hQ6 : (gPushExec G Q D Z 0 [] 6).eval = PMF.pure false :=
    eval_exec_gExec_pure (v := none) rfl rfl rfl rfl <|
      runFrom_out_env rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
      runFrom_out_node rfl rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
      runFrom_out_node rfl rfl rfl (dite_eq_left rfl) <|
      runFrom_out_node rfl rfl rfl rfl <| by simp [runFrom_zero, SchedulerState.initial]
  have hQ7 : (gPushExec G Q D Z 0 [] 7).eval = PMF.pure true :=
    eval_exec_gExec_pure (v := some true) rfl rfl rfl rfl <|
      runFrom_out_env rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
      runFrom_out_node rfl rfl rfl rfl <| runFrom_out_node rfl rfl rfl rfl <|
      runFrom_out_node rfl rfl rfl (dite_eq_left rfl) <|
      runFrom_out_node rfl rfl rfl rfl <|
      runFrom_out_env rfl rfl rfl <| runFrom_out_done rfl
  refine ⟨rfl, ?_, by rw [gPushAdvantage, hP 2, hQ7, Game.advantage_self]⟩
  rw [gPushAdvantage, hP 1, hQ6, Game.advantage_pure_true_left, Game.failProbability]
  simp

end Witnesses

end Cslib.Crypto.Protocols.UC.TypedPush
