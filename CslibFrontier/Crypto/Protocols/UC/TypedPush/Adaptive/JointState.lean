/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveJointState.Defs
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Compose
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.AdaptiveCompositionConcrete
import CslibFrontier.Crypto.Protocols.UC.AdaptiveJointState
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Emulation
import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Dummy
import CslibFrontier.Tactic.SuppCases

/-!
# Adaptive Joint-State UC Composition in the Push Runtime

An adaptive hybrid `ρ` calls `m` independent sessions of an ideal functionality `F`. If one protocol
`ρHat` push-emulates all sessions at once, that is, the multi-session extension
`UC.AdaptiveIdealFunctionality.multiSession` of `F`, then `ρ` calling `ρHat` push-emulates `ρ`
calling the `m` independent sessions, at the same initial corruption schedule `C₀`. The sessions of
`ρHat` may share state. The error does not grow with `m`, and one `.corrupt i` query corrupts party
`i` in `ρ` and in every session. Hypotheses and conclusions quantify over all native push
adversaries and environments, including ones that yield or halt.

There are two steps. Single-subroutine composition
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/Compose.lean`) replaces the multi-session
functionality, which starts sessions on first use, by `ρHat`. Then an exact equality of executions
passes from sessions started on first use to `m` sessions started in advance. The equality renames
the network calls of the native adversary by `UC.adaptiveDemuxNetQ`, which costs no sampling call,
no reply round, and no fuel.

## Model and scope

All results are original library infrastructure (no cited theorem) in the statistical,
unbounded-local-computation, call-bounded, single-token push runtime and the snapshot
adaptive-corruption model of `UC.Adaptive`. The numbers `n` of parties and `m` of sessions are
fixed, and `ViewStableOnCorrupt` is required of `ρ` and `ρHat` (vacuous for `.erasing` protocols).
The routed protocol is one push component, so its subroutine calls are not separate activations.
The equalities hold from fuel `pushExecFuel` on; nothing is claimed for smaller fuel. This is not
the PPT ITM theorem of [CanettiRabin2003], and [Canetti2020] §7.1.1 write-once storage is not
modelled. Strict-PPT statements for embedded pull participants are in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/JointState/ExecCut.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.mapPushNet`: the native push adversary with its network calls
  renamed.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_execSystem_composeAdaptive_toJoint_multiSession`,
  `eval_run_execSystem_composeMultiAdaptive_toJoint`: sessions started on first use and sessions
  started in advance give the same output law against native participants.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushEmulatesWithin_composeMultiAdaptive_iff`,
  `pushEmulates_composeMultiAdaptive_iff`: emulating one of the two compositions is emulating the
  other, with the same simulator budget and error.
* `Cslib.Crypto.Protocols.UC.TypedPush.PushEmulatesWithin.composeAdaptive_toJoint`,
  `PushEmulates.composeAdaptive_toJoint`, `PushEmulates.composeAdaptive_toJoint_trans`: concrete,
  asymptotic, and transitive joint-state composition.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], §3 and
  Theorem 1, as background only.
* [R. Canetti, *Universally Composable Security*][Canetti2020], §7.1 (adaptive corruption), as
  background only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped NNReal

/-! ### Renaming the network calls of a native push adversary -/

section MapNet

variable {AIn AOut N₁ N₂ NOut : Type}

/-- Rename the network calls of a push outcome along `f`, keeping replies, yields, and halts. -/
@[expose] def mapPushNetOutcome (f : N₁ → N₂) :
    PushOutcome (pushAdvSig AIn AOut N₁ NOut) → PushOutcome (pushAdvSig AIn AOut N₂ NOut)
  | .emit .advReply r => .emit .advReply r
  | .emit .netQuery q => .emit .netQuery (f q)
  | .yield => .yield
  | .halt => .halt

/-- The native push adversary that runs `A` and renames its network calls along `f`. State,
randomness, network replies, and the interface to the environment are unchanged. -/
@[expose] def mapPushNet (f : N₁ → N₂) (A : PushAdversary AIn AOut N₁ NOut) :
    PushAdversary AIn AOut N₂ NOut := fun κ =>
  { State := (A κ).State
    init := (A κ).init
    handle := fun inp s => Prod.map (mapPushNetOutcome f) id <$> (A κ).handle inp s }

/-- Renaming along `g` and then along a left inverse of `g` gives back the adversary. -/
theorem mapPushNet_left_inv {f : N₂ → N₁} {g : N₁ → N₂} (h : Function.LeftInverse f g)
    (A : PushAdversary AIn AOut N₁ NOut) : mapPushNet f (mapPushNet g A) = A := by
  have ho (o : PushOutcome (pushAdvSig AIn AOut N₁ NOut)) :
      mapPushNetOutcome f (mapPushNetOutcome g o) = o := by
    rcases o with (_ | q) | _ | _ <;> simp only [mapPushNetOutcome, h _]
  funext κ
  refine congrArg (PushComponent.mk _ _) (funext fun inp => funext fun s => ?_)
  refine (Functor.map_map _ _ _).trans ((congrArg (· <$> _) (funext fun y => ?_)).trans (id_map _))
  exact Prod.ext (ho y.1) rfl

/-- Renaming network calls keeps the cascade budget. -/
theorem cascadeBounded_mapPushNet (f : N₁ → N₂) {A : PushAdversary AIn AOut N₁ NOut} {κ t : ℕ}
    (h : (A κ).CascadeBounded (pushAdvCascadeSpec ..) t) :
    (mapPushNet f A κ).CascadeBounded (pushAdvCascadeSpec ..) t := by
  obtain ⟨Inv, hi, hs⟩ := h
  refine ⟨Inv, hi, fun {k s inp o s'} hk hm => ?_⟩
  supp_cases hm [mapPushNet] with ⟨⟨o, _⟩, hm, heq⟩
  cases heq
  have := hs hk hm
  rcases inp with ⟨_ | _, _⟩ <;> rcases o with (_ | _) | _ | _ <;> exact this

/-- Renaming network calls keeps the polynomial budget. -/
theorem PushAdversary.PolyBounded.mapPushNet (f : N₁ → N₂) {A : PushAdversary AIn AOut N₁ NOut}
    {p : Polynomial ℕ} (h : A.PolyBounded p) : (mapPushNet f A).PolyBounded p := fun κ =>
  ⟨⟨(h κ).1.1, fun inp s => (OracleComp.isCostBounded_map_iff _ _ _).mpr ((h κ).1.2 inp s)⟩,
    cascadeBounded_mapPushNet f (h κ).2⟩

end MapNet

section PullView

variable {n : ℕ} {In Out NetQ₁ NetQ₂ NetR View AIn AOut R : Type}

private theorem pushToPullAdvLoop_mapPushNet
    (f : UC.AdaptiveNetQ n In NetQ₁ → UC.AdaptiveNetQ n In NetQ₂)
    (A : PushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ₁) (UC.AdaptiveNetR Out NetR View))
    (out : Option AOut → R) (κ : ℕ) : ∀ j inp s,
      pushToPullAdvLoop (mapPushNet f A κ) out j inp s =
        ProbOracleComp.simulate (fun q => ProbOracleComp.query (f q))
          (pushToPullAdvLoop (A κ) out j inp s) := by
  have hstep : ∀ inp s next₁ next₂, (∀ q s', next₂ (f q) s' = ProbOracleComp.simulate
        (fun q => ProbOracleComp.query (f q)) (next₁ q s')) →
      pushToPullAdvStep (mapPushNet f A κ) out inp s next₂ =
        ProbOracleComp.simulate (fun q => ProbOracleComp.query (f q))
          (pushToPullAdvStep (A κ) out inp s next₁) := by
    intro inp s next₁ next₂ h
    simp only [pushToPullAdvStep]
    split_ifs
    · rfl
    · refine (congrArg (· >>= _) (ProbOracleComp.sample_map _ _)).trans ((bind_map_left _ _ _).trans
        (Eq.trans (bind_congr fun ⟨o, s'⟩ => ?_) ((ProbOracleComp.simulate_bind _ _ _).trans
          (congrArg (· >>= _) (ProbOracleComp.simulate_sample _ _))).symm))
      rcases o with (_ | q) | _ | _
      · rfl
      · exact h _ s'
      · rfl
      · rfl
  intro j
  induction j with
  | zero => exact fun inp s => hstep inp s _ _ fun _ _ => rfl
  | succ j ih =>
    refine fun inp s => hstep inp s _ _ fun q s' => ?_
    refine Eq.trans ?_ (ProbOracleComp.simulate_bind _ (ProbOracleComp.query q) _).symm
    exact bind_congr fun r => ih _ _

/-- The pull view of a renamed native adversary is the pull view with its network calls renamed. -/
theorem machine_pushToPullAdv_mapPushNet
    (f : UC.AdaptiveNetQ n In NetQ₁ → UC.AdaptiveNetQ n In NetQ₂)
    (A : PushAdversary AIn AOut (UC.AdaptiveNetQ n In NetQ₁) (UC.AdaptiveNetR Out NetR View))
    (C₀ : ℕ → Finset (Fin n)) (t : ℕ → ℕ) (out : Option AOut → R) (κ : ℕ) :
    (pushToPullAdv (mapPushNet f A) C₀ t out).machine κ =
      UC.mapNetMachine f ((pushToPullAdv A C₀ t out).machine κ) := by
  refine congrArg (UC.Machine.mk _ _) (funext fun q => funext fun s => ?_)
  refine ((pushToPullAdvLoop_mapPushNet f A out κ _ _ s).trans
    (OracleComp.substitute_eq_interpret _ _)).trans ?_
  exact congrArg (OracleComp.interpret · _) (funext fun q => by
    rcases q with _ | _
    · exact ProbOracleComp.sample_unifFin _
    · rfl)

end PullView

/-! ### Sessions started on first use and in advance run alike -/

section JointState

variable {m n : ℕ} {In Out NetQ NetR SubIn SubOut BackQ BackR NQ NR Viewρ View ViewHat : Type}
  {AIn AOut : Type}

section Exact

variable (mode : UC.CorruptionMode)
  (ρ : UC.AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
  (F : UC.AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) (C₀ : ℕ → Finset (Fin n))

/-- **Sessions started on first use run like sessions started in advance.** Against any native push
adversary `A` with at most `t` reply rounds per cascade and any native push environment with at most
`e` emissions, `ρ` calling the multi-session extension of `F` has the same output law as `ρ` calling
`m` copies of `F`, once `A`'s network calls are renamed by `UC.adaptiveDemuxNetQ`. This holds in
both corruption modes, for probabilistic `F.init` and for `F.onCorrupt` that depends on the order of
corruptions. The two fuels only have to reach the shared threshold `pushExecFuel e t`. -/
theorem eval_run_execSystem_composeAdaptive_toJoint_multiSession {κ e t f₁ f₂ : ℕ}
    (A : PushAdversary AIn AOut
      (UC.AdaptiveNetQ n In (NetQ ⊕ UC.RoutedNetQ n (UC.SubSessionInput (Fin m) SubIn)
        (UC.SubSessionBackdoor (Fin m) BackQ)))
      (UC.AdaptiveNetR Out (NetR ⊕ UC.RoutedNetR SubOut BackR)
        (UC.AdaptiveHybridView Viewρ (Fin m → Option View))))
    (Z : PushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AIn AOut)
    (hZ : (Z κ).EmitBounded e) (hA : (A κ).CascadeBounded (pushAdvCascadeSpec ..) t)
    (hf₁ : pushExecFuel e t ≤ f₁) (hf₂ : pushExecFuel e t ≤ f₂) (aux : List Bool) :
    (run (execSystem (adaptivePushProtocol mode
        (UC.composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) C₀ κ) (A κ) (Z κ))
          aux f₁).eval =
      (run (execSystem (adaptivePushProtocol mode (UC.composeMultiAdaptive ρ F) C₀ κ)
        (mapPushNet UC.adaptiveDemuxNetQ A κ) (Z κ)) aux f₂).eval := by
  rw [eval_run_execSystem_eq_adaptiveExec mode _ κ id id A Z C₀ (fun _ => e) (fun _ => t) aux hZ hA
      (fun _ _ => rfl) hf₁,
    eval_run_execSystem_eq_adaptiveExec mode _ κ id id _ Z C₀ (fun _ => e) (fun _ => t) aux hZ
      (cascadeBounded_mapPushNet _ hA) (fun _ _ => rfl) hf₂,
    UC.eval_adaptiveExec_compose_toJoint_multiSession]
  have hview : UC.adaptiveJointDemux (pushToPullAdv A C₀ (fun _ => t) id) =
      pushToPullAdv (mapPushNet UC.adaptiveDemuxNetQ A) C₀ (fun _ => t) id :=
    congrArg (UC.AdaptiveAdversary.mk C₀) (funext fun κ =>
      (machine_pushToPullAdv_mapPushNet UC.adaptiveDemuxNetQ A C₀ _ id κ).symm)
  rw [hview]

/-- Reverse form of `eval_run_execSystem_composeAdaptive_toJoint_multiSession`, for a native
adversary `A` against `m` copies of `F` started in advance. -/
theorem eval_run_execSystem_composeMultiAdaptive_toJoint {κ e t f₁ f₂ : ℕ}
    (A : PushAdversary AIn AOut
      (UC.AdaptiveNetQ n In (UC.MultiNetQ m NetQ (UC.RoutedNetQ n SubIn BackQ)))
      (UC.AdaptiveNetR Out (NetR ⊕ UC.RoutedNetR SubOut BackR)
        (UC.AdaptiveHybridView Viewρ (Fin m → Option View))))
    (Z : PushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AIn AOut)
    (hZ : (Z κ).EmitBounded e) (hA : (A κ).CascadeBounded (pushAdvCascadeSpec ..) t)
    (hf₁ : pushExecFuel e t ≤ f₁) (hf₂ : pushExecFuel e t ≤ f₂) (aux : List Bool) :
    (run (execSystem (adaptivePushProtocol mode (UC.composeMultiAdaptive ρ F) C₀ κ) (A κ) (Z κ))
        aux f₁).eval =
      (run (execSystem (adaptivePushProtocol mode
        (UC.composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) C₀ κ)
          (mapPushNet UC.adaptiveMuxNetQ A κ) (Z κ)) aux f₂).eval := by
  rw [eval_run_execSystem_composeAdaptive_toJoint_multiSession mode ρ F C₀
      (mapPushNet UC.adaptiveMuxNetQ A) Z hZ (cascadeBounded_mapPushNet _ hA) hf₂ hf₁,
    mapPushNet_left_inv UC.adaptiveDemuxNetQ_adaptiveMuxNetQ]

end Exact

/-! ### Emulating the two compositions is the same -/

section Emulation

variable {PushNQ PushNR : Type} (mode : UC.CorruptionMode)
  (ρ : UC.AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
  (F : UC.AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View) (C₀ : ℕ → Finset (Fin n))
  (π : PushProtocol (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) PushNQ PushNR)

/-- **Exact advantage transfer.** For any protocol `π` and adversary `A` on the other side, renaming
the network calls of the simulator `S` turns its advantage against the multi-session extension into
the same advantage against `m` copies of `F`. -/
theorem pushAdvantage_composeMultiAdaptive_mapPushNet {κ e t fuel : ℕ}
    (A : PushAdversary AIn AOut PushNQ PushNR)
    (S : PushAdversary AIn AOut
      (UC.AdaptiveNetQ n In (NetQ ⊕ UC.RoutedNetQ n (UC.SubSessionInput (Fin m) SubIn)
        (UC.SubSessionBackdoor (Fin m) BackQ)))
      (UC.AdaptiveNetR Out (NetR ⊕ UC.RoutedNetR SubOut BackR)
        (UC.AdaptiveHybridView Viewρ (Fin m → Option View))))
    (Z : PushEnvironment (UC.AdaptivePartyQ n In) (AdaptivePartyR n Out) AIn AOut)
    (hZ : (Z κ).EmitBounded e) (hS : (S κ).CascadeBounded (pushAdvCascadeSpec ..) t)
    (hf : pushExecFuel e t ≤ fuel) (aux : List Bool) :
    pushAdvantage π (adaptivePushProtocol mode (UC.composeMultiAdaptive ρ F) C₀) A
        (mapPushNet UC.adaptiveDemuxNetQ S) Z κ aux fuel =
      pushAdvantage π (adaptivePushProtocol mode
        (UC.composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) C₀) A S Z κ aux
          fuel := by
  simp only [pushAdvantage, pushExec, eval_exec]
  rw [eval_run_execSystem_composeAdaptive_toJoint_multiSession mode ρ F C₀ S Z hZ hS hf hf]

/-- **Concrete emulation of `ρ` with `m` copies of `F` is concrete emulation of `ρ` with the
multi-session extension of `F`**, for every protocol `π` and with the same simulator budget `g` and
error `ε`. -/
theorem pushEmulatesWithin_composeMultiAdaptive_iff {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} :
    PushEmulatesWithin π (adaptivePushProtocol mode (UC.composeMultiAdaptive ρ F) C₀) g ε ↔
      PushEmulatesWithin π (adaptivePushProtocol mode
        (UC.composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) C₀) g ε := by
  constructor <;> intro h AIn AOut A pA hA <;> obtain ⟨S, pS, hS, hg, hb⟩ := h AIn AOut A pA hA
  · refine ⟨mapPushNet UC.adaptiveMuxNetQ S, pS, hS.mapPushNet _, hg,
      fun Z pZ hZ κ aux fuel hf => ?_⟩
    rw [← pushAdvantage_composeMultiAdaptive_mapPushNet mode ρ F C₀ π A _ Z (hZ κ).2
        (hS.mapPushNet _ κ).2 ((pushExecFuel_mono le_rfl (le_max_right _ _)).trans hf),
      mapPushNet_left_inv UC.adaptiveDemuxNetQ_adaptiveMuxNetQ]
    exact hb Z pZ hZ κ aux fuel hf
  · refine ⟨mapPushNet UC.adaptiveDemuxNetQ S, pS, hS.mapPushNet _, hg,
      fun Z pZ hZ κ aux fuel hf => ?_⟩
    rw [pushAdvantage_composeMultiAdaptive_mapPushNet mode ρ F C₀ π A _ Z (hZ κ).2 (hS κ).2
      ((pushExecFuel_mono le_rfl (le_max_right _ _)).trans hf)]
    exact hb Z pZ hZ κ aux fuel hf

/-- `ρ` calling the multi-session extension of `F` push-emulates `ρ` calling `m` copies of `F`, with
zero error and an unchanged simulator budget. -/
theorem pushEmulatesWithin_toJoint_multiSession :
    PushEmulatesWithin (adaptivePushProtocol mode
        (UC.composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) C₀)
      (adaptivePushProtocol mode (UC.composeMultiAdaptive ρ F) C₀) Polynomial.X fun _ _ _ => 0 :=
  (pushEmulatesWithin_composeMultiAdaptive_iff mode ρ F C₀ _).mpr (.refl _)

/-- `ρ` calling `m` copies of `F` push-emulates `ρ` calling the multi-session extension of `F`, with
zero error and an unchanged simulator budget. -/
theorem pushEmulatesWithin_multiSession_toJoint :
    PushEmulatesWithin (adaptivePushProtocol mode (UC.composeMultiAdaptive ρ F) C₀)
      (adaptivePushProtocol mode
        (UC.composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) C₀)
      Polynomial.X fun _ _ _ => 0 :=
  (pushEmulatesWithin_composeMultiAdaptive_iff mode ρ F C₀ _).mp (.refl _)

/-- Asymptotic form of `pushEmulatesWithin_composeMultiAdaptive_iff`. -/
theorem pushEmulates_composeMultiAdaptive_iff :
    PushEmulates π (adaptivePushProtocol mode (UC.composeMultiAdaptive ρ F) C₀) ↔
      PushEmulates π (adaptivePushProtocol mode
        (UC.composeAdaptive ρ.toJoint (F.multiSession (Fin m)).toProtocol) C₀) :=
  ⟨fun h => h.trans ((pushEmulatesWithin_multiSession_toJoint mode ρ F C₀).pushEmulates
      fun _ _ => negligible_zero),
    fun h => h.trans ((pushEmulatesWithin_toJoint_multiSession mode ρ F C₀).pushEmulates
      fun _ _ => negligible_zero)⟩

end Emulation

/-! ### Joint-state composition -/

section Compose

variable {mode : UC.CorruptionMode}
  {ρ : UC.AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
  {F : UC.AdaptiveIdealFunctionality n SubIn SubOut BackQ BackR View}
  {ρHat : UC.AdaptiveProtocol n (UC.SubSessionInput (Fin m) SubIn) SubOut NQ NR ViewHat}
  {pρ : Polynomial ℕ} {C₀ : ℕ → Finset (Fin n)}

/-- **Concrete adaptive joint-state composition in the push runtime.** If `ρHat` push-emulates the
multi-session extension of `F` at `C₀`, then `ρ` calling `ρHat` push-emulates `ρ` calling `m`
independent copies of `F` at `C₀`. The simulator budget and the error are those of single-subroutine
composition `PushEmulatesWithin.composeAdaptive`, with no factor `m`. -/
theorem PushEmulatesWithin.composeAdaptive_toJoint (hρ_view : ρ.ViewStableOnCorrupt)
    (hρHat_view : ρHat.ViewStableOnCorrupt) (hρ : ρ.PolyBounded pρ)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : PushEmulatesWithin (adaptivePushProtocol mode ρHat C₀)
      (adaptivePushProtocol mode (F.multiSession (Fin m)).toProtocol C₀) g ε) :
    PushEmulatesWithin (adaptivePushProtocol mode (UC.composeAdaptive ρ.toJoint ρHat) C₀)
      (adaptivePushProtocol mode (UC.composeMultiAdaptive ρ F) C₀)
      ((UC.compSimPoly (pushPullAdvPoly g + 1)).comp
        (Polynomial.X + pushPullAdvPoly Polynomial.X))
      (fun pA pZ => ε 0 (UC.absorbAdaptiveCheckPoly
        (UC.absorbPoly (pushPullEnvPoly pZ) (pushPullAdvPoly pA)) pρ)) :=
  (pushEmulatesWithin_composeMultiAdaptive_iff mode ρ F C₀ _).mpr
    (h.composeAdaptive hρ_view.toJoint hρHat_view (F.multiSession (Fin m)).toProtocol_viewStable
      hρ.toJoint)

/-- **Asymptotic adaptive joint-state composition in the push runtime.** If `ρHat` push-emulates the
multi-session extension of `F` at `C₀`, then `ρ` calling `ρHat` push-emulates `ρ` calling `m`
independent copies of `F` at `C₀`. -/
theorem PushEmulates.composeAdaptive_toJoint (hρ_view : ρ.ViewStableOnCorrupt)
    (hρHat_view : ρHat.ViewStableOnCorrupt) (hρ : ρ.PolyBounded pρ)
    (h : PushEmulates (adaptivePushProtocol mode ρHat C₀)
      (adaptivePushProtocol mode (F.multiSession (Fin m)).toProtocol C₀)) :
    PushEmulates (adaptivePushProtocol mode (UC.composeAdaptive ρ.toJoint ρHat) C₀)
      (adaptivePushProtocol mode (UC.composeMultiAdaptive ρ F) C₀) :=
  (pushEmulates_composeMultiAdaptive_iff mode ρ F C₀ _).mpr
    (h.composeAdaptive hρ_view.toJoint hρHat_view (F.multiSession (Fin m)).toProtocol_viewStable
      hρ.toJoint)

/-- **Realization through a multi-session hybrid.** If, at one initial corruption schedule `C₀`,
`ρHat` push-emulates the multi-session extension of `F` and `ρ` calling `m` copies of `F`
push-emulates `G`, then `ρ` calling `ρHat` push-emulates `G`. -/
theorem PushEmulates.composeAdaptive_toJoint_trans {GQ GR GView : Type}
    {G : UC.AdaptiveProtocol n In Out GQ GR GView} (hρ_view : ρ.ViewStableOnCorrupt)
    (hρHat_view : ρHat.ViewStableOnCorrupt) (hρ : ρ.PolyBounded pρ)
    (h : PushEmulates (adaptivePushProtocol mode ρHat C₀)
      (adaptivePushProtocol mode (F.multiSession (Fin m)).toProtocol C₀))
    (hG : PushEmulates (adaptivePushProtocol mode (UC.composeMultiAdaptive ρ F) C₀)
      (adaptivePushProtocol mode G C₀)) :
    PushEmulates (adaptivePushProtocol mode (UC.composeAdaptive ρ.toJoint ρHat) C₀)
      (adaptivePushProtocol mode G C₀) :=
  (h.composeAdaptive_toJoint hρ_view hρHat_view hρ).trans hG

end Compose

end JointState

/-! ### Inline witnesses: one key shared by two sessions -/

section Witness

/-- Each session answers every input with `true` and reveals nothing. -/
private def okFunc : UC.AdaptiveIdealFunctionality 1 Unit Bool Unit Unit Unit where
  State := Unit
  init _ := pure ()
  onInput _ _ _ s := pure (some true, s)
  onBackdoor _ _ s := pure ((), s)
  reveal _ _ _ := ()

/-- Both sessions answer `b`, and the network port leaks a random key shared by them. -/
private def keyHat (b : Bool) :
    UC.AdaptiveProtocol 1 (UC.SubSessionInput (Fin 2) Unit) Bool Unit (Fin 2) Unit where
  machine _ :=
    { State := Fin 2
      init := ProbComp.unifFin 1
      handle
        | .inl _, k => pure (some b, k)
        | .inr (), k => pure (k, k) }
  view _ _ _ := ()
  onCorrupt _ _ k := k
  memory := .erasing

private def keyReply (k : Fin 2) : UC.AdaptiveNetR Bool Unit (Fin 2 → Option Unit) →
    UC.AdaptiveNetR Bool (Fin 2) Unit
  | .party o => .party o
  | .corrupt c => .corrupt (c.map fun _ => ⟨(), none⟩)
  | .net () => .net k

/-- The simulator samples the shared key itself. -/
private def keySim (C₀ : ℕ → Finset (Fin 1)) :
    UC.AdaptiveAdversary 1 (UC.SubSessionInput (Fin 2) Unit) Bool
      (UC.SubSessionBackdoor (Fin 2) Unit) Unit (Fin 2 → Option Unit)
      (UC.AdaptiveNetQ 1 (UC.SubSessionInput (Fin 2) Unit) Unit)
      (UC.AdaptiveNetR Bool (Fin 2) Unit) where
  initial := C₀
  machine _ :=
    { State := Fin 2
      init := ProbComp.unifFin 1
      handle := fun q k => ProbOracleComp.query (spec := UC.netSpec
          (UC.AdaptiveNetQ 1 (UC.SubSessionInput (Fin 2) Unit) (UC.SubSessionBackdoor (Fin 2) Unit))
          (UC.AdaptiveNetR Bool Unit (Fin 2 → Option Unit)))
          (match q with
            | .party i x => .party i x
            | .corrupt i => .corrupt i
            | .net () => .net ⟨0, ()⟩) >>= fun r => pure (keyReply k r, k) }

private theorem keyHat_adaptiveEmulates : UC.AdaptiveEmulatesDummyWithin .adaptive (keyHat true)
    (okFunc.multiSession (Fin 2)).toProtocol 1 (fun _ _ => 0) := by
  refine fun C₀ => ⟨keySim C₀, fun κ => ⟨(OracleComp.IsCostBounded.query _).mono (by simp),
    fun q s => ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono
      (by simp)⟩, fun Z _ _ κ z => ?_⟩
  have h : (UC.adaptiveExec .adaptive (keyHat true) (UC.adaptiveDummyAdversary C₀ Unit (Fin 2)) Z
      κ z).eval = (UC.adaptiveExec .adaptive (okFunc.multiSession (Fin 2)).toProtocol (keySim C₀) Z
        κ z).eval := by
    rw [UC.adaptiveExec_dummyAdversary]
    refine UC.Machine.eval_run_map_state _ (UC.adaptiveExecMachine .adaptive
      (okFunc.multiSession (Fin 2)).toProtocol (keySim C₀) κ)
      (fun s : Fin 2 × UC.AdaptiveRouterState (UC.AdaptiveMultiSessionState 1 (Fin 2) Unit)
          (Fin 2 → Option Unit) 1 => (⟨s.1, s.2.corrupted, fun i => (s.2.trace i).map fun _ => ()⟩ :
            UC.AdaptiveRouterState (Fin 2) Unit 1)) ?_ (fun q s => ?_) _
    · have hF : ((okFunc.multiSession (Fin 2)).toProtocol.machine κ).init =
          pure ⟨[], fun _ => none⟩ := rfl
      uc_norm [UC.adaptiveExecMachine, UC.Machine.comp, UC.liftAdaptiveAdversary,
        UC.Machine.liftRight, UC.adaptiveRouter, keyHat, keySim, hF,
        UC.AdaptiveProtocol.applyInitialCorruptions]
      simp
    · obtain ⟨k, rs⟩ := s
      rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq)
      · refine Eq.trans ?_ (congrArg (Functor.map _) (UC.adaptiveExecMachine_handle_inl_party
          .adaptive _ (keySim C₀) κ i x k rs)).symm
        by_cases hi : i ∈ rs.corrupted
        · uc_norm [UC.adaptiveRouter, StateT.run, hi, ↓reduceIte]
        · cases hs : rs.inner.sessions x.ssid <;>
          uc_norm [UC.adaptiveExecMachine, UC.Machine.comp, UC.liftAdaptiveAdversary,
            UC.Machine.liftRight, UC.adaptiveRouter, keyHat, keySim, keyReply, StateT.run, hi,
            ↓reduceIte, UC.AdaptiveIdealFunctionality.multiSession, okFunc, hs,
            UC.AdaptiveIdealFunctionality.toProtocol, UC.AdaptiveIdealFunctionality.initWithLog,
            UC.lazySessionStep, UC.AdaptiveProtocol.recordSnapshot] <;>
          exact congrArg (fun t => pure (_, UC.AdaptiveRouterState.mk k rs.corrupted t))
            (funext fun j => (List.map_append (l₁ := rs.trace j) (l₂ := [_])).symm)
      · rfl
      · by_cases hi : i ∈ rs.corrupted
        · cases hs : rs.inner.sessions x.ssid <;>
          uc_norm [UC.adaptiveExecMachine, UC.Machine.comp, UC.liftAdaptiveAdversary,
            UC.Machine.liftRight, UC.adaptiveRouter, keyHat, keySim, keyReply, StateT.run, hi,
            ↓reduceIte, UC.AdaptiveIdealFunctionality.multiSession, okFunc, hs,
            UC.AdaptiveIdealFunctionality.toProtocol, UC.AdaptiveIdealFunctionality.initWithLog,
            UC.lazySessionStep, UC.AdaptiveProtocol.recordSnapshot] <;>
          exact congrArg (fun t => pure (_, UC.AdaptiveRouterState.mk k rs.corrupted t))
            (funext fun j => (List.map_append (l₁ := rs.trace j) (l₂ := [_])).symm)
        · uc_norm [UC.adaptiveExecMachine, UC.Machine.comp, UC.liftAdaptiveAdversary,
            UC.Machine.liftRight, UC.adaptiveRouter, keySim, keyReply, StateT.run, hi, ↓reduceIte,
            Equiv.prodAssoc_apply]
      · by_cases hi : i ∈ rs.corrupted <;>
          uc_norm [UC.adaptiveExecMachine, UC.Machine.comp, UC.liftAdaptiveAdversary,
            UC.Machine.liftRight, UC.adaptiveRouter, keyHat, keySim, keyReply, StateT.run, hi,
            ↓reduceIte, Equiv.prodAssoc_apply, UC.AdaptiveIdealFunctionality.multiSession,
            UC.AdaptiveIdealFunctionality.toProtocol, UC.AdaptiveProtocol.corruptionReport, okFunc]
      · cases hs : rs.inner.sessions 0 <;>
          uc_norm [UC.adaptiveExecMachine, UC.Machine.comp, UC.liftAdaptiveAdversary,
            UC.Machine.liftRight, UC.adaptiveRouter, keyHat, keySim, keyReply, StateT.run,
            ↓reduceIte, UC.AdaptiveIdealFunctionality.multiSession, okFunc, hs,
            UC.AdaptiveIdealFunctionality.toProtocol, UC.AdaptiveIdealFunctionality.initWithLog,
            UC.lazySessionStep, UC.AdaptiveProtocol.recordSnapshot] <;>
          exact congrArg (fun t => pure (_, UC.AdaptiveRouterState.mk k rs.corrupted t))
            (funext fun j => (List.map_append (l₁ := rs.trace j) (l₂ := [_])).symm)
  rw [UC.adaptiveAdvantage, h, Game.advantage_self]

/-- The hybrid calls both sessions and returns the conjunction of their answers. -/
private def bothHybrid : UC.AdaptiveMultiHybridProtocol 2 1 Unit Bool Unit Unit Unit Bool Unit where
  machine _ :=
    { State := Unit
      init := pure ()
      handle
        | .inl (i, _), s => ProbOracleComp.query ⟨0, i, ()⟩ >>= fun a =>
            ProbOracleComp.query ⟨1, i, ()⟩ >>= fun b =>
              pure (some (a.getD false && b.getD false), s)
        | .inr (), s => pure ((), s) }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

/-- Joint state is allowed: two sessions sharing one leaked key realize two independent sessions
inside `bothHybrid` with zero error, for every initial corruption schedule. -/
private example (C₀ : ℕ → Finset (Fin 1)) :
    PushEmulates
      (adaptivePushProtocol .adaptive (UC.composeAdaptive bothHybrid.toJoint (keyHat true)) C₀)
      (adaptivePushProtocol .adaptive (UC.composeMultiAdaptive bothHybrid okFunc) C₀) := by
  have hρ : bothHybrid.PolyBounded 2 := by
    refine fun κ => ⟨.pure _ _, fun q s => ?_⟩
    rcases q with ⟨i, _⟩ | _
    · exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by simp)
    · exact .pure _ _
  have h := pushEmulatesWithin_of_adaptiveEmulatesWithin keyHat_adaptiveEmulates.emulatesWithin C₀
  exact (h.composeAdaptive_toJoint (.of_erasing rfl) (.of_erasing rfl) hρ).pushEmulates
    fun _ _ => negligible_zero

/-- The realization hypothesis matters: a joint protocol with wrong answers does not realize the
independent sessions inside `bothHybrid`. -/
private example :
    ¬ PushEmulates
      (adaptivePushProtocol .adaptive (UC.composeAdaptive bothHybrid.toJoint (keyHat false))
        fun _ => ∅)
      (adaptivePushProtocol .adaptive (UC.composeMultiAdaptive bothHybrid okFunc) fun _ => ∅) := by
  intro h
  obtain ⟨S, pS, hS, hadv⟩ := (pushEmulates_iff_pushEmulatesDummy _ _).mp h
  obtain ⟨ν, hν, hb⟩ := hadv 1
  have hZ (Q R : Type) :
      (UC.askOnceEnv.toAdaptive (AdvQ := Q) (AdvR := R)).PolyBounded 1 := fun κ z => by
    rw [Polynomial.eval_one]
    exact UC.askOnceEnv_toAdaptive_withinCalls κ z
  refine not_negligible_const one_ne_zero (negligible_of_le hν fun κ => ?_)
  refine le_trans (le_of_eq ?_) (hb _ (pullToPushEnv_polyBounded (hZ _ _) (.party none)) κ [] _
    le_rfl)
  rw [← adaptiveAdvantage_pushToPullAdv _ _ _ _ hS (hZ _ _) _ κ [] le_rfl, UC.adaptiveAdvantage,
    UC.eval_adaptiveExec_askOnce_eq_dummy _ _ (pushToPullAdv _ _ _ _),
    UC.adaptiveExec_dummyAdversary, UC.adaptiveExec_dummyAdversary]
  have hask {Q R : Type} : UC.askOnceEnv.toAdaptive (n := 1) (In := Unit) (Out := Bool) (AdvQ := Q)
      (AdvR := R) κ [] = (Option.getD · false) <$> ProbOracleComp.query
        (spec := UC.adaptiveExecSpec 1 Unit Bool Q R) (.inl (.party 0 ())) :=
    OracleComp.interpret_map _ _ _
  have hS0 : (pushToPullAdv S (fun _ => ∅) pS.eval (·.getD (.party none))).initial κ = ∅ := rfl
  have hL : (bothHybrid.toJoint.machine κ).init = pure () := rfl
  have hJ : (bothHybrid.toJoint.machine κ).handle (.inl (0, ())) () =
      ProbOracleComp.query (spec := UC.partySpec 1 (UC.SubSessionInput (Fin 2) Unit) Bool)
        (0, ⟨0, ()⟩) >>= fun a => ProbOracleComp.query (0, ⟨1, ()⟩) >>= fun b =>
          pure (some (a.getD false && b.getD false), ()) := rfl
  have h1 : ((UC.adaptiveRouter .adaptive (UC.composeAdaptive bothHybrid.toJoint
      (keyHat false)) κ ∅).run (UC.askOnceEnv.toAdaptive κ [])).eval = PMF.pure false := by
    rw [UC.Machine.eval_run_eq_bind_closeEval, hask]
    uc_norm [keyHat, UC.adaptiveRouter, UC.composeAdaptive, UC.subPartyMachine,
      UC.AdaptiveProtocol.applyInitialCorruptions, UC.AdaptiveProtocol.recordSnapshot,
      List.finRange, StateT.run, hL, Fin.isValue, Finset.notMem_empty, ↓reduceIte, List.ofFn_succ,
      List.ofFn_zero, List.foldl_cons, List.foldl_nil]
    rw [hJ]
    uc_norm [StateT.run, Finset.notMem_empty, ↓reduceIte]
    exact PMF.bind_const _ _
  have h2 : ((UC.adaptiveRouter .adaptive (UC.composeMultiAdaptive bothHybrid okFunc) κ ∅).run
      (UC.askOnceEnv.toAdaptive κ [])).eval = PMF.pure true := by
    rw [UC.Machine.eval_run_eq_bind_closeEval, hask]
    uc_norm [bothHybrid, okFunc, UC.adaptiveRouter, UC.composeMultiAdaptive,
      UC.multiSubPartyMachine, UC.AdaptiveProtocol.applyInitialCorruptions,
      UC.AdaptiveProtocol.recordSnapshot, List.finRange, OracleComp.pi, StateT.run, Fin.isValue,
      Finset.notMem_empty, ↓reduceIte, List.ofFn_succ, List.ofFn_zero, List.foldl_cons,
      List.foldl_nil, Function.update_eq_self, insert_empty_eq]
  rw [hS0, h1, h2]
  simp [Game.advantage, Game.succProbability]

end Witness

end Cslib.Crypto.Protocols.UC.TypedPush
