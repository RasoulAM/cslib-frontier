/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Budgets
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Dummy-Adversary Lemma in Push Semantics

This module proves the push-semantics dummy-adversary lemma for
`Cslib.Crypto.Protocols.UC.TypedPush` on top of
`CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/Defs.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/Budgets.lean`, and `SubBurstSim.lean`.
Absorbing any `PushAdversary` into any `PushEnvironment` via `advAbsorbCtx` / `absorbPushAdv` and
composing a dummy-adversary simulator with it via `compPushSim` yields exact execution-law and
advantage equalities, concrete bidirectional transfer between `PushEmulatesWithin` and
`PushEmulatesDummyWithin`, and exact asymptotic equivalence between `PushEmulates` and
`PushEmulatesDummy`. Three inline `private example` witnesses at the end (not listed under Main
results) record a sharp fuel-insufficiency separation (`fuel = 4` gives advantage `1` while
`fuel = 5 = pushExecFuel 1 0` gives advantage `0` for a `0`-bounded simulator), a push-native
leak-everything separation (`¬ PushEmulates`), and a sharp simulator-budget separation (a
`1`-bounded simulator achieves advantage `0` against the one-shot distinguisher at
`pushExecFuel 1 1`, while no `0`-bounded simulator achieves error `≤ 1 / 4`).

All results are original library infrastructure (independent formulation; no claimed
correspondence to a cited theorem) in the **statistical, unbounded-local-computation,
call-bounded, single-token push runtime** with fixed static wiring. This is **not** Canetti's PPT
ITM dummy-adversary lemma ([Canetti2020], §4.3, Claim 11): local computation, state size, and
message sizes are unbounded, and budgets restrict only per-activation sampling calls,
reply-cascade rounds, and environment emissions.

## Main definitions

All public definitions live in `CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/Defs.lean`
(re-exported via `public import`).

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_pushExec_eq_dummy_absorb`,
  `eval_pushExec_compPushSim_eq_absorb`, `pushAdvantage_compPushSim`: exact execution-law and
  advantage equalities for absorbing `A` into `Z` and composing `S_D` with `A`.
* `Cslib.Crypto.Protocols.UC.TypedPush.PushEmulatesDummyWithin.pushEmulatesWithin`,
  `PushEmulatesWithin.pushEmulatesDummyWithin`: concrete bidirectional dummy-adversary transfer.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushEmulates_iff_pushEmulatesDummy`: exact asymptotic
  equivalence between general-adversary and dummy-adversary push-semantics emulation.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §4.3 (background motivation only;
  independent statistical call-bounded typed-push formulation).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

section DummyAdversary

private theorem eval_run_execSystem_eq_plug_adv {PIn POut AIn AOut NIn NOut : Type}
    (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) (aux : List Bool) (fuel : ℕ) :
    (run (execSystem P A Z) aux fuel).eval =
      (run (plugSystem (advHoleCtx P Z) (singletonSub A)) aux fuel).eval := by
  let e : PushRole ≃ Unit ⊕ Unit :=
    ⟨fun | .adv => .inr () | .proto => .inl (), fun | .inl () => .proto | .inr () => .adv,
      fun r => by cases r <;> rfl, fun x => by rcases x with ⟨⟩ | ⟨⟩ <;> rfl⟩
  have hSig : (fun j => pushNodeSig PIn POut AIn AOut NIn NOut (e.symm j)) =
      Sum.elim (fun _ : Unit => pushProtoSig PIn POut NIn NOut)
        (fun _ : Unit => pushAdvSig AIn AOut NIn NOut) := by
    funext j
    rcases j with ⟨⟩ | ⟨⟩ <;> rfl
  refine eval_run_eq_of_reindex e _ _ hSig rfl (fun j => by rcases j with ⟨⟩ | ⟨⟩ <;> rfl)
    (fun q => by cases q <;> exact reindexDest_toNode_heq e hSig rfl HEq.rfl)
    (fun j p₁ p₂ hp => ?_) aux fuel
  rcases j with ⟨⟩ | ⟨⟩ <;> cases p₁ <;> cases p₂ <;> cases hp <;>
    first | exact reindexDest_toEnv_heq e hSig | exact reindexDest_toNode_heq e hSig rfl HEq.rfl

private def passThroughAdvSub (NIn NOut : Type) :
    SubSystem (pushAdvSig NIn NOut NIn NOut) (fun x : Empty => x.elim) where
  comp x := x.elim
  entry | .advQuery => .toEnv .netQuery | .netReply => .toEnv .advReply
  wiring := { fromSub := fun x => x.elim }

private def subBurstCouplingDummy (NIn NOut : Type) :
    SubBurstCoupling (passThroughAdvSub NIn NOut)
      (singletonSub (pushDummyAdversary NIn NOut 0)) 0 1 where
  Rel _ sc₂ := sc₂.halted = ∅
  init_coupling := by
    refine ⟨PMF.pure (⟨fun x => x.elim, ∅⟩, ⟨fun _ => (), ∅⟩), fun _ h => ?_, ?_, ?_⟩
    · supp_cases h
      rfl
    · rw [PMF.pure_map]
      simp only [SubSystem.initState, ProbComp.eval_bind, ProbComp.eval_pure]
      refine (PMF.bind_const _ _).symm.trans (congrArg _ (funext fun _ => ?_))
      exact congrArg PMF.pure (congrArg (SubCompState.mk · ∅) (funext fun x => x.elim))
    · rw [PMF.pure_map, eval_initState_singletonSub]
      simp [pushDummyAdversary, PushComponent.stateless, PushComponent.ofPure, PMF.pure_map]
  burst_match := fun {sc₁ sc₂} hh p msg => by
    let ex : SubBurstExit (pushAdvSig NIn NOut NIn NOut) :=
      match p, msg with
      | .advQuery, m => .emit .netQuery m
      | .netReply, m => .emit .advReply m
    refine ⟨PMF.pure (⟨0, some ex, sc₁⟩, ⟨1, some ex, ⟨sc₂.node, ∅⟩⟩),
      fun _ h => (PMF.mem_support_pure_iff ..).mp h ▸ ⟨rfl, rfl, rfl⟩,
      by cases p <;> simp [ex, SubSystem.runBurst, passThroughAdvSub, PMF.pure_map],
      by cases p <;> simp [ex, SubSystem.runBurst, SubSystem.runBurstFrom, singletonSub,
        pushDummyAdversary, PushComponent.stateless, PushComponent.ofPure, hh, PMF.pure_map]⟩

private def betweenAdvProtoCtx {PIn POut AIn AOut NIn NOut : Type}
    (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) :
    AmbientContext (pushEnvSig PIn POut AIn AOut)
      (pushNodeSig PIn POut AIn AOut NIn NOut) (pushAdvSig NIn NOut NIn NOut) where
  env := Z
  outComp | .adv => A | .proto => P
  fromEnv | .partyQuery => .toOuter .proto .partyQuery | .advQuery => .toOuter .adv .advQuery
  fromOuter
    | .adv, .advReply => .toEnv .advReply
    | .adv, .netQuery => .toSub .advQuery
    | .proto, .partyReply => .toEnv .partyReply
    | .proto, .netReply => .toSub .netReply
  fromSub | .advReply => .toNode .adv .netReply | .netQuery => .toNode .proto .netQuery

private theorem eval_run_execSystem_eq_between_pass {PIn POut AIn AOut NIn NOut : Type}
    (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) (aux : List Bool) (fuel : ℕ) :
    (run (execSystem P A Z) aux fuel).eval =
      (run (plugSystem (betweenAdvProtoCtx P A Z) (passThroughAdvSub NIn NOut)) aux fuel).eval := by
  let e : PushRole ≃ PushRole ⊕ Empty := (Equiv.sumEmpty PushRole Empty).symm
  have hSig : (fun j => pushNodeSig PIn POut AIn AOut NIn NOut (e.symm j)) =
      Sum.elim (pushNodeSig PIn POut AIn AOut NIn NOut) (fun x : Empty => x.elim) := by
    funext j
    rcases j with _ | x
    · rfl
    · exact x.elim
  refine eval_run_eq_of_reindex e _ _ hSig rfl
    (fun j => by rcases j with (_ | _) | x <;> first | rfl | exact x.elim)
    (fun q => by cases q <;> exact reindexDest_toNode_heq e hSig rfl HEq.rfl)
    (fun j p₁ p₂ hp => ?_) aux fuel
  rcases j with (_ | _) | x
  · cases p₁ <;> cases p₂ <;> cases hp <;>
      first | exact reindexDest_toEnv_heq e hSig | exact reindexDest_toNode_heq e hSig rfl HEq.rfl
  · cases p₁ <;> cases p₂ <;> cases hp <;>
      first | exact reindexDest_toEnv_heq e hSig | exact reindexDest_toNode_heq e hSig rfl HEq.rfl
  · exact x.elim

private theorem eval_run_between_eq_advAbsorb {PIn POut AIn AOut NIn NOut : Type}
    (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (D : PushComponent (pushAdvSig NIn NOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) (aux : List Bool) (fuel : ℕ) :
    (run (plugSystem (betweenAdvProtoCtx P A Z) (singletonSub D)) aux fuel).eval =
      (run (plugSystem (advAbsorbCtx A Z) (pairSub P D)) aux fuel).eval := by
  let e : PushRole ⊕ Unit ≃ Unit ⊕ PushRole :=
    ⟨fun | .inl .adv => .inl () | .inl .proto => .inr .proto | .inr () => .inr .adv,
      fun | .inl () => .inl .adv | .inr .adv => .inr () | .inr .proto => .inl .proto,
      fun x => by rcases x with (_ | _) | ⟨⟩ <;> rfl,
      fun x => by rcases x with ⟨⟩ | (_ | _) <;> rfl⟩
  have hSig : (fun j => Sum.elim (pushNodeSig PIn POut AIn AOut NIn NOut)
        (fun _ : Unit => pushAdvSig NIn NOut NIn NOut) (e.symm j)) =
      Sum.elim (fun _ : Unit => pushAdvSig AIn AOut NIn NOut)
        (pushNodeSig PIn POut NIn NOut NIn NOut) := by
    funext j
    rcases j with ⟨⟩ | (_ | _) <;> rfl
  refine eval_run_eq_of_reindex e _ _ hSig rfl (fun j => by rcases j with ⟨⟩ | (_ | _) <;> rfl)
    (fun q => by cases q <;> exact reindexDest_toNode_heq e hSig rfl HEq.rfl)
    (fun j p₁ p₂ hp => ?_) aux fuel
  rcases j with ⟨⟩ | (_ | _) <;> cases p₁ <;> cases p₂ <;> cases hp <;>
    first | exact reindexDest_toEnv_heq e hSig | exact reindexDest_toNode_heq e hSig rfl HEq.rfl

private theorem eval_run_compAdv_eq_advAbsorb {PIn POut AIn AOut NIn₁ NOut₁ NIn₂ NOut₂ : Type}
    (P : PushComponent (pushProtoSig PIn POut NIn₂ NOut₂))
    (S_D : PushComponent (pushAdvSig NIn₁ NOut₁ NIn₂ NOut₂))
    (A : PushComponent (pushAdvSig AIn AOut NIn₁ NOut₁))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) (aux : List Bool) (fuel : ℕ) :
    (run (plugSystem (advHoleCtx P Z) (compAdvSub S_D A)) aux fuel).eval =
      (run (plugSystem (advAbsorbCtx A Z) (pairSub P S_D)) aux fuel).eval := by
  let e : Unit ⊕ CompAdvRole ≃ Unit ⊕ PushRole :=
    ⟨fun | .inl () => .inr .proto | .inr .outer => .inl () | .inr .inner => .inr .adv,
      fun | .inl () => .inr .outer | .inr .adv => .inr .inner | .inr .proto => .inl (),
      fun x => by rcases x with ⟨⟩ | (_ | _) <;> rfl,
      fun x => by rcases x with ⟨⟩ | (_ | _) <;> rfl⟩
  have hSig : (fun j => Sum.elim (fun _ : Unit => pushProtoSig PIn POut NIn₂ NOut₂)
        (compAdvNodeSig AIn AOut NIn₁ NOut₁ NIn₂ NOut₂) (e.symm j)) =
      Sum.elim (fun _ : Unit => pushAdvSig AIn AOut NIn₁ NOut₁)
        (pushNodeSig PIn POut NIn₁ NOut₁ NIn₂ NOut₂) := by
    funext j
    rcases j with ⟨⟩ | (_ | _) <;> rfl
  refine eval_run_eq_of_reindex e _ _ hSig rfl (fun j => by rcases j with ⟨⟩ | (_ | _) <;> rfl)
    (fun q => by cases q <;> exact reindexDest_toNode_heq e hSig rfl HEq.rfl)
    (fun j p₁ p₂ hp => ?_) aux fuel
  rcases j with ⟨⟩ | (_ | _) <;> cases p₁ <;> cases p₂ <;> cases hp <;>
    first | exact reindexDest_toEnv_heq e hSig | exact reindexDest_toNode_heq e hSig rfl HEq.rfl

private theorem eval_exec_pairSub_absorb {Out PIn POut AIn AOut NIn NOut : Type}
    [DecidableEq Out] [FinEnum Out] {envSig : PortSig} {outSig : Out → PortSig}
    (ctx : AmbientContext envSig outSig (pushEnvSig PIn POut AIn AOut).dual)
    (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (S : PushComponent (pushAdvSig AIn AOut NIn NOut))
    {InvOut : AbsorbState ctx → Prop} {k_out m' tS f_abs F : ℕ}
    (hOuter : ctx.OuterExitsWithin InvOut k_out) (hEmit : (ctx.absorbEnv k_out).EmitBounded m')
    (hS : S.CascadeBounded (pushAdvCascadeSpec AIn AOut NIn NOut) tS)
    (hf : pushExecFuel m' tS ≤ f_abs) (hF : f_abs * k_out ≤ F) (aux : List Bool) :
    (exec (plugSystem ctx (pairSub P S)) aux F).eval =
      (exec (execSystem P S (ctx.absorbEnv k_out)) aux f_abs).eval := by
  have hcl := pairSub_close P S (ctx.absorbEnv k_out)
  have hnone : (run ((pairSub P S).close (ctx.absorbEnv k_out)) aux f_abs).eval none = 0 :=
    (congrArg (fun T => (run T aux f_abs).eval none) hcl).trans
      (eval_run_execSystem_none_eq_zero P S (ctx.absorbEnv k_out) hEmit hS hf aux)
  exact (eval_exec_plugSystem_eq_absorbEnv ctx (pairSub P S) hOuter aux hnone hF).trans
    (congrArg (fun T => (exec T aux f_abs).eval) hcl)

variable {PIn POut AIn AOut NIn NOut NIn₁ NOut₁ NIn₂ NOut₂ : Type}

/-- Running `(π, A, Z)` has the exact same output distribution as running
`(π, pushDummyAdversary, absorbPushAdv A Z m)` at any sufficient scheduler fuels. -/
theorem eval_pushExec_eq_dummy_absorb (π : PushProtocol PIn POut NIn NOut)
    (A : PushAdversary AIn AOut NIn NOut) (Z : PushEnvironment PIn POut AIn AOut)
    (m : ℕ → ℕ) {κ tA f₁ f₂ : ℕ} (hZ : (Z κ).EmitBounded (m κ))
    (hA : (A κ).CascadeBounded (pushAdvCascadeSpec AIn AOut NIn NOut) tA)
    (hf₁ : pushExecFuel (m κ) tA ≤ f₁) (hf₂ : pushExecFuel (m κ * (tA + 1) + tA) 0 ≤ f₂)
    (aux : List Bool) :
    (pushExec π A Z κ aux f₁).eval =
      (pushExec π (pushDummyAdversary NIn NOut) (absorbPushAdv A Z m) κ aux f₂).eval := by
  obtain ⟨⟨InvOut, hOuter⟩, hEmit⟩ := advAbsorbCtx_outerExits_and_emitBounded (A κ) (Z κ) hZ hA
  let F := max (f₁ * 2) (f₂ * (2 * m κ + 2))
  have h0 : (run (plugSystem (betweenAdvProtoCtx (π κ) (A κ) (Z κ))
      (passThroughAdvSub NIn NOut)) aux f₁).eval none = 0 := by
    rw [← eval_run_execSystem_eq_between_pass]
    exact eval_run_execSystem_none_eq_zero (π κ) (A κ) (Z κ) hZ hA hf₁ aux
  have hrun := (eval_run_execSystem_eq_between_pass (π κ) (A κ) (Z κ) aux f₁).trans
    ((eval_run_plugSystem_eq_of_coupling _ (subBurstCouplingDummy NIn NOut) aux h0
      (le_max_left _ _)).symm.trans
      (eval_run_between_eq_advAbsorb (π κ) (A κ) (pushDummyAdversary NIn NOut 0) (Z κ) aux F))
  have hD : (pushDummyAdversary NIn NOut 0).CascadeBounded (pushAdvCascadeSpec ..) 0 := by
    simpa only [Polynomial.eval_zero] using (pushDummyAdversary_polyBounded NIn NOut 0).2
  change (exec (execSystem (π κ) (A κ) (Z κ)) aux f₁).eval = _
  rw [eval_exec, hrun, ← eval_exec]
  exact eval_exec_pairSub_absorb _ (π κ) (pushDummyAdversary NIn NOut 0) hOuter hEmit hD hf₂
    (le_max_right _ _) aux

/-- Running `(φ, compPushSim S_D A tA, Z)` has the exact same output distribution as running
`(φ, S_D, absorbPushAdv A Z m)` at any sufficient scheduler fuels. -/
theorem eval_pushExec_compPushSim_eq_absorb (φ : PushProtocol PIn POut NIn₂ NOut₂)
    (S_D : PushAdversary NIn₁ NOut₁ NIn₂ NOut₂) (A : PushAdversary AIn AOut NIn₁ NOut₁)
    (Z : PushEnvironment PIn POut AIn AOut) (m tA : ℕ → ℕ) {κ tD f₁ f₂ : ℕ}
    (hZ : (Z κ).EmitBounded (m κ))
    (hA : (A κ).CascadeBounded (pushAdvCascadeSpec AIn AOut NIn₁ NOut₁) (tA κ))
    (hD : (S_D κ).CascadeBounded (pushAdvCascadeSpec NIn₁ NOut₁ NIn₂ NOut₂) tD)
    (hf₁ : pushExecFuel (m κ) (tA κ * (tD + 1) + tD) ≤ f₁)
    (hf₂ : pushExecFuel (m κ * (tA κ + 1) + tA κ) tD ≤ f₂) (aux : List Bool) :
    (pushExec φ (compPushSim S_D A tA) Z κ aux f₁).eval =
      (pushExec φ S_D (absorbPushAdv A Z m) κ aux f₂).eval := by
  obtain ⟨⟨InvOut, hOuter⟩, hEmit⟩ := advAbsorbCtx_outerExits_and_emitBounded (A κ) (Z κ) hZ hA
  obtain ⟨InvC, hIC, hEC⟩ := compAdvSub_exits (S_D κ) (A κ) hA
  let kA := 2 * tA κ + 3
  let F := max (f₁ * max 1 kA) (f₂ * (2 * m κ + 2))
  have h0 : (run (plugSystem (advHoleCtx (φ κ) (Z κ))
      (singletonSub (compPushSim S_D A tA κ))) aux f₁).eval none = 0 := by
    rw [← eval_run_execSystem_eq_plug_adv]
    exact eval_run_execSystem_none_eq_zero (φ κ) _ (Z κ) hZ
      (compPushSim_cascadeBounded (S_D κ) (A κ) kA hD hA) hf₁ aux
  have hrun := (eval_run_execSystem_eq_plug_adv (φ κ) (compPushSim S_D A tA κ) (Z κ) aux f₁).trans
    ((eval_run_plugSystem_eq_of_coupling_entersNode _
      (subBurstCouplingCollapse (compAdvSub (S_D κ) (A κ)) kA InvC hIC hEC)
      (singletonSub_entersNode _) aux h0 (le_max_left _ _)).symm.trans
      (eval_run_compAdv_eq_advAbsorb (φ κ) (S_D κ) (A κ) (Z κ) aux F))
  change (exec (execSystem (φ κ) (compPushSim S_D A tA κ) (Z κ)) aux f₁).eval = _
  rw [eval_exec, hrun, ← eval_exec]
  exact eval_exec_pairSub_absorb _ (φ κ) (S_D κ) hOuter hEmit hD hf₂ (le_max_right _ _) aux

/-- Exact advantage identity for the black-box push simulator `compPushSim`. -/
theorem pushAdvantage_compPushSim (π : PushProtocol PIn POut NIn₁ NOut₁)
    (φ : PushProtocol PIn POut NIn₂ NOut₂) (S_D : PushAdversary NIn₁ NOut₁ NIn₂ NOut₂)
    (A : PushAdversary AIn AOut NIn₁ NOut₁) (Z : PushEnvironment PIn POut AIn AOut)
    (m tA : ℕ → ℕ) {κ tD f₁ f₂ : ℕ} (hZ : (Z κ).EmitBounded (m κ))
    (hA : (A κ).CascadeBounded (pushAdvCascadeSpec AIn AOut NIn₁ NOut₁) (tA κ))
    (hD : (S_D κ).CascadeBounded (pushAdvCascadeSpec NIn₁ NOut₁ NIn₂ NOut₂) tD)
    (hf₁ : pushExecFuel (m κ) (tA κ * (tD + 1) + tD) ≤ f₁)
    (hf₂ : pushExecFuel (m κ * (tA κ + 1) + tA κ) tD ≤ f₂) (aux : List Bool) :
    pushAdvantage π φ A (compPushSim S_D A tA) Z κ aux f₁ =
      pushAdvantage π φ (pushDummyAdversary NIn₁ NOut₁) S_D (absorbPushAdv A Z m) κ aux f₂ := by
  have hf₁A : pushExecFuel (m κ) (tA κ) ≤ f₁ :=
    (pushExecFuel_mono le_rfl (by nlinarith)).trans hf₁
  have hf₂0 : pushExecFuel (m κ * (tA κ + 1) + tA κ) 0 ≤ f₂ :=
    (pushExecFuel_mono le_rfl (Nat.zero_le tD)).trans hf₂
  rw [pushAdvantage, pushAdvantage,
    eval_pushExec_eq_dummy_absorb π A Z m hZ hA hf₁A hf₂0 aux,
    eval_pushExec_compPushSim_eq_absorb φ S_D A Z m tA hZ hA hD hf₁ hf₂ aux]

private theorem pushAdvantage_compPushSim_poly (π : PushProtocol PIn POut NIn₁ NOut₁)
    (φ : PushProtocol PIn POut NIn₂ NOut₂) {S_D : PushAdversary NIn₁ NOut₁ NIn₂ NOut₂}
    {A : PushAdversary AIn AOut NIn₁ NOut₁} {Z : PushEnvironment PIn POut AIn AOut}
    {pD pA pZ : Polynomial ℕ} (hD : S_D.PolyBounded pD) (hA : A.PolyBounded pA)
    (hZ : Z.PolyBounded pZ) (κ : ℕ) (aux : List Bool) {fuel : ℕ}
    (hf : pushExecFuel (pZ.eval κ)
      (max (pA.eval κ) (((2 * pA + 3) * (pA + pD)).eval κ)) ≤ fuel) :
    pushAdvantage π φ A (compPushSim S_D A pA.eval) Z κ aux fuel =
      pushAdvantage π φ (pushDummyAdversary NIn₁ NOut₁) S_D (absorbPushAdv A Z pZ.eval) κ aux
        (pushExecFuel ((pushAbsorbAdvPoly pZ pA).eval κ) (pD.eval κ)) := by
  have hf₁ : pushExecFuel (pZ.eval κ) (pA.eval κ * (pD.eval κ + 1) + pD.eval κ) ≤ fuel := by
    refine (pushExecFuel_mono le_rfl ((?_ : _ ≤ ((2 * pA + 3) * (pA + pD)).eval κ).trans
      (le_max_right _ _))).trans hf
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat]
    nlinarith
  have hf₂ : pushExecFuel (pZ.eval κ * (pA.eval κ + 1) + pA.eval κ) (pD.eval κ) ≤
      pushExecFuel ((pushAbsorbAdvPoly pZ pA).eval κ) (pD.eval κ) := by
    refine pushExecFuel_mono ?_ le_rfl
    simp only [pushAbsorbAdvPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat]
    nlinarith
  exact pushAdvantage_compPushSim π φ S_D A Z pZ.eval pA.eval (hZ κ).2 (hA κ).2 (hD κ).2
    hf₁ hf₂ aux

/-- **Concrete dummy-adversary completeness (push semantics)**: simulating `pushDummyAdversary`
with budget `pD` and error `ε` yields `PushEmulatesWithin` with simulator overhead
`pushCompSimPoly pD` and error `ε (pushAbsorbAdvPoly pZ pA)`. -/
theorem PushEmulatesDummyWithin.pushEmulatesWithin {π : PushProtocol PIn POut NIn₁ NOut₁}
    {φ : PushProtocol PIn POut NIn₂ NOut₂} {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : PushEmulatesDummyWithin π φ pD ε) :
    PushEmulatesWithin π φ (pushCompSimPoly pD)
      (fun pA pZ => ε (pushAbsorbAdvPoly pZ pA)) := by
  obtain ⟨S_D, hD, hadv⟩ := h
  intro AIn AOut A pA hA
  refine ⟨compPushSim S_D A pA.eval, (2 * pA + 3) * (pA + pD), compPushSim_polyBounded hD hA,
    simPolyBound_pushCompSim pD pA, fun Z pZ hZ κ aux fuel hf => ?_⟩
  rw [pushAdvantage_compPushSim_poly π φ hD hA hZ κ aux hf]
  exact hadv (absorbPushAdv A Z pZ.eval) (pushAbsorbAdvPoly pZ pA)
    (absorbPushAdv_polyBounded hA hZ) κ aux _ le_rfl

/-- **Concrete general-to-dummy reduction (push semantics)**: `PushEmulatesWithin π φ g ε` implies
`PushEmulatesDummyWithin π φ g (fun pZ => ε 0 pZ)` since `pushDummyAdversary` has budget `0`. -/
theorem PushEmulatesWithin.pushEmulatesDummyWithin {π : PushProtocol PIn POut NIn₁ NOut₁}
    {φ : PushProtocol PIn POut NIn₂ NOut₂} {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : PushEmulatesWithin π φ g ε) :
    PushEmulatesDummyWithin π φ g (fun pZ => ε 0 pZ) := by
  obtain ⟨S_D, pD, hD, hDg, hadv⟩ :=
    h NIn₁ NOut₁ (pushDummyAdversary NIn₁ NOut₁) 0 (pushDummyAdversary_polyBounded NIn₁ NOut₁)
  have hle : ∀ κ, pD.eval κ ≤ g.eval κ := fun κ => by
    simpa only [Polynomial.eval_zero, add_zero] using hDg κ
  refine ⟨S_D, hD.mono hle, fun Z pZ hZ κ aux fuel hf => hadv Z pZ hZ κ aux fuel ?_⟩
  simpa only [Polynomial.eval_zero, Nat.zero_max] using
    (pushExecFuel_mono le_rfl (hle κ)).trans hf

/-- **Asymptotic dummy-adversary lemma (push semantics)**: `PushEmulates π φ` holds if and only if
`PushEmulatesDummy π φ` holds (statistical, call-bounded, unbounded-local-computation single-token
push runtime). -/
theorem pushEmulates_iff_pushEmulatesDummy (π : PushProtocol PIn POut NIn₁ NOut₁)
    (φ : PushProtocol PIn POut NIn₂ NOut₂) :
    PushEmulates π φ ↔ PushEmulatesDummy π φ := by
  constructor
  · intro h
    obtain ⟨S_D, pD, hD, hadv⟩ :=
      h NIn₁ NOut₁ (pushDummyAdversary NIn₁ NOut₁) 0 (pushDummyAdversary_polyBounded NIn₁ NOut₁)
    refine ⟨S_D, pD, hD, fun pZ => ?_⟩
    obtain ⟨ν, hν, hb⟩ := hadv pZ
    exact ⟨ν, hν, fun Z hZ κ aux fuel hf => hb Z hZ κ aux fuel (by simpa using hf)⟩
  · rintro ⟨S_D, pD, hD, hadv⟩ AIn AOut A pA hA
    refine ⟨compPushSim S_D A pA.eval, (2 * pA + 3) * (pA + pD),
      compPushSim_polyBounded hD hA, fun pZ => ?_⟩
    obtain ⟨ν, hν, hb⟩ := hadv (pushAbsorbAdvPoly pZ pA)
    refine ⟨ν, hν, fun Z hZ κ aux fuel hf => ?_⟩
    rw [pushAdvantage_compPushSim_poly π φ hD hA hZ κ aux hf]
    exact hb (absorbPushAdv A Z pZ.eval) (absorbPushAdv_polyBounded hA hZ) κ aux _ le_rfl

end DummyAdversary

/-! ### Inline sharp boundary-separation witnesses -/

section SeparationWitnesses

private def oneShotEnv {PIn POut AIn AOut : Type}
    (first : List Bool → EnvOutcome (pushEnvSig PIn POut AIn AOut))
    (decide : EnvDelivery (pushEnvSig PIn POut AIn AOut) → Bool) :
    PushEnvironment PIn POut AIn AOut :=
  fun _ => EnvComponent.ofPure Bool false fun d used =>
    match d, used with
    | .start aux, false => (first aux, true)
    | d, _ => (.decide (decide d), true)

private theorem oneShotEnv_polyBounded {PIn POut AIn AOut : Type}
    (first : List Bool → EnvOutcome (pushEnvSig PIn POut AIn AOut))
    (decide : EnvDelivery (pushEnvSig PIn POut AIn AOut) → Bool) :
    (oneShotEnv first decide).PolyBounded 1 := by
  intro _
  rw [Polynomial.eval_one]
  refine ⟨(EnvComponent.isBounded_ofPure _ _ _).mono (Nat.zero_le 1),
    fun k (used : Bool) => (if used then 0 else 1) ≤ k, fun _ hs => ?_, ?_⟩
  · supp_cases hs [oneShotEnv, EnvComponent.ofPure]
    simp
  · rintro k used d _ _ hk hmem
    cases d <;> cases used <;> supp_cases hmem [oneShotEnv, EnvComponent.ofPure]
    · cases first _ <;> simp_all
    all_goals trivial

private theorem eval_exec_pure_execSystem {PIn POut AIn AOut NIn NOut : Type}
    (P : PushComponent (pushProtoSig PIn POut NIn NOut))
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut))
    (e₀ : Z.State) (a₀ : A.State) (p₀ : P.State)
    (he : Z.init = pure e₀) (ha : A.init = pure a₀) (hp : P.init = pure p₀)
    (aux : List Bool) (fuel : ℕ) :
    (exec (execSystem P A Z) aux fuel).eval =
      ((runFrom (execSystem P A Z) fuel (SchedulerState.initial aux)
        ⟨e₀, fun i => PushRole.casesOn i a₀ p₀⟩).eval).map fun x => x.1.output.getD false := by
  rw [eval_exec, run, ProbComp.eval_map,
    eval_runFull_of_pure_init _ aux fuel ⟨e₀, fun i => PushRole.casesOn i a₀ p₀⟩ he
      (fun | .adv => ha | .proto => hp), PMF.map_comp]
  rfl

private theorem eval_coin_bind_eq_half {α β : Type} (g : Fin 2 → α) (p : ProbComp α)
    (k : α → ProbComp β) (out : β → Bool) (hp : p = g <$> ProbComp.unifFin 1)
    (hk : ∀ c : Fin 2, (k (g c)).eval.map out = PMF.pure (c == 0)) :
    ((p >>= k).eval.map out) true = 1 / 2 := by
  rw [hp, bind_map_left, ProbComp.eval_bind, PMF.map_bind]
  simp only [hk, ProbComp.eval_unifFin, PMF.bind_apply, PMF.uniformOfFintype_apply,
    Fintype.card_fin, tsum_fintype]
  simp [PMF.pure_apply, one_div]

private theorem exists_pure_of_isQueryBounded_zero {α : Type} {p : ProbComp α}
    (hp : p.IsQueryBounded 0) : ∃ r, p = pure r := by
  cases hp with | pure r _ => exact ⟨r, rfl⟩

/-- Sharp fuel-insufficiency separation witness: for a `0`-bounded simulator `sTrue`, at
`fuel = 4 < 5 = pushExecFuel 1 0`, `(πTrue, pushDummyAdversary)` times out (5 steps needed) while
`(φUnit, sTrue)` already decides `true` (3 steps), yielding advantage `1`; at
`fuel = 5 = pushExecFuel 1 0`, the advantage drops to `0`. -/
private example :
    let πTrue : PushProtocol Unit Unit Unit Bool :=
      fun _ => PushComponent.stateless fun _ => .emit .netReply true
    let φUnit : PushProtocol Unit Unit Unit Unit :=
      fun _ => PushComponent.stateless fun _ => .emit .netReply ()
    let sTrue : PushAdversary Unit Bool Unit Unit :=
      fun _ => PushComponent.stateless fun _ => .emit .advReply true
    let Z : PushEnvironment Unit Unit Unit Bool :=
      oneShotEnv (fun _ => .emit .advQuery ())
        (fun | .deliver ⟨.advReply, b⟩ => b | _ => false)
    sTrue.PolyBounded 0 ∧ pushExecFuel 1 0 = 5 ∧
      pushAdvantage πTrue φUnit (pushDummyAdversary Unit Bool) sTrue Z 0 [] 4 = 1 ∧
      pushAdvantage πTrue φUnit (pushDummyAdversary Unit Bool) sTrue Z 0 [] 5 = 0 := by
  intro πTrue φUnit sTrue Z
  have hCS : sTrue.PolyBounded 0 := fun _ => by
    rw [Polynomial.eval_zero]
    refine ⟨PushComponent.isBounded_ofPure _ _ _, fun _ _ => True, fun _ _ => trivial, ?_⟩
    rintro _ _ ⟨_ | _, _⟩ _ _ _ hm
    · trivial
    · supp_cases hm [sTrue, PushComponent.stateless, PushComponent.ofPure]
      trivial
  have hR4 : (pushExec πTrue (pushDummyAdversary Unit Bool) Z 0 [] 4).eval = PMF.pure false := by
    rw [pushExec, eval_exec_pure_execSystem _ _ _ false () () rfl rfl rfl]
    simp [runFrom_succ, step, execSystem, pushWiring, πTrue, pushDummyAdversary, Z, oneShotEnv,
      EnvComponent.ofPure, PushComponent.stateless, PushComponent.ofPure, SchedulerState.initial,
      ActiveToken.ofDest, PMF.pure_map]
  have hR5 : (pushExec πTrue (pushDummyAdversary Unit Bool) Z 0 [] 5).eval = PMF.pure true := by
    rw [pushExec, eval_exec_pure_execSystem _ _ _ false () () rfl rfl rfl]
    simp [runFrom_succ, step, execSystem, pushWiring, πTrue, pushDummyAdversary, Z, oneShotEnv,
      EnvComponent.ofPure, PushComponent.stateless, PushComponent.ofPure, SchedulerState.initial,
      ActiveToken.ofDest, PMF.pure_map]
  have hI : ∀ f, 3 ≤ f → (pushExec φUnit sTrue Z 0 [] f).eval = PMF.pure true := fun f hf => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hf
    rw [pushExec, eval_exec_pure_execSystem _ _ _ false () () rfl rfl rfl, runFrom_add]
    simp only [runFrom_succ, runFrom_zero, step, execSystem, pushWiring, sTrue, Z, oneShotEnv,
      EnvComponent.ofPure, PushComponent.stateless, PushComponent.ofPure, SchedulerState.initial,
      SchedulerState.stepEnv, SchedulerState.stepNode, ActiveToken.ofDest, Finset.notMem_empty,
      ↓reduceIte, pure_bind]
    rw [runFrom_of_output_isSome _ d rfl, ProbComp.eval_pure, PMF.pure_map]
    rfl
  refine ⟨hCS, rfl, ?_, ?_⟩
  · rw [pushAdvantage, hR4, hI 4 (by omega), ← NNReal.coe_inj, Game.coe_advantage]
    simp [Game.coe_succProbability]
  · rw [pushAdvantage, hR5, hI 5 (by omega), Game.advantage_self]

/-- Negative leak-everything separation witness (push-native: `.partyQuery b` directly pushes
`.netReply b` to the adversary): a protocol leaking its party input bit cannot `PushEmulates` a
protocol sending `.netReply ()`, because one `1`-bounded environment using `aux = [true]` vs.
`aux = [false]` forces total advantage at least `1` against every simulator. -/
private example :
    let πLeak : PushProtocol Bool Unit Unit Bool := fun _ => PushComponent.stateless fun
      | ⟨.partyQuery, b⟩ => .emit .netReply b
      | ⟨.netQuery, ()⟩ => .yield
    let φHide : PushProtocol Bool Unit Unit Unit := fun _ => PushComponent.stateless fun
      | ⟨.partyQuery, _⟩ => .emit .netReply ()
      | ⟨.netQuery, ()⟩ => .yield
    ¬ PushEmulates πLeak φHide := by
  intro πLeak φHide hEm
  obtain ⟨S, pS, _, hadv⟩ := (pushEmulates_iff_pushEmulatesDummy πLeak φHide).mp hEm
  obtain ⟨ν, hν, hb⟩ := hadv 1
  obtain ⟨κ, hκ⟩ := (negligible_iff ν).mp hν 0 (1 / 2) (by norm_num)
  have hlt : (ν κ : ℝ) < 1 / 2 := by
    exact_mod_cast (by simpa only [pow_zero, one_mul] using hκ κ le_rfl : ν κ < 1 / 2)
  let Z : PushEnvironment Bool Unit Unit Bool :=
    oneShotEnv (fun aux => .emit .partyQuery (aux.headD false))
      (fun | .deliver ⟨.advReply, b⟩ => b | _ => false)
  have hZ : Z.PolyBounded 1 := oneShotEnv_polyBounded _ _
  let fuel := pushExecFuel ((1 : Polynomial ℕ).eval κ) (pS.eval κ)
  have hf4 : 4 ≤ fuel := by
    simp only [fuel, Polynomial.eval_one, pushExecFuel, reactiveGlobalFuel]
    omega
  have hReal : ∀ b : Bool,
      (pushExec πLeak (pushDummyAdversary Unit Bool) Z κ [b] fuel).eval = PMF.pure b := fun b => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hf4
    rw [pushExec, eval_exec_pure_execSystem _ _ _ false () () rfl rfl rfl, hd, runFrom_add]
    simp only [runFrom_succ, runFrom_zero, step, execSystem, pushWiring, πLeak,
      pushDummyAdversary, Z, oneShotEnv, EnvComponent.ofPure, PushComponent.stateless,
      PushComponent.ofPure, SchedulerState.initial, SchedulerState.stepEnv, SchedulerState.stepNode,
      ActiveToken.ofDest, Finset.notMem_empty, ↓reduceIte, List.headD_cons, pure_bind]
    rw [runFrom_of_output_isSome _ d rfl, ProbComp.eval_pure, PMF.pure_map]
    rfl
  have hIdeal : (pushExec φHide S Z κ [true] fuel).eval =
      (pushExec φHide S Z κ [false] fuel).eval := by
    obtain ⟨d, hd⟩ : ∃ d, fuel = d + 1 + 1 := ⟨fuel - 2, by omega⟩
    let Sys := execSystem (φHide κ) (S κ) (Z κ)
    have hinit : (initSystem Sys).eval = (S κ).init.eval.bind fun sA =>
        (φHide κ).init.eval.map fun sP =>
          SystemState.mk (S := Sys) false (fun i => PushRole.casesOn i sA sP) :=
      (eval_initSystem_execSystem ..).trans
        ((congrArg (PMF.bind · _) (ProbComp.eval_pure false)).trans (PMF.pure_bind _ _))
    let ts₂ (b : Bool) := ((SchedulerState.initial [b]).stepEnv Sys.wiring
      (.emit .partyQuery b)).stepNode Sys.wiring .proto (.emit .netReply ())
    have h2 : ∀ (b : Bool) sA sP,
        runFrom Sys fuel (SchedulerState.initial [b]) ⟨false, fun i => PushRole.casesOn i sA sP⟩ =
        runFrom Sys d (ts₂ b)
          ((SystemState.mk (S := Sys) true (fun i => PushRole.casesOn i sA sP)).updateNode
            .proto sP) := fun b sA sP => by
      rw [hd, runFrom_succ_env_of_pure Sys (d + 1) rfl rfl rfl,
        runFrom_succ_node_of_pure Sys d rfl rfl (Finset.notMem_empty _) rfl]
      rfl
    change (exec Sys [true] fuel).eval = (exec Sys [false] fuel).eval
    simp only [eval_exec, eval_run, hinit, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.map _) (congrArg _ (funext fun sA => congrArg _ (funext fun sP => ?_)))
    rw [h2 true sA sP, h2 false sA sP]
    exact eval_runFrom_output_congr Sys d _ rfl rfl rfl
  have hT : (pushAdvantage πLeak φHide (pushDummyAdversary Unit Bool) S Z κ [true] fuel : ℝ) ≤
      ν κ := by exact_mod_cast hb Z hZ κ [true] fuel le_rfl
  have hF : (pushAdvantage πLeak φHide (pushDummyAdversary Unit Bool) S Z κ [false] fuel : ℝ) ≤
      ν κ := by exact_mod_cast hb Z hZ κ [false] fuel le_rfl
  rw [pushAdvantage, hReal true, Game.coe_advantage] at hT
  rw [pushAdvantage, hReal false, ← hIdeal, Game.coe_advantage] at hF
  simp only [Game.coe_succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one,
    Bool.true_eq_false, ENNReal.toReal_zero] at hT hF
  rcases abs_le.mp hT with ⟨_, hT2⟩
  rcases abs_le.mp hF with ⟨hF1, _⟩
  linarith

/-- Sharp simulator-budget separation witness: a protocol returning a fair coin on `.netQuery`
cannot be simulated over a deterministic `Unit`-returning protocol by any `0`-bounded
(deterministic) simulator with error `≤ 1 / 4`, whereas the `1`-bounded simulator `sCoin` achieves
advantage `0` against the one-shot distinguisher `Z` at `pushExecFuel 1 1` (`= 7`). -/
private example :
    let πCoin : PushProtocol Unit Unit Unit Bool := fun _ =>
      { State := Unit, init := pure ()
        handle := fun
          | ⟨.partyQuery, ()⟩, () => pure (.emit .partyReply (), ())
          | ⟨.netQuery, ()⟩, () =>
            (fun c : Fin 2 => (.emit .netReply (c == 0), ())) <$> ProbComp.unifFin 1 }
    let φDet : PushProtocol Unit Unit Unit Unit :=
      fun _ => PushComponent.stateless fun _ => .emit .netReply ()
    let sCoin : PushAdversary Unit Bool Unit Unit := fun _ =>
      { State := Unit, init := pure ()
        handle := fun
          | ⟨.advQuery, ()⟩, () =>
            (fun c : Fin 2 => (.emit .advReply (c == 0), ())) <$> ProbComp.unifFin 1
          | ⟨.netReply, ()⟩, () => pure (.yield, ()) }
    let Z : PushEnvironment Unit Unit Unit Bool :=
      oneShotEnv (fun _ => .emit .advQuery ())
        (fun | .deliver ⟨.advReply, b⟩ => b | _ => false)
    sCoin.PolyBounded 1 ∧
      pushAdvantage πCoin φDet (pushDummyAdversary Unit Bool) sCoin Z 0 [] (pushExecFuel 1 1) = 0 ∧
      ¬ PushEmulatesDummyWithin πCoin φDet 0 (fun _ _ => 1 / 4) := by
  intro πCoin φDet sCoin Z
  have hCoin : (pushExec πCoin (pushDummyAdversary Unit Bool) Z 0 [] 5).eval true = 1 / 2 := by
    let Sys := execSystem (πCoin 0) (pushDummyAdversary Unit Bool 0) (Z 0)
    rw [pushExec, eval_exec_pure_execSystem _ _ _ false () () rfl rfl rfl]
    change ((runFrom Sys 5 _ _).eval.map _) true = 1 / 2
    rw [runFrom_succ_env_of_pure Sys 4 rfl rfl rfl,
      runFrom_succ_node_of_pure Sys 3 rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_node Sys 2 rfl rfl (Finset.notMem_empty _)]
    refine eval_coin_bind_eq_half (fun c => (.emit .netReply (c == 0), ())) _ _ _ rfl fun c => ?_
    rw [runFrom_succ_node_of_pure Sys 1 rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_env_of_pure Sys 0 rfl rfl rfl, runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl
  have hSim : (pushExec φDet sCoin Z 0 [] 5).eval true = 1 / 2 := by
    let Sys := execSystem (φDet 0) (sCoin 0) (Z 0)
    rw [pushExec, eval_exec_pure_execSystem _ _ _ false () () rfl rfl rfl]
    change ((runFrom Sys 5 _ _).eval.map _) true = 1 / 2
    rw [runFrom_succ_env_of_pure Sys 4 rfl rfl rfl,
      runFrom_succ_node Sys 3 rfl rfl (Finset.notMem_empty _)]
    refine eval_coin_bind_eq_half (fun c => (.emit .advReply (c == 0), ())) _ _ _ rfl fun c => ?_
    rw [runFrom_succ_env_of_pure Sys 2 rfl rfl rfl, runFrom_of_output_isSome Sys 2 rfl,
      ProbComp.eval_pure, PMF.pure_map]
    rfl
  have hsC0 : (sCoin 0).CascadeBounded (pushAdvCascadeSpec ..) 0 :=
    ⟨fun _ _ => True, fun _ _ => trivial, fun {_ _ inp _ _} _ hm => by
      rcases inp with ⟨_ | _, _⟩
      · trivial
      · supp_cases hm [sCoin]
        trivial⟩
  have hsB : sCoin.PolyBounded 1 := fun _ => by
    rw [Polynomial.eval_one]
    refine ⟨⟨.pure () 1, fun ⟨p, _⟩ () => ?_⟩, hsC0.mono (Nat.zero_le 1)⟩
    cases p
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbComp.isQueryBounded_unifFin 1)
    · exact .pure _ 1
  have hZ1 : Z.PolyBounded 1 := oneShotEnv_polyBounded _ _
  have hZE : (Z 0).EmitBounded 1 := by simpa only [Polynomial.eval_one] using (hZ1 0).2
  have hDC : (pushDummyAdversary Unit Bool 0).CascadeBounded (pushAdvCascadeSpec ..) 0 := by
    simpa only [Polynomial.eval_zero] using (pushDummyAdversary_polyBounded Unit Bool 0).2
  refine ⟨hsB, ?_, fun ⟨S, hS, hadv⟩ => ?_⟩
  · rw [pushAdvantage, pushExec, pushExec,
      eval_exec_execSystem_eq_of_fuel (f₂ := 5) _ _ _ hZE hDC (by decide) (by decide),
      eval_exec_execSystem_eq_of_fuel (f₂ := 5) _ _ _ hZE hsC0 (by decide) (by decide),
      ← NNReal.coe_inj, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
    change |((pushExec πCoin (pushDummyAdversary Unit Bool) Z 0 [] 5).eval true).toReal -
      ((pushExec φDet sCoin Z 0 [] 5).eval true).toReal| = 0
    rw [hCoin, hSim, sub_self, abs_zero]
  · have hS0 : (S 0).IsBounded 0 := by simpa only [Polynomial.eval_zero] using (hS 0).1
    obtain ⟨r, hr⟩ := exists_pure_of_isQueryBounded_zero (by
      simpa using isQueryBounded_run (execSystem (φDet 0) (S 0) (Z 0)) [] 5
        (EnvComponent.isBounded_ofPure _ _ _)
        (fun | .adv => hS0 | .proto => PushComponent.isBounded_ofPure _ _ _))
    have hle : (pushAdvantage πCoin φDet (pushDummyAdversary Unit Bool) S Z 0 [] 5 : ℝ) ≤ 1 / 4 :=
      by exact_mod_cast hadv Z 1 hZ1 0 [] 5 (by simp [pushExecFuel, reactiveGlobalFuel])
    rw [pushAdvantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      hCoin, pushExec, eval_exec, hr, ProbComp.eval_pure, PMF.pure_map, PMF.pure_apply,
      show ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 by norm_num] at hle
    rcases r with _ | (_ | _) <;> simp at hle <;> norm_num at hle

end SeparationWitnesses

end Cslib.Crypto.Protocols.UC.TypedPush
