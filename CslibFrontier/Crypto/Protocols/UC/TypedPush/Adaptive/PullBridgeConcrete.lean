/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Sampling Budgets for `UC.TypedPush.Adaptive.PullBridge`

This module equips the statically typed snapshot-adaptive pull-to-push bridge
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/PullBridge.lean`) with protocol-generic
reachable-run sampling-call budgets, mirroring the static-corruption layer of
`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridgeConcrete.lean` (original library
infrastructure, no cited theorem).

The sufficient scheduler step budget `ucPullBridgeFuel` and zero-timeout completion
`eval_run_adaptiveTypedPushSystem_none_eq_zero` already live in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridgeConcrete.lean` and
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/PullBridge.lean`, respectively, and are not
duplicated here.

## Model and scope

* **Reachable-run sampling budgets:** Because `adaptiveEnvComp` and `adaptiveAdvComp` store
  arbitrary continuations in their state types, `TypedPush.isQueryBounded_run` cannot apply
  directly. Using `UC.isCostBounded_advance`, `UC.mem_support_advance_wait_isCostBounded`,
  `UC.adaptiveRouter_isBounded`, and `OracleComp.IsCostBounded.bind_on_support`,
  `isQueryBounded_adaptiveEnvComp_handle` and `isQueryBounded_adaptiveAdvComp_handle` bound one
  activation and preserve continuation budgets, `isQueryBounded_step_adaptiveTypedPushSystem`
  preserves the reachable-state invariant across one scheduler step, and
  `isQueryBounded_run_adaptiveTypedPushSystem` bounds the total sampling calls of any `fuel`-step
  run (including partial fuel below `ucPullBridgeFuel`) in every `UC.CorruptionMode` and for every
  `UC.PartyMemory` discipline.
* **Cost notion and embedding boundary:** Hypotheses use `Machine.IsBounded` and
  `OracleComp.IsQueryBounded` (charging `1` per private sampling call and `1` per external oracle
  query); conclusions bound sampling calls of the resulting `ProbComp`. All results apply strictly
  to the embedded pull-model wrappers of `adaptiveTypedPushSystem` (not arbitrary native
  `PushComponent` adversaries or `EnvComponent` environments, and not Canetti's ITM UC model), and
  make no PPT or Word-RAM running-time claim.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_adaptiveEnvComp_handle`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_adaptiveAdvComp_handle`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_step_adaptiveTypedPushSystem`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_adaptiveTypedPushSystem`: component-level
  and single-step budget preservation, plus the all-fuel reachable-run sampling-call budget for
  `adaptiveTypedPushSystem`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

section Budgets

private theorem advance_map_bounded {ι α β : Type} {spec : ι → Type} {t : ℕ}
    {prog : ProbOracleComp spec α} (hp : OracleComp.IsQueryBounded prog t)
    (f : UC.CompStep spec α → β) (P : β → Prop)
    (hdone : ∀ a, P (f (.done a)))
    (hwait : ∀ q k, (∀ r, OracleComp.IsQueryBounded (k r) t) → P (f (.wait q k))) :
    (f <$> UC.advance prog).IsQueryBounded t ∧
      ∀ y ∈ (f <$> UC.advance prog).eval.support, P y := by
  refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (UC.isCostBounded_advance hp),
    fun y hy => ?_⟩
  supp_cases hy with ⟨cs, hcs, rfl⟩
  cases cs with
  | done a => exact hdone a
  | wait q k =>
    exact hwait q k fun r =>
      ((UC.mem_support_advance_wait_isCostBounded hp hcs).2 r).mono (Nat.sub_le _ 1)

private theorem pure_bounded_inv {α : Type} (x : α) (t : ℕ) {P : α → Prop} (hx : P x) :
    (pure x : ProbComp α).IsQueryBounded t ∧ ∀ y ∈ (pure x : ProbComp α).eval.support, P y :=
  ⟨.pure _ t, fun _ hy => by
    supp_cases hy
    exact hx⟩

/-- Single-activation sampling bound and continuation-budget preservation for
`adaptiveEnvComp Z κ`: whenever a `.start` delivery supplies a `tZ`-bounded environment run and any
saved continuation is `tZ`-bounded, handling `d` makes at most `tZ` sampling calls and every
reachable next continuation remains `tZ`-bounded. -/
theorem isQueryBounded_adaptiveEnvComp_handle {n : ℕ} {In Out AdvQ AdvR : Type}
    {Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR} {κ tZ : ℕ}
    {d : EnvDelivery (adaptiveEnvSig n In Out AdvQ AdvR)}
    {sE : Option (AdaptiveEnvCont n In Out AdvQ AdvR)}
    (hstart : ∀ z, d = .start z → OracleComp.IsQueryBounded (Z κ z) tZ)
    (hsE : ∀ q cont, sE = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) :
    ((adaptiveEnvComp Z κ).handle d sE).IsQueryBounded tZ ∧
      ∀ y ∈ ((adaptiveEnvComp Z κ).handle d sE).eval.support,
        ∀ q cont, y.2 = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ := by
  have ha {p : ProbOracleComp (UC.adaptiveExecSpec n In Out AdvQ AdvR) Bool}
      (hp : OracleComp.IsQueryBounded p tZ) := advance_map_bounded hp adaptiveEnvAction
    (fun y => ∀ q cont, y.2 = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ)
    (fun _ _ _ h => by cases h) fun q' k hk q cont h => by
      have ⟨rfl, heq⟩ : q' = q ∧ HEq k cont := by
        cases q' <;> simpa only [adaptiveEnvAction, Option.some.injEq, Sigma.mk.injEq] using h
      exact eq_of_heq heq ▸ hk
  have hp := pure_bounded_inv (EnvOutcome.decide (sig := adaptiveEnvSig n In Out AdvQ AdvR) false,
    sE) tZ (P := fun y => ∀ q c, y.2 = some ⟨q, c⟩ → ∀ r, OracleComp.IsQueryBounded (c r) tZ) hsE
  rcases d with z | ⟨_ | _, m⟩ | _ <;> try exact hp
  · exact ha (hstart z rfl)
  · rcases m with o | C <;> rcases sE with _ | ⟨(_ | _) | _, _⟩ <;>
      first | exact ha (hsE _ _ rfl o) | exact ha (hsE _ _ rfl C) | exact hp
  · rcases sE with _ | ⟨_ | _, _⟩ <;> first | exact ha (hsE _ _ rfl m) | exact hp

/-- Single-activation sampling bound and continuation-budget preservation for
`adaptiveAdvComp A κ`: when `(A.machine κ).IsBounded tA` and any suspended continuation is
`tA`-bounded, handling `inp` makes at most `tA` sampling calls and every reachable next
continuation remains `tA`-bounded. -/
theorem isQueryBounded_adaptiveAdvComp_handle {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
    {A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR} {κ tA : ℕ}
    (hA : (A.machine κ).IsBounded tA)
    (inp : PortInput (adaptiveAdvSig n In Out NetQ NetR View AdvQ AdvR))
    (sA : AdaptiveAdvState n In Out NetQ NetR View AdvR (A.machine κ).State)
    (hsA : ∀ cont, sA = .waiting cont → ∀ nr, OracleComp.IsQueryBounded (cont nr) tA) :
    ((adaptiveAdvComp A κ).handle inp sA).IsQueryBounded tA ∧
      ∀ y ∈ ((adaptiveAdvComp A κ).handle inp sA).eval.support,
        ∀ cont, y.2 = .waiting cont → ∀ nr, OracleComp.IsQueryBounded (cont nr) tA := by
  have ha {sub : ProbOracleComp
      (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
      (AdvR × (A.machine κ).State)} (hs : OracleComp.IsQueryBounded sub tA) :=
    advance_map_bounded hs (adaptiveAdvAction (AdvQ := AdvQ))
      (fun y => ∀ c, y.2 = .waiting c → ∀ nr, OracleComp.IsQueryBounded (c nr) tA)
      (fun ⟨_, _⟩ _ h => by cases h) fun _ _ hk _ h => by
        cases h
        exact hk
  have hp := pure_bounded_inv
    (PushOutcome.yield (sig := adaptiveAdvSig n In Out NetQ NetR View AdvQ AdvR), sA) tA
    (P := fun y => ∀ c, y.2 = .waiting c → ∀ nr, OracleComp.IsQueryBounded (c nr) tA) hsA
  rcases inp with ⟨_ | _, m⟩ <;> cases sA <;>
    first | exact ha (hA.2 m _) | exact ha (hsA _ rfl m) | exact hp

/-- Single-step sampling bound and reachable-state invariant preservation for
`adaptiveTypedPushSystem mode P A Z κ`: from any configuration `x` whose `.start` token (if any)
carries `z` and whose saved continuations are bounded by `tZ` and `tA`, one scheduler step makes at
most `max tZ (max tA tP)` sampling calls and preserves the invariant on every supported
successor. -/
theorem isQueryBounded_step_adaptiveTypedPushSystem
    {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type} {mode : UC.CorruptionMode}
    {P : UC.AdaptiveProtocol n In Out NetQ NetR View}
    {A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR}
    {Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR} {κ tP tA tZ : ℕ} {z : List Bool}
    (hP : (P.machine κ).IsBounded tP) (hA : (A.machine κ).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ)
    (x : SchedulerState (adaptiveEnvSig n In Out AdvQ AdvR)
        (adaptiveNodeSig n In Out NetQ NetR View AdvQ AdvR) ×
      SystemState (adaptiveTypedPushSystem mode P A Z κ))
    (hx : (∀ z', x.1.token = .env (.start z') → z' = z) ∧
      (∀ q cont, x.2.env = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) ∧
      (∀ cont, x.2.node .adv = .waiting cont → ∀ nr, OracleComp.IsQueryBounded (cont nr) tA)) :
    (step (adaptiveTypedPushSystem mode P A Z κ) x.1 x.2).IsQueryBounded
        (max tZ (max tA tP)) ∧
      ∀ y ∈ (step (adaptiveTypedPushSystem mode P A Z κ) x.1 x.2).eval.support,
        (∀ z', y.1.token = .env (.start z') → z' = z) ∧
        (∀ q cont, y.2.env = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) ∧
        (∀ cont, y.2.node .adv = .waiting cont → ∀ nr, OracleComp.IsQueryBounded (cont nr) tA) := by
  rcases x with ⟨ts, st⟩
  rcases hx with ⟨hts, hE, hAdv⟩
  cases ho : ts.output with
  | some _ =>
    simp only [step, ho]
    exact pure_bounded_inv (ts, st) _ ⟨hts, hE, hAdv⟩
  | none =>
    cases ht : ts.token with
    | env d =>
      obtain ⟨hb, hsup⟩ := isQueryBounded_adaptiveEnvComp_handle (Z := Z) (κ := κ)
        (fun z' hd => (hts z' (ht.trans (congrArg ActiveToken.env hd))) ▸ hZ) hE
      simp only [step, ho, ht, bind_pure_comp]
      refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (hb.mono (by omega)), fun _ hy => ?_⟩
      supp_cases hy with ⟨⟨o, _⟩, hs, rfl⟩
      refine ⟨fun z' hz => ?_, hsup _ hs, hAdv⟩
      cases o with
      | decide _ => exact hts z' hz
      | emit p _ => cases p <;> simp [adaptiveTypedPushSystem, execSystem, typed_push_simps,
          pushWiring, ActiveToken.ofDest] at hz
    | node i inp =>
      by_cases hh : i ∈ ts.halted
      · simp only [step, ho, ht, hh, ↓reduceIte]
        exact ⟨.pure _ _, fun _ hy => by
          supp_cases hy
          exact ⟨fun _ hz => by simp at hz, hE, hAdv⟩⟩
      have hns (j : PushRole) (o : PushOutcome (adaptiveNodeSig n In Out NetQ NetR View AdvQ
          AdvR j)) (z' : List Bool) :
          (ts.stepNode (adaptiveWiring n In Out NetQ NetR View AdvQ AdvR) j o).token ≠
            .env (.start z') := by
        cases o with
        | emit p _ =>
          cases j <;> cases p <;> simp [typed_push_simps, pushWiring, ActiveToken.ofDest]
        | _ => simp [typed_push_simps]
      simp only [step, ho, ht, hh, ↓reduceIte, bind_pure_comp]
      cases i with
      | proto =>
        have hR := (UC.adaptiveRouter_isBounded mode P κ (A.initial κ) hP).2
        have hpb : ((adaptiveProtoComp mode P κ (A.initial κ)).handle inp
            (st.node .proto)).IsQueryBounded tP := by
          rcases inp with ⟨_ | _, _⟩ <;>
            simp only [adaptiveProtoComp, adaptiveClosedProtoComp, bind_pure_comp,
              OracleComp.isCostBounded_map_iff] <;>
            exact Machine.isQueryBounded_closeProgram (hR _ _)
        refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (hpb.mono (by omega)), fun _ hy => ?_⟩
        supp_cases hy with ⟨⟨o, _⟩, _, rfl⟩
        exact ⟨fun z' hz => absurd hz (hns .proto o z'), hE, hAdv⟩
      | adv =>
        obtain ⟨hb, hsup⟩ := isQueryBounded_adaptiveAdvComp_handle hA inp (st.node .adv) hAdv
        refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (hb.mono (by omega)), fun _ hy => ?_⟩
        supp_cases hy with ⟨⟨o, _⟩, hs, rfl⟩
        exact ⟨fun z' hz => absurd hz (hns .adv o z'), hE, hsup _ hs⟩

/-- **Reachable-run sampling budget for `adaptiveTypedPushSystem`:** when `P.machine κ`,
`A.machine κ`, and `Z κ z` are total-call-bounded by `tP`, `tA`, and `tZ` (counting both private
sampling calls and external queries), every `fuel`-step run of
`adaptiveTypedPushSystem mode P A Z κ` makes at most `tA + tP + fuel * max tZ (max tA tP)`
sampling calls, in every `UC.CorruptionMode` and for every `fuel : ℕ` (including partial fuel below
`ucPullBridgeFuel`). -/
theorem isQueryBounded_run_adaptiveTypedPushSystem
    {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
    {P : UC.AdaptiveProtocol n In Out NetQ NetR View}
    {A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR}
    {Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR} {κ tP tA tZ : ℕ} {z : List Bool}
    (mode : UC.CorruptionMode)
    (hP : (P.machine κ).IsBounded tP) (hA : (A.machine κ).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem mode P A Z κ) z fuel).IsQueryBounded
      (tA + tP + fuel * max tZ (max tA tP)) := by
  let S := adaptiveTypedPushSystem mode P A Z κ
  have hinit : (initSystem S).IsQueryBounded (tA + tP) := by
    unfold initSystem
    dsimp only [FinEnum.card, FinEnum.equiv]
    refine ((OracleComp.IsCostBounded.pure _ 0).bind fun _ => ?_).mono (Nat.zero_add _).le
    rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
    have ha : ((S.comp (pushRoleEquivFin2.symm 0)).init).IsQueryBounded tA :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr hA.1
    have hp : ((S.comp (pushRoleEquivFin2.symm (Fin.succ 0))).init).IsQueryBounded tP :=
      (UC.adaptiveRouter_isBounded mode P κ (A.initial κ) hP).1
    simpa only [Nat.add_zero] using (ha.bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (hp.bind fun _ =>
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ 0))).bind fun _ => .pure _ 0
  have hiter (f : ℕ) : ∀ x : SchedulerState _ _ × SystemState S,
      (∀ z', x.1.token = .env (.start z') → z' = z) ∧
      (∀ q cont, x.2.env = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) ∧
      (∀ cont, x.2.node .adv = .waiting cont → ∀ nr, OracleComp.IsQueryBounded (cont nr) tA) →
      (runFrom S f x.1 x.2).IsQueryBounded (f * max tZ (max tA tP)) := by
    induction f with
    | zero => exact fun _ _ => by simpa only [typed_push_simps, Nat.zero_mul] using .pure _ 0
    | succ f ih =>
      intro x hx
      rw [runFrom_succ]
      obtain ⟨hb, hinv⟩ := isQueryBounded_step_adaptiveTypedPushSystem hP hA hZ x hx
      exact (hb.bind_on_support fun y hy =>
        ih y (hinv y (by rwa [ProbComp.support_eval]))).mono (by rw [Nat.succ_mul, Nat.add_comm])
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (hinit.bind_on_support fun st₀ hst₀ => hiter fuel (SchedulerState.initial z, st₀) ?_)
  rw [← ProbComp.support_eval, eval_init_adaptiveTypedPushSystem] at hst₀
  supp_cases hst₀ with ⟨_, _, _, _, rfl⟩
  exact ⟨fun _ h => (EnvDelivery.start.inj (ActiveToken.env.inj h)).symm,
    (fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩

end Budgets

end Cslib.Crypto.Protocols.UC.TypedPush
