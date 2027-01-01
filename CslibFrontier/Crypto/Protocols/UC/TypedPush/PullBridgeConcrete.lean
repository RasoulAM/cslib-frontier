/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridge
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Sampling Budgets and Completion for `UC.TypedPush.PullBridge`

This module equips the statically typed pull-to-push bridge
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`) with its first concrete
non-asymptotic layer: reachable-run sampling-call budgets (`isQueryBounded_run_ucTypedPushSystem`)
and zero-timeout completion at a sufficient scheduler step budget
(`ucPullBridgeFuel`, `eval_run_ucTypedPushSystem_none_eq_zero`; original library
infrastructure, no cited theorem).

Timeout-game transfers, single-session composition, and fuel/fractional sharpness separations are
deferred to follow-up layers so game and timeout constructors can be reconciled with
`#13235` under one shared interface.

## Model and scope

* **Sufficient scheduler step budget (`ucPullBridgeFuel`):**
  `ucPullBridgeFuel bZ tA := 2 * bZ * (tA + 1) + 1` packages a sufficient scheduler step budget
  for `eval_run_ucTypedPushSystem` when the environment makes at most `bZ` external queries and
  each adversary activation makes at most `tA` external queries. This is a sufficient budget rather
  than a per-instance minimum (for example, a pure deciding environment finishes in `1` step even
  when admissible `bZ = 1, tA = 1` gives `5`). Private coin draws happen inside a single
  activation and do not consume additional scheduler steps (`ProbOracleComp.IsQueryBounded`).
* **Reachable-run sampling budgets:** `ucEnvComp` and `ucAdvComp` store arbitrary continuations in
  their state types, so `TypedPush.isQueryBounded_run` cannot apply directly. Instead, via
  `UC.isCostBounded_advance`, `UC.mem_support_advance_wait_isCostBounded`
  (`CslibFrontier/Crypto/Protocols/UC/PullAdvance.lean`), and
  `OracleComp.IsCostBounded.bind_on_support`
  (`CslibFrontier/Languages/Probabilistic/QueryCount/Support.lean`), `isBounded_ucProtoComp`
  preserves protocol sampling budgets with zero overhead, `isQueryBounded_ucEnvComp_handle` and
  `isQueryBounded_ucAdvComp_handle` bound one step and preserve continuation budgets, and
  `isQueryBounded_run_ucTypedPushSystem` bounds the total sampling calls of any `fuel`-step run.
* **Completion at sufficient fuel:** `eval_run_ucTypedPushSystem_none_eq_zero` certifies zero
  timeout probability `(run (ucTypedPushSystem π A C Z κ) z fuel).eval none = 0` once
  `ucPullBridgeFuel bZ tA ≤ fuel`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.ucPullBridgeFuel`: sufficient pull-to-push scheduler step
  budget `2 * bZ * (tA + 1) + 1`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.extBounded_of_total`: every total-call bound on a
  `ProbOracleComp` implies the same external-query bound.
* `Cslib.Crypto.Protocols.UC.TypedPush.ucPullBridgeFuel_mono`: monotonicity of
  `ucPullBridgeFuel` in both the environment and adversary external-query bounds.
* `Cslib.Crypto.Protocols.UC.TypedPush.isBounded_ucProtoComp`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_ucEnvComp_handle`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_ucAdvComp_handle`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_step_ucTypedPushSystem`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_ucTypedPushSystem`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_ucTypedPushSystem_of_inv`: component-level
  and single-step preservation, plus reachable-run and invariant-guarded sampling budgets for
  `ucTypedPushSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_ucTypedPushSystem_none_eq_zero`: zero timeout
  probability once `fuel` meets the sufficient scheduler budget `ucPullBridgeFuel bZ tA`.
* `Cslib.Crypto.Protocols.UC.TypedPush.le_of_isQueryBounded_sampleList`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_backdoor_of_compose`: sampling-count lower
  bound for `BitString.sampleList` and backdoor query-bound extraction through
  `hybridWrap.comp corruptRouter`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_init_ucTypedPush_pure`,
  `Cslib.Crypto.Protocols.UC.TypedPush.runFrom_party_round`,
  `Cslib.Crypto.Protocols.UC.TypedPush.runFrom_adv_round`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_runFrom_proto_two_eq_none`: deterministic
  initialization, exact 2-step party-query / 4-step single-hop adversary-query round reductions,
  and 2-step protocol-query timeout tail for `ucTypedPushSystem`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

section Budgets

/-- Every total-call bound on a `ProbOracleComp` implies the same external-query bound (private
coin draws are uncharged by `ProbOracleComp.IsQueryBounded`). -/
theorem extBounded_of_total {ι α : Type} {spec : ι → Type} {p : ProbOracleComp spec α}
    {t : ℕ} (h : OracleComp.IsQueryBounded p t) : ProbOracleComp.IsQueryBounded p t :=
  h.of_le fun q => by cases q <;> simp

/-- Sufficient scheduler step budget `2 * bZ * (tA + 1) + 1` guaranteeing zero timeout probability
in `eval_run_ucTypedPushSystem` when the environment makes at most `bZ` external queries and each
adversary activation makes at most `tA` external queries (private draws inside an activation do
not consume extra scheduler steps). -/
@[expose] def ucPullBridgeFuel (bZ tA : ℕ) : ℕ :=
  2 * bZ * (tA + 1) + 1

/-- `ucPullBridgeFuel` is monotone in both the environment and adversary external-query bounds. -/
theorem ucPullBridgeFuel_mono {b₁ b₂ t₁ t₂ : ℕ} (hb : b₁ ≤ b₂) (ht : t₁ ≤ t₂) :
    ucPullBridgeFuel b₁ t₁ ≤ ucPullBridgeFuel b₂ t₂ :=
  Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) (Nat.succ_le_succ ht))

/-- Wrapping a `tP`-call-bounded protocol in `ucProtoComp` preserves the sampling budget `tP` with
zero overhead for every static corruption set `C`. -/
theorem isBounded_ucProtoComp {n : ℕ} {In Out NetQ NetR : Type}
    {π : UC.Protocol n In Out NetQ NetR} {κ tP : ℕ} {C : Finset (Fin n)}
    (hπ : (π κ C).IsBounded tP) :
    (ucProtoComp π κ C).IsBounded tP := by
  refine ⟨hπ.1, fun ⟨p, q⟩ sP => ?_⟩
  cases p
  · rcases q with ⟨i, x⟩
    simp only [ucProtoComp, bind_pure_comp, OracleComp.isCostBounded_map_iff]
    refine Machine.isQueryBounded_closeProgram ?_
    by_cases hi : i ∈ C
    · rw [UC.corruptRouter_handle_inl_of_mem _ _ hi]
      exact .pure _ tP
    · rw [UC.corruptRouter_handle_inl_of_notMem _ _ hi]
      exact hπ.2 (.inl (i, x)) sP
  · simp only [ucProtoComp, bind_pure_comp, OracleComp.isCostBounded_map_iff]
    refine Machine.isQueryBounded_closeProgram ?_
    rcases q with ⟨i, x⟩ | q
    · by_cases hi : i ∈ C
      · rw [UC.corruptRouter_handle_inr_inl_of_mem _ _ hi]
        uc_norm
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hπ.2 (.inl (i, x)) sP)
      · rw [UC.corruptRouter_handle_inr_inl_of_notMem _ _ hi]
        exact .pure _ tP
    · rw [UC.corruptRouter_handle_inr_inr]
      uc_norm
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hπ.2 (.inr q) sP)

/-- Single-activation sampling bound and continuation-budget preservation for `ucEnvComp Z κ`:
whenever a `.start` delivery supplies a `tZ`-bounded environment run and any saved continuation is
`tZ`-bounded, handling `d` makes at most `tZ` sampling calls and every reachable next continuation
remains `tZ`-bounded. -/
theorem isQueryBounded_ucEnvComp_handle {n : ℕ} {In Out AdvQ AdvR : Type}
    {Z : UC.Environment n In Out AdvQ AdvR} {κ tZ : ℕ}
    {d : EnvDelivery (ucEnvSig n In Out AdvQ AdvR)}
    {sE : Option (UCEnvCont n In Out AdvQ AdvR)}
    (hstart : ∀ z, d = .start z → OracleComp.IsQueryBounded (Z κ z) tZ)
    (hsE : ∀ q cont, sE = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) :
    ((ucEnvComp Z κ).handle d sE).IsQueryBounded tZ ∧
      ∀ y ∈ ((ucEnvComp Z κ).handle d sE).eval.support,
        ∀ q cont, y.2 = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ := by
  have h_adv {prog : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool}
      (hp : OracleComp.IsQueryBounded prog tZ) :
      (ucEnvAction <$> UC.advance prog).IsQueryBounded tZ ∧
        ∀ y ∈ (ucEnvAction <$> UC.advance prog).eval.support,
          ∀ q cont, y.2 = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ := by
    refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (UC.isCostBounded_advance hp),
      fun y hy q cont hcont => ?_⟩
    supp_cases hy with ⟨cs, hcs, rfl⟩
    cases cs with
    | done b => simp [ucEnvAction] at hcont
    | wait q' k =>
      have ⟨rfl, hk⟩ : q' = q ∧ HEq k cont := by
        rcases q' with p | q' <;>
          simpa only [ucEnvAction, Option.some.injEq, Sigma.mk.injEq] using hcont
      cases eq_of_heq hk
      exact fun r => ((UC.mem_support_advance_wait_isCostBounded hp hcs).2 r).mono (Nat.sub_le _ 1)
  have h_pure :
      (pure (EnvOutcome.decide false, sE) :
        ProbComp (EnvOutcome (ucEnvSig n In Out AdvQ AdvR) ×
          Option (UCEnvCont n In Out AdvQ AdvR))).IsQueryBounded tZ ∧
      ∀ y ∈ (pure (EnvOutcome.decide false, sE) :
        ProbComp (EnvOutcome (ucEnvSig n In Out AdvQ AdvR) ×
          Option (UCEnvCont n In Out AdvQ AdvR))).eval.support,
        ∀ q cont, y.2 = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ :=
    ⟨.pure _ tZ, fun y hy q cont hcont => by
      supp_cases hy
      exact hsE q cont hcont⟩
  rcases d with z | ⟨p, m⟩ | _
  · exact h_adv (hstart z rfl)
  · cases p <;> rcases sE with _ | ⟨_ | _, cont⟩ <;>
      first | exact h_adv (hsE _ _ rfl m) | exact h_pure
  · exact h_pure

/-- Single-activation sampling bound and continuation-budget preservation for `ucAdvComp A κ C`:
when `(A κ C).IsBounded tA` and any suspended continuation is `tA`-bounded, handling `inp` makes
at most `tA` sampling calls and every reachable next continuation remains `tA`-bounded. -/
theorem isQueryBounded_ucAdvComp_handle {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR} {κ tA : ℕ} {C : Finset (Fin n)}
    (hA : (A κ C).IsBounded tA)
    (inp : PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State)
    (hsA : ∀ cont, sA = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA) :
    ((ucAdvComp A κ C).handle inp sA).IsQueryBounded tA ∧
      ∀ y ∈ ((ucAdvComp A κ C).handle inp sA).eval.support,
        ∀ cont, y.2 = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA := by
  have h_adv {sub : ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ)
      (UC.RoutedNetR Out NetR)) (AdvR × (A κ C).State)}
      (hsub : OracleComp.IsQueryBounded sub tA) :
      (ucAdvAction (AdvQ := AdvQ) <$> UC.advance sub).IsQueryBounded tA ∧
        ∀ y ∈ (ucAdvAction (AdvQ := AdvQ) <$> UC.advance sub).eval.support,
          ∀ cont, y.2 = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA := by
    refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (UC.isCostBounded_advance hsub),
      fun y hy cont hcont => ?_⟩
    supp_cases hy with ⟨cs, hcs, rfl⟩
    cases cs with
    | done res =>
      cases res
      simp [ucAdvAction] at hcont
    | wait rq k =>
      simp only [ucAdvAction, UCAdvState.waiting.injEq] at hcont
      subst hcont
      exact fun rr =>
        ((UC.mem_support_advance_wait_isCostBounded hsub hcs).2 rr).mono (Nat.sub_le _ 1)
  have h_pure :
      (pure (PushOutcome.yield, sA) :
        ProbComp (PushOutcome (ucAdvSig n In Out NetQ NetR AdvQ AdvR) ×
          UCAdvState n In Out NetQ NetR AdvR (A κ C).State)).IsQueryBounded tA ∧
      ∀ y ∈ (pure (PushOutcome.yield, sA) :
        ProbComp (PushOutcome (ucAdvSig n In Out NetQ NetR AdvQ AdvR) ×
          UCAdvState n In Out NetQ NetR AdvR (A κ C).State)).eval.support,
        ∀ cont, y.2 = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA :=
    ⟨.pure _ tA, fun y hy cont hcont => by
      supp_cases hy
      exact hsA cont hcont⟩
  rcases inp with ⟨p, m⟩
  cases p <;> cases sA
  · exact h_adv (hA.2 m _)
  · exact h_pure
  · exact h_pure
  · exact h_adv (hsA _ rfl m)

/-- Single-step sampling bound and reachable-state invariant preservation for
`ucTypedPushSystem π A C Z κ`: from any reachable `(ts, st)` whose saved continuations are bounded
by `tZ` and `tA`, one scheduler step makes at most `max tZ (max tA tP)` sampling calls and
preserves the reachability invariant on every supported successor. -/
theorem isQueryBounded_step_ucTypedPushSystem {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : UC.Protocol n In Out NetQ NetR} {A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {C : Finset (Fin n)} {Z : UC.Environment n In Out AdvQ AdvR} {κ tP tA tZ : ℕ}
    {z : List Bool} (hπ : (π κ C).IsBounded tP) (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ)
    (x : SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR) ×
      SystemState (ucTypedPushSystem π A C Z κ))
    (hx : (∀ z', x.1.token = .env (.start z') → z' = z) ∧
      (∀ q cont, x.2.env = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) ∧
      (∀ cont, x.2.node .adv = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA)) :
    (step (ucTypedPushSystem π A C Z κ) x.1 x.2).IsQueryBounded (max tZ (max tA tP)) ∧
      ∀ y ∈ (step (ucTypedPushSystem π A C Z κ) x.1 x.2).eval.support,
        (∀ z', y.1.token = .env (.start z') → z' = z) ∧
        (∀ q cont, y.2.env = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) ∧
        (∀ cont, y.2.node .adv = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA) := by
  rcases x with ⟨ts, st⟩
  rcases hx with ⟨hts, hE, hAdv⟩
  cases ho : ts.output with
  | some b =>
    simp only [step, ho]
    exact ⟨.pure _ _, fun y hy => by
      supp_cases hy
      exact ⟨hts, hE, hAdv⟩⟩
  | none =>
    cases ht : ts.token with
    | env d =>
      have he := isQueryBounded_ucEnvComp_handle (Z := Z) (κ := κ) (tZ := tZ)
        (fun z' hd => (hts z' (ht.trans (congrArg ActiveToken.env hd))) ▸ hZ) hE
      simp only [step, ho, ht, bind_pure_comp]
      refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (he.1.mono (by omega)), fun y hy => ?_⟩
      supp_cases hy with ⟨⟨o, e'⟩, hsup, rfl⟩
      refine ⟨fun z' hz => ?_, he.2 _ hsup, hAdv⟩
      cases o with
      | decide _ => exact hts z' hz
      | emit p _ =>
        cases p <;> simp [ucTypedPushSystem, execSystem, typed_push_simps, pushWiring,
          ActiveToken.ofDest] at hz
    | node i inp =>
      by_cases hhal : i ∈ ts.halted
      · simp only [step, ho, ht, hhal, ↓reduceIte]
        exact ⟨.pure _ _, fun y hy => by
          supp_cases hy
          exact ⟨fun _ hz => by simp at hz, hE, hAdv⟩⟩
      · have hns : ∀ (j : PushRole) (o : PushOutcome (ucNodeSig n In Out NetQ NetR AdvQ AdvR j))
            (z' : List Bool), (ts.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) j o).token ≠
              .env (.start z') := fun j o z' => by
          cases o with
          | yield | halt => simp [typed_push_simps]
          | emit p _ => cases j <;> cases p <;> simp [typed_push_simps, ucWiring, pushWiring,
              ActiveToken.ofDest]
        simp only [step, ho, ht, hhal, ↓reduceIte, bind_pure_comp]
        cases i with
        | proto =>
          refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr
            (((isBounded_ucProtoComp hπ).2 inp (st.node .proto)).mono (by omega)), fun y hy => ?_⟩
          supp_cases hy with ⟨⟨o, sP'⟩, _, rfl⟩
          exact ⟨fun z' hz => absurd hz (hns .proto o z'), hE, hAdv⟩
        | adv =>
          have ha := isQueryBounded_ucAdvComp_handle hA inp (st.node .adv) hAdv
          refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (ha.1.mono (by omega)),
            fun y hy => ?_⟩
          supp_cases hy with ⟨⟨o, sA'⟩, hsup, rfl⟩
          exact ⟨fun z' hz => absurd hz (hns .adv o z'), hE, ha.2 _ hsup⟩

/-- **Reachable-run sampling budget for `ucTypedPushSystem`:** when `π κ C`, `A κ C`, and `Z κ z`
are call-bounded by `tP`, `tA`, and `tZ`, every `fuel`-step run of `ucTypedPushSystem π A C Z κ`
makes at most `tA + tP + fuel * max tZ (max tA tP)` sampling calls, for every `fuel : ℕ`
(including partial fuel below `ucPullBridgeFuel`). -/
theorem isQueryBounded_run_ucTypedPushSystem {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : UC.Protocol n In Out NetQ NetR} {A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {C : Finset (Fin n)} {Z : UC.Environment n In Out AdvQ AdvR} {κ tP tA tZ : ℕ}
    {z : List Bool} (hπ : (π κ C).IsBounded tP) (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).IsQueryBounded
      (tA + tP + fuel * max tZ (max tA tP)) := by
  let S := ucTypedPushSystem π A C Z κ
  have hinit : (initSystem S).IsQueryBounded (tA + tP) := by
    unfold initSystem
    dsimp only [FinEnum.card, FinEnum.equiv]
    refine ((OracleComp.IsCostBounded.pure _ 0).bind fun _ => ?_).mono (Nat.zero_add _).le
    rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
    have ha : ((S.comp (pushRoleEquivFin2.symm 0)).init).IsQueryBounded tA :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr hA.1
    have hp : ((S.comp (pushRoleEquivFin2.symm (Fin.succ 0))).init).IsQueryBounded tP := hπ.1
    simpa only [Nat.add_zero] using (ha.bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (hp.bind fun _ =>
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ 0))).bind fun _ => .pure _ 0
  have hiter : ∀ (f : ℕ) (x : SchedulerState _ _ × SystemState S),
      (∀ z', x.1.token = .env (.start z') → z' = z) ∧
      (∀ q cont, x.2.env = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) ∧
      (∀ cont, x.2.node .adv = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA) →
      (runFrom S f x.1 x.2).IsQueryBounded (f * max tZ (max tA tP)) := by
    intro f
    induction f with
    | zero => exact fun _ _ => by simpa only [typed_push_simps, Nat.zero_mul] using .pure _ 0
    | succ f ih =>
      intro x hx
      rw [runFrom_succ]
      have hst := isQueryBounded_step_ucTypedPushSystem hπ hA hZ x hx
      exact (hst.1.bind_on_support fun y hy =>
        ih y (hst.2 y (by rwa [ProbComp.support_eval]))).mono (by rw [Nat.succ_mul, Nat.add_comm])
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (hinit.bind_on_support fun st₀ hst₀ => hiter fuel (SchedulerState.initial z, st₀) ?_)
  rw [← ProbComp.support_eval, eval_init_ucTypedPushSystem] at hst₀
  supp_cases hst₀ with ⟨sA, _, sP, _, rfl⟩
  exact ⟨fun _ h => (EnvDelivery.start.inj (ActiveToken.env.inj h)).symm,
    fun _ _ h => (by cases h), fun _ h => (by cases h)⟩

section InvariantBudgets

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  {π : UC.Protocol n In Out NetQ NetR} {A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR}
  {C : Finset (Fin n)} {Z : UC.Environment n In Out AdvQ AdvR} {κ tP tA tZ : ℕ} {z : List Bool}

private theorem isQueryBounded_ucAdvComp_handle_of_inv {R : UC.RoutedNetR Out NetR → Prop}
    {AdvInv : ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
      (AdvR × (A κ C).State) → Prop}
    (hAHandle : ∀ q sA, AdvInv (((A κ C).handle q).run sA))
    (hAdv : ∀ prog, AdvInv prog → (UC.advance prog).IsQueryBounded tA ∧
      ∀ cs ∈ (UC.advance prog).eval.support, ∀ rq cont, cs = .wait rq cont →
        ∀ rr, R rr → AdvInv (cont rr))
    (inp : PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State)
    (hR : ∀ rr, inp = ⟨.netReply, rr⟩ → R rr)
    (hsA : ∀ cont, sA = .waiting cont → ∀ rr, R rr → AdvInv (cont rr)) :
    ((ucAdvComp A κ C).handle inp sA).IsQueryBounded tA ∧
      ∀ y ∈ ((ucAdvComp A κ C).handle inp sA).eval.support,
        ∀ cont, y.2 = .waiting cont → ∀ rr, R rr → AdvInv (cont rr) := by
  have hstep {prog} (hp : AdvInv prog) :
      (ucAdvAction (AdvQ := AdvQ) <$> UC.advance prog).IsQueryBounded tA ∧
        ∀ y ∈ (ucAdvAction (AdvQ := AdvQ) <$> UC.advance prog).eval.support,
          ∀ cont, y.2 = .waiting cont → ∀ rr, R rr → AdvInv (cont rr) :=
    ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (hAdv prog hp).1, fun y hy c hc => by
      supp_cases hy with ⟨cs, hcs, rfl⟩
      rcases cs with ⟨_, _⟩ | ⟨rq, k⟩
      · exact absurd hc (by simp [ucAdvAction])
      · exact (UCAdvState.waiting.inj hc) ▸ (hAdv prog hp).2 _ hcs rq k rfl⟩
  rcases inp with ⟨_ | _, m⟩ <;> cases sA
  all_goals try exact ⟨.pure _ _, fun _ hy c hc =>
    hsA c ((congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hy)).symm.trans hc)⟩
  · exact hstep (hAHandle m _)
  · exact hstep (hsA _ rfl m (hR m rfl))

private abbrev PushInv (π : UC.Protocol n In Out NetQ NetR)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n))
    (Z : UC.Environment n In Out AdvQ AdvR) (κ tZ : ℕ) (z : List Bool)
    (InvP : (π κ C).State → Prop) (R : UC.RoutedNetR Out NetR → Prop)
    (AdvInv : ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
      (AdvR × (A κ C).State) → Prop)
    (x : SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR) ×
      SystemState (ucTypedPushSystem π A C Z κ)) : Prop :=
  (∀ z', x.1.token = .env (.start z') → z' = z) ∧
  (∀ q cont, x.2.env = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) ∧
  (∀ cont, x.2.node .adv = .waiting cont → ∀ rr, R rr → AdvInv (cont rr)) ∧
  InvP (x.2.node .proto) ∧ (∀ rr, x.1.token = .node .adv ⟨PushAdvIn.netReply, rr⟩ → R rr)

private theorem isQueryBounded_step_ucTypedPushSystem_of_inv (InvP : (π κ C).State → Prop)
    (R : UC.RoutedNetR Out NetR → Prop)
    (AdvInv : ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
      (AdvR × (A κ C).State) → Prop)
    (hπ : (π κ C).IsBounded tP)
    (hπParty : ∀ p sP, InvP sP → ∀ y ∈ (Machine.closeProgram
      (((UC.corruptRouter C (π κ C)).handle (.inl p)).run sP)).eval.support, InvP y.2)
    (hπNet : ∀ rq sP, InvP sP → ∀ y ∈ (Machine.closeProgram
      (((UC.corruptRouter C (π κ C)).handle (.inr rq)).run sP)).eval.support, InvP y.2 ∧ R y.1)
    (hAHandle : ∀ q sA, AdvInv (((A κ C).handle q).run sA))
    (hAdv : ∀ prog, AdvInv prog → (UC.advance prog).IsQueryBounded tA ∧
      ∀ cs ∈ (UC.advance prog).eval.support, ∀ rq cont, cs = .wait rq cont →
        ∀ rr, R rr → AdvInv (cont rr))
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (ts st)
    (hx : PushInv π A C Z κ tZ z InvP R AdvInv (ts, st)) :
    (step (ucTypedPushSystem π A C Z κ) ts st).IsQueryBounded (max tZ (max tA tP)) ∧
      ∀ y ∈ (step (ucTypedPushSystem π A C Z κ) ts st).eval.support,
        PushInv π A C Z κ tZ z InvP R AdvInv y := by
  let S := ucTypedPushSystem π A C Z κ
  rcases hx with ⟨hts, hE, hAdvS, hP, htok⟩
  cases ho : ts.output with
  | some b => exact ⟨by simpa only [step, ho] using .pure _ _, fun y hy =>
      (PMF.mem_support_pure_iff _ _).mp (by simpa only [step, ho, ProbComp.eval_pure] using hy) ▸
        ⟨hts, hE, hAdvS, hP, htok⟩⟩
  | none =>
    cases ht : ts.token with
    | env d =>
      have he := isQueryBounded_ucEnvComp_handle (Z := Z) (κ := κ) (tZ := tZ)
        (fun z' hd => (hts z' (ht.trans (congrArg ActiveToken.env hd))) ▸ hZ) hE
      simp only [step, ho, ht, bind_pure_comp]
      refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (he.1.mono (by omega)), fun y hy => ?_⟩
      supp_cases hy with ⟨⟨o, e'⟩, hsup, rfl⟩
      cases o with
      | decide _ => exact ⟨hts, he.2 _ hsup, hAdvS, hP, fun rr hr => htok rr (ht.symm ▸ hr)⟩
      | emit p _ => exact ⟨fun _ hz => by cases p <;> simp [ucTypedPushSystem, execSystem,
          typed_push_simps, pushWiring, ActiveToken.ofDest] at hz, he.2 _ hsup, hAdvS, hP,
        fun _ hr => by cases p <;> simp [ucTypedPushSystem, execSystem, typed_push_simps,
          pushWiring, ActiveToken.ofDest] at hr⟩
    | node i inp =>
      by_cases hhal : i ∈ ts.halted
      · simp only [step, ho, ht, hhal, ↓reduceIte]
        exact ⟨.pure _ _, fun y hy => (PMF.mem_support_pure_iff _ _).mp hy ▸
          ⟨fun _ hz => by simp at hz, hE, hAdvS, hP, fun _ hr => by simp at hr⟩⟩
      · have hns (j : PushRole) (o : PushOutcome (ucNodeSig n In Out NetQ NetR AdvQ AdvR j)) :
            (∀ z', (ts.stepNode S.wiring j o).token ≠ .env (.start z')) ∧ (j = .adv → ∀ rr,
              (ts.stepNode S.wiring j o).token ≠ .node .adv ⟨PushAdvIn.netReply, rr⟩) := by
          cases o with
          | yield | halt => simp [typed_push_simps]
          | emit p _ => cases j <;> cases p <;> simp [S, ucTypedPushSystem, execSystem,
              typed_push_simps, pushWiring, ActiveToken.ofDest]
        simp only [step, ho, ht, hhal, ↓reduceIte, bind_pure_comp]
        cases i with
        | proto =>
          refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr
            (((isBounded_ucProtoComp hπ).2 inp (st.node .proto)).mono (by omega)), fun y hy => ?_⟩
          supp_cases hy with ⟨⟨o, sP'⟩, hsup, rfl⟩
          rcases inp with ⟨_ | _, q⟩ <;>
            supp_cases hsup [S, ucTypedPushSystem, execSystem, ucProtoComp] with ⟨w, hw, hmk⟩ <;>
            cases hmk
          · exact ⟨fun z' hz => absurd hz ((hns .proto _).1 z'), hE, hAdvS, hπParty q _ hP w hw,
              fun _ hr => by simp [ucTypedPushSystem, execSystem, typed_push_simps, pushWiring,
                ActiveToken.ofDest] at hr⟩
          · obtain ⟨hP', hR⟩ := hπNet q _ hP w hw
            refine ⟨fun z' hz => absurd hz ((hns .proto _).1 z'), hE, hAdvS, hP', fun _ hr => ?_⟩
            simp only [ucTypedPushSystem, execSystem, typed_push_simps, pushWiring,
              ActiveToken.ofDest] at hr
            cases hr
            exact hR
        | adv =>
          have ha := isQueryBounded_ucAdvComp_handle_of_inv hAHandle hAdv inp (st.node .adv)
            (fun rr h => htok rr (ht.trans (congrArg (ActiveToken.node PushRole.adv) h))) hAdvS
          refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (ha.1.mono (by omega)),
            fun y hy => ?_⟩
          supp_cases hy with ⟨⟨o, sA'⟩, hsup, rfl⟩
          exact ⟨fun z' hz => absurd hz ((hns .adv o).1 z'), hE, ha.2 _ hsup, hP,
            fun rr hr => absurd hr ((hns .adv o).2 rfl rr)⟩

/-- **Invariant-guarded reachable-run sampling budget for `ucTypedPushSystem`:** when `π κ C`
preserves `InvP` and emits only `R`-satisfying routed network replies, and `A κ C` satisfies an
`advance`-preserved budget invariant `AdvInv` guarded on `R`-satisfying replies, every `fuel`-step
run of `ucTypedPushSystem π A C Z κ` makes at most `tA + tP + fuel * max tZ (max tA tP)` calls. -/
theorem isQueryBounded_run_ucTypedPushSystem_of_inv (InvP : (π κ C).State → Prop)
    (R : UC.RoutedNetR Out NetR → Prop)
    (AdvInv : ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
      (AdvR × (A κ C).State) → Prop)
    (hπ : (π κ C).IsBounded tP) (hπInit : ∀ sP ∈ (π κ C).init.eval.support, InvP sP)
    (hπParty : ∀ p sP, InvP sP → ∀ y ∈ (Machine.closeProgram
      (((UC.corruptRouter C (π κ C)).handle (.inl p)).run sP)).eval.support, InvP y.2)
    (hπNet : ∀ rq sP, InvP sP → ∀ y ∈ (Machine.closeProgram
      (((UC.corruptRouter C (π κ C)).handle (.inr rq)).run sP)).eval.support, InvP y.2 ∧ R y.1)
    (hAInit : (A κ C).init.IsQueryBounded tA)
    (hAHandle : ∀ q sA, AdvInv (((A κ C).handle q).run sA))
    (hAdv : ∀ prog, AdvInv prog → (UC.advance prog).IsQueryBounded tA ∧
      ∀ cs ∈ (UC.advance prog).eval.support, ∀ rq cont, cs = .wait rq cont →
        ∀ rr, R rr → AdvInv (cont rr))
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).IsQueryBounded
      (tA + tP + fuel * max tZ (max tA tP)) := by
  let S := ucTypedPushSystem π A C Z κ
  have hinit : (initSystem S).IsQueryBounded (tA + tP) := by
    unfold initSystem
    dsimp only [FinEnum.card, FinEnum.equiv]
    refine ((OracleComp.IsCostBounded.pure _ 0).bind fun _ => ?_).mono (Nat.zero_add _).le
    rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
    exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr hAInit).bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (hπ.1.bind fun _ =>
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ 0))).bind (fun _ => .pure _ 0)
      |>.mono (by omega)
  have hiter : ∀ f x, PushInv π A C Z κ tZ z InvP R AdvInv x →
      (runFrom S f x.1 x.2).IsQueryBounded (f * max tZ (max tA tP)) := fun f => by
    induction f with
    | zero => exact fun _ _ => by simpa only [typed_push_simps, Nat.zero_mul] using .pure _ 0
    | succ f ih =>
      rintro ⟨ts, st⟩ hx
      rw [runFrom_succ]
      have hst := isQueryBounded_step_ucTypedPushSystem_of_inv InvP R AdvInv hπ hπParty hπNet
        hAHandle hAdv hZ ts st hx
      exact (hst.1.bind_on_support fun y hy => ih y (hst.2 y (by rwa [ProbComp.support_eval]))).mono
        (by rw [Nat.succ_mul, Nat.add_comm])
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr (hinit.bind_on_support fun st₀ hst₀ =>
    hiter fuel (SchedulerState.initial z, st₀) ?_)
  rw [← ProbComp.support_eval, eval_init_ucTypedPushSystem] at hst₀
  supp_cases hst₀ with ⟨_, _, sP, hsP, rfl⟩
  exact ⟨fun _ h => (EnvDelivery.start.inj (ActiveToken.env.inj h)).symm, fun _ _ h => (by cases h),
    fun _ h => (by cases h), hπInit sP hsP, fun _ h => (by cases h)⟩

end InvariantBudgets

/-- Once `fuel` meets `ucPullBridgeFuel bZ tA`, the timeout probability of `ucTypedPushSystem`
is exactly zero. -/
theorem eval_run_ucTypedPushSystem_none_eq_zero {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval none = 0 := by
  rw [eval_run_ucTypedPushSystem π A C Z κ z hZ hA hfuel, PMF.map_apply]
  simp

/-- Any query-count bound on `BitString.sampleList n` is at least `n`. -/
theorem le_of_isQueryBounded_sampleList :
    ∀ n m, (Cslib.BitString.sampleList n).IsQueryBounded m → n ≤ m
  | 0, _, _ => Nat.zero_le _
  | n + 1, m, hm => by
    rw [Cslib.BitString.sampleList, ProbComp.uniform, ProbComp.unifFin,
      PFunctor.FreeM.map_eq_map, bind_map_left] at hm
    simp only [bind_pure_comp, OracleComp.query] at hm
    obtain ⟨h1, hc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hm
    have hrec := le_of_isQueryBounded_sampleList n (m - 1)
      ((OracleComp.isCostBounded_map_iff _ _ _).mp (hc 0))
    omega

/-- A state-uniform `Machine.IsBounded B` bound on `(hybridWrap M).comp (corruptRouter C P)`
forces every backdoor query on the subroutine `P` in any state `(sH, sR)` to be `B`-bounded. -/
theorem isQueryBounded_backdoor_of_compose {n B : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type} {C : Finset (Fin n)}
    (M : UC.Machine (UC.partySpec n SubIn SubOut) (UC.protocolSpec n In Out NetQ NetR))
    (P : UC.Machine OracleSpec.empty (UC.protocolSpec n SubIn SubOut NQ NR))
    (hb : ((UC.hybridWrap M).comp (UC.corruptRouter C P)).IsBounded B)
    (sH : M.State) (sR : P.State) (q : NQ) :
    (UC.Machine.closeProgram ((P.handle (.inr q)).run sR)).IsQueryBounded B := by
  let Q {α} (p : ProbOracleComp OracleSpec.empty α) := (UC.Machine.closeProgram p).IsQueryBounded B
  have hmap {α β} (f : α → β) {p : ProbOracleComp OracleSpec.empty α} (h : Q (f <$> p)) : Q p :=
    (OracleComp.isCostBounded_map_iff f _ B).mp (UC.Machine.closeProgram_map f p ▸ h)
  have h1 : Q ((UC.corruptRouter C P).runFrom
      (((UC.hybridWrap (NR := UC.RoutedNetR SubOut NR) M).handle
        (.inr (.inr (.inr q)))).run sH) sR) :=
    hmap (Equiv.prodAssoc _ _ _)
      (UC.Machine.isQueryBounded_closeProgram (hb.2 (.inr (.inr (.inr q))) (sH, sR)))
  have h2 := (congrArg (fun p => Q ((UC.corruptRouter C P).runFrom p sR))
    (UC.hybridWrap_handle_inr_inr (NR := UC.RoutedNetR SubOut NR) M (.inr q) sH)).mp h1
  have h3 := hmap _ ((congrArg Q (UC.Machine.runFrom_map (UC.corruptRouter C P) _ _ sR)).mp h2)
  have h4 : Q (((Sum.inr : NR → UC.RoutedNetR SubOut NR) <$> P.handle (.inr q)).run sR) :=
    (congrArg Q (UC.Machine.runFrom_query (UC.corruptRouter C P) (.inr (.inr q)) sR)).mp h3
  rw [StateT.run_map] at h4
  exact hmap _ h4

end Budgets

section PureSteps

private theorem closeProgram_bind_of_pure {α β : Type}
    {p : ProbOracleComp OracleSpec.empty α} {v : α} (hp : p = pure v) (g : α → β) :
    (Machine.closeProgram p >>= fun y => pure (g y)) = pure (g v) := by
  rw [hp, Machine.closeProgram_pure, pure_bind]

/-- When both `(A κ C).init` and `(π κ C).init` are `pure`, `initSystem` of
`ucTypedPushSystem π A C Z κ` evaluates to the corresponding point mass with `none` environment
state and `.idle` adversary state. -/
theorem eval_init_ucTypedPush_pure {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : UC.Protocol n In Out NetQ NetR} {A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {C : Finset (Fin n)} {Z : UC.Environment n In Out AdvQ AdvR} {κ : ℕ}
    {sA : (A κ C).State} {sP : (π κ C).State}
    (hA : (A κ C).init = pure sA) (hP : (π κ C).init = pure sP) :
    (initSystem (ucTypedPushSystem π A C Z κ)).eval =
      PMF.pure ⟨none, fun i => PushRole.casesOn i (.idle sA) sP⟩ := by
  rw [eval_init_ucTypedPushSystem, hA, hP]
  simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]

/-- Deterministic 2-step party-query round in `ucTypedPushSystem`: when the environment emits
`.partyQuery (i, x)` purely and the corruption-routed protocol answers purely with `(o, sP')`,
`runFrom` advances by `2` scheduler steps directly to the `.partyReply o` delivery state. -/
theorem runFrom_party_round {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : UC.Protocol n In Out NetQ NetR} {A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {C : Finset (Fin n)} {Z : UC.Environment n In Out AdvQ AdvR} {κ f : ℕ}
    {ts : SchedulerState (ucEnvSig n In Out AdvQ AdvR)
      (ucNodeSig n In Out NetQ NetR AdvQ AdvR)}
    {st : SystemState (ucTypedPushSystem π A C Z κ)}
    {d : EnvDelivery (ucEnvSig n In Out AdvQ AdvR)}
    {i : Fin n} {x : In} {o : Option Out} {sP' : (π κ C).State}
    {cont : Option Out → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool}
    (ho : ts.output = none) (hh : ts.halted = ∅) (ht : ts.token = .env d)
    (hE : (ucTypedPushSystem π A C Z κ).env.handle d st.env =
      pure (.emit .partyQuery (i, x), some ⟨.inl (i, x), cont⟩))
    (hP : ((UC.corruptRouter C (π κ C)).handle (.inl (i, x))).run (st.node .proto) =
      pure (o, sP')) :
    runFrom (ucTypedPushSystem π A C Z κ) (f + 2) ts st =
      runFrom (ucTypedPushSystem π A C Z κ) f
        ((ts.stepEnv (ucWiring n In Out NetQ NetR AdvQ AdvR) (.emit .partyQuery (i, x)))
          |>.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) .proto (.emit .partyReply o))
        ({ st with env := (some ⟨.inl (i, x), cont⟩ :
            Option (UCEnvCont n In Out AdvQ AdvR)) }.updateNode .proto sP') := by
  let S := ucTypedPushSystem π A C Z κ
  let st1 : SystemState S :=
    { st with env := (some ⟨.inl (i, x), cont⟩ : Option (UCEnvCont n In Out AdvQ AdvR)) }
  have hPc : (S.comp .proto).handle ⟨.partyQuery, (i, x)⟩ (st1.node .proto) =
      pure (.emit PushProtoOut.partyReply o, (sP' : (S.comp .proto).State)) :=
    closeProgram_bind_of_pure hP fun y =>
      ((PushOutcome.emit PushProtoOut.partyReply y.1 :
        PushOutcome (ucProtoSig n In Out NetQ NetR)), y.2)
  rw [runFrom_succ_env_of_pure S (f + 1) ho ht hE,
    runFrom_succ_node_of_pure S f (st := st1) (by simp [ho]) rfl (by simp [hh]) hPc]
  rfl

/-- Deterministic 4-step single-hop adversary-query round in `ucTypedPushSystem`: when the
environment emits `.advQuery q` purely, the idle adversary issues a single routed network query `rq`
with continuation `k`, the corruption-routed protocol answers purely with `(rr, sP')`, and `k rr`
returns purely with `(r, sA')`, `runFrom` advances by `4` scheduler steps directly to the
`.advReply r` delivery state. -/
theorem runFrom_adv_round {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : UC.Protocol n In Out NetQ NetR} {A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {C : Finset (Fin n)} {Z : UC.Environment n In Out AdvQ AdvR} {κ f : ℕ}
    {ts : SchedulerState (ucEnvSig n In Out AdvQ AdvR)
      (ucNodeSig n In Out NetQ NetR AdvQ AdvR)}
    {st : SystemState (ucTypedPushSystem π A C Z κ)}
    {d : EnvDelivery (ucEnvSig n In Out AdvQ AdvR)}
    {q : AdvQ} {rq : UC.RoutedNetQ n In NetQ} {rr : UC.RoutedNetR Out NetR} {r : AdvR}
    {sA sA' : (A κ C).State} {sP' : (π κ C).State}
    {cont : AdvR → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool}
    {k : UC.RoutedNetR Out NetR →
      ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
        (AdvR × (A κ C).State)}
    (ho : ts.output = none) (hh : ts.halted = ∅) (ht : ts.token = .env d)
    (hAs : st.node .adv = .idle sA)
    (hE : (ucTypedPushSystem π A C Z κ).env.handle d st.env =
      pure (.emit .advQuery q, some ⟨.inr q, cont⟩))
    (hA1 : ((A κ C).handle q).run sA =
      PFunctor.FreeM.bind (OracleComp.query (Sum.inr rq)) k)
    (hP : ((UC.corruptRouter C (π κ C)).handle (.inr rq)).run (st.node .proto) = pure (rr, sP'))
    (hA2 : k rr = pure (r, sA')) :
    runFrom (ucTypedPushSystem π A C Z κ) (f + 4) ts st =
      runFrom (ucTypedPushSystem π A C Z κ) f
        ((((ts.stepEnv (ucWiring n In Out NetQ NetR AdvQ AdvR) (.emit .advQuery q))
          |>.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) .adv (.emit .netQuery rq))
          |>.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) .proto (.emit .netReply rr))
          |>.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) .adv (.emit .advReply r))
        (({ st with env := (some ⟨.inr q, cont⟩ :
            Option (UCEnvCont n In Out AdvQ AdvR)) }.updateNode .adv
          (.idle sA')).updateNode .proto sP') := by
  let S := ucTypedPushSystem π A C Z κ
  let wA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State := .waiting k
  let st1 : SystemState S :=
    { st with env := (some ⟨.inr q, cont⟩ : Option (UCEnvCont n In Out AdvQ AdvR)) }
  let st2 : SystemState S := st1.updateNode .adv wA
  let st3 : SystemState S := st2.updateNode .proto sP'
  have hAc1 : (S.comp .adv).handle ⟨PushAdvIn.advQuery, q⟩ (st1.node .adv) =
      pure (.emit .netQuery rq, wA) := by
    have h1 : st1.node .adv = .idle sA := hAs
    rw [h1]
    change ucAdvAction <$> UC.advance (((A κ C).handle q).run sA) = _
    rw [hA1, UC.advance_query, map_pure]
    rfl
  have hPc : (S.comp .proto).handle ⟨PushProtoIn.netQuery, rq⟩ (st2.node .proto) =
      pure (.emit PushProtoOut.netReply rr, (sP' : (S.comp .proto).State)) :=
    closeProgram_bind_of_pure hP fun y =>
      ((PushOutcome.emit PushProtoOut.netReply y.1 :
        PushOutcome (ucProtoSig n In Out NetQ NetR)), y.2)
  have hAc2 : (S.comp .adv).handle ⟨PushAdvIn.netReply, rr⟩ (st3.node .adv) =
      pure (.emit .advReply r, .idle sA') := by
    change ucAdvAction <$> UC.advance (k rr) = _
    rw [hA2, UC.advance_pure, map_pure]
    rfl
  rw [runFrom_succ_env_of_pure S (f + 3) ho ht hE,
    runFrom_succ_node_of_pure S (f + 2) (st := st1) (by simp [ho]) rfl (by simp [hh]) hAc1,
    runFrom_succ_node_of_pure S (f + 1) (st := st2) (by simp [ho]) rfl (by simp [hh]) hPc,
    runFrom_succ_node_of_pure S f (st := st3) (by simp [ho]) rfl (by simp [hh]) hAc2]
  refine congrArg (runFrom S f _) (congrArg (SystemState.mk _) ?_)
  funext i
  cases i <;> rfl

/-- With `2` scheduler steps left and an undecided token directed to `.proto` with no halted node,
`ucTypedPushSystem` always returns output `none` (`.proto` replies to `.adv`, which consumes the
final step without reaching `.env`). -/
theorem eval_runFrom_proto_two_eq_none {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ)
    (ts : SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR))
    (st : SystemState (ucTypedPushSystem π A C Z κ)) (rq : UC.RoutedNetQ n In NetQ)
    (ho : ts.output = none) (ht : ts.token = .node .proto ⟨.netQuery, rq⟩) (hh : ts.halted = ∅) :
    (runFrom (ucTypedPushSystem π A C Z κ) 2 ts st).eval.map (fun x => x.1.output) =
      PMF.pure none := by
  let S := ucTypedPushSystem π A C Z κ
  obtain ⟨p, hp⟩ : ∃ p : ProbComp (UC.RoutedNetR Out NetR × (S.comp .proto).State),
      (S.comp .proto).handle ⟨.netQuery, rq⟩ (st.node .proto) =
        p >>= fun y => pure (.emit .netReply y.1, y.2) := ⟨_, rfl⟩
  rw [runFrom_succ_node S 1 ho ht (by simp [hh]), hp, bind_assoc, ProbComp.eval_bind, PMF.map_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun y _ => ?_
  rw [pure_bind, runFrom_succ_node S 0
      (ts := SchedulerState.stepNode S.wiring .proto ts (.emit .netReply y.1))
      (i := .adv) (input := ⟨.netReply, y.1⟩) ho rfl
      (by simp [SchedulerState.stepNode, hh]),
    ProbComp.eval_bind, PMF.map_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨outA, _⟩ _ => ?_
  cases outA <;> simp [runFrom_zero, SchedulerState.stepNode, ho]

end PureSteps

end Cslib.Crypto.Protocols.UC.TypedPush
