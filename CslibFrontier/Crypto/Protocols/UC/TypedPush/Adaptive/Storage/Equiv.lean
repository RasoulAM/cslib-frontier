/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveStorage
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
import CslibFrontier.Crypto.Protocols.UC.TypedPush.ComponentSim

/-!
# Unconditional All-Fuel `ComponentSim` Equivalences for `withWriteOnce` in `UC.TypedPush.Adaptive`

This module proves unconditional all-fuel `Option Bool` (including timeout mass) and `Bool`
equivalences via `ComponentSim` for `UC.AdaptiveProtocol.withWriteOnce` in
`adaptiveTypedPushSystem`:

1. `eval_{run,exec}_adaptiveTypedPushSystem_withWriteOnce_project`: report projection equivalence
   under `UC.projectWriteOnceNetR`.
2. `eval_{run,exec}_adaptiveTypedPushSystem_withWriteOnce_erasing`: dropping `.tape` and `.history`
   in `.nonErasing` reproduces `.erasing`.
3. `eval_{run,exec}_adaptiveTypedPushSystem_withWriteOnce_erasing_eq`: lifting `P.withWriteOnce
   .erasing` against `A` to `P` against `UC.mapNetRAdversary UC.liftWriteOnceErasingNetR A` (for
   any `P`, since `UC.liftWriteOnceErasingNetR` drops `history`).
4. `eval_{run,exec}_adaptiveTypedPushSystem_withWriteOnce_noCorrupt`: corruption-free transparency
   for adversaries emitting no `.corrupt` queries at `κ`.

## Model and scope

All definitions and theorems are original library infrastructure (no cited theorem) in the
wrapper-only, fixed-`n`-party, snapshot adaptive-corruption, single-token push runtime
(`adaptiveTypedPushSystem`). Per-party append-only logs `WriteOnceState.tapes` are supplied by
`UC.AdaptiveProtocol.withWriteOnce` rather than enforced on unwrapped protocols; shared
`(P.machine κ).init` draws are not attributed to per-party tapes, and under `.nonErasing` the outer
`UC.adaptiveRouter` still populates `CorruptionReport.history` after every global inner
activation. These `ComponentSim` equivalences apply to the embedded pull-model wrappers
(`adaptiveAdvComp`, `adaptiveEnvComp`). No PPT or Word-RAM claim is made.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_adaptiveTypedPushSystem_withWriteOnce_project`,
  `eval_exec_adaptiveTypedPushSystem_withWriteOnce_project`: unconditional all-fuel projection
  equivalences.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing`,
  `eval_exec_adaptiveTypedPushSystem_withWriteOnce_erasing`,
  `eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing_eq`,
  `eval_exec_adaptiveTypedPushSystem_withWriteOnce_erasing_eq`: unconditional all-fuel `.erasing`
  equivalences.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_adaptiveTypedPushSystem_withWriteOnce_noCorrupt`,
  `eval_exec_adaptiveTypedPushSystem_withWriteOnce_noCorrupt`: unconditional all-fuel
  corruption-free transparency.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020:
  Section 7.1.1 (non-erasing vs. erasing parties, comparison context only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Cslib.Crypto.Game.PRHL

variable {n : ℕ} {In Out NetQ NetR View View₁ View₂ AdvQ AdvR : Type}

private abbrev mapNetRProg
    (f : UC.AdaptiveNetR Out NetR View₁ → UC.AdaptiveNetR Out NetR View₂) {α : Type}
    (prog : ProbOracleComp
      (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View₂)) α) :
    ProbOracleComp
      (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View₁)) α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec
        (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View₁))) (.inl k))
      fun nq => f <$> ProbOracleComp.query
        (spec := UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View₁)) nq)
    prog

private abbrev ProtoQueryPred (Q : UC.AdaptiveNetQ n In NetQ → Prop) :
    PortInput (adaptiveProtoSig n In Out NetQ NetR View₁) → Prop
  | ⟨.netQuery, nq⟩ => Q nq
  | _ => True

private abbrev MapNetRInput
    (ρ : UC.AdaptiveNetR Out NetR View₁ → UC.AdaptiveNetR Out NetR View₂)
    (Q : UC.AdaptiveNetQ n In NetQ → Prop) : ∀ i : PushRole,
    PortInput (adaptiveNodeSig n In Out NetQ NetR View₁ AdvQ AdvR i) →
      PortInput (adaptiveNodeSig n In Out NetQ NetR View₂ AdvQ AdvR i) → Prop
  | .proto => fun x₁ x₂ => x₁ = x₂ ∧ ProtoQueryPred Q x₁
  | .adv => fun x₁ x₂ => match x₁, x₂ with
    | ⟨.advQuery, q₁⟩, ⟨.advQuery, q₂⟩ => q₁ = q₂
    | ⟨.netReply, r₁⟩, ⟨.netReply, r₂⟩ => r₂ = ρ r₁
    | _, _ => False

private abbrev MapNetRAdvState
    (ρ : UC.AdaptiveNetR Out NetR View₁ → UC.AdaptiveNetR Out NetR View₂) {S : Type} :
    AdaptiveAdvState n In Out NetQ NetR View₁ AdvR S →
      AdaptiveAdvState n In Out NetQ NetR View₂ AdvR S → Prop
  | .idle s₁, .idle s₂ => s₁ = s₂
  | .waiting c₁, .waiting c₂ => ∀ r₁, c₁ r₁ = mapNetRProg ρ (c₂ (ρ r₁))
  | _, _ => False

private abbrev AdvQueryPred (Q : UC.AdaptiveNetQ n In NetQ → Prop) {S : Type} :
    AdaptiveAdvState n In Out NetQ NetR View AdvR S → Prop
  | .idle _ => True
  | .waiting c => ∀ nr,
      OracleComp.QueriesSatisfy (fun q => match q with | .inl _ => True | .inr nq => Q nq)
        (c nr)

private theorem coupled_mapNetR_advance
    (ρ : UC.AdaptiveNetR Out NetR View₁ → UC.AdaptiveNetR Out NetR View₂)
    (Q : UC.AdaptiveNetQ n In NetQ → Prop) {S : Type}
    {p : ProbOracleComp
      (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View₂)) (AdvR × S)}
    (hp : OracleComp.QueriesSatisfy (fun q => match q with | .inl _ => True | .inr nq => Q nq)
      p) :
    Coupled (adaptiveAdvAction (AdvQ := AdvQ) <$> UC.advance (mapNetRProg ρ p)).eval
      (adaptiveAdvAction (AdvQ := AdvQ) <$> UC.advance p).eval fun y₁ y₂ =>
        NodeOutcomeRel (adaptiveWiring n In Out NetQ NetR View₁ AdvQ AdvR)
          (adaptiveWiring n In Out NetQ NetR View₂ AdvQ AdvR) Eq (MapNetRInput ρ Q) .adv y₁.1 y₂.1 ∧
        MapNetRAdvState ρ y₁.2 y₂.2 ∧ AdvQueryPred Q y₂.2 := by
  induction p using OracleComp.induction with
  | pure a =>
    rcases a with ⟨r, s⟩
    exact rhl_pure ⟨.env rfl, rfl, trivial⟩
  | query_bind q k ih =>
    obtain ⟨hq, hk⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    rcases q with u | nq
    · have hL : mapNetRProg ρ (PFunctor.FreeM.bind (OracleComp.query (Sum.inl u)) k) =
          PFunctor.FreeM.bind (OracleComp.query (Sum.inl u)) fun a => mapNetRProg ρ (k a) := by
        rw [PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.bind_eq_bind]
        exact OracleComp.interpret_bind _ _ _
      rw [hL, UC.advance_sample, UC.advance_sample]
      simp only [map_bind, ProbComp.eval_bind]
      exact rhl_bind_same _ fun a _ => ih a (hk a)
    · have hL : mapNetRProg ρ (PFunctor.FreeM.bind (OracleComp.query (Sum.inr nq)) k) =
          ProbOracleComp.query nq >>= fun r₁ => mapNetRProg ρ (k (ρ r₁)) := by
        rw [PFunctor.FreeM.bind_eq_bind]
        dsimp only [mapNetRProg]
        rw [OracleComp.interpret_bind]
        change (ρ <$> ProbOracleComp.query nq) >>= (fun r => mapNetRProg ρ (k r)) = _
        rw [bind_map_left]
      rw [hL, UC.advance_query]
      simp only [map_pure, ProbComp.eval_pure, adaptiveAdvAction]
      exact rhl_pure ⟨TokenRel.node ⟨rfl, hq⟩, fun _ => rfl, hk⟩

private def mapNetRComponentSim (mode : UC.CorruptionMode)
    (P₁ : UC.AdaptiveProtocol n In Out NetQ NetR View₁)
    (P₂ : UC.AdaptiveProtocol n In Out NetQ NetR View₂)
    (ρ : UC.AdaptiveNetR Out NetR View₁ → UC.AdaptiveNetR Out NetR View₂)
    (Q : UC.AdaptiveNetQ n In NetQ → Prop)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View₂ AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ)
    (R : UC.AdaptiveRouterState (P₁.machine κ).State View₁ n →
      UC.AdaptiveRouterState (P₂.machine κ).State View₂ n → Prop)
    (hA_q : ∀ q s, OracleComp.QueriesSatisfy
      (fun q' => match q' with | .inl _ => True | .inr nq => Q nq) (((A.machine κ).handle q).run s))
    (hinit : Coupled (UC.adaptiveRouter mode P₁ κ (A.initial κ)).init.eval
      (UC.adaptiveRouter mode P₂ κ (A.initial κ)).init.eval R)
    (hproto : ∀ (x : PortInput (adaptiveProtoSig n In Out NetQ NetR View₁)),
      ProtoQueryPred Q x → ∀ s₁ s₂, R s₁ s₂ →
      Coupled ((adaptiveProtoComp mode P₁ κ (A.initial κ)).handle x s₁).eval
        ((adaptiveProtoComp mode P₂ κ (A.initial κ)).handle x s₂).eval fun y₁ y₂ =>
          NodeOutcomeRel (adaptiveWiring n In Out NetQ NetR View₁ AdvQ AdvR)
            (adaptiveWiring n In Out NetQ NetR View₂ AdvQ AdvR) Eq (MapNetRInput ρ Q)
            .proto y₁.1 y₂.1 ∧ R y₁.2 y₂.2) :
    ComponentSim (adaptiveTypedPushSystem mode P₁ (UC.mapNetRAdversary ρ A) Z κ)
      (adaptiveTypedPushSystem mode P₂ A Z κ) where
  RelDelivery := Eq
  RelInput := MapNetRInput ρ Q
  RelEnv := Eq
  RelNode
    | .adv => fun s₁ s₂ => MapNetRAdvState ρ s₁ s₂ ∧ AdvQueryPred Q s₂
    | .proto => R
  start_rel _ := rfl
  resume_rel := rfl
  env_init := rhl_rnd_eq _
  node_init
    | .adv => by
      simp only [adaptiveTypedPushSystem, execSystem, adaptiveAdvComp, UC.mapNetRAdversary,
        ProbComp.eval_map]
      exact rhl_bind_same _ fun _ _ => rhl_pure ⟨rfl, trivial⟩
    | .proto => hinit
  env_handle := by
    rintro _ _ _ _ rfl rfl
    refine rhl_refl _ fun ⟨o, _⟩ _ => ⟨?_, rfl⟩
    cases o with
    | decide _ => rfl
    | emit p _ => cases p with
      | partyQuery => exact .node ⟨rfl, trivial⟩
      | advQuery => exact .node rfl
  node_handle
    | .adv => fun hx hnode => by
      rename_i x₁ x₂ s₁ s₂
      rcases hnode with ⟨hs, hq⟩
      rcases x₁ with ⟨_ | _, m₁⟩ <;> rcases x₂ with ⟨_ | _, m₂⟩
      · dsimp only [MapNetRInput] at hx
        subst hx
        cases s₁ <;> cases s₂ <;> simp only [MapNetRAdvState] at hs
        · subst hs
          exact coupled_mapNetR_advance ρ Q (hA_q m₁ _)
        · exact rhl_pure ⟨trivial, hs, hq⟩
      · exact False.elim hx
      · exact False.elim hx
      · dsimp only [MapNetRInput] at hx
        subst hx
        cases s₁ <;> cases s₂ <;> simp only [MapNetRAdvState] at hs
        · exact rhl_pure ⟨trivial, hs, trivial⟩
        · dsimp only [adaptiveTypedPushSystem, execSystem, adaptiveAdvComp]
          rw [hs m₁]
          exact coupled_mapNetR_advance ρ Q (hq _)
    | .proto => fun hx hs => by
      rename_i x₁ x₂ s₁ s₂
      rcases hx with ⟨rfl, hQ⟩
      exact hproto x₁ hQ s₁ s₂ hs

private theorem coupled_proto_of_rel (mode : UC.CorruptionMode)
    (P₁ : UC.AdaptiveProtocol n In Out NetQ NetR View₁)
    (P₂ : UC.AdaptiveProtocol n In Out NetQ NetR View₂) (κ : ℕ) (C₀ : Finset (Fin n))
    (ρ : UC.AdaptiveNetR Out NetR View₁ → UC.AdaptiveNetR Out NetR View₂)
    (RelIn : ∀ i : PushRole,
      PortInput (adaptiveNodeSig n In Out NetQ NetR View₁ AdvQ AdvR i) →
        PortInput (adaptiveNodeSig n In Out NetQ NetR View₂ AdvQ AdvR i) → Prop)
    (R : UC.AdaptiveRouterState (P₁.machine κ).State View₁ n →
      UC.AdaptiveRouterState (P₂.machine κ).State View₂ n → Prop)
    (hcor_eq : ∀ {s₁ s₂}, R s₁ s₂ → s₁.corrupted = s₂.corrupted)
    (hparty : ∀ i x {s₁ s₂}, R s₁ s₂ →
      Coupled (Machine.closeProgram (((P₁.machine κ).handle (.inl (i, x))).run s₁.inner)).eval
        (Machine.closeProgram (((P₂.machine κ).handle (.inl (i, x))).run s₂.inner)).eval
        fun y₁ y₂ => y₁.1 = y₂.1 ∧
          R (P₁.recordSnapshot κ y₁.2 s₁.corrupted s₁.trace)
            (P₂.recordSnapshot κ y₂.2 s₂.corrupted s₂.trace))
    (hnet : ∀ nq {s₁ s₂}, R s₁ s₂ →
      Coupled (Machine.closeProgram (((P₁.machine κ).handle (.inr nq)).run s₁.inner)).eval
        (Machine.closeProgram (((P₂.machine κ).handle (.inr nq)).run s₂.inner)).eval
        fun y₁ y₂ => y₁.1 = y₂.1 ∧
          R (P₁.recordSnapshot κ y₁.2 s₁.corrupted s₁.trace)
            (P₂.recordSnapshot κ y₂.2 s₂.corrupted s₂.trace))
    (hRel_party : ∀ o, RelIn .adv ⟨.netReply, .party o⟩ ⟨.netReply, ρ (.party o)⟩)
    (hRel_net : ∀ r, RelIn .adv ⟨.netReply, .net r⟩ ⟨.netReply, ρ (.net r)⟩)
    (hρ_party : ∀ o, ρ (.party o) = .party o)
    (hρ_net : ∀ r, ρ (.net r) = .net r)
    (x : PortInput (adaptiveProtoSig n In Out NetQ NetR View₁))
    (s₁ : UC.AdaptiveRouterState (P₁.machine κ).State View₁ n)
    (s₂ : UC.AdaptiveRouterState (P₂.machine κ).State View₂ n) (hR : R s₁ s₂)
    (hcor_case : ∀ i, x = ⟨.netQuery, .corrupt i⟩ →
      Coupled ((adaptiveProtoComp mode P₁ κ C₀).handle ⟨.netQuery, .corrupt i⟩ s₁).eval
        ((adaptiveProtoComp mode P₂ κ C₀).handle ⟨.netQuery, .corrupt i⟩ s₂).eval fun y₁ y₂ =>
          NodeOutcomeRel (adaptiveWiring n In Out NetQ NetR View₁ AdvQ AdvR)
            (adaptiveWiring n In Out NetQ NetR View₂ AdvQ AdvR) Eq RelIn
            .proto y₁.1 y₂.1 ∧ R y₁.2 y₂.2) :
    Coupled ((adaptiveProtoComp mode P₁ κ C₀).handle x s₁).eval
      ((adaptiveProtoComp mode P₂ κ C₀).handle x s₂).eval fun y₁ y₂ =>
        NodeOutcomeRel (adaptiveWiring n In Out NetQ NetR View₁ AdvQ AdvR)
          (adaptiveWiring n In Out NetQ NetR View₂ AdvQ AdvR) Eq RelIn
          .proto y₁.1 y₂.1 ∧ R y₁.2 y₂.2 := by
  have hc := hcor_eq hR
  rcases x with ⟨_ | _, pq⟩
  · rcases pq with ⟨i, inp⟩ | _
    · dsimp only [adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run]
      by_cases hi : i ∈ s₁.corrupted
      · simp only [hi, hc ▸ hi, ↓reduceIte, Machine.closeProgram_pure, pure_bind,
          ProbComp.eval_pure]
        exact rhl_pure ⟨.env rfl, hR⟩
      · simp only [hi, hc ▸ hi, ↓reduceIte, Machine.closeProgram_bind, Machine.closeProgram_pure,
          bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
        exact rhl_bind (hparty i inp hR) fun _ _ ⟨ho, hR'⟩ => rhl_pure ⟨.env (by rw [ho]), hR'⟩
    · simp only [adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run,
        Machine.closeProgram_pure, pure_bind, ProbComp.eval_pure, hc]
      exact rhl_pure ⟨.env rfl, hR⟩
  · rcases pq with ⟨i, inp⟩ | i | nq
    · dsimp only [adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run]
      by_cases hi : i ∈ s₁.corrupted
      · simp only [hi, hc ▸ hi, ↓reduceIte, Machine.closeProgram_bind, Machine.closeProgram_pure,
          bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
        exact rhl_bind (hparty i inp hR) fun _ _ ⟨ho, hR'⟩ =>
          rhl_pure ⟨.node (by simpa [ho, hρ_party] using hRel_party _), hR'⟩
      · simp only [hi, hc ▸ hi, ↓reduceIte, Machine.closeProgram_pure, pure_bind,
          ProbComp.eval_pure]
        exact rhl_pure ⟨.node (by simpa [hρ_party] using hRel_party none), hR⟩
    · exact hcor_case i rfl
    · simp only [adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run,
        Machine.closeProgram_bind, Machine.closeProgram_pure, bind_assoc, pure_bind,
        ProbComp.eval_bind, ProbComp.eval_pure]
      exact rhl_bind (hnet nq hR) fun _ _ ⟨ho, hR'⟩ =>
        rhl_pure ⟨.node (by simpa [ho, hρ_net] using hRel_net _), hR'⟩

private theorem coupled_proto_corrupt_mapNetR (mode : UC.CorruptionMode)
    (P₁ : UC.AdaptiveProtocol n In Out NetQ NetR View₁)
    (P₂ : UC.AdaptiveProtocol n In Out NetQ NetR View₂) (κ : ℕ) (C₀ : Finset (Fin n))
    (ρ : UC.AdaptiveNetR Out NetR View₁ → UC.AdaptiveNetR Out NetR View₂)
    (Q : UC.AdaptiveNetQ n In NetQ → Prop)
    (R : UC.AdaptiveRouterState (P₁.machine κ).State View₁ n →
      UC.AdaptiveRouterState (P₂.machine κ).State View₂ n → Prop)
    (hcor_eq : ∀ {s₁ s₂}, R s₁ s₂ → s₁.corrupted = s₂.corrupted)
    (hρ_none : ρ (.corrupt none) = .corrupt none)
    (hrep : ∀ i {s₁ s₂}, R s₁ s₂ →
      ρ (.corrupt (some (P₁.corruptionReport κ i s₁))) =
        .corrupt (some (P₂.corruptionReport κ i s₂)))
    (honCor : ∀ i {s₁ s₂}, R s₁ s₂ →
      R ⟨P₁.onCorrupt κ i s₁.inner, insert i s₁.corrupted, s₁.trace⟩
        ⟨P₂.onCorrupt κ i s₂.inner, insert i s₂.corrupted, s₂.trace⟩)
    (i : Fin n) {s₁ s₂} (hR : R s₁ s₂) :
    Coupled ((adaptiveProtoComp mode P₁ κ C₀).handle ⟨.netQuery, .corrupt i⟩ s₁).eval
      ((adaptiveProtoComp mode P₂ κ C₀).handle ⟨.netQuery, .corrupt i⟩ s₂).eval fun y₁ y₂ =>
        NodeOutcomeRel (adaptiveWiring n In Out NetQ NetR View₁ AdvQ AdvR)
          (adaptiveWiring n In Out NetQ NetR View₂ AdvQ AdvR) Eq (MapNetRInput ρ Q)
          .proto y₁.1 y₂.1 ∧ R y₁.2 y₂.2 := by
  have hc := hcor_eq hR
  dsimp only [adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run]
  cases mode <;> by_cases hi : i ∈ s₁.corrupted <;>
    simp only [hi, hc ▸ hi, ↓reduceIte, Machine.closeProgram_pure, pure_bind, ProbComp.eval_pure]
  all_goals
    first
    | exact rhl_pure ⟨.node (by change _ = _; exact hρ_none.symm), hR⟩
    | exact rhl_pure ⟨.node (by change _ = _; exact (hrep i hR).symm), hR⟩
    | exact rhl_pure ⟨.node (by change _ = _; exact (hrep i (honCor i hR)).symm), honCor i hR⟩

private theorem coupled_writeOnce_init (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View) (mem : UC.PartyMemory)
    (κ : ℕ) (C₀ : Finset (Fin n)) :
    Coupled (UC.adaptiveRouter mode (P.withWriteOnce mem) κ C₀).init.eval
      (UC.adaptiveRouter mode P κ C₀).init.eval (UC.WriteOnceRouterRel P κ) := by
  have hinit : ((P.withWriteOnce mem).machine κ).init.eval =
      (P.machine κ).init.eval.map fun s₀ =>
        (⟨s₀, fun _ => []⟩ : UC.WriteOnceState (P.machine κ).State In Out View n) :=
    ProbComp.eval_map _ _
  have hL : (UC.adaptiveRouter mode (P.withWriteOnce mem) κ C₀).init.eval =
      (P.machine κ).init.eval.bind fun s₀ =>
        PMF.pure ⟨(P.withWriteOnce mem).applyInitialCorruptions κ C₀ ⟨s₀, fun _ => []⟩, C₀,
          fun i => [(P.withWriteOnce mem).view κ i
            ((P.withWriteOnce mem).applyInitialCorruptions κ C₀ ⟨s₀, fun _ => []⟩)]⟩ := by
    simp only [UC.adaptiveRouter, hinit, ProbComp.eval_bind, ProbComp.eval_pure]
    exact PMF.bind_map _ _ _
  rw [hL]
  simp only [UC.adaptiveRouter, ProbComp.eval_bind, ProbComp.eval_pure]
  exact rhl_bind_same _ fun s₀ _ => rhl_pure
    ⟨congrArg UC.WriteOnceState.inner (UC.withWriteOnce_applyInitialCorruptions_eq P mem κ C₀
        ⟨s₀, fun _ => []⟩), rfl, fun j =>
      congrArg (fun v => [v]) (congrArg (P.view κ j) (congrArg UC.WriteOnceState.inner
        (UC.withWriteOnce_applyInitialCorruptions_eq P mem κ C₀ ⟨s₀, fun _ => []⟩)))⟩

private theorem coupled_writeOnce_party (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (mem : UC.PartyMemory) (κ : ℕ) (i : Fin n) (inp : In)
    {t₁ : UC.AdaptiveRouterState
      (UC.WriteOnceState (P.machine κ).State In Out View n) (UC.WriteOnceView In Out View) n}
    {t₂ : UC.AdaptiveRouterState (P.machine κ).State View n}
    (h : UC.WriteOnceRouterRel P κ t₁ t₂) :
    Coupled
      (Machine.closeProgram ((((P.withWriteOnce mem).machine κ).handle (.inl (i, inp))).run
        t₁.inner)).eval
      (Machine.closeProgram (((P.machine κ).handle (.inl (i, inp))).run t₂.inner)).eval
      fun y₁ y₂ => y₁.1 = y₂.1 ∧
        UC.WriteOnceRouterRel P κ
          ((P.withWriteOnce mem).recordSnapshot κ y₁.2 t₁.corrupted t₁.trace)
          (P.recordSnapshot κ y₂.2 t₂.corrupted t₂.trace) := by
  dsimp only [StateT.run]
  have hfst := congrArg (fun p => (Machine.closeProgram p).eval)
    (UC.fst_map_recordCoins (((P.machine κ).handle (.inl (i, inp))).run t₁.inner.inner))
  have hm : (Machine.closeProgram (UC.recordCoins
      (((P.machine κ).handle (.inl (i, inp))).run t₁.inner.inner))).eval.map Prod.fst =
    (Machine.closeProgram (((P.machine κ).handle (.inl (i, inp))).run t₂.inner)).eval := by
    simpa only [Machine.closeProgram_map, ProbComp.eval_map, h.inner_eq] using hfst
  have hc : Coupled
      ((Machine.closeProgram (UC.recordCoins
        (((P.machine κ).handle (.inl (i, inp))).run t₁.inner.inner))).eval.bind
        fun y₁ => (Machine.closeProgram (pure (y₁.1.1, { t₁.inner with
          inner := y₁.1.2
          tapes := fun j => if j = i then t₁.inner.tapes i ++
            [{ input := inp, output := y₁.1.1, coins := y₁.2,
               postView := P.view κ i y₁.1.2 }] else t₁.inner.tapes j }))).eval)
      ((Machine.closeProgram (((P.machine κ).handle (.inl (i, inp))).run t₂.inner)).eval.bind
        PMF.pure)
      fun z₁ z₂ => z₁.1 = z₂.1 ∧
        UC.WriteOnceRouterRel P κ
          ((P.withWriteOnce mem).recordSnapshot κ z₁.2 t₁.corrupted t₁.trace)
          (P.recordSnapshot κ z₂.2 t₂.corrupted t₂.trace) :=
    rhl_bind (Coupled.of_map_eq hm fun _ _ => rfl) fun y₁ y₂ heq => by
      rcases y₁ with ⟨res, coins⟩
      change res = y₂ at heq
      subst heq
      simp only [Machine.closeProgram_pure, ProbComp.eval_pure]
      exact rhl_pure ⟨rfl, rfl, h.corrupted_eq, fun j => by
        dsimp only [UC.AdaptiveProtocol.recordSnapshot, UC.AdaptiveProtocol.withWriteOnce]
        rw [List.map_append, h.trace_eq j]
        rfl⟩
  rw [PMF.bind_pure] at hc
  simpa only [UC.AdaptiveProtocol.withWriteOnce, StateT.run, Machine.closeProgram_bind,
    ProbComp.eval_bind] using hc

private theorem coupled_writeOnce_net (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (mem : UC.PartyMemory) (κ : ℕ) (nq : NetQ)
    {t₁ : UC.AdaptiveRouterState
      (UC.WriteOnceState (P.machine κ).State In Out View n) (UC.WriteOnceView In Out View) n}
    {t₂ : UC.AdaptiveRouterState (P.machine κ).State View n}
    (h : UC.WriteOnceRouterRel P κ t₁ t₂) :
    Coupled
      (Machine.closeProgram ((((P.withWriteOnce mem).machine κ).handle (.inr nq)).run
        t₁.inner)).eval
      (Machine.closeProgram (((P.machine κ).handle (.inr nq)).run t₂.inner)).eval
      fun y₁ y₂ => y₁.1 = y₂.1 ∧
        UC.WriteOnceRouterRel P κ
          ((P.withWriteOnce mem).recordSnapshot κ y₁.2 t₁.corrupted t₁.trace)
          (P.recordSnapshot κ y₂.2 t₂.corrupted t₂.trace) := by
  dsimp only [UC.AdaptiveProtocol.withWriteOnce, StateT.run]
  rw [Machine.closeProgram_bind, ProbComp.eval_bind, h.inner_eq]
  refine rhl_symm (rhl_conseq (Coupled.of_map_eq
    (μ₁ := (Machine.closeProgram ((P.machine κ).handle (.inr nq) t₂.inner)).eval)
    (f := fun p => (p.1, ({ inner := p.2, tapes := t₁.inner.tapes } :
      UC.WriteOnceState (P.machine κ).State In Out View n)))
    (by
      simp only [Machine.closeProgram_pure, ProbComp.eval_pure]
      rfl)
    fun _ _ => rfl) fun _ _ heq => ?_)
  subst heq
  refine ⟨rfl, rfl, h.corrupted_eq, fun j => ?_⟩
  dsimp only [UC.AdaptiveProtocol.recordSnapshot, UC.AdaptiveProtocol.withWriteOnce]
  rw [List.map_append, h.trace_eq j]
  rfl

/-- **Unconditional all-fuel projection equivalence (`run`):** for every `mode`, `P`, `mem`
retaining history whenever `P.memory = .nonErasing`, `A`, `Z`, `κ`, `z`, and every `fuel : ℕ`
(with no budget or fuel assumptions), projecting write-once reports reproduces the exact
`Option Bool` output distribution (including timeout mass) of
`adaptiveTypedPushSystem mode P A Z κ`. -/
theorem eval_run_adaptiveTypedPushSystem_withWriteOnce_project (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View) (mem : UC.PartyMemory)
    (hmem : P.memory = .nonErasing → mem = .nonErasing)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem mode (P.withWriteOnce mem)
        (UC.mapNetRAdversary (UC.projectWriteOnceNetR P.memory) A) Z κ) z fuel).eval =
      (run (adaptiveTypedPushSystem mode P A Z κ) z fuel).eval := by
  refine eval_run_eq_of_componentSim (mapNetRComponentSim mode (P.withWriteOnce mem) P
    (UC.projectWriteOnceNetR P.memory) (fun _ => True) A Z κ (UC.WriteOnceRouterRel P κ)
    (fun _ _ => OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    (coupled_writeOnce_init mode P mem κ (A.initial κ)) ?_) z fuel
  intro x _ s₁ s₂ hR
  refine coupled_proto_of_rel mode (P.withWriteOnce mem) P κ (A.initial κ)
    (UC.projectWriteOnceNetR P.memory)
    (MapNetRInput (UC.projectWriteOnceNetR P.memory) (fun _ => True))
    (UC.WriteOnceRouterRel P κ) (fun h => h.corrupted_eq)
    (coupled_writeOnce_party P mem κ) (coupled_writeOnce_net P mem κ)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) x s₁ s₂ hR fun i _ =>
      coupled_proto_corrupt_mapNetR mode (P.withWriteOnce mem) P κ (A.initial κ)
        (UC.projectWriteOnceNetR P.memory) (fun _ => True) (UC.WriteOnceRouterRel P κ)
        (fun h => h.corrupted_eq)
        rfl (fun i _ _ h => by
          simp only [UC.projectWriteOnceNetR, Option.map_some, UC.projectWriteOnceReport,
            UC.AdaptiveProtocol.corruptionReport, UC.AdaptiveProtocol.withWriteOnce, h.inner_eq]
          cases hP : P.memory <;> simp [hmem, hP, h.trace_eq i])
        (fun i _ _ h => ⟨congrArg (P.onCorrupt κ i) h.inner_eq, congrArg (insert i) h.corrupted_eq,
          h.trace_eq⟩) i hR

/-- Boolean form of `eval_run_adaptiveTypedPushSystem_withWriteOnce_project`, reading timeouts as
`false`. -/
theorem eval_exec_adaptiveTypedPushSystem_withWriteOnce_project (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View) (mem : UC.PartyMemory)
    (hmem : P.memory = .nonErasing → mem = .nonErasing)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (exec (adaptiveTypedPushSystem mode (P.withWriteOnce mem)
        (UC.mapNetRAdversary (UC.projectWriteOnceNetR P.memory) A) Z κ) z fuel).eval =
      (exec (adaptiveTypedPushSystem mode P A Z κ) z fuel).eval := by
  rw [eval_exec, eval_exec,
    eval_run_adaptiveTypedPushSystem_withWriteOnce_project mode P mem hmem A Z κ z fuel]

/-- **Unconditional all-fuel erasure equivalence (`run`):** dropping `.tape` and `.history` from
`P.withWriteOnce .nonErasing` reproduces the exact `Option Bool` output distribution (including
timeout mass) of `P.withWriteOnce .erasing` at every `fuel : ℕ`. -/
theorem eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR (UC.WriteOnceView In Out View) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem mode (P.withWriteOnce .nonErasing)
        (UC.mapNetRAdversary UC.dropWriteOnceTapeNetR A) Z κ) z fuel).eval =
      (run (adaptiveTypedPushSystem mode (P.withWriteOnce .erasing) A Z κ) z fuel).eval := by
  let R (rs₁ rs₂ : UC.AdaptiveRouterState
      (UC.WriteOnceState (P.machine κ).State In Out View n) (UC.WriteOnceView In Out View) n) :=
    rs₁.inner = rs₂.inner ∧ rs₁.corrupted = rs₂.corrupted
  refine eval_run_eq_of_componentSim (mapNetRComponentSim mode (P.withWriteOnce .nonErasing)
    (P.withWriteOnce .erasing) UC.dropWriteOnceTapeNetR (fun _ => True) A Z κ R
    (fun _ _ => OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) ?_ ?_)
    z fuel
  · have hinit₁ : ((P.withWriteOnce .nonErasing).machine κ).init.eval =
        (P.machine κ).init.eval.map fun s₀ =>
          (⟨s₀, fun _ => []⟩ : UC.WriteOnceState (P.machine κ).State In Out View n) :=
      ProbComp.eval_map _ _
    have hinit₂ : ((P.withWriteOnce .erasing).machine κ).init.eval =
        (P.machine κ).init.eval.map fun s₀ =>
          (⟨s₀, fun _ => []⟩ : UC.WriteOnceState (P.machine κ).State In Out View n) :=
      ProbComp.eval_map _ _
    simp only [UC.adaptiveRouter, hinit₁, hinit₂, ProbComp.eval_bind, ProbComp.eval_pure,
      Function.comp_def, ← PMF.bind_pure_comp]
    exact rhl_bind_same _ fun s₀ _ => rhl_pure
      ⟨(UC.withWriteOnce_applyInitialCorruptions_eq P .nonErasing κ (A.initial κ) s₀).trans
        (UC.withWriteOnce_applyInitialCorruptions_eq P .erasing κ (A.initial κ) s₀).symm, rfl⟩
  · intro x _ s₁ s₂ hR
    refine coupled_proto_of_rel mode (P.withWriteOnce .nonErasing) (P.withWriteOnce .erasing)
      κ (A.initial κ) UC.dropWriteOnceTapeNetR
      (MapNetRInput UC.dropWriteOnceTapeNetR (fun _ => True))
      R (fun h => h.2)
      (fun _ _ _ _ h => by rw [show _ = _ from h.1]; exact rhl_refl _ fun _ _ => ⟨rfl, rfl, h.2⟩)
      (fun _ _ _ h => by rw [show _ = _ from h.1]; exact rhl_refl _ fun _ _ => ⟨rfl, rfl, h.2⟩)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) x s₁ s₂ hR fun i _ =>
        coupled_proto_corrupt_mapNetR mode (P.withWriteOnce .nonErasing) (P.withWriteOnce .erasing)
          κ (A.initial κ) UC.dropWriteOnceTapeNetR (fun _ => True) R (fun h => h.2) rfl
          (fun _ _ _ h => by
            simp [UC.dropWriteOnceTapeNetR, UC.dropWriteOnceTapeReport,
              UC.AdaptiveProtocol.corruptionReport, UC.AdaptiveProtocol.withWriteOnce, h.1])
          (fun _ _ _ h =>
            ⟨by simp [UC.AdaptiveProtocol.withWriteOnce, h.1], congrArg (insert _) h.2⟩)
          i hR

/-- Boolean form of `eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing`, reading timeouts as
`false`. -/
theorem eval_exec_adaptiveTypedPushSystem_withWriteOnce_erasing (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR (UC.WriteOnceView In Out View) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (exec (adaptiveTypedPushSystem mode (P.withWriteOnce .nonErasing)
        (UC.mapNetRAdversary UC.dropWriteOnceTapeNetR A) Z κ) z fuel).eval =
      (exec (adaptiveTypedPushSystem mode (P.withWriteOnce .erasing) A Z κ) z fuel).eval := by
  rw [eval_exec, eval_exec,
    eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing mode P A Z κ z fuel]

/-- **Unconditional all-fuel `.erasing` lifting equivalence (`run`):** for any protocol `P`
(regardless of `P.memory`, since `UC.liftWriteOnceErasingNetR` drops `history`), running
`P.withWriteOnce .erasing` against `A` produces the exact same `Option Bool` output distribution
(including timeout mass) as running `P` against `UC.mapNetRAdversary UC.liftWriteOnceErasingNetR A`
at every `fuel : ℕ`. -/
theorem eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing_eq (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR (UC.WriteOnceView In Out View) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem mode (P.withWriteOnce .erasing) A Z κ) z fuel).eval =
      (run (adaptiveTypedPushSystem mode P
        (UC.mapNetRAdversary UC.liftWriteOnceErasingNetR A) Z κ) z fuel).eval := by
  have hcomp :
      (UC.liftWriteOnceErasingNetR (In := In) (Out := Out) (NetR := NetR) (View := View)) ∘
        UC.projectWriteOnceNetR P.memory = UC.dropWriteOnceTapeNetR := by
    funext r
    cases r with
    | party _ | net _ => rfl
    | corrupt rep => cases rep <;> rfl
  rw [← eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing mode P A Z κ z fuel,
    ← hcomp, ← UC.mapNetRAdversary_comp]
  exact eval_run_adaptiveTypedPushSystem_withWriteOnce_project mode P .nonErasing (fun _ => rfl)
    (UC.mapNetRAdversary UC.liftWriteOnceErasingNetR A) Z κ z fuel

/-- Boolean form of `eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing_eq`, reading timeouts
as `false`. -/
theorem eval_exec_adaptiveTypedPushSystem_withWriteOnce_erasing_eq (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR (UC.WriteOnceView In Out View) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (exec (adaptiveTypedPushSystem mode (P.withWriteOnce .erasing) A Z κ) z fuel).eval =
      (exec (adaptiveTypedPushSystem mode P
        (UC.mapNetRAdversary UC.liftWriteOnceErasingNetR A) Z κ) z fuel).eval := by
  rw [eval_exec, eval_exec,
    eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing_eq mode P A Z κ z fuel]

/-- **Unconditional all-fuel corruption-free transparency (`run`):** if `A` never emits `.corrupt`
queries at `κ`, then `P.withWriteOnce mem` (under `projectWriteOnceNetR mem'` for *any* `mem'` — no
`P.memory = .nonErasing → mem = .nonErasing` assumption) and `P` produce identical `Option Bool`
output distributions (including timeout mass) at every `fuel : ℕ`. -/
theorem eval_run_adaptiveTypedPushSystem_withWriteOnce_noCorrupt (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View) (mem mem' : UC.PartyMemory)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ)
    (hno : ∀ q s, UC.NoNewCorruptProgram ∅ (((A.machine κ).handle q).run s))
    (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem mode (P.withWriteOnce mem)
        (UC.mapNetRAdversary (UC.projectWriteOnceNetR mem') A) Z κ) z fuel).eval =
      (run (adaptiveTypedPushSystem mode P A Z κ) z fuel).eval := by
  let Q : UC.AdaptiveNetQ n In NetQ → Prop
    | .corrupt i => i ∈ (∅ : Finset (Fin n))
    | _ => True
  refine eval_run_eq_of_componentSim (mapNetRComponentSim mode (P.withWriteOnce mem) P
    (UC.projectWriteOnceNetR mem') Q A Z κ (UC.WriteOnceRouterRel P κ)
    (fun q s => (hno q s).mono fun q' hq' => by rcases q' with _ | (_ | _ | _) <;> exact hq')
    (coupled_writeOnce_init mode P mem κ (A.initial κ)) fun x hQ s₁ s₂ hR =>
      coupled_proto_of_rel mode (P.withWriteOnce mem) P κ (A.initial κ)
        (UC.projectWriteOnceNetR mem') (MapNetRInput (UC.projectWriteOnceNetR mem') Q)
        (UC.WriteOnceRouterRel P κ) (fun h => h.corrupted_eq)
        (coupled_writeOnce_party P mem κ) (coupled_writeOnce_net P mem κ)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) x s₁ s₂ hR
        fun i hcor => False.elim (Finset.notMem_empty i (by subst hcor; exact hQ))) z fuel

/-- Boolean form of `eval_run_adaptiveTypedPushSystem_withWriteOnce_noCorrupt`, reading timeouts as
`false`. -/
theorem eval_exec_adaptiveTypedPushSystem_withWriteOnce_noCorrupt (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View) (mem mem' : UC.PartyMemory)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ)
    (hno : ∀ q s, UC.NoNewCorruptProgram ∅ (((A.machine κ).handle q).run s))
    (z : List Bool) (fuel : ℕ) :
    (exec (adaptiveTypedPushSystem mode (P.withWriteOnce mem)
        (UC.mapNetRAdversary (UC.projectWriteOnceNetR mem') A) Z κ) z fuel).eval =
      (exec (adaptiveTypedPushSystem mode P A Z κ) z fuel).eval := by
  rw [eval_exec, eval_exec,
    eval_run_adaptiveTypedPushSystem_withWriteOnce_noCorrupt mode P mem mem' A Z κ hno z fuel]

end Cslib.Crypto.Protocols.UC.TypedPush
