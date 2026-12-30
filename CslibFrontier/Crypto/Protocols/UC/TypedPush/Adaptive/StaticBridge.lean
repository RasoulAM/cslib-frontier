/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
import CslibFrontier.Crypto.Protocols.UC.TypedPush.ComponentSim

/-!
# Unconditional Mode Independence and Static-Bridge Agreement for `adaptiveTypedPushSystem`

This module proves that the two structural consistency properties of the statically typed snapshot
adaptive pull-to-push bridge
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/PullBridge.lean`, advancing `#8377`) hold
**unconditionally at every scheduler fuel `fuel : ℕ`**, with no query-budget
or fuel-threshold hypotheses:

* `eval_run_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt`,
  `eval_exec_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt`: when `A.NoNewCorrupt`
  holds, `.static` and `.adaptive` executions of `adaptiveTypedPushSystem` produce identical output
  distributions at every `fuel : ℕ`.
* `eval_run_adaptiveTypedPushSystem_ofStatic`,
  `eval_exec_adaptiveTypedPushSystem_ofStatic`: for any `mode : UC.CorruptionMode`, lifting a static
  adversary via `UC.AdaptiveAdversary.ofStatic` and a static environment via
  `UC.Environment.toAdaptive` makes `adaptiveTypedPushSystem` agree identically with
  `ucTypedPushSystem P.toStatic A (C κ) Z κ` at every `fuel : ℕ`.

The `eval_run_*` statements compare `Option Bool` outcomes and therefore include the timeout mass;
the `eval_exec_*` statements read a timeout as `false`. Both pairs instantiate the relational
component simulation `ComponentSim`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/ComponentSim.lean`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability Cslib.Crypto.Game.PRHL

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}

/-! ### Unconditional mode independence under `NoNewCorrupt` -/

private abbrev AdvNoNew (C₀ : Finset (Fin n)) {S : Type} :
    AdaptiveAdvState n In Out NetQ NetR View AdvR S → Prop
  | .idle _ => True
  | .waiting c => ∀ nr, UC.NoNewCorruptProgram C₀ (c nr)

private abbrev NoCorruptInput (C₀ : Finset (Fin n)) :
    PortInput (adaptiveProtoSig n In Out NetQ NetR View) → Prop
  | ⟨.netQuery, .corrupt i⟩ => i ∈ C₀
  | _ => True

private abbrev NoCorruptRI (C₀ : Finset (Fin n)) : ∀ i : PushRole,
    PortInput (adaptiveNodeSig n In Out NetQ NetR View AdvQ AdvR i) →
      PortInput (adaptiveNodeSig n In Out NetQ NetR View AdvQ AdvR i) → Prop
  | .adv => Eq
  | .proto => fun x y => x = y ∧ NoCorruptInput C₀ x

private theorem coupled_adv_of_noCorrupt (C₀ : Finset (Fin n)) {S : Type}
    {p : ProbOracleComp (UC.netSpec (UC.AdaptiveNetQ n In NetQ) (UC.AdaptiveNetR Out NetR View))
      (AdvR × S)} (hp : UC.NoNewCorruptProgram C₀ p) :
    Coupled (adaptiveAdvAction (AdvQ := AdvQ) <$> UC.advance p).eval
      (adaptiveAdvAction (AdvQ := AdvQ) <$> UC.advance p).eval fun x y =>
        NodeOutcomeRel (adaptiveWiring n In Out NetQ NetR View AdvQ AdvR)
          (adaptiveWiring n In Out NetQ NetR View AdvQ AdvR) Eq (NoCorruptRI C₀) .adv x.1 y.1 ∧
        x.2 = y.2 ∧ AdvNoNew C₀ x.2 := by
  induction p using OracleComp.induction with
  | pure a => exact rhl_pure ⟨.env rfl, rfl, trivial⟩
  | query_bind q k ih =>
    obtain ⟨hq, hk⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    rcases q with u | nq
    · rw [UC.advance_sample]
      simp only [map_bind, ProbComp.eval_bind]
      exact rhl_bind_same _ fun a _ => ih a (hk a)
    · exact rhl_pure ⟨.node ⟨rfl, by cases nq <;> exact hq⟩, rfl, hk⟩

private theorem coupled_proto_of_noCorrupt (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (κ : ℕ) (C₀ : Finset (Fin n)) {x : PortInput (adaptiveProtoSig n In Out NetQ NetR View)}
    (hx : NoCorruptInput C₀ x) {s : UC.AdaptiveRouterState (P.machine κ).State View n}
    (hs : s.corrupted = C₀) :
    Coupled ((adaptiveProtoComp .static P κ C₀).handle x s).eval
      ((adaptiveProtoComp .adaptive P κ C₀).handle x s).eval fun y₁ y₂ =>
        NodeOutcomeRel (adaptiveWiring n In Out NetQ NetR View AdvQ AdvR)
          (adaptiveWiring n In Out NetQ NetR View AdvQ AdvR) Eq (NoCorruptRI C₀) .proto y₁.1 y₂.1 ∧
        y₁.2 = y₂.2 ∧ y₁.2.corrupted = C₀ := by
  have hEq : (adaptiveProtoComp .adaptive P κ C₀).handle x s =
      (adaptiveProtoComp .static P κ C₀).handle x s := by
    rcases x with ⟨_ | _, _ | _ | _⟩ <;> try rfl
    simp only [adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run,
      hs ▸ hx, ↓reduceIte]
  rw [hEq]
  refine rhl_refl _ fun ⟨o, _⟩ ha => ?_
  obtain ⟨hsub, _, hnew⟩ := support_adaptiveProtoComp_handle .static P κ _ _ _ ha
  refine ⟨?_, rfl, Finset.Subset.antisymm (fun i h => hs ▸ (hnew i h).resolve_right
    fun ⟨h, _⟩ => by cases h) (hs ▸ hsub)⟩
  cases o with
  | yield | halt => trivial
  | emit q _ => cases q <;> first | exact .env rfl | exact .node rfl

private def noCorruptSim (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (hno : A.NoNewCorrupt)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) :
    ComponentSim (adaptiveTypedPushSystem .static P A Z κ)
      (adaptiveTypedPushSystem .adaptive P A Z κ) where
  RelDelivery := Eq
  RelInput := NoCorruptRI (A.initial κ)
  RelEnv := Eq
  RelNode
    | .adv => fun s t => s = t ∧ AdvNoNew (A.initial κ) s
    | .proto => fun s t => s = t ∧ s.corrupted = A.initial κ
  start_rel _ := rfl
  resume_rel := rfl
  env_init := rhl_rnd_eq _
  node_init
    | .adv => by
      simp only [adaptiveTypedPushSystem, execSystem, adaptiveAdvComp, ProbComp.eval_map,
        ← PMF.bind_pure_comp]
      exact rhl_bind_same _ fun _ _ => rhl_pure ⟨rfl, trivial⟩
    | .proto => by
      simp only [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp, adaptiveClosedProtoComp,
        UC.adaptiveRouter, ProbComp.eval_bind, ProbComp.eval_pure]
      exact rhl_bind_same _ fun _ _ => rhl_pure ⟨rfl, rfl⟩
  env_handle := by
    rintro d _ s _ rfl rfl
    refine rhl_refl _ fun ⟨o, _⟩ _ => ⟨?_, rfl⟩
    cases o with
    | decide _ => rfl
    | emit p _ => cases p with
      | partyQuery => exact .node ⟨rfl, trivial⟩
      | advQuery => exact .node rfl
  node_handle := by
    rintro (_ | _) ⟨p, m⟩ _ s _ hx ⟨rfl, hs⟩
    · obtain rfl := hx
      cases p <;> cases s <;>
        first
        | exact coupled_adv_of_noCorrupt _ (hno κ _ _)
        | exact coupled_adv_of_noCorrupt _ (hs _)
        | exact rhl_pure ⟨trivial, rfl, hs⟩
    · obtain ⟨rfl, hx⟩ := hx
      exact coupled_proto_of_noCorrupt P κ _ hx hs

/-- **Unconditional mode independence without new corruptions**: when `A.NoNewCorrupt` holds,
`.static` and `.adaptive` runs of `adaptiveTypedPushSystem` have identical `Option Bool` output
distributions, including the timeout mass, at every `fuel : ℕ` (with no query-budget or
fuel-threshold hypotheses). -/
theorem eval_run_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (hno : A.NoNewCorrupt)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem .static P A Z κ) z fuel).eval =
      (run (adaptiveTypedPushSystem .adaptive P A Z κ) z fuel).eval :=
  eval_run_eq_of_componentSim (noCorruptSim P A hno Z κ) z fuel

/-- Boolean form of `eval_run_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt`, reading a
timeout as `false`. -/
theorem eval_exec_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (hno : A.NoNewCorrupt)
    (Z : UC.AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (exec (adaptiveTypedPushSystem .static P A Z κ) z fuel).eval =
      (exec (adaptiveTypedPushSystem .adaptive P A Z κ) z fuel).eval := by
  rw [eval_exec, eval_exec,
    eval_run_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt P A hno]

/-! ### Unconditional static-bridge agreement under `ofStatic` / `toAdaptive` -/

private abbrev sLiftE : Option (UCEnvCont n In Out AdvQ AdvR) →
    Option (AdaptiveEnvCont n In Out AdvQ AdvR)
  | none => none
  | some ⟨.inl (i, x), c⟩ => some ⟨.inl (.party i x), fun o => UC.liftPartyQuery (c o)⟩
  | some ⟨.inr a, c⟩ => some ⟨.inr a, fun r => UC.liftPartyQuery (c r)⟩

private abbrev sLiftA {S : Type} : UCAdvState n In Out NetQ NetR AdvR S →
    AdaptiveAdvState n In Out NetQ NetR View AdvR S
  | .idle sA => .idle sA
  | .waiting c => .waiting fun nr => UC.liftStaticNetProgram (c nr.toRoutedNetR)

private abbrev sMapEnvIn : EnvDelivery (ucEnvSig n In Out AdvQ AdvR) →
    EnvDelivery (adaptiveEnvSig n In Out AdvQ AdvR)
  | .start z => .start z
  | .resume => .resume
  | .deliver ⟨.partyReply, y⟩ => .deliver ⟨.partyReply, .party y⟩
  | .deliver ⟨.advReply, y⟩ => .deliver ⟨.advReply, y⟩

private abbrev sMapIn : ∀ i : PushRole, PortInput (ucNodeSig n In Out NetQ NetR AdvQ AdvR i) →
    PortInput (adaptiveNodeSig n In Out NetQ NetR View AdvQ AdvR i)
  | .adv, ⟨.advQuery, x⟩ => ⟨.advQuery, x⟩
  | .adv, ⟨.netReply, y⟩ => ⟨.netReply, Sum.elim .party .net y⟩
  | .proto, ⟨.partyQuery, m⟩ => ⟨.partyQuery, .party m.1 m.2⟩
  | .proto, ⟨.netQuery, .inl m⟩ => ⟨.netQuery, .party m.1 m.2⟩
  | .proto, ⟨.netQuery, .inr nq⟩ => ⟨.netQuery, .net nq⟩

private abbrev OfStaticOut (i : PushRole) :
    PushOutcome (ucNodeSig n In Out NetQ NetR AdvQ AdvR i) →
      PushOutcome (adaptiveNodeSig n In Out NetQ NetR View AdvQ AdvR i) → Prop :=
  NodeOutcomeRel (ucWiring n In Out NetQ NetR AdvQ AdvR)
    (adaptiveWiring n In Out NetQ NetR View AdvQ AdvR) (fun d e => e = sMapEnvIn d)
    (fun i x y => y = sMapIn i x) i

private theorem coupled_env_ofStatic
    (p : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool) :
    Coupled (ucEnvAction <$> UC.advance p).eval
      (adaptiveEnvAction <$> UC.advance (UC.liftPartyQuery p)).eval fun x y =>
        EnvOutcomeRel (ucWiring n In Out NetQ NetR AdvQ AdvR)
          (adaptiveWiring n In Out NetQ NetR View AdvQ AdvR) (fun d e => e = sMapEnvIn d)
          (fun i a b => b = sMapIn i a) x.1 y.1 ∧ y.2 = sLiftE x.2 := by
  induction p using OracleComp.induction with
  | pure a => exact rhl_pure ⟨rfl, rfl⟩
  | query_bind q k ih =>
    rcases q with u | ⟨i, x⟩ | a
    · change Coupled (_ <$> (ProbComp.unifFin u >>= fun a => UC.advance (k a))).eval
        (_ <$> (ProbComp.unifFin u >>= fun a => UC.advance (UC.liftPartyQuery (k a)))).eval _
      simp only [map_bind, ProbComp.eval_bind]
      exact rhl_bind_same _ fun a _ => ih a
    all_goals exact rhl_pure ⟨.node rfl, rfl⟩

private theorem coupled_adv_ofStatic {S : Type}
    (p : ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
      (AdvR × S)) :
    Coupled (ucAdvAction (AdvQ := AdvQ) <$> UC.advance p).eval
      (adaptiveAdvAction <$> UC.advance (UC.liftStaticNetProgram (View := View) p)).eval
      fun x y => OfStaticOut .adv x.1 y.1 ∧ y.2 = sLiftA x.2 := by
  induction p using OracleComp.induction with
  | pure a => exact rhl_pure ⟨.env rfl, rfl⟩
  | query_bind q k ih =>
    rcases q with u | ⟨i, x⟩ | nq
    · change Coupled (_ <$> (ProbComp.unifFin u >>= fun a => UC.advance (k a))).eval
        (_ <$> (ProbComp.unifFin u >>= fun a => UC.advance (UC.liftStaticNetProgram (k a)))).eval _
      simp only [map_bind, ProbComp.eval_bind]
      exact rhl_bind_same _ fun a _ => ih a
    all_goals exact rhl_pure ⟨.node rfl, rfl⟩

private theorem coupled_proto_ofStatic (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) (C₀ : Finset (Fin n))
    (x : PortInput (ucProtoSig n In Out NetQ NetR))
    (t : UC.AdaptiveRouterState (P.machine κ).State View n) (ht : t.corrupted = C₀) :
    Coupled ((ucProtoComp P.toStatic κ C₀).handle x t.inner).eval
      ((adaptiveProtoComp mode P κ C₀).handle
        (sMapIn (AdvQ := AdvQ) (AdvR := AdvR) .proto x) t).eval fun y₁ y₂ =>
          OfStaticOut (AdvQ := AdvQ) (AdvR := AdvR) .proto y₁.1 y₂.1 ∧
            y₂.2.corrupted = C₀ ∧ y₂.2.inner = y₁.2 := by
  subst ht
  rcases x with ⟨_ | _, m⟩ <;> [skip; rcases m with m | nq] <;>
    try by_cases hi : m.1 ∈ t.corrupted
  all_goals
    simp only [ucProtoComp, adaptiveProtoComp, adaptiveClosedProtoComp, UC.corruptRouter,
      UC.adaptiveRouter, UC.routeNet, UC.AdaptiveProtocol.toStatic, sMapIn, StateT.run_map,
      StateT.run_pure, *, ↓reduceIte]
    simp only [StateT.run, *, ↓reduceIte, map_eq_pure_bind, Machine.closeProgram_bind,
      Machine.closeProgram_pure, bind_assoc, pure_bind]
    first
    | exact rhl_pure ⟨.env rfl, rfl, rfl⟩
    | exact rhl_pure ⟨.node rfl, rfl, rfl⟩
    | simp only [ProbComp.eval_bind, ProbComp.eval_pure]
      refine rhl_bind_same _ fun _ _ => rhl_pure ⟨?_, rfl, rfl⟩
      first | exact .env rfl | exact .node rfl

private def ofStaticSim (mode : UC.CorruptionMode)
    (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : ℕ → Finset (Fin n))
    (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) :
    ComponentSim (ucTypedPushSystem P.toStatic A (C κ) Z κ)
      (adaptiveTypedPushSystem mode P (UC.AdaptiveAdversary.ofStatic A C) Z.toAdaptive κ) where
  RelDelivery d e := e = sMapEnvIn d
  RelInput i x y := y = sMapIn i x
  RelEnv s t := t = sLiftE s
  RelNode
    | .adv => fun s t => t = sLiftA s
    | .proto => fun s t => t.corrupted = C κ ∧ t.inner = s
  start_rel _ := rfl
  resume_rel := rfl
  env_init := rhl_pure rfl
  node_init := by
    rintro (_ | _) <;>
      simp only [adaptiveTypedPushSystem, ucTypedPushSystem, execSystem, adaptiveAdvComp, ucAdvComp,
        adaptiveProtoComp, adaptiveClosedProtoComp, ucProtoComp, UC.AdaptiveProtocol.toStatic,
        UC.adaptiveRouter, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
        ← PMF.bind_pure_comp]
    · exact rhl_bind_same _ fun _ _ => rhl_pure rfl
    · exact rhl_bind_same _ fun _ _ => rhl_pure ⟨rfl, rfl⟩
  env_handle := by
    rintro (_ | ⟨_ | _, _⟩ | _) _ (_ | ⟨_ | _, _⟩) _ rfl rfl
    all_goals first | exact coupled_env_ofStatic _ | exact rhl_pure ⟨rfl, rfl⟩
  node_handle := by
    rintro (_ | _) ⟨p, m⟩ _ s t rfl hs
    · obtain rfl := hs
      cases p <;> cases s <;> try cases m
      all_goals first | exact coupled_adv_ofStatic _ | exact rhl_pure ⟨trivial, rfl⟩
    · obtain ⟨hC, rfl⟩ := hs
      exact coupled_proto_ofStatic mode P κ _ ⟨p, m⟩ t hC

/-- **Unconditional static-bridge consistency**: for any `mode : UC.CorruptionMode`, lifting a
static adversary `A` via `UC.AdaptiveAdversary.ofStatic` and a static environment `Z` via
`UC.Environment.toAdaptive` makes the `Option Bool` output distribution of
`adaptiveTypedPushSystem`, including the timeout mass, agree identically with that of
`ucTypedPushSystem P.toStatic A (C κ) Z κ` at every `fuel : ℕ` (with no query-budget or
fuel-threshold hypotheses). -/
theorem eval_run_adaptiveTypedPushSystem_ofStatic
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : ℕ → Finset (Fin n))
    (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem mode P (UC.AdaptiveAdversary.ofStatic A C)
        Z.toAdaptive κ) z fuel).eval =
      (run (ucTypedPushSystem P.toStatic A (C κ) Z κ) z fuel).eval :=
  (eval_run_eq_of_componentSim (ofStaticSim mode P A C Z κ) z fuel).symm

/-- Boolean form of `eval_run_adaptiveTypedPushSystem_ofStatic`, reading a timeout as `false`. -/
theorem eval_exec_adaptiveTypedPushSystem_ofStatic
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n In Out NetQ NetR View)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : ℕ → Finset (Fin n))
    (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (exec (adaptiveTypedPushSystem mode P (UC.AdaptiveAdversary.ofStatic A C)
        Z.toAdaptive κ) z fuel).eval =
      (exec (ucTypedPushSystem P.toStatic A (C κ) Z κ) z fuel).eval := by
  rw [eval_exec, eval_exec, eval_run_adaptiveTypedPushSystem_ofStatic]

end Cslib.Crypto.Protocols.UC.TypedPush
