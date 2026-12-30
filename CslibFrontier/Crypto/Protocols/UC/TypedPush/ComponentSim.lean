/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.PRHL
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Link

/-!
# Relational component simulation between typed-push systems

`StateSim` (`CslibFrontier/Crypto/Protocols/UC/TypedPush/Link.lean`) compares two systems over the
*same* port signatures along state *functions*. This module proves the relational, cross-signature
counterpart: two `TypedSystem`s over the same node set, with possibly different port signatures and
wirings, have the same `run` distribution at every fuel as soon as their components are
`Cslib.Crypto.Game.PRHL.Coupled` one activation at a time.

A client supplies relations on environment deliveries, node inputs, and component states.
`EnvOutcomeRel` and `NodeOutcomeRel` route both outcomes through their wirings and compare the
resulting `ActiveToken`s, so no separate hypothesis on the two wirings is needed. Because the
relations may carry invariants (for example on the messages that can occur on a wire), the same
theorem covers message relabelling and invariant-restricted replacement of a component.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.TokenRel`, `EnvOutcomeRel`, `NodeOutcomeRel`: relations on
  active tokens and on wired outcomes induced by relations on deliveries and node inputs.
* `Cslib.Crypto.Protocols.UC.TypedPush.ComponentSim`: componentwise relational simulation.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_eq_of_componentSim`,
  `eval_exec_eq_of_componentSim`: equality of `run` (including timeout mass) and `exec` at every
  fuel.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability Cslib.Crypto.Game.PRHL

variable {Node : Type} {eSig₁ eSig₂ : PortSig} {nSig₁ nSig₂ : Node → PortSig}

/-- Relation on active tokens induced by a relation on environment deliveries and a family of
relations on node inputs: both tokens address the same participant with related payloads. -/
inductive TokenRel (RD : EnvDelivery eSig₁ → EnvDelivery eSig₂ → Prop)
    (RI : ∀ i, PortInput (nSig₁ i) → PortInput (nSig₂ i) → Prop) :
    ActiveToken eSig₁ nSig₁ → ActiveToken eSig₂ nSig₂ → Prop
  /-- Both environments hold the token with related deliveries. -/
  | env {d₁ d₂} (h : RD d₁ d₂) : TokenRel RD RI (.env d₁) (.env d₂)
  /-- The same node holds the token with related inputs. -/
  | node {i x₁ x₂} (h : RI i x₁ x₂) : TokenRel RD RI (.node i x₁) (.node i x₂)

/-- Related environment outcomes: equal decisions, or emissions routed to related tokens. -/
@[expose] def EnvOutcomeRel (W₁ : Wiring eSig₁ nSig₁) (W₂ : Wiring eSig₂ nSig₂)
    (RD : EnvDelivery eSig₁ → EnvDelivery eSig₂ → Prop)
    (RI : ∀ i, PortInput (nSig₁ i) → PortInput (nSig₂ i) → Prop) :
    EnvOutcome eSig₁ → EnvOutcome eSig₂ → Prop
  | .decide b₁, .decide b₂ => b₁ = b₂
  | .emit p₁ m₁, .emit p₂ m₂ =>
    TokenRel RD RI (.ofDest (W₁.fromEnv p₁) m₁) (.ofDest (W₂.fromEnv p₂) m₂)
  | _, _ => False

/-- Related outcomes of node `i`: both yield, both halt, or emissions routed to related tokens. -/
@[expose] def NodeOutcomeRel (W₁ : Wiring eSig₁ nSig₁) (W₂ : Wiring eSig₂ nSig₂)
    (RD : EnvDelivery eSig₁ → EnvDelivery eSig₂ → Prop)
    (RI : ∀ i, PortInput (nSig₁ i) → PortInput (nSig₂ i) → Prop) (i : Node) :
    PushOutcome (nSig₁ i) → PushOutcome (nSig₂ i) → Prop
  | .yield, .yield | .halt, .halt => True
  | .emit p₁ m₁, .emit p₂ m₂ =>
    TokenRel RD RI (.ofDest (W₁.fromNode i p₁) m₁) (.ofDest (W₂.fromNode i p₂) m₂)
  | _, _ => False

/-- Componentwise relational simulation between two systems over the same node set: related
activations of related component states are coupled with related outcomes and related states. -/
structure ComponentSim (S₁ : TypedSystem eSig₁ nSig₁) (S₂ : TypedSystem eSig₂ nSig₂) : Type where
  /-- Relation on environment deliveries. -/
  RelDelivery : EnvDelivery eSig₁ → EnvDelivery eSig₂ → Prop
  /-- Relation on inputs of each node. -/
  RelInput : ∀ i, PortInput (nSig₁ i) → PortInput (nSig₂ i) → Prop
  /-- Relation on environment states. -/
  RelEnv : S₁.env.State → S₂.env.State → Prop
  /-- Relation on the states of each node. -/
  RelNode : ∀ i, (S₁.comp i).State → (S₂.comp i).State → Prop
  /-- Equal auxiliary inputs start both environments in related deliveries. -/
  start_rel : ∀ aux, RelDelivery (.start aux) (.start aux)
  /-- Resumption is related to itself. -/
  resume_rel : RelDelivery .resume .resume
  /-- Coupled environment initializers. -/
  env_init : Coupled S₁.env.init.eval S₂.env.init.eval RelEnv
  /-- Coupled node initializers. -/
  node_init : ∀ i, Coupled (S₁.comp i).init.eval (S₂.comp i).init.eval (RelNode i)
  /-- Coupled environment activations. -/
  env_handle : ∀ {d₁ d₂ s₁ s₂}, RelDelivery d₁ d₂ → RelEnv s₁ s₂ →
    Coupled (S₁.env.handle d₁ s₁).eval (S₂.env.handle d₂ s₂).eval fun x₁ x₂ =>
      EnvOutcomeRel S₁.wiring S₂.wiring RelDelivery RelInput x₁.1 x₂.1 ∧ RelEnv x₁.2 x₂.2
  /-- Coupled node activations. -/
  node_handle : ∀ i {x₁ x₂ s₁ s₂}, RelInput i x₁ x₂ → RelNode i s₁ s₂ →
    Coupled ((S₁.comp i).handle x₁ s₁).eval ((S₂.comp i).handle x₂ s₂).eval fun y₁ y₂ =>
      NodeOutcomeRel S₁.wiring S₂.wiring RelDelivery RelInput i y₁.1 y₂.1 ∧ RelNode i y₁.2 y₂.2

variable {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂}

private abbrev ComponentSim.RelState (sim : ComponentSim S₁ S₂) (a : SystemState S₁)
    (b : SystemState S₂) : Prop :=
  sim.RelEnv a.env b.env ∧ ∀ i, sim.RelNode i (a.node i) (b.node i)

private abbrev ComponentSim.RelCfg (sim : ComponentSim S₁ S₂)
    (x : SchedulerState eSig₁ nSig₁ × SystemState S₁)
    (y : SchedulerState eSig₂ nSig₂ × SystemState S₂) : Prop :=
  x.1.output = y.1.output ∧ x.1.halted = y.1.halted ∧
    TokenRel sim.RelDelivery sim.RelInput x.1.token y.1.token ∧ sim.RelState x.2 y.2

private theorem coupled_pi {k : ℕ} {α β : Fin k → Type} {f : ∀ i, ProbComp (α i)}
    {g : ∀ i, ProbComp (β i)} {R : ∀ i, α i → β i → Prop}
    (h : ∀ i, Coupled (f i).eval (g i).eval (R i)) :
    Coupled (ProbComp.eval (OracleComp.pi f)) (ProbComp.eval (OracleComp.pi g)) fun a b =>
      ∀ i, R i (a i) (b i) := by
  induction k with
  | zero =>
    simp only [OracleComp.pi_zero, ProbComp.eval_pure]
    exact rhl_pure fun i => i.elim0
  | succ k ih =>
    simp only [OracleComp.pi_succ, ProbComp.eval_bind, ProbComp.eval_map]
    refine rhl_bind (h 0) fun a b hab => ?_
    simp only [← PMF.bind_pure_comp]
    exact rhl_bind (ih fun i => h i.succ) fun _ _ hs => rhl_pure (Fin.cases hab hs)

private theorem ComponentSim.coupled_init [FinEnum Node] (sim : ComponentSim S₁ S₂) :
    Coupled (initSystem S₁).eval (initSystem S₂).eval sim.RelState := by
  have hcast : ∀ {i j : Node} (h : i = j) (a : (S₁.comp i).State) (b : (S₂.comp i).State),
      sim.RelNode i a b → sim.RelNode j (cast (congrArg (fun j => (S₁.comp j).State) h) a)
        (cast (congrArg (fun j => (S₂.comp j).State) h) b) := by
    rintro i _ rfl a b hab
    exact hab
  simp only [initSystem, ProbComp.eval_bind, ProbComp.eval_pure]
  exact rhl_bind sim.env_init fun _ _ hE =>
    rhl_bind (coupled_pi fun k => sim.node_init (FinEnum.equiv.symm k)) fun _ _ hN =>
      rhl_pure ⟨hE, fun i => hcast (FinEnum.equiv.symm_apply_apply i) _ _ (hN (FinEnum.equiv i))⟩

variable [DecidableEq Node]

private theorem ComponentSim.coupled_step (sim : ComponentSim S₁ S₂)
    {ts₁ : SchedulerState eSig₁ nSig₁} {ts₂ : SchedulerState eSig₂ nSig₂}
    {st₁ : SystemState S₁} {st₂ : SystemState S₂} (h : sim.RelCfg (ts₁, st₁) (ts₂, st₂)) :
    Coupled (step S₁ ts₁ st₁).eval (step S₂ ts₂ st₂).eval sim.RelCfg := by
  obtain ⟨hO, hH, hT, hE, hN⟩ := h
  dsimp only at hO hH hT hE hN
  cases ho : ts₁.output with
  | some b =>
    have hs : ts₁.output.isSome := Option.isSome_of_eq_some ho
    rw [step_of_output_isSome S₁ hs, step_of_output_isSome S₂ (hO ▸ hs)]
    exact rhl_pure ⟨hO, hH, hT, hE, hN⟩
  | none =>
    have ho₂ : ts₂.output = none := hO ▸ ho
    generalize ht₁ : ts₁.token = t₁ at hT
    generalize ht₂ : ts₂.token = t₂ at hT
    cases hT with
    | env hd =>
      rw [step_env S₁ ho ht₁, step_env S₂ ho₂ ht₂, ProbComp.eval_bind, ProbComp.eval_bind]
      refine rhl_bind (sim.env_handle hd hE) fun ⟨o₁, _⟩ ⟨o₂, _⟩ ⟨hoR, hs⟩ => ?_
      cases o₁ <;> cases o₂ <;> try exact hoR.elim
      · exact rhl_pure ⟨hO, hH, hoR, hs, hN⟩
      · exact rhl_pure ⟨congrArg some hoR, hH, ht₁ ▸ ht₂ ▸ .env hd, hs, hN⟩
    | @node i x₁ x₂ hi =>
      by_cases hh : i ∈ ts₁.halted
      · rw [step_node_of_mem_halted S₁ ho ht₁ hh, step_node_of_mem_halted S₂ ho₂ ht₂ (hH ▸ hh)]
        exact rhl_pure ⟨hO, hH, .env sim.resume_rel, hE, hN⟩
      · rw [step_node_of_not_mem_halted S₁ ho ht₁ hh,
          step_node_of_not_mem_halted S₂ ho₂ ht₂ (hH ▸ hh), ProbComp.eval_bind, ProbComp.eval_bind]
        refine rhl_bind (sim.node_handle i hi (hN i)) fun ⟨o₁, s₁⟩ ⟨o₂, s₂⟩ ⟨hoR, hs⟩ => ?_
        have hN' : ∀ j, sim.RelNode j ((st₁.updateNode i s₁).node j)
            ((st₂.updateNode i s₂).node j) := fun j => by
          by_cases hj : j = i
          · subst hj
            simpa only [SystemState.updateNode_node_self] using hs
          · simpa only [SystemState.updateNode_node_ne _ hj] using hN j
        cases o₁ <;> cases o₂ <;> try exact hoR.elim
        · exact rhl_pure ⟨hO, hH, hoR, hE, hN'⟩
        · exact rhl_pure ⟨hO, hH, .env sim.resume_rel, hE, hN'⟩
        · exact rhl_pure ⟨hO, congrArg (insert i) hH, .env sim.resume_rel, hE, hN'⟩

/-- Componentwise relational simulation gives equal `run` distributions at every fuel, including
the timeout mass at `none`. -/
theorem eval_run_eq_of_componentSim [FinEnum Node] (sim : ComponentSim S₁ S₂) (aux : List Bool)
    (fuel : ℕ) : (run S₁ aux fuel).eval = (run S₂ aux fuel).eval := by
  have hrun : ∀ k x y, sim.RelCfg x y →
      Coupled (runFrom S₁ k x.1 x.2).eval (runFrom S₂ k y.1 y.2).eval sim.RelCfg := fun k => by
    induction k with
    | zero => exact fun _ _ h => by simpa only [runFrom_zero, ProbComp.eval_pure] using rhl_pure h
    | succ k ih =>
      intro x y h
      simp only [runFrom_succ, ProbComp.eval_bind]
      exact rhl_bind (sim.coupled_step h) ih
  simp only [eval_run, ← PMF.bind_pure_comp]
  exact coupled_eq_iff.mp (rhl_bind sim.coupled_init fun _ _ hs =>
    rhl_bind (hrun fuel (.initial aux, _) (.initial aux, _)
      ⟨rfl, rfl, .env (sim.start_rel aux), hs⟩) fun _ _ h => rhl_pure h.1)

/-- Componentwise relational simulation gives equal `exec` distributions at every fuel. -/
theorem eval_exec_eq_of_componentSim [FinEnum Node] (sim : ComponentSim S₁ S₂) (aux : List Bool)
    (fuel : ℕ) : (exec S₁ aux fuel).eval = (exec S₂ aux fuel).eval := by
  rw [eval_exec, eval_exec, eval_run_eq_of_componentSim sim]

end Cslib.Crypto.Protocols.UC.TypedPush
