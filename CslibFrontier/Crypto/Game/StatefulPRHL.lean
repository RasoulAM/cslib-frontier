/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.PRHL
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Stateful pRHL couplings for oracle computations

Relational coupling rules lifting `Cslib.Crypto.Game.PRHL.Coupled` from single stateful oracle
steps to arbitrary (unbounded) `ProbOracleComp` executions over possibly distinct state types
`σ₁` and `σ₂`.

The core rule `rhl_runWith_until` maintains a pre-divergence state relation `I : σ₁ → σ₂ → Prop`
in lockstep (matching oracle replies) until a step enters a post-divergence relation
`J : σ₁ → σ₂ → Prop` preserved independently by each handler's supported transitions. Once `J`
holds, the two runs may receive different replies and follow different continuations; the
independent product coupling `rhl_prod` together with `ProbOracleComp.runWith_invariant` keeps
`J` intact. Choosing `J` to depend only on `σ₁`, only on `σ₂`, on both states, or to be `False`
covers one-sided dead-state, one-sided absorbing-win/bad-event, two-sided absorbing, and exact
lockstep (`rhl_runWith`) bisimulations in one statement. Thin `ProbOracleComp.runState`
counterparts (`rhl_runState_until` and `rhl_runState`) unpack `ProbOracleComp.eval_runState` for
`StateT σ ProbComp` handlers.

This module is library infrastructure with no new definitions or cited theorem endpoints.

## Main results

* `Cslib.Crypto.Game.PRHL.rhl_prod`: independent product coupling for any relation holding across
  the Cartesian product of the two supports.
* `Cslib.Crypto.Game.PRHL.rhl_map_true_le`: monotonicity of pushed-forward Boolean `true`-mass
  under an exact coupling.
* `Cslib.Crypto.Game.PRHL.rhl_runWith_until`: heterogeneous stateful `ProbOracleComp.runWith`
  coupling up to an independently absorbing post-divergence relation `J`.
* `Cslib.Crypto.Game.PRHL.rhl_runWith`: exact lockstep heterogeneous `ProbOracleComp.runWith`
  coupling preserving a binary state invariant `I`.
-/

public section

namespace Cslib.Crypto.Game.PRHL

open Cslib.Probability

universe u v

/-! ### Product coupling and Boolean pushforward extraction -/

/-- Independent product coupling: `μ₁` and `μ₂` are coupled by `R` whenever `R a b` holds for
every `a ∈ μ₁.support` and `b ∈ μ₂.support`. -/
theorem rhl_prod {α : Type u} {β : Type v} {μ₁ : PMF α} {μ₂ : PMF β} {R : α → β → Prop}
    (h : ∀ a ∈ μ₁.support, ∀ b ∈ μ₂.support, R a b) :
    Coupled μ₁ μ₂ R := by
  refine ⟨Probability.PMF.indepCoupling μ₁ μ₂,
    Probability.PMF.isCoupling_indepCoupling μ₁ μ₂, fun p hp => ?_⟩
  supp_cases hp [Probability.PMF.indepCoupling] with ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

/-- Monotonicity of pushed-forward Boolean `true`-mass from an exact coupling. -/
theorem rhl_map_true_le {α : Type u} {β : Type v} {μ₁ : PMF α} {μ₂ : PMF β}
    {R : α → β → Prop} {f₁ : α → Bool} {f₂ : β → Bool}
    (h : Coupled μ₁ μ₂ R) (hf : ∀ a b, R a b → f₁ a = true → f₂ b = true) :
    (μ₁.map f₁) true ≤ (μ₂.map f₂) true := by
  rw [← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact rhl_prob_le h hf

/-! ### Stateful oracle couplings -/

/-- Heterogeneous stateful coupling for `ProbOracleComp.runWith` up to an independently absorbing
relation `J`. From states satisfying `I`, each query couples the two handlers so that either
replies agree and `I` is preserved, or the new states satisfy `J`. Once `J` holds, each handler
preserves `J` on its own coordinate across arbitrary diverging continuations. -/
theorem rhl_runWith_until {Query σ₁ σ₂ α : Type} {spec : Query → Type}
    {o₁ : (q : Query) → StateT σ₁ PMF (spec q)}
    {o₂ : (q : Query) → StateT σ₂ PMF (spec q)}
    (I J : σ₁ → σ₂ → Prop)
    (hstep : ∀ q s₁ s₂, I s₁ s₂ →
      Coupled (o₁ q s₁) (o₂ q s₂)
        (fun z₁ z₂ => (z₁.1 = z₂.1 ∧ I z₁.2 z₂.2) ∨ J z₁.2 z₂.2))
    (hJ₁ : ∀ q s₁ s₂, J s₁ s₂ → ∀ z ∈ (o₁ q s₁).support, J z.2 s₂)
    (hJ₂ : ∀ q s₁ s₂, J s₁ s₂ → ∀ z ∈ (o₂ q s₂).support, J s₁ z.2)
    (prog : ProbOracleComp spec α) {s₁ : σ₁} {s₂ : σ₂} (hinit : I s₁ s₂ ∨ J s₁ s₂) :
    Coupled (ProbOracleComp.runWith o₁ prog s₁) (ProbOracleComp.runWith o₂ prog s₂)
      (fun z₁ z₂ => (z₁.1 = z₂.1 ∧ I z₁.2 z₂.2) ∨ J z₁.2 z₂.2) := by
  have hdiv (p₁ p₂ : ProbOracleComp spec α) {t₁ : σ₁} {t₂ : σ₂} (hJ : J t₁ t₂) :
      Coupled (ProbOracleComp.runWith o₁ p₁ t₁) (ProbOracleComp.runWith o₂ p₂ t₂)
        (fun z₁ z₂ => (z₁.1 = z₂.1 ∧ I z₁.2 z₂.2) ∨ J z₁.2 z₂.2) :=
    rhl_prod fun z₁ hz₁ z₂ hz₂ => Or.inr <|
      ProbOracleComp.runWith_invariant o₂ (fun u => J z₁.2 u)
        (fun q u hu a u' hm => hJ₂ q z₁.2 u hu (a, u') hm) p₂ t₂
        (ProbOracleComp.runWith_invariant o₁ (fun u => J u t₂)
          (fun q u hu a u' hm => hJ₁ q u t₂ hu (a, u') hm) p₁ t₁ hJ z₁.1 z₁.2 hz₁)
        z₂.1 z₂.2 hz₂
  induction prog using ProbOracleComp.induction generalizing s₁ s₂ with
  | pure a =>
    rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure]
    exact rhl_pure (hinit.imp (fun hI => ⟨rfl, hI⟩) id)
  | sample_bind _ _ ih =>
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
    exact rhl_bind_same _ fun i _ => ih i hinit
  | query_bind q cont ih =>
    rcases hinit with hI | hJ
    · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_query]
      refine rhl_bind (hstep q s₁ s₂ hI) ?_
      rintro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ (⟨rfl, hI'⟩ | hJ')
      · exact ih a₁ (Or.inl hI')
      · exact hdiv (cont a₁) (cont a₂) hJ'
    · exact hdiv _ _ hJ

/-- Exact lockstep heterogeneous stateful coupling for `ProbOracleComp.runWith`: if every query
from `I`-related states couples the two handlers with equal replies and `I`-related next states,
then running any `ProbOracleComp` preserves `I` and yields equal outputs. -/
theorem rhl_runWith {Query σ₁ σ₂ α : Type} {spec : Query → Type}
    {o₁ : (q : Query) → StateT σ₁ PMF (spec q)}
    {o₂ : (q : Query) → StateT σ₂ PMF (spec q)}
    (I : σ₁ → σ₂ → Prop)
    (hstep : ∀ q s₁ s₂, I s₁ s₂ →
      Coupled (o₁ q s₁) (o₂ q s₂) (fun z₁ z₂ => z₁.1 = z₂.1 ∧ I z₁.2 z₂.2))
    (prog : ProbOracleComp spec α) {s₁ : σ₁} {s₂ : σ₂} (hinit : I s₁ s₂) :
    Coupled (ProbOracleComp.runWith o₁ prog s₁) (ProbOracleComp.runWith o₂ prog s₂)
      (fun z₁ z₂ => z₁.1 = z₂.1 ∧ I z₁.2 z₂.2) :=
  rhl_conseq
    (rhl_runWith_until I (fun _ _ => False)
      (fun q s₁ s₂ hI => rhl_conseq (hstep q s₁ s₂ hI) fun _ _ => Or.inl)
      (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim) prog (Or.inl hinit))
    fun _ _ h => h.elim id False.elim

/-- `ProbOracleComp.runState` counterpart of `rhl_runWith_until` for `StateT σ ProbComp`
handlers. -/
theorem rhl_runState_until {Query σ₁ σ₂ α : Type} {spec : Query → Type}
    {o₁ : (q : Query) → StateT σ₁ ProbComp (spec q)}
    {o₂ : (q : Query) → StateT σ₂ ProbComp (spec q)}
    (I J : σ₁ → σ₂ → Prop)
    (hstep : ∀ q s₁ s₂, I s₁ s₂ →
      Coupled (ProbComp.eval ((o₁ q).run s₁)) (ProbComp.eval ((o₂ q).run s₂))
        (fun z₁ z₂ => (z₁.1 = z₂.1 ∧ I z₁.2 z₂.2) ∨ J z₁.2 z₂.2))
    (hJ₁ : ∀ q s₁ s₂, J s₁ s₂ → ∀ z ∈ (ProbComp.eval ((o₁ q).run s₁)).support, J z.2 s₂)
    (hJ₂ : ∀ q s₁ s₂, J s₁ s₂ → ∀ z ∈ (ProbComp.eval ((o₂ q).run s₂)).support, J s₁ z.2)
    (prog : ProbOracleComp spec α) {s₁ : σ₁} {s₂ : σ₂} (hinit : I s₁ s₂ ∨ J s₁ s₂) :
    Coupled (ProbComp.eval ((prog.runState o₁).run s₁))
      (ProbComp.eval ((prog.runState o₂).run s₂))
      (fun z₁ z₂ => (z₁.1 = z₂.1 ∧ I z₁.2 z₂.2) ∨ J z₁.2 z₂.2) := by
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState]
  exact rhl_runWith_until I J hstep hJ₁ hJ₂ prog hinit

/-- `ProbOracleComp.runState` counterpart of `rhl_runWith` for `StateT σ ProbComp` handlers. -/
theorem rhl_runState {Query σ₁ σ₂ α : Type} {spec : Query → Type}
    {o₁ : (q : Query) → StateT σ₁ ProbComp (spec q)}
    {o₂ : (q : Query) → StateT σ₂ ProbComp (spec q)}
    (I : σ₁ → σ₂ → Prop)
    (hstep : ∀ q s₁ s₂, I s₁ s₂ →
      Coupled (ProbComp.eval ((o₁ q).run s₁)) (ProbComp.eval ((o₂ q).run s₂))
        (fun z₁ z₂ => z₁.1 = z₂.1 ∧ I z₁.2 z₂.2))
    (prog : ProbOracleComp spec α) {s₁ : σ₁} {s₂ : σ₂} (hinit : I s₁ s₂) :
    Coupled (ProbComp.eval ((prog.runState o₁).run s₁))
      (ProbComp.eval ((prog.runState o₂).run s₂))
      (fun z₁ z₂ => z₁.1 = z₂.1 ∧ I z₁.2 z₂.2) := by
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState]
  exact rhl_runWith I hstep prog hinit

-- Boundary witness: once a query triggers a one-sided absorbing flag on the left, the two
-- handlers may return distinct replies and take different continuations while keeping `J`.
private example :
    let o₁ : Unit → StateT Bool PMF Bool := fun _ _ => PMF.pure (true, true)
    let o₂ : Unit → StateT Bool PMF Bool := fun _ s => PMF.pure (false, !s)
    let prog : ProbOracleComp (fun _ : Unit => Bool) Bool :=
      ProbOracleComp.query () >>= fun b => if b then ProbOracleComp.query () else pure false
    Coupled (ProbOracleComp.runWith o₁ prog false) (ProbOracleComp.runWith o₂ prog false)
      (fun z₁ z₂ => (z₁.1 = z₂.1 ∧ z₁.2 = false ∧ z₂.2 = false) ∨ z₁.2 = true) :=
  rhl_runWith_until (fun s₁ s₂ => s₁ = false ∧ s₂ = false) (fun s₁ _ => s₁ = true)
    (fun _ _ _ _ => rhl_pure (Or.inr rfl))
    (fun _ _ _ _ _ hz => by simpa using (PMF.mem_support_pure_iff _ _).mp hz ▸ rfl)
    (fun _ _ _ h _ _ => h) _ (Or.inl ⟨rfl, rfl⟩)

end Cslib.Crypto.Game.PRHL
