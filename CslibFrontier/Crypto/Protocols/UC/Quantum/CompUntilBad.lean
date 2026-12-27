/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Invariant

/-!
# Identical until bad through a composition

`QMachine.advantage_run_le_of_identicalUntilBad` compares two **closed** machines on one state.
`QMachine.IdenticalUntilBad` itself allows activations with imports. This file shows that the
relation is preserved by composing both machines with any machine `H`
(`QMachine.IdenticalUntilBad.comp`), with the bad event read on the first component of the
composite state `σ × H.State`. With a closed `H` the difference lemma then applies to the
compositions (`QMachine.advantage_run_comp_le_of_identicalUntilBad`).

An activation of `M.comp H` is `M`'s activation run against `H` placed below it
(`QMachine.comp_handle_run_below`). Running against a machine distributes over the common program
and the two continuations of `IdenticalUntilBad.agree`, and `H`'s state is carried along.

## Main results

* `QMachine.IdenticalUntilBad.comp`: identical until `bad` is preserved by `comp`, with
  `bad ∘ Prod.fst`.
* `QMachine.advantage_run_comp_le_of_identicalUntilBad`: **the difference lemma through `comp`**,
  for every closed `H`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

namespace QMachine

variable {O OH : Type} {ιI ιJ ιE : Type} {LI : ιI → Type} {I : ιI → Type} {LJ : ιJ → Type}
  {J : ιJ → Type} {LE : ιE → Type} {E : ιE → Type}

/-- A program ending in a bad state, run against `H` below, as a program ending in a bad state of
the composition. -/
private theorem comp_bad_cont (M : QMachine O LJ J LE E) (H : QMachine OH LI I LJ J) (q : ιE)
    {bad : M.State → Prop}
    (b : ProbOracleComp (QPorts (O ⊕ LE q) LJ J) (E q × {t // bad t})) (h : H.State) :
    Equiv.prodAssoc _ _ _ <$> (H.below O (Function.Embedding.refl _)).runFrom
        ((fun y => (y.1, y.2.val)) <$> b) h =
      (fun y => (y.1, y.2.val)) <$>
        ((fun ⟨⟨r, s⟩, t⟩ => (r, (⟨(s.val, t), s.property⟩ :
            {t : M.State × H.State // bad t.1}))) <$>
          (H.below O (Function.Embedding.refl _)).runFrom b h) := by
  rw [Machine.runFrom_map, Functor.map_map, Functor.map_map]
  rfl

/-- **Identical until bad is preserved by composition**: if the activations `h₁` and `h₂` with
imports `LJ`/`J` are identical until `bad`, then the activations of their compositions with any
machine `H` answering those imports are identical until `bad` on the first component. The common
program of a good state is the common program run against `H`. The continuations are the
continuations run against `H` from the state it reached. -/
theorem IdenticalUntilBad.comp {σ : Type} {init₁ init₂ : ProbComp σ}
    {h₁ h₂ : (q : ιE) → StateT σ (ProbOracleComp (QPorts (O ⊕ LE q) LJ J)) (E q)}
    {bad : σ → Prop} (h : IdenticalUntilBad h₁ h₂ bad) (H : QMachine OH LI I LJ J) :
    IdenticalUntilBad (O := O ⊕ OH) ((QMachine.mk σ init₁ h₁).comp H).handle
      ((QMachine.mk σ init₂ h₂).comp H).handle (fun st : σ × H.State => bad st.1) where
  agree q st hs := by
    obtain ⟨γ, p, b₁, b₂, e₁, e₂⟩ := h.agree q st.1 hs
    let B := H.below O (Function.Embedding.refl ((O ⊕ OH) ⊕ LE q))
    let split : ((E q × {t // ¬bad t}) ⊕ γ) × H.State →
        (E q × {t : σ × H.State // ¬bad t.1}) ⊕ (γ × H.State) := fun x =>
      Sum.elim (fun y => Sum.inl (y.1, ⟨(y.2.val, x.2), y.2.property⟩))
        (fun c => Sum.inr (c, x.2)) x.1
    let lift (b : γ → ProbOracleComp (QPorts (O ⊕ LE q) LJ J) (E q × {t // bad t})) :
        γ × H.State → ProbOracleComp (QPorts ((O ⊕ OH) ⊕ LE q) LI I)
          (E q × {t : σ × H.State // bad t.1}) := fun c =>
      (fun ⟨⟨r, s⟩, t⟩ => (r, ⟨(s.val, t), s.property⟩)) <$> B.runFrom (b c.1) c.2
    have key : ∀ (h' : (q : ιE) → StateT σ (ProbOracleComp (QPorts (O ⊕ LE q) LJ J)) (E q))
        (init' : ProbComp σ)
        (b : γ → ProbOracleComp (QPorts (O ⊕ LE q) LJ J) (E q × {t // bad t})),
        (h' q).run st.1 = p >>= Sum.elim (fun x => pure (x.1, x.2.val))
          (fun c => (fun y => (y.1, y.2.val)) <$> b c) →
        (((QMachine.mk σ init' h').comp H).handle q).run st =
          (split <$> B.runFrom p st.2) >>= Sum.elim (fun x => pure (x.1, x.2.val))
            (fun c => (fun y => (y.1, y.2.val)) <$> lift b c) := by
      intro h' init' b e
      rw [QMachine.comp_handle_run_below]
      change Equiv.prodAssoc _ _ _ <$> B.runFrom ((h' q).run st.1) st.2 = _
      rw [e, _root_.bind_map_left, Machine.runFrom_bind, _root_.map_bind]
      refine bind_congr fun x => ?_
      rcases x with ⟨x | c, h''⟩
      · rfl
      · exact comp_bad_cont (QMachine.mk σ init' h') H q (b c) h''
    exact ⟨γ × H.State, split <$> B.runFrom p st.2, lift b₁, lift b₂, key h₁ init₁ b₁ e₁,
      key h₂ init₂ b₂ e₂⟩
  absorb_first q st hs := by
    obtain ⟨b, hb⟩ := h.absorb_first q st.1 hs
    refine ⟨(fun ⟨⟨r, s⟩, t⟩ => (r, ⟨(s.val, t), s.property⟩)) <$>
      (H.below O (Function.Embedding.refl _)).runFrom b st.2, ?_⟩
    rw [QMachine.comp_handle_run_below]
    change Equiv.prodAssoc _ _ _ <$> (H.below O (Function.Embedding.refl _)).runFrom
      ((h₁ q).run st.1) st.2 = _
    rw [hb]
    exact comp_bad_cont (QMachine.mk σ init₁ h₁) H q b st.2
  absorb_second q st hs := by
    obtain ⟨b, hb⟩ := h.absorb_second q st.1 hs
    refine ⟨(fun ⟨⟨r, s⟩, t⟩ => (r, ⟨(s.val, t), s.property⟩)) <$>
      (H.below O (Function.Embedding.refl _)).runFrom b st.2, ?_⟩
    rw [QMachine.comp_handle_run_below]
    change Equiv.prodAssoc _ _ _ <$> (H.below O (Function.Embedding.refl _)).runFrom
      ((h₂ q).run st.1) st.2 = _
    rw [hb]
    exact comp_bad_cont (QMachine.mk σ init₂ h₂) H q b st.2

section Run

variable [Wires O] [Wires OH] {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **The difference lemma through `comp`**, `QMachine.advantage_run_le_of_identicalUntilBad` for
two machines with imports `LI`/`I` on one state `σ`, composed with every closed machine `H`
answering those imports. If the activations are identical until `bad` (`QMachine.IdenticalUntilBad`
with imports) and the initial laws are equal, every program with a `Bool` output tells
`M₁.comp H` from `M₂.comp H` with advantage at most the probability that `M₁`'s component of the
final state of `M₁.comp H` is bad. -/
theorem advantage_run_comp_le_of_identicalUntilBad {σ : Type} {init₁ init₂ : ProbComp σ}
    {h₁ h₂ : (q : ιE) → StateT σ (ProbOracleComp (QPorts (O ⊕ LE q) LI I)) (E q)}
    {bad : σ → Prop} [DecidablePred bad] (h : IdenticalUntilBad h₁ h₂ bad)
    (hinit : init₁.eval = init₂.eval)
    (H : QMachine OH (fun _ : Empty => Empty) OracleSpec.empty LI I)
    (Z : ProbOracleComp (QPorts WZ LE E) Bool) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    Crypto.Game.advantage (((QMachine.mk σ init₁ h₁).comp H).run Z ρ)
        (((QMachine.mk σ init₂ h₂).comp H).run Z ρ) ≤
      Crypto.Game.succProbability
        ((((QMachine.mk σ init₁ h₁).comp H).runState Z ρ).map
          fun x => decide (bad (outerState x))) := by
  have hinit' : ((QMachine.mk σ init₁ h₁).comp H).init.eval =
      ((QMachine.mk σ init₂ h₂).comp H).init.eval := by
    rw [comp_init_eval, comp_init_eval]
    exact congrArg _ (funext fun sH => congrArg (PMF.map (·, sH)) hinit)
  exact QMachine.advantage_run_le_of_identicalUntilBad (bad := fun st : σ × H.State => bad st.1)
    (h.comp (init₁ := init₁) (init₂ := init₂) H) hinit' Z ρ

end Run

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
