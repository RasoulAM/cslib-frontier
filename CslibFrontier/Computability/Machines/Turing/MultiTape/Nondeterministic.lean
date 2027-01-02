/-
Copyright (c) 2026 Christian Reitwiessner, Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Aviv Bar Natan
-/

module
-- upstream: candidate

public import Cslib.Computability.Machines.Turing.MultiTape.Nondeterministic
public import CslibFrontier.Init

/-!
# Running paths and output growth

A running step starts in a nonhalting configuration. Restricting to these steps permits
exact simulation even when the target machine continues past the source's halt. A step
emits at most one symbol, so a run path emits at most one symbol per step.

## Main definitions

* `Turing.MultiTapeNTM.runningStepRel`: a machine step starting in a live state.
* `Turing.MultiTapeNTM.Follows.runningStepHom`: the configuration map on running steps.

## Main results

* `Turing.MultiTapeNTM.RunPath.exists_running`: truncate a halted path at its first halt.
* `Turing.MultiTapeNTM.RunPath.length_output_last_le`: a run path emits at most one symbol per
  step.
-/

public section

namespace Turing

variable {k : ℕ} {State Symbol : Type*} {input : List Symbol}

namespace MultiTapeNTM

variable {ntm : MultiTapeNTM k Symbol State}

/-- The steps of `ntm` from running configurations: the steps within a run until it halts. -/
abbrev runningStepRel (ntm : MultiTapeNTM k Symbol State) (input : List Symbol) :
    SetRel (Cfg k Symbol State input) (Cfg k Symbol State input) :=
  {(c, c') | ¬c.Halted ∧ ntm.Step c c'}

namespace RunPath

/-- A step emits at most one symbol. -/
lemma length_output_le_of_step {c c' : Cfg k Symbol State input} (h : ntm.Step c c') :
    c'.output.length ≤ c.output.length + 1 := by
  grind [Step, Action.apply_output, Option.length_toList_le]

/-- A run path emits at most one symbol per step. -/
lemma length_output_last_le (p : ntm.RunPath input) :
    p.last.output.length ≤ p.head.output.length + p.time := by
  induction p using RelSeries.inductionOn' with
  | singleton c => simp [time]
  | snoc p c hc ih =>
    have := length_output_le_of_step hc
    simp only [time, RelSeries.last_snoc, RelSeries.head_snoc, RelSeries.snoc_length] at ih ⊢
    lia

/-- A path that ends halted runs from its head to its last configuration in running steps, up to
its first halted configuration. -/
lemma exists_running (p : ntm.RunPath input) (h : p.last.Halted) :
    ∃ q : RelSeries (ntm.runningStepRel input), q.head = p.head ∧ q.last = p.last ∧
      q.length ≤ p.length ∧ ∀ c ∈ q, c ∈ p := by
  classical
  -- cut the path at its first halted configuration
  have hex : ∃ n, ∃ hn : n < p.length + 1, (p ⟨n, hn⟩).Halted := ⟨p.length, by lia, h⟩
  obtain ⟨hn, hhalt⟩ := Nat.find_spec hex
  refine ⟨⟨Nat.find hex, fun i => p ⟨i, by lia⟩, fun i =>
    ⟨fun hi => Nat.find_min hex i.isLt ⟨_, hi⟩, p.step ⟨i, by lia⟩⟩⟩, rfl,
    (p.last_eq_of_halted _ hhalt).symm, Nat.lt_succ_iff.mp hn, fun _ ⟨i, hi⟩ => ⟨_, hi⟩⟩

end RunPath

namespace Follows

variable {k' : ℕ} {State' : Type*} {input' : List Symbol} {ntm' : MultiTapeNTM k' Symbol State'}
  {state : State → State'} {adapter : Adapter k k' Symbol State State'}

/-- **A follower mirrors the running steps.** If `ntm'` follows `ntm`, and `f` sends a configuration
in state `q` to one in state `state q`, from which `adapter` reads what the configuration reads and
on which each adapted action acts as the action acts on the configuration, then `f` maps each
running step of `ntm` to a step of `ntm'`. -/
@[expose] def runningStepHom (h : ntm'.Follows ntm state adapter)
    (f : Cfg k Symbol State input → Cfg k' Symbol State' input')
    (hstate : ∀ c q, c.state = some q → (f c).state = some (state q))
    (hread : ∀ c, adapter.read (f c).headSymbols = c.headSymbols)
    (haction : ∀ c action,
      (adapter.action (f c).headSymbols action).apply (f c) = f (action.apply c)) :
    (ntm.runningStepRel input).Hom (ntm'.stepRel input') :=
  ⟨f, fun {c _} ⟨hrunning, hstep⟩ ↦ (Option.ne_none_iff_exists'.mp hrunning).elim fun q hq ↦
    h.step f hstep (by rw [hq, hstate c q hq]; rfl) (hread c) fun action h ↦ h ▸ haction c action⟩

end Follows

end MultiTapeNTM

end Turing
