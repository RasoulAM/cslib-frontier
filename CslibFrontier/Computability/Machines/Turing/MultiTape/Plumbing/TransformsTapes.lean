/-
Copyright (c) 2026 Christian Reitwiessner and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (the `TransformsTapes` of crei:crei/tidy-universal @7f7c0696 and cslib
-- #1117 is called `TransformsInSpace` here to distinguish its per-run bound)

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# Tape transformations as runs

`Turing.MultiTapeTM.TransformsInSpace` asks for a run path to the halted normal form within the time
and space bounds. Since a deterministic machine stays where it halted, this is the same as asking
that the run of exactly `t` steps ends in the normal form, using at most `s` cells: the form in
which Christian Reitwiessner's branch `crei/tidy-universal` states and proves its specifications.

The per-run bound in `TransformsInSpace` allows the visited cells to vary with the starting
words. A single family of cells as in `TransformsTapes` yields such a bound by counting.
Conversely, an upper bound on the number of visited cells confines every head to a common
window, which is useful when iterating a machine.

## Main results

* `Turing.MultiTapeTM.runFrom_nop_withState`: `nop` halts in one step from any configuration and
  changes nothing else.
* `Turing.MultiTapeTM.transformsTapes_iff_runFrom`: a tape transformation, read on runs.
-/

public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {tm : MultiTapeTM k Symbol State}

/-- `TransformsInSpace tm P Q t s`: started in its initial state on tapes holding words `ws` that
satisfy the precondition `P`, the machine has a run path of at most `t` steps, visiting at most `s`
work-tape cells, to the halted configuration whose tapes hold words `ws'` and which has appended
`emitted` to the output it was handed, with `Q input ws ws' emitted`.

The bounds are numbers; a specification whose bounds depend on the data is a *family*
`∀ j, TransformsInSpace tm (P j) (Q j) (t j) (s j)` over one fixed machine. -/
@[expose] def TransformsInSpace (tm : MultiTapeTM k Symbol State)
    (P : (input : List Symbol) → (Fin k → List Symbol) → Prop)
    (Q : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop)
    (t s : ℕ) : Prop :=
  ∀ (input : List Symbol) (ws : Fin k → List Symbol) (out : List Symbol), P input ws →
    ∃ ws' emitted, Q input ws ws' emitted ∧ ∃ p : tm.RunPath input,
      p.head = wordsCfg input (some tm.q₀) ws out ∧
      p.last = wordsCfg input none ws' (out ++ emitted) ∧ p.time ≤ t ∧ p.space ≤ s

/-- A `TransformsInSpace` statement can be read with a stronger precondition, a weaker postcondition
and larger bounds. -/
theorem TransformsInSpace.imp {tm : MultiTapeTM k Symbol State}
    {P P' : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q Q' : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop}
    {t s t' s' : ℕ} (h : TransformsInSpace tm P Q t s)
    (hP : ∀ input ws, P' input ws → P input ws)
    (hQ : ∀ input ws ws' emitted, P' input ws → Q input ws ws' emitted → Q' input ws ws' emitted)
    (ht : t ≤ t') (hs : s ≤ s') :
    TransformsInSpace tm P' Q' t' s' := by
  intro input ws out hP'
  obtain ⟨ws', emitted, hQ'', p, hhead, hlast, htime, hspace⟩ := h input ws out (hP input ws hP')
  exact ⟨ws', emitted, hQ input ws ws' emitted hP' hQ'', p, hhead, hlast, htime.trans ht,
    hspace.trans hs⟩

/-- A `TransformsInSpace` statement can be read with larger bounds. -/
theorem TransformsInSpace.mono {tm : MultiTapeTM k Symbol State}
    {P : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop}
    {t s t' s' : ℕ} (h : TransformsInSpace tm P Q t s) (ht : t ≤ t') (hs : s ≤ s') :
    TransformsInSpace tm P Q t' s' :=
  h.imp (fun _ _ => id) (fun _ _ _ _ _ => id) ht hs

/-- **The ambient output is a concern of sequencing, not of machines.** A specification holds for
every prior output as soon as it holds for none, because a machine never reads what it has already
written. This is where that generality is discharged, once, rather than by every caller: a concrete
machine enters the interface by proving the right-hand side.

One consumer of the generality is `Turing.MultiTapeTM.transformsInSpace_seq`, which runs the
second machine after the first has emitted. -/
theorem transformsTapes_iff_nil_output {tm : MultiTapeTM k Symbol State}
    {P : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop} {t s : ℕ} :
    TransformsInSpace tm P Q t s ↔ ∀ input ws, P input ws → ∃ ws' emitted, Q input ws ws' emitted ∧
      ∃ p : tm.RunPath input, p.head = wordsCfg input (some tm.q₀) ws [] ∧
        p.last = wordsCfg input none ws' emitted ∧ p.time ≤ t ∧ p.space ≤ s := by
  constructor
  · intro h input ws hP
    simpa using h input ws [] hP
  · rintro h input ws out hP
    obtain ⟨ws', emitted, hQ, p, hhead, hlast, htime, hspace⟩ := h input ws hP
    -- the run with output `out` is the run without it, mapped by prepending `out`
    exact ⟨ws', emitted, hQ, p.map (tm.prependOutputHom out), by simp [hhead], by simp [hlast],
      htime, hspace⟩

/-- Prescribed cells give a numerical space bound by summing their cardinalities. -/
theorem TransformsTapes.inSpace
    {P : List Symbol → (Fin k → List Symbol) → Prop}
    {Q : List Symbol → (Fin k → List Symbol) → (Fin k → List Symbol) → List Symbol → Prop}
    {t s : ℕ} {cells : Fin k → Finset ℤ}
    (h : tm.TransformsTapes P Q t cells) (hs : ∑ i, (cells i).card ≤ s) :
    tm.TransformsInSpace P Q t s := by
  intro input ws out hp
  obtain ⟨ws', e, hq, hr⟩ := h input ws out hp
  obtain ⟨(p : tm.RunPath input), hh, hl, ht, hc⟩ := SetRel.reachesWithin_iff.mp hr
  exact ⟨ws', e, hq, p, hh, hl, ht, (p.space_le_sum_card (S := cells) hc).trans hs⟩

/-- Each run starts with its heads at zero. A numerical bound therefore gives a common window,
even when the sets of cells actually visited depend on the input. -/
theorem TransformsInSpace.withinWindow
    {P : List Symbol → (Fin k → List Symbol) → Prop}
    {Q : List Symbol → (Fin k → List Symbol) → (Fin k → List Symbol) → List Symbol → Prop}
    {t s : ℕ} (h : tm.TransformsInSpace P Q t s) :
    tm.TransformsTapes P Q t (fun _ => window s) := by
  intro input ws out hp
  obtain ⟨ws', e, hq, p, hh, hl, ht, hs⟩ := h input ws out hp
  exact ⟨ws', e, hq, SetRel.reachesWithin_iff.mpr ⟨p, hh, hl, ht,
    MultiTapeNTM.RunPath.inWindow_of_space_le (p := p) (by simp [hh]) hs⟩⟩

/-- With stationary heads, the identity machine visits just its initially occupied cells. -/
theorem transformsInSpace_nop (k : ℕ) (Symbol : Type*) :
    TransformsInSpace (nop k Symbol) (fun _ _ => True)
      (fun _ ws ws' emitted => ws' = ws ∧ emitted = []) 1 k :=
  (transformsTapes_nop k Symbol).inSpace (by
    simp only [Finset.card_singleton, ← Finset.card_eq_sum_ones, Finset.card_univ,
      Fintype.card_fin, le_rfl])

/-- `nop` halts in one step from any configuration and changes nothing else. -/
theorem runFrom_nop_withState {input : List Symbol} (C : Cfg k Symbol State input) :
    (nop k Symbol).runFrom (C.withState (some ())) 1 = C.withState none := by
  rw [runFrom_one]
  tm_step [nop]

/-- **A tape transformation, read on runs.** `TransformsInSpace tm P Q t s` holds exactly when, on
words `ws` satisfying `P`, the run of `t` steps ends in the halted normal form, holding words `ws'`
and having emitted `emitted` with `Q input ws ws' emitted`, and uses at most `s` cells. -/
theorem transformsTapes_iff_runFrom
    {P : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop} {t s : ℕ} :
    TransformsInSpace tm P Q t s ↔ ∀ (input : List Symbol) (ws : Fin k → List Symbol)
      (out : List Symbol), P input ws → ∃ ws' emitted,
        tm.runFrom (wordsCfg input (some tm.q₀) ws out) t =
          wordsCfg input none ws' (out ++ emitted) ∧
        Q input ws ws' emitted ∧
          (MultiTapeNTM.RunPath.ofDeterministic tm (wordsCfg input (some tm.q₀) ws out) t).space ≤
            s := by
  refine forall₄_congr fun input ws out _ => exists₂_congr fun ws' emitted => ?_
  rw [exists_runPath_iff_runFrom rfl]
  tauto

end Turing.MultiTapeTM
