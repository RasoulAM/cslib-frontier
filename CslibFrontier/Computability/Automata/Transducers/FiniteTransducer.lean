/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Transducers.Rational

import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Finite.Range

/-!
# Finite transducers with word moves and their standard form

Yu [Yu1997, §2.4, pp. 66–69] defines a *finite transducer* `T = (Q, Σ, Δ, σ, s, F)` whose
transition-and-output function `σ` maps a finite subset of `Q × Σ*` to finite subsets of
`Q × Δ*`: a move reads a word and writes a word. `T` is in *standard form* if every move reads
at most one letter and writes at most one letter, and Theorem 2.17 (p. 69) says that every finite
transducer has an equivalent one in standard form.

The standard form is the existing `Cslib.Automata.RationalTransducer`, whose moves are
quadruples in `(Σ ∪ {λ}) × Q × Q × (Δ ∪ {λ})`. This module adds the word-move model
`Cslib.Automata.FiniteTransducer`. Every finite transducer is equivalent to its standard form,
over arbitrary alphabets, and over finite alphabets every standard-form transducer is a finite
transducer, so there the two models define the same transductions. Over an infinite alphabet
they differ: a one-state `RationalTransducer` with an `n/n` loop for every `n : ℕ` reads every
letter, while a finite transducer reads only the letters of its finitely many moves.

## Main definitions

* `Cslib.Automata.FiniteTransducer`: a finite transducer with finitely many word moves.
* `Cslib.Automata.FiniteTransducer.toStandard`: the equivalent transducer in standard form.
* `Cslib.Automata.RationalTransducer.toFiniteTransducer`: a standard-form transducer as a finite
  transducer.

## Main results

* `Cslib.Automata.FiniteTransducer.translates_toStandard_iff`: every finite transducer is
  equivalent to its standard form [Yu1997, Theorem 2.17].
* `Cslib.Automata.FiniteTransducer.finite_toStandard_moves`: the standard form has finitely many
  moves, also over infinite alphabets.
* `Cslib.Automata.RationalTransducer.translates_toFiniteTransducer_iff`: conversely, over finite
  alphabets every standard-form transducer is a finite transducer.

## Implementation notes

The chapter (p. 69) first splits the input of each move into single letters, writing the whole
output word on the first of them, and then splits each output word. Here a move
`(p, a₁ ⋯ aⱼ, q, b₁ ⋯ bₖ)` with `j + k ≥ 1` becomes one chain of `j + k` moves through
`j + k - 1` new states that first reads `a₁, …, aⱼ` (writing `λ`) and then writes `b₁, …, bₖ`
(reading `λ`); a move with `j = k = 0` stays a single `λ/λ` move.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §2.4][Yu1997]
-/

public section

namespace Cslib.Automata

universe v

/-- A move `(p, u, q, v)` of a finite transducer: in state `src`, read the word `input`, go to
state `dst` and write the word `output` [Yu1997, p. 66]. -/
@[ext]
structure FiniteTransducer.Move (State InSymbol OutSymbol : Type*) where
  /-- The input word read. -/
  input : List InSymbol
  /-- The source state. -/
  src : State
  /-- The target state. -/
  dst : State
  /-- The output word written. -/
  output : List OutSymbol

/-- A finite transducer `T = (Q, Σ, Δ, σ, s, F)` [Yu1997, p. 66]: the transition-and-output
function `σ` is given by its finite graph `moves`, where `(p, u, q, v) ∈ moves` means
`(q, v) ∈ σ(p, u)`. -/
structure FiniteTransducer (InSymbol OutSymbol : Type v) where
  /-- The state set `Q`. -/
  State : Type
  /-- The state set is finite. -/
  finiteState : Finite State
  /-- The starting state `s`. -/
  start : State
  /-- The set `F` of final states. -/
  accept : Set State
  /-- The moves, i.e. the graph of `σ`. -/
  moves : Set (FiniteTransducer.Move State InSymbol OutSymbol)
  /-- `σ` is defined on a finite set and has finite values. -/
  finite_moves : moves.Finite

namespace FiniteTransducer

attribute [instance] finiteState

variable {α β : Type v} (T : FiniteTransducer α β)

/-- `T.Run p q u v`: a sequence of moves leads from `p` to `q` reading `u = u₁ ⋯ uₙ` and writing
`v = v₁ ⋯ vₙ` [Yu1997, p. 67]. -/
inductive Run : T.State → T.State → List α → List β → Prop
  /-- The empty sequence of moves. -/
  | refl (s : T.State) : Run s s [] []
  /-- A move `m` followed by a run from its target state. -/
  | step {m : Move T.State α β} {s : T.State} {u : List α} {v : List β} (hm : m ∈ T.moves)
      (hrest : Run m.dst s u v) : Run m.src s (m.input ++ u) (m.output ++ v)

/-- `v ∈ T(u)`: some run from the starting state to a final state reads `u` and writes `v`
[Yu1997, p. 67]. -/
instance : Transducer (FiniteTransducer α β) α β where
  Translates T u v := ∃ sf ∈ T.accept, T.Run T.start sf u v

theorem translates_iff {u : List α} {v : List β} :
    Transducer.Translates T u v ↔ ∃ sf ∈ T.accept, T.Run T.start sf u v := Iff.rfl

variable {T} in
theorem Run.trans {s₁ s₂ s₃ : T.State} {u₁ u₂ : List α} {v₁ v₂ : List β}
    (h₁ : T.Run s₁ s₂ u₁ v₁) (h₂ : T.Run s₂ s₃ u₂ v₂) : T.Run s₁ s₃ (u₁ ++ u₂) (v₁ ++ v₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | step hm _ ih => simpa only [List.append_assoc] using Run.step hm (ih h₂)

/-! ### The standard form -/

section Standard

variable {α β : Type} (T : FiniteTransducer α β)

/-- The single-letter steps of a move: first read the input letters, then write the output
letters. -/
private def Move.steps {State : Type} (m : Move State α β) : List (Option α × Option β) :=
  m.input.map (fun a ↦ (some a, none)) ++ m.output.map (fun b ↦ (none, some b))

/-- The input read by the steps of `m` from position `k` on. -/
private abbrev Move.inputFrom {State : Type} (m : Move State α β) (k : ℕ) : List α :=
  (m.steps.drop k).flatMap fun x ↦ x.1.toList

/-- The output written by the steps of `m` from position `k` on. -/
private abbrev Move.outputFrom {State : Type} (m : Move State α β) (k : ℕ) : List β :=
  (m.steps.drop k).flatMap fun x ↦ x.2.toList

private theorem Move.inputFrom_zero {State : Type} (m : Move State α β) :
    m.inputFrom 0 = m.input := by
  simp [Move.inputFrom, Move.steps, List.flatMap_append, List.flatMap_map]

private theorem Move.outputFrom_zero {State : Type} (m : Move State α β) :
    m.outputFrom 0 = m.output := by
  simp [Move.outputFrom, Move.steps, List.flatMap_append, List.flatMap_map]

private theorem Move.inputFrom_eq_cons {State : Type} (m : Move State α β) {k : ℕ}
    (hk : k < m.steps.length) : m.inputFrom k = (m.steps[k]).1.toList ++ m.inputFrom (k + 1) := by
  simp only [Move.inputFrom, List.drop_eq_getElem_cons hk, List.flatMap_cons]

private theorem Move.outputFrom_eq_cons {State : Type} (m : Move State α β) {k : ℕ}
    (hk : k < m.steps.length) : m.outputFrom k = (m.steps[k]).2.toList ++ m.outputFrom (k + 1) := by
  simp only [Move.outputFrom, List.drop_eq_getElem_cons hk, List.flatMap_cons]

/-- The states of the standard form: the old states and, for each move and each position inside
its chain of steps, a new state. -/
private abbrev StdState : Type := T.State ⊕ (Σ m : T.moves, Fin m.val.steps.length)

/-- The state of the chain for `m` after `k` steps: `src` before the first step, `dst` after
the last one, and a new state in between. -/
private def chainState (m : T.moves) (k : ℕ) : T.StdState :=
  if h : 0 < k ∧ k < m.val.steps.length then .inr ⟨m, k, h.2⟩
  else if k = 0 ∧ m.val.steps ≠ [] then .inl m.val.src else .inl m.val.dst

private theorem chainState_length (m : T.moves) :
    T.chainState m m.val.steps.length = .inl m.val.dst := by
  simp +contextual [chainState, List.length_eq_zero_iff]

/-- The equivalent transducer in standard form [Yu1997, p. 69]: each move becomes a chain of
single-letter steps through new states. -/
def toStandard : RationalTransducer α β where
  State := T.StdState
  finiteState := by
    have := T.finite_moves.to_subtype
    infer_instance
  start := .inl T.start
  accept := Sum.inl '' T.accept
  moves := {mv |
    (∃ m : T.moves, m.val.steps = [] ∧ mv = ⟨none, .inl m.val.src, .inl m.val.dst, none⟩) ∨
    ∃ (m : T.moves) (k : Fin m.val.steps.length),
      mv = ⟨(m.val.steps[k]).1, T.chainState m k, T.chainState m (k + 1), (m.val.steps[k]).2⟩}

/-- The chain of `m` leads from position `k` to `dst`, reading and writing the rest of `m`. -/
private theorem run_chainState (m : T.moves) :
    ∀ j k, k + j = m.val.steps.length →
      T.toStandard.Run (T.chainState m k) (Sum.inl m.val.dst) (m.val.inputFrom k)
        (m.val.outputFrom k)
  | 0, k, hk => by
    simp only [Nat.add_zero] at hk
    subst hk
    rw [T.chainState_length m]
    simp only [Move.inputFrom, Move.outputFrom, List.drop_length, List.flatMap_nil]
    exact .refl _
  | j + 1, k, hk => by
    have hlt : k < m.val.steps.length := by omega
    have hmv : (⟨(m.val.steps[k]).1, T.chainState m k, T.chainState m (k + 1), (m.val.steps[k]).2⟩ :
        RationalTransducer.Move T.StdState α β) ∈ T.toStandard.moves := .inr ⟨m, ⟨k, hlt⟩, rfl⟩
    rw [m.val.inputFrom_eq_cons hlt, m.val.outputFrom_eq_cons hlt]
    exact RationalTransducer.MovesRun.step hmv (run_chainState m j (k + 1) (by omega)) rfl

private theorem run_toStandard_of_mem {m : Move T.State α β} (hm : m ∈ T.moves) :
    T.toStandard.Run (Sum.inl m.src) (Sum.inl m.dst) m.input m.output := by
  by_cases hs : m.steps = []
  · have hmv : (⟨none, .inl m.src, .inl m.dst, none⟩ : RationalTransducer.Move T.StdState α β) ∈
        T.toStandard.moves := .inl ⟨⟨m, hm⟩, hs, rfl⟩
    simp only [Move.steps, List.append_eq_nil_iff, List.map_eq_nil_iff] at hs
    simpa [hs] using RationalTransducer.MovesRun.step hmv (.refl _) rfl
  · have h0 : T.chainState ⟨m, hm⟩ 0 = .inl m.src := by simp [chainState, hs]
    simpa [h0, Move.inputFrom_zero, Move.outputFrom_zero] using
      T.run_chainState ⟨m, hm⟩ _ 0 (Nat.zero_add _)

variable {T} in
private theorem Run.toStandard {p q : T.State} {u : List α} {v : List β} (h : T.Run p q u v) :
    T.toStandard.Run (Sum.inl p) (Sum.inl q) u v := by
  induction h with
  | refl => exact .refl _
  | step hm _ ih => exact (T.run_toStandard_of_mem hm).trans ih

/-- What a run of the standard form to `.inl q` says about its origin: from an old state there is
a run of `T`, and from a new state of the chain of `m` the run first finishes `m`. -/
private def StdClaim (q : T.State) (x : T.StdState) (u : List α) (v : List β) : Prop :=
  (∀ p, x = .inl p → T.Run p q u v) ∧
    ∀ i : Σ m : T.moves, Fin m.val.steps.length, x = .inr i → ∃ u' v',
      u = i.1.val.inputFrom i.2 ++ u' ∧ v = i.1.val.outputFrom i.2 ++ v' ∧ T.Run i.1.val.dst q u' v'

/-- From position `k` of the chain of `m`, a run finishes `m` and continues as a run of `T`. -/
private def ChainClaim (q : T.State) (m : T.moves) (k : ℕ) (u : List α) (v : List β) : Prop :=
  ∃ u' v', u = m.val.inputFrom k ++ u' ∧ v = m.val.outputFrom k ++ v' ∧ T.Run m.val.dst q u' v'

private theorem chainClaim_of_stdClaim {q : T.State} {m : T.moves} {k : ℕ} {u : List α} {v : List β}
    (h : T.StdClaim q (T.chainState m k) u v) (hk : 0 < k) (hkl : k ≤ m.val.steps.length) :
    T.ChainClaim q m k u v := by
  rcases hkl.lt_or_eq with hlt | rfl
  · have he : T.chainState m k = .inr ⟨m, k, hlt⟩ := by simp [chainState, hk, hlt]
    exact h.2 _ he
  · refine ⟨u, v, by simp, by simp, h.1 _ (T.chainState_length m)⟩

private theorem ChainClaim.step {q : T.State} {m : T.moves} {k : ℕ} {u : List α} {v : List β}
    (h : T.ChainClaim q m (k + 1) u v) (hk : k < m.val.steps.length) :
    T.ChainClaim q m k ((m.val.steps[k]).1.toList ++ u) ((m.val.steps[k]).2.toList ++ v) := by
  obtain ⟨u', v', rfl, rfl, hrun⟩ := h
  exact ⟨u', v', by simp [m.val.inputFrom_eq_cons hk], by simp [m.val.outputFrom_eq_cons hk], hrun⟩

private theorem stdClaim_of_chainClaim {q : T.State} {m : T.moves} {k : ℕ} {u : List α} {v : List β}
    (h : T.ChainClaim q m k u v) (hk : k < m.val.steps.length) :
    T.StdClaim q (T.chainState m k) u v := by
  obtain ⟨u', v', rfl, rfl, hrun⟩ := h
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · have hs : m.val.steps ≠ [] := List.ne_nil_of_length_pos hk
    have he : T.chainState m 0 = .inl m.val.src := by simp [chainState, hs]
    refine ⟨fun p hp ↦ ?_, fun i hi ↦ by simp [he] at hi⟩
    obtain rfl : m.val.src = p := Sum.inl_injective (he.symm.trans hp)
    simpa [Move.inputFrom_zero, Move.outputFrom_zero] using Run.step m.property hrun
  · have he : T.chainState m k = .inr ⟨m, k, hk⟩ := by simp [chainState, hpos, hk]
    refine ⟨fun p hp ↦ by simp [he] at hp, fun i hi ↦ ?_⟩
    obtain rfl := Sum.inr_injective (he.symm.trans hi)
    exact ⟨u', v', rfl, rfl, hrun⟩

private theorem stdClaim_of_run {x : T.StdState} {q : T.State} {u : List α} {v : List β}
    (h : T.toStandard.Run x (Sum.inl q) u v) : T.StdClaim q x u v := by
  generalize hy : (Sum.inl q : T.StdState) = y at h
  induction h with
  | refl x =>
    subst hy
    exact ⟨fun p hp ↦ Sum.inl_injective hp ▸ .refl q, fun i hi ↦ by simp at hi⟩
  | @step x' y' mv u v hmv _ hs ih =>
    subst hs
    obtain ⟨⟨m, hm⟩, hsteps, rfl⟩ | ⟨m, k, rfl⟩ := hmv
    · simp only [Move.steps, List.append_eq_nil_iff, List.map_eq_nil_iff] at hsteps
      refine ⟨fun p hp ↦ ?_, fun i hi ↦ by simp at hi⟩
      obtain rfl := Sum.inl_injective hp
      simpa [hsteps] using Run.step hm ((ih hy).1 _ rfl)
    · have hc := T.chainClaim_of_stdClaim (ih hy) (Nat.succ_pos k) k.isLt
      exact T.stdClaim_of_chainClaim (ChainClaim.step T hc k.isLt) k.isLt

/-- Theorem 2.17 [Yu1997, p. 69]: every finite transducer is equivalent to its standard form. -/
theorem translates_toStandard_iff {u : List α} {v : List β} :
    Transducer.Translates T.toStandard u v ↔ Transducer.Translates T u v := by
  simp only [translates_iff, RationalTransducer.translates_iff]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
    exact ⟨q, hq, (T.stdClaim_of_run h).1 _ rfl⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨.inl q, ⟨q, hq, rfl⟩, h.toStandard⟩

/-- The standard form has finitely many moves, so it is again a finite transducer in the sense of
[Yu1997, p. 66], also over infinite alphabets. -/
theorem finite_toStandard_moves : T.toStandard.moves.Finite := by
  have := T.finite_moves.to_subtype
  refine ((Set.finite_range fun m : T.moves ↦
    (⟨none, .inl m.val.src, .inl m.val.dst, none⟩ : RationalTransducer.Move T.StdState α β)).union
    (Set.finite_range fun i : Σ m : T.moves, Fin m.val.steps.length ↦
      (⟨(i.1.val.steps[i.2]).1, T.chainState i.1 i.2, T.chainState i.1 (i.2 + 1),
        (i.1.val.steps[i.2]).2⟩ : RationalTransducer.Move T.StdState α β))).subset ?_
  rintro mv (⟨m, -, rfl⟩ | ⟨m, k, rfl⟩)
  · exact .inl ⟨m, rfl⟩
  · exact .inr ⟨⟨m, k⟩, rfl⟩

/-- Boundary witness for the `λ/λ` branch of `toStandard`: two distinct states, one `λ/λ` move
from the start to the only final state. The empty run does not accept here. -/
private def epsilonMoveWitness : FiniteTransducer Unit Unit where
  State := Bool
  finiteState := inferInstance
  start := false
  accept := {true}
  moves := {⟨[], false, true, []⟩}
  finite_moves := Set.finite_singleton _

private theorem epsilonMoveWitness_run : epsilonMoveWitness.Run false true [] [] := by
  have hm : (⟨[], false, true, []⟩ : Move Bool Unit Unit) ∈ epsilonMoveWitness.moves := rfl
  simpa using Run.step hm (Run.refl (T := epsilonMoveWitness) true)

private example : epsilonMoveWitness.start ∉ epsilonMoveWitness.accept := by
  change false ∉ ({true} : Set Bool)
  simp

private example : Transducer.Translates epsilonMoveWitness.toStandard ([] : List Unit) [] :=
  (translates_toStandard_iff _).mpr ⟨true, rfl, epsilonMoveWitness_run⟩

end Standard

end FiniteTransducer

namespace RationalTransducer

variable {α β : Type v} [Finite α] [Finite β] (T : RationalTransducer α β)

/-- Over finite alphabets, a transducer in standard form is a finite transducer
[Yu1997, p. 69]. -/
def toFiniteTransducer : FiniteTransducer α β where
  State := T.State
  finiteState := T.finiteState
  start := T.start
  accept := T.accept
  moves := (fun m ↦ ⟨m.input.toList, m.src, m.dst, m.output.toList⟩) '' T.moves
  finite_moves := Set.Finite.image _ (Set.toFinite _)

private theorem run_of_run_toFiniteTransducer {s s' : T.toFiniteTransducer.State} {u : List α}
    {v : List β} (h : T.toFiniteTransducer.Run s s' u v) : T.Run s s' u v := by
  induction h with
  | refl => exact .refl _
  | step hm _ ih =>
    obtain ⟨m, hm, rfl⟩ := hm
    exact .step hm ih rfl

private theorem run_toFiniteTransducer_of_run {s s' : T.State} {u : List α} {v : List β}
    (h : T.Run s s' u v) : T.toFiniteTransducer.Run s s' u v := by
  induction h with
  | refl => exact .refl _
  | step hm _ hs ih =>
    subst hs
    exact FiniteTransducer.Run.step (m := ⟨_, _, _, _⟩) ⟨_, hm, rfl⟩ ih

theorem translates_toFiniteTransducer_iff {u : List α} {v : List β} :
    Transducer.Translates T.toFiniteTransducer u v ↔ Transducer.Translates T u v := by
  simp only [FiniteTransducer.translates_iff, translates_iff]
  exact ⟨fun ⟨sf, hsf, h⟩ ↦ ⟨sf, hsf, T.run_of_run_toFiniteTransducer h⟩,
    fun ⟨sf, hsf, h⟩ ↦ ⟨sf, hsf, T.run_toFiniteTransducer_of_run h⟩⟩

end RationalTransducer

end Cslib.Automata
