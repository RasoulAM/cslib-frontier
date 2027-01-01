/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Reduction.TruthTable
public import Mathlib.Computability.Reduce

/-!
# Computable truth-table reductions

A set `A` is truth-table reducible to `B` [Odifreddi, Chapter III][Odifreddi1989] when, from `a`,
one can compute a finite list of queries and a Boolean combiner, fixed before any answers are
known, that decides `a ∈ A` from the answers to the queries in `B`. This instantiates the
admissibility kernel `Cslib.Complexity.TruthTableReducibleBy` with computability (Mathlib's
`Computable`) of the query count, the query map and the combiner.

## Main definitions

* `Cslib.Complexity.TTReducible`: computable truth-table reducibility.

## Main results

* `Cslib.Complexity.TTReducible.of_manyOneReducible`: computable many-one reductions are
  truth-table reductions.
* `Cslib.Complexity.TTReducible.of_manyOneReducible_left`: `A ≤_m B` and `B ≤_tt C` give
  `A ≤_tt C`.
* `Cslib.Complexity.TTReducible.refl`: `A ≤_tt A`.
* `Cslib.Complexity.TTReducible.compl_left`, `Cslib.Complexity.TTReducible.compl_right`:
  `A ≤_tt B` gives `Aᶜ ≤_tt B` and `A ≤_tt Bᶜ`.

## References

* [P. Odifreddi, *Classical Recursion Theory*][Odifreddi1989]
-/

public section

namespace Cslib.Complexity

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- `A` is computably truth-table reducible to `B`: some computable query count `r`, query map
`q` and combiner `d` decide `a ∈ A` from `a` and the answers to `q (a, i) ∈ B` for `i < r a`. -/
@[expose] def TTReducible (A : Set α) (B : Set β) : Prop :=
  TruthTableReducibleBy (fun r q d => Computable r ∧ Computable q ∧ Computable d) A B

namespace TTReducible

/-- A computable many-one reduction is a truth-table reduction with one query. -/
theorem of_manyOneReducible {A : Set α} {B : Set β}
    (h : ManyOneReducible (· ∈ A) (· ∈ B)) : TTReducible A B := by
  obtain ⟨f, hf, hAB⟩ := h
  exact ManyOneReducibleBy.truthTableReducibleBy (GoodF := Computable)
    (fun f hf => ⟨Computable.const 1, hf.comp Computable.fst,
    ((Primrec.list_headI.comp Primrec.snd).of_eq fun x => by
      rcases x with ⟨_, _ | ⟨_, _⟩⟩ <;> rfl).to_comp⟩)
    ⟨f, hf, hAB⟩

/-- A computable many-one reduction followed by a truth-table reduction is a truth-table
reduction. -/
theorem of_manyOneReducible_left {γ : Type*} [Primcodable γ] {A : Set α} {B : Set β}
    {C : Set γ} (h : ManyOneReducible (· ∈ A) (· ∈ B)) (h' : TTReducible B C) :
    TTReducible A C := by
  obtain ⟨f, hf, hAB⟩ := h
  obtain ⟨r, q, d, ⟨hr, hq, hd⟩, hBC⟩ := h'
  exact ⟨fun a => r (f a), fun p => q (f p.1, p.2), fun p => d (f p.1, p.2),
    ⟨hr.comp hf, hq.comp ((hf.comp .fst).pair .snd), hd.comp ((hf.comp .fst).pair .snd)⟩,
    fun a => (hAB a).trans (hBC (f a))⟩

/-- Every set truth-table reduces to itself. -/
theorem refl (A : Set α) : TTReducible A A :=
  of_manyOneReducible (manyOneReducible_refl _)

/-- Negating the combiner gives a reduction of the complement. -/
theorem compl_left {A : Set α} {B : Set β} (h : TTReducible A B) : TTReducible Aᶜ B :=
  TruthTableReducibleBy.compl_left
    (fun _ _ _ ⟨hr, hq, hd⟩ => ⟨hr, hq, Primrec.not.to_comp.comp hd⟩) h

/-- Negating the answers gives a reduction to the complement. -/
theorem compl_right {A : Set α} {B : Set β} (h : TTReducible A B) : TTReducible A Bᶜ :=
  TruthTableReducibleBy.compl_right (fun _ _ _ ⟨hr, hq, hd⟩ => ⟨hr, hq,
    hd.comp (Computable.fst.pair
      ((Primrec.list_map Primrec.snd (Primrec.not.comp Primrec.snd).to₂).to_comp))⟩) h

end TTReducible

end Cslib.Complexity
