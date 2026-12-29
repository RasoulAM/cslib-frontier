/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Image

/-!
# A computable automaton for the Kleene star

Yu's subset automaton for the star of the language of a DFA [Yu1997, §5.1.2, proof of
Theorem 5.4]. Its states are the sets `DFA.starStates M x` of states that `M` can be in after
reading `x`, given that `x` splits into a prefix in `L∗` and a nonempty started factor, together
with the start state when `x ∈ L∗`. One letter moves every state and adds the start state when an
accepting state is reached (`DFA.mem_starStates_append_singleton`). On finite sets of states this
gives the computable automaton `Cslib.ForMathlib.DFA.starDFA M` with `Option (Finset σ)` states,
which accepts `M.accepts∗` (`Cslib.ForMathlib.DFA.mem_accepts_starDFA`). The state-complexity
bounds for the star are in `CslibFrontier.Computability.Languages.StateComplexity.Star`.

## Main definitions

* `DFA.starStates`: the star states of a word.
* `Cslib.ForMathlib.DFA.starDFA`: the computable subset automaton for the star.

## Main results

* `Cslib.ForMathlib.Language.exists_split_of_append_mem_kstar`: a word of `L∗` with a nonempty
  prefix splits at the factor that starts inside the prefix.
* `DFA.mem_starStates_append_singleton`: the one-letter step of the subset automaton.
* `Cslib.ForMathlib.DFA.mem_accepts_starDFA`: `starDFA M` accepts `M.accepts∗`.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §5.1][Yu1997]
-/

public section

open scoped Computability

universe u v

namespace Cslib.ForMathlib.Language

open _root_.Language

variable {α : Type u} {L : _root_.Language α}

/-- `L∗` is closed under concatenation. -/
theorem append_mem_kstar {x y : List α} (hx : x ∈ L∗) (hy : y ∈ L∗) : x ++ y ∈ L∗ :=
  kstar_mul_kstar L ▸ mem_mul.mpr ⟨x, hx, y, hy, rfl⟩

/-- Every word of `L` is in `L∗`. -/
theorem mem_kstar_of_mem {x : List α} (hx : x ∈ L) : x ∈ L∗ :=
  (le_kstar : L ≤ L∗) hx

/-- A word `x ++ y ∈ L∗` with `x ≠ []` splits as `u ++ v ++ z ++ y'`, where `u ∈ L∗`, the factor
`v ++ z ∈ L` starts inside `x` with `v ≠ []`, and `y = z ++ y'` with `y' ∈ L∗`. -/
theorem exists_split_of_append_mem_kstar {x y : List α} (hx : x ≠ []) (h : x ++ y ∈ L∗) :
    ∃ u v z y', u ++ v = x ∧ u ∈ L∗ ∧ v ≠ [] ∧ v ++ z ∈ L ∧ z ++ y' = y ∧ y' ∈ L∗ := by
  obtain ⟨S, hS, hSL⟩ := mem_kstar_iff_exists_nonempty.mp h
  clear h
  induction S generalizing x with
  | nil => exact absurd (List.append_eq_nil_iff.mp hS).1 hx
  | cons w S ih =>
    have hw := hSL w List.mem_cons_self
    have hS' : S.flatten ∈ L∗ := join_mem_kstar fun y hy => (hSL y (List.mem_cons_of_mem _ hy)).1
    rw [List.flatten_cons] at hS
    rcases List.append_eq_append_iff.mp hS with ⟨c, rfl, rfl⟩ | ⟨c, rfl, hc⟩
    · exact ⟨[], x, c, S.flatten, rfl, nil_mem_kstar _, hx, hw.1, rfl, hS'⟩
    · rcases eq_or_ne c [] with rfl | hc0
      · simp only [List.append_nil, List.nil_append] at hc ⊢
        exact ⟨[], w, [], y, rfl, nil_mem_kstar _, hw.2, by simpa using hw.1, by simp, hc ▸ hS'⟩
      · obtain ⟨u, v, z, y', rfl, hu, hv, hvz, rfl, hy'⟩ :=
          ih hc0 hc.symm fun y hy => hSL y (List.mem_cons_of_mem _ hy)
        exact ⟨w ++ u, v, z, y', by simp, append_mem_kstar (mem_kstar_of_mem hw.1) hu, hv, hvz,
          rfl, hy'⟩

end Cslib.ForMathlib.Language

namespace DFA

open _root_.Language Cslib.ForMathlib.Language

variable {α : Type u} {σ : Type v} (M : DFA α σ)

/-- The states that `M` can be in after reading `x`, given that `x` splits into a prefix in
`M.accepts∗` and a nonempty started factor, together with the start state when
`x ∈ M.accepts∗`. These are the states of Yu's subset automaton for the star
[Yu1997, §5.1.2, proof of Theorem 5.4]. -/
@[expose] def starStates (x : List α) : Set σ :=
  {q | ∃ u v, u ++ v = x ∧ u ∈ M.accepts∗ ∧ v ≠ [] ∧ M.eval v = q} ∪
    {q | q = M.start ∧ x ∈ M.accepts∗}


variable {M}

theorem starStates_nil : M.starStates [] = {M.start} := by
  ext q
  simp only [starStates, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (⟨u, v, h, -, hv, -⟩ | ⟨rfl, -⟩)
    · exact absurd (List.append_eq_nil_iff.mp h).2 hv
    · rfl
  · rintro rfl
    exact Or.inr ⟨rfl, nil_mem_kstar _⟩

/-- One step of Yu's subset automaton for the star [Yu1997, §5.1.2, proof of Theorem 5.4]:
move every state, and add the start state when an accepting state is reached. -/
theorem mem_starStates_append_singleton {x : List α} {c : α} {q : σ} :
    q ∈ M.starStates (x ++ [c]) ↔
      (∃ p ∈ M.starStates x, M.step p c = q) ∨
        (q = M.start ∧ ∃ p ∈ M.starStates x, M.step p c ∈ M.accept) := by
  have hsplit : ∀ {u v : List α}, u ++ v = x ++ [c] → v ≠ [] → u ∈ M.accepts∗ →
      ∃ p ∈ M.starStates x, M.step p c = M.eval v := by
    intro u v h hv hu
    obtain ⟨v', c', rfl⟩ := (List.eq_nil_or_concat' v).resolve_left hv
    rw [← List.append_assoc] at h
    obtain ⟨rfl, hc⟩ := List.append_inj' h rfl
    obtain rfl : c' = c := by simpa using hc
    rw [eval_append_singleton]
    rcases eq_or_ne v' [] with rfl | hv'
    · exact ⟨M.start, Or.inr ⟨rfl, by simpa using hu⟩, rfl⟩
    · exact ⟨M.eval v', Or.inl ⟨u, v', rfl, hu, hv', rfl⟩, rfl⟩
  have hback : ∀ p ∈ M.starStates x, ∃ u v, u ++ v = x ++ [c] ∧ u ∈ M.accepts∗ ∧ v ≠ [] ∧
      M.eval v = M.step p c := by
    rintro p (⟨u, v, rfl, hu, hv, rfl⟩ | ⟨rfl, hx⟩)
    · exact ⟨u, v ++ [c], by simp, hu, by simp, eval_append_singleton _ _ _⟩
    · exact ⟨x, [c], rfl, hx, by simp, rfl⟩
  constructor
  · rintro (⟨u, v, h, hu, hv, rfl⟩ | ⟨rfl, hx⟩)
    · exact Or.inl (hsplit h hv hu)
    · refine Or.inr ⟨rfl, ?_⟩
      obtain ⟨u, v, z, y', huv, hu, hv, hvz, hzy, -⟩ :=
        exists_split_of_append_mem_kstar (x := x ++ [c]) (y := []) (by simp) (by simpa using hx)
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hzy
      rw [List.append_nil] at hvz
      obtain ⟨p, hp, hpv⟩ := hsplit huv hv hu
      exact ⟨p, hp, hpv ▸ hvz⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨rfl, p, hp, hacc⟩)
    · obtain ⟨u, v, h, hu, hv, he⟩ := hback p hp
      exact Or.inl ⟨u, v, h, hu, hv, he⟩
    · obtain ⟨u, v, h, hu, hv, he⟩ := hback p hp
      refine Or.inr ⟨rfl, h ▸ append_mem_kstar hu (mem_kstar_of_mem ?_)⟩
      change M.eval v ∈ M.accept
      rw [he]
      exact hacc

end DFA

namespace Cslib.ForMathlib.DFA

open _root_.Language Cslib.ForMathlib.Language

variable {α : Type u} {σ : Type v} (M : _root_.DFA α σ) [DecidablePred (· ∈ M.accept)]
  [DecidableEq σ]

/-- One step of Yu's subset automaton for the star on finite sets of states
(`DFA.mem_starStates_append_singleton`). -/
@[expose] def starStep (S : Finset σ) (c : α) : Finset σ :=
  S.image (M.step · c) ∪ if ∃ p ∈ S, M.step p c ∈ M.accept then {M.start} else ∅

/-- Yu's subset automaton for the star [Yu1997, §5.1.2, proof of Theorem 5.4], computable on
finite sets of states: `none` before the first letter, and afterwards the star states of the word
read so far (`DFA.starStates`). -/
@[expose] def starDFA : _root_.DFA α (Option (Finset σ)) where
  step o c := some (starStep M (o.getD {M.start}) c)
  start := none
  accept := {o | o.elim True fun S => ∃ q ∈ S, q ∈ M.accept}

/-- Acceptance in `starDFA M` is decidable. -/
instance instDecidableMemAcceptStarDFA : DecidablePred (· ∈ (starDFA M).accept)
  | none => isTrue trivial
  | some S => inferInstanceAs (Decidable (∃ q ∈ S, q ∈ M.accept))

private theorem coe_getD_eval_starDFA (x : List α) :
    (((starDFA M).eval x).getD {M.start} : Set σ) = M.starStates x := by
  induction x using List.reverseRecOn with
  | nil => simp [starDFA, DFA.starStates_nil]
  | append_singleton x c ih =>
    rw [DFA.eval_append_singleton]
    ext q
    rw [DFA.mem_starStates_append_singleton, ← ih]
    simp only [starDFA, Option.getD_some, starStep, Finset.coe_union, Finset.coe_image,
      Set.mem_union, Set.mem_image, Finset.mem_coe]
    split_ifs with h
    · simp only [Finset.mem_singleton, h, and_true]
    · simp only [Finset.notMem_empty, or_false, h, and_false]

private theorem eval_starDFA_of_ne_nil {x : List α} (hx : x ≠ []) :
    (starDFA M).eval x = some (((starDFA M).eval x).getD {M.start}) := by
  obtain ⟨y, c, rfl⟩ := (List.eq_nil_or_concat' x).resolve_left hx
  rw [DFA.eval_append_singleton]
  rfl

/-- `starDFA M` accepts the star of the language of `M`. -/
theorem mem_accepts_starDFA {x : List α} : x ∈ (starDFA M).accepts ↔ x ∈ M.accepts∗ := by
  rcases eq_or_ne x [] with rfl | hx
  · exact ⟨fun _ => nil_mem_kstar _, fun _ => trivial⟩
  rw [DFA.mem_accepts, eval_starDFA_of_ne_nil M hx]
  change (∃ q ∈ _, q ∈ M.accept) ↔ _
  simp only [← Finset.mem_coe, coe_getD_eval_starDFA]
  constructor
  · rintro ⟨q, ⟨u, v, rfl, hu, -, rfl⟩ | ⟨rfl, hx'⟩, hq⟩
    · exact append_mem_kstar hu (mem_kstar_of_mem hq)
    · exact hx'
  · intro h
    obtain ⟨S, rfl, hS⟩ := _root_.Language.mem_kstar_iff_exists_nonempty.mp h
    obtain ⟨S', v, rfl⟩ := (List.eq_nil_or_concat' S).resolve_left (by rintro rfl; exact hx rfl)
    have hv := hS v (by simp)
    refine ⟨M.eval v, Or.inl ⟨S'.flatten, v, by simp, _root_.Language.mem_kstar.mpr
      ⟨S', rfl, fun y hy => (hS y (by simp [hy])).1⟩, hv.2, rfl⟩, hv.1⟩

end Cslib.ForMathlib.DFA
