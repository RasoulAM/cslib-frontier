/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.Space

/-!
# Space of an accepting tree

An accepting tree in a work-tape window must keep the heads in that window at every node,
including the root and leaves. An existential node may omit one child; a universal node
must keep both children. Exceeding the window cannot turn a universal choice into an
existential one. Other branches of the machine are not required to halt or stay in the
window. This is the accepting-tree convention of
[Chandra, Kozen and Stockmeyer, Definition 2.5][ChandraKozenStockmeyer1981].

The radius `s` bounds the space of each branch by `k * (2 * s + 1)` visited cells, by
`Turing.MultiTapeNTM.RunPath.InWindow.space_le`. Conversely, for a run starting with every
head at the origin, the number of visited cells bounds its radius.

## Main definitions

* `Turing.MultiTapeATM.AcceptsInWindow`: a finite accepting tree staying inside a work window.

## Main results

* `Turing.MultiTapeATM.AcceptsInWindow.exists_acceptsWithin`: a bounded tree witnesses
  ordinary acceptance.
* `Turing.MultiTapeATM.AcceptsInWindow.of_phase`: prepend a bounded deterministic phase
  to a bounded accepting tree.

## References

* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
-/

public section

namespace Turing.MultiTapeATM

variable {k : ℕ} {State : Type} {input : List Bool}

/-- A finite accepting tree from a configuration, with every work head at every node in
`[-s, s]`. The space bound restricts the tree, not the machine's transition table. -/
inductive AcceptsInWindow (atm : MultiTapeATM k Bool State) (s : ℕ) :
    Cfg k Bool State input → Prop
  | halt {c : Cfg k Bool State input} : (∀ i, c.workTapePos i ∈ window s) → c.state = none →
      c.output = [true] → AcceptsInWindow atm s c
  | existsChoice {c : Cfg k Bool State input} {q : State} (b : Bool) :
      (∀ i, c.workTapePos i ∈ window s) → c.state = some q →
      atm.universal q = false → AcceptsInWindow atm s (atm.next b c) → AcceptsInWindow atm s c
  | forallChoice {c : Cfg k Bool State input} {q : State} :
      (∀ i, c.workTapePos i ∈ window s) → c.state = some q →
      atm.universal q = true → (∀ b, AcceptsInWindow atm s (atm.next b c)) → AcceptsInWindow atm s c

variable {atm : MultiTapeATM k Bool State} {s : ℕ} {c : Cfg k Bool State input}

/-- The root of a bounded accepting tree must itself be in the window. -/
theorem AcceptsInWindow.heads_mem (h : atm.AcceptsInWindow s c) :
    ∀ i, c.workTapePos i ∈ window s := by
  cases h with
  | halt hw _ _ | existsChoice _ hw _ _ _ | forallChoice hw _ _ _ => exact hw

/-- A larger work window retains every node of a bounded accepting tree. -/
theorem AcceptsInWindow.mono {r : ℕ} (h : atm.AcceptsInWindow s c) (hs : s ≤ r) :
    atm.AcceptsInWindow r c := by
  have hw {d : Cfg k Bool State input} (h : ∀ i, d.workTapePos i ∈ window s) (i : Fin k) :
      d.workTapePos i ∈ window r :=
    mem_window.mpr ((mem_window.mp (h i)).trans hs)
  induction h with
  | halt h hs ho => exact .halt (hw h) hs ho
  | existsChoice b h hs hu _ ih => exact .existsChoice b (hw h) hs hu ih
  | forallChoice h hs hu _ ih => exact .forallChoice (hw h) hs hu ih

/-- A bounded accepting tree witnesses ordinary acceptance within some finite number of
moves. The maximum of the two depths suffices at a universal node. -/
theorem AcceptsInWindow.exists_acceptsWithin (h : atm.AcceptsInWindow s c) :
    ∃ n, atm.AcceptsWithin n c := by
  induction h with
  | halt _ hs ho => exact ⟨0, (atm.acceptsWithin_of_halted hs).mpr ho⟩
  | existsChoice b _ hs hu _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, (atm.acceptsWithin_succ_of_existential hs hu).mpr ⟨b, hn⟩⟩
  | forallChoice _ hs hu _ ih =>
    choose n hn using ih
    refine ⟨max (n false) (n true) + 1, (atm.acceptsWithin_succ_of_universal hs hu).mpr ?_⟩
    intro b
    cases b
    · exact (hn false).mono (le_max_left _ _)
    · exact (hn true).mono (le_max_right _ _)

/-- Prepend a deterministic phase to a bounded accepting tree, without changing its window.
Both choices must follow the displayed trace. The endpoint starts the given tree. -/
theorem AcceptsInWindow.of_phase (trace : ℕ → Cfg k Bool State input) {t : ℕ}
    (hnext : ∀ j < t, ∀ b, atm.next b (trace j) = trace (j + 1))
    (hrun : ∀ j < t, (trace j).state ≠ none)
    (hw : ∀ j < t, ∀ i, (trace j).workTapePos i ∈ window s)
    (h : atm.AcceptsInWindow s (trace t)) :
    atm.AcceptsInWindow s (trace 0) := by
  refine Nat.decreasingInduction (motive := fun j _ => atm.AcceptsInWindow s (trace j))
    (fun j hj ih => ?_) h (Nat.zero_le t)
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hrun j hj)
  have hchild (b : Bool) : atm.AcceptsInWindow s (atm.next b (trace j)) := by rwa [hnext j hj b]
  cases hu : atm.universal q with
  | false => exact .existsChoice false (hw j hj) hq hu (hchild false)
  | true => exact .forallChoice (hw j hj) hq hu hchild

end Turing.MultiTapeATM
