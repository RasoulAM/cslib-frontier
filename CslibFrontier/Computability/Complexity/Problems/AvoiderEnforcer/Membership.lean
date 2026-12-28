/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.AvoiderEnforcer.Basic
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Classes.Space.PositionalGame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.PolyTime

/-!
# The avoider-enforcer problem is in `PSPACE`

The avoider-enforcer game of an instance is a positional game on its cells, and its winning rule is
polynomial-time: after the moves `h`, the avoider has lost (`Cslib.Complexity.AvoiderEnforcer.lost`)
when every cell of some avoider set is a move of `h` made by the avoider, that is, at an even
position when the avoider moved first and at an odd one otherwise. So the problem is in `PSPACE` as
a positional game with a polynomial-time winning rule
(`Cslib.Complexity.PositionalGame.exists_isWinning_mem_PSPACE`).

## Main definitions

* `Cslib.Complexity.AvoiderEnforcer.lost`: the avoider has lost after a sequence of moves.

## Main results

* `Cslib.Complexity.AvoiderEnforcer.lost_iff`: the avoider has lost on the board of the moves.
* `Cslib.Complexity.AvoiderEnforcer_mem_PSPACE`: the avoider-enforcer problem is in `PSPACE`.

## References

* [V. Gledel and N. Oijid, *Avoidance games are PSPACE-complete*][GledelOijid2023]
-/

@[expose] public section

namespace Cslib.Complexity

namespace AvoiderEnforcer

open GameTheory.Positional Turing.MultiTapeTM

/-- The avoider has lost after the moves `h`: every cell of some avoider set is a move of `h` at an
even position if the avoider moved first, and at an odd position otherwise. -/
def lost (x : AvoiderEnforcerInstance) (h : List ℕ) : Bool :=
  x.sets.any fun s => s.all fun c =>
    !decide (c ∈ x.cells) || (decide (c ∈ h) && ((h.idxOf c % 2 == 0) == x.avoiderFirst))

private theorem ofHistory_eq_avoider_iff {x : AvoiderEnforcerInstance} {h : List ℕ} {c : ℕ} :
    Board.ofHistory x.first x.first.other h c = some .avoider ↔
      c ∈ h ∧ (h.idxOf c % 2 == 0) = x.avoiderFirst := by
  simp only [Board.ofHistory, AvoiderEnforcerInstance.first, Nat.even_iff]
  by_cases hc : c ∈ h <;> cases x.avoiderFirst <;> by_cases he : h.idxOf c % 2 = 0 <;>
    simp [hc, he, Role.other]

/-- **The avoider has lost on the board of the moves `h`.** -/
theorem lost_iff {x : AvoiderEnforcerInstance} {h : List ℕ} :
    lost x h = true ↔ AvoiderLost x.avoiderSets (Board.ofHistory x.first x.first.other h) := by
  simp only [lost, AvoiderLost, AvoiderEnforcerInstance.avoiderSets,
    AvoiderEnforcerInstance.board, ofHistory_eq_avoider_iff, List.any_eq_true, List.all_eq_true,
    Finset.mem_inter, List.mem_toFinset, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_imp]
  constructor
  · rintro ⟨s, hs, hl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    exact ⟨⟨j, hj⟩, fun c hc hcc => (hl c hc).resolve_left (not_not.2 hcc)⟩
  · rintro ⟨j, hj⟩
    refine ⟨_, List.getElem_mem j.isLt, fun c hc => ?_⟩
    by_cases hcc : c ∈ x.cells
    · exact Or.inr (hj c hc hcc)
    · exact Or.inl hcc

private theorem first_beq_avoider (x : AvoiderEnforcerInstance) :
    (x.first == .avoider) = x.avoiderFirst := by
  cases h : x.avoiderFirst <;> simp [AvoiderEnforcerInstance.first, h]

end AvoiderEnforcer

open AvoiderEnforcer GameTheory.Positional Turing.MultiTapeTM ComputableInPolyTime

/-- **The avoider-enforcer problem is in `PSPACE`**: it is a positional game whose winning rule is
polynomial-time. -/
theorem AvoiderEnforcer_mem_PSPACE : AvoiderEnforcer ∈ PSPACE encAvoiderEnforcer := by
  have hset : AvoiderEnforcer = {x | ∃ σ : (game x.cells.toFinset x.first x.first.other
      fun B => decide (¬ AvoiderLost x.avoiderSets B) == (x.first == .avoider)).Strategy
        (x.first == .avoider), σ.IsWinning} := by
    ext x
    exact mem_AvoiderEnforcer_iff_exists_isWinning
  have hwins : (fun p : AvoiderEnforcerInstance × List ℕ =>
      decide (¬ AvoiderLost p.1.avoiderSets (Board.ofHistory p.1.first p.1.first.other p.2)) ==
        (p.1.first == .avoider)) = fun p => (!lost p.1 p.2) == p.1.avoiderFirst := by
    funext p
    rw [first_beq_avoider]
    congr 1
    by_cases hl : lost p.1 p.2 = true
    · simp [hl, lost_iff.1 hl]
    · simp [hl, mt lost_iff.2 hl]
  have hb : (fun x : AvoiderEnforcerInstance => x.first == .avoider) = fun x => x.avoiderFirst :=
    funext first_beq_avoider
  rw [hset]
  refine PositionalGame.exists_isWinning_mem_PSPACE (by polytime) ?_ ?_
  · rw [hwins]
    simp only [lost, List.decide_mem_eq_any]
    polytime
  · rw [hb]
    polytime

end Cslib.Complexity
