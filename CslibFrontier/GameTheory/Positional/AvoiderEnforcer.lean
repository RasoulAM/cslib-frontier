/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.Basic

/-!
# Avoider-enforcer games

In an avoider-enforcer game on a set of cells with given *avoider sets* `A j`, the two players, the
*avoider* and the *enforcer*, alternately claim a free cell until every cell is claimed. The avoider
loses (`Cslib.GameTheory.Positional.AvoiderLost`) when they have claimed all cells of one of the
avoider sets, and wins otherwise [Gledel and Oijid, Section 1.2, p. 34:3][GledelOijid2023]. There
the avoider moves first; here either player may.

`Cslib.GameTheory.Positional.AvoiderWins cells A p B` is backward induction over boards: the avoider
can force a win from the board `B` with the player `p` to move. A full board is won by the avoider
unless they have lost; the avoider, to move, needs one free cell after whose claim they can still
force a win; and the enforcer, to move, must leave the avoider able to force a win whichever free
cell they claim.

`Cslib.GameTheory.Positional.avoiderEnforcerGame` is the same game as a positional game of perfect
information (`Cslib.GameTheory.Positional.game`), and
`Cslib.GameTheory.Positional.avoiderWins_iff_exists_isWinning` shows that `AvoiderWins` from the
empty board is the existence of a winning strategy for the avoider: the board-based induction agrees
with backward induction over plays (`Cslib.GameTheory.Positional.avoiderWins_iff_canWin`), and the
number of cells bounds the number of moves.

Boundary cases: on a board without cells the avoider wins unless some avoider set is empty, and an
empty avoider set makes the avoider lose every play.

## Main definitions

* `Cslib.GameTheory.Positional.Role`: the avoider and the enforcer.
* `Cslib.GameTheory.Positional.AvoiderLost`: the avoider has claimed all cells of an avoider set.
* `Cslib.GameTheory.Positional.AvoiderWins`: the avoider can force a win from a board.
* `Cslib.GameTheory.Positional.avoiderEnforcerGame`: the avoider-enforcer game as a game of perfect
  information.

## Main results

* `Cslib.GameTheory.Positional.avoiderWins_iff_of_full`,
  `Cslib.GameTheory.Positional.avoiderWins_avoider_iff`,
  `Cslib.GameTheory.Positional.avoiderWins_enforcer_iff`: the three cases of the induction.
* `Cslib.GameTheory.Positional.avoiderWins_iff_canWin`: the induction over boards agrees with
  backward induction over plays.
* `Cslib.GameTheory.Positional.avoiderWins_iff_exists_isWinning`: the avoider can force a win from
  the empty board exactly when they have a winning strategy.

## References

* [V. Gledel and N. Oijid, *Avoidance games are PSPACE-complete*][GledelOijid2023]
-/

public section

namespace Cslib.GameTheory.Positional

/-- The two players of an avoider-enforcer game. -/
inductive Role
  | avoider
  | enforcer
  deriving DecidableEq

/-- The other player. -/
@[expose] def Role.other : Role → Role
  | .avoider => .enforcer
  | .enforcer => .avoider

/-- The player to move after `n` moves when `first` moves first. -/
@[expose] def Role.turn (first : Role) (n : ℕ) : Role := if Even n then first else first.other

@[simp] theorem Role.other_other (p : Role) : p.other.other = p := by
  cases p <;> rfl

theorem Role.turn_succ (first : Role) (n : ℕ) : first.turn (n + 1) = (first.turn n).other := by
  by_cases h : Even n <;> simp [Role.turn, h, Nat.even_add_one]

variable {C J : Type*} [DecidableEq C]

/-- The avoider has lost on the board `B` when they have claimed all cells of an avoider set. -/
@[expose] def AvoiderLost (A : J → Finset C) (B : Board Role C) : Prop :=
  ∃ j, ∀ x ∈ A j, B x = some .avoider

instance [Fintype J] (A : J → Finset C) (B : Board Role C) : Decidable (AvoiderLost A B) := by
  unfold AvoiderLost
  infer_instance

/-- `AvoiderWins cells A p B`: in the avoider-enforcer game on the cells `cells` with avoider sets
`A j`, the avoider can force a win from the board `B` with the player `p` to move. -/
inductive AvoiderWins (cells : Finset C) (A : J → Finset C) : Role → Board Role C → Prop
  /-- A full board is won by the avoider unless they have lost. -/
  | done {p : Role} {B : Board Role C} :
      (∀ x ∈ cells, B x ≠ none) → ¬ AvoiderLost A B → AvoiderWins cells A p B
  /-- The avoider claims a free cell after which they can still force a win. -/
  | avoider {B : Board Role C} (x : C) : x ∈ cells →
      B x = none → AvoiderWins cells A .enforcer (B.claim x .avoider) →
        AvoiderWins cells A .avoider B
  /-- Whichever free cell the enforcer claims, the avoider can still force a win. -/
  | enforcer {B : Board Role C} :
      (∃ x ∈ cells, B x = none) →
        (∀ x ∈ cells, B x = none → AvoiderWins cells A .avoider (B.claim x .enforcer)) →
          AvoiderWins cells A .enforcer B

variable {cells : Finset C} {A : J → Finset C} {B : Board Role C}

/-- On a full board, the avoider wins unless they have lost. -/
theorem avoiderWins_iff_of_full {p : Role} (hB : ∀ x ∈ cells, B x ≠ none) :
    AvoiderWins cells A p B ↔ ¬ AvoiderLost A B := by
  refine ⟨fun h => ?_, .done hB⟩
  cases h with
  | done _ h => exact h
  | avoider x hc hx _ => exact absurd hx (hB x hc)
  | enforcer hne _ =>
    obtain ⟨x, hc, hx⟩ := hne
    exact absurd hx (hB x hc)

/-- The avoider, to move on a board with a free cell, wins when some claim lets them still force a
win. -/
theorem avoiderWins_avoider_iff (hB : ∃ x ∈ cells, B x = none) :
    AvoiderWins cells A .avoider B ↔
      ∃ x ∈ cells, B x = none ∧ AvoiderWins cells A .enforcer (B.claim x .avoider) := by
  refine ⟨fun h => ?_, fun ⟨x, hc, hx, h⟩ => .avoider x hc hx h⟩
  cases h with
  | done hB' _ =>
    obtain ⟨x, hc, hx⟩ := hB
    exact absurd hx (hB' x hc)
  | avoider x hc hx h => exact ⟨x, hc, hx, h⟩

/-- The enforcer, to move on a board with a free cell, loses when every claim lets the avoider still
force a win. -/
theorem avoiderWins_enforcer_iff (hB : ∃ x ∈ cells, B x = none) :
    AvoiderWins cells A .enforcer B ↔
      ∀ x ∈ cells, B x = none → AvoiderWins cells A .avoider (B.claim x .enforcer) := by
  refine ⟨fun h => ?_, .enforcer hB⟩
  cases h with
  | done hB' _ =>
    obtain ⟨x, hc, hx⟩ := hB
    exact absurd hx (hB' x hc)
  | enforcer _ h => exact h

/-- **The avoider-enforcer game as a game of perfect information**, the player `first` moving
first: a finished play is won by the first player (`true`) when they are the avoider and the avoider
has not lost, or the enforcer and the avoider has lost. -/
@[expose] def avoiderEnforcerGame [Fintype J] (cells : Finset C) (A : J → Finset C)
    (first : Role) : PerfectInfoGame C :=
  game cells first first.other fun B => decide (¬ AvoiderLost A B) == (first == .avoider)

private theorem beq_eq_right_iff (d f : Bool) : (d == f) = f ↔ d = true := by
  cases d <;> cases f <;> simp

/-- A play with no fewer moves than there are cells has claimed every cell. -/
private theorem mem_of_card_le [Fintype J] {first : Role} {x : List C}
    (hx : x ∈ (avoiderEnforcerGame cells A first).tree) (hk : cells.card ≤ x.length) :
    ∀ a ∈ cells, a ∈ x := fun a ha => by
  by_contra hax
  have := length_le_card ((append_singleton_mem_tree_game hx).2 ⟨ha, hax⟩)
  simp only [List.length_append, List.length_singleton] at this
  omega

private theorem ofHistory_ne_none {first : Role} {x : List C} (h : ∀ a ∈ cells, a ∈ x) :
    ∀ c ∈ cells, Board.ofHistory first first.other x c ≠ none := fun c hc he =>
  Board.ofHistory_eq_none_iff.1 he (h c hc)

private theorem winner_avoiderEnforcerGame [Fintype J] {first : Role} (x : List C) :
    (avoiderEnforcerGame cells A first).winner x = (first == .avoider) ↔
      ¬ AvoiderLost A (Board.ofHistory first first.other x) := by
  simp only [avoiderEnforcerGame, game, beq_eq_right_iff, decide_eq_true_eq]

private theorem turn_avoiderEnforcerGame_iff [Fintype J] {first : Role} (x : List C) :
    (avoiderEnforcerGame cells A first).turn x = (first == .avoider) ↔
      first.turn x.length = .avoider := by
  simp only [avoiderEnforcerGame, game, Role.turn]
  by_cases h : Even x.length <;> cases first <;> simp [h, Role.other]

/-- **Backward induction over boards agrees with backward induction over plays**: after the moves
`x` of a play, with at most `k` moves left, the avoider can force a win from the board of `x`
exactly when the avoider, as a player of `avoiderEnforcerGame`, can force a win from `x` in `k`
moves. -/
theorem avoiderWins_iff_canWin [Fintype J] (first : Role) :
    ∀ (k : ℕ) (x : List C), x ∈ (avoiderEnforcerGame cells A first).tree →
      cells.card ≤ x.length + k →
      (AvoiderWins cells A (first.turn x.length) (Board.ofHistory first first.other x) ↔
        (avoiderEnforcerGame cells A first).CanWin (first == .avoider) k x) := by
  have hnext := fun {x : List C} (hx : x ∈ (avoiderEnforcerGame cells A first).tree) {a : C} =>
    append_singleton_mem_tree_game (cells := cells) (first := first) (second := first.other)
      (firstWins := fun B => decide (¬ AvoiderLost A B) == (first == .avoider)) hx (a := a)
  intro k
  induction k with
  | zero =>
    intro x hx hk
    rw [avoiderWins_iff_of_full (ofHistory_ne_none (mem_of_card_le hx (by omega))),
      ← winner_avoiderEnforcerGame]
    rfl
  | succ k ih =>
    intro x hx hk
    by_cases hall : ∀ a ∈ cells, a ∈ x
    · have hO : (avoiderEnforcerGame cells A first).IsOver x := (isOver_game_iff hx).2 hall
      rw [PerfectInfoGame.canWin_iff_of_isOver hO, avoiderWins_iff_of_full (ofHistory_ne_none hall),
        winner_avoiderEnforcerGame]
    have hO : ¬ (avoiderEnforcerGame cells A first).IsOver x := fun h =>
      hall ((isOver_game_iff hx).1 h)
    obtain ⟨c, hc, hcx⟩ : ∃ c ∈ cells, c ∉ x := by simpa using hall
    have hfree : ∃ c ∈ cells, Board.ofHistory first first.other x c = none :=
      ⟨c, hc, Board.ofHistory_eq_none_iff.2 hcx⟩
    have hstep : ∀ a ∈ cells, a ∉ x →
        (AvoiderWins cells A (first.turn x.length).other
            ((Board.ofHistory first first.other x).claim a (first.turn x.length)) ↔
          (avoiderEnforcerGame cells A first).CanWin (first == .avoider) k (x ++ [a])) :=
      fun a ha hax => by
        have hlen : cells.card ≤ (x ++ [a]).length + k := by
          rw [List.length_append, List.length_singleton]
          omega
        have := ih (x ++ [a]) ((hnext hx).2 ⟨ha, hax⟩) hlen
        rwa [List.length_append, List.length_singleton, Role.turn_succ,
          Board.ofHistory_append_singleton _ _ hax] at this
    have hturn := turn_avoiderEnforcerGame_iff (cells := cells) (A := A) (first := first) x
    simp only [PerfectInfoGame.CanWin, hO, false_implies, true_and, not_false_eq_true,
      forall_const]
    cases hrole : first.turn x.length with
    | avoider =>
      rw [ite_eq_left (hturn.2 hrole), avoiderWins_avoider_iff hfree]
      constructor
      · rintro ⟨a, ha, hfa, h⟩
        have hax := Board.ofHistory_eq_none_iff.1 hfa
        refine ⟨a, (hnext hx).2 ⟨ha, hax⟩, (hstep a ha hax).1 ?_⟩
        rwa [hrole]
      · rintro ⟨a, hm, h⟩
        obtain ⟨ha, hax⟩ := (hnext hx).1 hm
        refine ⟨a, ha, Board.ofHistory_eq_none_iff.2 hax, ?_⟩
        have := (hstep a ha hax).2 h
        rwa [hrole] at this
    | enforcer =>
      rw [ite_eq_right (fun h => by simp [hturn.1 h] at hrole), avoiderWins_enforcer_iff hfree]
      constructor
      · intro h a hm
        obtain ⟨ha, hax⟩ := (hnext hx).1 hm
        refine (hstep a ha hax).1 ?_
        rw [hrole]
        exact h a ha (Board.ofHistory_eq_none_iff.2 hax)
      · intro h a ha hfa
        have hax := Board.ofHistory_eq_none_iff.1 hfa
        have := (hstep a ha hax).2 (h a ((hnext hx).2 ⟨ha, hax⟩))
        rwa [hrole] at this

/-- **The avoider can force a win from the empty board exactly when they have a winning
strategy** in `avoiderEnforcerGame`, in which the avoider is the first player (`true`) exactly when
`first` is the avoider. -/
theorem avoiderWins_iff_exists_isWinning [Fintype J] (first : Role) :
    AvoiderWins cells A first (fun _ => none) ↔
      ∃ σ : (avoiderEnforcerGame cells A first).Strategy (first == .avoider), σ.IsWinning := by
  rw [avoiderEnforcerGame, exists_isWinning_iff_canWin, ← avoiderEnforcerGame,
    ← avoiderWins_iff_canWin first _ [] (avoiderEnforcerGame cells A first).nil_mem (by simp)]
  simp [Role.turn, Board.ofHistory_nil]

end Cslib.GameTheory.Positional
