/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.AvoiderEnforcer

/-!
# Avoider-enforcer games: positions as sets of cells

To prove that a player wins an avoider-enforcer game, it is convenient to describe a position by
two sets of cells: the set `F` of free cells, and the set `M` of cells claimed by the avoider; the
other cells are claimed by the enforcer, and do not matter.
`Cslib.GameTheory.Positional.AvoiderWinsAt A p F M` is backward induction over these positions, and
`Cslib.GameTheory.Positional.avoiderWins_iff_avoiderWinsAt` shows that from the empty board it
agrees with `Cslib.GameTheory.Positional.AvoiderWins`.

`Cslib.GameTheory.Positional.EnforcerWinsAt A p F M` is the same for the enforcer. The game is
determined: exactly one of the two players can force a win
(`Cslib.GameTheory.Positional.not_avoiderWinsAt_iff`).

## Main definitions

* `Cslib.GameTheory.Positional.AvoiderWinsAt`, `Cslib.GameTheory.Positional.EnforcerWinsAt`: the
  avoider, respectively the enforcer, can force a win from a position.
* `Cslib.GameTheory.Positional.freeCells`, `Cslib.GameTheory.Positional.avoiderCells`: the position
  of a board.

## Main results

* `Cslib.GameTheory.Positional.avoiderWins_iff_avoiderWinsAt`: from the empty board, the two
  descriptions of the game agree.
* `Cslib.GameTheory.Positional.not_avoiderWinsAt_iff`: the game is determined.
* `Cslib.GameTheory.Positional.AvoiderWinsAt.transfer`,
  `Cslib.GameTheory.Positional.EnforcerWinsAt.transfer`: only the final positions matter.

## References

* [V. Gledel and N. Oijid, *Avoidance games are PSPACE-complete*][GledelOijid2023]
-/

public section

namespace Cslib.GameTheory.Positional

variable {C J : Type*} [DecidableEq C]

/-- `AvoiderWinsAt A p F M`: in the avoider-enforcer game with avoider sets `A j`, the avoider can
force a win from the position whose free cells are `F` and in which the avoider has claimed the
cells `M`, with the player `p` to move. -/
inductive AvoiderWinsAt (A : J → Finset C) : Role → Finset C → Finset C → Prop
  /-- When no cell is free, the avoider wins unless they hold an avoider set. -/
  | done {p : Role} {F M : Finset C} : F = ∅ → (∀ j, ¬ A j ⊆ M) → AvoiderWinsAt A p F M
  /-- The avoider claims a free cell after which they can still force a win. -/
  | avoider {F M : Finset C} (x : C) :
      x ∈ F → AvoiderWinsAt A .enforcer (F.erase x) (insert x M) → AvoiderWinsAt A .avoider F M
  /-- Whichever free cell the enforcer claims, the avoider can still force a win. -/
  | enforcer {F M : Finset C} :
      F.Nonempty → (∀ x ∈ F, AvoiderWinsAt A .avoider (F.erase x) M) →
        AvoiderWinsAt A .enforcer F M

/-- `EnforcerWinsAt A p F M`: the enforcer can force a win from the position of
`Cslib.GameTheory.Positional.AvoiderWinsAt A p F M`. -/
inductive EnforcerWinsAt (A : J → Finset C) : Role → Finset C → Finset C → Prop
  /-- When no cell is free, the enforcer wins when the avoider holds an avoider set. -/
  | done {p : Role} {F M : Finset C} : F = ∅ → (∃ j, A j ⊆ M) → EnforcerWinsAt A p F M
  /-- Whichever free cell the avoider claims, the enforcer can still force a win. -/
  | avoider {F M : Finset C} :
      F.Nonempty → (∀ x ∈ F, EnforcerWinsAt A .enforcer (F.erase x) (insert x M)) →
        EnforcerWinsAt A .avoider F M
  /-- The enforcer claims a free cell after which they can still force a win. -/
  | enforcer {F M : Finset C} (x : C) :
      x ∈ F → EnforcerWinsAt A .avoider (F.erase x) M → EnforcerWinsAt A .enforcer F M

/-! ### Boards as positions -/

section Boards

variable {cells : Finset C} {A : J → Finset C}

/-- The free cells of a board. -/
@[expose] def freeCells (cells : Finset C) (B : Board Role C) : Finset C :=
  cells.filter fun x => B x = none

/-- The cells of a board claimed by the avoider. -/
@[expose] def avoiderCells (cells : Finset C) (B : Board Role C) : Finset C :=
  cells.filter fun x => B x = some .avoider

omit [DecidableEq C] in
theorem mem_freeCells {B : Board Role C} {x : C} :
    x ∈ freeCells cells B ↔ x ∈ cells ∧ B x = none :=
  Finset.mem_filter

omit [DecidableEq C] in
theorem mem_avoiderCells {B : Board Role C} {x : C} :
    x ∈ avoiderCells cells B ↔ x ∈ cells ∧ B x = some .avoider :=
  Finset.mem_filter

omit [DecidableEq C] in
theorem disjoint_freeCells_avoiderCells (B : Board Role C) :
    Disjoint (freeCells cells B) (avoiderCells cells B) :=
  Finset.disjoint_left.2 fun x h₁ h₂ => by
    simp_all [mem_freeCells, mem_avoiderCells]

omit [DecidableEq C] in
/-- The free cells depend only on the board's cells of the game. -/
theorem freeCells_congr {B B' : Board Role C} (h : ∀ x ∈ cells, B x = B' x) :
    freeCells cells B = freeCells cells B' :=
  Finset.filter_congr fun x hx => by rw [h x hx]

omit [DecidableEq C] in
/-- The avoider's cells depend only on the board's cells of the game. -/
theorem avoiderCells_congr {B B' : Board Role C} (h : ∀ x ∈ cells, B x = B' x) :
    avoiderCells cells B = avoiderCells cells B' :=
  Finset.filter_congr fun x hx => by rw [h x hx]

/-- Claiming a cell takes it out of the free cells. -/
theorem freeCells_claim (B : Board Role C) (x : C) (r : Role) :
    freeCells cells (B.claim x r) = (freeCells cells B).erase x := by
  ext y
  by_cases hy : y = x <;>
    simp [freeCells, Board.claim, Finset.mem_filter, Function.update_apply, hy]

/-- A cell of the game that the avoider claims is the avoider's. -/
theorem avoiderCells_claim_avoider {B : Board Role C} {x : C} (hx : x ∈ cells) :
    avoiderCells cells (B.claim x .avoider) = insert x (avoiderCells cells B) := by
  ext y
  by_cases hy : y = x
  · subst hy
    rw [avoiderCells, Finset.mem_filter, Board.claim, Function.update_self]
    simp [hx]
  · simp [avoiderCells, Board.claim, Finset.mem_filter, Function.update_apply, hy]

/-- A free cell that the enforcer claims leaves the avoider's cells unchanged. -/
theorem avoiderCells_claim_enforcer {B : Board Role C} {x : C} (hx : B x = none) :
    avoiderCells cells (B.claim x .enforcer) = avoiderCells cells B := by
  ext y
  by_cases hy : y = x
  · subst hy
    rw [avoiderCells, avoiderCells, Finset.mem_filter, Finset.mem_filter, Board.claim,
      Function.update_self, hx]
    simp
  · simp [avoiderCells, Board.claim, Finset.mem_filter, Function.update_apply, hy]

/-- Every cell of the board that the avoider holds is a cell of the game. -/
private def AvoiderIn (cells : Finset C) (B : Board Role C) : Prop :=
  ∀ x, B x = some .avoider → x ∈ cells

private theorem AvoiderIn.claim {B : Board Role C} (hB : AvoiderIn cells B) {x : C} {r : Role}
    (hr : r = .avoider → x ∈ cells) : AvoiderIn cells (B.claim x r) := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx
    exact hr (by simpa [Board.claim] using hy)
  · exact hB y (by simpa [Board.claim, Function.update_apply, hyx] using hy)

omit [DecidableEq C] in
private theorem avoiderLost_iff {B : Board Role C} (hB : AvoiderIn cells B) :
    AvoiderLost A B ↔ ∃ j, A j ⊆ avoiderCells cells B := by
  simp only [AvoiderLost, avoiderCells, Finset.subset_iff, Finset.mem_filter]
  exact exists_congr fun j => ⟨fun h x hx => ⟨hB x (h x hx), h x hx⟩, fun h x hx => (h hx).2⟩

private theorem avoiderWins_iff_avoiderWinsAt_board {p : Role} {B : Board Role C}
    (hB : AvoiderIn cells B) :
    AvoiderWins cells A p B ↔ AvoiderWinsAt A p (freeCells cells B) (avoiderCells cells B) := by
  constructor
  · intro h
    induction h with
    | done hF hl =>
      refine .done (Finset.filter_false_of_mem fun x hx => hF x hx) ?_
      simpa [avoiderLost_iff hB] using hl
    | avoider x hc hx _ ih =>
      refine .avoider x (Finset.mem_filter.2 ⟨hc, hx⟩) ?_
      rw [← freeCells_claim, ← avoiderCells_claim_avoider hc]
      exact ih (hB.claim fun _ => hc)
    | enforcer hne _ ih =>
      obtain ⟨x, hc, hx⟩ := hne
      refine .enforcer ⟨x, Finset.mem_filter.2 ⟨hc, hx⟩⟩ fun y hy => ?_
      obtain ⟨hyc, hy⟩ := Finset.mem_filter.1 hy
      rw [← freeCells_claim _ _ .enforcer, ← avoiderCells_claim_enforcer hy]
      exact ih y hyc hy (hB.claim nofun)
  · suffices ∀ F M, AvoiderWinsAt A p F M → ∀ B, AvoiderIn cells B → F = freeCells cells B →
        M = avoiderCells cells B → AvoiderWins cells A p B from
      fun h => this _ _ h B hB rfl rfl
    intro F M h
    induction h with
    | done hF hl =>
      rintro B hB rfl rfl
      refine .done (fun x hc hx => ?_) ?_
      · have : x ∈ freeCells cells B := Finset.mem_filter.2 ⟨hc, hx⟩
        simp [hF] at this
      · simpa [avoiderLost_iff hB] using hl
    | avoider x hx _ ih =>
      rintro B hB rfl rfl
      obtain ⟨hc, hx⟩ := Finset.mem_filter.1 hx
      exact .avoider x hc hx (ih _ (hB.claim fun _ => hc) (freeCells_claim _ _ _).symm
        (avoiderCells_claim_avoider hc).symm)
    | enforcer hne _ ih =>
      rintro B hB rfl rfl
      obtain ⟨x, hx⟩ := hne
      obtain ⟨hc, hx⟩ := Finset.mem_filter.1 hx
      refine .enforcer ⟨x, hc, hx⟩ fun y hyc hy => ?_
      exact ih y (Finset.mem_filter.2 ⟨hyc, hy⟩) _ (hB.claim nofun) (freeCells_claim _ _ _).symm
        (avoiderCells_claim_enforcer hy).symm

/-- **The two descriptions of the game agree**: from the empty board, the avoider can force a win
exactly when they can from the position in which every cell is free. -/
theorem avoiderWins_iff_avoiderWinsAt {p : Role} :
    AvoiderWins cells A p (fun _ => none) ↔ AvoiderWinsAt A p cells ∅ := by
  rw [avoiderWins_iff_avoiderWinsAt_board nofun]
  have hF : freeCells cells (fun _ : C => (none : Option Role)) = cells := by
    simp [freeCells]
  have hM : avoiderCells cells (fun _ : C => (none : Option Role)) = ∅ := by
    simp [avoiderCells]
  rw [hF, hM]

end Boards

/-! ### Determinacy -/

section Determinacy

variable {A : J → Finset C}

/-- When no cell is free, the avoider wins exactly when they hold no avoider set. -/
theorem avoiderWinsAt_empty_iff {p : Role} {M : Finset C} :
    AvoiderWinsAt A p ∅ M ↔ ∀ j, ¬ A j ⊆ M := by
  refine ⟨fun h => ?_, .done rfl⟩
  cases h with
  | done _ h => exact h
  | avoider x hx _ => simp at hx
  | enforcer hne _ => simp at hne

/-- At most one player can force a win. -/
theorem EnforcerWinsAt.not_avoiderWinsAt {p : Role} {F M : Finset C}
    (hE : EnforcerWinsAt A p F M) : ¬ AvoiderWinsAt A p F M := by
  induction hE with
  | done hF hM =>
    obtain ⟨j, hj⟩ := hM
    rw [hF, avoiderWinsAt_empty_iff]
    exact fun h => h j hj
  | avoider hne _ ih =>
    intro hA
    cases hA with
    | done hF _ => simp [hF] at hne
    | avoider x hx h => exact ih x hx h
  | enforcer x hx _ ih =>
    intro hA
    cases hA with
    | done hF _ => simp [hF] at hx
    | enforcer _ h => exact ih (h x hx)

private theorem avoiderWinsAt_or_enforcerWinsAt (A : J → Finset C) :
    ∀ (n : ℕ) (p : Role) (F M : Finset C), F.card = n →
      AvoiderWinsAt A p F M ∨ EnforcerWinsAt A p F M := by
  intro n
  induction n with
  | zero =>
    intro p F M hF
    rw [Finset.card_eq_zero] at hF
    by_cases h : ∃ j, A j ⊆ M
    · exact Or.inr (.done hF h)
    · push Not at h
      exact Or.inl (.done hF h)
  | succ n ih =>
    intro p F M hF
    have hne : F.Nonempty := Finset.card_pos.1 (by omega)
    have hcard : ∀ x ∈ F, (F.erase x).card = n := fun x hx => by
      rw [Finset.card_erase_of_mem hx]
      omega
    cases p with
    | avoider =>
      by_cases h : ∃ x ∈ F, AvoiderWinsAt A .enforcer (F.erase x) (insert x M)
      · obtain ⟨x, hx, hw⟩ := h
        exact Or.inl (.avoider x hx hw)
      · push Not at h
        exact Or.inr (.avoider hne fun x hx =>
          (ih .enforcer _ _ (hcard x hx)).resolve_left (h x hx))
    | enforcer =>
      by_cases h : ∃ x ∈ F, EnforcerWinsAt A .avoider (F.erase x) M
      · obtain ⟨x, hx, hw⟩ := h
        exact Or.inr (.enforcer x hx hw)
      · push Not at h
        exact Or.inl (.enforcer hne fun x hx =>
          (ih .avoider _ _ (hcard x hx)).resolve_right (h x hx))

/-- **Avoider-enforcer games are determined**: the avoider cannot force a win exactly when the
enforcer can. -/
theorem not_avoiderWinsAt_iff {p : Role} {F M : Finset C} :
    ¬ AvoiderWinsAt A p F M ↔ EnforcerWinsAt A p F M :=
  ⟨fun h => (avoiderWinsAt_or_enforcerWinsAt A _ p F M rfl).resolve_left h,
    EnforcerWinsAt.not_avoiderWinsAt⟩

end Determinacy

/-! ### Changing the avoider sets -/

section Transfer

variable {J' : Type*} {A : J → Finset C} {B : J' → Finset C} {S S' : Finset C}

/-- **Only the final positions matter**, for the avoider: the avoider, holding the cells `S` in
addition to `M`, wins with the avoider sets `A` from the free cells `F`; then, holding `S'` instead
of `S`, they win with the avoider sets `B`, if every final position reachable from `F` and `M` that
avoids `A` with `S` also avoids `B` with `S'`. -/
theorem AvoiderWinsAt.transfer {p : Role} {F M : Finset C}
    (h : ∀ N ⊆ M ∪ F, (∀ j, ¬ A j ⊆ N ∪ S) → ∀ j', ¬ B j' ⊆ N ∪ S')
    (hw : AvoiderWinsAt A p F (M ∪ S)) : AvoiderWinsAt B p F (M ∪ S') := by
  generalize hM : M ∪ S = M₀ at hw
  induction hw generalizing M with
  | done hF hl =>
    subst hM
    exact .done hF (h M Finset.subset_union_left hl)
  | @avoider F _ x hx _ ih =>
    subst hM
    have := ih (M := insert x M) (fun N hN => h N (hN.trans ?_)) (by simp [Finset.insert_union])
    · exact .avoider x hx (by simpa [Finset.insert_union] using this)
    · intro y hy
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hy ⊢
      rcases hy with (rfl | hy) | ⟨-, hy⟩ <;> simp_all
  | @enforcer F _ hne _ ih =>
    subst hM
    exact .enforcer hne fun x hx => ih x hx (fun N hN => h N (hN.trans
      (Finset.union_subset_union_right (Finset.erase_subset _ _)))) rfl

/-- **Only the final positions matter**, for the enforcer, as in
`Cslib.GameTheory.Positional.AvoiderWinsAt.transfer`. -/
theorem EnforcerWinsAt.transfer {p : Role} {F M : Finset C}
    (h : ∀ N ⊆ M ∪ F, (∃ j, A j ⊆ N ∪ S) → ∃ j', B j' ⊆ N ∪ S')
    (hw : EnforcerWinsAt A p F (M ∪ S)) : EnforcerWinsAt B p F (M ∪ S') := by
  refine not_avoiderWinsAt_iff.1 fun hB => hw.not_avoiderWinsAt ?_
  refine AvoiderWinsAt.transfer (fun N hN hl j hj => ?_) hB
  obtain ⟨j', hj'⟩ := h N hN ⟨j, hj⟩
  exact hl j' hj'

/-- **Only the losing sets matter**: if the avoider holds no set of the family `B` whenever they
hold no set of the family `A`, then the avoider wins with the avoider sets `B` wherever they win
with the avoider sets `A`. -/
theorem AvoiderWinsAt.of_sets (h : ∀ M, (∀ j, ¬ A j ⊆ M) → ∀ j', ¬ B j' ⊆ M) {p : Role}
    {F M : Finset C} (hw : AvoiderWinsAt A p F M) : AvoiderWinsAt B p F M := by
  have := AvoiderWinsAt.transfer (B := B) (S := ∅) (S' := ∅) (M := M)
    (fun N _ hN => by simpa using h N (by simpa using hN)) (by simpa using hw)
  simpa using this

end Transfer

end Cslib.GameTheory.Positional
