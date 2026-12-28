/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.Positions
import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.Strategies

/-!
# Avoider-enforcer games: padding avoider sets

Adding two new cells `a₁` and `a₂` to an avoider-enforcer game, and replacing each of some chosen
avoider sets `A j` by the two sets `A j ∪ {a₁}` and `A j ∪ {a₂}`, does not change the winner
(`Cslib.GameTheory.Positional.avoiderWinsAt_pad_iff`). This is the argument that padding
preserves the winner in the proof of [Gledel and Oijid, Lemma 15][GledelOijid2023], generalized from
the sets of the smallest size and the empty board to any chosen sets, any position in which the new
cells are free, and either player to move. The bounds of that lemma on the sizes of the sets and on
the numbers of sets and cells belong with the uniformity construction that uses it.

The proof is a pairing strategy on `{a₁, a₂}`. After the pair is played, the avoider holding `a₁`
loses exactly when they hold a set of the original game, and so does the avoider holding `a₂`. So
either player may assume that the pair has been played
(`Cslib.GameTheory.Positional.AvoiderWinsAt.of_pair`,
`Cslib.GameTheory.Positional.EnforcerWinsAt.of_pair`), and the padded game becomes the original
one.

## Main definitions

* `Cslib.GameTheory.Positional.padSets`: the padded avoider sets.

## Main results

* `Cslib.GameTheory.Positional.avoiderWinsAt_pad_iff`: padding does not change the winner.

## References

* [V. Gledel and N. Oijid, *Avoidance games are PSPACE-complete*][GledelOijid2023]
-/

public section

namespace Cslib.GameTheory.Positional

variable {C J : Type*} [DecidableEq C]

/-- The avoider sets `A` padded by the cells `a₁` and `a₂`: each set `A j` with `pad j` is
replaced by `A j ∪ {a₁}` and `A j ∪ {a₂}`, and every other set appears twice. -/
@[expose] def padSets (A : J → Finset C) (pad : J → Bool) (a₁ a₂ : C) : J ⊕ J → Finset C
  | .inl j => if pad j then insert a₁ (A j) else A j
  | .inr j => if pad j then insert a₂ (A j) else A j

variable {A : J → Finset C} {pad : J → Bool} {a₁ a₂ : C}

/-- After the pair `{a₁, a₂}` is played, the avoider holding one of its cells holds a padded set
exactly when they hold an original set. -/
private theorem exists_padSets_subset_iff (h₁ : ∀ j, a₁ ∉ A j) (h₂ : ∀ j, a₂ ∉ A j)
    {N : Finset C} {a : C} (ha : a = a₁ ∨ a = a₂) :
    (∃ j, padSets A pad a₁ a₂ j ⊆ insert a N) ↔ ∃ j, A j ⊆ N := by
  have ha' {j} : a ∉ A j := by rcases ha with rfl | rfl <;> simp [h₁, h₂]
  constructor
  · rintro ⟨j | j, hj⟩ <;> refine ⟨j, ?_⟩ <;> simp only [padSets] at hj <;> split_ifs at hj
    all_goals first
      | exact (Finset.subset_insert_iff_of_notMem ha').1 ((Finset.subset_insert _ _).trans hj)
      | exact (Finset.subset_insert_iff_of_notMem ha').1 hj
  · rintro ⟨j, hj⟩
    rcases ha with rfl | rfl
    · refine ⟨.inl j, ?_⟩
      simp only [padSets]
      split_ifs
      · exact Finset.insert_subset_insert _ hj
      · exact hj.trans (Finset.subset_insert _ _)
    · refine ⟨.inr j, ?_⟩
      simp only [padSets]
      split_ifs
      · exact Finset.insert_subset_insert _ hj
      · exact hj.trans (Finset.subset_insert _ _)

/-- **Padding does not change the winner**, from any position in which the new cells `a₁` and
`a₂` are free. -/
theorem avoiderWinsAt_pad_iff (h₁₂ : a₁ ≠ a₂) (h₁ : ∀ j, a₁ ∉ A j) (h₂ : ∀ j, a₂ ∉ A j)
    {p : Role} {F M : Finset C} (hF₁ : a₁ ∉ F) (hF₂ : a₂ ∉ F) :
    AvoiderWinsAt (padSets A pad a₁ a₂) p (insert a₁ (insert a₂ F)) M ↔ AvoiderWinsAt A p F M := by
  have hpad {N : Finset C} (a) (ha : a = a₁ ∨ a = a₂) :=
    exists_padSets_subset_iff (pad := pad) (N := N) h₁ h₂ ha
  constructor
  · intro h
    rw [← not_not (a := AvoiderWinsAt A p F M), not_avoiderWinsAt_iff]
    intro hE
    refine (EnforcerWinsAt.not_avoiderWinsAt ?_) h
    refine EnforcerWinsAt.of_pair h₁₂ hF₁ hF₂
      (fun N _ hl => (hpad (N := N) a₂ (.inr rfl)).2 ((hpad (N := N) a₁ (.inl rfl)).1 hl)) ?_
    have := EnforcerWinsAt.transfer (B := padSets A pad a₁ a₂) (S := ∅) (S' := {a₁}) (M := M)
      (fun N _ hl => by simpa using (hpad (N := N) a₁ (.inl rfl)).2 (by simpa using hl))
      (by simpa using hE)
    simpa using this
  · intro h
    refine AvoiderWinsAt.of_pair h₁₂ hF₁ hF₂ (fun N _ hl => ?_) ?_
    · have h₁' := not_congr (hpad (N := N) a₁ (.inl rfl))
      have h₂' := not_congr (hpad (N := N) a₂ (.inr rfl))
      simp only [not_exists] at h₁' h₂'
      exact h₂'.2 (h₁'.1 hl)
    have := AvoiderWinsAt.transfer (B := padSets A pad a₁ a₂) (S := ∅) (S' := {a₁}) (M := M)
      (fun N _ hl => ?_) (by simpa using h)
    · simpa using this
    have h₁' := not_congr (hpad (N := N) a₁ (.inl rfl))
    simp only [not_exists] at h₁'
    simpa using h₁'.2 (by simpa using hl)

end Cslib.GameTheory.Positional
