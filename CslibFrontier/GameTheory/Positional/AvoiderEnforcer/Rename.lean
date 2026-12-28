/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.Positions

/-!
# Avoider-enforcer games: renaming the cells

Renaming the cells of an avoider-enforcer game along an injective map does not change the winner
(`Cslib.GameTheory.Positional.avoiderWinsAt_map_iff`).

## Main results

* `Cslib.GameTheory.Positional.avoiderWinsAt_map_iff`: renaming the cells does not change the
  winner.
-/

public section

namespace Cslib.GameTheory.Positional

variable {C C' J : Type*} [DecidableEq C] [DecidableEq C']

/-- **Renaming the cells does not change the winner**: along an injective map `e`, the avoider
wins with the renamed avoider sets from the renamed position exactly when they win from the
position. -/
theorem avoiderWinsAt_map_iff (e : C ↪ C') (A : J → Finset C) {p : Role} {F M : Finset C} :
    AvoiderWinsAt (fun j => (A j).map e) p (F.map e) (M.map e) ↔ AvoiderWinsAt A p F M := by
  have hsub (M : Finset C) (j : J) : (A j).map e ⊆ M.map e ↔ A j ⊆ M := Finset.map_subset_map
  constructor
  · generalize hF : F.map e = F' at *
    generalize hM : M.map e = M' at *
    intro h
    induction h generalizing F M with
    | done hF' hl =>
      subst hF hM
      exact .done (Finset.map_eq_empty.1 hF') fun j => by simpa [hsub] using hl j
    | avoider x hx _ ih =>
      subst hF hM
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      exact .avoider y hy (ih (Finset.map_erase _ _ _) (Finset.map_insert _ _ _))
    | enforcer hne _ ih =>
      subst hF hM
      refine .enforcer (Finset.map_nonempty.1 hne) fun y hy => ?_
      exact ih (e y) (Finset.mem_map_of_mem _ hy) (Finset.map_erase _ _ _) rfl
  · intro h
    induction h with
    | done hF hl => exact .done (by simp [hF]) fun j => by simpa [hsub] using hl j
    | avoider x hx _ ih =>
      refine .avoider (e x) (Finset.mem_map_of_mem _ hx) ?_
      rwa [← Finset.map_erase, ← Finset.map_insert]
    | enforcer hne _ ih =>
      refine .enforcer hne.map fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      rw [← Finset.map_erase]
      exact ih y hy

end Cslib.GameTheory.Positional
