/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pair-collision indicator bound for `List.Nodup`

Bounds the indicator of `¬ (l.map g).Nodup` by the sum of strict ordered index pairs `(i, j)`
with `i < j` whose mapped list entries coincide.

## Main results

* `Cslib.ForMathlib.List.not_nodup_map_le_sum_pairs`: `if (l.map g).Nodup then 0 else 1` is at
  most `∑ i, ∑ j, if i < j ∧ g (l.get i) = g (l.get j) then 1 else 0`.
-/

public section

namespace Cslib.ForMathlib.List

/-- A duplicate in `l.map g` yields at least one ordered pair of indices `i < j` with equal
images under `g`. -/
theorem not_nodup_map_le_sum_pairs {α β : Type*} [DecidableEq β] (g : α → β) (l : List α) :
    (if (l.map g).Nodup then (0 : ℕ) else 1) ≤
      ∑ i : Fin l.length, ∑ j : Fin l.length,
        if i < j ∧ g (l.get i) = g (l.get j) then (1 : ℕ) else 0 := by
  by_cases hnd : (l.map g).Nodup
  · simp [hnd]
  · rw [ite_eq_right hnd]
    have hnotinj : ¬ Function.Injective fun i : Fin l.length => g (l.get i) := fun hi =>
      hnd (List.nodup_iff_injective_get.mpr fun i j he => by
        have h := hi (a₁ := i.cast (List.length_map g)) (a₂ := j.cast (List.length_map g))
          (by simpa using he)
        exact Fin.ext (by simpa using congrArg Fin.val h))
    obtain ⟨i, j, hij_eq, hne⟩ := Function.not_injective_iff.mp hnotinj
    have hpair : ∀ {a b : Fin l.length}, a < b → g (l.get a) = g (l.get b) →
        1 ≤ ∑ i' : Fin l.length, ∑ j' : Fin l.length,
          if i' < j' ∧ g (l.get i') = g (l.get j') then (1 : ℕ) else 0 := fun {a b} hab he =>
      (by simp only [hab, he, and_self, ↓reduceIte] :
        1 = if a < b ∧ g (l.get a) = g (l.get b) then (1 : ℕ) else 0).trans_le <|
        (Finset.single_le_sum (f := fun j' : Fin l.length =>
            if a < j' ∧ g (l.get a) = g (l.get j') then (1 : ℕ) else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
          (Finset.single_le_sum (f := fun i' : Fin l.length => ∑ j' : Fin l.length,
            if i' < j' ∧ g (l.get i') = g (l.get j') then (1 : ℕ) else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    exact (lt_or_gt_of_ne hne).elim (fun h => hpair h hij_eq) (fun h => hpair h hij_eq.symm)

end Cslib.ForMathlib.List
