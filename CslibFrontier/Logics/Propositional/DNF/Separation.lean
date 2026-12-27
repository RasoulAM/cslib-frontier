/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Data.Fintype.Card

/-!
# A subcube lower bound for disjunctive normal forms

A term satisfied at two assignments is also satisfied at every point of the
smallest subcube containing them. Thus a family of satisfying assignments
needs a distinct term per member if every pair spans a falsifying point.
This applies to isolated inputs of parity and to the complement of Tribes.
-/

public section

namespace Cslib.Logic.PL.DNF

/-- A DNF needs at least one term per satisfying assignment in a family
where each pair spans a subcube containing a falsifying assignment. -/
theorem card_le_length_of_pairwise_separated {V α : Type*} [Fintype α] {D : DNF V}
    (x : α → V → Bool) (hx : ∀ a, D.eval (x a) = true)
    (hsep : ∀ a b, a ≠ b → ∃ z, D.eval z = false ∧ ∀ i, x a i = x b i → z i = x a i) :
    Fintype.card α ≤ D.length := by
  have ht (a : α) : ∃ j : Fin D.length, (D.get j).eval (x a) = true := by
    obtain ⟨t, ht, he⟩ := (eval_eq_true_iff _ _).mp (hx a)
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨j, he⟩
  let j := fun a => (ht a).choose
  have hj (a) := (Term.eval_eq_true_iff (x a) (D.get (j a))).mp (ht a).choose_spec
  rw [← Fintype.card_fin D.length]
  apply Fintype.card_le_of_injective j
  intro a b hab
  by_contra hne
  obtain ⟨z, hz, hfix⟩ := hsep a b hne
  refine Bool.false_ne_true (hz.symm.trans ((eval_eq_true_iff _ _).mpr
    ⟨D.get (j a), List.get_mem _ _, (Term.eval_eq_true_iff _ _).mpr ?_⟩))
  intro l hl
  exact (hfix l.1 ((hj a l hl).trans (hj b l (hab ▸ hl)).symm)).trans (hj a l hl)

end Cslib.Logic.PL.DNF
