/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
public import CslibFrontier.Logics.Propositional.CNF
import CslibFrontier.Logics.Propositional.DNF.Separation

/-!
# Exact CNF size of Tribes

A choice of one variable per tribe gives a clause of positive literals.
Taking the conjunction over all choices computes Tribes. Conversely, setting
just the chosen bits to false gives an input that falsifies the CNF. The
pointwise OR of two different such inputs makes an entire tribe true, so
no single clause can be false at both inputs.

## Main results

* `Cslib.Logic.PL.CNF.isLeast_length_of_eval_eq_tribes` proves the lower bound of Exercise 4.14
  and shows it is attained, including the cases of empty tribes or no tribes.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §4.6,
  Exercise 4.14, p. 109.
-/

public section

namespace Cslib.Logic.PL.CNF

open Cslib.BitString Finset

private theorem exists_length_eq_pow_eval_eq_tribes (w s : ℕ) :
    ∃ φ : CNF (Fin (s * w)), φ.length = w ^ s ∧ ∀ x, φ.eval x = tribes w s x := by
  let C (a : Fin s → Fin w) : Clause (Fin (s * w)) :=
    List.ofFn fun j => (finProdFinEquiv (j, a j), true)
  refine ⟨(univ : Finset (Fin s → Fin w)).toList.map C, ?_, fun x => ?_⟩
  · simp
  rw [Bool.eq_iff_iff, eval_map_eq_true_iff, tribes_eq_true_iff]
  simp only [mem_toList, mem_univ, forall_const, Clause.eval_eq_true_iff, C, List.mem_ofFn,
    exists_exists_eq_and]
  constructor
  · intro h
    by_contra! hn
    choose a ha using hn
    obtain ⟨j, hj⟩ := h a
    exact ha j hj
  · rintro ⟨j, hj⟩ a
    exact ⟨j, hj (a j)⟩

/-- **CNF size of Tribes** [O'Donnell, Exercise 4.14][ODonnell2014].
Every CNF computing the OR of `s` disjoint ANDs of width `w` needs at least
`w ^ s` clauses. The matching upper bound is included. -/
theorem isLeast_length_of_eval_eq_tribes (w s : ℕ) :
    IsLeast {m : ℕ | ∃ φ : CNF (Fin (s * w)), φ.length = m ∧ ∀ x, φ.eval x = tribes w s x}
      (w ^ s) := by
  refine ⟨exists_length_eq_pow_eval_eq_tribes w s, ?_⟩
  rintro m ⟨φ, rfl, hφ⟩
  let x (a : Fin s → Fin w) (k : Fin (s * w)) :=
    decide ((finProdFinEquiv.symm k).2 ≠ a (finProdFinEquiv.symm k).1)
  have hbit (a : Fin s → Fin w) (j : Fin s) (i : Fin w) :
      x a (finProdFinEquiv (j, i)) = true ↔ i ≠ a j := by
    simp only [x, Equiv.symm_apply_apply, decide_eq_true_eq]
  have hx (a) : DNF.eval (x a) φ.negate = true := by
    rw [eval_negate, hφ, Bool.not_eq_true', ← Bool.not_eq_true, tribes_eq_true_iff]
    rintro ⟨j, hj⟩
    exact (hbit a j _).mp (hj (a j)) rfl
  have hlen : φ.negate.length = φ.length := List.length_map _
  rw [← hlen, ← show Fintype.card (Fin s → Fin w) = w ^ s by simp]
  refine DNF.card_le_length_of_pairwise_separated x hx ?_
  intro a b hab
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
  refine ⟨fun k => x a k || x b k, ?_, fun k hk => by simp [hk]⟩
  rw [eval_negate, hφ, Bool.not_eq_false', tribes_eq_true_iff]
  refine ⟨j, fun i => ?_⟩
  rw [Bool.or_eq_true, hbit, hbit]
  exact or_iff_not_imp_left.mpr fun h => (not_not.mp h).symm ▸ hj

end Cslib.Logic.PL.CNF
