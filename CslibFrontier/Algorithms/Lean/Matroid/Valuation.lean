/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Combinatorics.Matroid.Basic
import CslibFrontier.Foundations.Combinatorics.Matroid.Exchange

/-!
# Valuations on matroid bases

The greedy algorithm optimizes sums of element weights. A valuation allows a basis to
have a score that depends on interactions among its elements. The exchange inequality
still guarantees that two maximizing bases can trade elements without losing value.

We use the maximization convention of [Murota2003], §2.4.2, p. 72, (VM) and (2.75).
The underlying matroid supplies the nonempty base family. Scores off that family are
ignored, taking the role of minus infinity. Negate costs to use a min-plus convention.
-/

public section

namespace Cslib.Algorithms.Lean.Matroid

open Finset

variable {E Γ : Type*} [DecidableEq E] [AddCommGroup Γ] [LinearOrder Γ]
  {M : Matroid E} {v : Finset E → Γ}

/-- Murota's (VM) on the bases of a given finite matroid. For each specified element
of the first difference some symmetric exchange preserves or increases the joint score. -/
structure IsBasisValuation (M : Matroid E) (v : Finset E → Γ) : Prop where
  /-- The ground set is finite, so every basis is represented by a finset. -/
  finite : M.Finite
  /-- Exchanging a specified element need not decrease the combined value. -/
  exchange : ∀ ⦃A B : Finset E⦄, M.IsBase A → M.IsBase B → ∀ ⦃i⦄, i ∈ A → i ∉ B →
    ∃ j ∈ B, j ∉ A ∧ M.IsBase (insert j (A.erase i) : Finset E) ∧
      M.IsBase (insert i (B.erase j) : Finset E) ∧
      v A + v B ≤ v (insert j (A.erase i)) + v (insert i (B.erase j))

omit [LinearOrder Γ] in
private theorem exchange_sum (w : E → Γ) {A B : Finset E} {i j : E}
    (hi : i ∈ A) (hiB : i ∉ B) (hj : j ∈ B) (hjA : j ∉ A) :
    (∑ x ∈ A, w x) + (∑ x ∈ B, w x) =
      (∑ x ∈ insert j (A.erase i), w x) + ∑ x ∈ insert i (B.erase j), w x := by
  rw [sum_insert (show j ∉ A.erase i from mt mem_of_mem_erase hjA),
    sum_insert (show i ∉ B.erase j from mt mem_of_mem_erase hiB)]
  conv => lhs; rw [← add_sum_erase A w hi, ← add_sum_erase B w hj]
  ac_rfl

/-- Ordinary additive basis weights are valuations. A symmetric exchange preserves
the combined weight because the same elements occur with the same multiplicities. -/
theorem isBasisValuation_sum (M : Matroid E) [M.Finite] (w : E → Γ) :
    IsBasisValuation M (fun A => ∑ x ∈ A, w x) := by
  refine ⟨inferInstance, ?_⟩
  intro A B hA hB i hi hiB
  obtain ⟨j, hj, hjA, hb, ha⟩ :=
    Cslib.ForMathlib.Matroid.exists_symm_exchange hB hA hi hiB
  refine ⟨j, hj, hjA, ?_, ?_, ?_⟩
  · simpa only [coe_insert, coe_erase] using ha
  · simpa only [coe_insert, coe_erase] using hb
  exact (exchange_sum w hi hiB hj hjA).le

variable [IsOrderedAddMonoid Γ]

/-- Deducting a price per element preserves the valuation axiom, as in (2.76)
of [Murota2003]. The same exchange partner works for every price vector. -/
theorem IsBasisValuation.sub_sum (hv : IsBasisValuation M v) (p : E → Γ) :
    IsBasisValuation M (fun A => v A - ∑ x ∈ A, p x) := by
  refine ⟨hv.finite, ?_⟩
  intro A B hA hB i hi hiB
  obtain ⟨j, hj, hjA, hx, hy, h⟩ := hv.exchange hA hB hi hiB
  refine ⟨j, hj, hjA, hx, hy, ?_⟩
  rw [sub_add_sub_comm, sub_add_sub_comm, exchange_sum p hi hiB hj hjA]
  exact sub_le_sub h le_rfl

/-- Two maximizing bases admit a symmetric exchange preserving both optimal scores.
This is the exchange step in the discussion after (2.75) of [Murota2003]. -/
theorem IsBasisValuation.exchange_maximizers (hv : IsBasisValuation M v)
    {A B : Finset E} (hA : M.IsBase A) (hB : M.IsBase B)
    (ha : ∀ X : Finset E, M.IsBase X → v X ≤ v A)
    (hb : ∀ X : Finset E, M.IsBase X → v X ≤ v B) {i : E} (hi : i ∈ A) (hiB : i ∉ B) :
    ∃ j ∈ B, j ∉ A ∧ M.IsBase (insert j (A.erase i) : Finset E) ∧
      M.IsBase (insert i (B.erase j) : Finset E) ∧
      v (insert j (A.erase i)) = v A ∧ v (insert i (B.erase j)) = v B := by
  obtain ⟨j, hj, hjA, hx, hy, h⟩ := hv.exchange hA hB hi hiB
  have hx' := ha _ hx
  have hy' := hb _ hy
  exact ⟨j, hj, hjA, hx, hy,
    hx'.eq_of_not_lt fun hlt => h.not_gt (add_lt_add_of_lt_of_le hlt hy'),
    hy'.eq_of_not_lt fun hlt => h.not_gt (add_lt_add_of_le_of_lt hx' hlt)⟩

end Cslib.Algorithms.Lean.Matroid
