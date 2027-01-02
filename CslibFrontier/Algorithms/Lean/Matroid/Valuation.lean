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
A basis is optimal exactly when no feasible single exchange improves its score.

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

/-- A better basis gives an improving single exchange using only elements on which
the two bases disagree. Keep the candidate fixed and move the comparison basis
closer whenever the proposed exchange does not improve the candidate. This specializes
[Murota2003], Proposition 6.23, (6.50), pp. 146–147, to negative basis scores. -/
theorem IsBasisValuation.exists_improving_exchange (hv : IsBasisValuation M v)
    {A B : Finset E} (hA : M.IsBase A) (hB : M.IsBase B) (hlt : v A < v B) :
    ∃ i ∈ A, i ∉ B ∧ ∃ j ∈ B, j ∉ A ∧ M.IsBase (insert j (A.erase i) : Finset E) ∧
      v A < v (insert j (A.erase i)) := by
  have hn : ¬ A ⊆ B := fun h =>
    hlt.ne (congrArg v (coe_inj.mp (hA.eq_of_subset_isBase hB (coe_subset.mpr h))))
  obtain ⟨i, hi, hiB⟩ := Finset.not_subset.mp hn
  obtain ⟨j, hj, hjA, hx, hy, h⟩ := hv.exchange hA hB hi hiB
  by_cases hgain : v A < v (insert j (A.erase i))
  · exact ⟨i, hi, hiB, j, hj, hjA, hx, hgain⟩
  have hbetter : v A < v (insert i (B.erase j)) := by
    apply hlt.trans_le
    exact le_of_not_gt fun hlt' => h.not_gt (add_lt_add_of_le_of_lt (le_of_not_gt hgain) hlt')
  obtain ⟨k, hk, hkB, l, hl, hlA, hz, hg⟩ := hv.exists_improving_exchange hA hy hbetter
  refine ⟨k, hk, fun hkb => hkB (mem_insert_of_mem (mem_erase.mpr ⟨?_, hkb⟩)),
    l, ?_, hlA, hz, hg⟩
  · exact ne_of_mem_of_not_mem hk hjA
  · exact mem_of_mem_erase ((mem_insert.mp hl).resolve_left (ne_of_mem_of_not_mem hi hlA).symm)
termination_by (B \ A).card
decreasing_by
  have he : insert i (B.erase j) \ A = (B \ A).erase j := by
    rw [← erase_sdiff_comm]
    ext x
    by_cases hxi : x = i
    · simp [hxi, hi]
    · simp [hxi]
  rw [he]
  exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨hj, hjA⟩)

/-- A basis maximizes a valuation exactly when no feasible single exchange improves it.
This is the basis case of [Murota2003], Theorem 6.26(1), (6.56), p. 148, with the
objective negated. Infeasible moves are omitted and a move to itself changes nothing. -/
theorem IsBasisValuation.optimal_iff_no_improving_exchange (hv : IsBasisValuation M v)
    {A : Finset E} (hA : M.IsBase A) :
    (∀ B : Finset E, M.IsBase B → v B ≤ v A) ↔
      ∀ i ∈ A, ∀ j ∉ A, M.IsBase (insert j (A.erase i) : Finset E) →
        v (insert j (A.erase i)) ≤ v A := by
  refine ⟨fun h _ _ _ _ hX => h _ hX, fun h B hB => le_of_not_gt fun hlt => ?_⟩
  obtain ⟨i, hi, _, j, _, hj, hx, hg⟩ := hv.exists_improving_exchange hA hB hlt
  exact hg.not_ge (h i hi j hj hx)

end Cslib.Algorithms.Lean.Matroid
