/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels, Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels, Uladzislau Artsemyeu
-/

module
-- upstream: candidate (Mathlib, Mathlib.Algebra.Order.BigOperators.Group.Finset)

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A frequent member of a family of large sets

If every set of a nonempty finite family has at least `b ≠ 0` elements, all inside `A`, then
some element of `A` lies in at least a `b / #A` fraction of the sets. Greedy restriction
arguments use this to choose the variable or literal to fix next.

## Main results

* `Cslib.ForMathlib.Finset.exists_mul_card_le_mul_card_filter_mem`: the division-free form
  `b * #M ≤ #A * #{i ∈ M | x ∈ f i}`.
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset

/-- **A frequent member.** If each set `f i` with `i ∈ M` has at least `b ≠ 0` elements and lies
in `A`, then some `x ∈ A` belongs to at least a `b / #A` fraction of these sets. -/
theorem exists_mul_card_le_mul_card_filter_mem {ι α : Type*} [DecidableEq α] {A : Finset α}
    {M : Finset ι} {f : ι → Finset α} {b : ℕ} (hM : M.Nonempty)
    (h : ∀ i ∈ M, b ≤ #(f i) ∧ f i ⊆ A) (hb : b ≠ 0) :
    ∃ x ∈ A, b * #M ≤ #A * #{i ∈ M | x ∈ f i} := by
  obtain ⟨i₀, hi₀⟩ := hM
  refine exists_le_of_sum_le
    ((card_pos.1 ((Nat.pos_of_ne_zero hb).trans_le (h i₀ hi₀).1)).mono (h i₀ hi₀).2) ?_
  simp only [sum_const, smul_eq_mul, ← mul_sum, card_filter, Nat.mul_comm b]
  rw [sum_comm]
  exact Nat.mul_le_mul_left _ <| smul_eq_mul (a := #M) (b := b) ▸
    card_nsmul_le_sum M _ b fun i hi => by
      simpa only [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (h i hi).2] using (h i hi).1

end Cslib.ForMathlib.Finset
