/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.StubBoundary

/-!
# Counting small odd boundaries by weights

In a column, selecting zero, one, two or three stubs has multiplicity one, three, three
or one. Mark the number selected by `z` and odd occupancy by `y`, as in the display
just before (3) in [HeckettCostaWaldchen2026, Appendix A.2, p. 32].

The coefficient calculation and the large-set bound use the same generating polynomial.

## Main results

* `sum_oddStubs_weight`
* `card_small_oddStubs_le`

## References

* [HeckettCostaWaldchen2026, A.2, (3), p. 32]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

private def columns : Finset (Fin N × Fin 3) ≃ (Fin N → Finset (Fin 3)) where
  toFun T a := {t | (a, t) ∈ T}
  invFun f := {p | p.2 ∈ f p.1}
  left_inv T := by
    ext ⟨a, t⟩
    simp
  right_inv f := by
    funext a
    ext t
    simp

private theorem sum_columns (T : Finset (Fin N × Fin 3)) :
    ∑ a, #(columns T a) = #T := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun a _ => ?_
  refine card_bij (fun t _ => (a, t)) ?_ ?_ ?_
  · simp [columns]
  · exact fun _ _ _ _ h => (Prod.mk.inj h).2
  · rintro ⟨b, t⟩ h
    obtain ⟨hb, rfl⟩ := mem_filter.mp h
    exact ⟨t, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩

variable {R : Type*} [CommSemiring R]

private def weight (z y : R) (s : Finset (Fin 3)) :=
  z ^ #s * y ^ (if #s % 2 = 1 then 1 else 0 : ℕ)

private theorem column_sum (z y : R) :
    ∑ s : Finset (Fin 3), weight z y s = 1 + 3 * z * y + 3 * z ^ 2 + z ^ 3 * y := by
  let f (k : ℕ) := z ^ k * y ^ (if k % 2 = 1 then 1 else 0 : ℕ)
  have h (s : Finset (Fin 3)) (_ : s ∈ univ) : #s ∈ range 4 :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ s))
  rw [← sum_fiberwise_of_maps_to h]
  have e (k : ℕ) : ∑ s ∈ univ.filter (fun s : Finset (Fin 3) => #s = k),
      weight z y s = (3 : ℕ).choose k • f k := by
    have he : univ.filter (fun s : Finset (Fin 3) => #s = k) = powersetCard k univ := by
      ext
      simp
    rw [he]
    refine (sum_congr rfl (g := fun _ => f k) ?_).trans (by simp)
    intro s hs
    change f #s = f k
    rw [(mem_powersetCard.mp hs).2]
  simp only [e]
  norm_num [sum_range_succ, f, Nat.choose, nsmul_eq_mul]
  ring

/-- The joint generating polynomial for subset size and odd column count. -/
theorem sum_oddStubs_weight (N : ℕ) (z y : R) :
    ∑ T : Finset (Fin N × Fin 3), z ^ #T * y ^ #(oddStubs T) =
      (1 + 3 * z * y + 3 * z ^ 2 + z ^ 3 * y) ^ N := by
  have h := Fintype.prod_sum (fun (_ : Fin N) (s : Finset (Fin 3)) => weight z y s)
  simp only [column_sum, prod_const, card_univ, Fintype.card_fin] at h
  rw [h]
  refine Fintype.sum_equiv columns _ _ fun T => ?_
  simp only [weight, prod_mul_distrib, prod_pow_eq_pow_sum, sum_columns, ← card_filter]
  rfl

/-- In (3) on p. 32, a column mark at most one gives a lower bound on each tail weight. -/
theorem card_small_oddStubs_le (N m b : ℕ) {z y : ℝ} (hz : 0 < z) (hy : 0 < y)
    (hy' : y ≤ 1) :
    (#{T ∈ powersetCard m (univ : Finset (Fin N × Fin 3)) | #(oddStubs T) ≤ b} : ℝ) ≤
      (1 + 3 * z * y + 3 * z ^ 2 + z ^ 3 * y) ^ N / (z ^ m * y ^ b) := by
  rw [le_div_iff₀ (by positivity), ← sum_oddStubs_weight, ← nsmul_eq_mul, ← sum_const]
  let A := (powersetCard m (univ : Finset (Fin N × Fin 3))).filter fun T => #(oddStubs T) ≤ b
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ A) (by
    intros
    positivity))
  refine sum_le_sum fun T hT => ?_
  obtain ⟨h, h'⟩ := mem_filter.mp hT
  rw [(mem_powersetCard.mp h).2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy.le hy' h') (by positivity)

end

end Cslib.GameTheory.Debate.SAT
