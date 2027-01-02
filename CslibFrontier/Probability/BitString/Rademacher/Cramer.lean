/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BinaryKL
public import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Exact Cramér–Chernoff upper tail for fair Rademacher sums

Derives the sharp binary-KL upper tail
`ℙ(∑ i, signVal (ε i) ≥ |ι| * x) ≤ exp (-|ι| * binaryKL ((1 + x) / 2) (1 / 2))`
for any finite index type `ι` and `x ∈ [0, 1]`, directly from the binomial upper tail
`Cslib.Probability.sum_filter_le_choose_mul_pow_le_exp_binaryKL'`.

## Main results

* `Cslib.BitString.expect_sum_signVal_ge_le`: exact Cramér–Chernoff upper tail for a fair
  Rademacher sum over a finite type.
-/

public section

namespace Cslib.BitString

open Cslib.Probability Finset Real
open scoped BigOperators

/-- **Exact Cramér–Chernoff upper tail for a fair Rademacher sum:** for any finite type `ι` and
`x ∈ [0, 1]`,
`ℙ(∑ i : ι, signVal (ε i) ≥ |ι| * x) ≤ exp (-|ι| * binaryKL ((1 + x) / 2) (1 / 2))`. -/
theorem expect_sum_signVal_ge_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (𝔼 ε : ι → Bool,
      if (Fintype.card ι : ℝ) * x ≤ ∑ i : ι, signVal (ε i) then (1 : ℝ) else 0) ≤
      exp (-((Fintype.card ι : ℝ) * binaryKL ((1 + x) / 2) (1 / 2))) := by
  set n : ℕ := Fintype.card ι
  set θ : ℝ := (1 + x) / 2 with hθ_def
  have hsum_eq (ε : ι → Bool) :
      ∑ i : ι, signVal (ε i) = 2 * ((univ.filter fun i => ε i = false).card : ℝ) - n := by
    have h1 := sum_signVal_mul_signVal_eq_two_mul_card_sub ε (fun _ => false)
    simpa [n, signVal_false, mul_one] using h1
  let e : (ι → Bool) ≃ Finset ι :=
    { toFun := fun ε => univ.filter fun i => ε i = false
      invFun := fun S i => decide (i ∉ S)
      left_inv := fun ε => by
        funext i
        cases h : ε i <;> simp [h]
      right_inv := fun S => by
        ext i
        by_cases hi : i ∈ S <;> simp [hi] }
  have hiff (ε : ι → Bool) :
      (n : ℝ) * x ≤ ∑ i : ι, signVal (ε i) ↔ θ * (n : ℝ) ≤ ((e ε).card : ℝ) := by
    rw [hsum_eq]
    dsimp [e, θ]
    constructor <;> intro h <;> linarith
  have hrew : (𝔼 ε : ι → Bool,
        if (n : ℝ) * x ≤ ∑ i : ι, signVal (ε i) then (1 : ℝ) else 0) =
      ∑ k ∈ range (n + 1) with θ * (n : ℝ) ≤ ((k : ℕ) : ℝ),
        (n.choose k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (n - k) := by
    simp_rw [hiff]
    rw [Fintype.expect_equiv e (fun ε => if θ * (n : ℝ) ≤ ((e ε).card : ℝ) then (1 : ℝ) else 0)
      (fun S => if θ * (n : ℝ) ≤ (S.card : ℝ) then (1 : ℝ) else 0) (fun _ => rfl),
      Fintype.expect_eq_sum_div_card, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat]
    have hpart : (∑ S : Finset ι, if θ * (n : ℝ) ≤ (S.card : ℝ) then (1 : ℝ) else 0) =
        ∑ k ∈ range (n + 1) with θ * (n : ℝ) ≤ ((k : ℕ) : ℝ), (n.choose k : ℝ) := by
      have hfib := sum_fiberwise_of_maps_to (s := (univ : Finset (Finset ι)))
        (t := range (n + 1)) (g := Finset.card)
        (f := fun S : Finset ι => if θ * (n : ℝ) ≤ (S.card : ℝ) then (1 : ℝ) else 0)
        fun S _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ S))
      rw [← hfib, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      have hcard : (univ.filter fun S : Finset ι => S.card = k).card = n.choose k := by
        have heq : (univ.filter fun S : Finset ι => S.card = k) = powersetCard k univ := by
          ext S
          simp [mem_powersetCard]
        rw [heq, card_powersetCard, card_univ]
      by_cases hk : θ * (n : ℝ) ≤ (k : ℝ)
      · rw [ite_eq_left hk]
        calc (∑ S ∈ (univ : Finset (Finset ι)) with S.card = k,
              if θ * (n : ℝ) ≤ (S.card : ℝ) then (1 : ℝ) else 0)
            = ∑ _S ∈ (univ : Finset (Finset ι)) with _S.card = k, (1 : ℝ) :=
              sum_congr rfl fun S hS => by rw [ite_eq_left (by rwa [(mem_filter.mp hS).2])]
          _ = (n.choose k : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hcard]
      · rw [ite_eq_right hk]
        exact sum_eq_zero fun S hS => by rw [ite_eq_right (by rwa [(mem_filter.mp hS).2])]
    rw [hpart, sum_div]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hkn, one_div, inv_pow, div_eq_mul_inv]
  rw [hrew]
  exact sum_filter_le_choose_mul_pow_le_exp_binaryKL' (n := n) (θ := θ) (p := 1 / 2)
    (by norm_num) (by linarith [hθ_def]) (by linarith [hθ_def])

end Cslib.BitString
