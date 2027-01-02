/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.StubBoundary
import CslibFrontier.GameTheory.Debate.SAT.StubCoefficients
import Mathlib.Data.Nat.Choose.Cast
import CslibFrontier.GameTheory.Debate.SAT.SingletonSum
import CslibFrontier.GameTheory.Debate.SAT.BoundaryEntropy

/-!
# Boundary estimates for small and large sets

Only odd sizes occur. The two terms in the exact singleton count admit a common
binomial bound, so one series suffices for (E2) in [HeckettCostaWaldchen2026, p. 31].

For (E3) we sum the large-set bounds through twice the cutoff, including equality at
one percent and obtaining the stronger budget `1/100000`.

## Main results

* `small_boundary_expectation`
* `large_boundary_expectation`
* `odd_of_stubBoundary_singleton`

## References

* [HeckettCostaWaldchen2026, A.1, (E2) and (E3), p. 31 and A.3 to A.4, pp. 33 to 34]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

/-- A singleton boundary requires an odd number of rows, even for multigraphs. -/
theorem odd_of_stubBoundary_singleton {σ : Equiv.Perm (Fin N × Fin 3)} {C : Finset (Fin N)}
    (h : #(stubBoundary σ C) = 1) : Odd #C := by
  have hc : 0 < #{T ∈ powersetCard (3 * #C) (univ : Finset (Fin N × Fin 3)) |
      #(oddStubs T) = 1} := by
    refine card_pos.mpr ⟨(C ×ˢ univ).image σ, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, ?_⟩, h⟩⟩
    rw [card_image_of_injective _ σ.injective, card_product, card_univ, Fintype.card_fin,
      mul_comm]
  rw [card_oddStubs_eq] at hc
  split_ifs at hc with he
  · rw [Nat.odd_iff]
    omega
  · exact (lt_irrefl _ hc).elim

private theorem occupancy (hn : 0 < N) (t : ℕ) :
    #{T ∈ powersetCard (3 * (2 * t + 1)) (univ : Finset (Fin N × Fin 3)) |
      #(oddStubs T) = 1} ≤ N.choose (3 * t + 1) * 27 ^ t * (9 * N) := by
  rw [show 3 * (2 * t + 1) = 2 * (3 * t + 1) + 1 by omega, card_oddStubs_singleton]
  have h : N.choose (3 * t + 1) = (N - 1).choose (3 * t) + (N - 1).choose (3 * t + 1) := by
    simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hn] using
      Nat.choose_succ_succ (N - 1) (3 * t)
  rw [h, pow_add, pow_mul]
  rw [show (3 : ℕ)^3 = 27 by decide]
  exact Nat.le.intro (k := 8 * N * 27 ^ t * (N - 1).choose (3 * t)) (by ring)

private abbrev Deal (N : ℕ) := Equiv.Perm (Fin N × Fin 3)

private def small (σ : Deal N) : Finset (Finset (Fin N)) :=
  {C | 3 ≤ #C ∧ #C ≤ 7 * N / 80 ∧ #(stubBoundary σ C) = 1}

private def index (C : Finset (Fin N)) := #C / 2

private theorem size {σ : Deal N} {C : Finset (Fin N)} (h : C ∈ small σ) :
    #C = 2 * index C + 1 := by
  obtain ⟨hl, _, hs⟩ := (mem_filter.mp h).2
  have ho := Nat.odd_iff.mp (odd_of_stubBoundary_singleton hs)
  unfold index
  omega

private theorem fibre (hn : 2000 ≤ N) (i : ℕ) (hi : 2 * i + 1 ≤ 7 * N / 80) :
    (∑ σ : Deal N, (#{C ∈ small σ | index C = i} : ℚ)) / (3 * N).factorial ≤
      singletonMajorant N i := by
  let k := 2 * i + 1
  have hk : 3 * k ≤ 3 * N := by unfold k; omega
  have hc (σ : Deal N) : {C ∈ small σ | index C = i} ⊆
      {C ∈ powersetCard k (univ : Finset (Fin N)) | #(stubBoundary σ C) = 1} := by
    intro C h
    obtain ⟨hm, he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [size hm, he]⟩,
      (mem_filter.mp hm).2.2.2⟩
  refine (div_le_div_of_nonneg_right
    (sum_le_sum fun σ _ => Nat.cast_le.mpr (card_le_card (hc σ))) (by positivity)).trans ?_
  rw [← Nat.cast_sum, stubBoundary_firstMoment N k (fun U => #U = 1), singletonMajorant,
    Nat.cast_choose ℚ hk, div_div_eq_mul_div]
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (occupancy (N := N) (by omega) i))))) (by positivity)) ?_
  push_cast
  exact le_of_eq (by unfold k; ring)

/-- The expected number of singleton boundaries for sizes from three through
the cutoff is strictly below 0.0168. -/
theorem small_boundary_expectation (hn : 2000 ≤ N) :
    (∑ σ : Equiv.Perm (Fin N × Fin 3),
      (#{C : Finset (Fin N) | 3 ≤ #C ∧ #C ≤ 7 * N / 80 ∧ #(stubBoundary σ C) = 1} : ℚ)) /
        (3 * N).factorial < 21 / 1250 := by
  have hc (σ : Deal N) : #(small σ) =
      ∑ i ∈ Ico 1 ((7 * N / 80 + 1) / 2), #{C ∈ small σ | index C = i} := by
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
    intro C hm
    have hu := (mem_filter.mp hm).2
    have he := size hm
    rw [mem_Ico]
    omega
  change (∑ σ : Deal N, (#(small σ) : ℚ)) / _ < _
  simp_rw [hc, Nat.cast_sum]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  refine lt_of_le_of_lt (sum_le_sum fun i hi => ?_) (singletonMajorant_sum hn)
  rw [← div_eq_mul_inv]
  exact fibre hn i (by have := mem_Ico.mp hi; omega)


private theorem budget_large (hn : 2000 ≤ N) :
    (7 / 20 : ℚ) * (N * (991 / 1000 : ℚ)^N) ≤ 1 / 100000 := by
  induction N, hn using Nat.le_induction with
  | base =>
    have h : (991 / 1000 : ℚ) ^ 2000 ≤ 1 / 70000000 := by
      rw [div_pow]
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      exact_mod_cast (show 991 ^ 2000 * 70000000 ≤ 1 * 1000 ^ 2000 by decide +kernel)
    push_cast
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num :
      (0 : ℚ) ≤ 2000)) (by norm_num : (0 : ℚ) ≤ 7 / 20)).trans (by norm_num)
  | succ n hn ih =>
    refine le_trans ?_ ih
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [pow_succ, mul_comm _ (991 / 1000 : ℚ), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh : (2000 : ℚ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith

open Classical in
/-- We bound the expectation in (E3) on p. 31 by `1 / 100000`, including equality at
the boundary threshold. The stated bound on p. 31 is `0.0006`. -/
theorem large_boundary_expectation (hn : 2000 ≤ N) :
    let r := 7 * N / 80
    (∑ σ : Equiv.Perm (Fin N × Fin 3),
      (#{C : Finset (Fin N) | #C ∈ Ioc r (2 * r) ∧ #(stubBoundary σ C) ≤ N / 100} : ℚ)) /
        (3 * N).factorial ≤ 1 / 100000 := by
  intro r
  let K := Ioc r (2 * r)
  have hcount (σ : Equiv.Perm (Fin N × Fin 3)) :
      #{C : Finset (Fin N) | #C ∈ K ∧ #(stubBoundary σ C) ≤ N / 100} =
        ∑ k ∈ K, #{C ∈ powersetCard k univ | #(stubBoundary σ C) ≤ N / 100} := by
    let A : Finset (Finset (Fin N)) := {C | #(stubBoundary σ C) ≤ N / 100}
    have h := sum_card_fiberwise_eq_card_filter A K Finset.card
    refine Eq.trans ?_ (h.symm.trans ?_)
    · congr 1
      ext
      simp [A, and_comm]
    apply sum_congr rfl
    intro k _
    congr 1
    ext
    simp [A, and_comm]
  change (∑ σ : Equiv.Perm (Fin N × Fin 3),
    (#{C : Finset (Fin N) | #C ∈ K ∧ #(stubBoundary σ C) ≤ N / 100} : ℚ)) / _ ≤ _
  simp_rw [hcount, Nat.cast_sum]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  refine le_trans (sum_le_sum (g := fun _ => 4 * (991 / 1000 : ℚ)^N) ?_) ?_
  · intro k hk
    rw [← div_eq_mul_inv]
    exact large_boundary_moment (mem_Ioc.mp hk).1 (mem_Ioc.mp hk).2
  · have hcard : #K = r := by simp [K, Nat.card_Ioc, two_mul]
    have hr : (r : ℚ) ≤ 7 * N / 80 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (show r * 80 ≤ 7 * N by unfold r; omega)
    rw [sum_const, nsmul_eq_mul, hcard]
    exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans
      ((le_of_eq (by ring)).trans (budget_large hn))

end

end Cslib.GameTheory.Debate.SAT
