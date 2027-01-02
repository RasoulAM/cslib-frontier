/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ErasureDistance
public import CslibFrontier.Init
public import CslibFrontier.Probability.BinaryKL
public import CslibFrontier.Probability.Coding.Concatenation
public import CslibFrontier.Probability.Coding.ErasureChannel
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Probability.Coding.ErasureConverse
import CslibFrontier.Probability.Coding.ErasureConverseExponent
import CslibFrontier.Probability.PMF.ToReal

/-!
# The large-erasure event in the erasure-channel converse

The number of erased coordinates has the binomial law. Its lower-tail
Chernoff estimate bounds the complement of the event that the erasure
count reaches a fixed fraction of the block length. Combined with the
counting bound, this gives the finite and exponential lower bounds on
the decoding error probability in [Roth2006], Problem 4.32(4–5).
-/

public section

namespace Cslib.Code

open Finset Real
open scoped unitInterval
open Cslib.Probability (erasureChannel binaryKL sum_filter_le_choose_mul_pow_le_exp_binaryKL)
open Cslib.Probability.PMF (pi)

open Classical in
/-- Erasing at least `θ n` positions has probability at least
`1 - exp (-n D(θ ∥ p))` when `θ ≤ p`, where `p = 1 - η` is the erasure
probability. This supplies the probability factor in Roth's erasure
converse [Roth2006], Problem 4.32(4), p. 135. -/
theorem one_sub_exp_binaryKL_le_erasureChannel_toOuterMeasure_erasureCount_ge
    {ι A : Type*} [Fintype ι] [Finite A] (η : I) (x : ι → A)
    {θ : ℝ} (hθp : θ ≤ 1 - η.val) :
    1 - exp (-((Fintype.card ι : ℝ) * binaryKL θ (1 - η.val))) ≤
      ((pi (erasureChannel η ∘ x)).toOuterMeasure
        {y | θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ)}).toReal := by
  classical
  by_cases h : 0 < η.val ∧ 0 ≤ θ
  swap
  · -- The event is certain: the threshold is negative or every symbol is erased.
    obtain ⟨S, hS, hsub⟩ : ∃ S : Finset ι, (1 - η.val) ^ S.card = 1 ∧
        ∀ y : ι → Option A, (∀ i ∈ S, y i = none) →
          θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ) := by
      rcases not_and_or.mp h with hη | hθ
      · have hη0 : η.val = 0 := le_antisymm (not_lt.mp hη) η.property.1
        refine ⟨univ, by simp [hη0], fun y hy => ?_⟩
        rw [show erasedCoordinates y = univ from
          eq_univ_of_forall fun i => (mem_erasedCoordinates y i).mpr (hy i (mem_univ i)), card_univ]
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by simpa [hη0] using hθp)
      · exact ⟨∅, by simp, fun y _ => (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hθ).le
          (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)⟩
    have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono
      (pi (erasureChannel η ∘ x)) (s := {y | ∀ i ∈ S, y i = none})
      (t := {y | θ * Fintype.card ι ≤ ((erasedCoordinates y).card : ℝ)}) hsub
    rw [erasureChannel_toOuterMeasure_all_erased, hS] at hmono
    exact (sub_le_self _ (exp_pos _).le).trans hmono
  obtain ⟨hη, hθ⟩ := h
  let n := Fintype.card ι
  let W (k : ℕ) : ℝ := (n.choose k : ℝ) * (1 - η.val) ^ k * η.val ^ (n - k)
  let Q (k : ℕ) := θ * (n : ℝ) ≤ (k : ℝ)
  have hcount := erasureChannel_toOuterMeasure_erasureCount η x Q
  change _ ≤ ((pi (erasureChannel η ∘ x)).toOuterMeasure {y | Q (erasedCoordinates y).card}).toReal
  rw [hcount]
  change 1 - exp (-((n : ℝ) * binaryKL θ (1 - η.val))) ≤ ∑ k ∈ range (n + 1) with Q k, W k
  have htotal : ∑ k ∈ range (n + 1), W k = 1 := by
    simpa only [W, sub_sub_cancel] using Cslib.sum_choose_mul_pow_eq_one n (1 - η.val)
  have hsplit := (sum_filter_add_sum_filter_not (range (n + 1)) Q W).trans htotal
  have htail : ∑ k ∈ range (n + 1) with ((k : ℕ) : ℝ) ≤ θ * n, W k ≤
      exp (-((n : ℝ) * binaryKL θ (1 - η.val))) := by
    simpa only [W, sub_sub_cancel] using
      (sum_filter_le_choose_mul_pow_le_exp_binaryKL (n := n) hθ hθp (sub_lt_self _ hη))
  have hsmall : ∑ k ∈ range (n + 1) with ¬Q k, W k ≤
      exp (-((n : ℝ) * binaryKL θ (1 - η.val))) := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => ?_)).trans htail
    · intro k hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1, (not_le.mp (mem_filter.mp hk).2).le⟩
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr η.property.2) _))
        (pow_nonneg η.property.1 _)
  linarith

open Classical in
/-- For every threshold below the erasure probability, some codeword has
decoding error at least the two-factor bound of Roth's Problem 4.32(4)
[Roth2006], p. 135. The alphabet has size `q` and the code size is `q^(nR)`. -/
theorem exists_erasureChannel_memorylessError_ge
    {ι A : Type*} [Fintype ι] [Fintype A]
    (η : I) (C : Finset (ι → A))
    (D : (ι → Option A) → Option (ι → A)) {R θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (1 - η.val))
    (hC : (C.card : ℝ) = exp ((Fintype.card ι : ℝ) * R * log (Fintype.card A))) :
    ∃ x ∈ C,
      (1 - exp ((Fintype.card ι : ℝ) * (1 - θ - R) * log (Fintype.card A))) *
        (1 - exp (-(Fintype.card ι : ℝ) * binaryKL θ (1 - η.val))) ≤
          memorylessError (erasureChannel η) x D (some x) := by
  have hCne : C.Nonempty := card_pos.mp (by exact_mod_cast (hC.symm ▸ exp_pos _))
  by_cases hq : 1 < (Fintype.card A : ℝ)
  swap
  · obtain ⟨x, hx⟩ := hCne
    have hlog : log (Fintype.card A : ℝ) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast not_lt.mp hq) with h | h <;>
        simp [h]
    refine ⟨x, hx, ?_⟩
    rw [hlog, mul_zero, exp_zero, sub_self, zero_mul]
    exact ENNReal.toReal_nonneg
  let n := Fintype.card ι
  let q : ℝ := Fintype.card A
  have hq0 : 0 < q := zero_lt_one.trans hq
  let : Nonempty A := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hq0)
  have hratio : q ^ ((n : ℝ) * (1 - θ)) / C.card =
      exp ((n : ℝ) * (1 - θ - R) * log q) := by
    rw [Real.rpow_def_of_pos hq0, hC, ← exp_sub]
    congr 1
    change log q * ((n : ℝ) * (1 - θ)) - n * R * log q = _
    ring
  have hθ1 : θ ≤ 1 := hθ.2.trans (sub_le_self _ η.property.1)
  obtain ⟨x, hxC, hx⟩ := exists_mul_erasureTail_real_le_channel_joint_decode_ne η C hCne θ D
  change (1 - q ^ ((n : ℝ) * (1 - θ)) / C.card) * _ ≤ _ at hx
  rw [hratio] at hx
  refine ⟨x, hxC, ?_⟩
  let B := 1 - exp ((n : ℝ) * (1 - θ - R) * log q)
  let T := 1 - exp (-(n : ℝ) * binaryKL θ (1 - η.val))
  change B * T ≤ _
  have hK : 0 ≤ binaryKL θ (1 - η.val) :=
    Cslib.Probability.binaryKL_nonneg ⟨hθ.1, hθ1⟩
      ⟨sub_nonneg.mpr η.property.2, sub_le_self _ η.property.1⟩
  have hT : 0 ≤ T := sub_nonneg.mpr
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hK))
  by_cases hB : 0 ≤ B
  · have htail := one_sub_exp_binaryKL_le_erasureChannel_toOuterMeasure_erasureCount_ge
      η x hθ.2
    rw [← neg_mul] at htail
    exact ((mul_le_mul_of_nonneg_left htail hB).trans hx).trans
      (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun _ h => h.2)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hB) hT).trans ENNReal.toReal_nonneg

open Classical in
/-- For a rate strictly above the capacity of the memoryless q-ary erasure
channel, some codeword has decoding error strictly greater than
`1 - 2 exp (-n D(θ ∥ p))` at the balancing threshold in Roth's
Problem 4.32(5) [Roth2006], p. 135. -/
theorem exists_erasureChannel_memorylessError_gt
    {ι A : Type*} [Fintype ι] [Fintype A]
    (η : I) (hη : 0 < η.val) (C : Finset (ι → A))
    (D : (ι → Option A) → Option (ι → A)) {R : ℝ}
    (hq : 1 < (Fintype.card A : ℝ)) (hR : R ∈ Set.Ioc η.val 1)
    (hC : (C.card : ℝ) = exp ((Fintype.card ι : ℝ) * R * log (Fintype.card A))) :
    ∃ θ ∈ Set.Ioo (1 - R) (1 - η.val),
      θ - binaryKL θ (1 - η.val) / log (Fintype.card A) = 1 - R ∧
      ∃ x ∈ C, 1 - 2 * exp (-(Fintype.card ι : ℝ) * binaryKL θ (1 - η.val)) <
        memorylessError (erasureChannel η) x D (some x) := by
  have hp : 1 - η.val ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (hR.1.trans_le hR.2), sub_lt_self _ hη⟩
  obtain ⟨θ, ⟨hθ, hθeq⟩, _⟩ :=
    existsUnique_erasureConverse_threshold hq hp (by simpa only [sub_sub_cancel] using hR)
  obtain ⟨x, hxC, hx⟩ := exists_erasureChannel_memorylessError_ge η C D
    ⟨(sub_nonneg.mpr hR.2).trans hθ.1.le, hθ.2.le⟩ hC
  exact ⟨θ, hθ, hθeq, x, hxC, erasureConverse_exponential_bound_at_threshold hq _ hθeq hx⟩

end Cslib.Code
