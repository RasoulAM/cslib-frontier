/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.Multirate

/-!
# Polyphase decimation and interpolation

Splitting the taps by residue lets each branch run at the output sampling rate. We require
summability only of the convolution series at retained samples, since regrouping divergent
sums by residue need not preserve the totalized sum.

For interpolation each output selects just one phase. Its series is a reindexing of the
corresponding low-rate convolution, including for the zero convention on nonsummable sums.
Interleaving the filtered phases therefore gives every output without filtering inserted zeros.

See [Oppenheim and Schafer, third edition][OppenheimSchafer2026], §4.7.3, (4.105)–(4.107)
on p. 197, §4.7.4, (4.109) and Figure 4.40 on pp. 199–200, and §4.7.5, Figures 4.41–4.43
on pp. 200–201.
-/

public section

open scoped DiscreteConvolution

namespace Cslib.DiscreteTime

/-- Phase `k` keeps the samples with index congruent to `k` modulo `M`. -/
@[expose] def polyphase (M : ℕ) (h : ℤ → ℂ) (k : Fin M) (q : ℤ) : ℂ := h (q * M + k.val)

variable (M : ℕ) [NeZero M]

/-- Interleaving the phases recovers every sample, including those at negative indices. -/
theorem polyphase_reconstruct (h : ℤ → ℂ) (n : ℤ) :
    polyphase M h ((Int.divModEquiv M) n).2 ((Int.divModEquiv M) n).1 = h n :=
  congrArg h ((Int.divModEquiv M).symm_apply_apply n)

/-- A summable signal sums to the sum of its phase sums. -/
theorem tsum_polyphase {h : ℤ → ℂ} (hh : Summable h) :
    ∑' n, h n = ∑ k : Fin M, ∑' q, polyphase M h k q := by
  let e := (Equiv.prodComm (Fin M) ℤ).trans (Int.divModEquiv M).symm
  have hs : Summable (fun p => h (e p)) := e.summable_iff.mpr hh
  rw [← e.tsum_eq h, hs.tsum_prod, tsum_fintype]
  rfl

/-- Filter then decimate by summing low-rate filters on delayed input branches. -/
theorem decimate_convolution_polyphase (h x : ℤ → ℂ)
    (hs : ∀ n : ℤ, Summable fun j => h j * x (M * n - j)) :
    decimate M (h ⋆ᵣ₊ x) = ∑ k : Fin M,
      polyphase M h k ⋆ᵣ₊ decimate M (fun n => x (n - k.val)) := by
  funext n
  rw [decimate, convolution_apply, tsum_polyphase M (hs n), Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [convolution_apply]
  apply tsum_congr
  intro q
  simp only [polyphase, decimate, mul_sub, mul_comm q (M : ℤ), sub_add_eq_sub_sub]

omit [NeZero M] in
/-- Each phase of the interpolated signal is the corresponding low-rate filter output. -/
theorem polyphase_interpolate (h x : ℤ → ℂ) (k : Fin M) :
    polyphase M (h ⋆ᵣ₊ expand M x) k = polyphase M h k ⋆ᵣ₊ x := by
  have he (v : ℤ → ℂ) : polyphase M v k = decimate M (fun n => v (n + k.val)) := by
    funext q
    rw [polyphase, decimate, mul_comm q]
  rw [he, he, DiscreteConvolution.addRingConvolution_comm h,
    DiscreteConvolution.addRingConvolution_comm _ x,
    ← decimate_expand_convolution (Nat.ne_zero_of_lt k.isLt)]
  funext q
  simp only [decimate, convolution_apply, add_sub_right_comm]

/-- Delaying each expanded phase by its residue and adding recovers the signal (4.106). -/
theorem interleave_sum (h : ℤ → ℂ) (n : ℤ) :
    ∑ k : Fin M, expand M (polyphase M h k) (n - k.val) = h n := by
  obtain ⟨⟨q, r⟩, rfl⟩ := (Int.divModEquiv M).symm.surjective n
  rw [Finset.sum_eq_single r]
  · rw [Int.divModEquiv_symm_apply, add_sub_cancel_right, mul_comm q,
      expand_mul (NeZero.ne M), polyphase, mul_comm q]
  · intro k _ hne
    have hn : ¬ (M : ℤ) ∣ (Int.divModEquiv M).symm (q, r) - k.val := by
      rintro ⟨j, hj⟩
      have he : (Int.divModEquiv M).symm (q, r) = (Int.divModEquiv M).symm (j, k) := by
        rw [sub_eq_iff_eq_add.mp hj, Int.divModEquiv_symm_apply M (j, k), mul_comm j]
      exact hne (congrArg Prod.snd ((Int.divModEquiv M).symm.injective he)).symm
    exact ite_eq_right hn
  · simp

/-- Filter before expanding and interleave the results, as in Figure 4.43. -/
theorem interpolation_sum (h x : ℤ → ℂ) (n : ℤ) :
    (h ⋆ᵣ₊ expand M x) n =
      ∑ k : Fin M, expand M (polyphase M h k ⋆ᵣ₊ x) (n - k.val) := by
  simp_rw [← polyphase_interpolate M h x]
  exact (interleave_sum M _ n).symm

end Cslib.DiscreteTime
