/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.DiscreteTime

/-!
# Polyphase decimation

Splitting the taps by residue lets each branch run at the output sampling rate. We require
summability only of the convolution series at retained samples, since regrouping divergent
sums by residue need not preserve the totalized sum.

See [Oppenheim and Schafer, third edition][OppenheimSchafer2026], §4.7.3, (4.105)–(4.107)
on p. 197 and §4.7.4, (4.109) and Figure 4.40 on pp. 199–200.
-/

public section

open scoped DiscreteConvolution

namespace Cslib.DiscreteTime

/-- Phase `k` keeps the samples with index congruent to `k` modulo `M`. -/
def polyphase (M : ℕ) (h : ℤ → ℂ) (k : Fin M) (q : ℤ) : ℂ := h (q * M + k.val)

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

end Cslib.DiscreteTime
