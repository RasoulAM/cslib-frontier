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
# Multirate filtering

The noble identities move a convolution to the lower sampling rate. Expanding the impulse
response inserts zeros between taps. Only the retained indices contribute, so the identities
hold for bilateral sequences by reindexing alone, including with the zero convention for
nonsummable sums. They do not assert convergence or runtime bounds.

See [Oppenheim and Schafer, third edition][OppenheimSchafer2026], §4.6.2, (4.85), and
§4.7.1, Figures 4.31 and 4.32 (pp. 194–195). We use cycles per sample.
-/

public section

open scoped DiscreteConvolution FourierTransform

namespace Cslib.DiscreteTime

/-- Insert `M - 1` zeros between successive samples, keeping the origin fixed for positive `M`. -/
@[expose] def expand (M : ℕ) (x : ℤ → ℂ) (n : ℤ) : ℂ :=
  if (M : ℤ) ∣ n then x (n / M) else 0

variable {M : ℕ} (hM : M ≠ 0) (h x : ℤ → ℂ)

include hM

/-- Expansion preserves the sample at every retained index. -/
theorem expand_mul (k : ℤ) : expand M x (M * k) = x k := by
  rw [expand, ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ (by omega)]

private theorem tsum_expand_mul (g : ℤ → ℂ) :
    ∑' k, expand M h k * g k = ∑' k : ℤ, h k * g (M * k) := by
  have hi : Function.Injective (fun k : ℤ => (M : ℤ) * k) :=
    mul_right_injective₀ (by exact_mod_cast hM)
  rw [← hi.tsum_eq (f := fun k => expand M h k * g k) (by
    intro k hk
    by_contra hn
    have hd : ¬ (M : ℤ) ∣ k := fun ⟨j, hj⟩ => hn ⟨j, hj.symm⟩
    exact hk (by simp [expand, hd]))]
  simp only [expand_mul hM]

/-- Zero insertion scales frequency by the expansion factor. -/
theorem dtft_expand (f : ℝ) : dtft (expand M x) f = dtft x (M * f) := by
  unfold dtft
  rw [tsum_expand_mul hM]
  apply tsum_congr
  intro k
  push_cast
  rw [mul_comm (M : ℝ), mul_assoc]

/-- The downsampling noble identity (Figure 4.31). -/
theorem decimate_expand_convolution :
    decimate M (expand M h ⋆ᵣ₊ x) = h ⋆ᵣ₊ decimate M x := by
  funext n
  rw [decimate, convolution_apply, tsum_expand_mul hM, convolution_apply]
  simp only [decimate, mul_sub]

/-- The upsampling noble identity (Figure 4.32). -/
theorem expand_convolution :
    expand M (h ⋆ᵣ₊ x) = expand M h ⋆ᵣ₊ expand M x := by
  funext n
  rw [convolution_apply, tsum_expand_mul hM]
  by_cases hn : (M : ℤ) ∣ n
  · obtain ⟨j, rfl⟩ := hn
    rw [expand_mul hM, convolution_apply]
    simp only [← mul_sub, expand_mul hM]
  · have hd (k : ℤ) : ¬ (M : ℤ) ∣ n - M * k :=
      fun hd => hn ((dvd_sub_left (dvd_mul_right _ k)).mp hd)
    simp [expand, hn, hd]

end Cslib.DiscreteTime
