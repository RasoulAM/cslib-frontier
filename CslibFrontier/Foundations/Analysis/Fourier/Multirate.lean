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
§4.7.1, Figures 4.31 and 4.32 (pp. 194–195). Problem 4.38 (p. 251) asks when the
two rate changes commute without filtering. We use cycles per sample.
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

/-- Inserting zeros at a positive rate preserves and reflects absolute summability. -/
theorem summable_expand {x : ℤ → ℂ} : Summable (expand M x) ↔ Summable x := by
  have hi : Function.Injective (fun j : ℤ => (M : ℤ) * j) :=
    mul_right_injective₀ (by exact_mod_cast hM)
  rw [← hi.summable_iff (f := expand M x) (by
    intro j hn
    have hd : ¬ (M : ℤ) ∣ j := fun ⟨i, he⟩ => hn ⟨i, he.symm⟩
    simp [expand, hd])]
  simp only [Function.comp_def, expand_mul hM]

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

omit hM in
/-- For positive expansion rate `L`, the two orders agree on every input iff the rates are
coprime. If the rates share a factor, at output index `L / gcd M L` one order sees a unit
impulse and the other inserts zero. -/
theorem decimate_expand_eq_expand_decimate_iff {L : ℕ} (hL : L ≠ 0) :
    (∀ x : ℤ → ℂ, decimate M (expand L x) = expand L (decimate M x)) ↔
      M.Coprime L := by
  constructor
  · intro h
    by_contra hc
    have hg := Nat.gcd_pos_of_pos_right M (Nat.pos_of_ne_zero hL)
    have hne : M.gcd L ≠ 1 := hc
    have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero hL) (show 1 < M.gcd L by omega)
    have hp := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) (Nat.gcd_dvd_right M L)) hg
    have hn : ¬ (L : ℤ) ∣ ↑(L / M.gcd L) := by
      rw [Int.natCast_dvd_natCast]
      exact fun hd => hlt.not_ge (Nat.le_of_dvd hp hd)
    have hd : (L : ℤ) ∣ M * ↑(L / M.gcd L) := by
      rw [← Nat.cast_mul, Int.natCast_dvd_natCast, ← Nat.mul_div_assoc M (Nat.gcd_dvd_right M L),
        mul_comm M L, Nat.mul_div_assoc L (Nat.gcd_dvd_left M L)]
      exact dvd_mul_right _ _
    let n : ℤ := ↑(L / M.gcd L)
    have he := congrFun (h (Pi.single (M * n / L) 1)) n
    dsimp only [n] at he
    simp only [decimate, expand, ite_eq_left hd, ite_eq_right hn,
      Pi.single_eq_same, one_ne_zero] at he
  · intro hc x
    funext n
    by_cases hd : (L : ℤ) ∣ n
    · obtain ⟨k, rfl⟩ := hd
      rw [expand_mul hL, decimate, mul_left_comm, expand_mul hL, decimate]
    · have hn : ¬ (L : ℤ) ∣ M * n :=
        fun h => hd ((Nat.isCoprime_iff_coprime.mpr hc.symm).dvd_of_dvd_mul_left h)
      simp [expand, decimate, hn, hd]

end Cslib.DiscreteTime
