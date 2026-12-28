/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.DiscreteTime

/-!
# The voiced excitation of the speech codec LPC-10

The receiver of LPC-10 makes voiced speech with a filter that is excited by one pulse in each pitch
period. The standard recommends a pulse with 40 values. A shorter pitch period cuts the pulse off,
and the standard says that the values that remain are added to the next period. It does not say why.

This file shows what the rule achieves. If a period is as long as the one before it, the excitation
in it has at each harmonic of the pitch the transform of the whole pulse, also when the period is
shorter than the pulse. Its energy is that of the whole pulse, or up to 2.1 percent less. The file
also bounds the autocorrelation of the pulse, and it gives the smallest and the largest gain of the
two emphasis filters together.

## Main definitions

* `Cslib.LPC10.excitationTable`, `Cslib.LPC10.pulse`: the recommended excitation values.
* `Cslib.LPC10.excitation`: the voiced excitation, with the values that remain from the period
  before.
* `Cslib.LPC10.emphasis`: the preemphasis and the de-emphasis together.

## Main results

* `Cslib.LPC10.sum_excitation_mul_fourierChar`: the harmonics of the excitation.
* `Cslib.LPC10.sum_excitation_sq_mem_Icc`: the energy of a period is that of the pulse, or up to 2.1
  percent less.
* `Cslib.LPC10.abs_autocorrelation_pulse_le`: the autocorrelation of the pulse at each lag except 0
  is at most 3.8 percent of its energy.
* `Cslib.LPC10.isLeast_isGreatest_norm_emphasis`: the gain of the emphasis filters is from 1/4 to
  31/28.

## Implementation notes

* Times and pitch periods are counted in samples from 0. The standard counts the values from 1.
* The first two main results are about a period with the same length as the one before it. The
  amplitude can change.
* The values that remain fit into the next period, because no pitch period of the standard is
  shorter than 20 samples, and the pulse has 40 values: see `Cslib.LPC10.mem_Icc_of_mem_pitchTable`.
* The standard scales the remaining values by the change of the root-mean-square amplitude. Here the
  amplitude of a period is the factor of its pulse. The two changes are the same if this factor is
  proportional to the root-mean-square amplitude.
* The synthesis filter is `Cslib.LPC10.errorFilter`. Its use with this excitation, the random
  excitation of unvoiced speech and the interpolation between frames are not included.

## References

* [General Services Administration, *Federal Standard 1015*][FEDSTD1015], Section 3.2.3 (p. 2) for
  the preemphasis, Section 3.8.1 (p. 8) for the excitation and Section 3.8.4 (p. 8) for the
  de-emphasis.
-/

@[expose] public section

namespace Cslib.LPC10

open Finset Cslib.DiscreteTime
open scoped FourierTransform

/-- The 40 recommended excitation values, Section 3.8.1. -/
def excitationTable : List ℤ :=
  [249, -262, 363, -362, 100, 367, 79, 78, 10, -277, -82, 376, 288, -65, -20, 138, -62, -315, -247,
    -78, -82, -123, -39, 65, 64, 19, 16, 32, 19, -15, -29, -21, -18, -27, -31, -22, -12, -10, -10,
    -4]

/-- The excitation pulse of one pitch period: the values of the table at the times 0 to 39. -/
def pulse (n : ℤ) : ℤ := if 0 ≤ n then excitationTable.getD n.toNat 0 else 0

/-- The pulse is zero after the 40 values. -/
private theorem pulse_eq_zero {n : ℤ} (hn : 40 ≤ n) : pulse n = 0 := by
  have h : excitationTable.length ≤ n.toNat := by
    rw [show excitationTable.length = 40 by decide]
    omega
  rw [pulse, ite_eq_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

/-- The excitation at the sample `j` of the pitch period `i`, Section 3.8.1. The pitch periods have
the lengths `P i` and the amplitudes `g i`. The values of a pulse that remain at the end of its
period are scaled by the change of the amplitude and added to the next period. Only the values from
the period just before are added. These are all that remain if the periods have at least 20
samples. If the amplitude before is zero, nothing is added. -/
noncomputable def excitation (P : ℕ → ℕ) (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => g 0 * pulse j
  | i + 1, j => g (i + 1) * pulse j + g (i + 1) / g i * (g i * pulse (P i + j))

variable {P : ℕ → ℕ} {g : ℕ → ℝ} {i : ℕ}

/-- The excitation is the sum of two pulses with the amplitude of the present period. -/
private theorem excitation_succ (hg : g i ≠ 0) (j : ℕ) :
    excitation P g (i + 1) j = g (i + 1) * (pulse j + pulse (P i + j)) := by
  rw [excitation]
  field_simp

/-- The energy of the pulse. -/
theorem sum_pulse_sq : ∑ n ∈ range 40, pulse n ^ 2 = 1090238 := by decide +kernel

/-- **The autocorrelation of the pulse** at each lag except 0 is at most 3.8 percent of the energy
of the pulse. -/
theorem abs_autocorrelation_pulse_le {k : ℕ} (hk : k ≠ 0) :
    1000 * |∑ n ∈ range 40, pulse n * pulse (n + k)| ≤ 38 * 1090238 := by
  by_cases h : k < 40
  · have key : ∀ k ∈ Icc (1 : ℕ) 39,
        1000 * |∑ n ∈ range 40, pulse n * pulse (n + k)| ≤ 38 * 1090238 := by decide +kernel
    exact key k (mem_Icc.2 ⟨by omega, by omega⟩)
  · rw [sum_eq_zero fun n _ => by rw [pulse_eq_zero (n := n + k) (by omega), mul_zero]]
    norm_num

/-- **The harmonics of the voiced excitation.** If a period has at least 20 samples and is as long
as the one before it, the transform of the excitation in it at the harmonic `k` of the pitch is
that of the whole pulse. This is also true if the period is shorter than the pulse. -/
theorem sum_excitation_mul_fourierChar (hg : g i ≠ 0) (hP : 20 ≤ P i) (k : ℤ) :
    ∑ j ∈ range (P i), (excitation P g (i + 1) j : ℂ) * 𝐞 (-(j * (k / P i : ℝ))) =
      g (i + 1) * dtft (fun n => pulse n) (k / P i) := by
  rw [← sum_add_mul_fourierChar fun n hn => ?_, mul_sum]
  · refine sum_congr rfl fun j _ => ?_
    rw [excitation_succ hg]
    push_cast
    ring
  · rw [Int.cast_eq_zero]
    rcases hn with hn | hn
    · rw [pulse, ite_eq_right (by omega)]
    · exact pulse_eq_zero (by omega)

/-- **The energy of the voiced excitation** in a period that has at least 20 samples and is as long
as the one before it is at most that of the whole pulse, and at least 97.9 percent of it. The
energy of the pulse is 1090238 by `sum_pulse_sq`. -/
theorem sum_excitation_sq_mem_Icc (hg : g i ≠ 0) (hP : 20 ≤ P i) :
    ∑ j ∈ range (P i), excitation P g (i + 1) j ^ 2 ∈
      Set.Icc (0.979 * (g (i + 1) ^ 2 * 1090238)) (g (i + 1) ^ 2 * 1090238) := by
  have key : 979 * 1090238 ≤ 1000 * ∑ j ∈ range (P i), (pulse j + pulse (P i + j)) ^ 2 ∧
      ∑ j ∈ range (P i), (pulse j + pulse (P i + j)) ^ 2 ≤ 1090238 := by
    by_cases h : P i < 40
    · have key : ∀ p ∈ Icc 20 39,
          979 * 1090238 ≤ 1000 * ∑ j ∈ range p, (pulse j + pulse (p + j)) ^ 2 ∧
            ∑ j ∈ range p, (pulse j + pulse (p + j)) ^ 2 ≤ 1090238 := by decide +kernel
      exact key _ (mem_Icc.2 ⟨hP, by omega⟩)
    · have : ∑ j ∈ range (P i), (pulse j + pulse (P i + j)) ^ 2 = 1090238 := by
        rw [← sum_pulse_sq, sum_congr rfl fun j _ => by
          rw [pulse_eq_zero (n := P i + j) (by omega), add_zero]]
        refine (sum_subset (range_subset_range.2 (not_lt.1 h)) fun j _ hj => ?_).symm
        rw [pulse_eq_zero (by simpa using hj), zero_pow two_ne_zero]
      omega
  obtain ⟨h1, h2⟩ := key
  have h : ∑ j ∈ range (P i), excitation P g (i + 1) j ^ 2 =
      g (i + 1) ^ 2 * ((∑ j ∈ range (P i), (pulse j + pulse (P i + j)) ^ 2 : ℤ) : ℝ) := by
    simp_rw [excitation_succ hg, mul_pow, ← mul_sum]
    push_cast
    rfl
  have h1' : (979 * 1090238 : ℝ) ≤
      1000 * ((∑ j ∈ range (P i), (pulse j + pulse (P i + j)) ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
  have h2' : ((∑ j ∈ range (P i), (pulse j + pulse (P i + j)) ^ 2 : ℤ) : ℝ) ≤ 1090238 := by
    exact_mod_cast h2
  rw [h, Set.mem_Icc]
  constructor <;> nlinarith [sq_nonneg (g (i + 1))]

/-! ### Emphasis -/

/-- The preemphasis of the transmitter, Section 3.2.3, followed by the de-emphasis of the receiver,
Section 3.8.4. At the frequency `f` in cycles per sample, `z` is the delay by one sample, `exp (-2
π i f)`. At the pole `z = 4 / 3` of the de-emphasis, which is not a frequency, the value is 0. -/
noncomputable def emphasis (z : ℂ) : ℂ := (1 - 0.9375 * z) * (1 / (1 - 0.75 * z))

private theorem norm_emphasis_mem_Icc {z : ℂ} (hz : ‖z‖ = 1) :
    ‖emphasis z‖ ∈ Set.Icc (1 / 4 : ℝ) (31 / 28) := by
  have h (a : ℝ) : ‖1 - a * z‖ ^ 2 = 1 + a ^ 2 - 2 * a * z.re := by
    have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this
      linarith
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linear_combination a ^ 2 * h1
  obtain ⟨h1, h2⟩ := abs_le.1 (hz ▸ Complex.abs_re_le_norm z)
  have hn := h 0.9375
  have hd := h 0.75
  push_cast at hn hd
  have hp : 0 < ‖1 - 0.75 * z‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0] at hd
    linarith
  rw [emphasis, mul_one_div, norm_div, Set.mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
    rw [mul_pow, hn, hd]
    linarith
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, hn, hd]
    linarith

/-- **The emphasis filters do not cancel.** Over all frequencies, the smallest gain of the two
together is 1/4 and the largest is 31/28. -/
theorem isLeast_isGreatest_norm_emphasis :
    IsLeast ((fun z => ‖emphasis z‖) '' Metric.sphere 0 1) (1 / 4) ∧
      IsGreatest ((fun z => ‖emphasis z‖) '' Metric.sphere 0 1) (31 / 28) := by
  refine ⟨⟨⟨1, by simp, ?_⟩, ?_⟩, ⟨-1, by simp, ?_⟩, ?_⟩
  · norm_num [emphasis]
  · rintro _ ⟨z, hz, rfl⟩
    exact (norm_emphasis_mem_Icc (mem_sphere_zero_iff_norm.1 hz)).1
  · norm_num [emphasis]
  · rintro _ ⟨z, hz, rfl⟩
    exact (norm_emphasis_mem_Icc (mem_sphere_zero_iff_norm.1 hz)).2

end Cslib.LPC10
