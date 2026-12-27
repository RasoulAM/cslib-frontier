/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The pitch error function of the IMBE vocoder

The encoder of the Project 25 IMBE vocoder scores every candidate for the pitch period of a frame
with an error function `E`. It compares the energy of the windowed speech with the autocorrelation
at the multiples of the period, and is small if the speech nearly repeats after one period.

This file defines `E` and proves two facts that explain its form. For white noise, the numerator and
the denominator have the same mean for every period. The numerator alone has a smaller mean for
longer periods, and the denominator makes up for this. If all multiples of a whole period are
included and the window gives equal weight to all residue classes, the numerator is the least
weighted squared error of a signal with this period.

The standard includes only the multiples up to 150 samples, and its window gives the residue classes
only nearly equal weights, so for the standard this second fact holds only approximately.

Periods are natural numbers that count half samples: `p` is the period `p / 2` of the standard. The
signal `s` is the speech after the low-pass filter (9), which is not included. The window `w` is a
function on all integers. The standard lists it for the times from -150 to 150, and it is zero at
all other times.

## Main definitions

* `Cslib.IMBE.speechCorrelation`, `Cslib.IMBE.halfCorrelation`: the autocorrelation (7), and its
  interpolation (8) at half samples.
* `Cslib.IMBE.pitchResidual`, `Cslib.IMBE.pitchScale`: the numerator and denominator of (5).
* `Cslib.IMBE.pitchError`: the error function (5).

## Main results

* `Cslib.IMBE.integral_pitchResidual`, `Cslib.IMBE.integral_pitchScale`: the means of the numerator
  and the denominator for white noise, which are equal.
* `Cslib.IMBE.isLeast_pitchResidual`: the numerator as a least squared error.
* `Cslib.IMBE.pitchResidual_two_mul`: the numerator in terms of the residue classes.
* `Cslib.IMBE.pitchError_const_mul`: the error does not depend on the loudness of the speech.

## References

* [TIA, *Project 25 Vocoder Description*, ANSI/TIA-102.BABA][TIA102BABA], §5.1.1, p. 12
* [D. W. Griffin and J. S. Lim, *Multiband excitation vocoder*][GriffinLim1988]
-/

public section

namespace Cslib.IMBE

open Finset MeasureTheory

/-- The times `-150, …, 150` of the window for the initial pitch estimate. -/
@[expose] def pitchTimes : Finset ℤ := Icc (-150) 150

variable (s w : ℤ → ℝ)

/-- The energy of the windowed speech. -/
@[expose] noncomputable def windowedEnergy : ℝ := ∑ j ∈ pitchTimes, s j ^ 2 * w j ^ 2

/-- The autocorrelation (7) at a whole number of samples. -/
@[expose] noncomputable def speechCorrelation (t : ℤ) : ℝ :=
  ∑ j ∈ pitchTimes, s j * w j ^ 2 * (s (j + t) * w (j + t) ^ 2)

/-- The autocorrelation at `t` half samples: (8) is the mean of the two values next to it if `t` is
odd. The bracket in (8) is the floor, also for negative lags. -/
@[expose] noncomputable def halfCorrelation (t : ℤ) : ℝ :=
  (speechCorrelation s w (t / 2) + speechCorrelation s w ((t + 1) / 2)) / 2

/-- The numerator of (5) for a period of `p` half samples, with the multiples of the period up to
`M`. -/
@[expose] noncomputable def pitchResidual (p M : ℕ) : ℝ :=
  windowedEnergy s w - p / 2 * ∑ n ∈ Icc (-M : ℤ) M, halfCorrelation s w (n * p)

/-- The denominator of (5). -/
@[expose] noncomputable def pitchScale (p : ℕ) : ℝ :=
  windowedEnergy s w * (1 - p / 2 * ∑ j ∈ pitchTimes, w j ^ 4)

/-- The error function (5) for a period of `p` half samples. It includes the multiples of the period
up to 150 samples. It is zero if the denominator is zero, for example for a silent frame. -/
@[expose] noncomputable def pitchError (p : ℕ) : ℝ :=
  pitchResidual s w p (300 / p) / pitchScale s w p

variable {s w}

private theorem halfCorrelation_two_mul (t : ℤ) :
    halfCorrelation s w (2 * t) = speechCorrelation s w t := by
  rw [halfCorrelation, Int.mul_ediv_cancel_left _ two_ne_zero, show (2 * t + 1) / 2 = t by omega,
    add_self_div_two]

/-- The error function does not depend on the loudness of the speech. -/
theorem pitchError_const_mul {a : ℝ} (ha : a ≠ 0) (p : ℕ) :
    pitchError (fun j => a * s j) w p = pitchError s w p := by
  have he : windowedEnergy (fun j => a * s j) w = a ^ 2 * windowedEnergy s w := by
    simp only [windowedEnergy, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hc (t : ℤ) : speechCorrelation (fun j => a * s j) w t = a ^ 2 * speechCorrelation s w t := by
    simp only [speechCorrelation, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hr (M : ℕ) : pitchResidual (fun j => a * s j) w p M = a ^ 2 * pitchResidual s w p M := by
    simp only [pitchResidual, halfCorrelation, he, hc, ← mul_add, mul_div_assoc, ← mul_sum]
    ring
  rw [pitchError, pitchError, hr, pitchScale, he, mul_assoc, ← pitchScale,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

/-! ### White noise -/

section Noise

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {X : ℤ → Ω → ℝ} {v : ℝ}

private theorem integrable_windowed_mul (h2 : ∀ i, MemLp (X i) 2 μ) (i j : ℤ) :
    Integrable (fun ω => X i ω * w i ^ 2 * (X j ω * w j ^ 2)) μ :=
  ((h2 i).mul_const _).integrable_mul ((h2 j).mul_const _)

private theorem integrable_speechCorrelation (h2 : ∀ i, MemLp (X i) 2 μ) (t : ℤ) :
    Integrable (fun ω => speechCorrelation (fun i => X i ω) w t) μ :=
  integrable_finsetSum _ fun j _ => integrable_windowed_mul h2 j (j + t)

private theorem integrable_windowedEnergy (h2 : ∀ i, MemLp (X i) 2 μ) :
    Integrable (fun ω => windowedEnergy (fun i => X i ω) w) μ :=
  integrable_finsetSum _ fun j _ => (h2 j).integrable_sq.mul_const _

private theorem integral_speechCorrelation (h2 : ∀ i, MemLp (X i) 2 μ)
    (hX : ∀ i j, ∫ ω, X i ω * X j ω ∂μ = if i = j then v else 0) (t : ℤ) :
    ∫ ω, speechCorrelation (fun i => X i ω) w t ∂μ =
      if t = 0 then v * ∑ j ∈ pitchTimes, w j ^ 4 else 0 := by
  have h (j : ℤ) : ∫ ω, X j ω * w j ^ 2 * (X (j + t) ω * w (j + t) ^ 2) ∂μ =
      w j ^ 2 * w (j + t) ^ 2 * if j = j + t then v else 0 := by
    rw [← hX, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω => by ring)
  simp only [speechCorrelation]
  rw [integral_finsetSum _ fun j _ => integrable_windowed_mul h2 j (j + t)]
  simp only [h]
  split_ifs with ht
  · subst ht
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [add_zero, ite_true]
    ring
  · exact sum_eq_zero fun j _ => by simp [ht]

private theorem integral_windowedEnergy (h2 : ∀ i, MemLp (X i) 2 μ)
    (hX : ∀ i j, ∫ ω, X i ω * X j ω ∂μ = if i = j then v else 0)
    (hw : ∑ j ∈ pitchTimes, w j ^ 2 = 1) :
    ∫ ω, windowedEnergy (fun i => X i ω) w ∂μ = v := by
  simp only [windowedEnergy]
  rw [integral_finsetSum _ fun j _ => (h2 j).integrable_sq.mul_const _, ← mul_one v, ← hw, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_mul_const]
  simp only [pow_two (X j _), hX, ite_true]

/-- **The numerator for white noise**: if products of different samples have mean zero, all samples
have the mean square `v`, and the window is normalized as in (6), this is the mean of the numerator
of the error function. It is smaller for longer periods. -/
theorem integral_pitchResidual (h2 : ∀ i, MemLp (X i) 2 μ)
    (hX : ∀ i j, ∫ ω, X i ω * X j ω ∂μ = if i = j then v else 0)
    (hw : ∑ j ∈ pitchTimes, w j ^ 2 = 1) {p : ℕ} (hp : 2 ≤ p) (M : ℕ) :
    ∫ ω, pitchResidual (fun i => X i ω) w p M ∂μ =
      v * (1 - p / 2 * ∑ j ∈ pitchTimes, w j ^ 4) := by
  have hr := integrable_speechCorrelation (w := w) h2
  have hh (t : ℤ) : Integrable (fun ω => halfCorrelation (fun i => X i ω) w t) μ :=
    ((hr _).add (hr _)).div_const 2
  have hi (n : ℤ) : ∫ ω, halfCorrelation (fun i => X i ω) w (n * p) ∂μ =
      if n = 0 then v * ∑ j ∈ pitchTimes, w j ^ 4 else 0 := by
    simp only [halfCorrelation]
    rw [integral_div, integral_add (hr _) (hr _), integral_speechCorrelation h2 hX,
      integral_speechCorrelation h2 hX]
    by_cases hn : n = 0
    · simp [hn]
    · have : 2 ≤ |n * p| := by
        rw [abs_mul, Nat.abs_cast]
        have := Int.one_le_abs hn
        have : (2 : ℤ) ≤ p := by exact_mod_cast hp
        nlinarith
      rw [le_abs] at this
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hn]
      simp
  simp only [pitchResidual]
  rw [integral_sub (integrable_windowedEnergy h2)
      ((integrable_finsetSum _ fun n _ => hh _).const_mul _), integral_const_mul,
    integral_finsetSum _ fun n _ => hh _, integral_windowedEnergy h2 hX hw]
  simp only [hi, sum_ite_eq', mem_Icc]
  rw [ite_eq_left (by omega)]
  ring

/-- **The denominator for white noise** has the same mean as the numerator, for every period. -/
theorem integral_pitchScale (h2 : ∀ i, MemLp (X i) 2 μ)
    (hX : ∀ i j, ∫ ω, X i ω * X j ω ∂μ = if i = j then v else 0)
    (hw : ∑ j ∈ pitchTimes, w j ^ 2 = 1) (p : ℕ) :
    ∫ ω, pitchScale (fun i => X i ω) w p ∂μ = v * (1 - p / 2 * ∑ j ∈ pitchTimes, w j ^ 4) := by
  simp only [pitchScale]
  rw [integral_mul_const, integral_windowedEnergy h2 hX hw]

end Noise

/-! ### Periodic fits -/

section Periodic

variable {P : ℕ} [NeZero P]

/-- For a whole period `P`, the numerator with all multiples of the period in terms of the sums over
the residue classes modulo `P`. -/
theorem pitchResidual_two_mul (hw : ∀ j ∉ pitchTimes, w j = 0) {M : ℕ} (hM : 300 ≤ M * P) :
    pitchResidual s w (2 * P) M = windowedEnergy s w -
      P * ∑ c : ZMod P, (∑ j ∈ pitchTimes with ((j : ℤ) : ZMod P) = c, s j * w j ^ 2) ^ 2 := by
  have hP' : (0 : ℤ) < P := by exact_mod_cast NeZero.pos P
  have hM' : (300 : ℤ) ≤ M * P := by exact_mod_cast hM
  have key (j : ℤ) (hj : j ∈ pitchTimes) :
      ∑ n ∈ Icc (-M : ℤ) M, s (j + n * P) * w (j + n * P) ^ 2 =
        ∑ k ∈ pitchTimes with ((k : ℤ) : ZMod P) = j, s k * w k ^ 2 := by
    have hd (k : ℤ) (hk : (k : ZMod P) = j) : (P : ℤ) ∣ k - j :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hk.symm
    symm
    refine sum_of_injOn (fun k => (k - j) / P) ?_ ?_ ?_ ?_
    · intro a ha b hb hab
      obtain ⟨x, hx⟩ := hd a (mem_filter.1 ha).2
      obtain ⟨y, hy⟩ := hd b (mem_filter.1 hb).2
      simp only [hx, hy, Int.mul_ediv_cancel_left _ hP'.ne'] at hab
      subst hab
      omega
    · intro a ha
      obtain ⟨x, hx⟩ := hd a (mem_filter.1 ha).2
      have ha' := mem_Icc.1 (mem_filter.1 ha).1
      have hj' := mem_Icc.1 hj
      simp only [hx, Int.mul_ediv_cancel_left _ hP'.ne', coe_Icc, Set.mem_Icc]
      constructor <;> nlinarith
    · intro n _ hn
      by_cases hk : j + n * P ∈ pitchTimes
      · refine absurd ⟨j + n * P, ?_, ?_⟩ hn
        · exact mem_filter.2 ⟨hk, by simp⟩
        · simp [Int.mul_ediv_cancel _ hP'.ne']
      · simp [hw _ hk]
    · intro a ha
      obtain ⟨x, hx⟩ := hd a (mem_filter.1 ha).2
      have : j + x * P = a := by linarith
      simp only [hx, Int.mul_ediv_cancel_left _ hP'.ne', this]
  have h1 (n : ℤ) : halfCorrelation s w (n * (2 * P : ℕ)) = speechCorrelation s w (n * P) := by
    rw [← halfCorrelation_two_mul]
    congr 1
    push_cast
    ring
  rw [pitchResidual]
  simp only [h1, speechCorrelation]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_congr rfl fun j hj => by rw [key j hj]]
  congr 1
  push_cast
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  congr 1
  rw [← sum_fiberwise pitchTimes (fun j : ℤ => (j : ZMod P))]
  refine sum_congr rfl fun c _ => ?_
  rw [pow_two, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [(mem_filter.1 hj).2]

/-- **The numerator as a least squared error**: if all residue classes modulo the whole period `P`
have the same share of the window, the numerator with all multiples of the period is the least
weighted squared error of a signal with the period `P`. -/
theorem isLeast_pitchResidual (hw : ∀ j ∉ pitchTimes, w j = 0) {M : ℕ} (hM : 300 ≤ M * P)
    (hc : ∀ c : ZMod P, ∑ j ∈ pitchTimes with ((j : ℤ) : ZMod P) = c, w j ^ 2 = 1 / P) :
    IsLeast (Set.range fun g : ZMod P → ℝ => ∑ j ∈ pitchTimes, w j ^ 2 * (s j - g j) ^ 2)
      (pitchResidual s w (2 * P) M) := by
  have hP : (P : ℝ) ≠ 0 := NeZero.ne _
  have key (g : ZMod P → ℝ) : ∑ j ∈ pitchTimes, w j ^ 2 * (s j - g j) ^ 2 =
      pitchResidual s w (2 * P) M + 1 / P * ∑ c : ZMod P,
        (g c - P * ∑ j ∈ pitchTimes with ((j : ℤ) : ZMod P) = c, s j * w j ^ 2) ^ 2 := by
    rw [pitchResidual_two_mul hw hM, windowedEnergy,
      ← sum_fiberwise pitchTimes (fun j : ℤ => (j : ZMod P)) fun j => w j ^ 2 * (s j - g j) ^ 2,
      ← sum_fiberwise pitchTimes (fun j : ℤ => (j : ZMod P)) fun j => s j ^ 2 * w j ^ 2,
      mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    have : ∑ j ∈ pitchTimes with ((j : ℤ) : ZMod P) = c, w j ^ 2 * (s j - g j) ^ 2 =
        ∑ j ∈ pitchTimes with ((j : ℤ) : ZMod P) = c, s j ^ 2 * w j ^ 2 -
          2 * g c * ∑ j ∈ pitchTimes with ((j : ℤ) : ZMod P) = c, s j * w j ^ 2 +
          g c ^ 2 * ∑ j ∈ pitchTimes with ((j : ℤ) : ZMod P) = c, w j ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [(mem_filter.1 hj).2]
      ring
    rw [this, hc]
    field_simp
    ring
  constructor
  · obtain ⟨g, hg⟩ : ∃ g : ZMod P → ℝ, ∀ c,
        g c = P * ∑ j ∈ pitchTimes with ((j : ℤ) : ZMod P) = c, s j * w j ^ 2 :=
      ⟨_, fun _ => rfl⟩
    refine ⟨g, (key g).trans ?_⟩
    simp only [hg, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero, mul_zero, add_zero]
  · rintro _ ⟨g, rfl⟩
    refine le_of_le_of_eq (le_add_of_nonneg_right ?_) (key g).symm
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

/-- The conditions of `isLeast_pitchResidual` hold for a constant window and the period 43. -/
private example : ∃ w : ℤ → ℝ, (∀ j ∉ pitchTimes, w j = 0) ∧
    ∀ c : ZMod 43, ∑ j ∈ pitchTimes with ((j : ℤ) : ZMod 43) = c, w j ^ 2 = 1 / (43 : ℕ) := by
  refine ⟨fun j => if j ∈ pitchTimes then √(1 / 301) else 0, fun j hj => ite_eq_right hj,
    fun c => ?_⟩
  have h : ∀ c : ZMod 43, #{j ∈ pitchTimes | ((j : ℤ) : ZMod 43) = c} = 7 := by decide +kernel
  rw [sum_congr rfl fun j hj => show _ = (1 / 301 : ℝ) by
    beta_reduce
    rw [ite_eq_left (mem_filter.1 hj).1, Real.sq_sqrt (by norm_num)], sum_const, h]
  norm_num

end Periodic

end Cslib.IMBE
