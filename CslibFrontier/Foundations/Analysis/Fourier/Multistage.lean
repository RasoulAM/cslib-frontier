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
# Multistage decimation and interpolation

List stages from the highest sample rate to the lowest. Decimation traverses this list
forwards, interpolation backwards. Both traversals have the same effective filter. The
first stage runs at the highest rate, so its rate determines the spacing between taps of
the remaining stages when lifted to that clock.

See [Oppenheim and Schafer][OppenheimSchafer2026], §4.7.2, Figures 4.33 and 4.34 and (4.104).
Absolute summability of the filters and boundedness of the input justify regrouping the
convolutions. No ideal lowpass assumption is needed.
-/

public section

open scoped DiscreteConvolution

namespace Cslib.DiscreteTime

variable {M : ℕ} {h g x : ℤ → ℂ}

/-- Inserting zeros at a positive rate preserves and reflects absolute summability. -/
theorem summable_expand (hM : M ≠ 0) : Summable (expand M x) ↔ Summable x := by
  have hi : Function.Injective (fun j : ℤ => (M : ℤ) * j) :=
    mul_right_injective₀ (by exact_mod_cast hM)
  rw [← hi.summable_iff (f := expand M x) (by
    intro j hn
    have hd : ¬ (M : ℤ) ∣ j := fun ⟨i, he⟩ => hn ⟨i, he.symm⟩
    simp [expand, hd])]
  simp only [Function.comp_def, expand_mul hM]

/-- Successive zero insertions multiply their rates. -/
theorem expand_mul_rate (M L : ℕ) (x : ℤ → ℂ) :
    expand M (expand L x) = expand (M * L) x := by
  funext n
  by_cases hM : M = 0
  · subst M; simp [expand]
  by_cases hd : (M : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [expand_mul hM, expand, expand, Nat.cast_mul]
    have he : (M : ℤ) * k / (M * (L : ℤ)) = k / L := by
      rw [mul_comm (M : ℤ) k, mul_comm (M : ℤ) (L : ℤ),
        Int.mul_ediv_mul_of_pos_left _ _ (by omega)]
    simp only [he, mul_dvd_mul_iff_left (by omega : (M : ℤ) ≠ 0)]
  · have hn : ¬ (↑(M * L) : ℤ) ∣ n := fun h => hd (dvd_trans (by
      rw [Nat.cast_mul]; exact dvd_mul_right _ _) h)
    simp only [expand, ite_eq_right hn, ite_eq_right hd]

private theorem expand_bound (M : ℕ) {B : ℝ} (hx : ∀ n, ‖x n‖ ≤ B) (n) :
    ‖expand M x n‖ ≤ B := by
  rw [expand]
  split
  · exact hx _
  · rw [norm_zero]
    exact (norm_nonneg _).trans (hx 0)

/-- Collapse the two decimators of Figure 4.33. The second filter runs on the slower clock. -/
theorem decimate_convolution_decimate (hM : M ≠ 0) (L : ℕ) (hh : Summable h) (hg : Summable g)
    {B : ℝ} (hx : ∀ n, ‖x n‖ ≤ B) :
    decimate L (g ⋆ᵣ₊ decimate M (h ⋆ᵣ₊ x)) =
      decimate (M * L) ((h ⋆ᵣ₊ expand M g) ⋆ᵣ₊ x) := by
  rw [← decimate_expand_convolution hM,
    convolution_assoc_of_bounded ((summable_expand hM).mpr hg) hh hx,
    DiscreteConvolution.addRingConvolution_comm (expand M g)]
  funext n
  simp only [decimate, Nat.cast_mul, mul_assoc]

/-- Collapse the two interpolators of Figure 4.34. The first filter runs on the slower clock. -/
theorem convolution_expand_convolution (hM : M ≠ 0) (L : ℕ) (hh : Summable h) (hg : Summable g)
    {B : ℝ} (hx : ∀ n, ‖x n‖ ≤ B) :
    g ⋆ᵣ₊ expand M (h ⋆ᵣ₊ expand L x) =
      (g ⋆ᵣ₊ expand M h) ⋆ᵣ₊ expand (M * L) x := by
  rw [expand_convolution hM, expand_mul_rate,
    convolution_assoc_of_bounded hg ((summable_expand hM).mpr hh) (expand_bound _ hx)]

/-- A stable filter and its positive integer sampling factor. -/
structure RateStage where
  /-- The number of high-rate samples per low-rate sample. -/
  rate : ℕ
  /-- The bilateral impulse response at the higher of the two rates. -/
  taps : ℤ → ℂ
  /-- The sampling factor is positive. -/
  positive : 0 < rate
  /-- The filter is absolutely summable. -/
  stable : Summable taps

namespace RateStage

/-- Combine the filters on the highest-rate clock. The empty cascade is the identity. -/
@[expose] noncomputable def collapse : List RateStage → RateStage
  | [] => ⟨1, Pi.single 0 1, by decide,
    summable_of_ne_finset_zero (s := {0}) (by simp)⟩
  | s :: ss =>
    let t := collapse ss
    ⟨s.rate * t.rate, s.taps ⋆ᵣ₊ expand s.rate t.taps, mul_pos s.positive t.positive,
      summable_convolution s.stable ((summable_expand s.positive.ne').mpr t.stable)⟩

/-- The overall sampling factor is the product of the stage factors. -/
theorem collapse_rate (ss : List RateStage) :
    (collapse ss).rate = (ss.map RateStage.rate).prod := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [collapse, List.map_cons, List.prod_cons, ih]

/-- Decimate in order, filtering before each rate change. -/
theorem cascade_down (ss : List RateStage) {B : ℝ} (hx : ∀ i, ‖x i‖ ≤ B) :
    ss.foldl (fun y s => decimate s.rate (s.taps ⋆ᵣ₊ y)) x =
      decimate (collapse ss).rate ((collapse ss).taps ⋆ᵣ₊ x) := by
  induction ss generalizing x B with
  | nil =>
    simp only [List.foldl_nil, collapse, DiscreteConvolution.single_addRingConvolution]
    funext n
    simp [decimate]
  | cons s ss ih =>
    have he (n : ℤ) : ‖decimate s.rate (s.taps ⋆ᵣ₊ x) n‖ ≤ (∑' k, ‖s.taps k‖) * B :=
      (summable_and_norm_convolution_le_of_bounded s.stable hx (s.rate * n)).2
    rw [List.foldl_cons, ih he, decimate_convolution_decimate s.positive.ne' _ s.stable
      (collapse ss).stable hx,
      collapse]

/-- Interpolate in reverse order, filtering after each rate change. -/
theorem cascade_up (ss : List RateStage) {B : ℝ} (hx : ∀ i, ‖x i‖ ≤ B) :
    ss.foldr (fun s y => s.taps ⋆ᵣ₊ expand s.rate y) x =
      (collapse ss).taps ⋆ᵣ₊ expand (collapse ss).rate x := by
  induction ss with
  | nil =>
    simp only [List.foldr_nil, collapse, DiscreteConvolution.single_addRingConvolution]
    funext n
    simp [expand]
  | cons s ss ih =>
    rw [List.foldr_cons, ih, convolution_expand_convolution s.positive.ne' _
      (collapse ss).stable s.stable hx,
      collapse]
end RateStage

end Cslib.DiscreteTime
