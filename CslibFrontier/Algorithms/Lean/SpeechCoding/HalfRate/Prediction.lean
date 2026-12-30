/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.SpectralInterpolation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Prediction of the spectral amplitudes in the half-rate vocoder

The half-rate vocoder of Project 25 digital radio predicts the logarithms of the spectral amplitudes
of a frame from those of the previous voice frame, with the coefficient `0.65`. It codes their mean
separately, as a gain, which is predicted from the previous gain with the coefficient `0.5`.

This file proves facts about the decoder that the standard does not state. The mean of the decoded
logarithms depends only on the gain and the number of harmonics. If two decoders start in different
states and then receive the same frames, their difference dies out. If the residuals and the
differential gains of the two differ a little in every frame, for example because one of them
rounds, the difference stays below a bound that does not depend on the number of frames. If the
residuals and the differential gains are bounded, so are the decoded gains and logarithms. Every
frame has at least one harmonic.

The logarithms are real numbers, and harmonics are numbered from one, as in the standard. All frames
are voice frames. The standard does not update the state in other frames, and it repeats a frame if
there are too many errors, which is not included.

## Main definitions

* `Cslib.HalfRate.decodeLog`: the logarithms of the amplitudes of one frame.
* `Cslib.HalfRate.gain`, `Cslib.HalfRate.logAmplitudes`: the gains and the logarithms of all frames.

## Main results

* `Cslib.HalfRate.mean_decodeLog`: the mean of the decoded logarithms.
* `Cslib.HalfRate.decodeLog_add_const`: a constant in the residuals has no effect.
* `Cslib.HalfRate.logAmplitudes_sub_logAmplitudes`: the difference of two decoders is a decoder for
  the differences.
* `Cslib.HalfRate.abs_logAmplitudes_sub_le_of_residual`: small errors in all residuals and gains do
  not build up.
* `Cslib.HalfRate.abs_logAmplitudes_sub_le`: the decoder recovers from errors.
* `Cslib.HalfRate.abs_gain_le`, `Cslib.HalfRate.abs_logAmplitudes_sub_gain_le`: the decoded gains
  and logarithms stay bounded.

## References

* [TIA, *Project 25 Half-Rate Vocoder Annex*][TIA102BABA1], Sections 4.4.1 and 4.4.3, pp. 10-12
-/

public section

open Finset

namespace Cslib.HalfRate

/-- The logarithms of the previous frame, with `L` harmonics, at all harmonics, equations (44)
and (45). -/
@[expose] def extendAmplitudes (L : ℕ) (x : ℕ → ℝ) (l : ℕ) : ℝ := x (max 1 (min l L))

/-- The logarithms of the amplitudes of a frame with `L` harmonics in the decoder, equations (40) to
(43), from the residuals `T`, the gain `γ` and the logarithms `x` of the previous frame, which has
`L'` harmonics. The logarithms `x` are interpolated at the harmonics of this frame. -/
@[expose] noncomputable def decodeLog (L' L : ℕ) (T : ℕ → ℝ) (γ : ℝ) (x : ℕ → ℝ) (l : ℕ) : ℝ :=
  let y (i : ℕ) : ℝ := interpolate (extendAmplitudes L' x) (L' / L * i)
  T l + 0.65 * y l - 0.65 / L * ∑ i ∈ Icc 1 L, y i +
    (γ - 0.5 * Real.logb 2 L - (∑ i ∈ Icc 1 L, T i) / L)

/-- **The mean of the decoded logarithms** of a frame with at least one harmonic is the gain minus
half the binary logarithm of the number of harmonics. It depends neither on the residuals nor on the
previous frame. -/
theorem mean_decodeLog (L' : ℕ) {L : ℕ} (hL : 1 ≤ L) (T : ℕ → ℝ) (γ : ℝ) (x : ℕ → ℝ) :
    (∑ l ∈ Icc 1 L, decodeLog L' L T γ x l) / L = γ - 0.5 * Real.logb 2 L := by
  have hL₀ : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hL)
  simp only [decodeLog, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc,
    add_tsub_cancel_right, nsmul_eq_mul]
  field_simp
  ring

/-- A constant in the residuals does not change the decoded logarithms of a frame with at least one
harmonic. -/
theorem decodeLog_add_const (L' : ℕ) {L : ℕ} (hL : 1 ≤ L) (T : ℕ → ℝ) (r γ : ℝ) (x : ℕ → ℝ) :
    decodeLog L' L (fun l => T l + r) γ x = decodeLog L' L T γ x := by
  have hL₀ : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hL)
  ext l
  simp only [decodeLog, sum_add_distrib, sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hL₀]
  ring

/-- A constant in the logarithms of the previous frame does not change the decoded logarithms of a
frame with at least one harmonic. -/
theorem decodeLog_add_const_right (L' : ℕ) {L : ℕ} (hL : 1 ≤ L) (T : ℕ → ℝ) (γ : ℝ) (x : ℕ → ℝ)
    (r : ℝ) : decodeLog L' L T γ (fun l => x l + r) = decodeLog L' L T γ x := by
  have hL₀ : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hL)
  have hx (k : ℝ) : interpolate (extendAmplitudes L' fun l => x l + r) k =
      interpolate (extendAmplitudes L' x) k + r := by
    simp only [interpolate, extendAmplitudes]
    ring
  ext l
  simp only [decodeLog, hx, sum_add_distrib, sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul]
  field_simp
  ring

/-- The difference of two decoded frames is the decoded frame for the differences, without the term
for the number of harmonics. -/
theorem decodeLog_sub_decodeLog (L' L : ℕ) (T T' : ℕ → ℝ) (γ γ' : ℝ) (x y : ℕ → ℝ) (l : ℕ) :
    decodeLog L' L T γ x l - decodeLog L' L T' γ' y l =
      decodeLog L' L (T - T') (γ - γ') (x - y) l + 0.5 * Real.logb 2 L := by
  have hx : extendAmplitudes L' (x - y) = extendAmplitudes L' x - extendAmplitudes L' y := rfl
  simp only [decodeLog, hx, interpolate_sub, sum_sub_distrib, Pi.sub_apply]
  ring

/-- The gains of consecutive frames in the decoder, equation (26), from the differential gains `Δ`
and the gain `γ₀` for frame zero. -/
@[expose] noncomputable def gain (γ₀ : ℝ) (Δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => γ₀
  | t + 1 => Δ (t + 1) + 0.5 * gain γ₀ Δ t

/-- The logarithms of the amplitudes of consecutive voice frames in the decoder. Frame `t` has `L t`
harmonics, the residuals `T t` and the differential gain `Δ t`. The state for frame zero has the
logarithms `x₀` and the gain `γ₀`. -/
@[expose] noncomputable def logAmplitudes (L : ℕ → ℕ) (T : ℕ → ℕ → ℝ) (Δ : ℕ → ℝ) (x₀ : ℕ → ℝ)
    (γ₀ : ℝ) : ℕ → ℕ → ℝ
  | 0 => x₀
  | t + 1 => decodeLog (L t) (L (t + 1)) (T (t + 1)) (gain γ₀ Δ (t + 1))
      (logAmplitudes L T Δ x₀ γ₀ t)

/-- The difference of the gains of two decoders is the gain for the differences. -/
theorem gain_sub_gain (γ₀ γ₀' : ℝ) (Δ Δ' : ℕ → ℝ) (t : ℕ) :
    gain γ₀ Δ t - gain γ₀' Δ' t = gain (γ₀ - γ₀') (Δ - Δ') t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [gain, gain, gain, ← ih, Pi.sub_apply]; ring

/-- Let the logarithms of the previous frame lie in an interval of length `w`, and let the residuals
of the harmonics be at most `A` in absolute value. Then the logarithms with such residuals lie in an
interval of length `2 A + 0.65 w`, which contains the gain less half the logarithm of `L`. -/
private theorem decodeLog_mem {L' L : ℕ} (hL' : 1 ≤ L') (hL : 1 ≤ L) {T : ℕ → ℝ} (γ : ℝ)
    {x : ℕ → ℝ} {a b A : ℝ} (hT : ∀ l ∈ Icc 1 L, |T l| ≤ A)
    (h : ∀ l ∈ Icc 1 L', x l ∈ Set.Icc a b) :
    ∃ m ∈ Set.Icc a b, ∃ n ∈ Set.Icc (-A) A, ∀ l, |T l| ≤ A →
      decodeLog L' L T γ x l - (γ - 0.5 * Real.logb 2 L) ∈
        Set.Icc (-A - n + 0.65 * (a - m)) (A - n + 0.65 * (b - m)) := by
  let d (l : ℕ) : ℝ := interpolate (extendAmplitudes L' x) (L' / L * l)
  have hr (l : ℕ) : d l ∈ Set.Icc a b :=
    interpolate_mem_Icc (by positivity) fun n => h _ (mem_Icc.2 (by omega))
  refine ⟨_, mean_mem_Icc hL fun l _ => hr l, _, mean_mem_Icc hL fun l hl => abs_le.1 (hT l hl),
    fun l hl => ?_⟩
  have e : decodeLog L' L T γ x l - (γ - 0.5 * Real.logb 2 L) =
      T l - (∑ i ∈ Icc 1 L, T i) / L + 0.65 * (d l - (∑ i ∈ Icc 1 L, d i) / L) := by
    simp only [decodeLog, d]
    ring
  have := abs_le.1 hl
  rw [e]
  constructor <;> linarith [(hr l).1, (hr l).2]

variable {L : ℕ → ℕ} (hL : ∀ t, 1 ≤ L t) (T T' : ℕ → ℕ → ℝ) (Δ Δ' : ℕ → ℝ) {x₀ y₀ : ℕ → ℝ}
  {γ₀ γ₀' a b : ℝ}

/-- **The gain stays bounded.** If no differential gain after frame zero is more than `D` in
absolute value, the gain of frame `t` is at most `2 D` plus `0.5 ^ t` times the first gain. -/
theorem abs_gain_le {D : ℝ} (hΔ : ∀ t, |Δ (t + 1)| ≤ D) (t : ℕ) :
    |gain γ₀ Δ t| ≤ 2 * D + 0.5 ^ t * |γ₀| := by
  induction t with
  | zero => simpa [gain] using (abs_nonneg _).trans (hΔ 0)
  | succ t ih =>
    rw [gain, pow_succ']
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.5)]
    linarith [hΔ t]

include hL

/-- The bound of `abs_logAmplitudes_sub_gain_le` at every index with a residual of at most `A`. -/
private theorem abs_logAmplitudes_sub_gain_le_of_abs_le {A : ℝ}
    (hT : ∀ t, ∀ l ∈ Icc 1 (L (t + 1)), |T (t + 1) l| ≤ A)
    (h : ∀ l ∈ Icc 1 (L 0), x₀ l ∈ Set.Icc a b) {t : ℕ} (ht : t ≠ 0) {l : ℕ}
    (hl : |T t l| ≤ A) :
    |logAmplitudes L T Δ x₀ γ₀ t l - (gain γ₀ Δ t - 0.5 * Real.logb 2 (L t))| ≤
      40 / 7 * A + 0.65 ^ t * (b - a) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hT 0 1 (mem_Icc.2 ⟨le_rfl, hL 1⟩))
  have key (t : ℕ) : ∃ a' b', b' - a' ≤ 40 / 7 * A + 0.65 ^ t * (b - a) ∧ ∀ l ∈ Icc 1 (L t),
      logAmplitudes L T Δ x₀ γ₀ t l ∈ Set.Icc a' b' := by
    induction t with
    | zero => exact ⟨a, b, by simpa using hA, h⟩
    | succ t ih =>
      obtain ⟨a', b', hw, h'⟩ := ih
      obtain ⟨m, -, n, -, hm⟩ := decodeLog_mem (hL t) (hL (t + 1)) (gain γ₀ Δ (t + 1))
        (hT t) h'
      refine ⟨_, _, ?_, fun l hl => have := hm l (hT _ l hl)
        ⟨le_sub_iff_add_le.1 this.1, sub_le_iff_le_add.1 this.2⟩⟩
      rw [pow_succ', mul_assoc]
      linarith
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  obtain ⟨a', b', hw, h'⟩ := key t
  obtain ⟨m, hm, n, hn, hd⟩ := decodeLog_mem (hL t) (hL (t + 1)) (gain γ₀ Δ (t + 1))
    (hT t) h'
  have hd := hd l hl
  rw [Nat.succ_eq_add_one, pow_succ', mul_assoc, logAmplitudes, abs_le]
  constructor <;> linarith [hd.1, hd.2, hm.1, hm.2, hn.1, hn.2]

/-- **The decoded logarithms stay bounded.** Let the residuals after frame zero be at most `A` in
absolute value, and let the logarithms for the harmonics of frame zero lie in an interval of length
`b - a`. Then the logarithms for the harmonics of frame `t ≥ 1` differ from the gain less half the
logarithm of the number of harmonics by at most `40 / 7 * A + 0.65 ^ t * (b - a)`. -/
theorem abs_logAmplitudes_sub_gain_le {A : ℝ} (hT : ∀ t, ∀ l ∈ Icc 1 (L (t + 1)), |T (t + 1) l| ≤ A)
    (h : ∀ l ∈ Icc 1 (L 0), x₀ l ∈ Set.Icc a b) {t : ℕ} (ht : t ≠ 0) {l : ℕ}
    (hl : l ∈ Icc 1 (L t)) :
    |logAmplitudes L T Δ x₀ γ₀ t l - (gain γ₀ Δ t - 0.5 * Real.logb 2 (L t))| ≤
      40 / 7 * A + 0.65 ^ t * (b - a) :=
  abs_logAmplitudes_sub_gain_le_of_abs_le hL T Δ hT h ht <| by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    exact hT t l hl

/-- **The difference of two decoders is a decoder for the differences**, up to a constant in each
frame. The two have the same numbers of harmonics. -/
theorem logAmplitudes_sub_logAmplitudes {t : ℕ} (ht : t ≠ 0) (l : ℕ) :
    logAmplitudes L T Δ x₀ γ₀ t l - logAmplitudes L T' Δ' y₀ γ₀' t l =
      logAmplitudes L (T - T') (Δ - Δ') (x₀ - y₀) (γ₀ - γ₀') t l + 0.5 * Real.logb 2 (L t) := by
  have step (t : ℕ) (r : ℝ) (l : ℕ) (hr : logAmplitudes L T Δ x₀ γ₀ t -
      logAmplitudes L T' Δ' y₀ γ₀' t = fun l =>
        logAmplitudes L (T - T') (Δ - Δ') (x₀ - y₀) (γ₀ - γ₀') t l + r) :
      logAmplitudes L T Δ x₀ γ₀ (t + 1) l - logAmplitudes L T' Δ' y₀ γ₀' (t + 1) l =
        logAmplitudes L (T - T') (Δ - Δ') (x₀ - y₀) (γ₀ - γ₀') (t + 1) l +
          0.5 * Real.logb 2 (L (t + 1)) := by
    rw [logAmplitudes, logAmplitudes, decodeLog_sub_decodeLog, hr,
      decodeLog_add_const_right _ (hL _), gain_sub_gain]
    rfl
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  induction t generalizing l with
  | zero => exact step 0 0 l (by simp only [add_zero]; rfl)
  | succ t ih => exact step (t + 1) _ l (funext fun l => ih l t.succ_ne_zero)

/-- **Errors do not build up.** Let the residuals of two decoders for the harmonics of each frame
differ by at most `τ`, and the differential gains by at most `δ`. Let the differences of the
logarithms for the harmonics of frame zero lie in an interval of length `b - a`. Then the logarithms
for frame `t ≥ 1` differ by at most `40 / 7 * τ + 2 * δ`, plus two terms for the different starts,
which die out. This holds at each index where the residuals of frame `t` differ by at most `τ`, so
for all harmonics. The two decoders have the same numbers of harmonics, which may change in every
frame. -/
theorem abs_logAmplitudes_sub_le_of_residual {τ δ : ℝ}
    (hT : ∀ t, ∀ l ∈ Icc 1 (L (t + 1)), |T (t + 1) l - T' (t + 1) l| ≤ τ)
    (hΔ : ∀ t, |Δ (t + 1) - Δ' (t + 1)| ≤ δ)
    (h : ∀ l ∈ Icc 1 (L 0), x₀ l - y₀ l ∈ Set.Icc a b) {t : ℕ} (ht : t ≠ 0) {l : ℕ}
    (hl : |T t l - T' t l| ≤ τ) :
    |logAmplitudes L T Δ x₀ γ₀ t l - logAmplitudes L T' Δ' y₀ γ₀' t l| ≤
      40 / 7 * τ + 2 * δ + 0.65 ^ t * (b - a) + 0.5 ^ t * |γ₀ - γ₀'| := by
  have h1 := abs_logAmplitudes_sub_gain_le_of_abs_le hL (T - T') (Δ - Δ') (x₀ := x₀ - y₀)
    (γ₀ := γ₀ - γ₀') hT h ht hl
  have h2 := abs_gain_le (γ₀ := γ₀ - γ₀') (Δ - Δ') hΔ t
  rw [logAmplitudes_sub_logAmplitudes hL T T' Δ Δ' ht]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The decoder recovers from errors.** Let the differences of the logarithms for the harmonics of
frame zero lie in an interval of length `b - a`, and let the two decoders then receive the same
frames, each with at least one harmonic. Then the logarithms for frame `t ≥ 1` differ by at most
`0.65 ^ t` times this length plus `0.5 ^ t` times the difference of the gains. The number of
harmonics may change in every frame. -/
theorem abs_logAmplitudes_sub_le (h : ∀ l ∈ Icc 1 (L 0), x₀ l - y₀ l ∈ Set.Icc a b) {t : ℕ}
    (ht : t ≠ 0) (l : ℕ) :
    |logAmplitudes L T Δ x₀ γ₀ t l - logAmplitudes L T Δ y₀ γ₀' t l| ≤
      0.65 ^ t * (b - a) + 0.5 ^ t * |γ₀ - γ₀'| := by
  simpa using abs_logAmplitudes_sub_le_of_residual hL T T Δ Δ (γ₀ := γ₀) (γ₀' := γ₀')
    (τ := 0) (δ := 0) (by simp) (by simp) h ht (l := l) (by simp)

end Cslib.HalfRate
