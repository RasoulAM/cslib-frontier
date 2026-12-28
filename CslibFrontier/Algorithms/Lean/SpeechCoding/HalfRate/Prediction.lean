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
differential gains are bounded, so are the decoded gains and logarithms. Every frame has at least
one harmonic.

The logarithms are real numbers, and harmonics are numbered from one, as in the standard. All frames
are voice frames. The standard does not update the state in other frames, and it repeats a frame if
there are too many errors, which is not included.

## Main definitions

* `Cslib.HalfRate.decodeLog`: the logarithms of the amplitudes of one frame.
* `Cslib.HalfRate.gain`, `Cslib.HalfRate.logAmplitudes`: the gains and the logarithms of all frames.

## Main results

* `Cslib.HalfRate.mean_decodeLog`: the mean of the decoded logarithms.
* `Cslib.HalfRate.decodeLog_add_const`: a constant in the residuals has no effect.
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

private theorem gain_sub (γ₀ γ₀' : ℝ) (Δ : ℕ → ℝ) (t : ℕ) :
    gain γ₀ Δ t - gain γ₀' Δ t = 0.5 ^ t * (γ₀ - γ₀') := by
  induction t with
  | zero => simp [gain]
  | succ t ih => rw [gain, gain, pow_succ', mul_assoc, ← ih]; ring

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

/-- If the difference of the logarithms of the previous frame lies in an interval of length `w`,
then the difference of two decoded frames with the same residuals is within `0.65 w` of the
difference of the gains, and lies in an interval of length `0.65 w`. -/
private theorem decodeLog_sub_mem {L' L : ℕ} (hL' : 1 ≤ L') (hL : 1 ≤ L) (T : ℕ → ℝ) (γ γ' : ℝ)
    {x y : ℕ → ℝ} {a b : ℝ} (h : ∀ l ∈ Icc 1 L', x l - y l ∈ Set.Icc a b) :
    ∃ m ∈ Set.Icc a b, ∀ l, decodeLog L' L T γ x l - decodeLog L' L T γ' y l ∈
      Set.Icc (γ - γ' + 0.65 * (a - m)) (γ - γ' + 0.65 * (b - m)) := by
  obtain ⟨m, hm, n, hn, hd⟩ := decodeLog_mem (T := 0) (x := x - y) (A := 0) hL' hL (γ - γ')
    (by simp) h
  refine ⟨m, hm, fun l => ?_⟩
  have e : decodeLog L' L T γ x l - decodeLog L' L T γ' y l =
      decodeLog L' L 0 (γ - γ') (x - y) l - (γ - γ' - 0.5 * Real.logb 2 L) + (γ - γ') := by
    have hx : extendAmplitudes L' (x - y) = extendAmplitudes L' x - extendAmplitudes L' y := rfl
    simp only [decodeLog, hx, interpolate_sub, sum_sub_distrib, Pi.zero_apply, sum_const_zero]
    ring
  have := hd l (by simp)
  rw [e]
  constructor <;> linarith [this.1, this.2, hn.1, hn.2]

variable {L : ℕ → ℕ} (hL : ∀ t, 1 ≤ L t) (T : ℕ → ℕ → ℝ) (Δ : ℕ → ℝ) {x₀ y₀ : ℕ → ℝ} {γ₀ γ₀' : ℝ}
  {a b : ℝ} (h : ∀ l ∈ Icc 1 (L 0), x₀ l - y₀ l ∈ Set.Icc a b)

include hL h

/-- **The decoder recovers from errors.** Let the differences of the logarithms for the harmonics of
frame zero lie in an interval of length `b - a`, and let the two decoders then receive the same
frames, each with at least one harmonic. Then the logarithms for frame `t ≥ 1` differ by at most
`0.65 ^ t` times this length plus `0.5 ^ t` times the difference of the gains. The number of
harmonics may change in every frame. -/
theorem abs_logAmplitudes_sub_le {t : ℕ} (ht : t ≠ 0) (l : ℕ) :
    |logAmplitudes L T Δ x₀ γ₀ t l - logAmplitudes L T Δ y₀ γ₀' t l| ≤
      0.65 ^ t * (b - a) + 0.5 ^ t * |γ₀ - γ₀'| := by
  have key (t : ℕ) : ∃ a' b', b' - a' = 0.65 ^ t * (b - a) ∧ ∀ l ∈ Icc 1 (L t),
      logAmplitudes L T Δ x₀ γ₀ t l - logAmplitudes L T Δ y₀ γ₀' t l ∈ Set.Icc a' b' := by
    induction t with
    | zero => exact ⟨a, b, by simp, h⟩
    | succ t ih =>
      obtain ⟨a', b', hw, h'⟩ := ih
      obtain ⟨m, -, hm⟩ := decodeLog_sub_mem (hL t) (hL (t + 1)) (T (t + 1))
        (gain γ₀ Δ (t + 1)) (gain γ₀' Δ (t + 1)) h'
      exact ⟨_, _, by rw [pow_succ', mul_assoc, ← hw]; ring, fun l _ => hm l⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  obtain ⟨a', b', hw, h'⟩ := key t
  obtain ⟨m, hm, hd⟩ := decodeLog_sub_mem (hL t) (hL (t + 1)) (T (t + 1))
    (gain γ₀ Δ (t + 1)) (gain γ₀' Δ (t + 1)) h'
  have hd := hd l
  have hg : |gain γ₀ Δ (t + 1) - gain γ₀' Δ (t + 1)| = 0.5 ^ (t + 1) * |γ₀ - γ₀'| := by
    rw [gain_sub, abs_mul, abs_of_pos (by positivity)]
  rw [Nat.succ_eq_add_one, ← hg, pow_succ', mul_assoc, ← hw, logAmplitudes, logAmplitudes, abs_le]
  have h1 := neg_abs_le (gain γ₀ Δ (t + 1) - gain γ₀' Δ (t + 1))
  have h2 := le_abs_self (gain γ₀ Δ (t + 1) - gain γ₀' Δ (t + 1))
  constructor <;> linarith [hd.1, hd.2, hm.1, hm.2]

omit hL h in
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

omit h in
/-- **The decoded logarithms stay bounded.** Let the residuals after frame zero be at most `A` in
absolute value, and let the logarithms for the harmonics of frame zero lie in an interval of length
`b - a`. Then the logarithms for the harmonics of frame `t ≥ 1` differ from the gain less half the
logarithm of the number of harmonics by at most `40 / 7 * A + 0.65 ^ t * (b - a)`. -/
theorem abs_logAmplitudes_sub_gain_le {A : ℝ} (hT : ∀ t, ∀ l ∈ Icc 1 (L (t + 1)), |T (t + 1) l| ≤ A)
    (h : ∀ l ∈ Icc 1 (L 0), x₀ l ∈ Set.Icc a b) {t : ℕ} (ht : t ≠ 0) {l : ℕ}
    (hl : l ∈ Icc 1 (L t)) :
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
  have hd := hd l (hT _ l hl)
  rw [Nat.succ_eq_add_one, pow_succ', mul_assoc, logAmplitudes, abs_le]
  constructor <;> linarith [hd.1, hd.2, hm.1, hm.2, hn.1, hn.2]

end Cslib.HalfRate
