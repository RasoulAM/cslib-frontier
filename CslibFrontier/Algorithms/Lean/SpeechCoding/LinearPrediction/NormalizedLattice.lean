/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.Levinson

/-!
# The normalized lattice filter

A synthesis filter with given reflection coefficients can be built in different ways. All have the
same output while the coefficients stay the same, but not when they change. In the normalized
lattice, each stage is a rotation: it takes the signal from the stage above and a stored value, and
it gives the signal for the stage below and a new stored value.

This file defines the filter with coefficients that can change at each sample. A rotation keeps the
energy, so the filter keeps the energy of its input until it leaves at the top. If all coefficients
stay at a distance from 1 and -1, the output is bounded for each bounded input. The bound depends
on this distance, but not on how the coefficients change. If the coefficients do not change, the
filter of the step-up procedure turns the output into the input times a constant.

## Main definitions

* `Cslib.LinearPrediction.Lattice.next`: one sample of the filter, with the output and the next
  stored values.
* `Cslib.LinearPrediction.Lattice.state`, `Cslib.LinearPrediction.Lattice.response`: the stored
  values and the output over time.

## Main results

* `Cslib.LinearPrediction.Lattice.sum_next_sq`: the energy balance of one sample.
* `Cslib.LinearPrediction.Lattice.exists_abs_response_le`: the output is bounded, uniformly in the
  coefficients.
* `Cslib.LinearPrediction.Lattice.filter_response`: with constant coefficients, the filter
  `Cslib.LinearPrediction.stepUp` turns the output into the input times the gain `∏ √(1 - kᵢ²)`.

## Implementation notes

* The stages are numbered from 0, from the output to the input. Of the values that `next` gives for
  `m` stages, the values 0 to `m - 1` are stored, and the value `m` leaves the filter.
* The sources give the rotation of one stage. The chain of stages with one delay for each stage is
  the normalized ladder filter of Gray and Markel, written out here.
* The energy balance alone bounds the output only for inputs with finite energy. The bound for all
  bounded inputs uses a weighted energy that decreases by a fixed factor at each sample. The
  sources do not state it in this form.

## References

* [J. O. Smith, *Physical Audio Signal Processing*][Smith2010], Appendix C, "Normalized Scattering
  Junctions", for the rotation with coefficients that depend on the time (Figure C.22).
* [J. O. Smith and D. Rocchesso, *Aspects of Digital Waveguide Networks for Acoustic Modeling
  Applications*][SmithRocchesso1997], Section 4.1 (p. 19), for the energy. The paper credits the
  filter to Gray and Markel.
-/

@[expose] public section

open Finset Polynomial

namespace Cslib.LinearPrediction.Lattice

variable {k g : ℕ → ℝ} {κ : ℝ}

/-- One sample of the normalized lattice filter with `m` stages, for the input `f`, the reflection
coefficients `k 0`, …, `k (m - 1)` and the stored values `g 0`, …, `g (m - 1)`. The value 0 is the
output, and the value `i + 1` comes from the stage `i`. For `i > m` the value is the output again.
A stage is a rotation only if `|k i| ≤ 1`: for other coefficients the square root is 0. -/
noncomputable def next (k g : ℕ → ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0, f, _ => f
  | m + 1, f, i =>
    if i = m + 1 then k m * f + √(1 - k m ^ 2) * g m
    else next k g m (√(1 - k m ^ 2) * f - k m * g m) i

/-- The stored values before the sample `n`, for a filter with `M` stages, the coefficients `k n`
at the sample `n`, the input `u` and the stored values `g` at the start. Only the values with an
index less than `M` are stored; the others have no effect on the filter. -/
noncomputable def state (k : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (M : ℕ) (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => g
  | n + 1 => next (k n) (state k u M g n) M (u n)

/-- The output at the sample `n`. If `M` is not 0, it is also a stored value for the next sample. -/
noncomputable def response (k : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (M : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  state k u M g (n + 1) 0

private theorem sum_next_succ (w : ℕ → ℝ) (m : ℕ) (f : ℝ) :
    ∑ i ∈ range (m + 2), w i * next k g (m + 1) f i ^ 2 =
      ∑ i ∈ range (m + 1), w i * next k g m (√(1 - k m ^ 2) * f - k m * g m) i ^ 2 +
        w (m + 1) * (k m * f + √(1 - k m ^ 2) * g m) ^ 2 := by
  rw [sum_range_succ]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [next, ite_eq_right (by have := mem_range.1 hi; omega)]
  · simp [next]

/-- **The energy balance.** The energy of the input and of the stored values is the energy of the
new values. This holds for all reflection coefficients of magnitude at most 1. -/
theorem sum_next_sq (m : ℕ) (hk : ∀ i < m, |k i| ≤ 1) (f : ℝ) :
    ∑ i ∈ range (m + 1), next k g m f i ^ 2 = f ^ 2 + ∑ i ∈ range m, g i ^ 2 := by
  induction m generalizing f with
  | zero => simp [next]
  | succ m ih =>
    have h := sum_next_succ (k := k) (g := g) (fun _ => 1) m f
    simp only [one_mul] at h
    have hs := Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 (hk m (by omega))))
    rw [h, ih (fun i hi => hk i (by omega)), sum_range_succ]
    linear_combination (f ^ 2 + g m ^ 2) * hs

/-- There are weights for which the energy of the new values is at most a constant times that of
the input and a factor less than 1 times that of the stored values. The weights and the factor
depend only on the bound `κ` of the coefficients. The weight of the value `m` is `1 - δ` times the
constant, so that a further stage can be added. -/
private theorem exists_weights (hκ : κ < 1) (h0 : 0 ≤ κ) (m : ℕ) : ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ (w : ℕ → ℝ) (v ρ : ℝ), (∀ i, 0 < w i) ∧ 0 < v ∧ 0 ≤ ρ ∧ ρ < 1 ∧ w m = (1 - δ) * v ∧
      ∀ (k g : ℕ → ℝ) (f : ℝ), (∀ i < m, |k i| ≤ κ) →
        ∑ i ∈ range (m + 1), w i * next k g m f i ^ 2 ≤
          v * f ^ 2 + ρ * ∑ i ∈ range m, w i * g i ^ 2 := by
  induction m with
  | zero =>
    intro δ h1 h2
    refine ⟨fun _ => 1 - δ, 1, 0, fun _ => by linarith, one_pos, le_rfl, one_pos, by ring, ?_⟩
    intro k g f _
    simp only [zero_add, sum_range_one, next, range_zero, sum_empty, mul_zero, add_zero]
    nlinarith [sq_nonneg f]
  | succ m ih =>
    intro δ h1 h2
    have hq : 0 < 1 - κ ^ 2 := by nlinarith
    set η := δ / 2 * (1 - κ ^ 2) / 2 with hη
    have hη0 : 0 < η := by positivity
    have hη1 : η < 1 := by nlinarith [sq_nonneg κ]
    obtain ⟨w, v, ρ, hw, hv, hρ0, hρ1, hwm, H⟩ := ih (η / 2) (by linarith) (by linarith)
    have hd : 0 < 1 - η / 2 := by linarith
    refine ⟨Function.update w (m + 1) ((1 - δ) * ((1 + δ / 2) * v)), (1 + δ / 2) * v,
      max ρ ((1 - η) / (1 - η / 2)), fun i => ?_, by positivity, hρ0.trans (le_max_left _ _),
      max_lt hρ1 ((div_lt_one hd).2 (by linarith)), by simp, fun k g f hk => ?_⟩
    · rcases eq_or_ne i (m + 1) with rfl | hi
      · simpa using mul_pos (sub_pos.2 h2) (by positivity : 0 < (1 + δ / 2) * v)
      · simpa [hi] using hw i
    · have hk1 : k m ^ 2 ≤ κ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hk m (by omega)) 2
      have hs : √(1 - k m ^ 2) ^ 2 = 1 - k m ^ 2 := Real.sq_sqrt (by linarith)
      have e1 : ∀ i ∈ range (m + 1), Function.update w (m + 1) ((1 - δ) * ((1 + δ / 2) * v)) i
          = w i := fun i hi => Function.update_of_ne (by have := mem_range.1 hi; omega) _ _
      have e2 (a : ℕ → ℝ) : ∑ i ∈ range (m + 1),
          Function.update w (m + 1) ((1 - δ) * ((1 + δ / 2) * v)) i * a i =
            ∑ i ∈ range (m + 1), w i * a i := sum_congr rfl fun i hi => by rw [e1 i hi]
      rw [sum_next_succ, e2, e2, Function.update_self, sum_range_succ (fun i => w i * g i ^ 2)]
      have h := H k g (√(1 - k m ^ 2) * f - k m * g m) fun i hi => hk i (by omega)
      set c := √(1 - k m ^ 2)
      set r := k m * f + c * g m with hr
      have hg : η * g m ^ 2 ≤ δ / 2 * (r ^ 2 + f ^ 2) := by
        have h3 : (1 - κ ^ 2) * g m ^ 2 ≤ 2 * (r ^ 2 + f ^ 2) := by
          have h4 : c ^ 2 * g m ^ 2 ≤ 2 * r ^ 2 + 2 * (k m ^ 2 * f ^ 2) := by
            nlinarith [sq_nonneg (r + k m * f)]
          nlinarith [sq_nonneg (g m), sq_nonneg f, sq_nonneg κ]
        rw [hη]; nlinarith
      have hrot : (c * f - k m * g m) ^ 2 + r ^ 2 = f ^ 2 + g m ^ 2 := by
        rw [hr]; linear_combination (f ^ 2 + g m ^ 2) * hs
      have hmain : v * (c * f - k m * g m) ^ 2 + (1 - δ) * ((1 + δ / 2) * v) * r ^ 2 ≤
          (1 + δ / 2) * v * f ^ 2 + v * (1 - η) * g m ^ 2 := by
        have : (c * f - k m * g m) ^ 2 + (1 - δ) * (1 + δ / 2) * r ^ 2 ≤
            (1 + δ / 2) * f ^ 2 + (1 - η) * g m ^ 2 := by
          nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg r)]
        nlinarith
      have hS : 0 ≤ ∑ i ∈ range m, w i * g i ^ 2 :=
        sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
      have h5 := mul_le_mul_of_nonneg_right (le_max_left ρ ((1 - η) / (1 - η / 2))) hS
      have h6 : v * (1 - η) * g m ^ 2 ≤ max ρ ((1 - η) / (1 - η / 2)) * (w m * g m ^ 2) := by
        have h7 : v * (1 - η) * g m ^ 2 = (1 - η) / (1 - η / 2) * (w m * g m ^ 2) := by
          rw [hwm, div_mul_eq_mul_div, eq_div_iff hd.ne']; ring
        rw [h7]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (hw m).le (sq_nonneg _))
      linarith

/-- **The normalized lattice filter is stable for all changes of its coefficients in a fixed
range.** If the reflection coefficients have magnitude at most `κ < 1`, the output for a bounded
input is bounded. The bound depends only on `κ`, the number of stages and the bounds of the input
and of the stored values at the start. It is the same for all sequences of coefficients. -/
theorem exists_abs_response_le (hκ : κ < 1) (M : ℕ) (G U : ℝ) :
    ∃ B, ∀ (k : ℕ → ℕ → ℝ) (u g : ℕ → ℝ),
    (∀ n, ∀ i < M, |k n i| ≤ κ) → (∀ n, |u n| ≤ U) → (∀ i < M, |g i| ≤ G) →
      ∀ n, |response k u M g n| ≤ B := by
  obtain ⟨w, v, ρ, hw, hv, hρ0, hρ1, -, H⟩ :=
    exists_weights (max_lt hκ one_pos) (le_max_right κ 0) M (1 / 2) (by norm_num) (by norm_num)
  set E := ∑ i ∈ range M, w i * G ^ 2
  have hE : 0 ≤ E := sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  set C := E + v * U ^ 2 / (1 - ρ)
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  have hC : v * U ^ 2 + ρ * C ≤ C := by
    have : v * U ^ 2 / (1 - ρ) * (1 - ρ) = v * U ^ 2 := div_mul_cancel₀ _ h1ρ.ne'
    simp only [C]
    nlinarith
  refine ⟨√(C / w 0), fun k u g hk hu hg n => ?_⟩
  have step (n : ℕ) (h : ∑ i ∈ range M, w i * state k u M g n i ^ 2 ≤ C) :
      ∑ i ∈ range (M + 1), w i * state k u M g (n + 1) i ^ 2 ≤ C := by
    have h2 : u n ^ 2 ≤ U ^ 2 := sq_le_sq' (abs_le.1 (hu n)).1 (abs_le.1 (hu n)).2
    calc _ ≤ v * u n ^ 2 + ρ * ∑ i ∈ range M, w i * state k u M g n i ^ 2 :=
          H _ _ _ fun i hi => (hk n i hi).trans (le_max_left _ _)
      _ ≤ v * U ^ 2 + ρ * C := by gcongr
      _ ≤ C := hC
  have all (n : ℕ) : ∑ i ∈ range M, w i * state k u M g n i ^ 2 ≤ C := by
    induction n with
    | zero =>
      refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i).le).trans
        (le_add_of_nonneg_right (by positivity))
      exact sq_le_sq' (abs_le.1 (hg i (mem_range.1 hi))).1 (abs_le.1 (hg i (mem_range.1 hi))).2
    | succ n ih =>
      refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 M.le_succ) fun i _ _ =>
        mul_nonneg (hw i).le (sq_nonneg _)).trans (step n ih)
  refine Real.abs_le_sqrt ((le_div_iff₀' (hw 0)).2 ?_)
  exact (single_le_sum (f := fun i => w i * state k u M g (n + 1) i ^ 2)
    (fun i _ => mul_nonneg (hw i).le (sq_nonneg _)) (mem_range.2 M.succ_pos)).trans (step n (all n))

/-- With constant coefficients, the input of the stage `m - 1` and the value that leaves it are
filters of the output `y`, up to the gain. -/
private theorem prod_mul_eq_filter (y : ℤ → ℝ) (hy : ∀ n < 0, y n = 0) (m : ℕ) :
    (∀ i < m, |k i| ≤ 1) → ∀ (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ), (∀ i < m, g 0 i = 0) →
      (∀ n, ∀ i < m, g (n + 1) i = next k (g n) m (f n) i) →
      (∀ n : ℕ, y n = next k (g n) m (f n) 0) → ∀ n : ℕ,
        (∏ i ∈ range m, √(1 - k i ^ 2)) * f n = filter y n (stepUp k m) ∧
        (∏ i ∈ range m, √(1 - k i ^ 2)) * next k (g n) m (f n) m =
          filter y n ((stepUp k m).reflect m) := by
  induction m with
  | zero =>
    intro _ f g _ _ h n
    simp [stepUp, next, filter_eq_sum_range y n (m := 1) (A := 1) (by simp), h]
  | succ m ih =>
    intro hk f g h0 h1 h n
    have hs := Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 (hk m m.lt_succ_self)))
    have key := ih (fun i hi => hk i (by omega)) (fun n => √(1 - k m ^ 2) * f n - k m * g n m) g
      (fun i hi => h0 i (by omega))
      (fun n i hi => by rw [h1 n i (by omega), next, ite_eq_right (by omega)])
      (fun n => by rw [h n, next, ite_eq_right (by omega)])
    have hb : (∏ i ∈ range m, √(1 - k i ^ 2)) * g n m =
        filter y n ((stepUp k m).reflect (m + 1)) := by
      have hr : (stepUp k m).reflect (m + 1) = X * (stepUp k m).reflect m := by
        have h := reflect_mul (1 : ℝ[X]) (stepUp k m) (F := 1) (by simp) (natDegree_stepUp_le k m)
        rwa [one_mul, reflect_one, pow_one, add_comm] at h
      rw [hr, filter_X_mul]
      cases n with
      | zero =>
        rw [h0 m m.lt_succ_self, mul_zero, filter_eq_sum_range y _ (Nat.lt_succ_self _)]
        exact (sum_eq_zero fun i _ => by rw [hy _ (by push_cast; omega), smul_zero]).symm
      | succ n =>
        rw [h1 n m m.lt_succ_self, next, ite_eq_right (by omega), (key n).2]
        rw [Nat.cast_succ, add_sub_cancel_right]
    obtain ⟨h2, h3⟩ := key n
    rw [prod_range_succ]
    constructor
    · rw [stepUp, stepUpOnce, map_add, ← h2, ← smul_eq_C_mul, map_smul, ← hb, smul_eq_mul]
      ring
    · rw [reflect_stepUp_succ, map_add, ← hb, ← smul_eq_C_mul, map_smul, ← h2, smul_eq_mul, next,
        ite_eq_left rfl]
      linear_combination (∏ i ∈ range m, √(1 - k i ^ 2)) * g n m * hs

/-- **With constant coefficients the lattice is the synthesis filter.** If the stored values are 0
at the start, the prediction error filter `stepUp k M` turns the output of the lattice into its
input, up to the gain. The output is taken as 0 before the start. -/
theorem filter_response {M : ℕ} (hk : ∀ i < M, |k i| ≤ 1) (u : ℕ → ℝ) (n : ℕ) :
    filter (fun n : ℤ => if 0 ≤ n then response (fun _ => k) u M 0 n.toNat else 0) n (stepUp k M) =
      (∏ i ∈ range M, √(1 - k i ^ 2)) * u n :=
  ((prod_mul_eq_filter _ (fun n hn => ite_eq_right (by omega)) M hk u (state (fun _ => k) u M 0)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun n => by simp [response, state]) n).1).symm

end Cslib.LinearPrediction.Lattice
