/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.Levinson
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringSequence
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Linear prediction from the infinite past

The best prediction of `x n` from all earlier values is the projection onto the closed span of the
past. The prediction error is the innovation of the sequence at the time `n`. Innovations at
different times are orthogonal, and for a stationary sequence they all have the same norm, so they
are white noise. The mean squared errors of the finite memory predictors decrease to the mean
square of the innovation.

## Main definitions

* `Cslib.LinearPrediction.past`: the closed span of the earlier values.
* `Cslib.LinearPrediction.innovation`: the error of the best prediction from the past.

## Main results

* `Cslib.LinearPrediction.norm_innovation_le`: no prediction from the past has a smaller error.
* `Cslib.LinearPrediction.eq_innovation_of_whitening`: a causally invertible whitening filter gives
  the innovation.
* `Cslib.LinearPrediction.HasAutocorrelation.innovation`: the innovation is white noise.
* `Cslib.LinearPrediction.HasAutocorrelation.tendsto_error_levinson`: the errors of the
  Levinson-Durbin recursion converge to the infinite memory error.
* `Cslib.LinearPrediction.HasAutocorrelation.notMem_past_iff`: purely nondeterministic sequences.
* `Cslib.LinearPrediction.HasAutocorrelation.filter_eq_innovation`: a minimum delay filter with a
  white output gives the innovation.
* `Cslib.LinearPrediction.HasAutocorrelation.add_eq_innovation_iff`: the Wiener-Hopf equations.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §4.8
  and §4.9
-/

public section

open Filter Polynomial Set Submodule
open scoped InnerProductSpace Topology

namespace Cslib.LinearPrediction

section Innovation

variable (𝕜 : Type*) {E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Preorder ι] (x : ι → E)

/-- The closed span of the values of `x` before the time `n`. -/
@[expose] def past (n : ι) : Submodule 𝕜 E :=
  (span 𝕜 (x '' Iio n)).topologicalClosure

variable {x} in
theorem mem_past {m n : ι} (h : m < n) : x m ∈ past 𝕜 x n :=
  le_topologicalClosure _ (subset_span (mem_image_of_mem x h))

theorem past_mono : Monotone (past 𝕜 x) := fun _ _ h =>
  topologicalClosure_mono (span_mono (image_mono (Iio_subset_Iio h)))

variable {𝕜 x} in
/-- A vector is orthogonal to the past if it is orthogonal to every earlier value. -/
theorem inner_eq_zero_of_mem_past {n : ι} {v y : E} (h : ∀ m < n, ⟪x m, v⟫_𝕜 = 0)
    (hy : y ∈ past 𝕜 x n) : ⟪y, v⟫_𝕜 = 0 := by
  have hs : span 𝕜 (x '' Iio n) ≤ (𝕜 ∙ v)ᗮ := span_le.2 <| by
    rintro _ ⟨m, hm, rfl⟩
    exact mem_orthogonal_singleton_iff_inner_left.2 (h m hm)
  exact mem_orthogonal_singleton_iff_inner_left.1
    (topologicalClosure_minimal _ hs (isClosed_orthogonal _) hy)

instance [CompleteSpace E] (n : ι) : (past 𝕜 x n).HasOrthogonalProjection :=
  inferInstanceAs ((span 𝕜 (x '' Iio n)).topologicalClosure.HasOrthogonalProjection)

/-- The error of the best prediction of `x n` from the past. -/
@[expose] noncomputable def innovation (n : ι) [(past 𝕜 x n).HasOrthogonalProjection] : E :=
  x n - (past 𝕜 x n).starProjection (x n)

theorem sub_innovation_mem_past (n : ι) [(past 𝕜 x n).HasOrthogonalProjection] :
    x n - innovation 𝕜 x n ∈ past 𝕜 x n := by
  rw [innovation, sub_sub_cancel]
  exact starProjection_apply_mem _ _

variable {𝕜 x} in
theorem inner_innovation_right {n : ι} [(past 𝕜 x n).HasOrthogonalProjection] {y : E}
    (hy : y ∈ past 𝕜 x n) : ⟪y, innovation 𝕜 x n⟫_𝕜 = 0 :=
  (mem_orthogonal _ _).1 (sub_starProjection_mem_orthogonal _) y hy

variable {𝕜 x} in
/-- The innovation is the only error of a prediction from the past that is orthogonal to the
earlier values. -/
theorem eq_innovation {n : ι} [(past 𝕜 x n).HasOrthogonalProjection] {v : E}
    (hv : x n - v ∈ past 𝕜 x n) (h : ∀ m < n, ⟪x m, v⟫_𝕜 = 0) : v = innovation 𝕜 x n := by
  rw [innovation, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
  refine eq_starProjection_of_mem_of_inner_eq_zero hv fun y hy => ?_
  rw [sub_sub_cancel, inner_eq_zero_symm]
  exact inner_eq_zero_of_mem_past h hy

variable {𝕜 x} in
/-- **The best prediction from the infinite past**: no prediction from the past has a smaller
error. -/
theorem norm_innovation_le {n : ι} [(past 𝕜 x n).HasOrthogonalProjection] {y : E}
    (hy : y ∈ past 𝕜 x n) : ‖innovation 𝕜 x n‖ ≤ ‖x n - y‖ := by
  simpa only [innovation, dist_eq_norm] using
    (dist_starProjection_eq_infDist _ (x n)).trans_le (Metric.infDist_le_dist_of_mem hy)

/-- The error is zero exactly if the value is determined by the past. -/
theorem innovation_eq_zero_iff (n : ι) [(past 𝕜 x n).HasOrthogonalProjection] :
    innovation 𝕜 x n = 0 ↔ x n ∈ past 𝕜 x n := by
  refine ⟨fun h => by simpa [h] using sub_innovation_mem_past 𝕜 x n, fun h => ?_⟩
  simpa using norm_innovation_le h

/-- **An innovation is orthogonal to the earlier innovations.** -/
theorem inner_innovation_innovation {m n : ι} [(past 𝕜 x m).HasOrthogonalProjection]
    [(past 𝕜 x n).HasOrthogonalProjection] (h : m < n) :
    ⟪innovation 𝕜 x m, innovation 𝕜 x n⟫_𝕜 = 0 :=
  inner_innovation_right <| by
    simpa using sub_mem (mem_past 𝕜 h) (past_mono 𝕜 x h.le (sub_innovation_mem_past 𝕜 x m))

variable {𝕜 x} in
/-- **A causally invertible whitening filter gives the innovation.** The value `e n` is the error
of some prediction from the past and is orthogonal to the earlier values of `e`, and each earlier
value `x m` is in the closed span of the values of `e` before the time `n`. -/
theorem eq_innovation_of_whitening {n : ι} [(past 𝕜 x n).HasOrthogonalProjection] {e : ι → E}
    (he : x n - e n ∈ past 𝕜 x n) (hw : ∀ m < n, ⟪e m, e n⟫_𝕜 = 0)
    (hx : ∀ m < n, x m ∈ past 𝕜 e n) : e n = innovation 𝕜 x n :=
  eq_innovation he fun m hm => inner_eq_zero_of_mem_past hw (hx m hm)

end Innovation

section Recurrence

open LinearRecurringSeq

/-- A sequence that tends to zero and solves the recursion of a polynomial without zeros in the open
unit disc is zero. -/
private theorem eq_zero_of_aeval_shift (B : ℂ[X]) (hB : ∀ w : ℂ, ‖w‖ < 1 → B.eval w ≠ 0)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (h : aeval shift B c = 0) : c = 0 := by
  induction hd : B.natDegree generalizing B with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero hd] at h hB
    have h0 : B.coeff 0 ≠ 0 := by simpa using hB 0 (by simp)
    simpa [h0] using h
  | succ d ih =>
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root B fun h0 => by
      have := natDegree_eq_zero_iff_degree_le_zero.2 h0.le
      lia
    have hz1 : 1 ≤ ‖z‖ := not_lt.1 fun hlt => hB z hlt hz
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hz
    have hQ0 : Q ≠ 0 := by rintro rfl; simp at hd
    refine ih Q (fun w hw h0 => hB w hw (by rw [eval_mul, h0, mul_zero])) ?_ ?_
    · set e := aeval shift Q c with he
      have hs (j : ℕ) : e (j + 1) = z * e j := by
        have := congrFun h j
        rw [map_mul, mul_apply_eq_comp, ← he] at this
        have h1 : shift e j = e (j + 1) := by simpa using shift_pow_apply 1 e j
        simpa [h1, sub_eq_zero] using this
      have hk (j k : ℕ) : e (j + k) = z ^ k * e j := by
        induction k with
        | zero => simp
        | succ k ih => rw [← add_assoc, hs, ih]; ring
      have he0 : Tendsto e atTop (𝓝 0) := by
        have h1 := tendsto_finsetSum (Finset.range (Q.natDegree + 1)) fun k _ =>
          ((tendsto_add_atTop_iff_nat k).2 hc).const_mul (Q.coeff k)
        simp only [mul_zero, Finset.sum_const_zero] at h1
        exact h1.congr fun j => by rw [he, aeval_shift_apply]
      funext j
      have h1 := ((tendsto_add_atTop_iff_nat j).2 he0).norm
      rw [norm_zero] at h1
      refine norm_le_zero_iff.1 (ge_of_tendsto' h1 fun k => ?_)
      rw [add_comm, hk, norm_mul, norm_pow]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz1)
    · rw [natDegree_mul (X_sub_C_ne_zero z) hQ0, natDegree_X_sub_C] at hd
      lia

end Recurrence

/-- The distance from the output of a filter with constant coefficient one to the innovation. -/
theorem norm_filter_sub_innovation_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℤ → E} {P : ℝ[X]} (h0 : P.coeff 0 = 1) (n : ℤ)
    [(past ℝ x n).HasOrthogonalProjection] :
    ‖filter x n P - innovation ℝ x n‖ ^ 2 = ‖filter x n P‖ ^ 2 - ‖innovation ℝ x n‖ ^ 2 := by
  have h1 : filter x n P - innovation ℝ x n ∈ past ℝ x n := by
    have h2 : x n - filter x n P ∈ past ℝ x n := by
      rw [filter_eq_sum_range x n P.natDegree.lt_succ_self, Finset.sum_range_succ', h0, one_smul,
        Nat.cast_zero, sub_zero, sub_add_cancel_right]
      exact neg_mem (sum_mem fun k _ => Submodule.smul_mem _ _ (mem_past ℝ (by lia)))
    simpa using sub_mem (sub_innovation_mem_past ℝ x n) h2
  have h2 : ⟪filter x n P - innovation ℝ x n, innovation ℝ x n⟫_ℝ = 0 :=
    inner_innovation_right h1
  have h3 := norm_add_sq_real (filter x n P - innovation ℝ x n) (innovation ℝ x n)
  rw [sub_add_cancel, h2] at h3
  linarith

namespace HasAutocorrelation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ℤ → E} {r : ℤ → ℝ}

/-- The `m` values before the time `n`. -/
private def window (x : ℤ → E) (n : ℤ) (m : ℕ) : Submodule ℝ E :=
  span ℝ (x '' Ico (n - m) n)

private instance (n : ℤ) (m : ℕ) : FiniteDimensional ℝ (window x n m) :=
  FiniteDimensional.span_of_finite ℝ ((finite_Ico _ _).image x)

private theorem window_mono (n : ℤ) : Monotone (window x n) := fun _ _ h =>
  span_mono (image_mono (Ico_subset_Ico_left (by lia)))

private theorem closure_iSup_window (n : ℤ) :
    (⨆ m, window x n m).topologicalClosure = past ℝ x n := by
  have h : ⋃ m : ℕ, Ico (n - m) n = Iio n := by
    ext k
    simp only [mem_iUnion, mem_Ico, mem_Iio]
    exact ⟨fun ⟨_, hk⟩ => hk.2, fun hk => ⟨(n - k).toNat, by lia⟩⟩
  simp only [window, ← span_iUnion, ← image_iUnion, h, past]

/-- The prediction of a filter with the coefficient one at lag zero is made of earlier values. -/
private theorem sub_filter_mem {n : ℤ} {A : ℝ[X]} (h0 : A.coeff 0 = 1) {W : Submodule ℝ E}
    (hW : ∀ k < A.natDegree, x (n - (k + 1 : ℕ)) ∈ W) : x n - filter x n A ∈ W := by
  rw [filter_eq_sum_range x n A.natDegree.lt_succ_self, Finset.sum_range_succ', h0, one_smul,
    Nat.cast_zero, sub_zero, sub_add_cancel_right]
  exact neg_mem (sum_mem fun k hk => smul_mem _ _ (hW k (Finset.mem_range.1 hk)))

/-- The error with memory `m` is the projection error for the window. -/
private theorem filter_levinson_eq (h : HasAutocorrelation x r) (n : ℤ) (m : ℕ) :
    filter x n (levinson r m).poly = x n - (window x n m).starProjection (x n) := by
  have hs : ∀ j ∈ Finset.Icc 1 m, x (n - j) ∈ window x n m := fun j hj =>
    subset_span (mem_image_of_mem x (by rw [Finset.mem_Icc] at hj; rw [mem_Ico]; lia))
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
  refine eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · have hd := natDegree_levinson_le r m
    exact sub_filter_mem (coeff_zero_levinson r m) fun k hk =>
      hs _ (by rw [Finset.mem_Icc]; lia)
  · intro w hw
    rw [sub_sub_cancel]
    refine mem_orthogonal_singleton_iff_inner_right.1 (span_le.2 ?_ hw)
    rintro _ ⟨k, hk, rfl⟩
    rw [mem_Ico] at hk
    refine mem_orthogonal_singleton_iff_inner_right.2 ?_
    have := (h.levinson_spec m).2 (n - k).toNat (by rw [Finset.mem_Icc]; lia)
    rw [← h.inner_filter n] at this
    rwa [show n - ((n - k).toNat : ℤ) = k by lia] at this

/-- **The finite memory errors converge to the infinite memory error.** -/
theorem tendsto_error_levinson (h : HasAutocorrelation x r) (n : ℤ)
    [(past ℝ x n).HasOrthogonalProjection] :
    Tendsto (fun m => (levinson r m).error) atTop (𝓝 (‖innovation ℝ x n‖ ^ 2)) := by
  have : (⨆ m, window x n m).topologicalClosure.HasOrthogonalProjection := by
    rwa [closure_iSup_window]
  have hp := starProjection_tendsto_closure_iSup (window x n) (window_mono n) (x n)
  simp only [closure_iSup_window] at hp
  refine (((tendsto_const_nhds (x := x n)).sub hp).norm.pow 2).congr fun m => ?_
  rw [← h.filter_levinson_eq, (h.levinson_spec m).1]

/-- The infinite memory error is a lower bound of the finite memory errors. -/
theorem norm_innovation_sq_le (h : HasAutocorrelation x r) (n : ℤ)
    [(past ℝ x n).HasOrthogonalProjection] (m : ℕ) :
    ‖innovation ℝ x n‖ ^ 2 ≤ (levinson r m).error :=
  h.antitone_error_levinson.le_of_tendsto (h.tendsto_error_levinson n) m

/-- **Purely nondeterministic sequences**: the value at the time `n` is not determined by the past
exactly if the finite memory errors have a positive lower bound. A deterministic component is
allowed, unlike in other uses of the name. -/
theorem notMem_past_iff (h : HasAutocorrelation x r) (n : ℤ) :
    x n ∉ past ℝ x n ↔ ∃ c > 0, ∀ m, c ≤ (levinson r m).error := by
  refine ⟨fun h0 => ?_, fun ⟨c, h0, hc⟩ hx => ?_⟩
  · by_contra! hc
    refine h0 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨m, hm⟩ := hc (ε ^ 2) (by positivity)
    have hw : window x n m ≤ span ℝ (x '' Iio n) := span_mono (image_mono Ico_subset_Iio_self)
    refine ⟨(window x n m).starProjection (x n), hw (starProjection_apply_mem _ _), ?_⟩
    rw [dist_eq_norm, ← h.filter_levinson_eq]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rwa [(h.levinson_spec m).1])
  · rw [← closure_iSup_window] at hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (√c) (Real.sqrt_pos.2 h0)
    obtain ⟨m, hm⟩ := (mem_iSup_of_directed _ (window_mono n).directed_le).1 hy
    have h1 : √c ≤ ‖filter x n (levinson r m).poly‖ :=
      Real.sqrt_le_iff.2 ⟨norm_nonneg _, by rw [(h.levinson_spec m).1]; exact hc m⟩
    rw [h.filter_levinson_eq, ← dist_eq_norm, dist_starProjection_eq_infDist] at h1
    exact (h1.trans (Metric.infDist_le_dist_of_mem hm)).not_gt hxy

/-- **The innovation of a stationary sequence is white noise.** -/
theorem innovation [∀ n, (past ℝ x n).HasOrthogonalProjection] (h : HasAutocorrelation x r) :
    HasAutocorrelation (fun n => LinearPrediction.innovation ℝ x n)
      (Pi.single 0 (‖LinearPrediction.innovation ℝ x 0‖ ^ 2)) := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [inner_innovation_innovation ℝ x hij, Pi.single_eq_of_ne (by lia)]
  · rw [sub_self, Pi.single_eq_same, real_inner_self_eq_norm_sq]
    exact tendsto_nhds_unique (h.tendsto_error_levinson i) (h.tendsto_error_levinson 0)
  · rw [real_inner_comm, inner_innovation_innovation ℝ x hij, Pi.single_eq_of_ne (by lia)]

/-- **A minimum delay whitening filter is optimal**: if the output of a filter without zeros in the
open unit disc of the delay and with the coefficient one at lag zero is orthogonal to its own
earlier values, then it is the error of the best prediction from the infinite past. A zero on the
unit circle is allowed, but then the output is zero. -/
theorem filter_eq_innovation (h : HasAutocorrelation x r) {A : ℝ[X]} (h0 : A.coeff 0 = 1)
    (hA : ∀ w : ℂ, ‖w‖ < 1 → aeval w A ≠ 0) {n : ℤ} [(past ℝ x n).HasOrthogonalProjection]
    (hw : ∀ m < n, ⟪filter x m A, filter x n A⟫_ℝ = 0) :
    filter x n A = LinearPrediction.innovation ℝ x n := by
  have hi (i j : ℤ) : ⟪filter x i A, filter x j A⟫_ℝ =
      ∑ k ∈ Finset.range (A.natDegree + 1), A.coeff k * filter r (i - j + k) A := by
    rw [filter_eq_sum_range x j A.natDegree.lt_succ_self, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, ← h.inner_filter i]
    congr 3; ring
  have hw' {i j : ℤ} (hij : i < j) : ⟪filter x i A, filter x j A⟫_ℝ = 0 := by
    have := hw (n - (j - i)) (by lia)
    rwa [hi, show n - (j - i) - n = i - j by ring, ← hi] at this
  -- the outputs are orthogonal and have the same norm, so Bessel's inequality applies
  have hlim : Tendsto (fun j : ℕ => filter r (j + 1) A) atTop (𝓝 0) := by
    set c := ‖filter x 0 A‖
    have hn (m : ℤ) : ‖filter x m A‖ = c := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, hi, hi, sub_self, sub_self]
    have hin (j : ℕ) : ⟪filter x (j + 1) A, x 0⟫_ℝ = filter r (j + 1) A := by
      simpa using h.inner_filter (j + 1) (j + 1) A
    rcases eq_or_ne c 0 with hc | hc
    · refine tendsto_const_nhds.congr fun j => ?_
      rw [← hin, norm_eq_zero.1 ((hn _).trans hc), inner_zero_left]
    · have ho : Orthonormal ℝ fun j : ℕ => c⁻¹ • filter x (j + 1) A := by
        refine ⟨fun j => ?_, fun i j hij => ?_⟩
        · rw [norm_smul, hn, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hc]
        · dsimp only
          rw [real_inner_smul_left, real_inner_smul_right]
          rcases hij.lt_or_gt with hij | hij
          · rw [hw' (by lia), mul_zero, mul_zero]
          · rw [real_inner_comm, hw' (by lia), mul_zero, mul_zero]
      have h1 := (ho.inner_products_summable (x 0)).tendsto_atTop_zero.sqrt.const_mul c
      rw [Real.sqrt_zero, mul_zero] at h1
      refine tendsto_zero_iff_norm_tendsto_zero.2 (h1.congr fun j => ?_)
      rw [Real.sqrt_sq (norm_nonneg _), real_inner_smul_left, hin, norm_mul, norm_inv,
        Real.norm_of_nonneg (norm_nonneg _ : 0 ≤ c), mul_inv_cancel_left₀ hc]
  have hc : (fun j : ℕ => (filter r (j + 1) A : ℂ)) = 0 := by
    refine eq_zero_of_aeval_shift (A.map (algebraMap ℝ ℂ))
      (fun w hw => by rw [eval_map_algebraMap]; exact hA w hw)
      (by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hlim) ?_
    funext j
    have := hw (n - (j + 1)) (by lia)
    rw [real_inner_comm, hi] at this
    rw [LinearRecurringSeq.aeval_shift_apply, natDegree_map]
    simp only [coeff_map, Complex.coe_algebraMap, Pi.zero_apply]
    rw [← Complex.ofReal_zero, ← this, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_mul]
    congr 4; push_cast; ring
  refine eq_innovation ?_ fun m hm => ?_
  · exact sub_filter_mem h0 fun k _ => mem_past ℝ (by lia)
  · have := congrFun hc (n - m - 1).toNat
    rw [Pi.zero_apply, Complex.ofReal_eq_zero, ← h.inner_filter n, real_inner_comm] at this
    rwa [show n - (((n - m - 1).toNat : ℤ) + 1) = m by lia] at this

/-- **The Wiener-Hopf equations**: an unconditionally convergent prediction from the infinite past
is optimal exactly if its coefficients solve the normal equations for all lags. -/
theorem add_eq_innovation_iff (h : HasAutocorrelation x r) {n : ℤ}
    [(past ℝ x n).HasOrthogonalProjection] {a : ℕ → ℝ} {p : E}
    (hp : HasSum (fun i => a i • x (n - (i + 1))) p) :
    x n + p = LinearPrediction.innovation ℝ x n ↔
      ∀ j : ℕ, HasSum (fun i => a i * r (j - i)) (-r (j + 1)) := by
  have hs (j : ℕ) : HasSum (fun i => a i * r (j - i)) ⟪x (n - (j + 1)), p⟫_ℝ := by
    refine (hp.mapL (innerSL ℝ (x (n - (j + 1))))).congr_fun fun i => ?_
    rw [innerSL_apply_apply, inner_smul_right, h, ← h.even]
    congr 2; ring
  have he (j : ℕ) : ⟪x (n - (j + 1)), x n + p⟫_ℝ = 0 ↔
      HasSum (fun i => a i * r (j - i)) (-r (j + 1)) := by
    have hx : ⟪x (n - (j + 1)), x n⟫_ℝ = r (j + 1) := by
      rw [h, ← h.even]; congr 1; ring
    rw [inner_add_right, hx, add_eq_zero_iff_eq_neg']
    exact ⟨fun e => e ▸ hs j, fun e => (hs j).unique e⟩
  have hm : x n - (x n + p) ∈ past ℝ x n := by
    rw [sub_add_cancel_left]
    exact neg_mem ((isClosed_topologicalClosure _).mem_of_tendsto hp
      (.of_forall fun _ => sum_mem fun i _ => smul_mem _ _ (mem_past ℝ (by lia))))
  constructor
  · intro e j
    rw [← he, e]
    exact inner_innovation_right (mem_past ℝ (by lia))
  · intro e
    refine eq_innovation hm fun k hk => ?_
    have := (he (n - k - 1).toNat).2 (e _)
    rwa [show n - (((n - k - 1).toNat : ℤ) + 1) = k by lia] at this

end HasAutocorrelation

end Cslib.LinearPrediction
