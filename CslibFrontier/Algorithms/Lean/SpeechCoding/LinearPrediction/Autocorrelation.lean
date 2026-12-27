/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.Levinson
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.MinimumDelay
import Mathlib.Algebra.Order.Star.Real

/-!
# Deterministic processes and the autocorrelation method

A stationary process is deterministic if one of its autocorrelation matrices is singular. This is so
exactly if a finite memory gives a perfect prediction. The autocorrelation method computes a
predictor from the autocorrelation of a finite signal, which is deterministic only if it is zero.

## Main definitions

* `Cslib.LinearPrediction.autocorrelationMatrix`, `Cslib.LinearPrediction.IsNondeterministic`.
* `Cslib.LinearPrediction.timeAutocorrelation`: the autocorrelation of a finite signal.
* `Cslib.LinearPrediction.shifts`: the shifts of a finite signal, a stationary sequence.

## Main results

* `Cslib.LinearPrediction.isNondeterministic_iff_levinson`,
  `Cslib.LinearPrediction.HasAutocorrelation.isNondeterministic_iff_filter`,
  `Cslib.LinearPrediction.HasAutocorrelation.isNondeterministic_iff_posDef`: processes for which
  no prediction is perfect.
* `Cslib.LinearPrediction.HasAutocorrelation.det_autocorrelationMatrix_ne_zero_iff_eq_levinson`: the
  best predictor is unique exactly if the autocorrelation matrix is nonsingular.
* `Cslib.LinearPrediction.tsum_filter_levinson_sq_le`: the autocorrelation method minimizes the
  sum of the squared prediction errors.
* `Cslib.LinearPrediction.aeval_levinson_timeAutocorrelation_ne_zero`: the autocorrelation method
  gives a minimum delay filter for every signal.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §§4.6
  and 4.8
-/

public section

open Polynomial
open scoped InnerProductSpace Matrix

namespace Cslib.LinearPrediction

/-! ### Determinism -/

section Matrix

variable {K : Type*} {r : ℤ → K}

/-- The autocorrelation matrix of `m` consecutive samples. -/
def autocorrelationMatrix (r : ℤ → K) (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => r (i - j)

@[simp] theorem autocorrelationMatrix_apply (r : ℤ → K) (m : ℕ) (i j : Fin m) :
    autocorrelationMatrix r m i j = r (i - j) := by
  rw [autocorrelationMatrix, Matrix.of_apply]

/-- A process with the autocorrelation `r` is nondeterministic if all its autocorrelation matrices
are nonsingular. -/
def IsNondeterministic [CommRing K] (r : ℤ → K) : Prop :=
  ∀ m, (autocorrelationMatrix r m).det ≠ 0

theorem isNondeterministic_iff [CommRing K] :
    IsNondeterministic r ↔ ∀ m, (autocorrelationMatrix r m).det ≠ 0 := by
  rfl

/-- The matrix is nonsingular exactly if a filter with memory less than `m` is determined by its
first `m` outputs. -/
theorem det_autocorrelationMatrix_ne_zero_iff [CommRing K] [IsDomain K] (r : ℤ → K) (m : ℕ) :
    (autocorrelationMatrix r m).det ≠ 0 ↔
      ∀ A : K[X], A.degree < m → (∀ i < m, filter r i A = 0) → A = 0 := by
  have hv (A : degreeLT K m) (i : Fin m) :
      (autocorrelationMatrix r m *ᵥ degreeLTEquiv K m A) i = filter r (i : ℕ) (A : K[X]) := by
    rw [filter_eq_sum_fin r _ (mem_degreeLT.1 A.property)]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [autocorrelationMatrix_apply, smul_eq_mul, mul_comm]; rfl
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff, not_exists]
  constructor
  · intro h A hA h0
    by_contra hne
    refine h (degreeLTEquiv K m ⟨A, mem_degreeLT.2 hA⟩) ⟨?_, funext fun i => ?_⟩
    · exact fun h' => hne ((degreeLTEquiv_eq_zero_iff_eq_zero (mem_degreeLT.2 hA)).1 h')
    · rw [hv]; exact h0 i i.isLt
  · rintro h v ⟨hv0, hv1⟩
    refine hv0 ?_
    have hA : (degreeLTEquiv K m).symm v = 0 := Subtype.ext <| h _ (mem_degreeLT.1 (Subtype.prop _))
      fun i hi => by
        have := hv ((degreeLTEquiv K m).symm v) ⟨i, hi⟩
        rw [LinearEquiv.apply_symm_apply, hv1] at this
        exact this.symm
    rw [← (degreeLTEquiv K m).apply_symm_apply v, hA, map_zero]

variable [Field K]

/-- Two filters see the autocorrelation in the same way. -/
private theorem sum_coeff_mul_filter_comm (hr : r.Even) {A B : K[X]} {m : ℕ}
    (hA : A.natDegree < m) (hB : B.natDegree < m) :
    ∑ j ∈ Finset.range m, A.coeff j * filter r j B =
      ∑ j ∈ Finset.range m, B.coeff j * filter r j A := by
  simp only [filter_eq_sum_range r _ hA, filter_eq_sum_range r _ hB, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← hr (j - k), neg_sub, mul_left_comm]

/-- The matrix of order `m` is nonsingular if no memory less than `m` gives a perfect prediction. -/
theorem det_autocorrelationMatrix_ne_zero_of_error (hr : r.Even) {m : ℕ}
    (hD : ∀ k < m, (levinson r k).error ≠ 0) : (autocorrelationMatrix r m).det ≠ 0 := by
  rw [det_autocorrelationMatrix_ne_zero_iff]
  induction m with
  | zero => exact fun A hA _ => degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 (by simpa using hA))
  | succ m ih =>
    intro A hA h0
    replace ih := ih fun k hk => hD k (hk.trans m.lt_succ_self)
    have hAd : A.natDegree < m + 1 := by
      by_cases hA0 : A = 0
      · rw [hA0, natDegree_zero]; exact m.succ_pos
      · exact (natDegree_lt_iff_degree_lt hA0).2 hA
    have hA0 : A.coeff 0 = 0 := by
      have := sum_coeff_mul_filter_comm hr hAd (Nat.lt_succ_of_le (natDegree_levinson_le r m))
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j hj => by
          rw [filter_levinson hr (fun k _ hk0 => absurd hk0 (hD k (by lia))) (j + 1)
            (Finset.mem_Icc.2 ⟨j.succ_pos, Finset.mem_range.1 hj⟩), mul_zero],
        Finset.sum_eq_zero fun j hj => by rw [h0 j (Finset.mem_range.1 hj), mul_zero],
        zero_add, Nat.cast_zero, filter_zero_levinson hr] at this
      exact (mul_eq_zero.1 this).resolve_right (hD m m.lt_succ_self)
    obtain ⟨W, rfl⟩ := X_dvd_iff.2 hA0
    rw [ih W ?_ fun i hi => ?_, mul_zero]
    · by_cases hW : W = 0
      · rw [hW, degree_zero]; exact WithBot.bot_lt_coe m
      · rw [natDegree_X_mul hW] at hAd
        exact (natDegree_lt_iff_degree_lt hW).1 (Nat.lt_of_succ_lt_succ hAd)
    · have := h0 (i + 1) (Nat.succ_lt_succ hi)
      rwa [filter_X_mul, Nat.cast_succ, add_sub_cancel_right] at this

/-- **A process is nondeterministic exactly if no finite memory gives a perfect prediction.** -/
theorem isNondeterministic_iff_levinson (hr : r.Even) :
    IsNondeterministic r ↔ ∀ m, (levinson r m).error ≠ 0 := by
  simp only [isNondeterministic_iff, det_autocorrelationMatrix_ne_zero_iff]
  constructor
  · intro h m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro h0
      have hd := natDegree_levinson_le r m
      have := h (m + 1) (levinson r m).poly
        ((degree_le_of_natDegree_le hd).trans_lt (by exact_mod_cast m.lt_succ_self)) fun i hi => by
          rcases i.eq_zero_or_pos with rfl | hi0
          · rw [Nat.cast_zero, filter_zero_levinson hr, h0]
          · exact filter_levinson hr (fun k hk hk0 => absurd hk0 (ih k hk)) i
              (Finset.mem_Icc.2 ⟨hi0, Nat.lt_succ_iff.1 hi⟩)
      simpa [this] using coeff_zero_levinson r m
  · exact fun hD m => (det_autocorrelationMatrix_ne_zero_iff r m).1
      (det_autocorrelationMatrix_ne_zero_of_error hr fun k _ => hD k)

end Matrix

section Stationary

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ℤ → E} {r : ℤ → ℝ}

namespace HasAutocorrelation

theorem autocorrelationMatrix_eq_gram (h : HasAutocorrelation x r) (m : ℕ) :
    autocorrelationMatrix r m = Matrix.gram ℝ fun i : Fin m => x (-i) := by
  ext i j
  rw [Matrix.gram_apply, h, ← h.even]
  simp [sub_eq_add_neg, add_comm]

/-- Autocorrelation matrices are positive semidefinite. -/
theorem posSemidef_autocorrelationMatrix (h : HasAutocorrelation x r) (m : ℕ) :
    (autocorrelationMatrix r m).PosSemidef := by
  rw [h.autocorrelationMatrix_eq_gram]
  exact Matrix.posSemidef_gram ℝ _

/-- A process is nondeterministic exactly if all its autocorrelation matrices are positive
definite. -/
theorem isNondeterministic_iff_posDef (h : HasAutocorrelation x r) :
    IsNondeterministic r ↔ ∀ m, (autocorrelationMatrix r m).PosDef := by
  refine forall_congr' fun m => ?_
  rw [(h.posSemidef_autocorrelationMatrix m).posDef_iff_det_ne_zero]

/-- The output of a filter has norm zero exactly if the filter annihilates the autocorrelation. -/
theorem norm_filter_eq_zero_iff (h : HasAutocorrelation x r) (n : ℤ) {A : ℝ[X]} {m : ℕ}
    (hA : A.natDegree < m) : ‖filter x n A‖ = 0 ↔ ∀ i < m, filter r (i : ℕ) A = 0 := by
  constructor
  · intro h0 i _
    rw [← h.inner_filter n]
    exact abs_nonpos_iff.1 ((abs_real_inner_le_norm _ _).trans_eq (by rw [h0, zero_mul]))
  · intro h0
    rw [← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, h.inner_filter_filter_self n A A hA]
    exact Finset.sum_eq_zero fun i hi => by rw [h0 i (Finset.mem_range.1 hi), mul_zero]

/-- **A process is nondeterministic exactly if no nonzero filter with finite memory has the output
zero.** By stationarity it does not matter at which time `n`. -/
theorem isNondeterministic_iff_filter (h : HasAutocorrelation x r) (n : ℤ) :
    IsNondeterministic r ↔ ∀ A : ℝ[X], A ≠ 0 → ‖filter x n A‖ ≠ 0 := by
  simp only [isNondeterministic_iff, det_autocorrelationMatrix_ne_zero_iff]
  constructor
  · intro hR A hA h0
    exact hA (hR (A.natDegree + 1) A ((natDegree_lt_iff_degree_lt hA).1 A.natDegree.lt_succ_self)
      ((h.norm_filter_eq_zero_iff n A.natDegree.lt_succ_self).1 h0))
  · intro hR m A hA h0
    by_contra hne
    exact hR A hne ((h.norm_filter_eq_zero_iff n ((natDegree_lt_iff_degree_lt hne).2 hA)).2 h0)

/-- **The best predictor is unique exactly if the autocorrelation matrix is nonsingular**: then the
filter of the recursion is the only filter `B` with memory `m` and the coefficient one at lag zero
whose error is not larger. -/
theorem det_autocorrelationMatrix_ne_zero_iff_eq_levinson (h : HasAutocorrelation x r) (n : ℤ)
    (m : ℕ) : (autocorrelationMatrix r m).det ≠ 0 ↔ ∀ B : ℝ[X], B.natDegree ≤ m → B.coeff 0 = 1 →
      ‖filter x n B‖ ≤ ‖filter x n (levinson r m).poly‖ → B = (levinson r m).poly := by
  rw [det_autocorrelationMatrix_ne_zero_iff]
  constructor
  · intro hR B hB h0 hle
    have hz : ‖filter x n (B - (levinson r m).poly)‖ = 0 := by
      have h₁ := h.norm_filter_sq_eq n hB h0
      have h₂ := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [(h.levinson_spec m).1, h₁] at h₂
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    obtain ⟨W, hW⟩ := X_dvd_iff.2 (show (B - (levinson r m).poly).coeff 0 = 0 by
      rw [coeff_sub, h0, coeff_zero_levinson, sub_self])
    rw [← sub_eq_zero, hW]
    by_cases hW0 : W = 0
    · rw [hW0, mul_zero]
    have hd : W.natDegree < m := by
      have := (natDegree_sub_le B (levinson r m).poly).trans (max_le hB (natDegree_levinson_le r m))
      rwa [hW, natDegree_X_mul hW0] at this
    rw [hW, filter_X_mul, h.norm_filter_eq_zero_iff _ hd] at hz
    exact absurd (hR W ((natDegree_lt_iff_degree_lt hW0).1 hd) hz) hW0
  · intro hu A hA h0
    by_contra hne
    have hd := (natDegree_lt_iff_degree_lt hne).2 hA
    have hz := (h.norm_filter_eq_zero_iff (n - 1) hd).2 h0
    have := hu ((levinson r m).poly + X * A) (natDegree_add_le_of_degree_le
      (natDegree_levinson_le r m) (by rwa [natDegree_X_mul hne]))
      (by simp [coeff_zero_levinson]) <| by
        rw [map_add, filter_X_mul]
        exact (norm_add_le _ _).trans_eq (by rw [hz, add_zero])
    exact (mul_ne_zero X_ne_zero hne) (add_eq_left.1 this)

end HasAutocorrelation

/-! ### The autocorrelation method -/

/-- The autocorrelation of a finite signal `s`, a sum over all times without normalization. -/
noncomputable def timeAutocorrelation (s : ℤ →₀ ℝ) (j : ℤ) : ℝ :=
  ∑' t, s t * s (t + j)

theorem timeAutocorrelation_apply (s : ℤ →₀ ℝ) (j : ℤ) :
    timeAutocorrelation s j = ∑' t, s t * s (t + j) := by
  rfl

private theorem memℓp_shift (s : ℤ →₀ ℝ) (n : ℤ) :
    Memℓp (fun t => s (t + n)) (2 : ENNReal) := by
  refine (memℓp_zero ?_).of_exponent_ge zero_le
  exact (s.hasFiniteSupport.preimage (add_left_injective n).injOn).subset fun t ht => ht

/-- The shifts of the signal `s`, in the space of the square summable sequences. -/
noncomputable def shifts (s : ℤ →₀ ℝ) (n : ℤ) : lp (fun _ : ℤ => ℝ) 2 :=
  ⟨fun t => s (t + n), memℓp_shift s n⟩

theorem shifts_apply (s : ℤ →₀ ℝ) (n t : ℤ) : shifts s n t = s (t + n) := by
  rfl

theorem hasAutocorrelation_shifts (s : ℤ →₀ ℝ) :
    HasAutocorrelation (shifts s) (timeAutocorrelation s) := by
  intro i j
  rw [lp.inner_eq_tsum, timeAutocorrelation]
  refine (tsum_congr fun t => ?_).trans
    ((Equiv.addRight j).tsum_eq fun t => s t * s (t + (i - j)))
  rw [shifts_apply, shifts_apply, Equiv.coe_addRight, RCLike.inner_apply, conj_trivial,
    show t + j + (i - j) = t + i by ring, mul_comm]

/-- The shifts of a single sample are white noise. -/
theorem hasAutocorrelation_shifts_single (a : ℝ) :
    HasAutocorrelation (shifts (Finsupp.single 0 a)) (Pi.single 0 (a ^ 2)) := by
  intro i j
  rw [lp.inner_eq_tsum, tsum_eq_single (-i) fun t ht => by
    simp [shifts_apply, show (0 : ℤ) ≠ t + i by lia]]
  rcases eq_or_ne i j with rfl | hij
  · simp [shifts_apply, sq]
  · simp [shifts_apply, show (0 : ℤ) ≠ -i + j by lia, Pi.single_eq_of_ne (show i - j ≠ 0 by lia)]

/-- The squared error of the filter `A` is the sum of its squared outputs at all times. -/
theorem norm_filter_shifts_sq (s : ℤ →₀ ℝ) (A : ℝ[X]) :
    ‖filter (shifts s) 0 A‖ ^ 2 = ∑' t : ℤ, filter s t A ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  refine tsum_congr fun t => ?_
  have h : (filter (shifts s) 0 A : ℤ → ℝ) t = filter s t A := by
    rw [filter_eq_sum_range _ _ A.natDegree.lt_succ_self, filter_eq_sum_range _ _
      A.natDegree.lt_succ_self, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [shifts_apply, sub_eq_add_neg]
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- **The autocorrelation method** minimizes the sum of the squared prediction errors at all times:
any filter `B` with memory `m` and the coefficient one at lag zero has at least this sum. -/
theorem tsum_filter_levinson_sq_le (s : ℤ →₀ ℝ) {B : ℝ[X]} {m : ℕ} (hB : B.natDegree ≤ m)
    (h0 : B.coeff 0 = 1) :
    ∑' t : ℤ, filter s t (levinson (timeAutocorrelation s) m).poly ^ 2 ≤
      ∑' t : ℤ, filter s t B ^ 2 := by
  rw [← norm_filter_shifts_sq, ← norm_filter_shifts_sq]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((hasAutocorrelation_shifts s).norm_filter_levinson_le 0 hB h0) 2

private theorem error_levinson_timeAutocorrelation_ne_zero {s : ℤ →₀ ℝ} (hs : s ≠ 0) (m : ℕ) :
    (levinson (timeAutocorrelation s) m).error ≠ 0 := by
  intro h0
  have h := ((hasAutocorrelation_shifts s).levinson_spec m).1 0
  rw [h0, sq_eq_zero_iff, norm_eq_zero] at h
  have hne : s.support.Nonempty := Finsupp.support_nonempty_iff.2 hs
  set a := s.support.min' hne with ha
  have hlt (t : ℤ) (ht : t < a) : s t = 0 := by
    by_contra h'
    exact absurd (s.support.min'_le t (Finsupp.mem_support_iff.2 h')) (not_le.2 ht)
  have h1 := congrArg (fun f : lp (fun _ : ℤ => ℝ) 2 => f a) h
  rw [filter_eq_sum_range _ _ (Nat.lt_succ_of_le (natDegree_levinson_le _ m))] at h1
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, shifts_apply,
    smul_eq_mul] at h1
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by
    rw [hlt _ (by push_cast; omega), mul_zero], coeff_zero_levinson] at h1
  exact Finsupp.mem_support_iff.1 (s.support.min'_mem hne) (by simpa using h1)

/-- **A finite signal is deterministic only if it is zero.** -/
theorem isNondeterministic_timeAutocorrelation_iff (s : ℤ →₀ ℝ) :
    IsNondeterministic (timeAutocorrelation s) ↔ s ≠ 0 := by
  rw [isNondeterministic_iff_levinson (hasAutocorrelation_shifts s).even]
  refine ⟨?_, fun hs => error_levinson_timeAutocorrelation_ne_zero hs⟩
  rintro h rfl
  exact h 0 (by simp [levinson, timeAutocorrelation])

/-- **The autocorrelation method always gives a minimum delay filter.** For the signal zero it is
the filter one. -/
theorem aeval_levinson_timeAutocorrelation_ne_zero (s : ℤ →₀ ℝ) (m : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    aeval w (levinson (timeAutocorrelation s) m).poly ≠ 0 := by
  by_cases hs : s = 0
  · have h (m : ℕ) : (levinson (timeAutocorrelation s) m).error = 0 := by
      induction m with
      | zero => simp [levinson, timeAutocorrelation, hs]
      | succ m ih => rw [error_levinson_succ, ih, zero_mul]
    have h1 : (levinson (timeAutocorrelation s) m).poly = 1 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [poly_levinson_succ, ih, reflection, Predictor.nextReflection, h, div_zero, map_zero,
          zero_mul, add_zero]
    rw [h1, map_one]; exact one_ne_zero
  · exact (hasAutocorrelation_shifts s).aeval_levinson_ne_zero
      (error_levinson_timeAutocorrelation_ne_zero hs m) hw

end Stationary

end Cslib.LinearPrediction
