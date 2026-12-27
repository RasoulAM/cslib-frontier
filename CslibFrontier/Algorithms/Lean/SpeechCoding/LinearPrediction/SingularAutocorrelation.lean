/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.Autocorrelation
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Singular autocorrelation matrices

If a memory `d` gives a perfect prediction and no smaller one does, then `d` consecutive values
determine the whole process, and the autocorrelation matrix of order `m` has the rank `min m d`. A
process is nondeterministic exactly if its values are linearly independent.

## Main results

* `Cslib.LinearPrediction.HasAutocorrelation.det_autocorrelationMatrix_ne_zero_iff_error`,
  `Cslib.LinearPrediction.HasAutocorrelation.det_autocorrelationMatrix_eq_zero_of_le`: which
  matrices are singular.
* `Cslib.LinearPrediction.HasAutocorrelation.mem_span_of_error_eq_zero`: a deterministic process is
  determined by finitely many consecutive values.
* `Cslib.LinearPrediction.HasAutocorrelation.rank_autocorrelationMatrix`: the rank for a
  deterministic process.
* `Cslib.LinearPrediction.HasAutocorrelation.isNondeterministic_iff_linearIndependent`,
  `Cslib.LinearPrediction.HasAutocorrelation.eq_zero_of_sum_window_eq_zero`: linear independence of
  the values, also after a window.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §4.8 and
  Problem 4.7
-/

public section

open Polynomial Submodule Set
open scoped InnerProductSpace Matrix

namespace Cslib.LinearPrediction

namespace HasAutocorrelation

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ℤ → E} {r : ℤ → ℝ}

/-- The matrix of order `m` is nonsingular exactly if no memory less than `m` gives a perfect
prediction. -/
theorem det_autocorrelationMatrix_ne_zero_iff_error (h : HasAutocorrelation x r) (m : ℕ) :
    (autocorrelationMatrix r m).det ≠ 0 ↔ ∀ k < m, (levinson r k).error ≠ 0 := by
  refine ⟨fun hR k hk h0 => ?_, det_autocorrelationMatrix_ne_zero_of_error h.even⟩
  have hd := (natDegree_levinson_le r k).trans_lt hk
  have hz : ‖filter x 0 (levinson r k).poly‖ = 0 := by
    rw [← sq_eq_zero_iff, (h.levinson_spec k).1, h0]
  have hp : (levinson r k).poly ≠ 0 := fun hp => by simpa [hp] using coeff_zero_levinson r k
  exact hp ((det_autocorrelationMatrix_ne_zero_iff r m).1 hR _
    ((natDegree_lt_iff_degree_lt hp).1 hd) ((h.norm_filter_eq_zero_iff 0 hd).1 hz))

/-- **If an autocorrelation matrix is singular, then all larger ones are singular.** -/
theorem det_autocorrelationMatrix_eq_zero_of_le (h : HasAutocorrelation x r) {m m' : ℕ}
    (hm : m ≤ m') (h0 : (autocorrelationMatrix r m).det = 0) :
    (autocorrelationMatrix r m').det = 0 := by
  contrapose! h0
  rw [h.det_autocorrelationMatrix_ne_zero_iff_error] at h0 ⊢
  exact fun k hk => h0 k (hk.trans_le hm)

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ℤ → E} {r : ℤ → ℝ}

private theorem comp_add (h : HasAutocorrelation x r) (n : ℤ) :
    HasAutocorrelation (fun i => x (n + i)) r := fun i j => by
  rw [h]; congr 1; ring

/-- **A process is nondeterministic exactly if its values are linearly independent.** -/
theorem isNondeterministic_iff_linearIndependent (h : HasAutocorrelation x r) :
    IsNondeterministic r ↔ LinearIndependent ℝ x := by
  rw [isNondeterministic_iff]
  constructor
  · intro hR
    refine linearIndependent_iff_linearIndepOn_finset.2 fun s => ?_
    obtain ⟨b, hb⟩ := s.bddAbove
    obtain ⟨a, ha⟩ := s.bddBelow
    have h1 := hR (b - a + 1).toNat
    rw [(h.comp_add b).autocorrelationMatrix_eq_gram,
      Matrix.det_gram_ne_zero_iff_linearIndependent] at h1
    have hs (i : s) : a ≤ i ∧ (i : ℤ) ≤ b := ⟨ha i.property, hb i.property⟩
    let e (i : s) : Fin (b - a + 1).toNat := ⟨(b - i).toNat, by have := hs i; lia⟩
    change LinearIndependent ℝ fun i : s => x i
    convert h1.comp e fun i j hij => Subtype.ext ?_ using 1
    · funext i
      have := hs i
      simp only [Function.comp_apply, e]
      congr 1; lia
    · have := hs i; have := hs j; have := congrArg Fin.val hij
      simp only [e] at this
      lia
  · intro hx m
    rw [h.autocorrelationMatrix_eq_gram, Matrix.det_gram_ne_zero_iff_linearIndependent]
    exact hx.comp (fun i : Fin m => (-i : ℤ)) fun i j hij => Fin.ext (by simpa using hij)

private theorem mem_span_of_le (h : HasAutocorrelation x r) {d : ℕ}
    (h0 : (levinson r d).error = 0) {n k : ℤ} (hk : n - d ≤ k) :
    x k ∈ span ℝ (x '' Ico (n - d) n) := by
  induction hj : (k - (n - d)).toNat using Nat.strong_induction_on generalizing k with
  | _ j ih =>
    by_cases hkn : k < n
    · exact subset_span ⟨k, ⟨hk, hkn⟩, rfl⟩
    have h1 : filter x k (levinson r d).poly = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, (h.levinson_spec d).1, h0]
    rw [filter_eq_sum_range x k (Nat.lt_succ_of_le (natDegree_levinson_le r d)),
      Finset.sum_range_succ', coeff_zero_levinson, one_smul, Nat.cast_zero, sub_zero] at h1
    rw [eq_neg_of_add_eq_zero_right h1]
    refine neg_mem (sum_mem fun i hi => smul_mem _ _ ?_)
    have := Finset.mem_range.1 hi
    exact ih _ (by lia) (by lia) rfl

/-- **A deterministic process is determined by finitely many values**: if the memory `d` gives a
perfect prediction, then each value, past or future, is a linear combination of any `d` consecutive
values. -/
theorem mem_span_of_error_eq_zero (h : HasAutocorrelation x r) {d : ℕ}
    (h0 : (levinson r d).error = 0) (n k : ℤ) : x k ∈ span ℝ (x '' Ico n (n + d)) := by
  rcases le_or_gt n k with hk | hk
  · simpa using h.mem_span_of_le h0 (n := n + d) (k := k) (by lia)
  · have h' : HasAutocorrelation (fun i => x (-i)) r := fun i j => by
      rw [h, ← h.even]; congr 1; ring
    have := h'.mem_span_of_le h0 (n := 1 - n) (k := -k) (by lia)
    rw [neg_neg] at this
    convert this using 2
    ext y; constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨-i, ⟨by have := hi.2; lia, by have := hi.1; lia⟩, by simp⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨-i, ⟨by have := hi.2; lia, by have := hi.1; lia⟩, rfl⟩

end Normed

/-- **Problem 4.7**: a linear combination of the windowed samples of a nondeterministic process has
norm zero only if each coefficient is zero where the window `w` is not. -/
theorem eq_zero_of_sum_window_eq_zero {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : ℤ → E} {r : ℤ → ℝ} (h : HasAutocorrelation x r)
    (hr : IsNondeterministic r) {s : Finset ℤ} {w a : ℤ → ℝ}
    (h0 : ‖∑ j ∈ s, a j • w j • x j‖ = 0) {j : ℤ} (hj : j ∈ s) (hw : w j ≠ 0) : a j = 0 := by
  have h' : HasAutocorrelation (fun n => SeparationQuotient.mkCLM ℝ E (x n)) r := h
  rw [← SeparationQuotient.norm_mk, norm_eq_zero] at h0
  change SeparationQuotient.mkCLM ℝ E _ = 0 at h0
  have := linearIndependent_iff'.1 (h'.isNondeterministic_iff_linearIndependent.1 hr) s
    (fun j => a j * w j) (by simpa only [map_sum, map_smul, mul_smul] using h0) j hj
  exact (mul_eq_zero.1 this).resolve_right hw

/-- **The rank of the autocorrelation matrices of a deterministic process**: if `d` is the least
memory that gives a perfect prediction, then the rank grows with the order up to `d` and then stays
at `d`. -/
theorem rank_autocorrelationMatrix {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℤ → E} {r : ℤ → ℝ} (h : HasAutocorrelation x r) {d : ℕ}
    (h0 : (levinson r d).error = 0) (hd : ∀ k < d, (levinson r k).error ≠ 0) (m : ℕ) :
    (autocorrelationMatrix r m).rank = min m d := by
  have hr {k : ℕ} (hk : k ≤ d) : (autocorrelationMatrix r k).rank = k := by
    have := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2
      (det_autocorrelationMatrix_ne_zero_of_error h.even fun i hi => hd i (hi.trans_le hk)).isUnit)
    rwa [Fintype.card_fin] at this
  rcases le_total m d with hm | hm
  · rw [hr hm, min_eq_left hm]
  rw [min_eq_right hm]
  refine le_antisymm ?_ ?_
  · -- the values span a space of dimension at most `d` after vectors of norm zero are identified
    have h' : HasAutocorrelation (fun n => SeparationQuotient.mk (x n)) r := h
    rw [h'.autocorrelationMatrix_eq_gram, ForMathlib.Matrix.rank_gram]
    have hs := span_le.2 (range_subset_iff.2 fun i : Fin m =>
      h'.mem_span_of_error_eq_zero h0 0 (-i))
    have hf := (finite_Ico (0 : ℤ) (0 + d)).image fun n => SeparationQuotient.mk (x n)
    have := FiniteDimensional.span_of_finite ℝ hf
    refine (Submodule.finrank_mono hs).trans ((finrank_span_le_ncard _ hf).trans
      ((ncard_image_le (finite_Ico _ _)).trans_eq ?_))
    rw [← Finset.coe_Ico, ncard_coe_finset]; simp
  · have h2 : (autocorrelationMatrix r m).submatrix (Fin.castLE hm) (Fin.castLE hm) =
        autocorrelationMatrix r d := by ext i j; simp
    conv_lhs => rw [← hr le_rfl, ← h2]
    exact Matrix.rank_submatrix_le_of_finite_width _ _ _

/-- The powers of the imaginary unit are a deterministic process that needs the memory two. -/
private example : ∃ r : ℤ → ℝ, HasAutocorrelation (fun n : ℤ => Complex.I ^ n) r ∧
    (levinson r 2).error = 0 ∧ ∀ k < 2, (levinson r k).error ≠ 0 := by
  let r (k : ℤ) : ℝ := (Complex.I ^ k).re
  have hf (n : ℤ) : filter r n (1 : ℝ[X]) = r n := by
    rw [← monomial_zero_one, filter_monomial]; simp
  have hc0 : reflection r 0 = 0 := by
    change -filter r ((0 : ℕ) + 1) 1 / r 0 = 0
    rw [hf]; simp [r]
  have hp : (levinson r 1).poly = 1 := by rw [poly_levinson_succ, hc0]; simp [levinson]
  have he : (levinson r 1).error = 1 := by rw [error_levinson_succ, hc0]; simp [levinson, r]
  have hc1 : reflection r 1 = 1 := by
    rw [reflection, Predictor.nextReflection, hp, he, hf]
    simp [r]
  refine ⟨r, fun i j => ?_, by rw [error_levinson_succ, hc1]; simp, fun k hk => ?_⟩
  · change ⟪Complex.I ^ i, Complex.I ^ j⟫_ℝ = (Complex.I ^ (i - j)).re
    rw [real_inner_comm, Complex.inner, zpow_sub₀ Complex.I_ne_zero, map_zpow₀, Complex.conj_I,
      ← Complex.inv_I, inv_zpow, div_eq_mul_inv]
  · interval_cases k
    · simp [levinson, r]
    · rw [he]; exact one_ne_zero

end HasAutocorrelation

end Cslib.LinearPrediction
