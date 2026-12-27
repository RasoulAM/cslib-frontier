/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.SpectralDensity
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.Autocorrelation
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.RationalDensity
import CslibFrontier.Foundations.Analysis.Complex.ZeroFreePolynomial
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Simulation of stationary sequences with a rational spectral density

White noise `e` drives the recursion `A y = B e`. If the polynomial `A` in the delay has no zeros on
the unit circle, then the recursion has exactly one bounded solution. It is stationary, and its
spectral density is `c * ‖B / A‖ ^ 2`, where `c` is the mean square of the noise. If `A` has no
zeros in the closed unit disc, then a computer can start the recursion with arbitrary values, and
their effect dies out.

## Main results

* `Cslib.LinearPrediction.existsUnique_filter_eq`: a filter without zeros on the unit circle has
  exactly one bounded input for each bounded output.
* `Cslib.LinearPrediction.tendsto_sub_of_filter_eq`: the initial values of the recursion have only
  a transient effect.
* `Cslib.LinearPrediction.HasSpectralDensity.exists_of_filter_eq`: the spectral density of a
  filtered stationary sequence.
* `Cslib.LinearPrediction.existsUnique_simulation`: the simulation of a rational spectral density.
* `Cslib.LinearPrediction.innovation_eq_of_filter_eq`: the driving noise is the prediction error.
* `Cslib.LinearPrediction.exists_poly_levinson_eq`: every minimum delay filter is the optimal
  prediction error filter of some stationary sequence.

## Proof outline

There are polynomials `Q` such that `Q * A` is close to a power of the delay, in the sum of the
absolute coefficients. On bounded sequences this makes `A` invertible. The outputs of `B * Q`
converge to the solution `y` after a time shift, and dominated convergence gives the autocorrelation
of `y`. If `A` has no zeros in the closed unit disc, then the power is one, and a solution of
`A x = 0` shrinks by a constant factor over each memory length.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §4.7
  and §4.10
-/

public section

open AddCircle (haarAddCircle)
open Filter MeasureTheory Polynomial
open scoped BoundedContinuousFunction ComplexConjugate InnerProductSpace Topology

namespace Cslib.LinearPrediction

section Stable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The output of a filter is bounded by the input over its memory. -/
private theorem norm_filter_le {x : ℤ → E} {n : ℤ} {A : ℝ[X]} {K : ℝ}
    (hK : ∀ k ∈ A.support, ‖x (n - k)‖ ≤ K) :
    ‖filter x n A‖ ≤ (A.sum fun _ a => ‖a‖) * K := by
  have : filter x n A = ∑ k ∈ A.support, A.coeff k • x (n - k) := by
    conv_lhs => rw [A.as_sum_support]
    rw [map_sum]; simp
  rw [this, sum_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hK k hk) (norm_nonneg _)

private theorem filter_X_pow (x : ℤ → E) (n : ℤ) (k : ℕ) :
    filter x n (X ^ k : ℝ[X]) = x (n - k) := by
  rw [← monomial_one_right_eq_X_pow, filter_monomial, one_smul]

/-- The delay by `k` units, on bounded sequences. -/
private noncomputable def delay (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℤ) :
    (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun x => x.compContinuous ⟨fun n => n - k, continuous_of_discreteTopology⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun x => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun n => x.norm_coe_le_norm _

private theorem delay_apply (k : ℤ) (x : ℤ →ᵇ E) (n : ℤ) : delay E k x n = x (n - k) := rfl

private theorem isUnit_delay (k : ℤ) : IsUnit (delay E k) := by
  have h (k : ℤ) : delay E k * delay E (-k) = 1 := by
    ext x n
    change delay E k (delay E (-k) x) n = x n
    rw [delay_apply, delay_apply]; congr 1; ring
  exact ⟨⟨_, _, h k, by simpa using h (-k)⟩, rfl⟩

private theorem aeval_delay (A : ℝ[X]) (x : ℤ →ᵇ E) (n : ℤ) :
    (aeval (delay E 1) A) x n = filter x n A := by
  have hp (k : ℕ) (n : ℤ) : ((delay E 1) ^ k) x n = x (n - k) := by
    induction k generalizing n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change ((delay E 1) ^ k) x (n - 1) = _
      rw [ih]; congr 1; push_cast; ring
  induction A using Polynomial.induction_on' with
  | add A B hA hB => rw [map_add, map_add, ← hA, ← hB]; rfl
  | monomial k a =>
    rw [aeval_monomial, filter_monomial, ← hp, ← Algebra.smul_def]; rfl

private theorem isUnit_aeval_delay [CompleteSpace E] {A : ℝ[X]}
    (hA : ∀ z : ℂ, ‖z‖ = 1 → aeval z A ≠ 0) : IsUnit (aeval (delay E 1) A) := by
  obtain ⟨Q, M, hQ⟩ := ForMathlib.Polynomial.exists_sum_norm_mul_sub_X_pow_lt hA one_half_pos
  have h1 : ‖1 - delay E (-M) * aeval (delay E 1) (Q * A)‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_)
      one_half_lt_one
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun n => ?_
    have h2 : (1 - delay E (-M) * aeval (delay E 1) (Q * A)) x n =
        -filter x (n + M) (Q * A - X ^ M) := by
      change x n - delay E (-M) (aeval (delay E 1) (Q * A) x) n = _
      rw [delay_apply, aeval_delay, map_sub, filter_X_pow, sub_neg_eq_add, add_sub_cancel_right,
        neg_sub]
    rw [h2, norm_neg]
    refine (norm_filter_le fun k _ => x.norm_coe_le_norm _).trans ?_
    gcongr
  have h2 : IsUnit (delay E (-M) * aeval (delay E 1) (Q * A)) := by
    simpa using isUnit_one_sub_of_norm_lt_one h1
  rw [(isUnit_delay _).mul_left_iff, map_mul] at h2
  exact ((Commute.all Q A).map (aeval (delay E 1))).isUnit_mul_iff.1 h2 |>.2

/-- **A filter without zeros on the unit circle has an inverse on the bounded sequences**: for each
bounded output there is exactly one bounded input. The input can depend on later outputs if the
filter has zeros in the open unit disc. -/
theorem existsUnique_filter_eq [CompleteSpace E] {A : ℝ[X]}
    (hA : ∀ z : ℂ, ‖z‖ = 1 → aeval z A ≠ 0) {y : ℤ → E} (hy : ∃ K, ∀ n, ‖y n‖ ≤ K) :
    ∃! x : ℤ → E, (∃ K, ∀ n, ‖x n‖ ≤ K) ∧ ∀ n, filter x n A = y n := by
  obtain ⟨u, hu⟩ := isUnit_aeval_delay (E := E) hA
  obtain ⟨K, hK⟩ := hy
  let y' : ℤ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete y K hK
  let x' : ℤ →ᵇ E := (↑u⁻¹ : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E)) y'
  refine ⟨x', ⟨⟨‖x'‖, x'.norm_coe_le_norm⟩, fun n => ?_⟩, ?_⟩
  · rw [← aeval_delay, ← hu]
    change ((u : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E)) * ↑u⁻¹) y' n = _
    rw [Units.mul_inv]; rfl
  · rintro x ⟨⟨L, hL⟩, hx⟩
    let x₁ : ℤ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete x L hL
    have h1 : (u : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E)) x₁ = y' := by
      ext n; rw [hu, aeval_delay]; exact hx n
    have h2 : x' = x₁ := by
      change (↑u⁻¹ : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E)) y' = x₁
      rw [← h1]
      change ((↑u⁻¹ : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E)) * u) x₁ = _
      rw [Units.inv_mul]; rfl
    rw [h2]; rfl

/-- A solution of the recursion `A x = 0` from some time on tends to zero. -/
private theorem tendsto_zero_of_filter_eq_zero {A : ℝ[X]} (hA : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z A ≠ 0)
    {x : ℤ → E} {n₀ : ℤ} (hx : ∀ n ≥ n₀, filter x n A = 0) : Tendsto x atTop (𝓝 0) := by
  obtain ⟨Q, hQ0, hQ⟩ := ForMathlib.Polynomial.exists_sum_norm_mul_sub_one_lt hA one_half_pos
  set R := Q * A - 1 with hR
  let n₁ := n₀ + Q.natDegree
  have hk {k : ℕ} (hk : k ∈ R.support) : 1 ≤ k ∧ k ≤ R.natDegree := by
    refine ⟨Nat.one_le_iff_ne_zero.2 ?_, le_natDegree_of_mem_supp k hk⟩
    rintro rfl
    simp [hR, hQ0] at hk
  -- each value is at most half of a bound on the earlier values
  have hstep {n : ℤ} (hn : n₁ ≤ n) {K : ℝ} (hK0 : 0 ≤ K)
      (hK : ∀ k ∈ R.support, ‖x (n - k)‖ ≤ K) : ‖x n‖ ≤ 1 / 2 * K := by
    have h0 : filter x n (Q * A) = 0 := by
      rw [mul_comm, ← filter_filter, ← norm_le_zero_iff]
      refine (norm_filter_le (K := 0) fun k hk => ?_).trans_eq (mul_zero _)
      have := le_natDegree_of_mem_supp k hk
      rw [hx _ (by lia), norm_zero]
    have h1 : filter x n R = -x n := by
      rw [hR, map_sub, h0, ← monomial_zero_one, filter_monomial]; simp
    rw [← norm_neg, ← h1]
    exact (norm_filter_le hK).trans (by gcongr)
  obtain ⟨K, hK⟩ := ((Set.finite_Icc (n₁ - R.natDegree) n₁).image fun n => ‖x n‖).bddAbove
  have hK' {n : ℤ} (h1 : n₁ - R.natDegree ≤ n) (h2 : n ≤ n₁) : ‖x n‖ ≤ K :=
    hK (Set.mem_image_of_mem _ ⟨h1, h2⟩)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK' (by lia) le_rfl)
  have hbdd (m : ℕ) : ∀ n : ℤ, n₁ - R.natDegree ≤ n → n ≤ n₁ + m → ‖x n‖ ≤ K := by
    induction m with
    | zero => exact fun n h1 h2 => hK' h1 (by simpa using h2)
    | succ m ih =>
      intro n h1 h2
      rcases le_or_gt n (n₁ + m) with h | h
      · exact ih n h1 h
      · refine (hstep (by lia) hK0 fun k hkR => ih _ ?_ ?_).trans (by linarith) <;>
          · have := hk hkR; lia
  have hdecay (j : ℕ) : ∃ M : ℤ, ∀ n ≥ M, ‖x n‖ ≤ (1 / 2) ^ j * K := by
    induction j with
    | zero =>
      exact ⟨n₁, fun n hn => by simpa using hbdd (n - n₁).toNat n (by lia) (by lia)⟩
    | succ j ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨max n₁ (M + R.natDegree), fun n hn => ?_⟩
      rw [pow_succ', mul_assoc]
      refine hstep (by lia) (by positivity) fun k hkR => hM _ ?_
      have := hk hkR; lia
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j * K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const K
  obtain ⟨j, hj⟩ := (hlim.eventually_lt_const hε).exists
  obtain ⟨M, hM⟩ := hdecay j
  exact ⟨M, fun n hn => by simpa using (hM n hn).trans_lt hj⟩

/-- **The initial values of a stable recursion have only a transient effect**: two solutions with
the same input from some time on approach each other. -/
theorem tendsto_sub_of_filter_eq {A : ℝ[X]} (hA : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z A ≠ 0)
    {x y : ℤ → E} {n₀ : ℤ} (h : ∀ n ≥ n₀, filter x n A = filter y n A) :
    Tendsto (fun n => x n - y n) atTop (𝓝 0) :=
  tendsto_zero_of_filter_eq_zero hA fun n hn => by
    have h1 := h n hn
    rw [filter_eq_sum_range _ _ (Nat.lt_succ_self _), filter_eq_sum_range _ _ (Nat.lt_succ_self _)]
      at h1
    rw [filter_eq_sum_range _ _ (Nat.lt_succ_self _)]
    simp only [smul_sub, Finset.sum_sub_distrib, h1, sub_self]

end Stable

variable {T : ℝ} [hT : Fact (0 < T)] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x y : ℤ → E} {r : ℤ → ℝ} {S : AddCircle T → ℝ} {A B : ℝ[X]}

private theorem HasAutocorrelation.norm_eq_sqrt (h : HasAutocorrelation x r) (n : ℤ) :
    ‖x n‖ = √(r 0) := by
  rw [← sub_self n, ← h, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem HasAutocorrelation.nonneg_of_single {c : ℝ}
    (h : HasAutocorrelation x (Pi.single 0 c)) : 0 ≤ c := by
  have h0 := h 0 0
  rw [sub_self, Pi.single_eq_same] at h0
  exact h0 ▸ real_inner_self_nonneg

/-- **The spectral density of a filtered stationary sequence**: a bounded solution `y` of the
difference equation `A y = B x` is stationary, and the filter multiplies the spectral density by the
squared absolute value of the transfer function `B / A`. -/
theorem HasSpectralDensity.exists_of_filter_eq (hS : HasSpectralDensity r S)
    (h : HasAutocorrelation x r) (hA : ∀ z : ℂ, ‖z‖ = 1 → aeval z A ≠ 0) (hy : ∃ K, ∀ n, ‖y n‖ ≤ K)
    (hxy : ∀ n, filter y n A = filter x n B) :
    ∃ r', HasAutocorrelation y r' ∧ HasSpectralDensity r' fun f : AddCircle T =>
      (‖aeval (f.toCircle : ℂ) B‖ / ‖aeval (f.toCircle : ℂ) A‖) ^ 2 * S f := by
  obtain ⟨K, hK⟩ := hy
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hz (f : AddCircle T) : ‖(f.toCircle : ℂ)‖ = 1 := Circle.norm_coe _
  have hcont (P : ℝ[X]) : Continuous fun f : AddCircle T => aeval (f.toCircle : ℂ) P :=
    P.continuous_aeval.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle)
  let G : AddCircle T → ℝ := fun f =>
    (‖aeval (f.toCircle : ℂ) B‖ / ‖aeval (f.toCircle : ℂ) A‖) ^ 2
  have hGc : Continuous G := ((hcont B).norm.div (hcont A).norm fun f =>
    norm_ne_zero_iff.2 (hA _ (hz f))).pow 2
  have hGS : Integrable (fun f => G f * S f) haarAddCircle := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hGc.continuousOn
    exact hS.integrable.bdd_mul hGc.aestronglyMeasurable
      (ae_of_all _ fun f => hM f (Set.mem_univ f))
  choose Q M hQ using fun N : ℕ =>
    ForMathlib.Polynomial.exists_sum_norm_mul_sub_X_pow_lt hA (ε := ((N : ℝ) + 1)⁻¹) (by positivity)
  have hε : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hQz (N : ℕ) (f : AddCircle T) :
      |‖aeval (f.toCircle : ℂ) (Q N) * aeval (f.toCircle : ℂ) A‖ - 1| ≤ ((N : ℝ) + 1)⁻¹ := by
    have h1 := ForMathlib.Polynomial.norm_aeval_le_sum_norm (Q N * A - X ^ M N) (hz f).le
    rw [map_sub, map_mul, map_pow, aeval_X] at h1
    have h2 := abs_norm_sub_norm_le (aeval (f.toCircle : ℂ) (Q N) * aeval (f.toCircle : ℂ) A)
      ((f.toCircle : ℂ) ^ M N)
    rw [norm_pow, hz, one_pow] at h2
    exact h2.trans (h1.trans (hQ N).le)
  -- finite filters approximate the solution, up to a delay
  have hlim (n : ℤ) : Tendsto (fun N => filter x (n + M N) (B * Q N)) atTop (𝓝 (y n)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (by simpa using hε.mul_const K)
    have h1 : filter x (n + M N) (B * Q N) - y n = filter y (n + M N) (Q N * A - X ^ M N) := by
      rw [← filter_filter, ← funext hxy, filter_filter, map_sub, mul_comm A, filter_X_pow,
        add_sub_cancel_right]
    rw [h1]
    exact (norm_filter_le fun k _ => hK _).trans (by gcongr; exact (hQ N).le)
  have hinner (i j : ℤ) : (⟪y i, y j⟫_ℝ : ℂ) =
      ∫ f : AddCircle T, AddCircle.fourier (i - j) f * ((G f * S f : ℝ) : ℂ) ∂haarAddCircle := by
    refine tendsto_nhds_unique (((Complex.continuous_ofReal.tendsto _).comp
      ((hlim i).inner (hlim j)))) ?_
    have hf (N : ℕ) : (⟪filter x (i + M N) (B * Q N), filter x (j + M N) (B * Q N)⟫_ℝ : ℂ) =
        ∫ f : AddCircle T, AddCircle.fourier (i - j) f *
          ((‖aeval (f.toCircle : ℂ) (B * Q N)‖ ^ 2 * S f : ℝ) : ℂ) ∂haarAddCircle := by
      obtain ⟨r', hr', hS'⟩ := hS.exists_filter h (B * Q N)
      rw [hr', hS'.eq_integral, add_sub_add_right_eq_sub]
    simp only [Function.comp_def, hf]
    have he (N : ℕ) (f : AddCircle T) : ‖aeval (f.toCircle : ℂ) (B * Q N)‖ ^ 2 =
        G f * ‖aeval (f.toCircle : ℂ) (Q N) * aeval (f.toCircle : ℂ) A‖ ^ 2 := by
      have := norm_ne_zero_iff.2 (hA _ (hz f))
      simp only [G, map_mul, norm_mul]
      field_simp
    refine tendsto_integral_of_dominated_convergence (fun f => 4 * ‖G f * S f‖) (fun N => ?_)
      (hGS.norm.const_mul 4) (fun N => ae_of_all _ fun f => ?_) (ae_of_all _ fun f => ?_)
    · exact (AddCircle.fourier _).continuous.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (((hcont _).norm.pow 2).aestronglyMeasurable.mul hS.integrable.aestronglyMeasurable))
    · have h1 : ‖(AddCircle.fourier (i - j) f : ℂ)‖ ≤ 1 := by
        rw [AddCircle.fourier_apply, Circle.norm_coe]
      have h2 : ‖aeval (f.toCircle : ℂ) (Q N) * aeval (f.toCircle : ℂ) A‖ ≤ 2 := by
        have h3 : ((N : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
        linarith [(abs_le.1 (hQz N f)).2]
      rw [norm_mul, Complex.norm_real, he, mul_right_comm, norm_mul, norm_pow, norm_norm]
      calc _ ≤ 1 * (‖G f * S f‖ * 2 ^ 2) := by gcongr
        _ = _ := by ring
    · have h1 : Tendsto (fun N => ‖aeval (f.toCircle : ℂ) (Q N) * aeval (f.toCircle : ℂ) A‖) atTop
          (𝓝 1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ => norm_nonneg _) (fun N => hQz N f) hε
      have h2 := ((h1.pow 2).const_mul (G f)).mul_const (S f)
      rw [one_pow, mul_one] at h2
      simp only [he]
      exact ((Complex.continuous_ofReal.tendsto _).comp h2).const_mul _
  refine ⟨fun k => ⟪y k, y 0⟫_ℝ, fun i j => ?_, ?_, hGS, fun k => by rw [hinner, sub_zero]⟩
  · apply Complex.ofReal_injective
    rw [hinner, hinner, sub_zero]
  · exact hS.nonneg.mono fun f hf => mul_nonneg (sq_nonneg _) hf

/-- **Simulation**: white noise `e` drives the recursion `A y = B e`. There is exactly one bounded
solution `y`, and it is stationary with the spectral density `c * ‖B / A‖ ^ 2`. The recursion can
run forward in time from arbitrary values if `A` has no zeros in the closed unit disc
(`tendsto_sub_of_filter_eq`). -/
theorem existsUnique_simulation (T : ℝ) [Fact (0 < T)] [CompleteSpace E] {e : ℤ → E} {c : ℝ}
    (he : HasAutocorrelation e (Pi.single 0 c)) (hA : ∀ z : ℂ, ‖z‖ = 1 → aeval z A ≠ 0)
    (B : ℝ[X]) :
    ∃ y : ℤ → E, (∀ n, filter y n A = filter e n B) ∧
      (∀ y' : ℤ → E, (∃ K, ∀ n, ‖y' n‖ ≤ K) → (∀ n, filter y' n A = filter e n B) → y' = y) ∧
      ∃ r, HasAutocorrelation y r ∧ HasSpectralDensity r fun f : AddCircle T =>
        (‖aeval (f.toCircle : ℂ) B‖ / ‖aeval (f.toCircle : ℂ) A‖) ^ 2 * c := by
  have hb : ∃ K, ∀ n, ‖filter e n B‖ ≤ K :=
    ⟨_, fun n => norm_filter_le fun k _ => (he.norm_eq_sqrt _).le⟩
  obtain ⟨y, ⟨hy, hyA⟩, hu⟩ := existsUnique_filter_eq hA hb
  exact ⟨y, hyA, fun y' h1 h2 => hu y' ⟨h1, h2⟩,
    (hasSpectralDensity_const he.nonneg_of_single).exists_of_filter_eq he hA hy hyA⟩

/-- If `A` has no zeros in the closed unit disc and `B` has none in the open unit disc, then the
driving noise is the error of the best prediction from the infinite past of the simulated
sequence. -/
theorem innovation_eq_of_filter_eq {e : ℤ → E} {c : ℝ}
    (he : HasAutocorrelation e (Pi.single 0 c)) (hA0 : A.coeff 0 = 1) (hB0 : B.coeff 0 = 1)
    (hA : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z A ≠ 0) (hB : ∀ z : ℂ, ‖z‖ < 1 → aeval z B ≠ 0)
    (hy : ∃ K, ∀ n, ‖y n‖ ≤ K) (hye : ∀ n, filter y n A = filter e n B) (n : ℤ)
    [(past ℝ y n).HasOrthogonalProjection] :
    innovation ℝ y n = e n := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hc := he.nonneg_of_single
  have hSe := hasSpectralDensity_const (T := 1) hc
  obtain ⟨r, hr, hS⟩ := hSe.exists_of_filter_eq he (fun z hz => hA z hz.le) hy hye
  have h1 := hS.norm_innovation_sq_eq_of_rational hr hA0 hB0 (fun z hz => hA z hz.le) hB
    (ae_of_all _ fun f => mul_comm _ _) n
  choose Q hQ0 hQ using fun N : ℕ =>
    ForMathlib.Polynomial.exists_norm_aeval_mul_sub_one_mul_le hB (ε := ((N : ℝ) + 1)⁻¹)
      (by positivity)
  simp only [hB0, mul_one] at hQ0
  have hle (N : ℕ) : ‖filter e n (B * Q N)‖ ^ 2 ≤ c * (1 + ((N : ℝ) + 1)⁻¹) ^ 2 := by
    rw [hSe.norm_filter_sq he]
    refine (integral_mono_of_nonneg (g := fun _ => c * (1 + ((N : ℝ) + 1)⁻¹) ^ 2)
      (ae_of_all _ fun f => by positivity) (integrable_const _) (ae_of_all _ fun f => ?_)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    dsimp only
    rw [mul_comm c, map_mul, mul_comm (aeval _ B)]
    gcongr
    exact (hQ N _ (Circle.norm_coe _)).1
  have hlim : Tendsto (fun N : ℕ => c * (1 + ((N : ℝ) + 1)⁻¹) ^ 2 - c) atTop (𝓝 0) := by
    have hε : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using (((hε.const_add 1).pow 2).const_mul c).sub_const c
  -- the outputs approach the innovation of `y`
  have k1 : Tendsto (fun N => filter e n (B * Q N)) atTop (𝓝 (innovation ℝ y n)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h4 : Tendsto (fun N => ‖filter e n (B * Q N) - innovation ℝ y n‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun N => ?_) hlim
      have h5 := norm_filter_sub_innovation_sq (x := y) (P := A * Q N)
        (by rw [mul_coeff_zero, hA0, hQ0, one_mul]) n
      rw [← filter_filter, funext hye, filter_filter, h1] at h5
      rw [h5]
      exact sub_le_sub_right (hle N) _
    simpa using h4.sqrt
  -- and they approach `e n`, by orthogonality of white noise alone
  have k2 : Tendsto (fun N => filter e n (B * Q N)) atTop (𝓝 (e n)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h4 : Tendsto (fun N => ‖filter e n (B * Q N) - e n‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun N => ?_) hlim
      have hi : ⟪filter e n (B * Q N), e n⟫_ℝ = c := by
        have := he.inner_filter n 0 (B * Q N)
        rw [sub_zero] at this
        rw [this, filter_eq_sum_range _ _ (Nat.lt_succ_self _), Finset.sum_eq_single 0
          (fun i _ hi => by rw [Pi.single_eq_of_ne (by simpa using hi), smul_zero])
          (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h)]
        simp [mul_coeff_zero, hB0, hQ0]
      have hn : ‖e n‖ ^ 2 = c := by
        rw [← real_inner_self_eq_norm_sq, he, sub_self, Pi.single_eq_same]
      rw [norm_sub_sq_real, hi, hn]
      linarith [hle N]
    simpa using h4.sqrt
  exact tendsto_nhds_unique k1 k2

/-- **A minimum delay whitening filter is the Levinson-Durbin filter**: if a filter without zeros in
the open unit disc of the delay turns a stationary sequence into white noise that is not zero, then
it is the optimal prediction error filter for each memory that is at least its degree. -/
theorem HasAutocorrelation.poly_levinson_eq (h : HasAutocorrelation y r) {c : ℝ} (hc : c ≠ 0)
    (hA0 : A.coeff 0 = 1) (hA : ∀ z : ℂ, ‖z‖ < 1 → aeval z A ≠ 0)
    (hw : HasAutocorrelation (fun n => filter y n A) (Pi.single 0 c)) {m : ℕ}
    (hm : A.natDegree ≤ m) : (levinson r m).poly = A := by
  -- the infinite past has a projection in the completion
  let y' : ℤ → UniformSpace.Completion E := fun n => y n
  have hy' : HasAutocorrelation y' r := fun i j => by
    rw [← h i j]; exact UniformSpace.Completion.inner_coe _ _
  have hf (n : ℤ) (P : ℝ[X]) : filter y' n P = (filter y n P : UniformSpace.Completion E) := by
    change _ = UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (filter y n P)
    simp only [filter_eq_sum_range _ _ P.natDegree.lt_succ_self, map_sum, map_smul]
    rfl
  have h1 := hy'.filter_eq_innovation hA0 hA (n := 0) fun i hi => by
    rw [hf, hf, UniformSpace.Completion.inner_coe, hw, Pi.single_eq_of_ne (by lia)]
  have hcn : ‖filter y 0 A‖ ^ 2 = c := by
    rw [← real_inner_self_eq_norm_sq, hw, sub_self, Pi.single_eq_same]
  have h2 (k : ℕ) : c ≤ (levinson r k).error := by
    have := hy'.norm_innovation_sq_le 0 k
    rwa [← h1, hf, UniformSpace.Completion.norm_coe, hcn] at this
  have hc0 : 0 < c := lt_of_le_of_ne (hcn ▸ sq_nonneg _) hc.symm
  refine ((h.det_autocorrelationMatrix_ne_zero_iff_eq_levinson 0 m).1 ?_ A hm hA0 ?_).symm
  · exact isNondeterministic_iff.1 ((isNondeterministic_iff_levinson h.even).2 fun k =>
      (hc0.trans_le (h2 k)).ne') m
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hcn, (h.levinson_spec m).1]
    exact h2 m

/-- **Every minimum delay filter is optimal for some process**: the sequence simulated from white
noise `e` with the recursion `A y = e` is stationary, and `A` is its optimal prediction error filter
for each memory that is at least its degree. -/
theorem exists_poly_levinson_eq [CompleteSpace E] {e : ℤ → E} {c : ℝ} (hc : c ≠ 0)
    (he : HasAutocorrelation e (Pi.single 0 c)) (hA0 : A.coeff 0 = 1)
    (hA : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z A ≠ 0) :
    ∃ (y : ℤ → E) (r : ℤ → ℝ), HasAutocorrelation y r ∧ (∀ n, filter y n A = e n) ∧
      ∀ m, A.natDegree ≤ m → (levinson r m).poly = A := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨y, hy, -, r, hr, -⟩ := existsUnique_simulation 1 he (fun z hz => hA z hz.le) 1
  have hy' (n : ℤ) : filter y n A = e n := by
    rw [hy, ← monomial_zero_one, filter_monomial]; simp
  exact ⟨y, r, hr, hy', fun m hm =>
    hr.poly_levinson_eq hc hA0 (fun z hz => hA z hz.le) (by rwa [funext hy']) hm⟩

/-- White noise exists, so every minimum delay filter is optimal for some sequence. -/
private example (hA0 : A.coeff 0 = 1) (hA : ∀ z : ℂ, ‖z‖ ≤ 1 → aeval z A ≠ 0) :
    ∃ (y : ℤ → lp (fun _ : ℤ => ℝ) 2) (r : ℤ → ℝ), HasAutocorrelation y r ∧
      ∀ m, A.natDegree ≤ m → (levinson r m).poly = A :=
  let ⟨y, r, hr, _, h⟩ :=
    exists_poly_levinson_eq (by simp) (hasAutocorrelation_shifts_single 1) hA0 hA
  ⟨y, r, hr, h⟩

/-- Problem 4.16: a sequence that the filter `1 / (6 - 5 z⁻¹ + z⁻²)` turns into white noise `e` with
mean square one has the innovation `6 e`, so the mean squared error is `36`. -/
private example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e x : ℤ → E}
    (he : HasAutocorrelation e (Pi.single 0 1))
    (hx : ∀ n, x n = (6 : ℝ) • e n - (5 : ℝ) • e (n - 1) + e (n - 2)) (n : ℤ)
    [(past ℝ x n).HasOrthogonalProjection] :
    innovation ℝ x n = (6 : ℝ) • e n ∧ ‖innovation ℝ x n‖ ^ 2 = 36 := by
  have he' : HasAutocorrelation (fun n => (6 : ℝ) • e n) (Pi.single 0 36) := fun i j => by
    rw [real_inner_smul_left, real_inner_smul_right, he, Pi.single_apply, Pi.single_apply]
    split_ifs <;> norm_num
  have h1 (n : ℤ) : ‖e n‖ = 1 := by
    have := he n n
    rw [real_inner_self_eq_norm_sq, sub_self, Pi.single_eq_same] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  suffices h : innovation ℝ x n = (6 : ℝ) • e n from
    ⟨h, by rw [h, norm_smul, h1]; norm_num⟩
  refine innovation_eq_of_filter_eq (A := 1) (B := 1 - C (5 / 6) * X + C (1 / 6) * X ^ 2) he'
    (by simp) (by simp) (by simp) (fun z hz h0 => ?_) ⟨12, fun n => ?_⟩ (fun n => ?_) n
  · have h2 : (z - 2) * (z - 3) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one] at h0
      norm_num at h0
      linear_combination 6 * h0
    rcases mul_eq_zero.1 h2 with h | h <;> rw [sub_eq_zero.1 h] at hz <;> norm_num at hz
  · rw [hx]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    simp only [norm_smul, h1]; norm_num
  · rw [← monomial_zero_one, filter_monomial, C_mul_X_pow_eq_monomial, C_mul_X_eq_monomial, map_add,
      map_sub, filter_monomial, filter_monomial, filter_monomial, hx, smul_smul, smul_smul]
    norm_num [smul_smul]

end Cslib.LinearPrediction
