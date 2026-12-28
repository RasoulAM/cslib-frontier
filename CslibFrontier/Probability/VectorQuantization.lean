/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Integral.Average

import CslibFrontier.Foundations.MeasureTheory.Function.ConditionalExpectation
import CslibFrontier.Probability.MeanSquareEstimation

/-!
# Vector quantization

A vector quantizer sends the index `I` of a code vector `y I` in place of a random vector `X`. This
file proves the conditions for the least mean squared error. For a given codebook the best encoder
takes a nearest code vector, and for a given encoder the best code vectors are the centroids, that
is, the means of `X` over the cells of the encoder. The Lloyd iteration, also known as the k-means
algorithm, uses the two steps in turn, so it does not increase the error.

## Main definitions

* `Cslib.Probability.quantizationError`: the root of the mean squared error of a quantizer.
* `Cslib.Probability.centroid`: the codebook of the centroids of the cells.
* `Cslib.Probability.lloyd`: the Lloyd iteration for a codebook.

## Main results

* `Cslib.Probability.quantizationError_nearestPtInd_le`: the nearest neighbor condition.
* `Cslib.Probability.quantizationError_centroid_le`: the centroid condition.
* `Cslib.Probability.quantizationError_lloyd_le`: the Lloyd iteration does not increase the error.
* `Cslib.Probability.exists_quantizationError_iterate_lloyd_eq`: for a finite training set the error
  is constant after finitely many iterations.
* `Cslib.Probability.measure_tie_eq_zero`: in an optimal quantizer, ties of the code vector that
  is sent with a different one have probability zero.
* `Cslib.Probability.norm_sub_toLp_le`: the parts of a vector can be coded one by one.

## Implementation notes

The nearest code vector is that of Mathlib, `MeasureTheory.SimpleFunc.nearestPtInd`, which takes the
least index if there are several. It is defined for a sequence and the bound `N`, so a codebook here
has the `N + 1` vectors `y 0` to `y N`. The centroid of a cell of probability zero is zero; the
book leaves the choice open. Such a cell does not contribute to the error.

The zero probability boundary condition of the book (p. 355) does not hold as stated there. An
optimal codebook can have equal code vectors if `X` has fewer values than there are code vectors,
and then ties can have a positive probability. The book also states the condition for inputs with
the same distance to any two code vectors. This is stronger, and it fails for the values `0`, `1`
and `-1` with these as the codebook: `0` has the same distance to `1` and `-1`. Two examples after
`Cslib.Probability.measure_tie_eq_zero` show this. The theorem is about ties of the code vector that
is sent with one that is different from it.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §11.2,
  §11.3 (Lemmas 11.2.2, 11.3.1 and 11.3.2) and §12.8
-/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace Cslib.Probability

variable {Ω ι E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E]

/-- The root of the mean squared error of a vector quantizer for the random vector `X`, with the
index `I` that the encoder sends and the codebook `y`. It is infinite if the error is not almost
everywhere strongly measurable. -/
@[expose] noncomputable def quantizationError (μ : Measure Ω) (X : Ω → E) (y : ι → E)
    (I : Ω → ι) : ℝ≥0∞ :=
  eLpNorm (fun ω => X ω - y (I ω)) 2 μ

/-- The error does not change if the vector and the index change on a null set. -/
private theorem quantizationError_congr {X X' : Ω → E} {I J : Ω → ι} (h : X =ᵐ[μ] X')
    (hJ : I =ᵐ[μ] J) (y : ι → E) : quantizationError μ X y I = quantizationError μ X' y J :=
  eLpNorm_congr_ae (by filter_upwards [h, hJ] with ω h₁ h₂; rw [h₁, h₂])

section NormedSpace

variable [NormedSpace ℝ E]

/-- The codebook of the centroids: the mean of `X` over each cell of the encoder `I`. It is zero for
a cell of probability zero. -/
@[expose] noncomputable def centroid (μ : Measure Ω) (X : Ω → E) (I : Ω → ι) (i : ι) : E :=
  ⨍ ω in I ⁻¹' {i}, X ω ∂μ

/-- The centroid of the cell of the index is the conditional expectation. -/
private theorem condExp_ae_eq_centroid [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] [CompleteSpace E] [IsFiniteMeasure μ] {X : Ω → E} {I : Ω → ι}
    (hX : Integrable X μ) (hI : Measurable I) :
    μ[X | MeasurableSpace.comap I inferInstance] =ᵐ[μ] fun ω => centroid μ X I (I ω) :=
  condExp_comap_ae_eq hX hI

/-- The output for the codebook of the centroids has the mean of `X`. -/
theorem integral_centroid [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] [CompleteSpace E] [IsFiniteMeasure μ] {X : Ω → E} {I : Ω → ι}
    (hX : Integrable X μ) (hI : Measurable I) :
    ∫ ω, centroid μ X I (I ω) ∂μ = ∫ ω, X ω ∂μ := by
  rw [← integral_congr_ae (condExp_ae_eq_centroid hX hI), integral_condExp hI.comap_le]

variable [MeasurableSpace E] [BorelSpace E]

/-- The Lloyd iteration for a codebook `y 0, …, y N`: the centroids of its nearest neighbor
cells. -/
@[expose] noncomputable def lloyd (μ : Measure Ω) (X : Ω → E) (N : ℕ) (y : ℕ → E) : ℕ → E :=
  centroid μ X fun ω => SimpleFunc.nearestPtInd y N (X ω)

/-- The Lloyd iteration does not change if the vector changes on a null set. -/
private theorem lloyd_congr {X X' : Ω → E} (h : X =ᵐ[μ] X') (N : ℕ) (y : ℕ → E) :
    lloyd μ X N y = lloyd μ X' N y := by
  ext1 i
  have hs : (fun ω => SimpleFunc.nearestPtInd y N (X ω)) ⁻¹' {i} =ᵐ[μ]
      (fun ω => SimpleFunc.nearestPtInd y N (X' ω)) ⁻¹' {i} :=
    (h.fun_comp fun x => SimpleFunc.nearestPtInd y N x = i).mono fun _ h => Iff.of_eq h
  rw [lloyd, lloyd, centroid, centroid, Measure.restrict_congr_set hs]
  exact average_congr (ae_restrict_of_ae h)

end NormedSpace

variable [MeasurableSpace E] [BorelSpace E]

/-- **The nearest neighbor condition.** For the codebook `y 0, …, y N` no encoder has a smaller
error than the one that sends the least index of a nearest code vector. -/
theorem quantizationError_nearestPtInd_le {X : Ω → E} (hX : AEStronglyMeasurable X μ) (y : ℕ → E)
    {N : ℕ} {I : Ω → ℕ} (hI : ∀ ω, I ω ≤ N) :
    quantizationError μ X y (fun ω => SimpleFunc.nearestPtInd y N (X ω)) ≤
      quantizationError μ X y I := by
  refine eLpNorm_mono (hX.sub (((SimpleFunc.nearestPt y N).stronglyMeasurable.aestronglyMeasurable
    (μ := μ.map X)).comp_aemeasurable hX.aemeasurable)) fun ω => ?_
  have h := SimpleFunc.edist_nearestPt_le y (X ω) (hI ω)
  rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, dist_comm,
    dist_comm (y _), dist_eq_norm, dist_eq_norm] at h
  exact h

variable [InnerProductSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure μ]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] {X : Ω → E} {I : Ω → ι}

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The centroid condition.** For the encoder `I` no codebook has a smaller error than that of the
centroids. -/
theorem quantizationError_centroid_le (hX : Integrable X μ) (hI : Measurable I) (y : ι → E) :
    quantizationError μ X (centroid μ X I) I ≤ quantizationError μ X y I := by
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_sub_condExp_le hI.comap_le hX
    (Z := fun ω => y (I ω)) ?_)
  · filter_upwards [condExp_ae_eq_centroid hX hI] with ω h
    simp [h]
  · exact ((StronglyMeasurable.of_discrete (f := y)).comp_measurable
      (comap_measurable I)).aestronglyMeasurable

omit [MeasurableSpace E] [BorelSpace E] in
/-- The error is orthogonal to the output for the codebook of the centroids. -/
theorem integral_inner_centroid (hX : MemLp X 2 μ) (hI : Measurable I) :
    ∫ ω, ⟪X ω, centroid μ X I (I ω)⟫_ℝ ∂μ = ∫ ω, ‖centroid μ X I (I ω)‖ ^ 2 ∂μ := by
  have h := condExp_ae_eq_centroid (hX.integrable one_le_two) hI
  refine (integral_congr_ae ?_).trans ((integral_inner_condExp hI.comap_le hX).trans
    (integral_congr_ae ?_))
  all_goals filter_upwards [h] with ω hω; rw [hω]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The second moments of the output and of the error add up to that of `X`, for the codebook of the
centroids. -/
theorem integral_norm_sq_eq_add_centroid (hX : MemLp X 2 μ) (hI : Measurable I) :
    ∫ ω, ‖X ω‖ ^ 2 ∂μ = ∫ ω, ‖X ω - centroid μ X I (I ω)‖ ^ 2 ∂μ +
      ∫ ω, ‖centroid μ X I (I ω)‖ ^ 2 ∂μ := by
  have h := condExp_ae_eq_centroid (hX.integrable one_le_two) hI
  rw [integral_norm_sq_eq_add_condExp hI.comap_le hX]
  congr 1
  all_goals refine integral_congr_ae ?_; filter_upwards [h] with ω hω; rw [hω]

/-- **The Lloyd iteration does not increase the error.** -/
theorem quantizationError_lloyd_le (hX : Integrable X μ) (N : ℕ) (y : ℕ → E) :
    quantizationError μ X (lloyd μ X N y)
        (fun ω => SimpleFunc.nearestPtInd (lloyd μ X N y) N (X ω)) ≤
      quantizationError μ X y (fun ω => SimpleFunc.nearestPtInd y N (X ω)) := by
  refine (quantizationError_nearestPtInd_le hX.1 _
    (I := fun ω => SimpleFunc.nearestPtInd y N (X ω)) fun _ =>
    SimpleFunc.nearestPtInd_le _ _ _).trans ?_
  obtain ⟨X', hX', h⟩ := hX.1
  have hI : (fun ω => SimpleFunc.nearestPtInd y N (X ω)) =ᵐ[μ]
      fun ω => SimpleFunc.nearestPtInd y N (X' ω) := h.fun_comp (SimpleFunc.nearestPtInd y N)
  rw [lloyd_congr h, quantizationError_congr h hI, quantizationError_congr h hI]
  exact quantizationError_centroid_le (hX.congr h)
    ((SimpleFunc.measurable _).comp hX'.measurable) y

/-- **For a finite training set the error is constant after finitely many iterations.** -/
theorem exists_quantizationError_iterate_lloyd_eq [Finite Ω] (hX : Integrable X μ)
    (N : ℕ) (y : ℕ → E) :
    ∃ n₀, ∀ n ≥ n₀, quantizationError μ X ((lloyd μ X N)^[n] y)
        (fun ω => SimpleFunc.nearestPtInd ((lloyd μ X N)^[n] y) N (X ω)) =
      quantizationError μ X ((lloyd μ X N)^[n₀] y)
        (fun ω => SimpleFunc.nearestPtInd ((lloyd μ X N)^[n₀] y) N (X ω)) := by
  let D (z : ℕ → E) := quantizationError μ X z fun ω => SimpleFunc.nearestPtInd z N (X ω)
  have hD : Antitone fun n => D ((lloyd μ X N)^[n] y) := antitone_nat_of_succ_le fun n => by
    rw [Function.iterate_succ_apply']
    exact quantizationError_lloyd_le hX N _
  have hfin : (Set.range fun n => D ((lloyd μ X N)^[n] y)).Finite := by
    have h : (Set.range fun J : Ω → Fin (N + 1) =>
      D (centroid μ X fun ω => (J ω : ℕ))).Finite := Set.finite_range _
    refine (h.insert (D y)).subset ?_
    rintro _ ⟨_ | n, rfl⟩
    · exact .inl rfl
    · refine .inr ⟨fun ω => ⟨SimpleFunc.nearestPtInd ((lloyd μ X N)^[n] y) N (X ω),
        Nat.lt_succ_of_le (SimpleFunc.nearestPtInd_le _ _ _)⟩, ?_⟩
      simp only [Function.iterate_succ_apply', lloyd]
  obtain ⟨_, ⟨n₀, rfl⟩, hmin⟩ := hfin.exists_minimal ⟨_, 0, rfl⟩
  exact ⟨n₀, fun n hn => le_antisymm (hD hn) (hmin ⟨n, rfl⟩ (hD hn))⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- If no codebook is better for the encoder `I`, the error has the mean zero over each cell. -/
private theorem setIntegral_sub_eq_zero_of_le (hX : MemLp X 2 μ) (hI : Measurable I) {y : ι → E}
    (h : quantizationError μ X y I ≤ quantizationError μ X (centroid μ X I) I) (i : ι) :
    ∫ ω in I ⁻¹' {i}, (X ω - y i) ∂μ = 0 := by
  have hXi := hX.integrable one_le_two
  have hc := condExp_ae_eq_centroid hXi hI
  have hy := ae_eq_condExp_of_eLpNorm_sub_le hI.comap_le hX (Z := fun ω => y (I ω))
    ((StronglyMeasurable.of_discrete (f := y)).comp_measurable
      (comap_measurable I)).aestronglyMeasurable
    (h.trans_eq (eLpNorm_congr_ae (hc.mono fun ω hω => by simp [hω])))
  rw [integral_sub hXi.integrableOn (integrable_const _), sub_eq_zero,
    ← setIntegral_condExp hI.comap_le hXi ⟨{i}, .singleton i, rfl⟩]
  refine setIntegral_congr_ae (hI (.singleton i)) (hy.mono fun ω hω hi => ?_)
  rw [← hω]
  exact congrArg y hi

omit [MeasurableSpace E] [BorelSpace E] in
private theorem measure_tie_eq_zero_of_stronglyMeasurable (hXm : StronglyMeasurable X)
    (hX : MemLp X 2 μ) (hI : Measurable I) {y : ι → E}
    (hopt : ∀ (z : ι → E) (J : Ω → ι), Measurable J →
      quantizationError μ X y I ≤ quantizationError μ X z J) {i j : ι} (hy : y i ≠ y j) :
    μ {ω | I ω = i ∧ ‖X ω - y i‖ = ‖X ω - y j‖} = 0 := by
  have hij : i ≠ j := fun h => hy (congrArg y h)
  classical
  set S := {ω | I ω = i ∧ ‖X ω - y i‖ = ‖X ω - y j‖}
  have hS : MeasurableSet S := (hI (.singleton i)).inter (measurableSet_eq_fun
    (hXm.sub stronglyMeasurable_const).norm.measurable
    (hXm.sub stronglyMeasurable_const).norm.measurable)
  let J : Ω → ι := S.piecewise (fun _ => j) I
  have hJ : Measurable J := measurable_const.piecewise hS hI
  have hIJ : quantizationError μ X y J = quantizationError μ X y I := by
    have hm {J : Ω → ι} (hJ : Measurable J) : AEStronglyMeasurable (fun ω => X ω - y (J ω)) μ :=
      (hXm.sub ((StronglyMeasurable.of_discrete (f := y)).comp_measurable hJ)).aestronglyMeasurable
    refine eLpNorm_congr_norm_ae (hm hJ) (hm hI) (Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ S
    · simp only [J, Set.piecewise_eq_of_mem _ _ _ h, h.1, h.2]
    · simp only [J, Set.piecewise_eq_of_notMem _ _ _ h]
  have hint (k : ι) (s : Set Ω) : IntegrableOn (fun ω => X ω - y k) s μ :=
    ((hX.integrable one_le_two).sub (integrable_const _)).integrableOn
  have zI := setIntegral_sub_eq_zero_of_le hX hI (hopt _ I hI)
  have zJ := setIntegral_sub_eq_zero_of_le hX hJ (hIJ.trans_le (hopt _ J hJ))
  have ei : I ⁻¹' {i} = J ⁻¹' {i} ∪ S := by
    ext ω
    by_cases h : ω ∈ S
    · simp [h, h.1]
    · simp [J, h]
  have ej : J ⁻¹' {j} = I ⁻¹' {j} ∪ S := by
    ext ω
    by_cases h : ω ∈ S
    · simp [J, h]
    · simp [J, h]
  have di : Disjoint (J ⁻¹' {i}) S := Set.disjoint_left.2 fun ω h hs => hij.symm (by
    simpa [J, hs] using h)
  have dj : Disjoint (I ⁻¹' {j}) S := Set.disjoint_left.2 fun ω h hs => hij (hs.1.symm.trans h)
  have h1 := zI i
  rw [ei, setIntegral_union di hS (hint _ _) (hint _ _), zJ i, zero_add] at h1
  have h2 := zJ j
  rw [ej, setIntegral_union dj hS (hint _ _) (hint _ _), zI j, zero_add] at h2
  have h3 := integral_sub (hint i S) (hint j S)
  simp only [sub_sub_sub_cancel_left, setIntegral_const, h1, h2, sub_zero] at h3
  rcases smul_eq_zero.1 h3 with h | h
  · exact (measureReal_eq_zero_iff).1 h
  · exact absurd (sub_eq_zero.1 h).symm hy

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Ties have probability zero.** In an optimal quantizer, almost no input that is sent as `y i`
is as close to another code vector `y j ≠ y i`. -/
theorem measure_tie_eq_zero (hX : MemLp X 2 μ) (hI : Measurable I) {y : ι → E}
    (hopt : ∀ (z : ι → E) (J : Ω → ι), Measurable J →
      quantizationError μ X y I ≤ quantizationError μ X z J) {i j : ι} (hy : y i ≠ y j) :
    μ {ω | I ω = i ∧ ‖X ω - y i‖ = ‖X ω - y j‖} = 0 := by
  obtain ⟨X', hX', h⟩ := hX.aestronglyMeasurable
  rw [← measure_tie_eq_zero_of_stronglyMeasurable hX' (hX.ae_eq h) hI (fun z J hJ => ?_) hy]
  · refine measure_congr ?_
    filter_upwards [h] with ω hω
    exact Iff.of_eq (congrArg (fun x => I ω = i ∧ ‖x - y i‖ = ‖x - y j‖) hω)
  · rw [← quantizationError_congr h .rfl, ← quantizationError_congr h .rfl]
    exact hopt z J hJ

/-- With equal code vectors, ties in an optimal quantizer can have positive probability: here the
input is always zero, and so are both code vectors. -/
private example : ∃ (y : Fin 2 → ℝ) (I : Unit → Fin 2),
    (∀ (z : Fin 2 → ℝ) (J : Unit → Fin 2),
      quantizationError .count (fun _ => (0 : ℝ)) y I ≤
        quantizationError .count (fun _ => 0) z J) ∧
    Measure.count {ω | I ω = 0 ∧ ‖(0 : ℝ) - y 0‖ = ‖(0 : ℝ) - y 1‖} ≠ 0 :=
  ⟨0, 0, fun z J => by simp [quantizationError], by simp⟩

/-- In an optimal quantizer with distinct code vectors, an input can have the same distance to two
of them, if another one is closer: here the inputs and the code vectors are `0`, `1` and `-1`. -/
private example : ∃ X : Fin 3 → ℝ, Function.Injective X ∧
    (∀ (z : Fin 3 → ℝ) (J : Fin 3 → Fin 3),
      quantizationError .count X X id ≤ quantizationError .count X z J) ∧
    Measure.count {ω | ‖X ω - X 1‖ = ‖X ω - X 2‖} ≠ 0 := by
  refine ⟨![0, 1, -1], ?_, fun z J => by simp [quantizationError], ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> norm_num
  · rw [Measure.count_ne_zero_iff]
    exact ⟨0, by simp⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Countable ι] [CompleteSpace E] [InnerProductSpace ℝ E] [IsFiniteMeasure μ] in
/-- **Partitioned vector quantization.** If each part `x k` of a vector is coded by a nearest code
vector of its own codebook `y k`, the result is a nearest one among all combinations. -/
theorem norm_sub_toLp_le {K : Type*} [Fintype K] {κ : K → Type*} {F : K → Type*}
    [∀ k, NormedAddCommGroup (F k)] (x : PiLp 2 F) (y : ∀ k, κ k → F k) {J : ∀ k, κ k}
    (hJ : ∀ k i, ‖x k - y k (J k)‖ ≤ ‖x k - y k i‖) (J' : ∀ k, κ k) :
    ‖x - WithLp.toLp 2 fun k => y k (J k)‖ ≤ ‖x - WithLp.toLp 2 fun k => y k (J' k)‖ := by
  simp only [PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hJ k (J' k)) 2)

end Cslib.Probability
