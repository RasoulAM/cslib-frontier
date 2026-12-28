/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Privacy.DifferentialPrivacy.Histogram
public import CslibFrontier.Probability.HockeyStickMixture
public import CslibFrontier.Probability.IID.Fintype
public import CslibFrontier.Probability.PMF.ExactCoupling
public import CslibFrontier.Probability.PMF.UniformSplit
public import CslibFrontier.Probability.PoissonBinomial
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EmbeddingPerm
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Symmetry
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Probability.UniformEmbedding
import CslibFrontier.Tactic.UniformRelabel

/-!
# Privacy amplification by subsampling

Running an `(ε, δ)`-differentially private mechanism on a random subsample of rate `γ ∈ [0, 1]`
amplifies its privacy parameters to
`(log (1 + γ * (exp ε - 1)), γ * δ)` (`amplifiedEpsilon γ ε`, `ENNReal.ofReal γ * δ`).

This module formalizes `(ε, δ)`-DP amplification upper bounds for both Poisson subsampling and
uniform without-replacement (WOR) subsampling over discrete `PMF` mechanisms, built directly on the
hockey-stick mixture contraction engine in `CslibFrontier.Probability.HockeyStickMixture`:

1. **Amplified privacy budget & mixture lifting:**
   * `amplifiedEpsilon γ ε := Real.log (1 + γ * (Real.exp ε - 1))`, with nonnegativity,
     monotonicity (`amplifiedEpsilon_le`), strict contraction (`amplifiedEpsilon_lt` for
     `γ < 1` and `0 < ε`), linear upper bound `γ * (exp ε - 1)`, exponential identity
     (`ofReal_exp_amplifiedEpsilon`), and boundary evaluations at `γ = 0, 1` and `ε = 0`.
   * `DifferentiallyPrivate.of_mix` (and `DifferentiallyPrivateWithValidBudget.of_amplified`):
     general lifting from hockey-stick bounds on mixture components to `(ε', γ * δ)`-DP.
2. **Poisson subsampling amplification:**
   * Optional-row Poisson subsampling (`poissonSubsample γ x` on `ι → Option X`, keeping each
     record independently with probability `γ` and masking dropped rows to `none`):
     `(log (1 + γ * (exp ε - 1)), γ * δ)`-DP under both add/remove adjacency
     (`OptionAddRemoveAdjacent`, `differentiallyPrivate_poissonSubsample_addRemove`) and
     replacement-plus-add/remove adjacency (`HammingAdjacent`,
     `differentiallyPrivate_poissonSubsample_hamming`, plus restriction to full datasets
     `ι → X` via `some ∘ x` in `differentiallyPrivate_poissonSubsample_full`).
   * Histogram Poisson subsampling (`poissonSubsampleHistogram γ h` on `Histogram X`, thinning
     each bin independently via `Cslib.Probability.PMF.poissonBinomial (List.replicate (h a) γ)`):
     `(log (1 + γ * (exp ε - 1)), γ * δ)`-DP under the library's canonical add/remove
     `HistogramAdjacent` (`differentiallyPrivate_poissonSubsampleHistogram`).
3. **Uniform without-replacement (WOR) subsampling (`m` out of `n`):**
   * Ordered WOR subsampling (`worSubsample m hm x` via a uniform injection `Fin m ↪ ι`):
     using the explicit swap coupling (`worSwapCoupling`) between injections avoiding vs.
     hitting a distinguished index `i`, every coupled pair is `HammingAdjacent`, so no
     permutation-invariance assumption on the base mechanism `M : (Fin m → X) → PMF R` is
     needed. This yields amplification with rate `γ = m / n` (`Cslib.Probability.PMF.natRatioI`)
     under replacement `HammingAdjacent` (`differentiallyPrivate_worSubsample`), and add/remove
     amplification with rate `m / (n + 1)` comparing `x : ι → X` against
     `Option.elim · v x : Option ι → X` (`hockeyStick_worSubsample_option_le`,
     `hockeyStick_option_worSubsample_le`).
   * Unordered `m`-subset bridge (`worSubsampleSubset`): uniform `m`-subsets
     `{s : Finset ι // s.card = m}` are the pushforward of uniform injections `Fin m ↪ ι`
     (`map_image_uniformOfFintype_emb`), transferring WOR amplification directly to
     histogram-valued mechanisms (`differentiallyPrivate_worSubsampleSubset_histogram`).

## Main definitions

* `Cslib.Privacy.amplifiedEpsilon`: amplified privacy loss `log (1 + γ * (exp ε - 1))`.
* `Cslib.Privacy.OptionAddRemoveAdjacent`: add/remove adjacency on `ι → Option X`.
* `Cslib.Privacy.poissonSubsample`: Poisson subsampling on `ι → Option X`.
* `Cslib.Privacy.poissonSubsampleHistogram`: independent binomial thinning on `Histogram X`.
* `Cslib.Privacy.worSubsample`, `Cslib.Privacy.worSubsampleSubset`: uniform without-replacement
  subsampling operators on ordered tuples and unordered `m`-subsets.

## Main results

* `Cslib.Privacy.DifferentiallyPrivate.of_mix`: mixture contraction lifting to
  `DifferentiallyPrivate`.
* `Cslib.Privacy.differentiallyPrivate_poissonSubsample_addRemove`,
  `Cslib.Privacy.differentiallyPrivate_poissonSubsample_hamming`,
  `Cslib.Privacy.differentiallyPrivate_poissonSubsample_full`: Poisson subsampling DP amplification
  for optional-row and full datasets.
* `Cslib.Privacy.differentiallyPrivate_poissonSubsampleHistogram`: Poisson subsampling DP
  amplification for `HistogramAdjacent`.
* `Cslib.Privacy.worSwapCoupling`: exact swap coupling between `m`-injections missing vs. hitting
  a fixed coordinate.
* `Cslib.Privacy.differentiallyPrivate_worSubsample`: WOR replacement-adjacency amplification
  upper bound at rate `m / |ι|`.
* `Cslib.Privacy.hockeyStick_worSubsample_option_le`,
  `Cslib.Privacy.hockeyStick_option_worSubsample_le`: WOR add/remove-adjacency amplification
  upper bounds at rate `m / (|ι| + 1)`.
* `Cslib.Privacy.differentiallyPrivate_worSubsampleSubset_histogram`: unordered `m`-subset WOR
  amplification for histogram mechanisms.
-/

open scoped ENNReal unitInterval

public section

namespace Cslib.Privacy

open Cslib.Probability.PMF
  (mix mix_apply mix_self mix_bind bind_mix mix_map hockeyStick hockeyStick_self hockeyStick_mix_le
   hockeyStick_mix_right hockeyStick_right_mix_le hockeyStick_bind_mixture_le_of_le coin coin_apply
   natRatioI poissonBinomial poissonBinomial_nil poissonBinomial_cons uniformOfFintype
   uniformOfFinset uniformOfFintype_apply uniformOfFinset_apply uniformOfFintype_prod_map_fst
   uniformOfFintype_finset_map_val uniformOfFintype_map_eq_uniformOfFinset_of_equiv
   uniformOfFinset_split_subset uniformOfFintype_embedding_map_image IsCoupling)

section AmplifiedBudget

/-- The privacy loss after subsampling at rate `γ ∈ [0, 1]` from a base privacy loss `ε`:
`log (1 + γ * (exp ε - 1))`. -/
@[expose] noncomputable def amplifiedEpsilon (γ : I) (ε : ℝ) : ℝ :=
  Real.log (1 + (γ : ℝ) * (Real.exp ε - 1))

private theorem one_le_one_add_mul_exp_sub_one (γ : I) {ε : ℝ} (hε : 0 ≤ ε) :
    1 ≤ 1 + (γ : ℝ) * (Real.exp ε - 1) := by
  have h1 : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  linarith [mul_nonneg γ.property.1 h1]

private theorem pos_one_add_mul_exp_sub_one (γ : I) (ε : ℝ) :
    0 < 1 + (γ : ℝ) * (Real.exp ε - 1) := by
  have hrew : 1 + (γ : ℝ) * (Real.exp ε - 1) = (1 - (γ : ℝ)) + (γ : ℝ) * Real.exp ε := by ring
  rw [hrew]
  rcases eq_or_lt_of_le γ.property.1 with hγ0 | hγpos
  · rw [← hγ0]; norm_num
  · linarith [sub_nonneg.mpr γ.property.2, mul_pos hγpos (Real.exp_pos ε)]

/-- For `0 ≤ ε`, the amplified privacy loss is nonnegative. -/
theorem amplifiedEpsilon_nonneg (γ : I) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ amplifiedEpsilon γ ε :=
  Real.log_nonneg (one_le_one_add_mul_exp_sub_one γ hε)

/-- For `0 ≤ ε`, subsampling never increases the privacy loss: `amplifiedEpsilon γ ε ≤ ε`. -/
theorem amplifiedEpsilon_le (γ : I) {ε : ℝ} (hε : 0 ≤ ε) :
    amplifiedEpsilon γ ε ≤ ε := by
  have h1 : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  calc amplifiedEpsilon γ ε
      ≤ Real.log (Real.exp ε) := by
        refine Real.log_le_log (pos_one_add_mul_exp_sub_one γ ε) ?_
        nlinarith [γ.property.2]
    _ = ε := Real.log_exp ε

/-- For strict subsampling (`γ < 1`) and positive base privacy loss (`0 < ε`), the amplified
privacy loss is strictly smaller than `ε`. -/
theorem amplifiedEpsilon_lt (γ : I) (hγ : (γ : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    amplifiedEpsilon γ ε < ε := by
  have h1 : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  calc amplifiedEpsilon γ ε
      < Real.log (Real.exp ε) := by
        refine Real.log_lt_log (pos_one_add_mul_exp_sub_one γ ε) ?_
        nlinarith
    _ = ε := Real.log_exp ε

/-- Subsampling at rate `0` yields zero privacy loss. -/
@[simp] theorem amplifiedEpsilon_zero_rate (ε : ℝ) : amplifiedEpsilon 0 ε = 0 := by
  simp [amplifiedEpsilon]

/-- Subsampling at rate `1` leaves the privacy loss unchanged. -/
@[simp] theorem amplifiedEpsilon_one_rate (ε : ℝ) : amplifiedEpsilon 1 ε = ε := by
  simp [amplifiedEpsilon]

/-- Amplifying zero privacy loss yields zero privacy loss. -/
@[simp] theorem amplifiedEpsilon_zero (γ : I) : amplifiedEpsilon γ 0 = 0 := by
  simp [amplifiedEpsilon]

/-- Standard linear-in-`γ` upper bound: `amplifiedEpsilon γ ε ≤ γ * (exp ε - 1)`. -/
theorem amplifiedEpsilon_le_mul_exp_sub_one (γ : I) (ε : ℝ) :
    amplifiedEpsilon γ ε ≤ (γ : ℝ) * (Real.exp ε - 1) := by
  simpa only [amplifiedEpsilon, add_sub_cancel_left] using
    Real.log_le_sub_one_of_pos (pos_one_add_mul_exp_sub_one γ ε)

/-- Exponentiating `amplifiedEpsilon γ ε` in `ℝ≥0∞` gives `1 + γ * (exp ε - 1)`. -/
theorem ofReal_exp_amplifiedEpsilon (γ : I) {ε : ℝ} (hε : 0 ≤ ε) :
    ENNReal.ofReal (Real.exp (amplifiedEpsilon γ ε)) =
      1 + ENNReal.ofReal γ * (ENNReal.ofReal (Real.exp ε) - 1) := by
  have hsub : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  rw [amplifiedEpsilon, Real.exp_log (pos_one_add_mul_exp_sub_one γ ε),
    ENNReal.ofReal_add zero_le_one (mul_nonneg γ.property.1 hsub),
    ENNReal.ofReal_one, ENNReal.ofReal_mul γ.property.1,
    ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]

private theorem hockeyStick_mix_amplified_le {β : Type*} (γ : I) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞}
    {μ₀ μ₁ μ₁' : PMF β}
    (h11' : hockeyStick (ENNReal.ofReal (Real.exp ε)) μ₁ μ₁' ≤ δ)
    (h10 : hockeyStick (ENNReal.ofReal (Real.exp ε)) μ₁ μ₀ ≤ δ) :
    hockeyStick (ENNReal.ofReal (Real.exp (amplifiedEpsilon γ ε)))
        (mix γ μ₁ μ₀) (mix γ μ₁' μ₀) ≤
      ENNReal.ofReal γ * δ := by
  rw [ofReal_exp_amplifiedEpsilon γ hε]
  have hα : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)
  exact (hockeyStick_mix_le hα γ μ₀ μ₁ μ₁').trans
    (mul_le_mul_of_nonneg_left (max_le h11' h10) zero_le)

private theorem hockeyStick_mix_right_amplified {β : Type*} (γ : I) {ε : ℝ} (hε : 0 ≤ ε)
    (μ₀ μ₁ : PMF β) :
    hockeyStick (ENNReal.ofReal (Real.exp (amplifiedEpsilon γ ε))) (mix γ μ₁ μ₀) μ₀ =
      ENNReal.ofReal γ * hockeyStick (ENNReal.ofReal (Real.exp ε)) μ₁ μ₀ := by
  rw [ofReal_exp_amplifiedEpsilon γ hε]
  exact hockeyStick_mix_right (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)) γ μ₀ μ₁

private theorem hockeyStick_right_mix_amplified_le {β : Type*} (γ : I) {ε : ℝ} (hε : 0 ≤ ε)
    (μ₀ μ₁ : PMF β) :
    hockeyStick (ENNReal.ofReal (Real.exp (amplifiedEpsilon γ ε))) μ₀ (mix γ μ₁ μ₀) ≤
      ENNReal.ofReal γ * hockeyStick (ENNReal.ofReal (Real.exp ε)) μ₀ μ₁ := by
  rw [ofReal_exp_amplifiedEpsilon γ hε]
  exact hockeyStick_right_mix_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)) γ μ₀ μ₁

/-- **Mixture lifting to differential privacy**: if every `Adj`-adjacent pair `(x, y)` admits
a shared-base mixture representation `M x = mix γ μ₁ μ₀`, `M y = mix γ μ₁' μ₀` with
`hockeyStick (exp ε) μ₁ μ₁' ≤ δ` and `hockeyStick (exp ε) μ₁ μ₀ ≤ δ`, then `M` is
`(amplifiedEpsilon γ ε, γ * δ)`-differentially private. -/
theorem DifferentiallyPrivate.of_mix {D R : Type*} {Adj : D → D → Prop}
    {M : D → PMF R} {γ : I} {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (h : ∀ ⦃x y⦄, Adj x y → ∃ μ₀ μ₁ μ₁' : PMF R,
      M x = mix γ μ₁ μ₀ ∧ M y = mix γ μ₁' μ₀ ∧
      hockeyStick (ENNReal.ofReal (Real.exp ε)) μ₁ μ₁' ≤ δ ∧
      hockeyStick (ENNReal.ofReal (Real.exp ε)) μ₁ μ₀ ≤ δ) :
    DifferentiallyPrivate Adj M (amplifiedEpsilon γ ε) (ENNReal.ofReal γ * δ) := by
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro x y hxy
  obtain ⟨μ₀, μ₁, μ₁', hx, hy, h11', h10⟩ := h hxy
  rw [hx, hy]
  exact hockeyStick_mix_amplified_le γ hε h11' h10

/-- Valid privacy budgets are preserved under subsampling amplification: if `0 ≤ ε`, `δ < 1`, and
`M` satisfies `(amplifiedEpsilon γ ε, γ * δ)`-DP, then `M` has a valid amplified budget. -/
theorem DifferentiallyPrivateWithValidBudget.of_amplified {D R : Type*} {Adj : D → D → Prop}
    {M : D → PMF R} {γ : I} {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε) (hδ : δ < 1)
    (hM : DifferentiallyPrivate Adj M (amplifiedEpsilon γ ε) (ENNReal.ofReal γ * δ)) :
    DifferentiallyPrivateWithValidBudget Adj M (amplifiedEpsilon γ ε) (ENNReal.ofReal γ * δ) where
  epsilon_nonneg := amplifiedEpsilon_nonneg γ hε
  delta_lt_one :=
    (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr γ.property.2)).trans_lt hδ
  privateAtBudget := hM

end AmplifiedBudget

section PoissonOption

variable {ι X R : Type*}

/-- Add/remove adjacency on optional-row datasets `ι → Option X`: two datasets agree on all but at
most one index, and at any index where they differ one of the two rows is `none`. -/
@[expose] def OptionAddRemoveAdjacent (x y : ι → Option X) : Prop :=
  HammingAdjacent x y ∧ ∀ i, x i ≠ y i → x i = none ∨ y i = none

@[refl] theorem OptionAddRemoveAdjacent.refl (x : ι → Option X) : OptionAddRemoveAdjacent x x :=
  ⟨HammingAdjacent.refl x, fun _ h => absurd rfl h⟩

theorem OptionAddRemoveAdjacent.symm {x y : ι → Option X} (h : OptionAddRemoveAdjacent x y) :
    OptionAddRemoveAdjacent y x :=
  ⟨h.1.symm, fun i hi => (h.2 i (Ne.symm hi)).symm⟩

/-- Clearing one row to `none` yields an `OptionAddRemoveAdjacent` dataset. -/
theorem optionAddRemoveAdjacent_update_none [DecidableEq ι] (x : ι → Option X) (i : ι) :
    OptionAddRemoveAdjacent x (Function.update x i none) := by
  refine ⟨hammingAdjacent_update x i none, fun j hj => ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · exact Or.inr (Function.update_self j none x)
  · exact absurd (Function.update_of_ne hji none x).symm hj

/-- Poisson subsampling on optional-row datasets `ι → Option X`: each index `i : ι` is kept
independently with probability `γ` and masked to `none` with probability `1 - γ`. -/
@[expose] noncomputable def poissonSubsample [Fintype ι] (γ : I) (x : ι → Option X) :
    PMF (ι → Option X) :=
  (Probability.PMF.pi fun _ : ι => coin γ).map fun keep i => if keep i then x i else none

/-- Poisson subsampling at rate `0` deterministically outputs the all-`none` dataset. -/
theorem poissonSubsample_zero [Fintype ι] (x : ι → Option X) :
    poissonSubsample 0 x = PMF.pure (fun _ => none) := by
  have hcoin : (fun _ : ι => coin 0) = fun _ => PMF.pure false :=
    funext fun _ => by ext b; cases b <;> simp [coin_apply]
  rw [poissonSubsample, hcoin, Probability.PMF.pi_pure (fun _ : ι => false), PMF.pure_map]
  simp

/-- Poisson subsampling at rate `1` deterministically returns the original dataset. -/
theorem poissonSubsample_one [Fintype ι] (x : ι → Option X) :
    poissonSubsample 1 x = PMF.pure x := by
  have hcoin : (fun _ : ι => coin 1) = fun _ => PMF.pure true :=
    funext fun _ => by ext b; cases b <;> simp [coin_apply]
  rw [poissonSubsample, hcoin, Probability.PMF.pi_pure (fun _ : ι => true), PMF.pure_map]
  simp

/-- Peeling coordinate `i` out of `poissonSubsample γ x` expresses it as a `γ`-mixture of inserting
`x i` at coordinate `i` into a subsample of `Function.update x i none` and keeping coordinate `i`
absent. -/
theorem poissonSubsample_eq_mix [Fintype ι] [DecidableEq ι] (γ : I) (x : ι → Option X) (i : ι) :
    poissonSubsample γ x =
      mix γ
        ((poissonSubsample γ (Function.update x i none)).map fun r => Function.update r i (x i))
        (poissonSubsample γ (Function.update x i none)) := by
  let mask (y : ι → Option X) (keep : ι → Bool) : ι → Option X :=
    fun j => if keep j then y j else none
  have hmask_const (b : Bool) :
      (Probability.PMF.pi (Function.update (fun _ : ι => coin γ) i (PMF.pure b))).map
          (mask (Function.update x i none)) =
        poissonSubsample γ (Function.update x i none) := by
    let f (j : ι) : Bool → Bool := if j = i then fun _ => b else id
    have hpush :
        (Probability.PMF.pi fun _ : ι => coin γ).map (fun keep j => f j (keep j)) =
          Probability.PMF.pi (Function.update (fun _ : ι => coin γ) i (PMF.pure b)) := by
      rw [← Probability.PMF.pi_map]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, show f j = fun _ => b from ite_eq_left rfl]
        exact PMF.map_const (coin γ) b
      · rw [Function.update_of_ne hj, show f j = id from ite_eq_right hj]
        exact PMF.map_id (coin γ)
    rw [← hpush, PMF.map_comp, poissonSubsample]
    congr 1
    funext keep j
    by_cases hj : j = i
    · subst hj; simp [mask]
    · simp [mask, f, hj]
  rw [poissonSubsample, ← Probability.PMF.pi_bind_update (fun _ : ι => coin γ) i, PMF.map_bind, mix]
  congr 1 with b : 1
  cases b
  · rw [ite_eq_right Bool.false_ne_true, ← hmask_const false]
    refine Probability.PMF.map_congr_on_support _ _ _ fun keep hkeep => ?_
    have hki : keep i = false := by
      have h := (Probability.PMF.mem_support_pi_iff _ _).mp hkeep i
      simpa only [Function.update_self, PMF.mem_support_pure_iff] using h
    funext j
    by_cases hj : j = i
    · subst hj; simp [mask, hki]
    · simp [mask, hj]
  · rw [ite_eq_left rfl, ← hmask_const true, PMF.map_comp]
    refine Probability.PMF.map_congr_on_support _ _ _ fun keep hkeep => ?_
    have hki : keep i = true := by
      have h := (Probability.PMF.mem_support_pi_iff _ _).mp hkeep i
      simpa only [Function.update_self, PMF.mem_support_pure_iff] using h
    funext j
    by_cases hj : j = i
    · subst hj; simp [mask, hki]
    · simp [mask, hj]

private theorem mem_support_poissonSubsample_update_none [Fintype ι] [DecidableEq ι] (γ : I)
    (x : ι → Option X) (i : ι) {r : ι → Option X}
    (hr : r ∈ (poissonSubsample γ (Function.update x i none)).support) : r i = none := by
  rw [poissonSubsample, PMF.mem_support_map_iff] at hr
  obtain ⟨keep, -, rfl⟩ := hr
  simp

/-- **Poisson subsampling amplification (add/remove adjacency)**: if `M` is `(ε, δ)`-DP under
`OptionAddRemoveAdjacent` with `0 ≤ ε`, then running `M` on a rate-`γ` Poisson subsample is
`(log (1 + γ * (exp ε - 1)), γ * δ)`-DP under `OptionAddRemoveAdjacent`. -/
theorem differentiallyPrivate_poissonSubsample_addRemove [Fintype ι]
    {M : (ι → Option X) → PMF R} {ε : ℝ} {δ : ℝ≥0∞} (γ : I) (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate OptionAddRemoveAdjacent M ε δ) :
    DifferentiallyPrivate OptionAddRemoveAdjacent
      (fun x => (poissonSubsample γ x).bind M)
      (amplifiedEpsilon γ ε) (ENNReal.ofReal γ * δ) := by
  classical
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro x y hxy
  by_cases heq : x = y
  · subst heq
    rw [hockeyStick_self
      (ENNReal.one_le_ofReal.mpr (Real.one_le_exp (amplifiedEpsilon_nonneg γ hε)))]
    exact zero_le
  obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
  have hupd_eq : Function.update x i none = Function.update y i none := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hxy.1.eq_of_ne hi hj]
  set base := poissonSubsample γ (Function.update x i none)
  have hbase_y : poissonSubsample γ (Function.update y i none) = base := by
    dsimp only [base]; rw [hupd_eq]
  have hsub_add (z : ι → Option X) :
      (poissonSubsample γ z).bind M =
        mix γ ((poissonSubsample γ (Function.update z i none)).bind fun r =>
            M (Function.update r i (z i)))
          ((poissonSubsample γ (Function.update z i none)).bind M) := by
    rw [poissonSubsample_eq_mix γ z i, mix_bind, PMF.bind_map]
    rfl
  rcases hxy.2 i hi with hxi | hyi
  · have hx_eq : Function.update x i none = x := Function.update_eq_self_iff.mpr hxi.symm
    rw [hsub_add y, hbase_y, show poissonSubsample γ x = base by dsimp only [base]; rw [hx_eq]]
    refine (hockeyStick_right_mix_amplified_le γ hε _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine hockeyStick_bind_mixture_le_of_le _ base _ _ fun r hr => ?_
    have hri : r i = none := mem_support_poissonSubsample_update_none γ x i hr
    have hadj : OptionAddRemoveAdjacent r (Function.update r i (y i)) := by
      refine ⟨hammingAdjacent_update r i (y i), fun j hj => ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · exact Or.inl hri
      · exact absurd (Function.update_of_ne hji _ _).symm hj
    exact DifferentiallyPrivate.iff_hockeyStick_le.mp hM hadj
  · have hy_eq : Function.update y i none = y := Function.update_eq_self_iff.mpr hyi.symm
    rw [hsub_add x, show poissonSubsample γ y = base by dsimp only [base]; rw [hupd_eq, hy_eq],
      hockeyStick_mix_right_amplified γ hε]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine hockeyStick_bind_mixture_le_of_le _ base _ _ fun r hr => ?_
    have hri : r i = none := mem_support_poissonSubsample_update_none γ x i hr
    have hadj : OptionAddRemoveAdjacent (Function.update r i (x i)) r := by
      refine ⟨(hammingAdjacent_update r i (x i)).symm, fun j hj => ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · exact Or.inr hri
      · exact absurd (Function.update_of_ne hji _ _) hj
    exact DifferentiallyPrivate.iff_hockeyStick_le.mp hM hadj

/-- Pure-DP specialization of `differentiallyPrivate_poissonSubsample_addRemove`. -/
theorem differentiallyPrivate_poissonSubsample_addRemove_of_pure [Fintype ι]
    {M : (ι → Option X) → PMF R} {ε : ℝ} (γ : I) (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate OptionAddRemoveAdjacent M ε 0) :
    DifferentiallyPrivate OptionAddRemoveAdjacent
      (fun x => (poissonSubsample γ x).bind M) (amplifiedEpsilon γ ε) 0 := by
  simpa only [mul_zero] using differentiallyPrivate_poissonSubsample_addRemove γ hε hM

/-- **Poisson subsampling amplification (Hamming replacement-plus-add/remove adjacency)**: if `M`
is `(ε, δ)`-DP under `HammingAdjacent` on `ι → Option X` with `0 ≤ ε`, then running `M` on a
rate-`γ` Poisson subsample is `(log (1 + γ * (exp ε - 1)), γ * δ)`-DP under `HammingAdjacent`. -/
theorem differentiallyPrivate_poissonSubsample_hamming [Fintype ι]
    {M : (ι → Option X) → PMF R} {ε : ℝ} {δ : ℝ≥0∞} (γ : I) (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) :
    DifferentiallyPrivate HammingAdjacent
      (fun x => (poissonSubsample γ x).bind M)
      (amplifiedEpsilon γ ε) (ENNReal.ofReal γ * δ) := by
  classical
  refine DifferentiallyPrivate.of_mix hε fun x y hxy => ?_
  by_cases heq : x = y
  · subst heq
    refine ⟨(poissonSubsample γ x).bind M, (poissonSubsample γ x).bind M,
      (poissonSubsample γ x).bind M, (mix_self γ _).symm, (mix_self γ _).symm, ?_, ?_⟩ <;>
      simp [hockeyStick_self (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε))]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
  have hupd_eq : Function.update x i none = Function.update y i none := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hxy.eq_of_ne hi hj]
  set base := poissonSubsample γ (Function.update x i none)
  refine ⟨base.bind M,
    base.bind (fun r => M (Function.update r i (x i))),
    base.bind (fun r => M (Function.update r i (y i))), ?_, ?_, ?_, ?_⟩
  · rw [poissonSubsample_eq_mix γ x i, mix_bind, PMF.bind_map]; rfl
  · rw [poissonSubsample_eq_mix γ y i, ← hupd_eq, mix_bind, PMF.bind_map]; rfl
  · refine hockeyStick_bind_mixture_le_of_le _ base _ _ fun r _ => ?_
    refine DifferentiallyPrivate.iff_hockeyStick_le.mp hM ?_
    have h1 : Function.update (Function.update r i (x i)) i (y i) = Function.update r i (y i) :=
      Function.update_idem (f := r) ..
    rw [← h1]
    exact hammingAdjacent_update _ i (y i)
  · refine hockeyStick_bind_mixture_le_of_le _ base _ _ fun r _ => ?_
    exact DifferentiallyPrivate.iff_hockeyStick_le.mp hM (hammingAdjacent_update r i (x i)).symm

/-- Pure-DP specialization of `differentiallyPrivate_poissonSubsample_hamming`. -/
theorem differentiallyPrivate_poissonSubsample_hamming_of_pure [Fintype ι]
    {M : (ι → Option X) → PMF R} {ε : ℝ} (γ : I) (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HammingAdjacent M ε 0) :
    DifferentiallyPrivate HammingAdjacent
      (fun x => (poissonSubsample γ x).bind M) (amplifiedEpsilon γ ε) 0 := by
  simpa only [mul_zero] using differentiallyPrivate_poissonSubsample_hamming γ hε hM

/-- **Poisson subsampling amplification on full datasets (`ι → X`)**: embedding `x : ι → X` as
`some ∘ x : ι → Option X` and running an `(ε, δ)`-DP mechanism under `HammingAdjacent` on
`ι → Option X` gives `(log (1 + γ * (exp ε - 1)), γ * δ)`-DP under `HammingAdjacent` on
`ι → X`. -/
theorem differentiallyPrivate_poissonSubsample_full [Fintype ι]
    {M : (ι → Option X) → PMF R} {ε : ℝ} {δ : ℝ≥0∞} (γ : I) (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) :
    DifferentiallyPrivate HammingAdjacent
      (fun x : ι → X => (poissonSubsample γ (some ∘ x)).bind M)
      (amplifiedEpsilon γ ε) (ENNReal.ofReal γ * δ) :=
  (differentiallyPrivate_poissonSubsample_hamming γ hε hM).comp (fun x => some ∘ x)
    fun _ _ hxy _ hi _ hj => hxy (fun h => hi (congrArg some h)) (fun h => hj (congrArg some h))

end PoissonOption

section PoissonHistogram

variable {X R : Type*}

private theorem poissonBinomial_replicate_succ (n : ℕ) (γ : I) :
    poissonBinomial (List.replicate (n + 1) γ) =
      mix γ ((poissonBinomial (List.replicate n γ)).map (· + 1))
        (poissonBinomial (List.replicate n γ)) := by
  rw [List.replicate_succ, poissonBinomial_cons, mix]
  congr 1 with b : 1
  cases b
  · exact PMF.map_id _
  · rfl

private theorem poissonBinomial_replicate_zero_rate (n : ℕ) :
    poissonBinomial (List.replicate n 0) = PMF.pure 0 := by
  induction n with
  | zero => simp [poissonBinomial_nil]
  | succ n ih => simp [poissonBinomial_replicate_succ, ih]

private theorem poissonBinomial_replicate_one_rate (n : ℕ) :
    poissonBinomial (List.replicate n 1) = PMF.pure n := by
  induction n with
  | zero => simp [poissonBinomial_nil]
  | succ n ih => simp [poissonBinomial_replicate_succ, ih]

/-- Poisson subsampling on histograms `Histogram X`: each bin count `h a` is independently thinned
via the binomial law `poissonBinomial (List.replicate (h a) γ)`. -/
@[expose] noncomputable def poissonSubsampleHistogram [Fintype X] (γ : I) (h : Histogram X) :
    PMF (Histogram X) :=
  Probability.PMF.piFintype fun a => poissonBinomial (List.replicate (h a) γ)

theorem poissonSubsampleHistogram_zero [Fintype X] (h : Histogram X) :
    poissonSubsampleHistogram 0 h = PMF.pure 0 := by
  ext s
  rw [poissonSubsampleHistogram, Probability.PMF.piFintype_apply, PMF.pure_apply]
  by_cases hs : s = 0
  · subst hs; simp [poissonBinomial_replicate_zero_rate]
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hs
    rw [ite_eq_right hs]
    exact Finset.prod_eq_zero (Finset.mem_univ a)
      (by simp [poissonBinomial_replicate_zero_rate, show s a ≠ 0 from ha])

theorem poissonSubsampleHistogram_one [Fintype X] (h : Histogram X) :
    poissonSubsampleHistogram 1 h = PMF.pure h := by
  ext s
  rw [poissonSubsampleHistogram, Probability.PMF.piFintype_apply, PMF.pure_apply]
  by_cases hs : s = h
  · subst hs; simp [poissonBinomial_replicate_one_rate]
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hs
    rw [ite_eq_right hs]
    exact Finset.prod_eq_zero (Finset.mem_univ a)
      (by simp [poissonBinomial_replicate_one_rate, ha])

/-- Adding one record of type `a` to a histogram turns `poissonSubsampleHistogram` into a
`γ`-mixture of incrementing bin `a` by `1` and leaving the subsampled histogram unchanged. -/
theorem poissonSubsampleHistogram_update_succ [Fintype X] [DecidableEq X] (γ : I)
    (h : Histogram X) (a : X) :
    poissonSubsampleHistogram γ (Function.update h a (h a + 1)) =
      mix γ ((poissonSubsampleHistogram γ h).map fun s => Function.update s a (s a + 1))
        (poissonSubsampleHistogram γ h) := by
  let a₀ : ↥(Finset.univ : Finset X) := ⟨a, Finset.mem_univ a⟩
  let eX : ↥(Finset.univ : Finset X) ≃ X := Equiv.subtypeUnivEquiv Finset.mem_univ
  let e : (↥(Finset.univ : Finset X) → ℕ) ≃ (X → ℕ) :=
    { toFun := fun f x => f (eX.symm x)
      invFun := fun s i => s i.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hpi (ν : X → PMF ℕ) :
      Probability.PMF.piFintype ν =
        (Probability.PMF.piFintype (fun i : ↥(Finset.univ : Finset X) => ν i.val)).map e := by
    ext s
    rw [Probability.PMF.map_apply_eq_of_unique _ (a₀ := e.symm s) (e.apply_symm_apply s)
        (fun _ _ h' => e.injective (h'.trans (e.apply_symm_apply s).symm)),
      Probability.PMF.piFintype_apply, Probability.PMF.piFintype_apply]
    exact (Fintype.prod_equiv eX _ _ fun _ => rfl).symm
  let baseRest := Probability.PMF.piFintype (fun i : ↥((Finset.univ : Finset X).erase a) =>
    poissonBinomial (List.replicate (h i.val) γ))
  have hbase : poissonSubsampleHistogram γ h =
      baseRest.bind fun rest =>
        (poissonBinomial (List.replicate (h a) γ)).map fun y =>
          e (Probability.PMF.combineFinsetElem a₀ y rest) := by
    rw [poissonSubsampleHistogram, hpi, Probability.PMF.piFintype_finset_eq_bind_erase a₀,
      PMF.map_bind]
    congr 1 with rest : 1
    rw [PMF.map_comp]
    rfl
  have hrest_eq :
      (fun i : ↥((Finset.univ : Finset X).erase a) =>
          poissonBinomial (List.replicate (Function.update h a (h a + 1) i.val) γ)) =
        fun i : ↥((Finset.univ : Finset X).erase a) =>
          poissonBinomial (List.replicate (h i.val) γ) := by
    funext i
    rw [Function.update_of_ne (Finset.mem_erase.mp i.property).1]
  rw [poissonSubsampleHistogram, hpi, Probability.PMF.piFintype_finset_eq_bind_erase a₀, hrest_eq,
    Function.update_self, poissonBinomial_replicate_succ, PMF.map_bind]
  simp_rw [mix_map]
  rw [bind_mix]
  have hright : (baseRest.bind fun rest =>
      ((poissonBinomial (List.replicate (h a) γ)).map
        (Probability.PMF.combineFinsetElem a₀ · rest)).map e) =
      poissonSubsampleHistogram γ h := by
    rw [hbase]
    congr 1 with rest : 1
    rw [PMF.map_comp]; rfl
  rw [hright]
  congr 1
  rw [hbase, PMF.map_bind]
  congr 1 with rest : 1
  simp only [PMF.map_comp]
  congr 1
  funext y b
  by_cases hb : b = a
  · subst hb; simp [e, eX, a₀, Probability.PMF.combineFinsetElem]
  · simp [e, eX, a₀, Probability.PMF.combineFinsetElem, hb]

/-- **Poisson subsampling amplification for histograms (`HistogramAdjacent`)**: if `M` is
`(ε, δ)`-DP under `HistogramAdjacent` with `0 ≤ ε`, then running `M` on a rate-`γ` Poisson
subsample of the histogram is `(log (1 + γ * (exp ε - 1)), γ * δ)`-DP under
`HistogramAdjacent`. -/
theorem differentiallyPrivate_poissonSubsampleHistogram [Fintype X]
    {M : Histogram X → PMF R} {ε : ℝ} {δ : ℝ≥0∞} (γ : I) (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HistogramAdjacent M ε δ) :
    DifferentiallyPrivate HistogramAdjacent
      (fun h => (poissonSubsampleHistogram γ h).bind M)
      (amplifiedEpsilon γ ε) (ENNReal.ofReal γ * δ) := by
  classical
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro h₁ h₂ h12
  by_cases heq : h₁ = h₂
  · subst heq
    rw [hockeyStick_self
      (ENNReal.one_le_ofReal.mpr (Real.one_le_exp (amplifiedEpsilon_nonneg γ hε)))]
    exact zero_le
  obtain ⟨a, ha⟩ := Function.ne_iff.mp heq
  have hdist1 : Nat.dist (h₁ a) (h₂ a) = 1 ∧ ∀ b ≠ a, h₁ b = h₂ b := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun b => Nat.dist (h₁ b) (h₂ b))
      (Finset.mem_univ a)
    have hpos : 0 < Nat.dist (h₁ a) (h₂ a) :=
      Nat.pos_of_ne_zero fun h => ha (Nat.eq_of_dist_eq_zero h)
    have hle : histogramL1Dist h₁ h₂ ≤ 1 := h12
    rw [histogramL1Dist, ← hsplit] at hle
    refine ⟨by omega, fun b hb => ?_⟩
    have hsum0 : ∑ c ∈ Finset.univ.erase a, Nat.dist (h₁ c) (h₂ c) = 0 := by omega
    exact Nat.eq_of_dist_eq_zero
      ((Finset.sum_eq_zero_iff.mp hsum0) b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩))
  have hadj_succ (s : Histogram X) :
      HistogramAdjacent (Function.update s a (s a + 1)) s := by
    change histogramL1Dist (Function.update s a (s a + 1)) s ≤ 1
    rw [histogramL1Dist, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
    have hrest : ∑ b ∈ Finset.univ.erase a, Nat.dist (Function.update s a (s a + 1) b) (s b) = 0 :=
      Finset.sum_eq_zero fun b hb => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hb).1, Nat.dist_self]
    rw [hrest, add_zero, Nat.dist]
    omega
  have hcases : h₁ a = h₂ a + 1 ∨ h₂ a = h₁ a + 1 := by
    have hd := hdist1.1
    rw [Nat.dist] at hd
    omega
  rcases hcases with hgt | hlt
  · have hh1 : h₁ = Function.update h₂ a (h₂ a + 1) := by
      funext b
      by_cases hb : b = a
      · subst hb; simp [hgt]
      · simp [hb, hdist1.2 b hb]
    rw [hh1, poissonSubsampleHistogram_update_succ γ h₂ a, mix_bind, PMF.bind_map,
      hockeyStick_mix_right_amplified γ hε]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    exact hockeyStick_bind_mixture_le_of_le _ (poissonSubsampleHistogram γ h₂) _ _ fun s _ =>
      DifferentiallyPrivate.iff_hockeyStick_le.mp hM (hadj_succ s)
  · have hh2 : h₂ = Function.update h₁ a (h₁ a + 1) := by
      funext b
      by_cases hb : b = a
      · subst hb; simp [hlt]
      · simp [hb, (hdist1.2 b hb).symm]
    rw [hh2, poissonSubsampleHistogram_update_succ γ h₁ a, mix_bind, PMF.bind_map]
    refine (hockeyStick_right_mix_amplified_le γ hε _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    exact hockeyStick_bind_mixture_le_of_le _ (poissonSubsampleHistogram γ h₁) _ _ fun s _ =>
      DifferentiallyPrivate.iff_hockeyStick_le.mp hM (hadj_succ s).symm

/-- Pure-DP specialization of `differentiallyPrivate_poissonSubsampleHistogram`. -/
theorem differentiallyPrivate_poissonSubsampleHistogram_of_pure [Fintype X]
    {M : Histogram X → PMF R} {ε : ℝ} (γ : I) (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HistogramAdjacent M ε 0) :
    DifferentiallyPrivate HistogramAdjacent
      (fun h => (poissonSubsampleHistogram γ h).bind M) (amplifiedEpsilon γ ε) 0 := by
  simpa only [mul_zero] using differentiallyPrivate_poissonSubsampleHistogram γ hε hM

end PoissonHistogram

section WORSubsampling

variable {ι X R : Type*}

open Classical in
/-- Uniform without-replacement (WOR) subsampling of `m` ordered records from a dataset
`x : ι → X` (with `m ≤ |ι|`): sample a uniform injection `f : Fin m ↪ ι` and return `x ∘ f`. -/
@[expose] noncomputable def worSubsample [Fintype ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (x : ι → X) : PMF (Fin m → X) :=
  letI : Nonempty (Fin m ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
  (uniformOfFintype (Fin m ↪ ι)).map fun (f : Fin m ↪ ι) => x ∘ ⇑f

/-- WOR subsampling `0` records deterministically returns the empty tuple `Fin.elim0`. -/
theorem worSubsample_zero [Fintype ι] (x : ι → X) :
    worSubsample 0 (Nat.zero_le _) x = PMF.pure Fin.elim0 := by
  classical
  rw [worSubsample]
  have hconst : (fun (f : Fin 0 ↪ ι) => x ∘ ⇑f) = fun _ => Fin.elim0 :=
    funext fun _ => funext fun i => i.elim0
  rw [hconst]
  exact PMF.map_const _ _

section SwapCoupling

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private def replaceEmbAt {m : ℕ} (f : Fin m ↪ ι) (j : ι) (hj : ¬ ∃ t : Fin m, f t = j)
    (k : Fin m) : Fin m ↪ ι where
  toFun t := if t = k then j else f t
  inj' t₁ t₂ h := by
    by_cases h1 : t₁ = k <;> by_cases h2 : t₂ = k
    · exact h1.trans h2.symm
    · simp only [h1, h2, ↓reduceIte] at h; exact absurd ⟨t₂, h.symm⟩ hj
    · simp only [h1, h2, ↓reduceIte] at h; exact absurd ⟨t₁, h⟩ hj
    · simp only [h1, h2, ↓reduceIte] at h; exact f.injective h

omit [Fintype ι] [DecidableEq ι] in
private theorem replaceEmbAt_apply {m : ℕ} (f : Fin m ↪ ι) (j : ι)
    (hj : ¬ ∃ t : Fin m, f t = j) (k t : Fin m) :
    replaceEmbAt f j hj k t = if t = k then j else f t := rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem replaceEmbAt_hammingAdjacent {m : ℕ} (f : Fin m ↪ ι) (j : ι)
    (hj : ¬ ∃ t : Fin m, f t = j) (k : Fin m) :
    HammingAdjacent (⇑f) (⇑(replaceEmbAt f j hj k)) := by
  intro t₁ ht₁ t₂ ht₂
  have h1 : t₁ = k := by_contra fun h => ht₁ (by simp [replaceEmbAt_apply, h])
  have h2 : t₂ = k := by_contra fun h => ht₂ (by simp [replaceEmbAt_apply, h])
  exact h1.trans h2.symm

private theorem embWithout_nonempty {m : ℕ} (hm_lt : m < Fintype.card ι) (i : ι) :
    ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i).Nonempty := by
  have hcard : Fintype.card (Fin m) ≤ Fintype.card {j : ι // j ≠ i} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨g.trans (Function.Embedding.subtype _),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨t, ht⟩ => (g t).property ht⟩⟩

private theorem embWith_nonempty {m : ℕ} (hm_pos : 0 < m) (hm : m ≤ Fintype.card ι) (i : ι) :
    ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i).Nonempty := by
  obtain ⟨f₀⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := ι) (by simpa using hm)
  let t₀ : Fin m := ⟨0, hm_pos⟩
  exact ⟨f₀.trans (Equiv.swap (f₀ t₀) i).toEmbedding,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t₀, by simp⟩⟩⟩

private theorem uniformOfFintype_emb_eq_mix {m : ℕ} (hm_pos : 0 < m) (hm_lt : m < Fintype.card ι)
    (i : ι) :
    have : Nonempty (Fin m ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hm_lt.le)
    uniformOfFintype (Fin m ↪ ι) =
      mix (natRatioI m (Fintype.card ι) hm_lt.le)
        (uniformOfFinset
          ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i)
          (embWith_nonempty hm_pos hm_lt.le i))
        (uniformOfFinset
          ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i)
          (embWithout_nonempty hm_lt i)) := by
  intro this
  set A := (Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i
  set B := (Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i
  have hsdiff : (Finset.univ : Finset (Fin m ↪ ι)) \ A = B := by ext f; simp [A, B]
  have hA : A.Nonempty := embWithout_nonempty hm_lt i
  have hB : B.Nonempty := embWith_nonempty hm_pos hm_lt.le i
  have hsplit := uniformOfFinset_split_subset (Finset.subset_univ A) hA (hsdiff ▸ hB)
  have huniv :
      uniformOfFintype (Fin m ↪ ι) =
        uniformOfFinset Finset.univ (hA.mono (Finset.subset_univ A)) := by
    ext f; simp [uniformOfFintype_apply, uniformOfFinset_apply]
  have hcardB : (Finset.univ : Finset (Fin m ↪ ι)).card - A.card = B.card := by
    rw [← Finset.card_sdiff_of_subset (Finset.subset_univ A), hsdiff]
  have hprob := Probability.prob_uniformOfFintype_embedding_mem_range (ι := Fin m) (α := ι) i
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_fin] at hprob
  have hBcard_eq : (Finset.univ.filter fun e : Fin m ↪ ι => i ∈ Set.range e).card = B.card := by
    congr 1; ext e; simp [B, Set.mem_range]
  have hrate : natRatioI ((Finset.univ : Finset (Fin m ↪ ι)).card - A.card)
      (Finset.univ : Finset (Fin m ↪ ι)).card (Nat.sub_le _ _) =
      natRatioI m (Fintype.card ι) hm_lt.le := by
    ext
    change (((Finset.univ : Finset (Fin m ↪ ι)).card - A.card : ℕ) : ℝ) /
        ((Finset.univ : Finset (Fin m ↪ ι)).card : ℝ) = (m : ℝ) / (Fintype.card ι : ℝ)
    rw [hcardB, ← hBcard_eq, Finset.card_univ]
    exact hprob
  rw [huniv, hsplit, hrate]
  change mix _ (uniformOfFinset (Finset.univ \ A) _) (uniformOfFinset A hA) = _
  simp only [hsdiff]
  rfl

/-- **WOR swap coupling**: for `0 < m < |ι|` and any coordinate `i : ι`, there is an exact
coupling `ω` between uniform `m`-injections avoiding `i` and uniform `m`-injections hitting `i`
such that every pair `(f, g)` in `ω.support` is `HammingAdjacent` (differing in at most one
slot). -/
theorem worSwapCoupling {m : ℕ} (hm_pos : 0 < m) (hm_lt : m < Fintype.card ι) (i : ι) :
    ∃ (hA : ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i).Nonempty)
      (hB : ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i).Nonempty)
      (ω : PMF ((Fin m ↪ ι) × (Fin m ↪ ι))),
      IsCoupling ω
        (uniformOfFinset
          ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i) hA)
        (uniformOfFinset
          ((Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i) hB) ∧
      ∀ p ∈ ω.support, HammingAdjacent (⇑p.1) (⇑p.2) := by
  set A := (Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i
  set B := (Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i
  have hA : A.Nonempty := embWithout_nonempty hm_lt i
  have hB : B.Nonempty := embWith_nonempty hm_pos hm_lt.le i
  have : Nonempty A := Finset.nonempty_coe_sort.mpr hA
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let Φ : A × Fin m → Fin m ↪ ι := fun p =>
    replaceEmbAt p.1.val i (Finset.mem_filter.mp p.1.property).2 p.2
  let ω : PMF ((Fin m ↪ ι) × (Fin m ↪ ι)) :=
    (uniformOfFintype (A × Fin m)).map fun p => (p.1.val, Φ p)
  refine ⟨hA, hB, ω, ⟨?_, ?_⟩, fun p hp => ?_⟩
  · change ((uniformOfFintype (A × Fin m)).map fun p => (p.1.val, Φ p)).map Prod.fst = _
    rw [PMF.map_comp, show Prod.fst ∘ (fun p : A × Fin m => (p.1.val, Φ p)) =
        Subtype.val ∘ Prod.fst from rfl, ← PMF.map_comp, uniformOfFintype_prod_map_fst,
      uniformOfFintype_finset_map_val]
  · change ((uniformOfFintype (A × Fin m)).map fun p => (p.1.val, Φ p)).map Prod.snd = _
    rw [PMF.map_comp]
    refine uniformOfFintype_map_eq_uniformOfFinset_of_equiv Φ B hB
      (fun p => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.2, by simp [Φ, replaceEmbAt_apply]⟩⟩)
      fun g₁ hg₁ g₂ hg₂ => ?_
    obtain ⟨k₁, hk₁⟩ := (Finset.mem_filter.mp hg₁).2
    obtain ⟨k₂, hk₂⟩ := (Finset.mem_filter.mp hg₂).2
    let τ : Equiv.Perm (Fin m) := Equiv.swap k₁ k₂
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
      (τ.toEmbedding.trans g₁) g₂ (τ.toEmbedding.trans g₁).injective g₂.injective
    have hπi : π i = i := by
      simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, τ,
        Equiv.swap_apply_right, hk₁, hk₂] using hπ k₂
    let act (π' : Equiv.Perm ι) (hπ'i : π' i = i) (τ' : Equiv.Perm (Fin m)) :
        A × Fin m → A × Fin m := fun p =>
      (⟨τ'.toEmbedding.trans (p.1.val.trans π'.toEmbedding),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨t, ht⟩ =>
          (Finset.mem_filter.mp p.1.property).2 ⟨τ' t, π'.injective (ht.trans hπ'i.symm)⟩⟩⟩,
        τ'.symm p.2)
    let e : A × Fin m ≃ A × Fin m :=
      { toFun := act π hπi τ
        invFun := act π.symm (π.injective (by simp [hπi])) τ.symm
        left_inv := fun ⟨⟨_, _⟩, _⟩ =>
          Prod.ext (Subtype.ext (DFunLike.ext _ _ fun _ => by simp [act])) (by simp [act])
        right_inv := fun ⟨⟨_, _⟩, _⟩ =>
          Prod.ext (Subtype.ext (DFunLike.ext _ _ fun _ => by simp [act])) (by simp [act]) }
    refine ⟨e, fun p => ?_⟩
    have hΦ_eq : Φ (e p) = τ.toEmbedding.trans ((Φ p).trans π.toEmbedding) := by
      ext t
      by_cases ht : t = τ.symm p.2
      · subst ht; simp [Φ, e, act, replaceEmbAt_apply, hπi]
      · have ht' : τ t ≠ p.2 := fun h => ht (τ.injective (by simpa using h))
        simp [Φ, e, act, replaceEmbAt_apply, ht, ht']
    rw [hΦ_eq]
    refine ⟨fun h => DFunLike.ext _ _ fun t => π.injective ?_, fun h => DFunLike.ext _ _ fun t => by
        simpa only [h, Function.Embedding.trans_apply, Equiv.toEmbedding_apply] using hπ t⟩
    simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
      using (congrArg (fun g : Fin m ↪ ι => g (τ.symm t)) h).trans (hπ (τ.symm t)).symm
  · obtain ⟨q, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact replaceEmbAt_hammingAdjacent q.1.val i (Finset.mem_filter.mp q.1.property).2 q.2

end SwapCoupling

/-- **Uniform without-replacement (WOR) subsampling amplification (replacement adjacency)**:
if `M : (Fin m → X) → PMF R` is `(ε, δ)`-DP under `HammingAdjacent` with `0 ≤ ε`, then running
`M` on a uniform ordered `m`-subsample of `x : ι → X` (`m ≤ |ι|`) is
`(log (1 + (m / |ι|) * (exp ε - 1)), (m / |ι|) * δ)`-DP under `HammingAdjacent`. No symmetry or
permutation-invariance hypothesis on `M` is required. -/
theorem differentiallyPrivate_worSubsample [Fintype ι]
    (m : ℕ) (hm : m ≤ Fintype.card ι) {M : (Fin m → X) → PMF R}
    {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) :
    DifferentiallyPrivate HammingAdjacent
      (fun x : ι → X => (worSubsample m hm x).bind M)
      (amplifiedEpsilon (natRatioI m (Fintype.card ι) hm) ε)
      (ENNReal.ofReal (natRatioI m (Fintype.card ι) hm) * δ) := by
  classical
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro x y hxy
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hrate0 : natRatioI 0 (Fintype.card ι) hm = 0 := by ext; simp [natRatioI]
    simp [hrate0, worSubsample_zero, hockeyStick_self le_rfl]
  rcases eq_or_lt_of_le hm with rfl | hm_lt
  · have hrate1 : natRatioI (Fintype.card ι) (Fintype.card ι) hm = 1 := by
      ext; exact div_self (Nat.cast_pos (α := ℝ).mpr hm_pos).ne'
    rw [hrate1, amplifiedEpsilon_one_rate]
    simp only [Set.Icc.coe_one, ENNReal.ofReal_one, one_mul]
    have : Nonempty (Fin (Fintype.card ι) ↪ ι) :=
      Function.Embedding.nonempty_of_card_le (by simp)
    simp only [worSubsample, PMF.bind_map]
    refine hockeyStick_bind_mixture_le_of_le _ (uniformOfFintype (Fin (Fintype.card ι) ↪ ι))
      _ _ fun f _ => DifferentiallyPrivate.iff_hockeyStick_le.mp hM ?_
    exact fun _ ht₁ _ ht₂ => f.injective (hxy ht₁ ht₂)
  by_cases heq : x = y
  · subst heq
    rw [hockeyStick_self
      (ENNReal.one_le_ofReal.mpr (Real.one_le_exp (amplifiedEpsilon_nonneg _ hε)))]
    exact zero_le
  obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
  set γ := natRatioI m (Fintype.card ι) hm
  set A := (Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ¬ ∃ t : Fin m, f t = i
  set B := (Finset.univ : Finset (Fin m ↪ ι)).filter fun f => ∃ t : Fin m, f t = i
  have hA : A.Nonempty := embWithout_nonempty hm_lt i
  have hB : B.Nonempty := embWith_nonempty hm_pos hm i
  have hsplit (z : ι → X) :
      (worSubsample m hm z).bind M =
        mix γ
          ((uniformOfFinset B hB).bind fun f => M (z ∘ f))
          ((uniformOfFinset A hA).bind fun f => M (z ∘ f)) := by
    have : Nonempty (Fin m ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
    rw [worSubsample, PMF.bind_map, uniformOfFintype_emb_eq_mix hm_pos hm_lt i, mix_bind]
    rfl
  have hbase_eq :
      ((uniformOfFinset A hA).bind fun f => M (x ∘ f)) =
        ((uniformOfFinset A hA).bind fun f => M (y ∘ f)) := by
    refine Probability.PMF.bind_congr_on_support _ _ _ fun f hf => ?_
    have hfi : ¬ ∃ t : Fin m, f t = i :=
      (Finset.mem_filter.mp ((Probability.PMF.mem_support_uniformOfFinset_iff _ _).mp hf)).2
    congr 1
    funext t
    exact hxy.eq_of_ne hi fun h => hfi ⟨t, h⟩
  rw [hsplit x, hsplit y, ← hbase_eq]
  refine hockeyStick_mix_amplified_le γ hε ?_ ?_
  · refine hockeyStick_bind_mixture_le_of_le _ (uniformOfFinset B hB) _ _ fun f _ =>
      DifferentiallyPrivate.iff_hockeyStick_le.mp hM fun _ ht₁ _ ht₂ => f.injective (hxy ht₁ ht₂)
  · obtain ⟨_, _, ω, ⟨hω1, hω2⟩, hω_adj⟩ := worSwapCoupling hm_pos hm_lt i
    rw [← hω2, ← hω1, PMF.bind_map, PMF.bind_map]
    refine hockeyStick_bind_mixture_le_of_le _ ω _ _ fun p hp =>
      DifferentiallyPrivate.iff_hockeyStick_le.mp hM ?_
    have hadj := (hω_adj p hp).symm
    exact fun _ ht₁ _ ht₂ => hadj (fun h => ht₁ (congrArg x h)) (fun h => ht₂ (congrArg x h))

/-- Pure-DP specialization of `differentiallyPrivate_worSubsample`. -/
theorem differentiallyPrivate_worSubsample_of_pure [Fintype ι]
    (m : ℕ) (hm : m ≤ Fintype.card ι) {M : (Fin m → X) → PMF R}
    {ε : ℝ} (hε : 0 ≤ ε) (hM : DifferentiallyPrivate HammingAdjacent M ε 0) :
    DifferentiallyPrivate HammingAdjacent
      (fun x : ι → X => (worSubsample m hm x).bind M)
      (amplifiedEpsilon (natRatioI m (Fintype.card ι) hm) ε) 0 := by
  simpa only [mul_zero] using differentiallyPrivate_worSubsample m hm hε hM

private theorem worSubsample_option_without_eq [Fintype ι]
    {m : ℕ} (hm : m ≤ Fintype.card ι) (v : X) (x : ι → X) :
    have hm_lt : m < Fintype.card (Option ι) := by
      rw [Fintype.card_option]; exact Nat.lt_succ_of_le hm
    (uniformOfFinset
        ((Finset.univ : Finset (Fin m ↪ Option ι)).filter fun f => ¬ ∃ t : Fin m, f t = none)
        (by classical exact embWithout_nonempty hm_lt none)).map (fun (f : Fin m ↪ Option ι) =>
          (Option.elim · v x) ∘ ⇑f) =
      worSubsample m hm x := by
  classical
  intro hm_lt
  have : Nonempty (Fin m ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
  set A := (Finset.univ : Finset (Fin m ↪ Option ι)).filter fun f => ¬ ∃ t : Fin m, f t = none
  have hA : A.Nonempty := embWithout_nonempty hm_lt none
  have : Nonempty A := Finset.nonempty_coe_sort.mpr hA
  let lift : (Fin m ↪ ι) → A := fun f =>
    ⟨f.trans Function.Embedding.some,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨_, ht⟩ => Option.some_ne_none _ ht⟩⟩
  have hbij : Function.Bijective lift := by
    refine ⟨fun _ _ h => DFunLike.ext _ _ fun t => Option.some.inj
        (congrArg (fun p : A => p.val t) h), fun ⟨g, hg⟩ => ?_⟩
    have hnone : ¬ ∃ t : Fin m, g t = none := (Finset.mem_filter.mp hg).2
    have hsome (t : Fin m) : ∃ j : ι, g t = some j := by
      cases hgt : g t with
      | none => exact absurd ⟨t, hgt⟩ hnone
      | some j => exact ⟨j, rfl⟩
    let f : Fin m ↪ ι :=
      ⟨fun t => (hsome t).choose, fun t₁ t₂ h => g.injective (by
        have h1 := (hsome t₁).choose_spec
        have h2 := (hsome t₂).choose_spec
        dsimp only at h
        rw [h1, h2, h])⟩
    exact ⟨f, Subtype.ext (DFunLike.ext _ _ fun t => (hsome t).choose_spec.symm)⟩
  rw [worSubsample, ← uniformOfFintype_finset_map_val A, PMF.map_comp]
  symm
  relabel_uniform Equiv.ofBijective lift hbij with f

private theorem worSubsample_option_eq_mix [Fintype ι]
    {m : ℕ} (hm_pos : 0 < m) (hm : m ≤ Fintype.card ι) (v : X) (x : ι → X) :
    have hm' : m ≤ Fintype.card (Option ι) := by
      rw [Fintype.card_option]; exact Nat.le_succ_of_le hm
    worSubsample m hm' (Option.elim · v x) =
      mix (natRatioI m (Fintype.card ι + 1) (Nat.le_succ_of_le hm))
        ((uniformOfFinset
            ((Finset.univ : Finset (Fin m ↪ Option ι)).filter fun f => ∃ t : Fin m, f t = none)
            (by classical exact embWith_nonempty hm_pos hm' none)).map fun (f : Fin m ↪ Option ι) =>
              (Option.elim · v x) ∘ ⇑f)
        (worSubsample m hm x) := by
  classical
  intro hm'
  have hm_lt : m < Fintype.card (Option ι) := by
    rw [Fintype.card_option]; exact Nat.lt_succ_of_le hm
  have hrate : natRatioI m (Fintype.card (Option ι)) hm' =
      natRatioI m (Fintype.card ι + 1) (Nat.le_succ_of_le hm) := by
    ext; simp [natRatioI, Fintype.card_option]
  have : Nonempty (Fin m ↪ Option ι) := Function.Embedding.nonempty_of_card_le (by simpa using hm')
  rw [worSubsample, uniformOfFintype_emb_eq_mix hm_pos hm_lt none, mix_map,
    worSubsample_option_without_eq hm v x, hrate]

/-- **WOR add/remove amplification (add direction, `m` out of `n + 1` vs. `n`)**: adding a record
`v` to `x : ι → X` (forming `Option.elim · v x : Option ι → X`) changes the output law of an
`(ε, δ)`-DP mechanism under `HammingAdjacent` by hockey-stick divergence at most
`(m / (|ι| + 1)) * δ` at factor `exp (amplifiedEpsilon (m / (|ι| + 1)) ε)`. -/
theorem hockeyStick_worSubsample_option_le [Fintype ι]
    (m : ℕ) (hm : m ≤ Fintype.card ι) {M : (Fin m → X) → PMF R}
    {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (v : X) (x : ι → X) :
    have hm' : m ≤ Fintype.card (Option ι) := by
      rw [Fintype.card_option]; exact Nat.le_succ_of_le hm
    hockeyStick
        (ENNReal.ofReal (Real.exp
          (amplifiedEpsilon (natRatioI m (Fintype.card ι + 1) (Nat.le_succ_of_le hm)) ε)))
        ((worSubsample m hm' (Option.elim · v x)).bind M)
        ((worSubsample m hm x).bind M) ≤
      ENNReal.ofReal (natRatioI m (Fintype.card ι + 1) (Nat.le_succ_of_le hm)) * δ := by
  classical
  intro hm'
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hrate0 : natRatioI 0 (Fintype.card ι + 1) (Nat.zero_le _) = 0 := by ext; simp [natRatioI]
    simp [hrate0, worSubsample_zero, hockeyStick_self le_rfl]
  have hm_lt : m < Fintype.card (Option ι) := by
    rw [Fintype.card_option]; exact Nat.lt_succ_of_le hm
  rw [worSubsample_option_eq_mix hm_pos hm v x, mix_bind, PMF.bind_map,
    hockeyStick_mix_right_amplified _ hε]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  obtain ⟨_, _, ω, ⟨hω1, hω2⟩, hω_adj⟩ := worSwapCoupling (ι := Option ι) hm_pos hm_lt none
  rw [← worSubsample_option_without_eq hm v x, PMF.bind_map, ← hω2, ← hω1, PMF.bind_map,
    PMF.bind_map]
  refine hockeyStick_bind_mixture_le_of_le _ ω _ _ fun p hp =>
    DifferentiallyPrivate.iff_hockeyStick_le.mp hM ?_
  have hadj := (hω_adj p hp).symm
  exact fun _ ht₁ _ ht₂ => hadj
    (fun h => ht₁ (congrArg (Option.elim · v x) h))
    (fun h => ht₂ (congrArg (Option.elim · v x) h))

/-- **WOR add/remove amplification (remove direction, `m` out of `n` vs. `n + 1`)**: removing a
record `v` from `Option.elim · v x : Option ι → X` changes the output law of an `(ε, δ)`-DP
mechanism under `HammingAdjacent` by hockey-stick divergence at most `(m / (|ι| + 1)) * δ` at
factor `exp (amplifiedEpsilon (m / (|ι| + 1)) ε)`. -/
theorem hockeyStick_option_worSubsample_le [Fintype ι]
    (m : ℕ) (hm : m ≤ Fintype.card ι) {M : (Fin m → X) → PMF R}
    {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (v : X) (x : ι → X) :
    have hm' : m ≤ Fintype.card (Option ι) := by
      rw [Fintype.card_option]; exact Nat.le_succ_of_le hm
    hockeyStick
        (ENNReal.ofReal (Real.exp
          (amplifiedEpsilon (natRatioI m (Fintype.card ι + 1) (Nat.le_succ_of_le hm)) ε)))
        ((worSubsample m hm x).bind M)
        ((worSubsample m hm' (Option.elim · v x)).bind M) ≤
      ENNReal.ofReal (natRatioI m (Fintype.card ι + 1) (Nat.le_succ_of_le hm)) * δ := by
  classical
  intro hm'
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hrate0 : natRatioI 0 (Fintype.card ι + 1) (Nat.zero_le _) = 0 := by ext; simp [natRatioI]
    simp [hrate0, worSubsample_zero, hockeyStick_self le_rfl]
  have hm_lt : m < Fintype.card (Option ι) := by
    rw [Fintype.card_option]; exact Nat.lt_succ_of_le hm
  rw [worSubsample_option_eq_mix hm_pos hm v x, mix_bind, PMF.bind_map]
  refine (hockeyStick_right_mix_amplified_le _ hε _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  obtain ⟨_, _, ω, ⟨hω1, hω2⟩, hω_adj⟩ := worSwapCoupling (ι := Option ι) hm_pos hm_lt none
  rw [← worSubsample_option_without_eq hm v x, PMF.bind_map, ← hω1, ← hω2, PMF.bind_map,
    PMF.bind_map]
  refine hockeyStick_bind_mixture_le_of_le _ ω _ _ fun p hp =>
    DifferentiallyPrivate.iff_hockeyStick_le.mp hM ?_
  have hadj := hω_adj p hp
  exact fun _ ht₁ _ ht₂ => hadj
    (fun h => ht₁ (congrArg (Option.elim · v x) h))
    (fun h => ht₂ (congrArg (Option.elim · v x) h))

open Classical in
/-- Uniform distribution on unordered `m`-element subsets of `ι` (for `m ≤ |ι|`). -/
@[expose] noncomputable def worSubsampleSubset [Fintype ι] (m : ℕ) (hm : m ≤ Fintype.card ι) :
    PMF {s : Finset ι // s.card = m} :=
  letI : Nonempty {s : Finset ι // s.card = m} :=
    let ⟨s, hs⟩ := Finset.powersetCard_nonempty (s := (Finset.univ : Finset ι)) (n := m).mpr
      (by simpa only [Finset.card_univ] using hm)
    ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩⟩
  uniformOfFintype {s : Finset ι // s.card = m}

/-- Forgetting the ordering of a uniform injection `Fin m ↪ ι` yields the uniform distribution on
unordered `m`-element subsets `worSubsampleSubset m hm`. -/
theorem map_image_uniformOfFintype_emb [Fintype ι] [DecidableEq ι]
    (m : ℕ) (hm : m ≤ Fintype.card ι) :
    have : Nonempty (Fin m ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
    (uniformOfFintype (Fin m ↪ ι)).map
        (fun (f : Fin m ↪ ι) => (⟨Finset.univ.image f, by
          rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]⟩ :
            {s : Finset ι // s.card = m})) =
      worSubsampleSubset m hm := by
  have : Nonempty (Fin m ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
  have himg := uniformOfFintype_embedding_map_image (α := ι) hm
  have hval :
      ((uniformOfFintype (Fin m ↪ ι)).map fun (f : Fin m ↪ ι) =>
          (⟨Finset.univ.image f, by
            rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ,
              Fintype.card_fin]⟩ : {s : Finset ι // s.card = m})).map Subtype.val =
        (worSubsampleSubset m hm).map Subtype.val := by
    rw [PMF.map_comp]
    have hfun : Subtype.val ∘ (fun (f : Fin m ↪ ι) =>
        (⟨Finset.univ.image f, by
          rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ,
            Fintype.card_fin]⟩ : {s : Finset ι // s.card = m})) = fun f => Finset.univ.map f := by
      funext f; exact (Finset.map_eq_image f Finset.univ).symm
    rw [hfun, himg, worSubsampleSubset]
    let e : ↥((Finset.univ : Finset ι).powersetCard m) ≃ {s : Finset ι // s.card = m} :=
      { toFun := fun ⟨s, hs⟩ => ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
        invFun := fun ⟨s, hs⟩ => ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have : Nonempty ↥((Finset.univ : Finset ι).powersetCard m) :=
      Finset.nonempty_coe_sort.mpr (Finset.powersetCard_nonempty.mpr (by simpa using hm))
    have : Nonempty {s : Finset ι // s.card = m} := e.nonempty_congr.mp inferInstance
    rw [← uniformOfFintype_finset_map_val ((Finset.univ : Finset ι).powersetCard m)]
    change (uniformOfFintype ↥((Finset.univ : Finset ι).powersetCard m)).map Subtype.val =
      (uniformOfFintype {s : Finset ι // s.card = m}).map Subtype.val
    relabel_uniform e with s
  ext s
  have hpt := congrArg (fun p : PMF (Finset ι) => p s.val) hval
  simpa only [Probability.PMF.map_apply_of_injective _ Subtype.val_injective] using hpt

/-- **Unordered `m`-subset WOR amplification for histogram mechanisms**: if
`M : Histogram X → PMF R` is `(ε, δ)`-DP under fixed-weight-`m` replacement adjacency
(`histogramL1Dist h₁ h₂ ≤ 2` on weight-`m` histograms), then sampling a uniform unordered
`m`-subset via `worSubsampleSubset` and running `M` on the subset's histogram is
`(amplifiedEpsilon (m / |ι|) ε, (m / |ι|) * δ)`-DP under `HammingAdjacent`. -/
theorem differentiallyPrivate_worSubsampleSubset_histogram [Fintype ι] [Fintype X] [DecidableEq X]
    (m : ℕ) (hm : m ≤ Fintype.card ι) {M : Histogram X → PMF R}
    {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε)
    (hM : DifferentiallyPrivate
      (fun h₁ h₂ => histogramWeight h₁ = m ∧ histogramWeight h₂ = m ∧ histogramL1Dist h₁ h₂ ≤ 2)
      M ε δ) :
    DifferentiallyPrivate HammingAdjacent
      (fun x : ι → X =>
        (worSubsampleSubset m hm).bind fun s => M (rowCount fun j : s.val => x j))
      (amplifiedEpsilon (natRatioI m (Fintype.card ι) hm) ε)
      (ENNReal.ofReal (natRatioI m (Fintype.card ι) hm) * δ) := by
  classical
  have hbase : DifferentiallyPrivate HammingAdjacent (fun v : Fin m → X => M (rowCount v)) ε δ := by
    refine hM.comp (rowCount (ι := Fin m) (X := X)) fun v₁ v₂ hv => ?_
    refine ⟨by rw [histogramWeight_rowCount, Fintype.card_fin],
      by rw [histogramWeight_rowCount, Fintype.card_fin], ?_⟩
    exact (histogramL1Dist_rowCount_le_two_mul_hammingDist v₁ v₂).trans
      (Nat.mul_le_mul_left 2 (hammingAdjacent_iff_hammingDist_le_one.mp hv))
  have hwor := differentiallyPrivate_worSubsample m hm hε hbase
  have hlaw (x : ι → X) :
      (worSubsampleSubset m hm).bind (fun s => M (rowCount fun j : s.val => x j)) =
        (worSubsample m hm x).bind (fun v => M (rowCount v)) := by
    have : Nonempty (Fin m ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
    rw [← map_image_uniformOfFintype_emb m hm, worSubsample, PMF.bind_map, PMF.bind_map]
    congr 1 with f : 1
    dsimp only [Function.comp_def]
    congr 1
    funext a
    simp only [rowCount_apply]
    let pre (j : ↥(Finset.univ.image f)) : Fin m :=
      Classical.choose (Finset.mem_image.mp j.property)
    have hpre (j : ↥(Finset.univ.image f)) : f (pre j) = j.val :=
      (Classical.choose_spec (Finset.mem_image.mp j.property)).2
    refine Finset.card_bij (fun j _ => pre j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (congrArg x (hpre j)).trans hj
    · intro j₁ _ j₂ _ h
      exact Subtype.ext ((hpre j₁).symm.trans ((congrArg f h).trans (hpre j₂)))
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      let j : ↥(Finset.univ.image f) := ⟨f t, Finset.mem_image_of_mem f (Finset.mem_univ t)⟩
      refine ⟨j, by simpa [j] using ht, f.injective (hpre j)⟩
  simpa only [hlaw] using hwor

end WORSubsampling

/-! ### Non-vacuity and boundary witnesses -/

/-- Strict budget contraction and boundary checks for `amplifiedEpsilon` (including negative `ε`
in `amplifiedEpsilon_le_mul_exp_sub_one`). -/
private example :
    let γ : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    amplifiedEpsilon γ (Real.log 3) = Real.log 2 ∧
      amplifiedEpsilon γ (Real.log 3) < Real.log 3 ∧
      amplifiedEpsilon γ 0 = 0 ∧
      amplifiedEpsilon 0 (Real.log 3) = 0 ∧
      amplifiedEpsilon 1 (Real.log 3) = Real.log 3 ∧
      amplifiedEpsilon γ (-1) ≤ (γ : ℝ) * (Real.exp (-1) - 1) ∧
      ENNReal.ofReal (Real.exp (amplifiedEpsilon γ (Real.log 3))) =
        1 + ENNReal.ofReal γ * (ENNReal.ofReal (Real.exp (Real.log 3)) - 1) := by
  let γ : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have heq : amplifiedEpsilon γ (Real.log 3) = Real.log 2 := by
    rw [amplifiedEpsilon, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num [γ]
  exact ⟨heq, amplifiedEpsilon_lt γ (by norm_num [γ]) hlog3, amplifiedEpsilon_zero γ,
    amplifiedEpsilon_zero_rate _, amplifiedEpsilon_one_rate _,
    amplifiedEpsilon_le_mul_exp_sub_one γ (-1), ofReal_exp_amplifiedEpsilon γ hlog3.le⟩

/-- Concrete mechanism that is `(log 2, 0)`-DP under `OptionAddRemoveAdjacent` while NOT
`(log 2, 0)`-DP under `HammingAdjacent`, demonstrating strict separation and non-vacuity of
`differentiallyPrivate_poissonSubsample_addRemove_of_pure`. -/
private example :
    let γ : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    let cLow : I := ⟨(1 : ℝ) / 4, by norm_num, by norm_num⟩
    let cMid : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    let cHi : I := ⟨(3 : ℝ) / 4, by norm_num, by norm_num⟩
    let M : (Fin 2 → Option Bool) → PMF Bool := fun x =>
      match x 0 with
      | none => coin cMid
      | some true => coin cHi
      | some false => coin cLow
    DifferentiallyPrivate OptionAddRemoveAdjacent
        (fun x => (poissonSubsample γ x).bind M)
        (amplifiedEpsilon γ (Real.log 2)) 0 ∧
      ¬ DifferentiallyPrivate HammingAdjacent M (Real.log 2) 0 := by
  let γ : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  let cLow : I := ⟨(1 : ℝ) / 4, by norm_num, by norm_num⟩
  let cMid : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  let cHi : I := ⟨(3 : ℝ) / 4, by norm_num, by norm_num⟩
  let M : (Fin 2 → Option Bool) → PMF Bool := fun x =>
    match x 0 with
    | none => coin cMid
    | some true => coin cHi
    | some false => coin cLow
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hexp2 : ENNReal.ofReal (Real.exp (Real.log 2)) = 2 := by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hadd : DifferentiallyPrivate OptionAddRemoveAdjacent M (Real.log 2) 0 := by
    rw [DifferentiallyPrivate.iff_apply_le]
    intro x y hxy b
    rw [hexp2]
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    by_cases h0 : x 0 = y 0
    · simp only [M, h0]
      exact le_mul_of_one_le_left zero_le (by norm_num)
    · rcases hxy.2 0 h0 with hx0 | hy0
      · rcases hy : y 0 with _ | (_ | _) <;> cases b <;>
          simp only [M, hx0, hy, coin_apply, cLow, cMid, cHi, h2eq, Bool.false_eq_true,
            ↓reduceIte] <;>
          rw [← ENNReal.ofReal_mul (by norm_num)] <;>
          exact ENNReal.ofReal_le_ofReal (by norm_num)
      · rcases hx : x 0 with _ | (_ | _) <;> cases b <;>
          simp only [M, hx, hy0, coin_apply, cLow, cMid, cHi, h2eq, Bool.false_eq_true,
            ↓reduceIte] <;>
          rw [← ENNReal.ofReal_mul (by norm_num)] <;>
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine ⟨differentiallyPrivate_poissonSubsample_addRemove_of_pure γ hlog2 hadd, fun hham => ?_⟩
  have hpt := DifferentiallyPrivate.iff_apply_le.mp hham
    (x := fun _ : Fin 2 => some true)
    (y := Function.update (fun _ : Fin 2 => some true) 0 (some false))
    (hammingAdjacent_update _ 0 _) true
  rw [hexp2] at hpt
  simp only [Function.update_self, coin_apply, ↓reduceIte] at hpt
  have hnum : ENNReal.ofReal ((3 : ℝ) / 4) ≤ ENNReal.ofReal ((1 : ℝ) / 2) := by
    convert hpt using 1
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hle := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hnum
  norm_num at hle

/-- Concrete approximate-DP (`0 < δ' < δ < 1`) mechanism witness via failure mixing:
`M x := mix (1/5) (PMF.pure (x 0)) (PMF.pure none)` is `(log 3, 1/5)`-DP under `HammingAdjacent`
(and hence `OptionAddRemoveAdjacent`), and Poisson subsampling at `γ = 1/2` yields a valid
`(log 2, 1/10)`-DP budget with `0 < 1/10 < 1/5 < 1`. -/
private example :
    let γ : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    let δI : I := ⟨(1 : ℝ) / 5, by norm_num, by norm_num⟩
    let M : (Fin 2 → Option Bool) → PMF (Option Bool) :=
      fun x => mix δI (PMF.pure (x 0)) (PMF.pure none)
    DifferentiallyPrivateWithValidBudget HammingAdjacent
        (fun x => (poissonSubsample γ x).bind M) (Real.log 2) (ENNReal.ofReal ((1 : ℝ) / 10)) ∧
      DifferentiallyPrivateWithValidBudget OptionAddRemoveAdjacent
        (fun x => (poissonSubsample γ x).bind M) (Real.log 2) (ENNReal.ofReal ((1 : ℝ) / 10)) := by
  let γ : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  let δI : I := ⟨(1 : ℝ) / 5, by norm_num, by norm_num⟩
  let M : (Fin 2 → Option Bool) → PMF (Option Bool) :=
    fun x => mix δI (PMF.pure (x 0)) (PMF.pure none)
  have hlog3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hamp : amplifiedEpsilon γ (Real.log 3) = Real.log 2 := by
    rw [amplifiedEpsilon, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num [γ]
  have hδprod : ENNReal.ofReal γ * ENNReal.ofReal δI = ENNReal.ofReal ((1 : ℝ) / 10) := by
    rw [← ENNReal.ofReal_mul (by norm_num [γ])]; norm_num [γ, δI]
  have hM : DifferentiallyPrivate HammingAdjacent M (Real.log 3) (ENNReal.ofReal δI) := by
    rw [DifferentiallyPrivate.iff_hockeyStick_le]
    intro x y _
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (Real.log 3)) :=
      ENNReal.one_le_ofReal.mpr (Real.one_le_exp hlog3)
    calc hockeyStick (ENNReal.ofReal (Real.exp (Real.log 3))) (M x) (M y)
        = hockeyStick (ENNReal.ofReal (Real.exp (Real.log 3)))
            ((coin δI).bind fun b => if b then PMF.pure (x 0) else PMF.pure none)
            ((coin δI).bind fun b => if b then PMF.pure (y 0) else PMF.pure none) := rfl
      _ ≤ ∑' b : Bool, coin δI b *
            hockeyStick (ENNReal.ofReal (Real.exp (Real.log 3)))
              (if b then PMF.pure (x 0) else PMF.pure none)
              (if b then PMF.pure (y 0) else PMF.pure none) :=
          Probability.PMF.hockeyStick_bind_mixture_le _ (coin δI) _ _
      _ ≤ ENNReal.ofReal δI := by
          rw [tsum_bool]
          simp only [coin_apply, Bool.false_eq_true, ↓reduceIte, hockeyStick_self h1, mul_zero,
            zero_add]
          exact mul_le_of_le_one_right zero_le (Probability.PMF.hockeyStick_le_one _ _ _)
  have hδlt : ENNReal.ofReal δI < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num [δI])
  have hham := DifferentiallyPrivateWithValidBudget.of_amplified hlog3 hδlt
    (differentiallyPrivate_poissonSubsample_hamming γ hlog3 hM)
  have hadd := DifferentiallyPrivateWithValidBudget.of_amplified hlog3 hδlt
    (differentiallyPrivate_poissonSubsample_addRemove γ hlog3 (hM.mono_adj fun _ _ h => h.1))
  rw [hamp, hδprod] at hham hadd
  exact ⟨hham, hadd⟩

/-- Concrete histogram Poisson subsampling witness on `discreteLaplace` (`Histogram Bool`,
`γ = 1/2`, `ε = log 3 → log 2`). -/
private example :
    let γ : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    have ht : 0 < 1 / Real.log 3 := div_pos one_pos (Real.log_pos (by norm_num))
    DifferentiallyPrivate HistogramAdjacent
      (fun h : Histogram Bool =>
        (poissonSubsampleHistogram γ h).bind fun s =>
          addNoise (fun h' : Histogram Bool => (h' true : ℤ))
            (discreteLaplace (1 / Real.log 3) ht) s)
      (Real.log 2) 0 := by
  let γ : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hsens : Sensitivity HistogramAdjacent
      (fun h : Histogram Bool => ((h true : ℤ) : ℝ)) 1 := by
    intro h₁ h₂ h12
    have hterm : Nat.dist (h₁ true) (h₂ true) ≤ histogramL1Dist h₁ h₂ :=
      Finset.single_le_sum (f := fun b : Bool => Nat.dist (h₁ b) (h₂ b))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ true)
    have hle : Nat.dist (h₁ true) (h₂ true) ≤ 1 := hterm.trans h12
    rw [Nat.dist] at hle
    have habs : |(h₁ true : ℝ) - (h₂ true : ℝ)| ≤ 1 := by
      rw [abs_le]
      have h1 : (h₁ true : ℝ) ≤ (h₂ true : ℝ) + 1 := by
        exact_mod_cast (show h₁ true ≤ h₂ true + 1 by omega)
      have h2 : (h₂ true : ℝ) ≤ (h₁ true : ℝ) + 1 := by
        exact_mod_cast (show h₂ true ≤ h₁ true + 1 by omega)
      constructor <;> linarith
    simpa [Real.dist_eq] using habs
  have hlap := differentiallyPrivate_addNoise_discreteLaplace one_pos hsens hlog3
  have hsub := differentiallyPrivate_poissonSubsampleHistogram_of_pure γ hlog3.le hlap
  have hamp : amplifiedEpsilon γ (Real.log 3) = Real.log 2 := by
    rw [amplifiedEpsilon, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num [γ]
  rwa [hamp] at hsub

/-- Concrete WOR replacement-adjacency witnesses: pure-DP (`randomizedResponseSurveyLaw`, `m = 2`
of `4`), add/remove WOR (`m = 2` of `3` vs. `4`), and degenerate `m = 0` / `m = n` endpoints. -/
private example :
    let p : I := ⟨(3 : ℝ) / 4, by norm_num, by norm_num⟩
    let Mrr : (Fin 2 → Bool) → PMF (Fin 2 → Bool) := randomizedResponseSurveyLaw (n := 2) p
    DifferentiallyPrivate HammingAdjacent
        (fun x : Fin 4 → Bool => (worSubsample 2 (by decide) x).bind Mrr) (Real.log 2) 0 ∧
      DifferentiallyPrivate HammingAdjacent
        (fun x : Fin 4 → Bool =>
          (worSubsample 0 (Nat.zero_le _) x).bind fun _ => PMF.pure false) 0 0 ∧
      DifferentiallyPrivate HammingAdjacent
        (fun x : Fin 2 → Bool => (worSubsample 2 (by decide) x).bind Mrr) (Real.log 3) 0 ∧
      (∀ (v : Bool) (x : Fin 3 → Bool),
        hockeyStick (ENNReal.ofReal (Real.exp (Real.log 2)))
          ((worSubsample 2 (by decide) (Option.elim · v x)).bind Mrr)
          ((worSubsample 2 (by decide) x).bind Mrr) ≤ 0 ∧
        hockeyStick (ENNReal.ofReal (Real.exp (Real.log 2)))
          ((worSubsample 2 (by decide) x).bind Mrr)
          ((worSubsample 2 (by decide) (Option.elim · v x)).bind Mrr) ≤ 0) := by
  let p : I := ⟨(3 : ℝ) / 4, by norm_num, by norm_num⟩
  let Mrr : (Fin 2 → Bool) → PMF (Fin 2 → Bool) := randomizedResponseSurveyLaw (n := 2) p
  have hlog3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hrr : DifferentiallyPrivate HammingAdjacent Mrr (Real.log 3) 0 := by
    have h := differentiallyPrivate_randomizedResponseSurveyLaw (n := 2) (p := p)
      (by norm_num [p]) (by norm_num [p])
    have heps : |Real.log ((p : ℝ) / (1 - (p : ℝ)))| = Real.log 3 := by
      have hratio : (p : ℝ) / (1 - (p : ℝ)) = 3 := by norm_num [p]
      rw [hratio, abs_of_nonneg hlog3]
    rwa [heps] at h
  have hamp24 : amplifiedEpsilon (natRatioI 2 (Fintype.card (Fin 4)) (by decide)) (Real.log 3) =
      Real.log 2 := by
    have hr : (natRatioI 2 (Fintype.card (Fin 4)) (by decide) : ℝ) = 1 / 2 := by
      simp [natRatioI]; norm_num
    rw [amplifiedEpsilon, hr, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hwor_rr := differentiallyPrivate_worSubsample_of_pure (ι := Fin 4) 2 (by decide) hlog3 hrr
  rw [hamp24] at hwor_rr
  have hwor0 := differentiallyPrivate_worSubsample_of_pure (ι := Fin 4) 0 (Nat.zero_le _) le_rfl
    (M := fun _ : Fin 0 → Bool => PMF.pure false)
    (by rw [DifferentiallyPrivate.iff_hockeyStick_le]; intro _ _ _; simp [hockeyStick_self le_rfl])
  have hrate0 : natRatioI 0 (Fintype.card (Fin 4)) (Nat.zero_le _) = 0 := by ext; simp [natRatioI]
  rw [hrate0, amplifiedEpsilon_zero_rate] at hwor0
  have hwor22 := differentiallyPrivate_worSubsample_of_pure (ι := Fin 2) 2 (by decide) hlog3 hrr
  have hrate22 : natRatioI 2 (Fintype.card (Fin 2)) (by decide) = 1 := by
    ext; simp [natRatioI]
  rw [hrate22, amplifiedEpsilon_one_rate] at hwor22
  have hamp23 : amplifiedEpsilon
      (natRatioI 2 (Fintype.card (Fin 3) + 1) (Nat.le_succ_of_le (by decide))) (Real.log 3) =
      Real.log 2 := by
    rw [amplifiedEpsilon, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    have : (natRatioI 2 (Fintype.card (Fin 3) + 1)
        (Nat.le_succ_of_le (by decide)) : ℝ) = 1 / 2 := by
      simp [natRatioI]; norm_num
    rw [this]; norm_num
  refine ⟨hwor_rr, hwor0, hwor22, fun v x => ?_⟩
  have h1 := hockeyStick_worSubsample_option_le (ι := Fin 3) 2 (by decide) hlog3 hrr v x
  have h2 := hockeyStick_option_worSubsample_le (ι := Fin 3) 2 (by decide) hlog3 hrr v x
  rw [hamp23, mul_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- Concrete approximate-DP (`0 < δ' = 1/10 < δ = 1/5 < 1`) WOR replacement-adjacency witness. -/
private example :
    let δI : I := ⟨(1 : ℝ) / 5, by norm_num, by norm_num⟩
    let Mapprox : (Fin 2 → Bool) → PMF Bool := fun x => mix δI (PMF.pure (x 0)) (PMF.pure false)
    DifferentiallyPrivate HammingAdjacent
      (fun x : Fin 4 → Bool => (worSubsample 2 (by decide) x).bind Mapprox)
      (Real.log 2) (ENNReal.ofReal ((1 : ℝ) / 10)) := by
  let δI : I := ⟨(1 : ℝ) / 5, by norm_num, by norm_num⟩
  let Mapprox : (Fin 2 → Bool) → PMF Bool := fun x => mix δI (PMF.pure (x 0)) (PMF.pure false)
  have hlog3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hrate24 : (natRatioI 2 (Fintype.card (Fin 4)) (by decide) : ℝ) = 1 / 2 := by
    simp [natRatioI]; norm_num
  have hamp24 : amplifiedEpsilon (natRatioI 2 (Fintype.card (Fin 4)) (by decide)) (Real.log 3) =
      Real.log 2 := by
    rw [amplifiedEpsilon, hrate24, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hMapprox :
      DifferentiallyPrivate HammingAdjacent Mapprox (Real.log 3) (ENNReal.ofReal δI) := by
    rw [DifferentiallyPrivate.iff_hockeyStick_le]
    intro x y _
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (Real.log 3)) :=
      ENNReal.one_le_ofReal.mpr (Real.one_le_exp hlog3)
    calc hockeyStick (ENNReal.ofReal (Real.exp (Real.log 3))) (Mapprox x) (Mapprox y)
        ≤ ∑' b : Bool, coin δI b *
            hockeyStick (ENNReal.ofReal (Real.exp (Real.log 3)))
              (if b then PMF.pure (x 0) else PMF.pure false)
              (if b then PMF.pure (y 0) else PMF.pure false) :=
          Probability.PMF.hockeyStick_bind_mixture_le _ (coin δI) _ _
      _ ≤ ENNReal.ofReal δI := by
          rw [tsum_bool]
          simp only [coin_apply, Bool.false_eq_true, ↓reduceIte, hockeyStick_self h1, mul_zero,
            zero_add]
          exact mul_le_of_le_one_right zero_le (Probability.PMF.hockeyStick_le_one _ _ _)
  have hwor := differentiallyPrivate_worSubsample (ι := Fin 4) 2 (by decide) hlog3 hMapprox
  have hδprod : ENNReal.ofReal (natRatioI 2 (Fintype.card (Fin 4)) (by decide)) *
      ENNReal.ofReal δI = ENNReal.ofReal ((1 : ℝ) / 10) := by
    rw [hrate24, ← ENNReal.ofReal_mul (by norm_num)]; norm_num [δI]
  rwa [hamp24, hδprod] at hwor

/-- Unordered `2`-subset histogram WOR amplification witness (`m = 2` of `4`, rate `1/2`). -/
private example :
    have ht2 : 0 < 2 / Real.log 3 := div_pos (by norm_num) (Real.log_pos (by norm_num))
    DifferentiallyPrivate HammingAdjacent
      (fun y : Fin 4 → Bool =>
        (worSubsampleSubset (ι := Fin 4) 2 (by decide)).bind fun s =>
          addNoise (fun h' : Histogram Bool => (h' true : ℤ))
            (discreteLaplace (2 / Real.log 3) ht2)
            (rowCount fun j : s.val => y j.val))
      (Real.log 2) 0 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hsens : Sensitivity
      (fun h₁ h₂ : Histogram Bool =>
        histogramWeight h₁ = 2 ∧ histogramWeight h₂ = 2 ∧ histogramL1Dist h₁ h₂ ≤ 2)
      (fun h' : Histogram Bool => ((h' true : ℤ) : ℝ)) 2 := by
    intro h₁ h₂ ⟨_, _, h12⟩
    have hterm : Nat.dist (h₁ true) (h₂ true) ≤ histogramL1Dist h₁ h₂ :=
      Finset.single_le_sum (f := fun b : Bool => Nat.dist (h₁ b) (h₂ b))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ true)
    have hle : Nat.dist (h₁ true) (h₂ true) ≤ 2 := hterm.trans h12
    rw [Nat.dist] at hle
    have habs : |(h₁ true : ℝ) - (h₂ true : ℝ)| ≤ 2 := by
      rw [abs_le]
      have h1 : (h₁ true : ℝ) ≤ (h₂ true : ℝ) + 2 := by
        exact_mod_cast (show h₁ true ≤ h₂ true + 2 by omega)
      have h2 : (h₂ true : ℝ) ≤ (h₁ true : ℝ) + 2 := by
        exact_mod_cast (show h₂ true ≤ h₁ true + 2 by omega)
      constructor <;> linarith
    simpa [Real.dist_eq] using habs
  have hlap := differentiallyPrivate_addNoise_discreteLaplace
    (by norm_num : (0 : ℝ) < 2) hsens hlog3
  have hsub := differentiallyPrivate_worSubsampleSubset_histogram (ι := Fin 4) 2 (by decide)
    hlog3.le hlap
  have hamp : amplifiedEpsilon (natRatioI 2 (Fintype.card (Fin 4)) (by decide)) (Real.log 3) =
      Real.log 2 := by
    have hr : (natRatioI 2 (Fintype.card (Fin 4)) (by decide) : ℝ) = 1 / 2 := by
      simp [natRatioI]; norm_num
    rw [amplifiedEpsilon, hr, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
  rwa [hamp, mul_zero] at hsub

/-- Full-dataset Poisson subsampling (`differentiallyPrivate_poissonSubsample_full`) and operator
boundary witnesses (`poissonSubsample_zero`, `poissonSubsample_one`,
`poissonSubsampleHistogram_zero`, `poissonSubsampleHistogram_one`, `worSubsample_zero`,
`optionAddRemoveAdjacent_update_none`). -/
private example (x : Fin 4 → Bool) (h : Histogram Bool) :
    let γ : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    have ht1 : 0 < 1 / Real.log 3 := div_pos one_pos (Real.log_pos (by norm_num))
    DifferentiallyPrivate HammingAdjacent
        (fun y : Fin 4 → Bool =>
          (poissonSubsample γ (some ∘ y)).bind fun r =>
            addNoise (fun r' : Fin 4 → Option Bool =>
              ((Finset.univ.filter fun i => r' i = some true).card : ℤ))
              (discreteLaplace (1 / Real.log 3) ht1) r)
        (Real.log 2) 0 ∧
      poissonSubsample 0 (some ∘ x) = PMF.pure (fun _ => none) ∧
      poissonSubsample 1 (some ∘ x) = PMF.pure (some ∘ x) ∧
      poissonSubsampleHistogram 0 h = PMF.pure 0 ∧
      poissonSubsampleHistogram 1 h = PMF.pure h ∧
      worSubsample 0 (Nat.zero_le _) x = PMF.pure Fin.elim0 ∧
      OptionAddRemoveAdjacent (some ∘ x) (Function.update (some ∘ x) 0 none) := by
  let γ : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hsens_opt : Sensitivity (HammingAdjacent (ι := Fin 4) (X := Option Bool))
      (fun r' : Fin 4 → Option Bool =>
        (((Finset.univ.filter fun i => r' i = some true).card : ℤ) : ℝ)) 1 := by
    intro r₁ r₂ hr
    by_cases heq : r₁ = r₂
    · subst heq; simp
    obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
    have hcard_le (a b : Fin 4 → Option Bool) (hab : ∀ j ≠ i, a j = b j) :
        (Finset.univ.filter fun j => a j = some true).card ≤
          (Finset.univ.filter fun j => b j = some true).card + 1 := by
      have hsub' : (Finset.univ.filter fun j => a j = some true) ⊆
          insert i (Finset.univ.filter fun j => b j = some true) := fun j hj => by
        by_cases hji : j = i
        · exact Finset.mem_insert.mpr (Or.inl hji)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hab j hji) ▸ (Finset.mem_filter.mp hj).2⟩))
      exact (Finset.card_le_card hsub').trans (Finset.card_insert_le _ _)
    have h1 : ((Finset.univ.filter fun j => r₁ j = some true).card : ℝ) ≤
        ((Finset.univ.filter fun j => r₂ j = some true).card : ℝ) + 1 := by
      exact_mod_cast hcard_le r₁ r₂ fun j hj => hr.eq_of_ne hi hj
    have h2 : ((Finset.univ.filter fun j => r₂ j = some true).card : ℝ) ≤
        ((Finset.univ.filter fun j => r₁ j = some true).card : ℝ) + 1 := by
      exact_mod_cast hcard_le r₂ r₁ fun j hj => (hr.eq_of_ne hi hj).symm
    have habs : |((Finset.univ.filter fun j => r₁ j = some true).card : ℝ) -
        ((Finset.univ.filter fun j => r₂ j = some true).card : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    simpa [Real.dist_eq] using habs
  have hfull := differentiallyPrivate_poissonSubsample_full (ι := Fin 4) γ hlog3.le
    (differentiallyPrivate_addNoise_discreteLaplace one_pos hsens_opt hlog3)
  have hamp_γ : amplifiedEpsilon γ (Real.log 3) = Real.log 2 := by
    rw [amplifiedEpsilon, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num [γ]
  rw [hamp_γ, mul_zero] at hfull
  exact ⟨hfull, poissonSubsample_zero _, poissonSubsample_one _,
    poissonSubsampleHistogram_zero _, poissonSubsampleHistogram_one _, worSubsample_zero _,
    optionAddRemoveAdjacent_update_none (some ∘ x) 0⟩

end Cslib.Privacy
